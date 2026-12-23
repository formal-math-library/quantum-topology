import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Pi

open CategoryTheory Limits

noncomputable section

namespace StableHomotopy.Sanity.MooreModel

open Pretriangulated MonoidalCategory

/-- The homotopy category `K(ℤ)` of cochain complexes of abelian groups. -/
abbrev KZ : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `𝔽₂` as an abelian group. -/
abbrev F2Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Reduction mod 2 of abelian groups, `M ↦ 𝔽₂ ⊗ M`. -/
abbrev reduce : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorLeft F2Z

/-- Reduction mod 2 on `K(ℤ)`, `X ↦ 𝔽₂ ⊗ X` (a triangulated functor). -/
abbrev reduceK : KZ ⥤ KZ := reduce.mapHomotopyCategory (ComplexShape.up ℤ)

/-- Mod 2 cochain homology `H^i(𝔽₂ ⊗ X)` on `K(ℤ)`. -/
abbrev modTwoCoh (i : ℤ) : KZ ⥤ ModuleCat.{0} ℤ :=
  reduceK ⋙ HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) i

/-- Mod 2 homology `H_k(X; 𝔽₂) = H^{-k}(𝔽₂ ⊗ X)` on `K(ℤ)`, as abelian groups. -/
abbrev modTwo (k : ℤ) : KZ ⥤ AddCommGrpCat.{0} := modTwoCoh (-k) ⋙ forget₂ _ AddCommGrpCat

/-- `ℤ` placed in cochain degree `0`. -/
abbrev sphereZComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (𝟙_ (ModuleCat.{0} ℤ))

/-- The sphere `𝕊 = ℤ[0]` of `K(ℤ)`. -/
abbrev sphereZ : KZ := (HomotopyCategory.quotient _ _).obj sphereZComplex

/-- `2 = 0` on `𝔽₂ ⊗ M`. -/
theorem two_nsmul_id_reduce (M : ModuleCat.{0} ℤ) : (2 : ℕ) • 𝟙 (reduce.obj M) = 0 := by
  have h : 𝟙 F2Z + 𝟙 F2Z = 0 := by
    ext x
    change x + x = 0
    fin_cases x <;> rfl
  change (2 : ℕ) • 𝟙 (F2Z ⊗ M) = 0
  rw [two_nsmul, ← id_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, h,
    MonoidalPreadditive.zero_whiskerRight]

/-- `2 = 0` on `𝔽₂ ⊗ X` in `K(ℤ)`. -/
theorem two_nsmul_id_reduceK (X : KZ) : (2 : ℕ) • 𝟙 (reduceK.obj X) = 0 := by
  obtain ⟨K⟩ := X
  change (2 : ℕ) • 𝟙 (reduceK.obj ((HomotopyCategory.quotient _ _).obj K)) = 0
  let e : reduceK.obj ((HomotopyCategory.quotient _ _).obj K) ≅ (HomotopyCategory.quotient _ _).obj
      ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    (reduce.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K
  have hK : (2 : ℕ) • 𝟙 ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.zero_f]
    exact two_nsmul_id_reduce (K.X i)
  have : (2 : ℕ) • 𝟙 ((HomotopyCategory.quotient _ _).obj
      ((reduce.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hK, Functor.map_zero]
  calc (2 : ℕ) • 𝟙 _ = e.hom ≫ ((2 : ℕ) • 𝟙 _) ≫ e.inv := by
        simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
    _ = 0 := by rw [this]; simp only [zero_comp, comp_zero]

/-- Mod 2 homology kills twice any map. -/
theorem modTwoCoh_map_two_nsmul (i : ℤ) {X Y : KZ} (f : X ⟶ Y) :
    (modTwoCoh i).map ((2 : ℕ) • f) = 0 := by
  have h : (2 : ℕ) • 𝟙 ((modTwoCoh i).obj Y) = 0 := by
    change (2 : ℕ) • 𝟙 ((HomotopyCategory.homologyFunctor _ _ i).obj (reduceK.obj Y)) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, two_nsmul_id_reduceK,
      Functor.map_zero]
  rw [Functor.map_nsmul, ← Category.comp_id ((modTwoCoh i).map f), ← Preadditive.comp_nsmul, h,
    comp_zero]

/-- `H^i(𝔽₂ ⊗ X⟦n⟧) ≅ H^{n+i}(𝔽₂ ⊗ X)`. -/
def modTwoCohShiftIso (X : KZ) (n i : ℤ) :
    (modTwoCoh i).obj (X⟦n⟧) ≅ (modTwoCoh (n + i)).obj X :=
  (HomotopyCategory.homologyFunctor _ _ i).mapIso ((reduceK.commShiftIso n).app X) ≪≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).shiftIso
      n i (n + i) rfl).app (reduceK.obj X)

/-- `𝔽₂ ⊗ 𝕊` is the complex `𝔽₂ ⊗ ℤ` in degree `0`. -/
def reduceSphereIso : reduceK.obj sphereZ ≅ (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (reduce.obj (𝟙_ (ModuleCat.{0} ℤ)))) :=
  (reduce.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app sphereZComplex ≪≫
    (HomotopyCategory.quotient _ _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex reduce (ComplexShape.up ℤ) 0).app _)

/-- `H^0(𝔽₂ ⊗ 𝕊) ≅ 𝔽₂`. -/
def modTwoCohSphereIso : (modTwoCoh 0).obj sphereZ ≅ F2Z :=
  (HomotopyCategory.homologyFunctor _ _ 0).mapIso reduceSphereIso ≪≫
    (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _ ≪≫ ρ_ F2Z

/-- `H^i(𝔽₂ ⊗ 𝕊) = 0` for `i ≠ 0`. -/
theorem isZero_modTwoCoh_sphere {i : ℤ} (hi : i ≠ 0) : IsZero ((modTwoCoh i).obj sphereZ) :=
  ((HomotopyCategory.homologyFunctor _ _ i).mapIso reduceSphereIso ≪≫
    (HomotopyCategory.homologyFunctorFactors _ _ i).app _).isZero_iff.2 <|
      HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi

/-- `H^i(𝔽₂ ⊗ Sⁿ) ≅ 𝔽₂` when `n + i = 0`. -/
def modTwoCohShiftSphereIso {n i : ℤ} (h : n + i = 0) : (modTwoCoh i).obj (sphereZ⟦n⟧) ≅ F2Z :=
  modTwoCohShiftIso sphereZ n i ≪≫ eqToIso (by rw [h]) ≪≫ modTwoCohSphereIso

/-- `H^i(𝔽₂ ⊗ Sⁿ) = 0` when `n + i ≠ 0`. -/
theorem isZero_modTwoCoh_shiftSphere {n i : ℤ} (h : n + i ≠ 0) :
    IsZero ((modTwoCoh i).obj (sphereZ⟦n⟧)) :=
  (modTwoCohShiftIso sphereZ n i).isZero_iff.2 (isZero_modTwoCoh_sphere h)

/-- Every element of a zero module is `0`. -/
theorem eq_zero_of_isZero {M : ModuleCat.{0} ℤ} (h : IsZero M) (x : M) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero h).elim _ _

/-- The attaching map `2 : S⁰ → S⁰` of the Moore object, on `𝕊⟦n⟧ ≅ 𝕊` for `n = 0`. -/
def twoMap (n : ℤ) (hn : n = 0) : sphereZ⟦n⟧ ⟶ sphereZ :=
  (2 : ℕ) • ((shiftFunctorZero' KZ n hn).app sphereZ).hom

/-- The attaching map `2 ∈ π₀ 𝕊` is not null (it is detected by `H^0(-; ℤ)`). -/
theorem twoMap_ne_zero (n : ℤ) (hn : n = 0) : twoMap n hn ≠ 0 := by
  intro h0
  let e := (shiftFunctorZero' KZ n hn).app sphereZ
  have h2 : (2 : ℕ) • 𝟙 sphereZ = 0 := by
    calc (2 : ℕ) • 𝟙 sphereZ = e.inv ≫ twoMap n hn := by
          simp only [Functor.id_obj, Iso.app_inv, twoMap, Iso.app_hom, Linear.comp_smul,
            Iso.inv_hom_id_app, e]
      _ = 0 := by rw [h0, comp_zero]
  let E : (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj sphereZ ≅
      𝟙_ (ModuleCat.{0} ℤ) :=
    (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
  have h3 : (2 : ℕ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) = 0 := by
    calc (2 : ℕ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) =
        E.inv ≫ (HomotopyCategory.homologyFunctor _ _ 0).map ((2 : ℕ) • 𝟙 sphereZ) ≫ E.hom := by
          simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
            Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
      _ = 0 := by rw [h2]; simp only [Functor.map_zero, zero_comp, comp_zero]
  have h4 := congrArg (fun f => f.hom (1 : ℤ)) h3
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h4
  exact absurd (show (2 : ℤ) • (1 : ℤ) = 0 from h4) (by decide)

/-- The Moore object `𝕊/2`: a cofibre of `2 : S⁰ → S⁰`. -/
def moore : KZ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose

/-- The bottom cell `S⁰ → 𝕊/2`. -/
def mooreIn : sphereZ⟦(0 : ℤ)⟧ ⟶ moore :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose

/-- The top cell `𝕊/2 → S¹`. -/
def mooreOut : moore ⟶ (sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose_spec.choose

/-- `S⁰ →2 S⁰ → 𝕊/2 → S¹` is distinguished. -/
theorem moore_distinguished :
    Triangle.mk ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧') mooreIn mooreOut ∈
      distTriang KZ :=
  (distinguished_cocone_triangle ((twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧')).choose_spec
    |>.choose_spec.choose_spec

/-- The map `Σ⁰2 : S⁰ → S⁰` whose cofibre is the Moore object. -/
abbrev mooreTwo : (sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧ ⟶ sphereZ⟦(0 : ℤ)⟧ :=
  (twoMap ((1 : ℤ) - 0 - 1) (by norm_num))⟦(0 : ℤ)⟧'

/-- `2 : S⁰ → S⁰` is zero in mod 2 homology. -/
theorem modTwoCoh_map_mooreTwo (i : ℤ) : (modTwoCoh i).map mooreTwo = 0 := by
  rw [mooreTwo, twoMap, Functor.map_nsmul]
  exact modTwoCoh_map_two_nsmul i _

/-- `-Σ2 : S¹ → S¹` is zero in mod 2 homology. -/
theorem modTwoCoh_map_neg_shift_mooreTwo (i : ℤ) :
    (modTwoCoh i).map (-(mooreTwo⟦(1 : ℤ)⟧')) = 0 := by
  rw [mooreTwo, twoMap, Functor.map_nsmul, Functor.map_nsmul, ← smul_neg]
  exact modTwoCoh_map_two_nsmul i _

/-- Exactness of `H(S⁰) → H(S⁰) → H(𝕊/2)` in mod 2 homology. -/
theorem moore_exact₂ (i : ℤ) (b : (modTwoCoh i).obj (sphereZ⟦(0 : ℤ)⟧))
    (hb : (modTwoCoh i).map mooreIn b = 0) : ∃ a, (modTwoCoh i).map mooreTwo a = b :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _ moore_distinguished) b hb

/-- Exactness of `H(S⁰) → H(𝕊/2) → H(S¹)` in mod 2 homology. -/
theorem moore_exact₃ (i : ℤ) (c : (modTwoCoh i).obj moore)
    (hc : (modTwoCoh i).map mooreOut c = 0) : ∃ b, (modTwoCoh i).map mooreIn b = c :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _ (rot_of_distTriang _ moore_distinguished)) c hc

/-- Exactness of `H(𝕊/2) → H(S¹) → H(S¹)` in mod 2 homology. -/
theorem moore_exact₄ (i : ℤ)
    (a : (modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧))
    (ha : (modTwoCoh i).map (-(mooreTwo⟦(1 : ℤ)⟧')) a = 0) :
    ∃ c, (modTwoCoh i).map mooreOut c = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((modTwoCoh i).map_distinguished_exact _
      (rot_of_distTriang _ (rot_of_distTriang _ moore_distinguished))) a ha

/-- `H^i(𝔽₂ ⊗ S¹) = 0` for `i ≠ -1` (the top cell). -/
theorem isZero_modTwoCoh_top {i : ℤ} (hi : i ≠ -1) :
    IsZero ((modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧)) :=
  (modTwoCohShiftIso _ 1 i ≪≫ modTwoCohShiftIso _ 0 (1 + i)).isZero_iff.2
    (isZero_modTwoCoh_shiftSphere (by omega))

/-- `H^{-1}(𝔽₂ ⊗ S¹) ≅ 𝔽₂`. -/
def modTwoCohTopIso {i : ℤ} (hi : i = -1) :
    (modTwoCoh i).obj ((sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧) ≅ F2Z :=
  modTwoCohShiftIso _ 1 i ≪≫ modTwoCohShiftIso _ 0 (1 + i) ≪≫
    modTwoCohShiftSphereIso (by omega)

/-- The bottom cell `S⁰ → 𝕊/2` is an isomorphism on `H_0(-; 𝔽₂)` (as `2 = 0` mod 2). -/
theorem mooreIn_bijective {i : ℤ} (hi : i = 0) :
    Function.Bijective ((modTwoCoh i).map mooreIn) := by
  refine ⟨(injective_iff_map_eq_zero ((modTwoCoh i).map mooreIn).hom).2 fun b hb => ?_,
    fun c => moore_exact₃ i c (eq_zero_of_isZero (isZero_modTwoCoh_top (i := i) (by omega)) _)⟩
  obtain ⟨a, rfl⟩ := moore_exact₂ i b hb
  rw [modTwoCoh_map_mooreTwo]
  rfl

/-- The top cell `𝕊/2 → S¹` is an isomorphism on `H_1(-; 𝔽₂)` (as `2 = 0` mod 2). -/
theorem mooreOut_bijective {i : ℤ} (hi : i = -1) :
    Function.Bijective ((modTwoCoh i).map mooreOut) := by
  refine ⟨(injective_iff_map_eq_zero ((modTwoCoh i).map mooreOut).hom).2 fun c hc => ?_,
    fun a => moore_exact₄ i a (by rw [modTwoCoh_map_neg_shift_mooreTwo]; rfl)⟩
  obtain ⟨b, rfl⟩ := moore_exact₃ i c hc
  rw [eq_zero_of_isZero (isZero_modTwoCoh_shiftSphere (n := 0) (i := i) (by omega)) b, map_zero]

/-- `H_k(𝕊/2; 𝔽₂) = 0` for `k ≠ 0, 1`. -/
theorem subsingleton_modTwoCoh_moore {i : ℤ} (h0 : i ≠ 0) (h1 : i ≠ -1) :
    Subsingleton ((modTwoCoh i).obj moore) := by
  refine ⟨fun c c' => ?_⟩
  have key : ∀ c : (modTwoCoh i).obj moore, c = 0 := fun c => by
    obtain ⟨b, rfl⟩ := moore_exact₃ i c
      (eq_zero_of_isZero (isZero_modTwoCoh_top h1) _)
    rw [eq_zero_of_isZero (isZero_modTwoCoh_shiftSphere (n := 0) (i := i) (by omega)) b, map_zero]
  rw [key c, key c']

/-- `H^0(𝔽₂ ⊗ 𝕊/2) ≃ 𝔽₂` (through the bottom cell) and `H^{-1}(𝔽₂ ⊗ 𝕊/2) ≃ 𝔽₂` (through the
top cell). -/
theorem moore_addEquiv {i : ℤ} (hi : i = 0 ∨ i = -1) :
    Nonempty (ZMod 2 ≃+ (modTwoCoh i).obj moore) := by
  rcases hi with hi | hi
  · exact ⟨((AddEquiv.refl (ZMod 2)).trans
      (modTwoCohShiftSphereIso (n := 0) (i := i) (by omega)).symm.toLinearEquiv.toAddEquiv).trans
      (AddEquiv.ofBijective ((modTwoCoh i).map mooreIn).hom.toAddMonoidHom
        (mooreIn_bijective hi))⟩
  · exact ⟨((AddEquiv.refl (ZMod 2)).trans
      (modTwoCohTopIso hi).symm.toLinearEquiv.toAddEquiv).trans
      (AddEquiv.ofBijective ((modTwoCoh i).map mooreOut).hom.toAddMonoidHom
        (mooreOut_bijective hi)).symm⟩

/-- On a one-element node set, the image of `1` under `𝔽₂ ≃ M` is an `𝔽₂`-basis of `M`
in the sense of `CellDiagram.basis`. -/
theorem basis_of_subsingleton {N : Type} [Fintype N] [Subsingleton N] {M : Type}
    [AddCommGroup M] (x₀ : N) (e : ZMod 2 ≃+ M) :
    Function.Bijective fun c : N → ZMod 2 => ∑ x, (c x).val • e 1 := by
  have : Unique N := uniqueOfSubsingleton x₀
  have hf : (fun c : N → ZMod 2 => ∑ x, (c x).val • e 1) = e ∘ fun c => c default := by
    funext c
    rw [Fintype.sum_unique, Function.comp_apply, ← map_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  rw [hf]
  exact e.bijective.comp (Equiv.funUnique N (ZMod 2)).bijective

/-- The nodes of the cell diagram of `𝕊/2`: one in dimension `0`, one in dimension `1`. -/
abbrev MooreNode (k : ℤ) : Type := PLift (k = 0 ∨ k = 1)

/-- The class of a node of `𝕊/2`: the nonzero class of `H_k(𝕊/2; 𝔽₂) = 𝔽₂`, `k = 0, 1`. -/
def mooreClass (k : ℤ) (x : MooreNode k) : (modTwo k).obj moore :=
  (Classical.choice (moore_addEquiv (i := -k) (by have := x.down; omega))) 1

/-- The node classes of `𝕊/2` are nonzero. -/
theorem mooreClass_ne_zero (k : ℤ) (x : MooreNode k) : mooreClass k x ≠ 0 :=
  AddEquivClass.map_ne_zero_iff.2 one_ne_zero

/-- The node classes of `𝕊/2` form an `𝔽₂`-basis of `H_k(𝕊/2; 𝔽₂)` in every degree. -/
theorem moore_basis (k : ℤ) :
    Function.Bijective fun c : MooreNode k → ZMod 2 => ∑ x, (c x).val • mooreClass k x := by
  by_cases hk : k = 0 ∨ k = 1
  · exact basis_of_subsingleton (M := (modTwoCoh (-k)).obj moore) ⟨hk⟩
      (Classical.choice (moore_addEquiv (i := -k) (by omega)))
  · have : Subsingleton ((modTwo k).obj moore) :=
      subsingleton_modTwoCoh_moore (by omega) (by omega)
    have : IsEmpty (MooreNode k) := ⟨fun x => hk x.down⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨isEmptyElim, Subsingleton.elim _ _⟩⟩

/-- The only nonzero class of `H_k(𝕊/2; 𝔽₂)` is the node class: the homology in dimension `k`
is `𝔽₂` for `k = 0, 1`, so every class is `0` or the class of the node. -/
theorem eq_zero_or_eq_mooreClass (k : ℤ) (x : MooreNode k) (c : (modTwo k).obj moore) :
    c = 0 ∨ c = mooreClass k x := by
  obtain ⟨a, rfl⟩ := (Classical.choice (moore_addEquiv (i := -k)
    (by have := x.down; omega))).surjective c
  fin_cases a
  · exact Or.inl (map_zero _)
  · exact Or.inr rfl

/-- `H_k(𝕊/2; 𝔽₂)` is nonzero exactly in dimensions `0` and `1`. -/
theorem nontrivial_modTwo_moore_iff (k : ℤ) :
    Nontrivial ((modTwo k).obj moore) ↔ k = 0 ∨ k = 1 := by
  refine ⟨fun h => ?_, fun hk => ⟨⟨mooreClass k ⟨hk⟩, 0, mooreClass_ne_zero k ⟨hk⟩⟩⟩⟩
  by_contra hk
  have : Subsingleton ((modTwo k).obj moore) :=
    subsingleton_modTwoCoh_moore (by omega) (by omega)
  exact not_subsingleton _ this

/-- For an additive functor `F` to abelian groups, classes `c₁` forming an `𝔽₂`-basis of
`F X` and `c₂` forming one of `F Y` give, pushed in along the two inclusions, an `𝔽₂`-basis of
`F (X ⊞ Y)` indexed by the disjoint union. -/
theorem basis_biprod {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (F : C ⥤ AddCommGrpCat.{0}) [F.Additive] {X Y : C} {N₁ N₂ : Type} [Fintype N₁]
    [Fintype N₂] (c₁ : N₁ → F.obj X) (c₂ : N₂ → F.obj Y)
    (h₁ : Function.Bijective fun c : N₁ → ZMod 2 => ∑ x, (c x).val • c₁ x)
    (h₂ : Function.Bijective fun c : N₂ → ZMod 2 => ∑ x, (c x).val • c₂ x) :
    Function.Bijective fun c : N₁ ⊕ N₂ → ZMod 2 => ∑ x, (c x).val •
      Sum.elim (fun a => (F.map biprod.inl).hom (c₁ a)) (fun b => (F.map biprod.inr).hom (c₂ b))
        x := by
  have hmap : ∀ {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) (w : F.obj P),
      (F.map g).hom ((F.map f).hom w) = (F.map (f ≫ g)).hom w := fun f g w => by
    rw [Functor.map_comp]; rfl
  let L : F.obj X × F.obj Y → F.obj (X ⊞ Y) := fun p =>
    (F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2
  have hL1 : ∀ p, (F.map biprod.fst).hom (L p) = p.1 := fun p => by
    change (F.map biprod.fst).hom ((F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2) = _
    rw [map_add, hmap, hmap, biprod.inl_fst, biprod.inr_fst, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero]
    change p.1 + 0 = p.1
    rw [add_zero]
  have hL2 : ∀ p, (F.map biprod.snd).hom (L p) = p.2 := fun p => by
    change (F.map biprod.snd).hom ((F.map biprod.inl).hom p.1 + (F.map biprod.inr).hom p.2) = _
    rw [map_add, hmap, hmap, biprod.inl_snd, biprod.inr_snd, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero]
    change 0 + p.2 = p.2
    rw [zero_add]
  have hL : Function.Bijective L := by
    refine ⟨fun p p' h => Prod.ext ?_ ?_, fun w => ⟨((F.map biprod.fst).hom w,
      (F.map biprod.snd).hom w), ?_⟩⟩
    · rw [← hL1 p, h, hL1]
    · rw [← hL2 p, h, hL2]
    · change (F.map biprod.inl).hom ((F.map biprod.fst).hom w) +
        (F.map biprod.inr).hom ((F.map biprod.snd).hom w) = w
      rw [hmap, hmap, ← AddMonoidHom.add_apply, ← AddCommGrpCat.hom_add, ← Functor.map_add,
        biprod.total, CategoryTheory.Functor.map_id]
      rfl
  have hf : (fun c : N₁ ⊕ N₂ → ZMod 2 => ∑ x, (c x).val •
      Sum.elim (fun a => (F.map biprod.inl).hom (c₁ a)) (fun b => (F.map biprod.inr).hom (c₂ b))
        x) = L ∘ Prod.map (fun c : N₁ → ZMod 2 => ∑ x, (c x).val • c₁ x)
          (fun c : N₂ → ZMod 2 => ∑ x, (c x).val • c₂ x) ∘
          Equiv.sumArrowEquivProdArrow N₁ N₂ (ZMod 2) := by
    funext c
    simp only [Function.comp_apply, Prod.map, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd, L, map_sum, map_nsmul, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
  rw [hf]
  exact hL.comp ((h₁.prodMap h₂).comp (Equiv.bijective _))

/-- The isomorphism of the sphere `S¹ = 𝕊⟦1⟧` with the top cell `(𝕊⟦1 - 0 - 1⟧)⟦0⟧⟦1⟧` of
`𝕊/2`. -/
def topCellIso : sphereZ⟦(1 : ℤ)⟧ ≅ (sphereZ⟦(1 : ℤ) - 0 - 1⟧)⟦(0 : ℤ)⟧⟦(1 : ℤ)⟧ :=
  (shiftFunctor KZ (1 : ℤ)).mapIso
    (((shiftFunctorZero' KZ ((1 : ℤ) - 0 - 1) (by norm_num)).app sphereZ).symm ≪≫
      ((shiftFunctorZero KZ ℤ).app _).symm)

/-- `H_k(S²; 𝔽₂) ≃ 𝔽₂` for `k = 2`. -/
def sphereTwoAddEquiv (k : ℤ) (hk : k = 2) :
    ZMod 2 ≃+ (modTwoCoh (-k)).obj (sphereZ⟦(2 : ℤ)⟧) :=
  (modTwoCohShiftSphereIso (n := 2) (i := -k) (by omega)).symm.toLinearEquiv.toAddEquiv

/-- The class of the node of `S²`: the nonzero class of `H_2(S²; 𝔽₂) = 𝔽₂`. -/
def sphereTwoClass (k : ℤ) (x : PLift (k = 2)) : (modTwo k).obj (sphereZ⟦(2 : ℤ)⟧) :=
  sphereTwoAddEquiv k x.down 1

/-- The node class of `S²` is nonzero. -/
theorem sphereTwoClass_ne_zero (k : ℤ) (x : PLift (k = 2)) : sphereTwoClass k x ≠ 0 :=
  AddEquivClass.map_ne_zero_iff.2 one_ne_zero

/-- The node class of `S²` is an `𝔽₂`-basis of `H_k(S²; 𝔽₂)` in every degree. -/
theorem sphereTwo_basis (k : ℤ) :
    Function.Bijective fun c : PLift (k = 2) → ZMod 2 => ∑ x, (c x).val • sphereTwoClass k x := by
  by_cases hk : k = 2
  · exact basis_of_subsingleton (M := (modTwoCoh (-k)).obj (sphereZ⟦(2 : ℤ)⟧)) ⟨hk⟩
      (sphereTwoAddEquiv k hk)
  · have : Subsingleton ((modTwo k).obj (sphereZ⟦(2 : ℤ)⟧)) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_modTwoCoh_shiftSphere (n := 2) (i := -k) (by omega))
    have : IsEmpty (PLift (k = 2)) := ⟨fun x => hk x.down⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨isEmptyElim, Subsingleton.elim _ _⟩⟩

/-- The three-cell object `𝕊/2 ∨ S² = 𝕊/2 ⊞ 𝕊⟦2⟧` of `K(ℤ)`. -/
abbrev mooreSphere : KZ := moore ⊞ sphereZ⟦(2 : ℤ)⟧

/-- The nodes of `𝕊/2 ∨ S²`: those of `𝕊/2` (dimensions `0`, `1`) and one in dimension `2`. -/
abbrev MooreSphereNode (k : ℤ) : Type := MooreNode k ⊕ PLift (k = 2)

/-- The class of a node of `𝕊/2 ∨ S²`: a node class of a summand, pushed in. -/
def mooreSphereClass (k : ℤ) : MooreSphereNode k → (modTwo k).obj mooreSphere :=
  Sum.elim (fun x => ((modTwo k).map biprod.inl).hom (mooreClass k x))
    (fun y => ((modTwo k).map biprod.inr).hom (sphereTwoClass k y))

/-- The node classes of `𝕊/2 ∨ S²` form an `𝔽₂`-basis of `H_k(𝕊/2 ∨ S²; 𝔽₂)` in every degree. -/
theorem mooreSphere_basis (k : ℤ) :
    Function.Bijective fun c : MooreSphereNode k → ZMod 2 =>
      ∑ x, (c x).val • mooreSphereClass k x :=
  basis_biprod (modTwo k) _ _ (moore_basis k) (sphereTwo_basis k)

end StableHomotopy.Sanity.MooreModel

namespace StableHomotopy.Sanity.WedgeModel

/-- The field `𝔽₂` as a vector space over itself. -/
abbrev F2 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

/-- The homotopy category `K(𝔽₂)` of cochain complexes of `𝔽₂`-vector spaces. -/
abbrev KF2 : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)

/-- `𝔽₂` placed in cochain degree `0`, as a complex. -/
abbrev sphereComplex : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F2

/-- The sphere `𝕊 = 𝔽₂[0]` of `K(𝔽₂)`. -/
abbrev sphere : KF2 := (HomotopyCategory.quotient _ _).obj sphereComplex

/-- Cochain homology `H^i` on `K(𝔽₂)`, as `𝔽₂`-vector spaces. -/
abbrev cohomologyF2 (i : ℤ) : KF2 ⥤ ModuleCat.{0} (ZMod 2) :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) i

/-- Homology `H_k X = H^{-k}(X)` of `K(𝔽₂)`, as abelian groups. -/
abbrev homology (k : ℤ) : KF2 ⥤ AddCommGrpCat.{0} :=
  cohomologyF2 (-k) ⋙ forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat

/-- A node set `N` and an `𝔽₂`-linear isomorphism `M ≃ (N → 𝔽₂)` give an `𝔽₂`-basis of
`M` in the sense of `CellDiagram.basis`, the class of `x` being the preimage of `δₓ`. -/
theorem basis_of_linearEquiv {M : ModuleCat.{0} (ZMod 2)} {N : Type} [Fintype N] [DecidableEq N]
    (E : M ≃ₗ[ZMod 2] (N → ZMod 2)) :
    Function.Bijective fun c : N → ZMod 2 => ∑ x, (c x).val • E.symm (Pi.single x 1) := by
  have hf : (fun c : N → ZMod 2 => ∑ x, (c x).val • E.symm (Pi.single x 1)) = E.symm := by
    funext c
    simp_rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val, ← map_smul, ← map_sum]
    congr 1
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hf]
  exact E.symm.bijective

/-- `H^i 𝕊 ≃ (PLift (i = 0) → 𝔽₂)`: `𝔽₂` in degree `0`, zero elsewhere. -/
def sphereCohomologyEquiv (i : ℤ) :
    (cohomologyF2 i).obj sphere ≃ₗ[ZMod 2] (PLift (i = 0) → ZMod 2) := by
  by_cases h : i = 0
  · subst h
    have : Unique (PLift ((0 : ℤ) = 0)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
    exact (((HomotopyCategory.homologyFunctorFactors _ _ 0).app sphereComplex) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F2).toLinearEquiv.trans
        (LinearEquiv.funUnique (PLift ((0 : ℤ) = 0)) (ZMod 2) (ZMod 2)).symm
  · have : Subsingleton ((cohomologyF2 i).obj sphere) :=
      ModuleCat.subsingleton_of_isZero <|
        ((HomotopyCategory.homologyFunctorFactors _ _ i).app sphereComplex).isZero_iff.2 <|
          HomologicalComplex.isZero_single_obj_homology _ _ _ _ h
    have : IsEmpty (PLift (i = 0)) := ⟨fun x => h x.down⟩
    exact LinearEquiv.ofSubsingleton _ _

/-- `H^i(𝕊⟦n⟧) ≃ H^{n+i}(𝕊)` (Mathlib's shift sequence of homology on `K(𝔽₂)`). -/
def shiftCohomologyEquiv (n i : ℤ) :
    (cohomologyF2 i).obj (sphere⟦n⟧) ≃ₗ[ZMod 2] (cohomologyF2 (n + i)).obj sphere :=
  (((HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) 0).shiftIso
    n i (n + i) rfl).app sphere).toLinearEquiv

/-- `PLift p ≃ PLift q` for equivalent propositions. -/
def pliftEquiv {p q : Prop} (h : p ↔ q) : PLift p ≃ PLift q :=
  ⟨fun x => ⟨h.1 x.down⟩, fun y => ⟨h.2 y.down⟩, fun _ => rfl, fun _ => rfl⟩

/-- `H_k(Sⁿ) = H^{-k}(𝕊⟦n⟧) ≃ (PLift (k = n) → 𝔽₂)`. -/
def shiftSphereEquiv (n k : ℤ) :
    (cohomologyF2 (-k)).obj (sphere⟦n⟧) ≃ₗ[ZMod 2] (PLift (k = n) → ZMod 2) :=
  (shiftCohomologyEquiv n (-k)).trans <| (sphereCohomologyEquiv (n + -k)).trans <|
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (pliftEquiv (by omega))

/-- The wedge `S⁰ ∨ S¹ = 𝕊⟦0⟧ ⊞ 𝕊⟦1⟧` of `K(𝔽₂)`. -/
abbrev wedge01 : KF2 := sphere⟦(0 : ℤ)⟧ ⊞ sphere⟦(1 : ℤ)⟧

/-- The nodes of the cell diagram of `S⁰ ∨ S¹`: one in dimension `0`, one in dimension `1`. -/
abbrev WedgeNode (k : ℤ) : Type := PLift (k = 0) ⊕ PLift (k = 1)

/-- `H_k(S⁰ ∨ S¹) ≃ (WedgeNode k → 𝔽₂)`: homology takes the biproduct to the product. -/
def wedgeHomologyEquiv (k : ℤ) :
    (cohomologyF2 (-k)).obj wedge01 ≃ₗ[ZMod 2] (WedgeNode k → ZMod 2) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (cohomologyF2 (-k))
  (((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧)) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans <|
    ((shiftSphereEquiv 0 k).prodCongr (shiftSphereEquiv 1 k)).trans <|
      (LinearEquiv.sumArrowLequivProdArrow _ _ (ZMod 2) (ZMod 2)).symm

/-- The class of a node of `S⁰ ∨ S¹`: the generator of the summand `H_k(Sᵏ) = 𝔽₂`. -/
def wedgeClass (k : ℤ) (x : WedgeNode k) : (homology k).obj wedge01 :=
  (wedgeHomologyEquiv k).symm (Pi.single x 1)

/-- The components of `H_k(S⁰ ∨ S¹) ≃ (WedgeNode k → 𝔽₂)` are read off the two projections. -/
theorem wedgeHomologyEquiv_apply (k : ℤ) (w : (cohomologyF2 (-k)).obj wedge01) :
    wedgeHomologyEquiv k w =
      Sum.elim (shiftSphereEquiv 0 k ((cohomologyF2 (-k)).map biprod.fst w))
        (shiftSphereEquiv 1 k ((cohomologyF2 (-k)).map biprod.snd w)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (cohomologyF2 (-k))
  have h1 : ((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧) ≪≫
      ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.fst _ _ _) =
      (cohomologyF2 (-k)).map biprod.fst := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_fst,
      Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_fst]
  have h2 : ((cohomologyF2 (-k)).mapBiprod (sphere⟦(0 : ℤ)⟧) (sphere⟦(1 : ℤ)⟧) ≪≫
      ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.snd _ _ _) =
      (cohomologyF2 (-k)).map biprod.snd := by
    rw [Iso.trans_hom, Category.assoc, ← ModuleCat.biprodIsoProd_inv_comp_snd,
      Iso.hom_inv_id_assoc, Functor.mapBiprod_hom, biprod.lift_snd]
  funext z
  rcases z with z | z
  · exact congrArg (fun v => shiftSphereEquiv 0 k v z) (congrArg (fun f => f.hom w) h1)
  · exact congrArg (fun v => shiftSphereEquiv 1 k v z) (congrArg (fun f => f.hom w) h2)

/-- The bottom cell of `S⁰ ∨ S¹`: the class of `S⁰`, pushed in along `inl`, is the node class. -/
theorem map_inl_wedge :
    (cohomologyF2 (-0)).map (biprod.inl : sphere⟦(0 : ℤ)⟧ ⟶ wedge01)
      ((shiftSphereEquiv 0 0).symm fun _ => 1) = wedgeClass 0 (.inl ⟨rfl⟩) := by
  apply (wedgeHomologyEquiv 0).injective
  rw [wedgeHomologyEquiv_apply, wedgeClass, LinearEquiv.apply_symm_apply]
  funext z
  rcases z with ⟨hz⟩ | ⟨hz⟩
  · simp only [Sum.elim_inl, ← ModuleCat.comp_apply, ← Functor.map_comp, biprod.inl_fst,
      CategoryTheory.Functor.map_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
    rfl
  · exact absurd hz.down (by decide)

/-- The node classes of `S⁰ ∨ S¹` are nonzero. -/
theorem wedgeClass_ne_zero (k : ℤ) (x : WedgeNode k) : wedgeClass k x ≠ 0 := by
  rw [wedgeClass, ne_eq, LinearEquiv.map_eq_zero_iff]
  exact Pi.single_ne_zero_iff.2 one_ne_zero

/-- The top cell of `S⁰ ∨ S¹`: the node class in degree `1` is detected by `snd`. -/
theorem map_snd_wedge_ne_zero :
    (cohomologyF2 (-1)).map (biprod.snd : wedge01 ⟶ sphere⟦(1 : ℤ)⟧)
      (wedgeClass 1 (.inr ⟨rfl⟩)) ≠ 0 := by
  intro h0
  have h := congrFun (wedgeHomologyEquiv_apply 1 (wedgeClass 1 (.inr ⟨rfl⟩))) (.inr ⟨rfl⟩)
  rw [wedgeClass, LinearEquiv.apply_symm_apply] at h
  rw [wedgeClass] at h0
  simp only [Pi.single_eq_same, Sum.elim_inr] at h
  rw [h0, map_zero] at h
  exact one_ne_zero h

end StableHomotopy.Sanity.WedgeModel
