import Canon.Lemmas.TensorCat.PointedDualCoend
import Canon.Lemmas.TensorCat.PointedFiberMonoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Pairings of the coend of a pointed category

The coend `∫ X ⊗ X∨` of the pointed category of a bicharacter on `G` with scalars in `R` is, in
`R`-modules, the free module on `G`.  A function `c : G → G → R` gives the pairing
`δ_x ⊗ δ_y ↦ c x y` of this module with itself.

* `TensorCat.Pointed.pairingForm c`, `TensorCat.Pointed.pairingHom c`: the bilinear form and
  the morphism `F ⊗ F ⟶ 𝟙` of `R`-modules of the function `c`.
* `TensorCat.Pointed.tensorHom_lsingle_comp_pairingHom`: its composite with two basis vectors is
  the image, under the monoidal functor to modules, of any morphism of the pointed category
  with scalar `c x y`.
* `TensorCat.Pointed.pairingHom_ext`: the tensor products of two basis vectors are jointly
  epimorphic.
* `TensorCat.whiskerRight_comp_ofHom_lift_eq_zero_iff` and the lemmas that follow: the kernel of
  a bilinear form is the largest submodule that its pairing kills in the first variable, and a
  morphism of modules is a cokernel of an injective one exactly when it is surjective with
  kernel the image.
* `TensorCat.exists_isColimit_cokernelCofork_mkQ`: the projection to the quotient by a submodule
  is a cokernel of its inclusion.
* `TensorCat.Pointed.ker_pairingForm_one`, `TensorCat.Pointed.ker_pairingForm_bicharThree`: the
  kernel of the form with all values `1` is the kernel of the sum of the coefficients, and the
  form `δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)` of the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7` has
  kernel zero.
-/

universe u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory Limits

section Form

variable {J R : Type u} [CommRing R]

/-- The bilinear form on the free module on `J` with `⟨δ_x, δ_y⟩ = c x y`. -/
noncomputable def pairingForm (c : J → J → R) : (J →₀ R) →ₗ[R] (J →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun x => Finsupp.linearCombination R (c x)

/-- The value of the form on two multiples of basis vectors. -/
theorem pairingForm_single_single (c : J → J → R) (x y : J) (r s : R) :
    pairingForm c (Finsupp.single x r) (Finsupp.single y s) = r * (s * c x y) := by
  simp [pairingForm]

/-- The pairing `F ⊗ F ⟶ 𝟙` of `R`-modules with `δ_x ⊗ δ_y ↦ c x y`, on the free module `F` on
`J`. -/
noncomputable def pairingHom (c : J → J → R) :
    ModuleCat.of R (J →₀ R) ⊗ ModuleCat.of R (J →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R) :=
  ModuleCat.ofHom (TensorProduct.lift (pairingForm c))

/-- The pairing on pure tensors is the bilinear form. -/
theorem pairingHom_tmul (c : J → J → R) (v w : J →₀ R) :
    (pairingHom c).hom (v ⊗ₜ[R] w) = pairingForm c v w :=
  rfl

/-- The value of the form on a vector and a basis vector. -/
theorem pairingForm_apply_single [Fintype J] (c : J → J → R) (v : J →₀ R) (y : J) :
    pairingForm c v (Finsupp.single y 1) = ∑ x, v x * c x y := by
  rw [pairingForm, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    LinearMap.sum_apply]
  simp

/-- The form with all values `1` is the product of the sums of the coefficients. -/
theorem pairingForm_one (v w : J →₀ R) :
    pairingForm (fun _ _ => (1 : R)) v w =
      Finsupp.linearCombination R (fun _ : J => (1 : R)) v *
        Finsupp.linearCombination R (fun _ : J => (1 : R)) w := by
  simp [pairingForm, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]

/-- The kernel of the form with all values `1` is the kernel of the sum of the
coefficients. -/
theorem ker_pairingForm_one [Nonempty J] :
    LinearMap.ker (pairingForm fun _ _ : J => (1 : R)) =
      LinearMap.ker (Finsupp.linearCombination R fun _ : J => (1 : R)) := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h (Finsupp.single (Classical.arbitrary J) 1)
    rw [pairingForm_one] at h1
    simpa using h1
  · intro h
    refine LinearMap.ext fun w => ?_
    rw [pairingForm_one, h, zero_mul, LinearMap.zero_apply]

/-- The sum of the coefficients is a surjective linear form on the free module on a nonempty
set. -/
theorem surjective_linearCombination_one [Nonempty J] :
    Function.Surjective (Finsupp.linearCombination R fun _ : J => (1 : R)) := fun r =>
  ⟨Finsupp.single (Classical.arbitrary J) r, by simp⟩

end Form

section Legs

variable {G J R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

/-- The pairing of the function `c`, composed with two basis vectors `δ_x'` and `δ_y'`, is the
image under the monoidal functor to `R`-modules of any morphism `X ⊗ X∨ ⊗ Y ⊗ Y∨ ⟶ 𝟙` of the
pointed category whose scalar is `c x' y'`. -/
theorem tensorHom_lsingle_comp_pairingHom (c : J → J → R) (X Y : Pointed b) (x' y' : J)
    (t : (X ⊗ (ᘁX : Pointed b)) ⊗ (Y ⊗ (ᘁY : Pointed b)) ⟶ 𝟙_ (Pointed b))
    (ht : scalar t = c x' y') :
    ((ModuleCat.ofHom (Finsupp.lsingle x') :
          (fiber b).obj (X ⊗ (ᘁX : Pointed b)) ⟶ ModuleCat.of R (J →₀ R)) ⊗ₘ
        (ModuleCat.ofHom (Finsupp.lsingle y') :
          (fiber b).obj (Y ⊗ (ᘁY : Pointed b)) ⟶ ModuleCat.of R (J →₀ R))) ≫ pairingHom c =
      Functor.LaxMonoidal.μ (fiber b) (X ⊗ (ᘁX : Pointed b)) (Y ⊗ (ᘁY : Pointed b)) ≫
        (fiber b).map t ≫ Functor.OplaxMonoidal.η (fiber b) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (r : R) (s : R) => ?_
  change pairingForm c (Finsupp.single x' r) (Finsupp.single y' s) = scalar t * (r * s)
  rw [pairingForm_single_single, ht]
  ring

/-- The tensor products of two basis vectors of the free module on `G` are jointly
epimorphic: two morphisms out of `F ⊗ F` that agree on them are equal. -/
theorem pairingHom_ext {Z : ModuleCat.{u} R}
    {a a' : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ Z}
    (h : ∀ X Y : Pointed b,
      ((ModuleCat.ofHom (Finsupp.lsingle X.deg) :
            (fiber b).obj (X ⊗ (ᘁX : Pointed b)) ⟶ ModuleCat.of R (G →₀ R)) ⊗ₘ
          (ModuleCat.ofHom (Finsupp.lsingle Y.deg) :
            (fiber b).obj (Y ⊗ (ᘁY : Pointed b)) ⟶ ModuleCat.of R (G →₀ R))) ≫ a =
        ((ModuleCat.ofHom (Finsupp.lsingle X.deg) :
            (fiber b).obj (X ⊗ (ᘁX : Pointed b)) ⟶ ModuleCat.of R (G →₀ R)) ⊗ₘ
          (ModuleCat.ofHom (Finsupp.lsingle Y.deg) :
            (fiber b).obj (Y ⊗ (ᘁY : Pointed b)) ⟶ ModuleCat.of R (G →₀ R))) ≫ a') :
    a = a' := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (v : G →₀ R) (w : G →₀ R) => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp [TensorProduct.zero_tmul]
  | add v₁ v₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
  | single x r =>
    induction w using Finsupp.induction_linear with
    | zero => simp [TensorProduct.tmul_zero]
    | add w₁ w₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
    | single y s =>
      exact congrArg (fun p : (fiber b).obj ((⟨x⟩ : Pointed b) ⊗ (ᘁ(⟨x⟩ : Pointed b) : Pointed b)) ⊗
          (fiber b).obj ((⟨y⟩ : Pointed b) ⊗ (ᘁ(⟨y⟩ : Pointed b) : Pointed b)) ⟶ Z =>
        p.hom ((r : R) ⊗ₜ[R] (s : R))) (h ⟨x⟩ ⟨y⟩)

end Legs

section Examples

/-- The form `δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)` of the bicharacter `b(x, y) = 2 ^ (x y)` on `ℤ/3`
with values in `ℤ/7` has kernel zero: its matrix has the rows `(1, 1, 1)`, `(1, 2, 4)` and
`(1, 4, 2)`, with determinant `-8`. -/
theorem ker_pairingForm_bicharThree :
    LinearMap.ker (pairingForm fun x y : ZMod 3 =>
      ((bicharThree.toFun (-x) y : (ZMod 7)ˣ) : ZMod 7) * (bicharThree.toFun y (-x) : (ZMod 7)ˣ)) =
        ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have key : ∀ y : ZMod 3, ∑ x : ZMod 3, v x *
      (((bicharThree.toFun (-x) y : (ZMod 7)ˣ) : ZMod 7) *
        (bicharThree.toFun y (-x) : (ZMod 7)ˣ)) = 0 := by
    intro y
    have h1 := pairingForm_apply_single (fun x y : ZMod 3 =>
      ((bicharThree.toFun (-x) y : (ZMod 7)ˣ) : ZMod 7) * (bicharThree.toFun y (-x) : (ZMod 7)ˣ))
      v y
    rw [hv, LinearMap.zero_apply] at h1
    exact h1.symm
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have e : ∀ a b c : ZMod 7,
      a * (((bicharThree.toFun (-0) 0 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 0 (-0) : (ZMod 7)ˣ)) +
        b * (((bicharThree.toFun (-1) 0 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 0 (-1) : (ZMod 7)ˣ)) +
        c * (((bicharThree.toFun (-2) 0 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 0 (-2) : (ZMod 7)ˣ)) = 0 →
      a * (((bicharThree.toFun (-0) 1 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 1 (-0) : (ZMod 7)ˣ)) +
        b * (((bicharThree.toFun (-1) 1 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 1 (-1) : (ZMod 7)ˣ)) +
        c * (((bicharThree.toFun (-2) 1 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 1 (-2) : (ZMod 7)ˣ)) = 0 →
      a * (((bicharThree.toFun (-0) 2 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 2 (-0) : (ZMod 7)ˣ)) +
        b * (((bicharThree.toFun (-1) 2 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 2 (-1) : (ZMod 7)ˣ)) +
        c * (((bicharThree.toFun (-2) 2 : (ZMod 7)ˣ) : ZMod 7) *
          (bicharThree.toFun 2 (-2) : (ZMod 7)ˣ)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
    decide
  erw [Fin.sum_univ_three] at h0 h1 h2
  obtain ⟨ha, hb, hc⟩ := e _ _ _ h0 h1 h2
  ext x
  fin_cases x
  · exact ha
  · exact hb
  · exact hc

/-- The difference of two basis vectors of the free module on `ℤ/2` or `ℤ/3` over `ℤ/7` is a
nonzero vector with sum of coefficients zero. -/
theorem single_sub_single_mem_ker (n : ℕ) [NeZero n] [Fact (1 < n)] :
    (Finsupp.single (0 : ZMod n) (1 : ZMod 7) - Finsupp.single (1 : ZMod n) 1) ∈
        LinearMap.ker (Finsupp.linearCombination (ZMod 7) fun _ : ZMod n => (1 : ZMod 7)) ∧
      (Finsupp.single (0 : ZMod n) (1 : ZMod 7) - Finsupp.single (1 : ZMod n) 1) ≠ 0 := by
  refine ⟨by simp, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h (0 : ZMod n)
  have hne : (1 : ZMod n) ≠ 0 := by
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (Fact.out : 1 < n).ne'
    exact one_ne_zero
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero,
    Finsupp.zero_apply] at h1
  exact absurd h1 (by decide)

end Examples

end Pointed

/-! ### The annihilator of a bilinear form, in the category of modules -/

section Annihilator

open CategoryTheory MonoidalCategory Limits

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F] (B : F →ₗ[R] F →ₗ[R] R)

/-- The pairing `F ⊗ F ⟶ 𝟙` of a bilinear form `B` kills a morphism `j : K ⟶ F` in the first
variable exactly when `j` takes its values in the kernel of `B`. -/
theorem whiskerRight_comp_ofHom_lift_eq_zero_iff {K : ModuleCat.{u} R}
    (j : K ⟶ ModuleCat.of R F) :
    j ▷ ModuleCat.of R F ≫ (ModuleCat.ofHom (TensorProduct.lift B) :
        ModuleCat.of R F ⊗ ModuleCat.of R F ⟶ 𝟙_ (ModuleCat.{u} R)) = 0 ↔
      ∀ k : K, B (j.hom k) = 0 := by
  constructor
  · intro h k
    refine LinearMap.ext fun w => ?_
    exact congrArg (fun p : K ⊗ ModuleCat.of R F ⟶ 𝟙_ (ModuleCat.{u} R) => p.hom (k ⊗ₜ[R] w)) h
  · intro h
    refine ModuleCat.MonoidalCategory.tensor_ext fun k w => ?_
    exact LinearMap.congr_fun (h k) w

/-- The inclusion of the kernel of a bilinear form is a monomorphism of modules. -/
theorem mono_ofHom_ker_subtype : Mono (ModuleCat.ofHom (LinearMap.ker B).subtype) :=
  (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)

/-- The pairing of a bilinear form kills the kernel of the form in the first variable. -/
theorem ofHom_ker_subtype_whiskerRight_comp :
    ModuleCat.ofHom (LinearMap.ker B).subtype ▷ ModuleCat.of R F ≫
        (ModuleCat.ofHom (TensorProduct.lift B) :
          ModuleCat.of R F ⊗ ModuleCat.of R F ⟶ 𝟙_ (ModuleCat.{u} R)) = 0 :=
  (whiskerRight_comp_ofHom_lift_eq_zero_iff B _).2 fun k => k.2

/-- A morphism that the pairing of a bilinear form kills in the first variable factors through
the kernel of the form. -/
theorem exists_comp_ofHom_ker_subtype {K : ModuleCat.{u} R} (j : K ⟶ ModuleCat.of R F)
    (hj : j ▷ ModuleCat.of R F ≫ (ModuleCat.ofHom (TensorProduct.lift B) :
      ModuleCat.of R F ⊗ ModuleCat.of R F ⟶ 𝟙_ (ModuleCat.{u} R)) = 0) :
    ∃ l : K ⟶ ModuleCat.of R (LinearMap.ker B),
      l ≫ ModuleCat.ofHom (LinearMap.ker B).subtype = j :=
  ⟨ModuleCat.ofHom (j.hom.codRestrict (LinearMap.ker B)
    ((whiskerRight_comp_ofHom_lift_eq_zero_iff B j).1 hj)), ModuleCat.hom_ext (by ext; rfl)⟩

end Annihilator

section Cokernel

open CategoryTheory Limits

variable {R : Type u} [CommRing R] {K F f : ModuleCat.{u} R}

/-- A surjective morphism of modules whose kernel is the image of `j` is a cokernel of `j`. -/
theorem nonempty_isColimit_cokernelCofork_of_range_eq_ker (j : K ⟶ F) (p : F ⟶ f)
    (hp : Function.Surjective p.hom) (hk : LinearMap.range j.hom = LinearMap.ker p.hom)
    (w : j ≫ p = 0) : Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  have hE : Epi p := (ModuleCat.epi_iff_surjective _).2 hp
  exact ⟨@ShortComplex.Exact.gIsCokernel _ _ _ _ _
    (ShortComplex.Exact.moduleCat_of_range_eq_ker j p hk) hE⟩

/-- A cokernel of a morphism `j` of modules is surjective, and its kernel is the image of
`j`. -/
theorem surjective_and_range_eq_ker_of_isColimit_cokernelCofork (j : K ⟶ F) (p : F ⟶ f)
    (w : j ≫ p = 0) (h : IsColimit (CokernelCofork.ofπ p w)) :
    Function.Surjective p.hom ∧ LinearMap.range j.hom = LinearMap.ker p.hom := by
  have hE : Epi p := epi_of_isColimit_cofork h
  exact ⟨(ModuleCat.epi_iff_surjective _).1 hE,
    ((ShortComplex.mk j p w).exact_of_g_is_cokernel h).moduleCat_range_eq_ker⟩

/-- The projection to the quotient by a submodule is a cokernel of the inclusion of the
submodule. -/
theorem exists_isColimit_cokernelCofork_mkQ {F : Type u} [AddCommGroup F] [Module R F]
    (N : Submodule R F) :
    ∃ w : ModuleCat.ofHom N.subtype ≫ ModuleCat.ofHom N.mkQ = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (ModuleCat.ofHom N.mkQ) w)) := by
  have w : ModuleCat.ofHom N.subtype ≫ ModuleCat.ofHom N.mkQ = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun n => (Submodule.Quotient.mk_eq_zero N).2 n.2)
  exact ⟨w, nonempty_isColimit_cokernelCofork_of_range_eq_ker _ _ (Submodule.mkQ_surjective N)
    (by simp) w⟩

end Cokernel

end TensorCat
