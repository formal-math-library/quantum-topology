/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DiagonalPairs
import Canon.Lemmas.ClassicalLanglands.LocalFrame.DiagonalIdeal
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Pairing
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# The tensor product on a chart

Let `D` be a ring of operators with a frame over coordinates `xₗ` on `A`, acting on the sections of
a sheaf of rings `S` over an open set, with `D ⊗ D` acting on those of `R`.  If the differences
`xₗ ⊗ 1 - 1 ⊗ xₗ` form a Koszul sequence for a section `m` of an `(S, R)`-bimodule `T`, then the
cohomology of `T ⊗ Q`, for a resolution `Q` of a module whose stalks are those of an external
product of holonomic modules, is given by a holonomic module over `D`.

## Main statements

* `SatakeTheory.SixOperations.isKoszulAt_diagonal`
* `SatakeTheory.SixOperations.exists_chartModule`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct ClassicalLanglands
  DerivedGeometry
open ClassicalLanglands.DerivedTensor (ringStalk ringGerm stalkObj moduleGerm moduleStalk)

namespace SatakeTheory.SixOperations

variable {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame A D n) (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  (c : CoordinateSystem k A (Fin n)) (hc : ∀ i j, Φ.der i (c.coord j) = if i = j then 1 else 0)

/-- A function vanishing on the diagonal that is a unit off it, up to the coordinate differences. -/
theorem exists_mul_sub_eq_sum [Algebra.FiniteType k A] :
    ∃ e : A ⊗[k] A, Algebra.TensorProduct.lmul' k e = 0 ∧
      ∀ q, Algebra.TensorProduct.lmul' k q = 0 →
        ∃ z : Fin n → A ⊗[k] A, e * q - q = ∑ l, c.diagonalDifference l * z l := by
  obtain ⟨e, he, hidem, hspan⟩ := c.exists_diagonal_idempotent
  refine ⟨e, he, fun q hq => ?_⟩
  obtain ⟨p, hp, r, hr, rfl⟩ := Submodule.mem_sup.1 (hspan (RingHom.mem_ker.2 hq))
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  have : e * (p + b * e) - (p + b * e) ∈ Ideal.span (Set.range c.diagonalDifference) := by
    rw [show e * (p + b * e) - (p + b * e) = (e - 1) * p + b * (e * e - e) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hidem)
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  exact ⟨z, hz.symm.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _)⟩

/-- Combinations of the `q i` are fixed up to the `d l` if the `q i` are. -/
theorem exists_mul_sub_eq_sum_of_mem {B C ι κ : Type*} [CommRing B] [Ring C] [Fintype ι]
    (θ : B →+* C) {q : κ → B} {d : ι → B} {e : B}
    (h : ∀ i, ∃ z : ι → B, e * q i - q i = ∑ l, d l * z l) {r : C}
    (hr : r ∈ ⨆ i, (AddMonoidHom.mulLeft (θ (q i))).range) :
    ∃ z : ι → C, θ e * r - r = ∑ l, θ (d l) * z l := by
  induction hr using AddSubgroup.iSup_induction' with
  | hp i r hr =>
    obtain ⟨t, rfl⟩ := hr
    obtain ⟨z, hz⟩ := h i
    refine ⟨fun l => θ (z l) * t, ?_⟩
    simp only [AddMonoidHom.coe_mulLeft, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, ← hz,
      map_sub, sub_mul]
  | h1 => exact ⟨0, by simp⟩
  | hadd r r' _ _ hr hr' =>
    obtain ⟨z, hz⟩ := hr
    obtain ⟨z', hz'⟩ := hr'
    refine ⟨z + z', ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← hz, ← hz']
    abel

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) S.obj R.obj} {U : Opens X} {x : X}
  {m : T.carrier.obj (op U)} (β : D ⊗[k] D →+* R.obj.obj (op U)) (δ : D →+* S.obj.obj (op U))

/-- Functions on the product, as germs. -/
abbrev productGerm (hx : x ∈ U) : A ⊗[k] A →+* ringStalk R.obj x :=
  (ringGerm R.obj x U hx).comp (β.comp (DifferentialFrame.prodCoeff hk hk).toRingHom)

/-- The section `m` is a Koszul section for the differences of the coordinates, if they are regular
on the stalk of `R` and the differences of functions generate its annihilator. -/
theorem isKoszulAt_diagonal (hx : x ∈ U)
    (hgen : ∀ t : T.RightStalk x, ∃ r : ringStalk R.obj ((𝟙 X : X ⟶ X) x),
      t = MulOpposite.op r • T.rightGerm U x hx m)
    (hann : ∀ r : ringStalk R.obj ((𝟙 X : X ⟶ X) x), MulOpposite.op r • T.rightGerm U x hx m = 0 →
      (show ringStalk R.obj x from r) ∈ ⨆ f : A,
        (AddMonoidHom.mulLeft (productGerm Φ hk β hx (f ⊗ₜ 1 - 1 ⊗ₜ f))).range)
    (hreg : ∀ j : Fin n, IsRegularModulo
      (fun l : {l // l < j} => productGerm Φ hk β hx (c.diagonalDifference l.1))
      (productGerm Φ hk β hx (c.diagonalDifference j)))
    {e : A ⊗[k] A} (he : ∀ q, Algebra.TensorProduct.lmul' k q = 0 →
      ∃ z : Fin n → A ⊗[k] A, e * q - q = ∑ l, c.diagonalDifference l * z l) :
    IsKoszulAt T m (Φ.diagonalScalar hk c.coord hc) (β.comp (Φ.pairsFst hk))
      (Φ.diagonalFunctions hk e) hx where
  generates := hgen
  fixes r hr := exists_mul_sub_eq_sum_of_mem (productGerm Φ hk β hx)
    (fun f : A => he _ (by simp)) (hann r hr)
  regular := hreg

/-- The Koszul complex of `n` endomorphisms begins at most `n` degrees below the complex. -/
theorem isStrictlyGE_iteratedCone {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [HasZeroObject C] :
    ∀ (n : ℕ) (L : CochainComplex C ℤ) (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
      (b : ℤ) [L.IsStrictlyGE b], (CochainComplex.iteratedCone n L f h).IsStrictlyGE (b - n)
  | 0, L, _, _, b, _ => by simpa [CochainComplex.iteratedCone] using ‹L.IsStrictlyGE b›
  | n + 1, L, f, h, b, _ => by
    have := CochainComplex.isStrictlyGE_mappingCone (f 0) b b (b - 1)
    rw [show b - (n + 1 : ℕ) = b - 1 - n by push_cast; ring]
    exact isStrictlyGE_iteratedCone n _ _ _ (b - 1)

/-- The Koszul complex of `n` scalars on a module has no cohomology below `-n`. -/
theorem subsingleton_homology_scalarCone {Z : Type u} [Ring Z] (a : Fin n → Subring.center Z)
    (L : ModuleCat.{u} Z) {i : ℤ} (hi : i < -(n : ℤ)) :
    Subsingleton ((CochainComplex.scalarCone a
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L)).homology i) := by
  have := isStrictlyGE_iteratedCone n _ _ (fun j l => CochainComplex.scalarEnd_comm (a j) (a l)
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L)) 0
  exact ModuleCat.subsingleton_of_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (HomologicalComplex.ExactAt.of_isZero (CochainComplex.isZero_of_isStrictlyGE _ (0 - (n : ℤ)) i
      (by omega))))

/-- A map of modules over `Z` that gives the stalk up to scalars, with values in the sections. -/
theorem exists_germ_eq_and_smul_eq_zero {Z : Type u} [Ring Z] {τ : Z →+* S.obj.obj (op U)}
    {H : PresheafOfModules.{u} S.obj} {W : ModuleCat.{u} Z} (ψ : W ⟶ (sectionsOver τ).obj H)
    (hx : x ∈ U) {G : Submonoid Z} {η : Z} (hη : τ η = 0)
    (hψ : (∀ y, ∃ s ∈ G, ∃ v, (germOver τ hx).app H (ψ v) = s • y) ∧
      ∀ v, (germOver τ hx).app H (ψ v) = 0 → ∃ s ∈ G, s • η • v = s • v) :
    (∀ y : stalkObj H x, ∃ s ∈ G, ∃ v,
      moduleGerm H U x hx (ψ v) = ringGerm S.obj x U hx (τ s) • y) ∧
      ∀ v, moduleGerm H U x hx (ψ v) = 0 → ∃ s ∈ G, τ s • (show H.obj (op U) from ψ v) = 0 := by
  refine ⟨hψ.1, fun v hv => (hψ.2 v hv).imp fun s hs => ⟨hs.1, ?_⟩⟩
  have e : ψ (s • η • v) = 0 := by
    rw [map_smul, map_smul, smul_sectionsOver_eq_zero hη, smul_zero]
  exact (map_smul ψ.hom s v).symm.trans ((congrArg ψ hs.2.symm).trans e)

include Φ in
/-- The image of a map of modules over `Z`, as a module over a ring mapping to `Z`. -/
theorem exists_range {Z : Type u} [Ring Z] (η : D →+* Z) {τ : Z →+* S.obj.obj (op U)}
    (hδ : ∀ P, τ (η P) = δ P) {H : PresheafOfModules.{u} S.obj} {W : ModuleCat.{u} Z}
    (ψ : W ⟶ (sectionsOver τ).obj H)
    (hW : Φ.HasCharDimLE ((ModuleCat.restrictScalars η).obj W) n) :
    ∃ (V : ModuleCat.{u} D) (π : W →+ V) (Λ : V →+ H.obj (op U)), Φ.HasCharDimLE V n ∧
      Function.Surjective π ∧ Function.Injective Λ ∧ (∀ P w, Λ (P • w) = δ P • Λ w) ∧
      ∀ v, Λ (π v) = ψ v := by
  let ψ' := (ModuleCat.restrictScalars η).map ψ
  exact ⟨ModuleCat.of D ψ'.hom.range, ψ'.hom.rangeRestrict.toAddMonoidHom,
    ψ'.hom.range.subtype.toAddMonoidHom,
    hW.of_surjective ψ'.hom.rangeRestrict ψ'.hom.surjective_rangeRestrict,
    ψ'.hom.surjective_rangeRestrict, Subtype.val_injective,
    fun P w => congrArg (fun r => r • (show H.obj (op U) from w.1)) (hδ P), fun _ => rfl⟩

/-- The function `f ⊗ f`. -/
def tmulSelf : A →* A ⊗[k] A where
  toFun f := f ⊗ₜ f
  map_one' := Algebra.TensorProduct.one_def.symm
  map_mul' f g := (Algebra.TensorProduct.tmul_mul_tmul f g f g).symm

theorem exists_of_mem_map_tmulSelf {Z : Type*} [Ring Z] {φ : A ⊗[k] A →+* Z} {F : Submonoid A}
    {s : Z} (hs : s ∈ (F.map tmulSelf).map φ) : ∃ f ∈ F, φ (f ⊗ₜ f) = s := by
  obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hs
  exact ⟨f, hf, rfl⟩

section Modules

variable (M N : Type u) [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- **The cohomology on a chart.**  For a resolution `Q` of `E` with projective stalks, the Koszul
complex of the differences on the external product of two holonomic modules gives a holonomic module
over `D` inside the sections of the cohomology of `T ⊗ Q`. -/
theorem exists_chartModule [CharZero k] [Algebra.FiniteType k A] (hM : Φ.HasCharDimLE M n)
    (hN : Φ.HasCharDimLE N n)
    (hm : ∀ z : Φ.diagonalPairs hk, T.act (le_refl U) (MulOpposite.op (β (Φ.pairsFst hk z))) m =
      δ (Φ.pairsSnd hk z) • m)
    {Q : CochainComplex (PresheafOfModules.{u} R.obj) ℤ} {E : PresheafOfModules.{u} R.obj}
    (ε : Q ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj E) [QuasiIso ε]
    (hQ : ∀ p x, Projective ((moduleStalk R.obj x).obj (Q.X p)))
    (ν : Φ.diagonalObj hk M N ⟶ (sectionsOver (β.comp (Φ.pairsFst hk))).obj E) (i : ℤ) :
    ∃ (W : ModuleCat.{u} D) (Λ : W →+
        (((T.sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).homology i).val.obj
          (op U)), Φ.HasCharDimLE W n ∧ (∀ P w, Λ (P • w) = δ P • Λ w) ∧
      (i < -(n : ℤ) → Subsingleton W) ∧
      ∀ {x : X} (hx : x ∈ U) (F : Submonoid A) {e : A ⊗[k] A}, Algebra.TensorProduct.lmul' k e = 0 →
        IsKoszulAt T m (Φ.diagonalScalar hk c.coord hc) (β.comp (Φ.pairsFst hk))
          (Φ.diagonalFunctions hk e) hx →
        CochainComplex.BijectiveUpTo ((F.map tmulSelf).map (Φ.diagonalFunctions hk))
          (ν ≫ (germOver _ hx).app E) →
        (∀ y, ∃ w, ∃ f ∈ F, moduleGerm _ U x hx (Λ w) = ringGerm S.obj x U hx (δ (Φ.coeff f)) • y) ∧
          ∀ w, moduleGerm _ U x hx (Λ w) = 0 → ∃ f ∈ F, Φ.coeff f • w = 0 := by
  have ha : ∀ l, δ.comp (Φ.pairsSnd hk) (Φ.diagonalScalar hk c.coord hc l) = 0 := fun l =>
    (congrArg δ (Φ.pairsSnd_coordDifference hk c.coord l)).trans (map_zero δ)
  obtain ⟨ψ, hψ⟩ := exists_koszulComparison T (Φ.diagonalScalar hk c.coord hc)
    (σ := β.comp (Φ.pairsFst hk)) (τ := δ.comp (Φ.pairsSnd hk)) hm ha ε hQ ν i
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  have hdim := Φ.hasCharDimLE_homology_diagonalCone hk c.coord hc M N
    (g := fun l : Fin s.card => (s.equivFin.symm l).1)
    (by rw [Set.range_comp' Subtype.val, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
        exact hs) hM hN i
  obtain ⟨W, π, Λ, hW, hπ, hΛ, hδ, hψΛ⟩ := exists_range Φ δ (Φ.diagonalLift hk)
    (fun P => congrArg δ (Φ.pairsSnd_diagonalLift hk P)) ψ hdim
  refine ⟨W, Λ, hW, hδ, fun hi => ?_, fun {x} hx F e he hK hν => ?_⟩
  · have := subsingleton_homology_scalarCone (Φ.diagonalScalar hk c.coord hc)
      (Φ.diagonalObj hk M N) hi
    exact hπ.subsingleton
  · have hη : δ.comp (Φ.pairsSnd hk) (Φ.diagonalFunctions hk e) = 0 :=
      (congrArg (fun r => δ (Φ.coeff r)) he).trans ((congrArg δ (map_zero _)).trans (map_zero δ))
    have hτ : ∀ f : A, δ.comp (Φ.pairsSnd hk) (Φ.diagonalFunctions hk (f ⊗ₜ f)) =
        δ (Φ.coeff (f * f)) := fun f =>
      congrArg (fun r => δ (Φ.coeff r)) (Algebra.TensorProduct.lmul'_apply_tmul f f)
    have hcomm : ∀ s ∈ (F.map tmulSelf).map (Φ.diagonalFunctions hk),
        ∀ t ∈ (F.map tmulSelf).map (Φ.diagonalFunctions hk), Commute s t := by
      intro s hs t ht
      obtain ⟨f, -, rfl⟩ := exists_of_mem_map_tmulSelf hs
      obtain ⟨g, -, rfl⟩ := exists_of_mem_map_tmulSelf ht
      exact (Commute.all _ _).map (Φ.diagonalFunctions hk)
    have h := exists_germ_eq_and_smul_eq_zero ψ hx hη (hψ hx hcomm hη hK hν)
    refine ⟨fun y => ?_, fun w hw => ?_⟩
    · obtain ⟨s, hs, v, hv⟩ := h.1 y
      obtain ⟨f, hf, rfl⟩ := exists_of_mem_map_tmulSelf hs
      refine ⟨π v, f * f, mul_mem hf hf, ?_⟩
      rw [hψΛ, hv, hτ]
    · obtain ⟨v, rfl⟩ := hπ w
      rw [hψΛ] at hw
      obtain ⟨s, hs, h0⟩ := h.2 v hw
      obtain ⟨f, hf, rfl⟩ := exists_of_mem_map_tmulSelf hs
      refine ⟨f * f, mul_mem hf hf, hΛ ?_⟩
      rw [hδ, hψΛ, map_zero, ← hτ]
      exact h0

end Modules

end SatakeTheory.SixOperations
