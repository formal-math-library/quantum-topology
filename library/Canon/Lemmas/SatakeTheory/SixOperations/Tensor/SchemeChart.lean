/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.PairSections
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.RegularDifferences

/-!
# The tensor product on a chart of a scheme

The results on a chart, for a bimodule over sheaves of rings on a scheme.  The conditions on the
bimodule are put in terms of the functions and the derivations of the chart, those on the resolved
module in terms of sections over small open sets.

## Main statements

* `SatakeTheory.SixOperations.exists_module_of_chart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite TensorProduct
  ClassicalLanglands DerivedGeometry
open ClassicalLanglands.DerivedTensor (ringStalk ringGerm moduleGerm moduleStalk)

namespace SatakeTheory.SixOperations

section Pairs

variable {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame A D n) (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) {U : Opens X} (m : T.carrier.obj (op U))

/-- The pairs of elements that act on `m` in the same way from both sides. -/
def actPairs {B : Type*} [Ring B] (β : B →+* R.obj.obj (op U)) (δ : D →+* S.obj.obj (op U)) :
    Subring (B × D) where
  carrier := {z | T.act (le_refl U) (MulOpposite.op (β z.1)) m = δ z.2 • m}
  mul_mem' {z w} hz hw := by
    change T.act (le_refl U) (MulOpposite.op (β (z.1 * w.1))) m = δ (z.2 * w.2) • m
    rw [map_mul β, MulOpposite.op_mul, map_mul (T.act (le_refl U)), map_mul δ, mul_smul]
    exact (congrArg _ hz).trans ((LinearMap.map_smul _ _ _).trans (congrArg _ hw))
  one_mem' := by
    change T.act (le_refl U) (MulOpposite.op (β 1)) m = δ 1 • m
    rw [map_one β, MulOpposite.op_one, map_one, map_one, one_smul]
    rfl
  add_mem' {z w} hz hw := by
    change T.act (le_refl U) (MulOpposite.op (β (z.1 + w.1))) m = δ (z.2 + w.2) • m
    rw [map_add β, MulOpposite.op_add, map_add (T.act (le_refl U)), map_add δ, add_smul]
    exact congrArg₂ (· + ·) hz hw
  zero_mem' := by
    change T.act (le_refl U) (MulOpposite.op (β 0)) m = δ 0 • m
    rw [map_zero β, MulOpposite.op_zero, map_zero, map_zero, zero_smul]
    rfl
  neg_mem' {z} hz := by
    change T.act (le_refl U) (MulOpposite.op (β (-z.1))) m = δ (-z.2) • m
    rw [map_neg β, MulOpposite.op_neg, map_neg, map_neg δ, neg_smul]
    exact congrArg (-·) hz

variable {T m}

/-- The diagonal pairs act on `m` in the same way from both sides if the functions and the
derivations of the frame do. -/
theorem act_diagonalPairs {β : D ⊗[k] D →+* R.obj.obj (op U)} {δ : D →+* S.obj.obj (op U)}
    (h₁ : ∀ f : A, T.act (le_refl U) (MulOpposite.op (β (Φ.coeff f ⊗ₜ 1))) m = δ (Φ.coeff f) • m)
    (h₂ : ∀ f : A, T.act (le_refl U) (MulOpposite.op (β (1 ⊗ₜ Φ.coeff f))) m = δ (Φ.coeff f) • m)
    (h₃ : ∀ i, T.act (le_refl U) (MulOpposite.op (β (Φ.biOp i))) m = δ (Φ.op i) • m)
    (z : Φ.diagonalPairs hk) :
    T.act (le_refl U) (MulOpposite.op (β (Φ.pairsFst hk z))) m = δ (Φ.pairsSnd hk z) • m := by
  refine (Subring.closure_le (t := actPairs T m β δ)).2 ?_ z.2
  rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
  · induction b using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add b b' hb hb' => rw [map_add]; exact add_mem hb hb'
    | tmul f g =>
      have hf : Φ.functionPair hk (f ⊗ₜ 1) ∈ actPairs T m β δ := by
        change T.act (le_refl U)
            (MulOpposite.op (β (DifferentialFrame.prodCoeff hk hk (f ⊗ₜ 1)))) m =
          δ (Φ.coeff (Algebra.TensorProduct.lmul' k (f ⊗ₜ 1))) • m
        rw [DifferentialFrame.prodCoeff_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul,
          mul_one, h₁]
      have hg : Φ.functionPair hk (1 ⊗ₜ g) ∈ actPairs T m β δ := by
        change T.act (le_refl U)
            (MulOpposite.op (β (DifferentialFrame.prodCoeff hk hk (1 ⊗ₜ g)))) m =
          δ (Φ.coeff (Algebra.TensorProduct.lmul' k (1 ⊗ₜ g))) • m
        rw [DifferentialFrame.prodCoeff_tmul, map_one, Algebra.TensorProduct.lmul'_apply_tmul,
          one_mul, h₂]
      have := mul_mem hf hg
      rwa [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  · exact h₃ i

end Pairs

variable {k A D : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame A D n) (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  (c : CoordinateSystem k A (Fin n)) (hc : ∀ i j, Φ.der i (c.coord j) = if i = j then 1 else 0)
  {X : Scheme.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X.toTopCat) S.obj R.obj) {U : Opens X} (m : T.carrier.obj (op U))
  {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
  (β : PairsHom k D (R₀.obj (op U))) (δ : D →+* S.obj.obj (op U))
  (M N : Type u) [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

variable {M N} in
/-- The map `ι` gives the sections over `W`, up to functions in `F` acting on both factors. -/
structure IsPairLocalisation {P : PresheafOfModules.{u} R₀} (ι : M ⊗[k] N →+ P.obj (op U))
    (F : Submonoid A) {W : Opens X} (hW : W ≤ U) : Prop where
  surj (p : P.obj (op W)) : ∃ s ∈ F, ∃ v, P.map (homOfLE hW).op (ι v) =
    R₀.map (homOfLE hW).op (β (Φ.coeff s ⊗ₜ Φ.coeff s)) • p
  inj (v : M ⊗[k] N) (hv : P.map (homOfLE hW).op (ι v) = 0) :
    ∃ s ∈ F, DifferentialFrame.externalEnd k D D M N (Φ.coeff s ⊗ₜ Φ.coeff s) v = 0

include hc in
/-- **The cohomology on a chart of a scheme.**  Let a section `m` of a bimodule `T` be a Koszul
section for the differences of the coordinates, acted on by functions and derivations in the same
way from both sides.  For a resolution `Q` of the sheaf of a presheaf `P` that comes from two
holonomic modules `M`, `N`, the cohomology of `T ⊗ Q` is given by a holonomic module, up to the
functions in `F x` at `x`. -/
theorem exists_module_of_chart [CharZero k] [Algebra.FiniteType k A]
    (h₁ : ∀ f : A, T.act (le_refl U) (MulOpposite.op (α.app (op U) (β (Φ.coeff f ⊗ₜ 1)))) m =
      δ (Φ.coeff f) • m)
    (h₂ : ∀ f : A, T.act (le_refl U) (MulOpposite.op (α.app (op U) (β (1 ⊗ₜ Φ.coeff f)))) m =
      δ (Φ.coeff f) • m)
    (h₃ : ∀ i, T.act (le_refl U) (MulOpposite.op (α.app (op U) (β (Φ.biOp i)))) m = δ (Φ.op i) • m)
    (hM : Φ.HasCharDimLE M n) (hN : Φ.HasCharDimLE N n)
    (P : PresheafOfModules.{u} R₀) (ι : M ⊗[k] N →+ P.obj (op U))
    (hι : ∀ E z, ι (DifferentialFrame.externalEnd k D D M N E z) = β E • ι z)
    {Q : CochainComplex (PresheafOfModules.{u} R.obj) ℤ}
    (ε : Q ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((PresheafOfModules.sheafification α).obj P).val) [QuasiIso ε]
    (hQ : ∀ p x, Projective ((moduleStalk R.obj x).obj (Q.X p)))
    (F : X → Submonoid A)
    (hgen : ∀ (x : X) (hx : x ∈ U) (t : T.RightStalk x),
      ∃ r : ringStalk R.obj ((𝟙 X.toTopCat :) x), t = MulOpposite.op r • T.rightGerm U x hx m)
    (hann : ∀ (x : X) (hx : x ∈ U) (r : ringStalk R.obj ((𝟙 X.toTopCat :) x)),
      MulOpposite.op r • T.rightGerm U x hx m = 0 → r ∈ ⨆ f : A,
        (AddMonoidHom.mulLeft (show ringStalk R.obj ((𝟙 X.toTopCat :) x) from
          ringGerm R.obj x U hx (α.app (op U) (β (Φ.coeff f ⊗ₜ 1 - 1 ⊗ₜ Φ.coeff f))))).range)
    (hreg : ∀ x ∈ U, ∀ V ≤ U, x ∈ V → ∃ (W : Opens X) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      AreRegularDifferences hk c β (R₀.map (homOfLE hW).op))
    (hloc : ∀ x ∈ U, ∀ V ≤ U, x ∈ V → ∃ (W : Opens X) (hW : W ≤ U), W ≤ V ∧ x ∈ W ∧
      IsPairLocalisation Φ β ι (F x) hW) (i : ℤ) :
    ∃ (W : ModuleCat.{u} D) (Λ : W →+
        (((T.sheafTensor.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).homology i).val.obj
          (op U)), Φ.HasCharDimLE W n ∧ (∀ P w, Λ (P • w) = δ P • Λ w) ∧
      (i < -(n : ℤ) → Subsingleton W) ∧ ∀ (x : X) (hx : x ∈ U),
        (∀ y, ∃ w, ∃ f ∈ F x,
          moduleGerm _ U x hx (Λ w) = ringGerm S.obj x U hx (δ (Φ.coeff f)) • y) ∧
        ∀ w, moduleGerm _ U x hx (Λ w) = 0 → ∃ f ∈ F x, Φ.coeff f • w = 0 := by
  obtain ⟨W, Λ, hW, hδ, hi, hΛ⟩ := exists_chartModule Φ hk c hc ((α.app (op U)).hom.comp β) δ
    M N hM hN (act_diagonalPairs Φ hk (β := (α.app (op U)).hom.comp β) h₁ h₂ h₃) ε hQ
    (sectionsMap α (β.comp (Φ.pairsFst hk)) P ι fun z v => hι (Φ.pairsFst hk z) v) i
  obtain ⟨e, he, hfix⟩ := exists_mul_sub_eq_sum c
  refine ⟨W, Λ, hW, hδ, hi, fun x hx => hΛ hx (F x) he ?_ ?_⟩
  · have e₁ : ∀ f : A, DifferentialFrame.prodCoeff hk hk (f ⊗ₜ 1 - 1 ⊗ₜ f) =
        Φ.coeff f ⊗ₜ 1 - 1 ⊗ₜ Φ.coeff f := fun f => by
      rw [map_sub, DifferentialFrame.prodCoeff_tmul, DifferentialFrame.prodCoeff_tmul, map_one]
    refine isKoszulAt_diagonal Φ hk c hc ((α.app (op U)).hom.comp β) hx (hgen x hx)
      (fun r hr => ?_) (fun j => ?_) hfix
    · have := hann x hx r hr
      simp only [← e₁] at this
      exact this
    · refine isRegularModulo_of_forall_exists α hx
        (fun l : {l // l < j} => β (DifferentialFrame.prodCoeff hk hk (c.diagonalDifference l.1)))
        (β (DifferentialFrame.prodCoeff hk hk (c.diagonalDifference j))) fun V hV hxV => ?_
      obtain ⟨W, hW, hWV, hxW, h⟩ := hreg x hx V hV hxV
      exact ⟨W, hW, hWV, hxW, h j⟩
  · refine bijectiveUpTo_sectionsMap α (β.comp (Φ.pairsFst hk)) P (L := Φ.diagonalObj hk M N) ι
      (fun z v => hι (Φ.pairsFst hk z) v) hx (((F x).map tmulSelf).map (Φ.diagonalFunctions hk))
      fun V hV hxV => ?_
    obtain ⟨W, hW, hWV, hxW, h⟩ := hloc x hx V hV hxV
    have hs : ∀ s ∈ F x, Φ.diagonalFunctions hk (s ⊗ₜ s) ∈
        ((F x).map tmulSelf).map (Φ.diagonalFunctions hk) := fun s hs =>
      Submonoid.mem_map_of_mem _ (Submonoid.mem_map_of_mem tmulSelf hs)
    refine ⟨W, hW, hWV, hxW, fun p => ?_, fun v hv => ?_⟩
    · obtain ⟨s, hsF, v, hv⟩ := h.surj p
      exact ⟨_, hs s hsF, v, hv⟩
    · obtain ⟨s, hsF, h0⟩ := h.inj v hv
      exact ⟨_, hs s hsF, h0⟩

end SatakeTheory.SixOperations
