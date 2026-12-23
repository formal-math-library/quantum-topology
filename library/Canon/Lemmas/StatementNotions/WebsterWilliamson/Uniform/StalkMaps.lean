import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Independent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ProductEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion

/-!
# The fixed elements of the stalks detect maps

A map with coefficients in the algebraic closure between uniform Weil sheaves is zero, if it kills
the elements of the stalks at the points over finite fields that the transition maps fix.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_torsion`: maps that kill the fixed elements.
* `WebsterWilliamson.eq_zero_of_largeStalk`: maps between uniform Weil sheaves.
-/

open CategoryTheory Limits Opposite TensorProduct Idempotents

noncomputable section

namespace WebsterWilliamson

theorem productMap_limitProduct {O : Type} [CommRing O]
    {A B : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} (f : A ⟶ B)
    (y : (limit A.a : ModuleCat O)) :
    productMap f.f (limitProduct A y) = limitProduct B (limMap f.f y) :=
  funext fun m ↦ congr($(limMap_π f.f (op m.down)) y).symm

section Abstract

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {M : Type} [Monoid M]

theorem map_sum_smul_hom_apply {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (H : D ⥤ Rep.{1} K M) [H.Additive] [H.Linear K] {X Y : D} {ι : Type*} [Fintype ι]
    (b : ι → K) (f : ι → (X ⟶ Y)) (w : H.obj X) :
    (H.map (∑ i, b i • f i)).hom w = ∑ i, b i • (H.map (f i)).hom w := by
  rw [H.map_sum, Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
  simp only [H.map_smul]
  rfl

variable {C : Type*} [Category* C] [Preadditive C] [Linear O C]

/-- If a map with extended coefficients kills the elements that a member of the monoid fixes, then
so does its value at the elements of the original module. -/
theorem sum_tmul_eq_zero {F : C ⥤ Rep.{1} O M}
    {H : Karoubi (ScalarExtension O K C) ⥤ Rep.{1} K M} [H.Additive] [H.Linear K]
    (e : (ScalarExtension.of O K C ⋙ toKaroubi _) ⋙ H ≅ F ⋙ extendRep O K M)
    {V W : C} {ι : Type*} [Fintype ι] (b : ι → K) (q : ι → (V ⟶ W)) {m : M} {u : F.obj V}
    (hu : (F.obj V).ρ m u = u) (h : ∀ v : H.obj ((ScalarExtension.of O K C ⋙ toKaroubi _).obj V),
      (H.obj _).ρ m v = v →
        (H.map (∑ i, b i • (ScalarExtension.of O K C ⋙ toKaroubi _).map (q i))).hom v = 0) :
    ∑ i, b i ⊗ₜ[O] (F.map (q i)).hom u = 0 := by
  have key (i : ι) : (H.map ((ScalarExtension.of O K C ⋙ toKaroubi _).map (q i))).hom
      ((e.inv.app V).hom ((1 : K) ⊗ₜ[O] u)) =
        (e.inv.app W).hom ((1 : K) ⊗ₜ[O] (F.map (q i)).hom u) :=
    congr(($(e.inv.naturality (q i))).hom ((1 : K) ⊗ₜ[O] u)).symm
  have h₁ := h ((e.inv.app V).hom ((1 : K) ⊗ₜ[O] u)) <|
    ((e.inv.app V).hom.isIntertwining _ _ m _).symm.trans
      (congrArg (fun u ↦ (e.inv.app V).hom ((1 : K) ⊗ₜ[O] u)) hu)
  rw [map_sum_smul_hom_apply] at h₁
  have h₂ : (e.inv.app W).hom (∑ i, b i ⊗ₜ[O] (F.map (q i)).hom u) = 0 := by
    refine (map_sum (e.inv.app W).hom.toLinearMap _ _).trans (Eq.trans ?_ h₁)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [key]
    refine Eq.trans ?_ ((e.inv.app W).hom.toLinearMap.map_smul (b i) _)
    exact congrArg _ ((smul_tmul' ..).trans (congrArg (· ⊗ₜ _) (mul_one _))).symm
  exact (congr(($(e.inv_hom_id_app W)).hom _)).symm.trans
    ((congrArg (e.hom.app W).hom h₂).trans (map_zero _))

/-- Every map with extended coefficients is a combination of finitely many maps, which are torsion
on the elements that a member of the monoid fixes, if the given map kills these elements. -/
theorem ScalarExtension.exists_torsion [IsDomain O] [IsPrincipalIdealRing O] [FaithfulSMul O K]
    [Module.Flat O K] (hK : IsField K) {V W : C}
    (g : (ScalarExtension.of O K C ⋙ toKaroubi _).obj V ⟶
      (ScalarExtension.of O K C ⋙ toKaroubi _).obj W) :
    ∃ (r : ℕ) (q : Fin r → (V ⟶ W)), ((∀ i, (ScalarExtension.of O K C).map (q i) = 0) → g = 0) ∧
      ∀ (F : C ⥤ Rep.{1} O M) (H : Karoubi (ScalarExtension O K C) ⥤ Rep.{1} K M) [H.Additive]
        [H.Linear K] (_ : (ScalarExtension.of O K C ⋙ toKaroubi _) ⋙ H ≅ F ⋙ extendRep O K M)
        (m : M), (∀ v, (H.obj _).ρ m v = v → (H.map g).hom v = 0) → ∀ u, (F.obj V).ρ m u = u →
          ∀ i, ∃ s : O, s ≠ 0 ∧ s • (F.map (q i)).hom u = 0 := by
  let := hK.toField
  obtain ⟨g, rfl⟩ := (toKaroubi _).map_surjective g
  obtain ⟨r, b, q, hb, hg⟩ := exists_sum_tmul_eq (O := O) (K := K) (Q := V ⟶ W) g
  have hg' : (toKaroubi _).map g =
      ∑ i, b i • (ScalarExtension.of O K C ⋙ toKaroubi _).map (q i) := by
    have h₁ : g = ∑ i, b i • (ScalarExtension.of _ _ _).map (q i) := by
      refine hg.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact congrArg (ScalarExtension.homMk · (q i)) (mul_one _).symm
    rw [h₁, Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (toKaroubi _).map_smul _ _
  rw [hg']
  refine ⟨r, q, fun h ↦ Finset.sum_eq_zero fun i _ ↦ ?_, fun F H _ _ e m h u hu i ↦
    exists_smul_eq_zero_of_sum_tmul hb (sum_tmul_eq_zero e b q hu h) i⟩
  rw [Functor.comp_map, h i, Functor.map_zero, smul_zero]

end Abstract

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- Let `g` be a map with coefficients in the algebraic closure between uniform Weil sheaves, the
first one with nearly adic stalks. If `g` kills the elements of the stalks at the points over finite
fields that the transition maps fix, then it is zero. -/
theorem eq_zero_of_largeStalk (hx : IsAtlas x) {V W : WeilSystem S F (IntegerRing E)}
    (hV : uniformSystem S F _ V) (hV' : ∀ P : GeometricPoint S F,
      IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj V))
    (hW : uniformSystem S F _ W) (g : (ScalarExtension.of _ (AlgebraicClosure ℚ_[ℓ]) _ ⋙
      toKaroubi _).obj V ⟶ (ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj W)
    (h : ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
      ∀ v : (largeStalk E f).obj ((ScalarExtension.of _ _ _ ⋙ toKaroubi _).obj V),
        ((largeStalk E f).obj _).ρ (1, .ofAdd 1) v = v → ((largeStalk E f).map g).hom v = 0) :
    g = 0 := by
  have := flat_algebraicClosure (E := E)
  obtain ⟨r, q, hg, key⟩ := ScalarExtension.exists_torsion
    (M := Multiplicative ℕ × Multiplicative ℕ) (Field.toIsField (AlgebraicClosure ℚ_[ℓ])) g
  refine hg fun i ↦ ScalarExtension.of_map_eq_zero_iff_exists_pow.2 <|
    exists_smul_eq_zero_of_isUniform hV hW hx (q i) fun P n f hn ↦ ?_
  let A := (systemStalk f).obj V
  have hA : IsNearlyAdic (ℓ : IntegerRing E) A.a := hV' P
  obtain ⟨N, hN⟩ := hA.exists_pow_smul_eq_zero ((systemStalk f).map (q i)).f fun y ↦ by
    have hu : productShift A (limitProduct A y) = limitProduct A y := by
      simpa [sub_eq_zero] using (exact_limitProduct _).2 ⟨y, rfl⟩
    obtain ⟨s, hs, hs'⟩ := key (systemStalk f ⋙ productRep _) (largeStalk E f) (largeStalkIso E f)
      (1, .ofAdd 1) (h P n f hn) (limitProduct A y)
      (congr($(productRep_ρ.2) (limitProduct A y)).trans hu) i
    have h₁ : s • productMap ((systemStalk f).map (q i)).f (limitProduct A y) = 0 := hs'
    rw [productMap_limitProduct, ← map_smul] at h₁
    obtain ⟨c, t, ht⟩ := exists_dvd_pow E hs
    exact ⟨c, by rw [ht, mul_comm, mul_smul, injective_limitProduct (h₁.trans (map_zero _).symm),
      smul_zero]⟩
  refine ⟨N, fun m ↦ ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (IntegerRing E), Nat.cast_pow]
  exact congr(($hN).app m)

end WebsterWilliamson
