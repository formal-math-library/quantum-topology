import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartRestriction
import Canon.Lemmas.MainEquivalence.DirectImages.SupportCharts

/-!
# Local points over a prestack

Let a crystal on `T × Spec R` be given by a crystal `F` on a prestack `W`, locally on the reduced
schemes over `T`.  A local point of a covector of `Spec R` then comes from a chart `Spec P × Spec R`
with a crystal that is zero off a closed part, where it is given by `F`.  Conversely, near a smooth
open part of the support, where the crystal is a twist of `F`, there are such charts for all
extensions of the crystal by zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_isValueAlong_of_mem_localPoints`: local points.
* `SatakeTheory.MainEquivalence.exists_isTwistAlong`: the smooth part of the support.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral
open LanglandsStatement (testScheme testHom)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Products of smooth schemes are smooth. -/
theorem smooth_tensor_testScheme (C : Over (Spec (CommRingCat.of k))) [Smooth C.hom]
    (R : CommAlgCat.{u} k) [Algebra.Smooth k R] : Smooth (C ⊗ testScheme R).hom := by
  have hR : Smooth (testScheme R).hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 inferInstance)
  exact inferInstanceAs (Smooth (Limits.pullback.fst C.hom (testScheme R).hom ≫ C.hom))

/-- Products of separated schemes are separated. -/
theorem isSeparated_tensor_testScheme (C : Over (Spec (CommRingCat.of k))) [IsSeparated C.hom]
    (R : CommAlgCat.{u} k) : IsSeparated (C ⊗ testScheme R).hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.fst C.hom (testScheme R).hom ≫ C.hom))

/-- A point of `V × Spec R` in a chart. -/
theorem lift_testHom_whiskerRight {P B R K : CommAlgCat.{u} k}
    {C V : Over (Spec (CommRingCat.of k))} {f : B} {q : P ⟶ awayAlgebra f} {j : testScheme P ⟶ C}
    {m : testScheme B ⟶ V} {i : V ⟶ C} (h : testHom q ≫ j = testHom (toAway f) ≫ m ≫ i) {t : B ⟶ K}
    {ρ : awayAlgebra f ⟶ K} (hρ : toAway f ≫ ρ = t) {v : testScheme K ⟶ V ⊗ testScheme R}
    (ht : testHom t ≫ m = v ≫ fst _ _) {z : R ⟶ K} (hz : v ≫ snd _ _ = testHom z) :
    lift (testHom ρ ≫ testHom q) (testHom z) ≫ j ▷ testScheme R = v ≫ i ▷ testScheme R := by
  have h₁ : testHom (toAway f ≫ ρ) = testHom ρ ≫ testHom (toAway f) :=
    (algSpec (CommRingCat.of k)).map_comp _ _
  rw [lift_whiskerRight, Category.assoc, h, ← Category.assoc, ← h₁, hρ, reassoc_of% ht]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) ((lift_snd _ _).trans (by simp [hz]))

variable [CharZero k] {W : ClassicalPrestack k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F}
  {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {T : Over (Spec (CommRingCat.of k))} {S : Set T.left}
  (hS : IsClosed S) {E : SchemeCrystals (T ⊗ testScheme R)} {γ : A →ₐ[k] End E}
  (hE : vanishesOff (T ⊗ testScheme R) ((fst T (testScheme R)).left ⁻¹' S) E) {x : W.obj}
  [IsDomain (W.p.obj x)] (hx : IsField (W.p.obj x)) {χ : A →ₐ[k] W.p.obj x} {z : R ⟶ W.p.obj x}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme R)) (testHom z)}
  {s : testScheme (W.p.obj x) ⟶ T ⊗ testScheme R}

include hS hE hx

/-- **Local points of a covector** lie on charts with a crystal that is given by `F`. -/
theorem exists_isValueAlong_of_mem_localPoints {Q : ∀ ⦃B : CommAlgCat.{u} k⦄ ⦃w : W.obj⦄,
      (testScheme B ⟶ T) → (B ⟶ W.p.obj w) → (R ⟶ W.p.obj w) → (w ⟶ x) → Prop}
    (hs : s ∈ localPoints γ χ θ)
    (hQ : ∀ (B : CommAlgCat.{u} k) (a : testScheme B ⟶ T) (t : B ⟶ W.p.obj x),
      _root_.IsReduced B → Algebra.FiniteType k B → Set.range a.left ⊆ S →
        testHom t ≫ a = s ≫ fst _ _ → ∃ (f : B) (w : W.obj) (ρ : awayAlgebra f ⟶ W.p.obj w)
          (σ : R ⟶ W.p.obj w) (u : w ⟶ x), toAway f ≫ ρ ≫ W.p.map u = t ∧ σ ≫ W.p.map u = z ∧
            IsValueAlong γ α (testHom (toAway f) ≫ a) ρ σ ∧ Q (testHom (toAway f) ≫ a) ρ σ u) :
    ∃ (P B : CommAlgCat.{u} k) (q : P ⟶ B) (a : testScheme B ⟶ T) (w : W.obj) (ρ : B ⟶ W.p.obj w)
      (σ : R ⟶ W.p.obj w) (u : w ⟶ x) (G : SchemeCrystals (testScheme P ⊗ testScheme R))
      (δ : A →ₐ[k] End G), Algebra.Smooth k P ∧ Function.Surjective q.hom ∧ Q a ρ σ u ∧
        σ ≫ W.p.map u = z ∧ vanishesOff _ (Set.range (testHom q ▷ testScheme R).left) G ∧
          IsValueAlong δ α (testHom q) ρ σ ∧
            lift (testHom (ρ ≫ W.p.map u) ≫ testHom q) (testHom z) ∈
              characteristicPoints ((Scheme.schemePoints (.of k)).map (snd _ _)) δ χ θ := by
  obtain ⟨C, V, i, a, G, δ, v, hC, hC', hi, rfl, hG, hm, hv⟩ := hs
  change testScheme (W.p.obj x) ⟶ V ⊗ testScheme R at v
  have hCR := smooth_tensor_testScheme C R
  have hCR' := isSeparated_tensor_testScheme C R
  -- the reduced part of `V` over `S`
  have hr := hm.range_subset hG hS hE hx hv
  obtain ⟨P, B, q, j, m, t, hj, hq, hqj, ht, hM, hB, hmS⟩ := exists_reducedChart (i := i)
    (hS.preimage a.left.continuous) (v := v ≫ fst V _) fun _ ⟨p, hp⟩ => hp ▸ hr ⟨p, rfl⟩
  have hP : Algebra.Smooth k P := smooth_of_isOpenImmersion j
  -- a point of `W` over an open part of it
  obtain ⟨f, w, ρ, σ, u, hρ, hσ, hval, hQ⟩ := hQ B (m ≫ a) t hB
    (Algebra.FiniteType.of_surjective q.hom hq) (by
      rintro _ ⟨p, rfl⟩
      exact hmS ⟨p, rfl⟩) (by rw [reassoc_of% ht]; simp)
  obtain ⟨P', q', j', hj', hq', hqj', hM'⟩ := exists_awayChart hq j hM f
  have h₁ : testHom q' ≫ j' = testHom (toAway f) ≫ m ≫ i := by rw [hqj', hqj]
  have h₂ := lift_testHom_whiskerRight h₁ hρ ht
    (by rw [← whiskerRight_snd i, ← Category.assoc]; exact hv.1)
  have := isSeparated_tensor_testScheme (testScheme P') R
  exact ⟨P', awayAlgebra f, q', _, w, ρ, σ, u, (schemeInverse (j' ▷ testScheme R)).obj G, _,
    smooth_of_isOpenImmersion j', hq', hQ, hσ,
    vanishesOff_restrict j' (testHom q') (hm.vanishesOff_fst hG hE) hM',
    hm.isValueAlong (m := testHom (toAway f) ≫ m) (by rw [h₁, Category.assoc])
      (by rwa [Category.assoc]), (mem_characteristicPoints_restrict_iff j' δ hx h₂).2 hv⟩

/-- **Extensions by zero near a smooth part of the support** of the crystal. -/
theorem exists_isTwistAlong {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : Y ⟶ T}
    [IsImmersion b.left] {O : Set T.left} (hO : IsOpen O) (hb : Set.range b.left = S ∩ O)
    {y : testScheme (W.p.obj x) ⟶ Y} (hy : y ≫ b = s ≫ fst _ _) (hz : s ≫ snd _ _ = testHom z)
    {Q : ∀ ⦃B : CommAlgCat.{u} k⦄ ⦃w : W.obj⦄,
      (testScheme B ⟶ Y) → (B ⟶ W.p.obj w) → (R ⟶ W.p.obj w) → (w ⟶ x) → Prop}
    (hQ : ∀ (B : CommAlgCat.{u} k) (l : testScheme B ⟶ Y) (t : B ⟶ W.p.obj x),
      IsOpenImmersion l.left → testHom t ≫ l = y → ∃ (f : B) (w : W.obj)
        (ρ : awayAlgebra f ⟶ W.p.obj w) (σ : R ⟶ W.p.obj w) (u : w ⟶ x),
          toAway f ≫ ρ ≫ W.p.map u = t ∧ σ ≫ W.p.map u = z ∧
            IsTwistAlong γ α (testHom (toAway f) ≫ l ≫ b) ρ σ ∧ Q (testHom (toAway f) ≫ l) ρ σ u)
    {C V : Over (Spec (CommRingCat.of k))} [IsAffine C.left] [Smooth C.hom] {i : V ⟶ C} {a : V ⟶ T}
    [IsClosedImmersion i.left] [IsOpenImmersion a.left] {G : SchemeCrystals (C ⊗ testScheme R)}
    {δ : A →ₐ[k] End G}
    (e : (schemeInverse (i ▷ testScheme R)).obj G ≅ (schemeInverse (a ▷ testScheme R)).obj E)
    (he : ∀ r, (schemeInverse (i ▷ testScheme R)).map (δ r) ≫ e.hom =
      e.hom ≫ (schemeInverse (a ▷ testScheme R)).map (γ r))
    (hG : vanishesOff (C ⊗ testScheme R) (Set.range (i ▷ testScheme R).left) G)
    {v : testScheme (W.p.obj x) ⟶ V ⊗ testScheme R} (hv : v ≫ a ▷ testScheme R = s) :
    ∃ (P B : CommAlgCat.{u} k) (q : P ⟶ B) (l : testScheme B ⟶ Y) (w : W.obj) (ρ : B ⟶ W.p.obj w)
      (σ : R ⟶ W.p.obj w) (u : w ⟶ x) (G' : SchemeCrystals (testScheme P ⊗ testScheme R))
      (δ' : A →ₐ[k] End G'), Algebra.Smooth k P ∧ Algebra.Smooth k B ∧ Function.Surjective q.hom ∧
        Q l ρ σ u ∧ σ ≫ W.p.map u = z ∧
          vanishesOff _ (Set.range (testHom q ▷ testScheme R).left) G' ∧
            IsTwistAlong δ' α (testHom q) ρ σ ∧
              (lift (testHom (ρ ≫ W.p.map u) ≫ testHom q) (testHom z) ∈
                  characteristicPoints ((Scheme.schemePoints (.of k)).map (snd _ _)) δ' χ θ →
                v ≫ i ▷ testScheme R ∈
                  characteristicPoints ((Scheme.schemePoints (.of k)).map (snd _ _)) δ χ θ) := by
  have hCR := smooth_tensor_testScheme C R
  have hCR' := isSeparated_tensor_testScheme C R
  subst hv
  obtain ⟨P, B, q, j, m, t, l, hj, hq, hqj, ht, hM, hl, hml, htl⟩ := exists_immersedChart (i := i)
    (a := a) hS hO hb hx (v := v ≫ fst V _) (y := y) (by rw [hy]; simp)
  obtain ⟨f, w, ρ, σ, u, hρ, hσ, hval, hQ⟩ := hQ B l t hl htl
  obtain ⟨P', q', j', hj', hq', hqj', hM'⟩ := exists_awayChart hq j hM f
  have hB : Algebra.Smooth k B := smooth_of_isOpenImmersion l
  have h₁ : testHom q' ≫ j' = testHom (toAway f) ≫ m ≫ i := by rw [hqj', hqj]
  have h₂ := lift_testHom_whiskerRight h₁ hρ ht (by simpa using hz)
  have := isSeparated_tensor_testScheme (testScheme P') R
  have hm : IsMultipleOn i a γ δ := (IsMultipleBy.refl _ _).of_map_iso e he
  exact ⟨P', awayAlgebra f, q', _, w, ρ, σ, u, (schemeInverse (j' ▷ testScheme R)).obj G, _,
    smooth_of_isOpenImmersion j', .comp k B _, hq', hQ, hσ,
    vanishesOff_restrict j' (testHom q') (hm.vanishesOff_fst hG hE) hM',
    .restrict (m := testHom (toAway f) ≫ m) (by rw [h₁, Category.assoc])
      (by rwa [Category.assoc, hml]) e he, (mem_characteristicPoints_restrict_iff j' δ hx h₂).1⟩

end SatakeTheory.MainEquivalence

end
