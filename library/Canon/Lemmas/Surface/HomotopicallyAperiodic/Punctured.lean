/-
Homotopic aperiodicity on punctured surfaces: the cat map of the punctured torus, and the cat map
next to a punctured plane.
-/
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Examples

/-!
# Homotopic aperiodicity on punctured surfaces

* The cat map `(a, b) ↦ (a² b, a b)` of the torus sends the point `(1, 1)`, and no other point,
  to `(1, 1)`, so it restricts to a homeomorphism of the punctured torus,
  `Surface.puncturedTorus.catMap`.  No positive power of it carries a closed curve which is not
  null-homotopic in the torus to a closed curve freely homotopic to it, because the two curves
  are not freely homotopic in the torus.  Hence the restricted cat map is homotopically
  aperiodic exactly when its positive powers move the closed curves that are null-homotopic in
  the torus and neither null-homotopic nor peripheral in the punctured torus.
* On the disjoint union of the torus and the punctured plane, the cat map on the torus together
  with any homeomorphism of the punctured plane is homotopically aperiodic: a closed curve lies
  in one of the two pieces, the closed curves of the punctured plane are peripheral, and those of
  the torus are moved by the cat map.  With the identity on the punctured plane, the closed curve
  round the puncture is fixed by every power, and it is not null-homotopic.
-/

open Topology Metric FundamentalGroup
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

namespace Torus

/-- The cat map fixes the neutral element of the torus. -/
theorem catMap_one : catMap 1 = 1 :=
  Prod.ext (by show (1 : Circle) ^ 2 * 1 = 1; simp) (by show (1 : Circle) * 1 = 1; simp)

/-- The cat map sends no other point to the neutral element of the torus. -/
theorem catMap_eq_one_iff (p : Circle × Circle) : catMap p = 1 ↔ p = 1 :=
  catMap.injective.eq_iff' catMap_one

end Torus

namespace Surface.puncturedTorus

/-- The inclusion of the punctured torus in the torus. -/
def incl : C(puncturedTorus, Circle × Circle) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The cat map of the punctured torus: the restriction of the cat map of the torus. -/
noncomputable def catMap : puncturedTorus ≃ₜ puncturedTorus :=
  Torus.catMap.subtype (p := (· ∈ puncturedTorus)) (q := (· ∈ puncturedTorus)) fun p => by
    show p ≠ 1 ↔ Torus.catMap p ≠ 1
    rw [Ne, Ne, Torus.catMap_eq_one_iff]

/-- The cat map of the punctured torus is the restriction of the cat map of the torus. -/
theorem coe_catMap (p : puncturedTorus) : (catMap p : Circle × Circle) = Torus.catMap p :=
  rfl

/-- The powers of the cat map of the punctured torus are the restrictions of the powers of the
cat map of the torus. -/
theorem coe_catMap_pow (n : ℕ) (p : puncturedTorus) :
    ((catMap ^ n) p : Circle × Circle) = (Torus.catMap ^ n) p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, pow_succ', Homeomorph.mul_apply, ← ih]
    rfl

/-- No positive power of the cat map of the punctured torus carries a closed curve which is not
null-homotopic in the torus to a closed curve freely homotopic to it. -/
theorem not_homotopic_catMap_pow_comp {n : ℕ} (hn : 0 < n) (c : C(Circle, puncturedTorus))
    (hc : ¬ (incl.comp c).Nullhomotopic) :
    ¬ (((catMap ^ n : puncturedTorus ≃ₜ puncturedTorus) :
      C(puncturedTorus, puncturedTorus)).comp c).Homotopic c := by
  intro h
  have h1 : (incl.comp (((catMap ^ n : puncturedTorus ≃ₜ puncturedTorus) :
      C(puncturedTorus, puncturedTorus)).comp c)).Homotopic (incl.comp c) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl incl) h
  have h2 : incl.comp (((catMap ^ n : puncturedTorus ≃ₜ puncturedTorus) :
      C(puncturedTorus, puncturedTorus)).comp c) =
      ((Torus.catMap ^ n : Circle × Circle ≃ₜ Circle × Circle) :
        C(Circle × Circle, Circle × Circle)).comp (incl.comp c) :=
    ContinuousMap.ext fun z => coe_catMap_pow n (c z)
  rw [h2] at h1
  exact (Homeomorph.isHomotopicallyAperiodic_iff_forall_circle Torus.catMap).1
    Homeomorph.isHomotopicallyAperiodic_catMap n hn (incl.comp c) hc
    (by rintro ⟨f, hf, -⟩; exact PuncturedDisc.not_compactSpace hf.compactSpace) h1

/-- The cat map of the punctured torus is homotopically aperiodic exactly when its positive
powers move the closed curves that are null-homotopic in the torus and neither null-homotopic nor
peripheral in the punctured torus. -/
theorem isHomotopicallyAperiodic_catMap_iff :
    catMap.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ c : C(Circle, puncturedTorus),
      (incl.comp c).Nullhomotopic → ¬ c.Nullhomotopic →
      (¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → puncturedTorus, IsClosedEmbedding f ∧
        ∃ c' : C(Circle, puncturedTorus), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c') →
      ¬ (((catMap ^ n : puncturedTorus ≃ₜ puncturedTorus) :
        C(puncturedTorus, puncturedTorus)).comp c).Homotopic c := by
  rw [Homeomorph.isHomotopicallyAperiodic_iff_forall_circle]
  constructor
  · intro h n hn c _ hnull hper
    exact h n hn c hnull hper
  · intro h n hn c hnull hper
    by_cases hc : (incl.comp c).Nullhomotopic
    · exact h n hn c hc hnull hper
    · exact not_homotopic_catMap_pow_comp hn c hc

end Surface.puncturedTorus

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The powers of a homeomorphism of a disjoint union which preserves the two pieces. -/
theorem sumCongr_pow (φ : X ≃ₜ X) (ψ : Y ≃ₜ Y) (n : ℕ) :
    (φ.sumCongr ψ) ^ n = (φ ^ n).sumCongr (ψ ^ n) := by
  induction n with
  | zero => exact Homeomorph.ext fun p => by cases p <;> rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', ih]
    exact Homeomorph.ext fun p => by cases p <;> rfl

/-- A closed curve in a disjoint union stays in the piece of its base point. -/
theorem isLeft_circle_eq (c : C(Circle, X ⊕ Y)) (z : Circle) : (c z).isLeft = (c 1).isLeft := by
  have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have h1 : Continuous (Sum.isLeft : X ⊕ Y → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  exact PreconnectedSpace.constant inferInstance (h1.comp c.continuous)

/-- A closed curve of the second piece of a disjoint union which is not null-homotopic there is
not null-homotopic in the disjoint union. -/
theorem not_nullhomotopic_inr_comp {c : C(Circle, Y)} (hc : ¬ c.Nullhomotopic) :
    ¬ ((⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp c).Nullhomotopic := by
  intro h
  let r : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => c 1) id, continuous_const.sumElim continuous_id⟩
  exact hc (h.comp_right r)

/-- If `φ` is homotopically aperiodic and every closed curve of `Y` is freely homotopic to a
closed curve in a closed punctured disc of `Y`, then `φ` together with any homeomorphism of `Y`
is a homotopically aperiodic homeomorphism of the disjoint union. -/
theorem isHomotopicallyAperiodic_sumCongr {φ : X ≃ₜ X} (hφ : φ.IsHomotopicallyAperiodic)
    (ψ : Y ≃ₜ Y)
    (hY : ∀ c : C(Circle, Y), ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → Y, IsClosedEmbedding f ∧
      ∃ c' : C(Circle, Y), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c') :
    (φ.sumCongr ψ).IsHomotopicallyAperiodic := by
  rw [isHomotopicallyAperiodic_iff_forall_circle] at hφ ⊢
  intro n hn c hnull hper hhom
  have hside : ∀ z, (c z).isLeft = (c 1).isLeft := isLeft_circle_eq c
  rcases hc1 : c 1 with x₀ | y₀
  · let r : C(X ⊕ Y, X) := ⟨Sum.elim id (fun _ => x₀), continuous_id.sumElim continuous_const⟩
    let ι : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
    have hpt : ∀ z, c z = Sum.inl (r (c z)) := by
      intro z
      have h1 := hside z
      rw [hc1] at h1
      rcases hz : c z with x | y
      · rfl
      · rw [hz] at h1
        exact absurd h1 (by simp)
    have hc : c = ι.comp (r.comp c) := ContinuousMap.ext hpt
    have hnull' : ¬ (r.comp c).Nullhomotopic := fun h => hnull (hc ▸ h.comp_right ι)
    have hper' : ¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → X, IsClosedEmbedding f ∧
        ∃ c' : C(Circle, X), (∀ z, c' z ∈ Set.range f) ∧ (r.comp c).Homotopic c' := by
      rintro ⟨f, hf, c', hc', h⟩
      refine hper ⟨Sum.inl ∘ f, IsClosedEmbedding.inl.comp hf, ι.comp c', fun z => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hc' z
        exact ⟨w, congrArg Sum.inl hw⟩
      · rw [hc]
        exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) h
    refine hφ n hn (r.comp c) hnull' hper' ?_
    have h2 : r.comp ((((φ.sumCongr ψ) ^ n : X ⊕ Y ≃ₜ X ⊕ Y) : C(X ⊕ Y, X ⊕ Y)).comp c) =
        ((φ ^ n : X ≃ₜ X) : C(X, X)).comp (r.comp c) := by
      refine ContinuousMap.ext fun z => ?_
      show r (((φ.sumCongr ψ) ^ n) (c z)) = (φ ^ n) (r (c z))
      rw [sumCongr_pow, hpt z]
      rfl
    rw [← h2]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hhom
  · let r : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y₀) id, continuous_const.sumElim continuous_id⟩
    let ι : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
    have hpt : ∀ z, c z = Sum.inr (r (c z)) := by
      intro z
      have h1 := hside z
      rw [hc1] at h1
      rcases hz : c z with x | y
      · rw [hz] at h1
        exact absurd h1 (by simp)
      · rfl
    have hc : c = ι.comp (r.comp c) := ContinuousMap.ext hpt
    obtain ⟨f, hf, c', hc', h⟩ := hY (r.comp c)
    refine hper ⟨Sum.inr ∘ f, IsClosedEmbedding.inr.comp hf, ι.comp c', fun z => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hc' z
      exact ⟨w, congrArg Sum.inr hw⟩
    · rw [hc]
      exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl ι) h

/-- On the disjoint union of the torus and the punctured plane, the cat map on the torus
together with any homeomorphism of the punctured plane is homotopically aperiodic. -/
theorem isHomotopicallyAperiodic_catMap_sumCongr (ψ : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0}) :
    (Torus.catMap.sumCongr ψ).IsHomotopicallyAperiodic :=
  isHomotopicallyAperiodic_sumCongr isHomotopicallyAperiodic_catMap ψ fun c => by
    obtain ⟨c', hc', hcc'⟩ := exists_homotopic_range_puncturedDiscToPlane c
    exact ⟨puncturedDiscToPlane, isClosedEmbedding_puncturedDiscToPlane, c', hc', hcc'⟩

/-- The unit circle of the punctured plane, seen in the disjoint union of the torus and the
punctured plane, is not null-homotopic. -/
theorem not_nullhomotopic_inr_unitCirclePlane :
    ¬ ((⟨Sum.inr, continuous_inr⟩ :
      C({z : ℂ // z ≠ 0}, (Circle × Circle) ⊕ {z : ℂ // z ≠ 0})).comp
        unitCirclePlane).Nullhomotopic :=
  not_nullhomotopic_inr_comp fun h => circleClass_unitCirclePlane_ne_one
    ((representsLoop_circleClass _).eq_one_iff_nullhomotopic.2 h)

end Homeomorph
