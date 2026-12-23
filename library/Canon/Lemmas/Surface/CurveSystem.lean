/-
Lemmas on simple closed curves, contractible curves and ambient isotopy, used by the tests on
systems of curves (pants decompositions).
-/
import Canon.Surface.Curve
import Canon.Knot.Ambient
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Zorn
import Mathlib.Order.Minimal

/-!
# Lemmas on systems of curves

Facts about the curve notions of `Canon.Surface.Curve` and about ambient isotopy of subsets
(`Knot.AmbientIsotopic`) that do not depend on any notion built on top of them.

* `Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace`: in a simply connected space every
  map from the circle is null-homotopic, so every simple closed curve is contractible.
* The circles `Circle × {s}` and `{s} × Circle` of the torus are simple closed curves which are
  not contractible; two parallel ones are ambient isotopic, two transverse ones are not.
* Simple closed curves, contractible curves and ambient isotopy are carried along
  homeomorphisms.
* `Surface.CurveSystem.ambientIsotopic_symm`: ambient isotopy is symmetric.
* `Surface.CurveSystem.exists_maximal_pairwise_superset`: Zorn's lemma for sets cut out by a
  condition on members and a condition on pairs.
-/

open Topology unitInterval

namespace Surface.CurveSystem

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Simply connected spaces -/

/-- The map `(s, t) ↦ (s, exp (2πt))` from the unit square onto the cylinder `[0,1] × Circle`. -/
noncomputable def squareToCylinder : C(I × I, I × Circle) :=
  ⟨fun p => (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩

theorem isQuotientMap_squareToCylinder : IsQuotientMap squareToCylinder := by
  refine IsClosedMap.isQuotientMap (Continuous.isClosedMap squareToCylinder.continuous)
    squareToCylinder.continuous ?_
  rintro ⟨s, z⟩
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Circle.exp θ = z := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ 0
    refine ⟨θ + k • (2 * Real.pi), by simpa using hk, ?_⟩
    rw [Circle.exp_eq_exp]
    exact ⟨k, by simp [zsmul_eq_mul]⟩
  have hpi := Real.pi_pos
  refine ⟨(s, ⟨θ / (2 * Real.pi), div_nonneg hθ.1 (by positivity), ?_⟩), ?_⟩
  · rw [div_le_one (by positivity)]
    exact hθ.2.le
  · simp only [squareToCylinder, ContinuousMap.coe_mk]
    congr 2
    field_simp

theorem squareToCylinder_eq_iff {p q : I × I} (h : squareToCylinder p = squareToCylinder q) :
    p = q ∨ (p.1 = q.1 ∧ (p.2 = 0 ∨ p.2 = 1) ∧ (q.2 = 0 ∨ q.2 = 1)) := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := q
  simp only [squareToCylinder, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hpi := Real.pi_pos
  have hm' : (t : ℝ) = t' + m := by
    have : 2 * Real.pi * ((t : ℝ) - t' - m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have ht := t.2
  have ht' := t'.2
  have hmle : (m : ℝ) ≤ 1 := ((le_add_of_nonneg_left ht'.1).trans_eq hm'.symm).trans ht.2
  have hmge : (-1 : ℝ) ≤ m := by linarith [ht.1, ht'.2]
  have hmle' : m ≤ 1 := by exact_mod_cast hmle
  have hmge' : -1 ≤ m := by exact_mod_cast hmge
  have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right
    refine ⟨rfl, Or.inl ?_, Or.inr ?_⟩
    · apply Subtype.ext
      push_cast at hm'
      have := ht.1
      have := ht'.2
      simp only [Set.Icc.coe_zero]
      linarith
    · apply Subtype.ext
      push_cast at hm'
      have := ht.1
      have := ht'.2
      simp only [Set.Icc.coe_one]
      linarith
  · left
    congr 1
    apply Subtype.ext
    simpa using hm'
  · right
    refine ⟨rfl, Or.inr ?_, Or.inl ?_⟩
    · apply Subtype.ext
      push_cast at hm'
      have := ht.2
      have := ht'.1
      simp only [Set.Icc.coe_one]
      linarith
    · apply Subtype.ext
      push_cast at hm'
      have := ht.2
      have := ht'.1
      simp only [Set.Icc.coe_zero]
      linarith

/-- In a simply connected space every continuous map from the circle is null-homotopic. -/
theorem nullhomotopic_of_simplyConnectedSpace [SimplyConnectedSpace X] (γ : C(Circle, X)) :
    γ.Nullhomotopic := by
  let p : Path (γ 1) (γ 1) :=
    { toFun := fun t => γ (Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (γ 1))
  have hfac : Function.FactorsThrough (H.toContinuousMap : C(I × I, X)) squareToCylinder := by
    intro a b hab
    rcases squareToCylinder_eq_iff hab with rfl | ⟨h1, h2, h3⟩
    · rfl
    · obtain ⟨s, t⟩ := a
      obtain ⟨s', t'⟩ := b
      simp only at h1 h2 h3
      subst h1
      have e0 : H (s, 0) = γ 1 := H.source s
      have e1 : H (s, 1) = γ 1 := H.target s
      rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        simp only [ContinuousMap.Homotopy.coe_toContinuousMap] <;>
        first | rfl | (exact e0.trans e1.symm) | (exact e1.trans e0.symm)
  let G : C(I × Circle, X) := isQuotientMap_squareToCylinder.lift H.toContinuousMap hfac
  have hG : ∀ a, G (squareToCylinder a) = H a := fun a =>
    congrArg (fun f : C(I × I, X) => f a)
      (IsQuotientMap.lift_comp isQuotientMap_squareToCylinder H.toContinuousMap hfac)
  refine ⟨γ 1, ⟨⟨G, ?_, ?_⟩⟩⟩
  · intro z
    obtain ⟨a, ha⟩ := isQuotientMap_squareToCylinder.surjective ((0 : I), z)
    have ha1 : a.1 = 0 := congrArg Prod.fst ha
    have ha2 : Circle.exp (2 * Real.pi * a.2) = z := congrArg Prod.snd ha
    rw [← ha]
    refine (hG a).trans ?_
    obtain ⟨s, t⟩ := a
    simp only at ha1 ha2
    subst ha1
    rw [← ha2]
    exact H.apply_zero t
  · intro z
    obtain ⟨a, ha⟩ := isQuotientMap_squareToCylinder.surjective ((1 : I), z)
    have ha1 : a.1 = 1 := congrArg Prod.fst ha
    rw [← ha]
    refine (hG a).trans ?_
    obtain ⟨s, t⟩ := a
    simp only at ha1
    subst ha1
    exact H.apply_one t


/-- In a simply connected space every simple closed curve is contractible. -/
theorem isContractibleCurve_of_simplyConnectedSpace [SimplyConnectedSpace X] {C : Set X}
    (h : IsSimpleClosedCurve C) : IsContractibleCurve C := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨⟨γ, hγ.continuous⟩, hγ, rfl, nullhomotopic_of_simplyConnectedSpace _⟩

/-! ### Ambient isotopy -/

/-- Every subset is ambient isotopic to itself. -/
theorem ambientIsotopic_refl (A : Set X) : Knot.AmbientIsotopic A A :=
  ⟨fun _ => Homeomorph.refl X, by fun_prop, rfl, by simp⟩

/-- Ambient isotopy of subsets is symmetric: run the isotopy backwards and compose with the
inverse of its last stage. -/
theorem ambientIsotopic_symm {A B : Set X} (h : Knot.AmbientIsotopic A B) :
    Knot.AmbientIsotopic B A := by
  obtain ⟨k, hk, h0, h1⟩ := h
  refine ⟨fun t => (k (σ t)).trans (k 1).symm, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × X => (k 1).symm (k (σ p.1) p.2)
    exact (k 1).symm.continuous.comp (hk.comp (by fun_prop : Continuous fun p : unitInterval × X =>
      (σ p.1, p.2)))
  · ext x
    simp
  · rw [← h1]
    ext x
    simp [h0]

/-! ### Curves on the torus -/

/-- The circle `Circle × {s}` on the torus is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_snd_eq (s : Circle) :
    IsSimpleClosedCurve {p : Circle × Circle | p.2 = s} := by
  refine ⟨fun z => (z, s), isEmbedding_prodMkLeft s, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The circle `{s} × Circle` on the torus is a simple closed curve. -/
theorem isSimpleClosedCurve_torus_fst_eq (s : Circle) :
    IsSimpleClosedCurve {p : Circle × Circle | p.1 = s} := by
  refine ⟨fun w => (s, w), isEmbedding_prodMkRight s, ?_⟩
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The circle `Circle × {s}` on the torus is not contractible: the first projection maps it
homeomorphically onto the circle. -/
theorem not_isContractibleCurve_torus_snd_eq (s : Circle) :
    ¬ IsContractibleCurve {p : Circle × Circle | p.2 = s} := by
  rintro ⟨γ', hγ', hr, hn⟩
  let γ : C(Circle, Circle × Circle) := ⟨fun z => (z, s), by fun_prop⟩
  have hγ : IsEmbedding γ := isEmbedding_prodMkLeft s
  have hrange : Set.range γ = {p : Circle × Circle | p.2 = s} := by
    ext ⟨z, w⟩
    simp [γ, eq_comm]
  have h := Circle.nullhomotopic_of_range_eq hγ' hγ (hr.trans hrange.symm) hn
  exact Circle.not_nullhomotopic_of_comp_eq_id γ ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) h

/-- The circle `{s} × Circle` on the torus is not contractible. -/
theorem not_isContractibleCurve_torus_fst_eq (s : Circle) :
    ¬ IsContractibleCurve {p : Circle × Circle | p.1 = s} := by
  rintro ⟨γ', hγ', hr, hn⟩
  let γ : C(Circle, Circle × Circle) := ⟨fun w => (s, w), by fun_prop⟩
  have hγ : IsEmbedding γ := isEmbedding_prodMkRight s
  have hrange : Set.range γ = {p : Circle × Circle | p.1 = s} := by
    ext ⟨z, w⟩
    simp [γ, eq_comm]
  have h := Circle.nullhomotopic_of_range_eq hγ' hγ (hr.trans hrange.symm) hn
  exact Circle.not_nullhomotopic_of_comp_eq_id γ ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) h

/-- Any two of the parallel circles `Circle × {s}` on the torus are ambient isotopic: rotate the
second factor. -/
theorem ambientIsotopic_torus_snd_eq (s s' : Circle) :
    Knot.AmbientIsotopic {p : Circle × Circle | p.2 = s} {p : Circle × Circle | p.2 = s'} := by
  obtain ⟨γ⟩ : Nonempty (Path (1 : Circle) (s' * s⁻¹)) := ⟨PathConnectedSpace.somePath _ _⟩
  refine ⟨fun t => (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft (γ t)), ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × (Circle × Circle) => (p.2.1, γ p.1 * p.2.2)
    fun_prop
  · ext p <;> simp
  · ext ⟨z, w⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, rfl, h⟩
      have h2 : γ 1 * b = w := congrArg Prod.snd h
      rw [← h2, γ.target]
      simp
    · rintro rfl
      refine ⟨z, s, rfl, ?_⟩
      show (z, γ 1 * s) = (z, w)
      rw [γ.target]
      simp

/-- The circles `Circle × {s}` and `{s'} × Circle` on the torus are not ambient isotopic: the
first projection is a homeomorphism on the former and constant on the latter. -/
theorem not_ambientIsotopic_torus_snd_eq_fst_eq (s s' : Circle) :
    ¬ Knot.AmbientIsotopic {p : Circle × Circle | p.2 = s} {p : Circle × Circle | p.1 = s'} := by
  rintro ⟨h, hcont, h0, h1⟩
  -- the homotopy `(t, z) ↦ fst (h t (z, s))` from the identity to a constant map
  have hc : Continuous fun q : unitInterval × Circle => (h q.1 (q.2, s)).1 :=
    continuous_fst.comp (hcont.comp (by fun_prop : Continuous fun q : unitInterval × Circle =>
      (q.1, (q.2, s))))
  refine Circle.not_nullhomotopic_id ⟨s', ⟨⟨⟨fun q => (h q.1 (q.2, s)).1, hc⟩, ?_, ?_⟩⟩⟩
  · intro z
    simp [h0]
  · intro z
    have hz : h 1 (z, s) ∈ {p : Circle × Circle | p.1 = s'} := by
      rw [← h1]
      exact ⟨(z, s), rfl, rfl⟩
    simpa using hz

/-! ### Invariance under homeomorphisms -/

/-- The image of a contractible curve under a homeomorphism is a contractible curve. -/
theorem isContractibleCurve_image_homeomorph {C : Set X} (h : IsContractibleCurve C)
    (e : X ≃ₜ Y) : IsContractibleCurve (e '' C) := by
  obtain ⟨γ, hγ, rfl, hn⟩ := h
  refine ⟨(e : C(X, Y)).comp γ, e.isEmbedding.comp hγ, ?_, hn.comp_right _⟩
  rw [ContinuousMap.coe_comp, Set.range_comp]
  rfl

/-- A homeomorphism preserves and reflects contractible curves. -/
theorem isContractibleCurve_image_homeomorph_iff (e : X ≃ₜ Y) (C : Set X) :
    IsContractibleCurve (e '' C) ↔ IsContractibleCurve C := by
  refine ⟨fun h => ?_, fun h => isContractibleCurve_image_homeomorph h e⟩
  have := isContractibleCurve_image_homeomorph h e.symm
  rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at this

/-- The image of a simple closed curve under a homeomorphism is a simple closed curve. -/
theorem isSimpleClosedCurve_image_homeomorph {C : Set X} (h : IsSimpleClosedCurve C)
    (e : X ≃ₜ Y) : IsSimpleClosedCurve (e '' C) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨e ∘ γ, e.isEmbedding.comp hγ, Set.range_comp e γ⟩

/-- A homeomorphism preserves and reflects simple closed curves. -/
theorem isSimpleClosedCurve_image_homeomorph_iff (e : X ≃ₜ Y) (C : Set X) :
    IsSimpleClosedCurve (e '' C) ↔ IsSimpleClosedCurve C := by
  refine ⟨fun h => ?_, fun h => isSimpleClosedCurve_image_homeomorph h e⟩
  have := isSimpleClosedCurve_image_homeomorph h e.symm
  rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at this

/-- Ambient isotopy of subsets is carried along a homeomorphism of the ambient spaces. -/
theorem ambientIsotopic_image_homeomorph {A B : Set X} (h : Knot.AmbientIsotopic A B)
    (e : X ≃ₜ Y) : Knot.AmbientIsotopic (e '' A) (e '' B) := by
  obtain ⟨k, hk, h0, h1⟩ := h
  refine ⟨fun t => (e.symm.trans (k t)).trans e, ?_, ?_, ?_⟩
  · show Continuous fun p : unitInterval × Y => e (k p.1 (e.symm p.2))
    exact e.continuous.comp (hk.comp (by fun_prop : Continuous fun p : unitInterval × Y =>
      (p.1, e.symm p.2)))
  · ext y
    simp [h0]
  · rw [← h1]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨k 1 a, ⟨a, ha, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, by simp⟩

/-- A homeomorphism of the ambient spaces preserves and reflects ambient isotopy of subsets. -/
theorem ambientIsotopic_image_homeomorph_iff (e : X ≃ₜ Y) (A B : Set X) :
    Knot.AmbientIsotopic (e '' A) (e '' B) ↔ Knot.AmbientIsotopic A B := by
  refine ⟨fun h => ?_, fun h => ambientIsotopic_image_homeomorph h e⟩
  have := ambientIsotopic_image_homeomorph h e.symm
  rwa [← Set.image_comp, ← Set.image_comp, e.symm_comp_self, Set.image_id, Set.image_id] at this

/-! ### Maximal systems -/

/-- Zorn's lemma for systems cut out by a condition on members and a condition on pairs: every
set whose members satisfy `A` and whose distinct members are pairwise related by `R` lies in a
maximal such set. -/
theorem exists_maximal_pairwise_superset {α : Type*} (A : α → Prop) (R : α → α → Prop)
    {Q : Set α} (hA : ∀ c ∈ Q, A c) (hR : Q.Pairwise R) :
    ∃ P, Q ⊆ P ∧ Maximal (fun Q' : Set α => (∀ c ∈ Q', A c) ∧ Q'.Pairwise R) P := by
  have := zorn_subset_nonempty {Q' : Set α | (∀ c ∈ Q', A c) ∧ Q'.Pairwise R} ?_ Q ⟨hA, hR⟩
  · exact this
  · intro c hc hchain _
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, has⟩
      exact (hc hs).1 a has
    · rw [Set.pairwise_sUnion hchain.directedOn]
      exact fun s hs => (hc hs).2

end Surface.CurveSystem
