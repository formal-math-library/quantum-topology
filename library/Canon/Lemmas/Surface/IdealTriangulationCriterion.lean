import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BaseTriangulation
import Canon.Lemmas.Surface.ClosingTriangles
import Canon.Lemmas.Surface.EulerArcCut
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.IdealTriangulationEnds

/-!
# Which punctured surfaces have ideal triangulations

A compact connected oriented surface `S̄` without finitely many points has an ideal triangulation
exactly when there is at least one such point, every boundary circle of `S̄` contains one, and the
Euler characteristic of the punctured surface `S` is less than half the number of components of
its boundary.

## Main results

* `Surface.PuncturedIdealTriangulation.card_eq`: the numbers of edges and faces.
* `Surface.IsOfType.exists_puncturedIdealTriangulation_iff`: the criterion.
-/

open Set Metric Topology Manifold AlgebraicTopology
open scoped ContDiff

namespace Surface

/-- A space that is the union of two connected sets has at most two connected components. -/
theorem card_connectedComponents_le_two {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (h : A ∪ B = univ) :
    Nat.card (ConnectedComponents X) ≤ 2 := by
  classical
  let r : ConnectedComponents X → X := Function.surjInv ConnectedComponents.surjective_coe
  have hr (c) : (r c : ConnectedComponents X) = c :=
    Function.surjInv_eq ConnectedComponents.surjective_coe c
  refine (Nat.card_le_card_of_injective (fun c => decide (r c ∈ A)) fun c c' hc => ?_).trans_eq
    (by simp)
  have key {S : Set X} (hS : IsPreconnected S) (h₁ : r c ∈ S) (h₂ : r c' ∈ S) : c = c' := by
    rw [← hr c, ← hr c']
    exact ConnectedComponents.coe_eq_coe'.2 (hS.subset_connectedComponent h₂ h₁)
  have hc : r c ∈ A ↔ r c' ∈ A := by simpa using hc
  by_cases h₁ : r c ∈ A
  · exact key hA h₁ (hc.1 h₁)
  · exact key hB ((h ▸ mem_univ (r c) : r c ∈ A ∪ B).resolve_left h₁)
      ((h ▸ mem_univ (r c') : r c' ∈ A ∪ B).resolve_left (mt hc.2 h₁))

/-- A circle without two points has at most two connected components. -/
theorem card_connectedComponents_circle_le {X : Type*} [TopologicalSpace X] {j : X → ℂ}
    (hj : IsInducing j) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : range j = {z | ‖z‖ = 1 ∧ z ≠ p ∧ z ≠ q}) :
    Nat.card (ConnectedComponents X) ≤ 2 := by
  have hex (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
      ∃ t ∈ Ioc a (a + 2 * Real.pi), (Circle.exp t : ℂ) = z := by
    obtain ⟨t, ht, h⟩ := Circle.periodic_exp.exists_mem_Ioc Real.two_pi_pos (Complex.arg z) a
    exact ⟨t, ht, by
      rw [← h, Circle.coe_exp]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z⟩
  have hne {s t : ℝ} (h : s < t) (h' : t < s + 2 * Real.pi) :
      (Circle.exp s : ℂ) ≠ Circle.exp t := by
    intro he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective he.symm)
    have h0 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at h0 h1
    omega
  obtain ⟨a, -, rfl⟩ := hex 0 hp
  obtain ⟨b, hb, rfl⟩ := hex a hq
  have hsub {s t : ℝ} (h : a ≤ s) (h' : t ≤ a + 2 * Real.pi) (hbs : b ≤ s ∨ t ≤ b) :
      IsPreconnected (j ⁻¹' ((fun t => (Circle.exp t : ℂ)) '' Ioo s t)) := by
    rw [← hj.isPreconnected_image, image_preimage_eq_of_subset]
    · exact isPreconnected_Ioo.image _ (by fun_prop)
    · rintro _ ⟨r, hr', rfl⟩
      rw [hr]
      refine ⟨Circle.norm_coe _, (hne (h.trans_lt hr'.1) (hr'.2.trans_le h')).symm, ?_⟩
      rcases hbs with hbs | hbs
      · exact (hne (hbs.trans_lt hr'.1) (by linarith [hb.1, hr'.2])).symm
      · exact hne (hr'.2.trans_le hbs) (by linarith [hb.2, hr'.1])
  refine card_connectedComponents_le_two (hsub (s := a) (t := b) le_rfl hb.2 (Or.inr le_rfl))
    (hsub (s := b) (t := a + 2 * Real.pi) hb.1.le le_rfl (Or.inl le_rfl)) ?_
  refine eq_univ_of_forall fun x => ?_
  have hx : j x ∈ range j := mem_range_self x
  rw [hr] at hx
  obtain ⟨t, ht, htx⟩ := hex a hx.1
  rcases lt_trichotomy t b with h | rfl | h
  · exact Or.inl ⟨t, ⟨ht.1, h⟩, htx⟩
  · exact absurd htx.symm hx.2.2
  · refine Or.inr ⟨t, ⟨h, lt_of_le_of_ne ht.2 ?_⟩, htx⟩
    rintro rfl
    exact hx.2.1 (htx.symm.trans (by rw [Circle.periodic_exp a]))

/-- A disc without points of its boundary circle has Euler characteristic one. -/
theorem eulerCharacteristic_closedBall_diff {P : Set ℂ} (hP : ∀ z ∈ P, ‖z‖ = 1) :
    eulerCharacteristic ↥(closedBall (0 : ℂ) 1 \ P) = 1 := by
  have h : StarConvex ℝ 0 (closedBall (0 : ℂ) 1 \ P) := by
    refine starConvex_zero_iff.2 fun x hx a ha ha1 => ?_
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx.1
    rcases ha1.eq_or_lt with rfl | ha1
    · simpa using hx
    · have h : ‖a • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg ha]
        nlinarith [norm_nonneg x]
      exact ⟨by simpa using h.le, fun h' => h.ne (hP _ h')⟩
  exact (eulerCharacteristic_starConvex h ⟨0, by simp, fun h => by simpa using hP 0 h⟩).2

/-- A disc without at most two points of its boundary circle has Euler characteristic one, and its
boundary has at most two components. -/
theorem IsOfType.card_connectedComponents_boundary_compl_le {K : Type*} [TopologicalSpace K]
    (hK : IsOfType K 0 1 0) {P : Set K} (hP : P.Finite) (hne : P.Nonempty)
    (hb : P ⊆ TopManifold.boundary 2 K) (h2 : P.ncard ≤ 2) :
    eulerCharacteristic (Pᶜ : Set K) = 1 ∧
      Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set K))) ≤ 2 := by
  have := hK.t2Space
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hK isOfType_closedBall_complex
  have hbd (x : K) : x ∈ TopManifold.boundary 2 K ↔ ‖(e x : ℂ)‖ = 1 := by
    rw [← e.injective.mem_set_image, TopManifold.image_boundary,
      TopManifold.boundary_complexClosedBall]
    rfl
  have he : IsEmbedding fun x => (e x : ℂ) := IsEmbedding.subtypeVal.comp e.isEmbedding
  constructor
  · have hr : range (fun x : (Pᶜ : Set K) => (e x : ℂ)) =
        closedBall 0 1 \ (fun x => (e x : ℂ)) '' P := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(e x).2, fun h => x.2 (he.injective.mem_set_image.1 h)⟩
      · rintro ⟨hz, hzP⟩
        obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
        have hxz : (e x : ℂ) = z := congrArg Subtype.val hx
        exact ⟨⟨x, fun h => hzP ⟨x, h, hxz⟩⟩, hxz⟩
    rw [eulerCharacteristic_congr ((he.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr hr))]
    refine eulerCharacteristic_closedBall_diff ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hbd x).1 (hb hx)
  · obtain ⟨p, q, rfl⟩ : ∃ p q, P = {p, q} := by
      obtain h | h : P.ncard = 1 ∨ P.ncard = 2 := by
        have := (ncard_pos hP).2 hne
        omega
      · obtain ⟨p, rfl⟩ := ncard_eq_one.1 h
        exact ⟨p, p, by simp⟩
      · obtain ⟨p, q, -, rfl⟩ := ncard_eq_two.1 h
        exact ⟨p, q, rfl⟩
    refine card_connectedComponents_circle_le (j := fun x => (e x.1.1 : ℂ))
      (he.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal))
      ((hbd p).1 (hb (by simp))) ((hbd q).1 (hb (by simp))) ?_
    have hS := TopManifold.boundary_subtype_of_isOpen (n := 2) hP.isClosed.isOpen_compl
    ext z
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [hS] at hx
      have hxP := x.2
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hxP
      exact ⟨(hbd x).1 hx, he.injective.ne hxP.1, he.injective.ne hxP.2⟩
    · rintro ⟨hz, hzp, hzq⟩
      obtain ⟨x, hx⟩ := e.surjective ⟨z, by simpa using hz.le⟩
      obtain rfl : (e x : ℂ) = z := congrArg Subtype.val hx
      refine ⟨⟨⟨x, ?_⟩, ?_⟩, rfl⟩
      · rintro (rfl | rfl)
        exacts [hzp rfl, hzq rfl]
      · rw [hS]
        exact (hbd x).2 hz

/-- **The numbers of edges and faces.** An ideal triangulation of the surface `S = S̄ \ P`, with `d`
components of its boundary, has `-3 χ(S) + 2 d` edges and `-2 χ(S) + d` faces. -/
theorem PuncturedIdealTriangulation.card_eq {K F E : Type*} [TopologicalSpace K] {P : Set K}
    (T : PuncturedIdealTriangulation K P F E) :
    (Nat.card E : ℤ) = -3 * eulerCharacteristic (Pᶜ : Set K) +
        2 * Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set K))) ∧
      (Nat.card F : ℤ) = -2 * eulerCharacteristic (Pᶜ : Set K) +
        Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set K))) := by
  rw [T.toIdealTriangulation.card_connectedComponents_boundary]
  exact ⟨T.toIdealTriangulation.card_edges_eq, T.toIdealTriangulation.card_faces_eq⟩

/-- **Which punctured surfaces have ideal triangulations.** Let `P` be a finite set of points of a
compact connected oriented surface `S̄`. The surface `S = S̄ \ P` has an ideal triangulation if and
only if `P` is not empty, every boundary circle of `S̄` contains a point of `P`, and the Euler
characteristic of `S` is less than half the number of components of its boundary. -/
theorem IsOfType.exists_puncturedIdealTriangulation_iff {K : Type*} [TopologicalSpace K]
    {g b : ℕ} (hK : IsOfType K g b 0) {P : Set K} (hP : P.Finite) :
    (∃ F E : Type, Nonempty (PuncturedIdealTriangulation K P F E)) ↔
      P.Nonempty ∧
        (∀ x ∈ TopManifold.boundary 2 K,
          (connectedComponentIn (TopManifold.boundary 2 K) x ∩ P).Nonempty) ∧
        2 * eulerCharacteristic (Pᶜ : Set K) <
          Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set K))) := by
  have := hK.compactSpace
  have := hK.connectedSpace
  constructor
  · rintro ⟨F, E, ⟨T⟩⟩
    have := T.finite_faces
    obtain ⟨z⟩ : Nonempty K := inferInstance
    obtain ⟨f, -, -⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm z)
    refine ⟨⟨_, T.range_corner ▸ mem_range_self (f, 0)⟩, fun x hx => ?_, ?_⟩
    · obtain ⟨W, -, -, ⟨e⟩⟩ := hK.exists_bordism_tensorPow
      have hbd : e '' (𝓡∂ 2).boundary W.carrier = TopManifold.boundary 2 K := by
        rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.image_boundary]
      obtain ⟨y, hy, rfl⟩ := hbd.symm ▸ hx
      have hfin : (e ⁻¹' P).Finite := hP.preimage e.injective.injOn
      obtain ⟨q, hq, hqP⟩ := (T.toIdealTriangulation.congr
        (e.subtype (p := (· ∈ (e ⁻¹' P)ᶜ)) (q := (· ∈ Pᶜ)) fun _ =>
          Iff.rfl).symm).connectedComponentIn_boundary_inter_compl_nonempty
          (U := ⟨(e ⁻¹' P)ᶜ, hfin.isClosed.isOpen_compl⟩) hy
      refine ⟨e q, ?_, by simpa using hqP⟩
      rw [← hbd, ← e.image_connectedComponentIn hy]
      exact mem_image_of_mem e hq
    · have h1 := T.card_eq.2
      have h2 : 0 < Nat.card F := Nat.card_pos_iff.2 ⟨⟨f⟩, inferInstance⟩
      omega
  · rintro ⟨hne, hmeet, hχ⟩
    have := hK.t2Space
    obtain ⟨-, -, ⟨_⟩⟩ :=
      TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hK.isTopologicalManifold
    have hclosed (hb : b = 0) : 0 < P.ncard ∧ 2 < 2 * g + P.ncard := by
      subst hb
      have hS := hK.compl_of_closed hP
      have : IsEmpty ↥(TopManifold.boundary 2 (Pᶜ : Set K)) :=
        isEmpty_coe_sort.2 (hS.topManifold_boundary_eq_empty_iff.2 rfl)
      have : IsEmpty (ConnectedComponents ↥(TopManifold.boundary 2 (Pᶜ : Set K))) :=
        ⟨fun c => isEmptyElim (ConnectedComponents.surjective_coe c).choose⟩
      rw [hS.eulerCharacteristic_eq_of_punctured, Nat.card_of_isEmpty] at hχ
      exact ⟨(ncard_pos hP).2 hne, by omega⟩
    obtain ⟨F, E, ⟨T⟩⟩ := StatementNotions.OpenModuli.exists_idealTriangulation_of_isOfType hK hP
      hmeet hclosed fun hg hb hPb => by
        subst hg hb
        by_contra h
        have h3 := hK.card_connectedComponents_boundary_compl_le hP hne hPb (by omega)
        omega
    obtain ⟨T', -⟩ := T.exists_toIdealTriangulation_eq hP
    exact ⟨F, E, ⟨T'⟩⟩

end Surface
