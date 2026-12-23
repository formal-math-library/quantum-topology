/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SLnSkein.Deformation
import Canon.Lemmas.Skein.SLnWebs.Reparametrisation
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametrisations of a web agree up to changes of parameter

Two systems of circles and edges that have the same oriented framed points and the same vertices
correspond: there are bijections of the circles and of the edges and smooth changes of parameter
with positive derivative that carry one to the other, the framings up to positive continuous
factors and continuous multiples of the velocity.  Ends that correspond have the same states if
the end points with each state are the same.

## Main statements

* `Skein.IsWebParam.exists_reparametrisation`: the correspondence.
* `Skein.IsWebParam.states_eq`: the states at corresponding ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The time of an end lies in `[0, 1]`. -/
private theorem endTime_mem_Icc (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

/-- The times `0` and `1` are the times of the two ends. -/
private theorem exists_endTime {t : ℝ} (ht : t = 0 ∨ t = 1) : ∃ b, endTime b = t := by
  rcases ht with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- A time of `[0, 1]` is inner or the time of an end. -/
private theorem mem_Ioo_or_exists_endTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, endTime b = t := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inr (exists_endTime (Or.inl h0.symm))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (exists_endTime (Or.inr h1))
  · exact Or.inl ⟨h0, h1⟩

/-- A factor between two vectors that is undone by a positive factor is positive. -/
private theorem pos_of_smul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V} {d a : ℝ}
    (hv : v ≠ 0) (h : v = d • w) (ha : 0 < a) (hw : w = a • v) : 0 < d := by
  rw [hw, smul_smul] at h
  have h1 : (d * a - 1) • v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h2 : d * a = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hv)
  nlinarith

/-- A preconnected space that is covered by finitely many disjoint closed sets lies in one of
them. -/
private theorem exists_forall_mem_of_isClosed {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] [Finite ι] {K : ι → Set X} (hK : ∀ i, _root_.IsClosed (K i))
    (hcov : ∀ x, ∃ i, x ∈ K i) (hdisj : ∀ x i i', x ∈ K i → x ∈ K i' → i = i') :
    ∃ i, ∀ x, x ∈ K i := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := hcov x₀
  have ho : (K i)ᶜ = ⋃ i' ∈ {i' | i' ≠ i}, K i' := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun h => ?_, fun ⟨i', hne, hi'⟩ h => hne (hdisj x i' i hi' h)⟩
    obtain ⟨i', hi'⟩ := hcov x
    exact ⟨i', fun h' => h (h' ▸ hi'), hi'⟩
  have hopen : IsOpen (K i) := by
    rw [← isClosed_compl_iff, ho]
    exact (toFinite _).isClosed_biUnion fun i' _ => hK i'
  have := IsClopen.eq_univ ⟨hK i, hopen⟩ ⟨x₀, hi⟩
  exact ⟨i, fun x => this ▸ mem_univ x⟩

namespace IsWebParam

/-- A circle of a web repeats itself after any whole number of periods. -/
theorem circle_add_int (h : IsWebParam n c e) (i : Fin nC) (t : ℝ) (k : ℤ) :
    c i (t + k) = c i t := by
  have h1 : Function.Periodic (c i) 1 := (h.1 i).2.1
  simpa using h1.int_mul k t

/-- The velocity of a circle of a web repeats itself after any whole number of periods. -/
theorem curveVelocity_add_int (h : IsWebParam n c e) (i : Fin nC) (t : ℝ) (k : ℤ) :
    @Eq (E × ℝ) (curveVelocity (c i) univ (t + k)) (curveVelocity (c i) univ t) := by
  have h1 := curveVelocity_eq_smul (F := c i) (G := c i) (φ := fun r : ℝ => r + k) (u := univ)
    (t := t) uniqueDiffWithinAt_univ (mem_univ _)
    (((h.1 i).1.1 _ (mem_univ _)).mdifferentiableWithinAt (by simp))
    (differentiableWithinAt_id.add_const _) (mapsTo_univ _ _)
    fun r _ => by rw [h.circle_add_int]
  have h2 : derivWithin (fun r : ℝ => r + k) univ t = 1 := by simp
  rw [h2, one_smul] at h1
  exact h1.symm

/-- The velocity of a framed curve of a web does not vanish. -/
theorem _root_.Skein.IsFramedCurve.velocity_ne_zero
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} (hF : IsFramedCurve F s) {t : ℝ}
    (ht : t ∈ s) : (show E × ℝ from curveVelocity F s t) ≠ 0 :=
  (hF.2.2 t ht).ne_zero 0

/-- A circle of a web passes through no vertex. -/
theorem notMem_webVertices_circle (h : IsWebParam n c e) (i : Fin nC) (t : ℝ) :
    (c i t).proj ∉ webVertices e :=
  fun ⟨_, x, hx⟩ => h.2.2.2.1 i x.1 t _ (endTime_mem_Icc x.2) hx.symm

/-- An inner point of an edge of a web lies at no other place of the edges. -/
theorem eq_of_edge_proj (h : IsWebParam n c e) {j j' : Fin nE} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (heq : (e j' t').proj = (e j t).proj) :
    j' = j ∧ t' = t := by
  rcases h.2.2.2.2.1 j' j t' ht' t (Ioo_subset_Icc_self ht) heq with h1 | ⟨-, h0, -⟩
  · exact h1
  · rcases h0 with h0 | h0 <;> [exact absurd h0 ht.1.ne'; exact absurd h0 ht.2.ne]

/-- An inner point of an edge of a web is no vertex. -/
theorem notMem_webVertices_edge (h : IsWebParam n c e) (j : Fin nE) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (e j t).proj ∉ webVertices e := by
  rintro ⟨-, x, hx⟩
  obtain ⟨-, h1⟩ := h.eq_of_edge_proj ht (endTime_mem_Icc x.2) hx
  rcases x with ⟨j', b⟩
  cases b
  exacts [ht.1.ne h1, ht.2.ne h1.symm]

/-- An edge of a web is embedded up to its ends. -/
theorem edge_injOn (h : IsWebParam n c e) (j : Fin nE) :
    InjOn (fun t => (e j t).proj) (Icc 0 1) := by
  intro t ht t' ht' heq
  rcases h.2.2.2.2.1 j j t ht t' ht' heq with h1 | ⟨h0, h0', hint⟩
  · exact h1.2
  obtain ⟨b, rfl⟩ := exists_endTime h0
  obtain ⟨b', rfl⟩ := exists_endTime h0'
  obtain ⟨-, hy⟩ := h.2.2.2.2.2.2.2 (j, b) hint
  have hb : b' = b := (hy (j, b') heq.symm).1
  rw [hb]

/-- An oriented framed point of a web on a circle is the one of the circle there. -/
theorem frame_of_circle (h : IsWebParam n c e) {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ webFrames c e) (i : Fin nC) (t : ℝ) (hp : x.1 = (c i t).proj) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧
      @Eq (E × ℝ) x.2.1 (a • (show E × ℝ from curveVelocity (c i) univ t)) ∧
      @Eq (E × ℝ) x.2.2 (b • (show E × ℝ from (c i t).2) +
        r • (show E × ℝ from curveVelocity (c i) univ t)) := by
  rcases hx with hx | hx <;> obtain ⟨k, t', ht', a, b, r, ha, hb, rfl⟩ := mem_iUnion.1 hx
  · obtain ⟨rfl, m, rfl⟩ := h.2.2.1 i k t t' hp.symm
    refine ⟨a, b, r, ha, hb, congrArg (a • · : E × ℝ → E × ℝ) (h.curveVelocity_add_int i t m), ?_⟩
    exact congrArg₂ (fun v w : E × ℝ => b • v + r • w)
      (congrArg (fun P : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from P.2))
        (h.circle_add_int i t m)) (h.curveVelocity_add_int i t m)
  · exact absurd hp.symm (h.2.2.2.1 i k t t' ht')

/-- An oriented framed point of a web at an inner point of an edge is the one of the edge
there. -/
theorem frame_of_edge (h : IsWebParam n c e) {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ webFrames c e) (j : Fin nE) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : x.1 = (e j t).proj) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧
      @Eq (E × ℝ) x.2.1 (a • (show E × ℝ from curveVelocity (e j) (Icc 0 1) t)) ∧
      @Eq (E × ℝ) x.2.2 (b • (show E × ℝ from (e j t).2) +
        r • (show E × ℝ from curveVelocity (e j) (Icc 0 1) t)) := by
  rcases hx with hx | hx <;> obtain ⟨k, t', ht', a, b, r, ha, hb, rfl⟩ := mem_iUnion.1 hx
  · exact absurd hp (h.2.2.2.1 k j t' t (Ioo_subset_Icc_self ht))
  · obtain ⟨rfl, rfl⟩ := h.eq_of_edge_proj ht ht' hp
    exact ⟨a, b, r, ha, hb, rfl, rfl⟩

/-- An oriented framed point of a web at an end is that of one of the ends there. -/
theorem frame_of_end (h : IsWebParam n c e) {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ webFrames c e) (z : Fin nE × Bool) (hp : x.1 = (endFrame e z).proj) :
    ∃ (y : Fin nE × Bool) (a b r : ℝ), (endFrame e y).proj = (endFrame e z).proj ∧ 0 < a ∧ 0 < b ∧
      @Eq (E × ℝ) x.2.1 (a • endVelocity e y) ∧
      @Eq (E × ℝ) x.2.2 (b • endFraming e y + r • endVelocity e y) := by
  rcases hx with hx | hx <;> obtain ⟨k, t', ht', a, b, r, ha, hb, rfl⟩ := mem_iUnion.1 hx
  · exact absurd hp (h.2.2.2.1 k z.1 t' _ (endTime_mem_Icc z.2))
  · have hend : t' = 0 ∨ t' = 1 := by
      rcases h.2.2.2.2.1 k z.1 t' ht' _ (endTime_mem_Icc z.2) hp with ⟨-, h1⟩ | ⟨h0, -, -⟩
      · rw [h1]; rcases z with ⟨j, b⟩; cases b
        exacts [Or.inl rfl, Or.inr rfl]
      · exact h0
    obtain ⟨b', rfl⟩ := exists_endTime hend
    exact ⟨(k, b'), a, b, r, hp, ha, hb, rfl, rfl⟩

omit [IsManifold I ∞ S] in
/-- The oriented framed point of a framed curve at a time. -/
theorem _root_.Skein.self_mem_framedPoints (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) :
    (⟨(F t).proj, curveVelocity F s t, (F t).2⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
      framedPoints F s :=
  ⟨t, ht, 1, 1, 0, one_pos, one_pos, by simp⟩

omit [IsManifold I ∞ S] in
/-- A point of one web that is no vertex lies on a circle of the other or is an inner point of
one of its edges, if it lies in the interior. -/
theorem exists_circle_or_edge (hf : webFrames c e = webFrames c' e')
    (hv : webVertices e = webVertices e') {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hx : x ∈ webFrames c e) (hint : x.1.1 ∈ I.interior S) (hnv : x.1 ∉ webVertices e) :
    (∃ i, x.1 ∈ range fun t => (c' i t).proj) ∨
      ∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, (e' j t).proj = x.1 := by
  rw [hf] at hx
  rcases hx with hx | hx <;> obtain ⟨k, t', ht', a, b, r, ha, hb, rfl⟩ := mem_iUnion.1 hx
  · exact Or.inl ⟨k, t', rfl⟩
  · rcases mem_Ioo_or_exists_endTime ht' with h0 | ⟨b', rfl⟩
    · exact Or.inr ⟨k, t', h0, rfl⟩
    · exact absurd (hv ▸ ⟨hint, (k, b'), rfl⟩) hnv

omit [IsManifold I ∞ S] in
/-- The oriented framed point of a circle at a time is one of the web. -/
theorem _root_.Skein.circle_mem_webFrames (i : Fin nC) (t : ℝ) :
    (⟨(c i t).proj, curveVelocity (c i) univ t, (c i t).2⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
  Or.inl (mem_iUnion.2 ⟨i, self_mem_framedPoints _ (mem_univ t)⟩)

omit [IsManifold I ∞ S] in
/-- The oriented framed point of an edge at a time is one of the web. -/
theorem _root_.Skein.edge_mem_webFrames (j : Fin nE) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t, (e j t).2⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
  Or.inr (mem_iUnion.2 ⟨j, self_mem_framedPoints _ ht⟩)

variable [T2Space S]

/-- The points of a circle of a web form a closed set. -/
theorem isClosed_range_circle (h : IsWebParam n c e) (i : Fin nC) :
    _root_.IsClosed (range fun t => (c i t).proj) := by
  have hper : Function.Periodic (fun t => (c i t).proj) 1 := fun t =>
    congrArg Bundle.TotalSpace.proj ((h.1 i).2.1 t)
  exact (Function.Periodic.compact_of_continuous hper one_ne_zero
    (continuousOn_univ.1 (h.1 i).1.1.continuousOn)).isClosed

/-- A continuous path in the image of an edge runs continuously through its times. -/
theorem exists_lift_edge (h : IsWebParam n c e) (j : Fin nE) {X : Type*} [TopologicalSpace X]
    {γ : X → S × ℝ} (hγ : Continuous γ) (hmem : ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = γ x) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ ∀ x, ψ x ∈ Icc (0 : ℝ) 1 ∧ (e j (ψ x)).proj = γ x := by
  have hemb : Topology.IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => (e j t).proj :=
    (continuousOn_iff_continuous_domRestrict.1 (h.2.1 j).1.1.continuousOn).isClosedEmbedding
      fun t t' ht => Subtype.ext (h.edge_injOn j t.2 t'.2 ht)
  choose ψ hψ hψγ using hmem
  refine ⟨ψ, ?_, fun x => ⟨hψ x, hψγ x⟩⟩
  have h1 : Continuous fun x => (⟨ψ x, hψ x⟩ : Icc (0 : ℝ) 1) :=
    hemb.isInducing.continuous_iff.2 (by simpa [Function.comp_def, hψγ] using hγ)
  exact continuous_subtype_val.comp h1

/-- A continuous path of real numbers in the image of a circle lifts to the times of the
circle. -/
theorem exists_lift_circle (h : IsWebParam n c e) (i : Fin nC) {γ : ℝ → S × ℝ}
    (hγ : Continuous γ) (hmem : ∀ t, γ t ∈ range fun t => (c i t).proj) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t, (c i (φ t)).proj = γ t := by
  set G : ℝ → S × ℝ := fun t => (c i t).proj with hG
  have hper : Function.Periodic G 1 := fun t =>
    congrArg Bundle.TotalSpace.proj ((h.1 i).2.1 t)
  have hGc : Continuous G := continuousOn_univ.1 (h.1 i).1.1.continuousOn
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set L : AddCircle (1 : ℝ) → S × ℝ := hper.lift with hLdef
  have hL : Continuous L := continuous_quot_lift _ hGc
  have hinj : Function.Injective L := by
    intro q q'
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    induction q' using QuotientAddGroup.induction_on with | H b => ?_
    intro hq
    obtain ⟨-, k, rfl⟩ := h.2.2.1 i i a b hq
    exact (QuotientAddGroup.mk_add_of_mem a
      (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩)).symm
  have hemb := hL.isClosedEmbedding hinj
  choose p hp using hmem
  have hψ : Continuous fun t => (p t : AddCircle (1 : ℝ)) :=
    hemb.isInducing.continuous_iff.2 ((hγ.congr fun t => (hp t).symm).congr fun t => rfl)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨_, hψ⟩ 0 (p 0) rfl
  refine ⟨Φ, Φ.continuous, fun t => ?_⟩
  have h1 : L (Φ t : AddCircle (1 : ℝ)) = L (p t : AddCircle (1 : ℝ)) :=
    congrArg L (congrFun hΦ t)
  exact h1.trans (hp t)

/-- The inner points of an edge, and the points of a circle, of one web lie on one circle or on
one edge of the other. -/
theorem exists_common_curve (h' : IsWebParam n c' e') {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] {γ : X → S × ℝ} (hγ : Continuous γ)
    (hmem : ∀ x, (∃ i, γ x ∈ range fun t => (c' i t).proj) ∨
      ∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, (e' j t).proj = γ x) :
    (∃ i, ∀ x, γ x ∈ range fun t => (c' i t).proj) ∨
      ∃ j, ∀ x, ∃ t ∈ Ioo (0 : ℝ) 1, (e' j t).proj = γ x := by
  set K : Fin nC' ⊕ Fin nE' → Set X := Sum.elim
    (fun i => γ ⁻¹' range fun t => (c' i t).proj)
    (fun j => γ ⁻¹' ((fun t => (e' j t).proj) '' Icc 0 1)) with hKdef
  have hclosed : ∀ k, _root_.IsClosed (K k) := by
    rintro (i | j)
    · exact (h'.isClosed_range_circle i).preimage hγ
    · exact (isCompact_Icc.image_of_continuousOn (h'.2.1 j).1.1.continuousOn).isClosed.preimage hγ
  have hcov : ∀ x, ∃ k, x ∈ K k := fun x => by
    rcases hmem x with ⟨i, hi⟩ | ⟨j, t, ht, hjt⟩
    exacts [⟨Sum.inl i, hi⟩, ⟨Sum.inr j, t, Ioo_subset_Icc_self ht, hjt⟩]
  have hdisj : ∀ x k k', x ∈ K k → x ∈ K k' → k = k' := by
    intro x k k' hk hk'
    rcases k with i | j <;> rcases k' with i' | j'
    · obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := And.intro hk hk'
      exact congrArg Sum.inl (h'.2.2.1 i i' t t' (ht.trans ht'.symm)).1
    · obtain ⟨⟨t, ht⟩, ⟨t', ht1, ht'⟩⟩ := And.intro hk hk'
      exact absurd (ht.trans ht'.symm) (h'.2.2.2.1 i j' t t' ht1)
    · obtain ⟨⟨t, ht1, ht⟩, ⟨t', ht'⟩⟩ := And.intro hk hk'
      exact absurd (ht'.trans ht.symm) (h'.2.2.2.1 i' j t' t ht1)
    · obtain ⟨⟨t, ht1, ht⟩, ⟨t', ht1', ht'⟩⟩ := And.intro hk hk'
      rcases hmem x with ⟨i, r, hr⟩ | ⟨j₀, r, hr, hjr⟩
      · exact absurd (hr.trans ht.symm) (h'.2.2.2.1 i j r t ht1)
      · rw [(h'.eq_of_edge_proj hr ht1 (ht.trans hjr.symm)).1,
          (h'.eq_of_edge_proj hr ht1' (ht'.trans hjr.symm)).1]
  obtain ⟨k, hk⟩ := exists_forall_mem_of_isClosed hclosed hcov hdisj
  rcases k with i | j
  · exact Or.inl ⟨i, hk⟩
  · refine Or.inr ⟨j, fun x => ?_⟩
    obtain ⟨t, ht, hjt⟩ := hk x
    rcases hmem x with ⟨i, r, hr⟩ | ⟨j₀, r, hr, hjr⟩
    · exact absurd (hr.trans hjt.symm) (h'.2.2.2.1 i j r t ht)
    · exact ⟨r, hr, (h'.eq_of_edge_proj hr ht (hjt.trans hjr.symm)).1 ▸ hjr⟩

variable (h : IsWebParam n c e) (h' : IsWebParam n c' e')
  (hf : webFrames c e = webFrames c' e') (hv : webVertices e = webVertices e')
include h h' hf hv

/-- A circle of one web is a circle of the other, run through at other times. -/
theorem exists_circle_reparametrisation (i : Fin nC) :
    ∃ i' φ, IsReparametrisation (c i) (c' i') univ φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      Function.Surjective φ := by
  have hγ : Continuous fun t => (c i t).proj := continuousOn_univ.1 (h.1 i).1.1.continuousOn
  have hmem : ∀ t : ℝ, (∃ i', (c i t).proj ∈ range fun r => (c' i' r).proj) ∨
      ∃ j, ∃ r ∈ Ioo (0 : ℝ) 1, (e' j r).proj = (c i t).proj := fun t =>
    exists_circle_or_edge hf hv (circle_mem_webFrames i t) ((h.1 i).2.2 t)
      (h.notMem_webVertices_circle i t)
  rcases h'.exists_common_curve hγ hmem with ⟨i', hi'⟩ | ⟨j, hj⟩
  swap
  · exfalso
    obtain ⟨ψ, hψc, hψ⟩ := h'.exists_lift_edge j hγ fun t =>
      (hj t).imp fun r hr => ⟨Ioo_subset_Icc_self hr.1, hr.2⟩
    have hIoo : ∀ t, ψ t ∈ Ioo (0 : ℝ) 1 := fun t => by
      obtain ⟨r, hr, hjr⟩ := hj t
      rwa [(h'.eq_of_edge_proj hr (hψ t).1 ((hψ t).2.trans hjr.symm)).2]
    have hsm : ContDiffOn ℝ ∞ ψ univ := contDiffOn_of_proj_eq uniqueDiffOn_univ
      uniqueDiffOn_Icc_zero_one (h.1 i).1.1 (h'.2.1 j).1.1
      (fun r hr => (h'.2.1 j).1.velocity_ne_zero hr) hψc.continuousOn (fun t _ => (hψ t).1)
      fun t _ => (hψ t).2
    have hmono : StrictMono ψ := strictMono_of_deriv_pos fun t => by
      rw [← derivWithin_univ]
      obtain ⟨a, b, r, ha, -, hv₁, -⟩ :=
        h.frame_of_circle (hf.superset (edge_mem_webFrames j (hψ t).1)) i t (hψ t).2
      exact pos_of_smul_smul ((h.1 i).1.velocity_ne_zero (mem_univ t))
        (curveVelocity_eq_smul uniqueDiffWithinAt_univ (mem_univ t)
          (((h'.2.1 j).1.1 _ (hψ t).1).mdifferentiableWithinAt (by simp))
          (hsm.differentiableOn (by simp) t (mem_univ t)) (fun t _ => (hψ t).1)
          fun t _ => (hψ t).2) ha hv₁
    have h01 : ψ (0 + 1) = ψ 0 := h'.edge_injOn j (hψ _).1 (hψ _).1
      ((hψ _).2.trans ((congrArg _ ((h.1 i).2.1 0)).trans (hψ 0).2.symm))
    exact (hmono (show (0 : ℝ) < 0 + 1 by norm_num)).ne' h01
  obtain ⟨φ, hφc, hφ⟩ := h'.exists_lift_circle i' hγ hi'
  have hsm : ContDiffOn ℝ ∞ φ univ := contDiffOn_of_proj_eq uniqueDiffOn_univ uniqueDiffOn_univ
    (h.1 i).1.1 (h'.1 i').1.1 (fun r hr => (h'.1 i').1.velocity_ne_zero hr) hφc.continuousOn
    (mapsTo_univ _ _) fun t _ => hφ t
  have hframe : ∀ t, ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧
      @Eq (E × ℝ) (curveVelocity (c' i') univ (φ t))
        (a • (show E × ℝ from curveVelocity (c i) univ t)) ∧
      @Eq (E × ℝ) (c' i' (φ t)).2 (b • (show E × ℝ from (c i t).2) +
        r • (show E × ℝ from curveVelocity (c i) univ t)) := fun t =>
    h.frame_of_circle (hf.superset (circle_mem_webFrames i' (φ t))) i t (hφ t)
  have hpos : ∀ t, 0 < derivWithin φ univ t := fun t => by
    obtain ⟨a, b, r, ha, -, hv₁, -⟩ := hframe t
    exact pos_of_smul_smul ((h.1 i).1.velocity_ne_zero (mem_univ t))
      (curveVelocity_eq_smul uniqueDiffWithinAt_univ (mem_univ t)
        (((h'.1 i').1.1 _ (mem_univ _)).mdifferentiableWithinAt (by simp))
        (hsm.differentiableOn (by simp) t (mem_univ t)) (mapsTo_univ _ _) fun t _ => hφ t) ha hv₁
  have hmono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [← derivWithin_univ]; exact hpos t
  have hk : ∀ t, ∃ k : ℤ, φ (t + 1) = φ t + k := fun t =>
    (h'.2.2.1 i' i' (φ t) (φ (t + 1))
      ((hφ t).trans ((congrArg _ ((h.1 i).2.1 t)).symm.trans (hφ (t + 1)).symm))).2
  choose k hk using hk
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (((hφc.comp (continuous_id.add (continuous_const (y := (1 : ℝ))))).sub hφc).congr fun t => by
      simp [hk t])
  have hkconst : ∀ t, k t = k 0 := fun t => PreconnectedSpace.constant inferInstance hkc
  have hk1 : k 0 = 1 := by
    have h1 : φ 0 < φ (0 + 1) := hmono (by norm_num)
    rw [hk 0] at h1
    have hpos0 : 0 < k 0 := by exact_mod_cast (by linarith : (0 : ℝ) < k 0)
    by_contra hne
    have h2 : (2 : ℝ) ≤ k 0 := by exact_mod_cast (show 2 ≤ k 0 by omega)
    obtain ⟨r, hr, hrφ⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hφc.continuousOn
      (show φ 0 + 1 ∈ Ioo (φ 0) (φ 1) by
        have h3 := hk 0
        rw [zero_add] at h3
        constructor <;> linarith)
    have h4 : (c i r).proj = (c i 0).proj := by
      rw [← hφ r, ← hφ 0, hrφ, (h'.1 i').2.1]
    obtain ⟨-, m, hm⟩ := h.2.2.1 i i r 0 h4
    have h5 : (-1 : ℝ) < m := by linarith [hr.2]
    have h6 : (m : ℝ) < 0 := by linarith [hr.1]
    norm_cast at h5 h6
    omega
  have hper : ∀ t, φ (t + 1) = φ t + 1 := fun t => by
    rw [hk t, hkconst t, hk1, Int.cast_one]
  have hshift : ∀ (t : ℝ) (m : ℤ), φ (t + m) = φ t + m := fun t m => by
    have h1 : Function.Periodic (fun r => φ r - r) 1 := fun r => by simp [hper r]
    have h2 := h1.int_mul m t
    simp only [mul_one] at h2
    linarith
  have hsurj : Function.Surjective φ := fun y => by
    set m : ℤ := ⌊y - φ 0⌋ with hm
    have h1 : φ ((m : ℝ)) ≤ y := by
      have := hshift 0 m
      rw [zero_add] at this
      linarith [Int.floor_le (y - φ 0)]
    have h2 : y ≤ φ ((m : ℝ) + 1) := by
      rw [hper]
      have := hshift 0 m
      rw [zero_add] at this
      linarith [Int.lt_floor_add_one (y - φ 0)]
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith) hφc.continuousOn ⟨h1, h2⟩
    exact ⟨r, hr⟩
  refine ⟨i', φ, isReparametrisation_of_exists uniqueDiffOn_univ (h.1 i).1.1 (h.1 i).1.2.1
    (h.1 i).1.2.2 (h'.1 i').1.1 (h'.1 i').1.2.1 hsm (mapsTo_univ _ _) (surjOn_univ.2 hsurj)
    (fun t _ => hpos t) (fun t _ => hφ t) (fun t _ => ?_), hper, hsurj⟩
  obtain ⟨a, b, r, -, hb, -, hw⟩ := hframe t
  exact ⟨b, r, hb, hw⟩

/-- An edge of one web is an edge of the other, run through at other times from its tail to its
head. -/
theorem exists_edge_reparametrisation (j : Fin nE) :
    ∃ j' φ, IsReparametrisation (e j) (e' j') (Icc 0 1) φ ∧ φ 0 = 0 ∧ φ 1 = 1 := by
  have hec : ContinuousOn (fun t => (e j t).proj) (Icc 0 1) := (h.2.1 j).1.1.continuousOn
  have hvertex : ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∉ webVertices e :=
    fun t ht => h.notMem_webVertices_edge j ht
  have hγ : Continuous fun t : Ioo (0 : ℝ) 1 => (e j t).proj :=
    continuousOn_iff_continuous_domRestrict.1 (hec.mono Ioo_subset_Icc_self)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have hmem : ∀ t : Ioo (0 : ℝ) 1, (∃ i, (e j t).proj ∈ range fun r => (c' i r).proj) ∨
      ∃ j', ∃ r ∈ Ioo (0 : ℝ) 1, (e' j' r).proj = (e j t).proj := fun t =>
    exists_circle_or_edge hf hv
      (edge_mem_webFrames j (Ioo_subset_Icc_self t.2))
      ((h.2.1 j).2 t t.2) (hvertex t t.2)
  have hcl : ∀ A : Set (S × ℝ), _root_.IsClosed A →
      (∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∈ A) → ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ A := by
    intro A hA hA' t ht
    rw [← closure_Ioo (zero_ne_one (α := ℝ))] at hec ht
    exact closure_minimal (image_subset_iff.2 hA') hA (hec.image_closure ⟨t, ht, rfl⟩)
  rcases h'.exists_common_curve hγ hmem with ⟨i, hi⟩ | ⟨j', hj'⟩
  · exfalso
    obtain ⟨r, hr⟩ := hcl _ (h'.isClosed_range_circle i) (fun t ht => hi ⟨t, ht⟩) 0
      (left_mem_Icc.2 zero_le_one)
    have hint : (e j 0).proj.1 ∈ I.interior S := by rw [← hr]; exact (h'.1 i).2.2 r
    have hmemv : (e j 0).proj ∈ webVertices e := ⟨hint, (j, false), rfl⟩
    rw [hv, ← hr] at hmemv
    exact h'.notMem_webVertices_circle i r hmemv
  have hall : ∀ t : Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, (e' j' r).proj = (e j t).proj := fun t =>
    hcl _ (isCompact_Icc.image_of_continuousOn (h'.2.1 j').1.1.continuousOn).isClosed
      (fun t ht => (hj' ⟨t, ht⟩).imp fun r hr => ⟨Ioo_subset_Icc_self hr.1, hr.2⟩) t t.2
  obtain ⟨ψ, hψc, hψ⟩ := h'.exists_lift_edge j' (γ := fun t : Icc (0 : ℝ) 1 => (e j t).proj)
    (continuousOn_iff_continuous_domRestrict.1 hec) hall
  set φ : ℝ → ℝ := IccExtend (zero_le_one' ℝ) ψ with hφdef
  have hφeq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), φ t = ψ ⟨t, ht⟩ := fun t ht =>
    IccExtend_of_mem _ _ ht
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht => hφeq t ht ▸ (hψ _).1
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, (e' j' (φ t)).proj = (e j t).proj := fun t ht =>
    hφeq t ht ▸ (hψ _).2
  have hφc : Continuous φ := hψc.Icc_extend'
  have hinner : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    obtain ⟨r, hr, hjr⟩ := hj' ⟨t, ht⟩
    rwa [(h'.eq_of_edge_proj hr (hmaps (Ioo_subset_Icc_self ht))
      ((hφ t (Ioo_subset_Icc_self ht)).trans hjr.symm)).2]
  have hsm : ContDiffOn ℝ ∞ φ (Icc 0 1) := contDiffOn_of_proj_eq uniqueDiffOn_Icc_zero_one
    uniqueDiffOn_Icc_zero_one (h.2.1 j).1.1 (h'.2.1 j').1.1
    (fun r hr => (h'.2.1 j').1.velocity_ne_zero hr) hφc.continuousOn hmaps hφ
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, @Eq (E × ℝ) (curveVelocity (e j) (Icc 0 1) t)
      (derivWithin φ (Icc 0 1) t •
        (show E × ℝ from curveVelocity (e' j') (Icc 0 1) (φ t))) := fun t ht =>
    curveVelocity_eq_smul (uniqueDiffOn_Icc_zero_one t ht) ht
      (((h'.2.1 j').1.1 _ (hmaps ht)).mdifferentiableWithinAt (by simp))
      (hsm.differentiableOn (by simp) t ht) hmaps hφ
  have hmemF : ∀ t ∈ Icc (0 : ℝ) 1,
      (⟨(e' j' (φ t)).proj, curveVelocity (e' j') (Icc 0 1) (φ t), (e' j' (φ t)).2⟩ :
        TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e := fun t ht =>
    hf.superset (edge_mem_webFrames j' (hmaps ht))
  have hpos' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) t := fun t ht => by
    obtain ⟨a, b, r, ha, -, hv₁, -⟩ := h.frame_of_edge (hmemF t (Ioo_subset_Icc_self ht)) j ht
      (hφ t (Ioo_subset_Icc_self ht))
    exact pos_of_smul_smul ((h.2.1 j).1.velocity_ne_zero (Ioo_subset_Icc_self ht))
      (hvel t (Ioo_subset_Icc_self ht)) ha hv₁
  have hmono : StrictMonoOn φ (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hpos' t ht
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin φ (Icc 0 1) t := fun t ht => by
    refine lt_of_le_of_ne hmono.monotoneOn.derivWithin_nonneg fun h0 => ?_
    exact (h.2.1 j).1.velocity_ne_zero ht (by rw [hvel t ht, ← h0, zero_smul])
  have hends : ∀ b, φ (endTime b) = 0 ∨ φ (endTime b) = 1 := fun b => by
    rcases mem_Ioo_or_exists_endTime (hmaps (endTime_mem_Icc b)) with h0 | ⟨b', hb'⟩
    · exfalso
      have hp := hφ _ (endTime_mem_Icc b)
      have hint := (h'.2.1 j').2 _ h0
      have hmemv : (e' j' (φ (endTime b))).proj ∈ webVertices e :=
        ⟨hint, (j, b), hp.symm⟩
      rw [hv] at hmemv
      exact h'.notMem_webVertices_edge j' h0 hmemv
    · rw [← hb']
      cases b'
      exacts [Or.inl rfl, Or.inr rfl]
  have h01 : φ 0 < φ 1 :=
    hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hφ0 : φ 0 = 0 := (hends false).resolve_right fun h0 => by
    simp only [endTime] at h0
    linarith [(hmaps (right_mem_Icc.2 zero_le_one)).2]
  have hφ1 : φ 1 = 1 := (hends true).resolve_left fun h1 => by
    simp only [endTime] at h1
    linarith [(hmaps (left_mem_Icc.2 zero_le_one)).1]
  have hsurj : SurjOn φ (Icc 0 1) (Icc 0 1) := by
    have := intermediate_value_Icc zero_le_one hsm.continuousOn
    rwa [hφ0, hφ1] at this
  refine ⟨j', φ, isReparametrisation_of_exists uniqueDiffOn_Icc_zero_one (h.2.1 j).1.1
    (h.2.1 j).1.2.1 (h.2.1 j).1.2.2 (h'.2.1 j').1.1 (h'.2.1 j').1.2.1 hsm hmaps hsurj hpos hφ
    (fun t ht => ?_), hφ0, hφ1⟩
  rcases mem_Ioo_or_exists_endTime ht with ht' | ⟨b, rfl⟩
  · obtain ⟨a, b, r, -, hb, -, hw⟩ := h.frame_of_edge (hmemF t ht) j ht' (hφ t ht)
    exact ⟨b, r, hb, hw⟩
  obtain ⟨y, a, β, r, hy, ha, hβ, hv₁, hw⟩ := h.frame_of_end (hmemF _ ht) (j, b) (hφ _ ht)
  suffices hyx : y = (j, b) by subst hyx; exact ⟨β, r, hβ, hw⟩
  rcases I.isInteriorPoint_or_isBoundaryPoint (endFrame e y).proj.1 with hi | hi
  · rcases ((h.2.2.2.2.2.2.2 y hi).2 (j, b) hy.symm).2.2 with hyx | hne
    · exact hyx.symm
    · refine absurd ?_ (hne (derivWithin φ (Icc 0 1) (endTime b) * a) 0 (mul_pos (hpos _ ht) ha))
      rw [zero_smul, add_zero, mul_smul]
      exact (hvel _ ht).trans (congrArg (derivWithin φ (Icc 0 1) (endTime b) • · :
        E × ℝ → E × ℝ) hv₁)
  · exact (h.eq_of_boundary hi hy.symm).symm

/-- **Two parametrisations of a web agree up to changes of parameter**: there are bijections of
their circles and of their edges under which the curves are reparametrisations of each other, the
circles compatibly with the periods, the edges from tail to head, and corresponding ends lie at
the same points. -/
theorem exists_reparametrisation :
    ∃ (σ : Fin nC ≃ Fin nC') (τ : Fin nE ≃ Fin nE'),
      (∀ i, ∃ φ, IsReparametrisation (c i) (c' (σ i)) univ φ ∧ ∀ t, φ (t + 1) = φ t + 1) ∧
      (∀ j, ∃ φ, IsReparametrisation (e j) (e' (τ j)) (Icc 0 1) φ ∧ φ 0 = 0 ∧ φ 1 = 1) ∧
      ∀ x : Fin nE × Bool, (endFrame e' (τ x.1, x.2)).proj = (endFrame e x).proj := by
  choose σ φ hφ hper hsurj using h.exists_circle_reparametrisation h' hf hv
  choose σ' φ' hφ' hper' hsurj' using h'.exists_circle_reparametrisation h hf.symm hv.symm
  choose τ ψ hψ hψ0 hψ1 using h.exists_edge_reparametrisation h' hf hv
  choose τ' ψ' hψ' hψ0' hψ1' using h'.exists_edge_reparametrisation h hf.symm hv.symm
  have hσ : ∀ i, σ' (σ i) = i := fun i =>
    (h.2.2.1 (σ' (σ i)) i (φ' (σ i) (φ i 0)) 0
      (((hφ' (σ i)).2.2.2.1 _ (mem_univ _)).1.trans ((hφ i).2.2.2.1 0 (mem_univ _)).1)).1
  have hσ' : ∀ i, σ (σ' i) = i := fun i =>
    (h'.2.2.1 (σ (σ' i)) i (φ (σ' i) (φ' i 0)) 0
      (((hφ (σ' i)).2.2.2.1 _ (mem_univ _)).1.trans ((hφ' i).2.2.2.1 0 (mem_univ _)).1)).1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hτ : ∀ j, τ' (τ j) = j := fun j =>
    (h.eq_of_edge_proj (t := 1 / 2) (by norm_num) ((hψ' (τ j)).2.1.1 ((hψ j).2.1.1 hhalf))
      (((hψ' (τ j)).2.2.2.1 _ ((hψ j).2.1.1 hhalf)).1.trans ((hψ j).2.2.2.1 _ hhalf).1)).1
  have hτ' : ∀ j, τ (τ' j) = j := fun j =>
    (h'.eq_of_edge_proj (t := 1 / 2) (by norm_num) ((hψ (τ' j)).2.1.1 ((hψ' j).2.1.1 hhalf))
      (((hψ (τ' j)).2.2.2.1 _ ((hψ' j).2.1.1 hhalf)).1.trans ((hψ' j).2.2.2.1 _ hhalf).1)).1
  refine ⟨⟨σ, σ', hσ, hσ'⟩, ⟨τ, τ', hτ, hτ'⟩, fun i => ⟨φ i, hφ i, hper i⟩,
    fun j => ⟨ψ j, hψ j, hψ0 j, hψ1 j⟩, fun x => ?_⟩
  obtain ⟨j, b⟩ := x
  have hp := ((hψ j).2.2.2.1 (endTime b) (endTime_mem_Icc b)).1
  cases b
  · simp only [endTime, hψ0 j] at hp
    exact hp
  · simp only [endTime, hψ1 j] at hp
    exact hp

omit h hf hv [T2Space S] in
/-- Ends of two parametrisations at the same point of a wall have the same state, if the end
points with each state are the same. -/
theorem states_eq {s : Fin nE → Bool → Fin n} {s' : Fin nE' → Bool → Fin n}
    (hs : webStates e s = webStates e' s') {x : Fin nE × Bool} {y : Fin nE' × Bool}
    (hx : (endFrame e x).proj.1 ∈ I.boundary S)
    (hxy : (endFrame e' y).proj = (endFrame e x).proj) : s' y.1 y.2 = s x.1 x.2 := by
  have hmem : (endFrame e x).proj ∈ webStates e' s' (s x.1 x.2) := hs ▸ ⟨hx, x, rfl, rfl⟩
  obtain ⟨-, z, hz, hzs⟩ := hmem
  obtain rfl := h'.eq_of_boundary (x := y) (y := z) (by rw [hxy]; exact hx) (hz.trans hxy.symm)
  exact hzs

end IsWebParam

end Skein
