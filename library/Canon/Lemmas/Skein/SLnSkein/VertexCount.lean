/-
The number of vertices of a stated web.
-/
import Canon.Skein.SLn.Stated
import Mathlib.Topology.Order.IntermediateValue

/-!
# The number of vertices of a stated web

A web has finitely many vertices; their number is an invariant of isotopy, for `n ≥ 2`, is
additive in stacks and changes in a move in a ball by the vertices of the pictures only.  The
invariance rests on the fact that an end stays a vertex or stays on the wall during a
deformation: the first condition is that another end is at the same place, a closed condition,
and the second is closed as the boundary is.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- A web has finitely many vertices. -/
theorem finite_vertices (W : FramedWeb I S n) : W.vertices.Finite := by
  obtain ⟨nC, nE, c, e, s, -, -, hv, -⟩ := W.exists_param
  refine (Set.finite_range fun x => (endFrame e x).proj).subset ?_
  rw [hv]
  rintro p ⟨-, x, hx⟩
  exact ⟨x, hx⟩

/-- The vertices of a web are points of it. -/
theorem vertices_subset_carrier (W : FramedWeb I S n) : W.vertices ⊆ W.carrier := by
  obtain ⟨nC, nE, c, e, s, -, hf, hv, -⟩ := W.exists_param
  rintro p hp
  rw [hv] at hp
  obtain ⟨-, x, rfl⟩ := hp
  have ht : endTime x.2 ∈ Icc (0 : ℝ) 1 := by
    cases x.2 <;> simp [endTime]
  refine ⟨⟨(e x.1 (endTime x.2)).proj,
    (1 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2),
    (1 : ℝ) • (e x.1 (endTime x.2)).2 +
      (0 : ℝ) • curveVelocity (e x.1) (Icc 0 1) (endTime x.2)⟩, ?_, rfl⟩
  rw [hf]
  exact .inr (mem_iUnion.2 ⟨x.1, endTime x.2, ht, 1, 1, 0, one_pos, one_pos, rfl⟩)

/-- Each vertex of a web is the place of exactly `n` ends. -/
theorem ncard_interiorEnds {nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e) :
    {x : Fin nE × Bool | (endFrame e x).proj.1 ∈ I.interior S}.ncard =
      n * (webVertices e).ncard := by
  classical
  have hfin : (webVertices e).Finite :=
    (Set.finite_range fun x => (endFrame e x).proj).subset fun p ⟨_, x, hx⟩ => ⟨x, hx⟩
  rw [ncard_eq_toFinset_card', ncard_eq_toFinset_card _ hfin]
  have himg : hfin.toFinset =
      ({x : Fin nE × Bool | (endFrame e x).proj.1 ∈ I.interior S}.toFinset).image
        fun x => (endFrame e x).proj := by
    ext p
    simp only [Finite.mem_toFinset, Finset.mem_image, mem_toFinset, mem_ofPred_eq, webVertices]
    constructor
    · rintro ⟨hp, x, rfl⟩
      exact ⟨x, hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x, rfl⟩
  rw [himg, Finset.card_eq_sum_card_image fun x => (endFrame e x).proj]
  rw [Finset.sum_const_nat (m := n), mul_comm]
  intro p hp
  simp only [Finset.mem_image, mem_toFinset, mem_ofPred_eq] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  rw [← (h.2.2.2.2.2.2.2 x hx).1, ncard_eq_toFinset_card']
  congr 1
  ext y
  simp only [Finset.mem_filter, mem_toFinset, mem_ofPred_eq, and_iff_right_iff_imp]
  intro hy
  rw [hy]
  exact hx

/-- During a deformation through webs an end stays on the wall or stays a vertex. -/
theorem interior_end_iff [T2Space S] (hn : 2 ≤ n) {nC nE : ℕ}
    {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
      (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) (x : Fin nE × Bool) :
    (endFrame (e 0) x).proj.1 ∈ I.interior S ↔ (endFrame (e 1) x).proj.1 ∈ I.interior S := by
  have hcont : ∀ y : Fin nE × Bool, Continuous fun u => (endFrame (e u) y).proj := fun y => by
    have ht : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
    exact (he y.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨mem_univ _, ht⟩
  let A : Set ℝ := {u | (endFrame (e u) x).proj.1 ∈ I.boundary S}
  let C : Set ℝ := ⋃ y ∈ {y : Fin nE × Bool | y ≠ x},
    {u | (endFrame (e u) y).proj = (endFrame (e u) x).proj}
  have hA : _root_.IsClosed A :=
    (I.isClosed_boundary (n := ∞) (by simp)).preimage (continuous_fst.comp (hcont x))
  have hC : _root_.IsClosed C :=
    (Set.toFinite _).isClosed_biUnion fun y _ => isClosed_eq (hcont y) (hcont x)
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ((endFrame (e u) x).proj.1 ∈ I.interior S ↔ u ∈ C) := by
    intro u hu
    obtain ⟨-, -, -, -, -, -, hwall, hvert⟩ := hp u hu
    constructor
    · intro hx
      obtain ⟨hcard, -⟩ := hvert x hx
      obtain ⟨y, hy, hne⟩ := exists_ne_of_one_lt_ncard (hcard ▸ hn) x
      exact mem_iUnion₂.2 ⟨y, hne, hy⟩
    · intro hu'
      obtain ⟨y, hne, hy⟩ := mem_iUnion₂.1 hu'
      rw [← I.compl_boundary]
      intro hx
      change (endFrame (e u) y).proj = (endFrame (e u) x).proj at hy
      exact hne (hwall y x (by rw [hy]; exact hx) hx (by rw [hy]) (by rw [hy]))
  have hcover : Icc (0 : ℝ) 1 ⊆ A ∪ C := by
    intro u hu
    by_cases hx : u ∈ A
    · exact .inl hx
    · refine .inr ((hint u hu).1 ?_)
      rw [← I.compl_boundary]
      exact hx
  have hdis : ∀ u ∈ Icc (0 : ℝ) 1, ¬ (u ∈ A ∧ u ∈ C) := by
    rintro u hu ⟨hA', hC'⟩
    have h := (hint u hu).2 hC'
    rw [← I.compl_boundary] at h
    exact h hA'
  have h := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) A C hA hC
    hcover
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ∈ C → v ∈ C := by
    intro u hu v hv huC
    by_contra hvC
    obtain ⟨z, hz, hzA, hzC⟩ := h ⟨v, hv, (hcover hv).resolve_right hvC⟩ ⟨u, hu, huC⟩
    exact hdis z hz ⟨hzA, hzC⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [hint 0 h0, hint 1 h1]
  exact ⟨key 0 h0 1 h1, key 1 h1 0 h0⟩

/-- **Isotopic webs have equally many vertices**, for `n ≥ 2`. -/
theorem Isotopic.ncard_vertices_eq [T2Space S] (hn : 2 ≤ n) {W W' : FramedWeb I S n}
    (h : W.Isotopic W') : W.vertices.ncard = W'.vertices.ncard := by
  induction h with
  | rel W W' h =>
    obtain ⟨nC, nE, c, e, s, -, he, hp, -, hv, -, -, hv', -⟩ := h
    rw [hv, hv']
    refine Nat.eq_of_mul_eq_mul_left (show 0 < n by omega) ?_
    rw [← ncard_interiorEnds (hp 0 ⟨le_rfl, zero_le_one⟩),
      ← ncard_interiorEnds (hp 1 ⟨zero_le_one, le_rfl⟩)]
    exact congrArg Set.ncard (Set.ext fun x => interior_end_iff hn (fun j => (he j).1) hp x)
  | refl W => rfl
  | symm W W' _ ih => exact ih.symm
  | trans W W' W'' _ _ ih ih' => exact ih.trans ih'

/-- The vertices of a stack are those of the two webs stacked. -/
theorem IsStack.ncard_vertices_eq [T2Space S] (hn : 2 ≤ n) {W₁ W₂ W : FramedWeb I S n}
    (h : IsStack W₁ W₂ W) :
    W.vertices.ncard = W₁.vertices.ncard + W₂.vertices.ncard := by
  obtain ⟨U₁, U₂, h₁, h₂, hpos, hneg, -, hv, -⟩ := h
  rw [hv, h₁.ncard_vertices_eq hn, h₂.ncard_vertices_eq hn]
  refine ncard_union_eq (Set.disjoint_left.2 fun z hz₁ hz₂ => ?_) U₁.finite_vertices
    U₂.finite_vertices
  exact lt_asymm (hpos z (U₁.vertices_subset_carrier hz₁)) (hneg z (U₂.vertices_subset_carrier hz₂))

/-- Two webs that agree outside a set differ in their numbers of vertices as their parts inside
do. -/
theorem AgreeOutside.ncard_vertices_add {B : Set (S × ℝ)} {W W' : FramedWeb I S n}
    (h : AgreeOutside B W W') :
    W.vertices.ncard + (W'.vertices ∩ B).ncard = W'.vertices.ncard + (W.vertices ∩ B).ncard := by
  have h1 := ncard_inter_add_ncard_sdiff_eq_ncard W.vertices B W.finite_vertices
  have h2 := ncard_inter_add_ncard_sdiff_eq_ncard W'.vertices B W'.finite_vertices
  rw [h.2.1] at h1
  omega

end Skein.FramedWeb
