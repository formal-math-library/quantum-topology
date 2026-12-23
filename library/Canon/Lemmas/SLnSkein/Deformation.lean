/-
What an isotopy of webs keeps: the empty web and the states of the end points.
-/
import Canon.Skein.SLn.Web
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Invariants of isotopies of `n`-webs

An end of an edge that starts on a wall stays on the walls during an isotopy, since an end in the
interior lies at a vertex, hence coincides with another end, while two ends on the walls never
coincide.  So the states that occur at end points are kept, and so is the height order on each
wall.  The empty web is isotopic only to itself.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- Two ends on the walls of a web that give the same point are the same end. -/
theorem IsWebParam.eq_of_boundary {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e)
    {x y : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ I.boundary S)
    (hxy : (endFrame e y).proj = (endFrame e x).proj) : y = x := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h
  exact h7 y x (by rw [hxy]; exact hx) hx (by rw [hxy]) (by rw [hxy])

/-- An end in the interior of a web coincides with another end, when `n ≥ 2`. -/
theorem IsWebParam.exists_ne {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsWebParam n c e) (hn : 2 ≤ n)
    {x : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ I.interior S) :
    ∃ y, y ≠ x ∧ (endFrame e y).proj = (endFrame e x).proj := by
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := h
  have hc := (h8 x hx).1
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_one_lt_ncard (by omega :
    1 < {y | (endFrame e y).proj = (endFrame e x).proj}.ncard) x
  exact ⟨y, hyx, hy⟩

/-- An end that lies on a wall at the start of a deformation lies on a wall at its end, and
conversely; so it does at every time between. -/
theorem boundary_iff_of_family [T2Space S] (hn : 2 ≤ n)
    {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
      (univ ×ˢ Icc 0 1))
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) (hb : _root_.IsClosed (I.boundary S))
    (x : Fin nE × Bool) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (endFrame (e 0) x).proj.1 ∈ I.boundary S ↔ (endFrame (e v) x).proj.1 ∈ I.boundary S := by
  have ht : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hcont : ∀ z : Fin nE × Bool, Continuous fun u => (endFrame (e u) z).proj := fun z =>
    (he z.1).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨trivial, ht z.2⟩
  let A : Set (Icc (0 : ℝ) 1) := {u | (endFrame (e u) x).proj.1 ∈ I.boundary S}
  have hA : IsClosed A := hb.preimage ((continuous_fst.comp (hcont x)).comp continuous_subtype_val)
  have hAo : Aᶜ = ⋃ y ∈ {y | y ≠ x},
      {u : Icc (0 : ℝ) 1 | (endFrame (e u) y).proj = (endFrame (e u) x).proj} := by
    ext u
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, A]
    refine ⟨fun h => ?_, fun ⟨y, hy, hxy⟩ h => hy ((hw u u.2).eq_of_boundary h hxy)⟩
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at h
    obtain ⟨y, hy, hxy⟩ := (hw u u.2).exists_ne hn h
    exact ⟨y, hy, hxy⟩
  have hAc : IsClosed Aᶜ := hAo ▸ (toFinite _).isClosed_biUnion fun y _ =>
    isClosed_eq ((hcont y).comp continuous_subtype_val) ((hcont x).comp continuous_subtype_val)
  have h01 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ A ↔ (⟨v, hv⟩ : Icc (0 : ℝ) 1) ∈ A := by
    rcases isClopen_iff.1 ⟨hA, isClosed_compl_iff.1 hAc⟩ with h | h <;> simp [h]
  exact h01

/-- One isotopy step keeps the states that occur at end points. -/
theorem FramedWeb.Deformation.states_eq_empty_iff [T2Space S] (hn : 2 ≤ n)
    (hb : _root_.IsClosed (I.boundary S)) {W W' : FramedWeb I S n} (h : W.Deformation W') (k : Fin n) :
    W.states k = ∅ ↔ W'.states k = ∅ := by
  obtain ⟨nC, nE, c, e, s, -, he, hw, -, -, hs, -, -, hs'⟩ := h
  rw [hs, hs']
  have hx := fun x => boundary_iff_of_family hn (fun j => (he j).1) hw hb x (v := 1) (by simp)
  simp only [webStates, eq_empty_iff_forall_notMem, mem_ofPred_eq, not_and, not_exists]
  constructor
  · rintro h p hp x hxp hk
    exact h _ ((hx x).2 (hxp ▸ hp)) x rfl hk
  · rintro h p hp x hxp hk
    exact h _ ((hx x).1 (hxp ▸ hp)) x rfl hk

/-- Isotopic webs have the same states at their end points, as sets of states that occur. -/
theorem FramedWeb.Isotopic.states_eq_empty_iff [T2Space S] (hn : 2 ≤ n)
    (hb : _root_.IsClosed (I.boundary S)) {W W' : FramedWeb I S n} (h : W.Isotopic W') (k : Fin n) :
    W.states k = ∅ ↔ W'.states k = ∅ := by
  induction h with
  | rel _ _ h => exact Deformation.states_eq_empty_iff hn hb h k
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The end points with the state `i` lie below those with the state `j` on every wall. -/
def FramedWeb.StatesBelow (W : FramedWeb I S n) (i j : Fin n) : Prop :=
  ∀ p ∈ W.states i, ∀ q ∈ W.states j,
    connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 → p.2 < q.2

/-- One isotopy step keeps the height order of two different states on each wall. -/
theorem FramedWeb.Deformation.statesBelow_iff [T2Space S] (hn : 2 ≤ n)
    (hb : _root_.IsClosed (I.boundary S)) {W W' : FramedWeb I S n} (h : W.Deformation W')
    {i j : Fin n} (hij : i ≠ j) : W.StatesBelow i j ↔ W'.StatesBelow i j := by
  obtain ⟨nC, nE, c, e, s, -, he, hw, -, -, hs, -, -, hs'⟩ := h
  have ht : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hcont : ∀ z : Fin nE × Bool, Continuous fun u => (endFrame (e u) z).proj := fun z =>
    (he z.1).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨trivial, ht z.2⟩
  have hB : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, (endFrame (e 0) x).proj.1 ∈ I.boundary S →
      (endFrame (e u) x).proj.1 ∈ I.boundary S := fun x u hu h =>
    (boundary_iff_of_family hn (fun j => (he j).1) hw hb x hu).1 h
  have h10 : ∀ x, (endFrame (e 1) x).proj.1 ∈ I.boundary S →
      (endFrame (e 0) x).proj.1 ∈ I.boundary S := fun x h =>
    (boundary_iff_of_family hn (fun j => (he j).1) hw hb x (by simp)).2 h
  have hwall : ∀ x, (endFrame (e 0) x).proj.1 ∈ I.boundary S → ∀ u ∈ Icc (0 : ℝ) 1,
      connectedComponentIn (I.boundary S) (endFrame (e u) x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame (e 0) x).proj.1 := fun x hx u hu =>
    (connectedComponentIn_eq ((isPreconnected_Icc.image _
      (continuous_fst.comp (hcont x)).continuousOn).subset_connectedComponentIn
        ⟨0, by simp, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hB x v hv hx) ⟨u, hu, rfl⟩)).symm
  have hlt : ∀ x y, x ≠ y → (endFrame (e 0) x).proj.1 ∈ I.boundary S →
      (endFrame (e 0) y).proj.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) (endFrame (e 0) x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame (e 0) y).proj.1 →
      ((endFrame (e 0) x).proj.2 < (endFrame (e 0) y).proj.2 ↔
        (endFrame (e 1) x).proj.2 < (endFrame (e 1) y).proj.2) := by
    intro x y hne hx hy hxy
    have hne' : ∀ u ∈ Icc (0 : ℝ) 1, (endFrame (e u) x).proj.2 ≠ (endFrame (e u) y).proj.2 :=
      fun u hu h => by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := hw u hu
      exact hne (h7 x y (hB x u hu hx) (hB y u hu hy) (by rw [hwall x hx u hu, hwall y hy u hu, hxy]) h)
    have hc : ∀ z, ContinuousOn (fun u => (endFrame (e u) z).proj.2) (Icc (0 : ℝ) 1) := fun z =>
      (continuous_snd.comp (hcont z)).continuousOn
    constructor <;> intro h <;> by_contra h' <;> rw [not_lt] at h'
    · obtain ⟨u, hu, hu'⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (hc x) (hc y) h.le h'
      exact hne' u hu hu'
    · obtain ⟨u, hu, hu'⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one)
        (right_mem_Icc.2 zero_le_one) (hc y) (hc x) h' h.le
      exact hne' u hu hu'.symm
  rw [StatesBelow, StatesBelow, hs, hs']
  have h1 : ∀ x, (endFrame (e 0) x).proj.1 ∈ I.boundary S →
      (endFrame (e 1) x).proj.1 ∈ I.boundary S := fun x => hB x 1 (by simp)
  constructor
  · rintro h p ⟨hp, x, rfl, hk⟩ q ⟨hq, y, rfl, hk'⟩ hc
    have hxy : x ≠ y := fun e => hij (hk.symm.trans (e ▸ hk'))
    have hc0 : connectedComponentIn (I.boundary S) (endFrame (e 0) x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame (e 0) y).proj.1 := by
      rw [← hwall x (h10 x hp) 1 (by simp), ← hwall y (h10 y hq) 1 (by simp), hc]
    exact (hlt x y hxy (h10 x hp) (h10 y hq) hc0).1
      (h _ ⟨h10 x hp, x, rfl, hk⟩ _ ⟨h10 y hq, y, rfl, hk'⟩ hc0)
  · rintro h p ⟨hp, x, rfl, hk⟩ q ⟨hq, y, rfl, hk'⟩ hc
    have hxy : x ≠ y := fun e => hij (hk.symm.trans (e ▸ hk'))
    exact (hlt x y hxy hp hq hc).2 (h _ ⟨h1 x hp, x, rfl, hk⟩ _ ⟨h1 y hq, y, rfl, hk'⟩
      (by rw [hwall x hp 1 (by simp), hwall y hq 1 (by simp), hc]))

/-- Isotopic webs have the same height order of two different states on each wall. -/
theorem FramedWeb.Isotopic.statesBelow_iff [T2Space S] (hn : 2 ≤ n)
    (hb : _root_.IsClosed (I.boundary S)) {W W' : FramedWeb I S n} (h : W.Isotopic W')
    {i j : Fin n} (hij : i ≠ j) : W.StatesBelow i j ↔ W'.StatesBelow i j := by
  induction h with
  | rel _ _ h => exact Deformation.statesBelow_iff hn hb h hij
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A web with no oriented framed points is the empty web. -/
theorem FramedWeb.eq_empty_of_frames {W : FramedWeb I S n} (h : W.frames = ∅) : W = ∅ := by
  obtain ⟨nC, nE, c, e, s, -, hf, hv, hs⟩ := W.exists_param
  have hE : IsEmpty (Fin nE) := ⟨fun j => by
    have : (⟨(e j 0).proj, (1 : ℝ) • curveVelocity (e j) (Icc 0 1) 0, (1 : ℝ) • (e j 0).2 +
        (0 : ℝ) • curveVelocity (e j) (Icc 0 1) 0⟩ :
          TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames :=
      hf ▸ Or.inr (mem_iUnion.2 ⟨j, 0, ⟨le_rfl, zero_le_one⟩, 1, 1, 0, one_pos, one_pos, rfl⟩)
    simp [h] at this⟩
  refine FramedWeb.ext h ?_ (funext fun k => ?_)
  · exact hv.trans (eq_empty_iff_forall_notMem.2 fun p ⟨_, x, _⟩ => isEmptyElim x.1)
  · exact (congrFun hs k).trans (eq_empty_iff_forall_notMem.2 fun p ⟨_, x, _⟩ => isEmptyElim x.1)

/-- A web with the same parametrisation at another time of a deformation is empty with it. -/
theorem FramedWeb.Deformation.frames_eq_empty_iff {W W' : FramedWeb I S n}
    (h : W.Deformation W') : W.frames = ∅ ↔ W'.frames = ∅ := by
  obtain ⟨nC, nE, c, e, s, -, -, -, hf, -, -, hf', -, -⟩ := h
  have key : ∀ u, webFrames (c u) (e u) = ∅ ↔ nC = 0 ∧ nE = 0 := fun u => by
    refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
    · by_contra hne
      exact (eq_empty_iff_forall_notMem.1 h) _ (Or.inl (mem_iUnion.2
        ⟨⟨0, Nat.pos_of_ne_zero hne⟩, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩))
    · by_contra hne
      exact (eq_empty_iff_forall_notMem.1 h) _ (Or.inr (mem_iUnion.2
        ⟨⟨0, Nat.pos_of_ne_zero hne⟩, 0, ⟨le_rfl, zero_le_one⟩, 1, 1, 0, one_pos, one_pos, rfl⟩))
    · rintro ⟨rfl, rfl⟩
      simp [webFrames]
  rw [hf, hf', key, key]

/-- The empty web is isotopic only to itself. -/
theorem FramedWeb.Isotopic.eq_empty_iff {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    W = ∅ ↔ W' = ∅ := by
  have key : ∀ V : FramedWeb I S n, V = ∅ ↔ V.frames = ∅ := fun V =>
    ⟨fun h => h ▸ rfl, FramedWeb.eq_empty_of_frames⟩
  rw [key, key]
  induction h with
  | rel _ _ h => exact Deformation.frames_eq_empty_iff h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Skein
