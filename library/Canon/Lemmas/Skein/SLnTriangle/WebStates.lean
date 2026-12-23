/-
States of a web on the words of its ends.
-/
import Canon.Lemmas.Skein.SLnTriangle.DeformationEnds
import Canon.Lemmas.Skein.SLnTriangle.EndRebracket

/-!
# States on words of ends

Over a connected wall the ends of a web have distinct heights, so they form a word, and the states
of a web are the states of exactly one row of indices of this word; every row occurs on a web with
the same oriented framed points and vertices.

## Main results

* `Skein.SLnTriangle.exists_isEndWord`: words of ends exist.
* `Skein.SLnTriangle.IsEndWord.exists_states_eq`, `Skein.SLnTriangle.IsEndWord.endStates_injective`.
* `Skein.SLnTriangle.IsEndWord.exists_restate`: every row of states occurs.
-/

open scoped Manifold ContDiff
open Set SLnSkein

noncomputable section

namespace Skein.SLnTriangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {W : FramedWeb I S n}
  {L : Word ((S × ℝ) × Bool)}

omit [TopologicalSpace H] [TopologicalSpace S] in
/-- The states are at the leaves. -/
theorem exists_mem_leaves_of_mem_endStates : ∀ (L : Word ((S × ℝ) × Bool))
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) {k : Fin n} {q : S × ℝ},
    q ∈ endStates L j k → ∃ d, (q, d) ∈ L.leaves
  | .unit, _, _, _, h => absurd h id
  | .gen p, _, _, _, h => ⟨p.2, by simp [Word.leaves, show _ = p.1 from h.1]⟩
  | .tensor l r, j, _, _, h => by
    rcases h with h | h
    · obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates l j.1 h
      exact ⟨d, List.mem_append_left _ hd⟩
    · obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates r j.2 h
      exact ⟨d, List.mem_append_right _ hd⟩

omit [TopologicalSpace H] [TopologicalSpace S] in
/-- Every leaf has a state. -/
theorem exists_mem_endStates : ∀ (L : Word ((S × ℝ) × Bool))
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) {p : (S × ℝ) × Bool},
    p ∈ L.leaves → ∃ k, p.1 ∈ endStates L j k
  | .unit, _, p, h => absurd h (List.not_mem_nil (a := p))
  | .gen q, i, p, h => by
    obtain rfl : p = q := List.mem_singleton.1 h
    exact ⟨i, rfl, rfl⟩
  | .tensor l r, j, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, hk⟩ := exists_mem_endStates l j.1 h
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := exists_mem_endStates r j.2 h
      exact ⟨k, Or.inr hk⟩

omit [TopologicalSpace H] [TopologicalSpace S] in
/-- With distinct heights the row of indices is determined by the states. -/
theorem eq_of_endStates_eq : ∀ (L : Word ((S × ℝ) × Bool)),
    L.leaves.Pairwise (fun p q => p.1.2 < q.1.2) →
    ∀ {j j' : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι},
      endStates L j = endStates L j' → j = j'
  | .unit, _, _, _, _ => rfl
  | .gen p, _, j, j', h => by
    have h' : p.1 ∈ endStates (.gen p) j' j :=
      congrFun h j ▸ (⟨rfl, rfl⟩ : p.1 ∈ endStates (R := R) (v := v) (.gen p) j j)
    exact h'.2
  | .tensor l r, hs, j, j', h => by
    obtain ⟨hl, hr, hlr⟩ := List.pairwise_append.1 hs
    have hdisj : ∀ {jl jr k k'} {q : S × ℝ}, q ∈ endStates l jl k →
        q ∉ endStates (R := R) (v := v) (n := n) r jr k' := fun {jl jr k k' q} h1 h2 => by
      obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates (R := R) (n := n) (v := v) l _ h1
      obtain ⟨d', hd'⟩ := exists_mem_leaves_of_mem_endStates (R := R) (n := n) (v := v) r _ h2
      exact lt_irrefl q.2 (hlr (q, d) hd (q, d') hd')
    refine Prod.ext (eq_of_endStates_eq l hl (funext fun k => Set.ext fun q => ?_))
      (eq_of_endStates_eq r hr (funext fun k => Set.ext fun q => ?_))
    · have hk := Set.ext_iff.1 (congrFun h k) q
      exact ⟨fun hq => (hk.1 (Or.inl hq)).elim id fun h' => absurd h' (hdisj hq),
        fun hq => (hk.2 (Or.inl hq)).elim id fun h' => absurd h' (hdisj hq)⟩
    · have hk := Set.ext_iff.1 (congrFun h k) q
      exact ⟨fun hq => (hk.1 (Or.inr hq)).elim (fun h' => absurd hq (hdisj h')) id,
        fun hq => (hk.2 (Or.inr hq)).elim (fun h' => absurd hq (hdisj h')) id⟩

omit [TopologicalSpace H] [TopologicalSpace S] in
/-- A point has one state. -/
theorem endStates_disjoint : ∀ (L : Word ((S × ℝ) × Bool)),
    L.leaves.Pairwise (fun p q => p.1.2 < q.1.2) →
    ∀ (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) {k k' : Fin n} {q : S × ℝ},
      q ∈ endStates L j k → q ∈ endStates L j k' → k = k'
  | .unit, _, _, _, _, _, h, _ => absurd h id
  | .gen _, _, _, _, _, _, h, h' => h.2.trans h'.2.symm
  | .tensor l r, hs, j, k, k', q, h, h' => by
    obtain ⟨hl, hr, hlr⟩ := List.pairwise_append.1 hs
    have hdisj : ∀ {k k'}, q ∈ endStates l j.1 k →
        q ∉ endStates (R := R) (v := v) (n := n) r j.2 k' := fun h1 h2 => by
      obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates (R := R) (n := n) (v := v) l _ h1
      obtain ⟨d', hd'⟩ := exists_mem_leaves_of_mem_endStates (R := R) (n := n) (v := v) r _ h2
      exact lt_irrefl q.2 (hlr (q, d) hd (q, d') hd')
    rcases h with h | h <;> rcases h' with h' | h'
    · exact endStates_disjoint l hl j.1 h h'
    · exact absurd h' (hdisj h)
    · exact absurd h (hdisj h')
    · exact endStates_disjoint r hr j.2 h h'

omit [TopologicalSpace H] [TopologicalSpace S] in
/-- States given at all leaves are the states of a row. -/
theorem exists_endStates_eq (st : Fin n → Set (S × ℝ))
    (hu : ∀ {k k' q}, q ∈ st k → q ∈ st k' → k = k') : ∀ L : Word ((S × ℝ) × Bool),
    (∀ p ∈ L.leaves, ∃ k, p.1 ∈ st k) →
    ∃ j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι,
      ∀ k, endStates L j k = {q | q ∈ st k ∧ ∃ d, (q, d) ∈ L.leaves}
  | .unit, _ => ⟨PUnit.unit, fun k => by simp [endStates, Word.leaves]⟩
  | .gen p, h => by
    obtain ⟨k₀, hk₀⟩ := h p (List.mem_singleton_self p)
    refine ⟨k₀, fun k => Set.ext fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hk₀, p.2, List.mem_singleton_self p⟩
    · rintro ⟨hk, d, hd⟩
      obtain rfl : q = p.1 := congrArg Prod.fst (List.mem_singleton.1 hd)
      exact ⟨rfl, hu hk hk₀⟩
  | .tensor l r, h => by
    obtain ⟨a, ha⟩ := exists_endStates_eq st hu l fun p hp => h p (List.mem_append_left _ hp)
    obtain ⟨b, hb⟩ := exists_endStates_eq st hu r fun p hp => h p (List.mem_append_right _ hp)
    refine ⟨(a, b), fun k => ?_⟩
    show endStates l a k ∪ endStates r b k = _
    rw [ha, hb]
    ext q
    simp only [Word.leaves, List.mem_append, mem_union, mem_ofPred_eq, exists_or]
    tauto

/-- **The states determine the row.** -/
theorem IsEndWord.endStates_injective (h : IsEndWord W L) :
    Function.Injective (endStates (R := R) (n := n) (v := v) L) :=
  fun _ _ => eq_of_endStates_eq L h.1

variable [T2Space S]

/-- **The states of a web are those of a row.** -/
theorem IsEndWord.exists_states_eq (h : IsEndWord W L) :
    ∃ j, W.states = endStates (R := R) (n := n) (v := v) L j := by
  obtain ⟨hs, nC, nE, c, e, hp, hf, hL⟩ := h
  classical
  obtain ⟨nC', nE', c', e', s', hp', -, -, hst⟩ := W.exists_param
  have hu : ∀ {k k' q}, q ∈ W.states k → q ∈ W.states k' → k = k' := by
    intro k k' q h1 h2
    rw [hst] at h1 h2
    obtain ⟨hb, x, rfl, rfl⟩ := h1
    obtain ⟨-, y, hy, rfl⟩ := h2
    rw [hp'.2.2.2.2.2.2.1 y x (by rw [hy]; exact hb) hb (by rw [hy]) (by rw [hy])]
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨t, ht⟩ := exists_webStates_eq hp (fun _ _ => hn.some) hf
    obtain ⟨j, hj⟩ := exists_endStates_eq (R := R) (v := v) W.states hu L fun p hpL => by
      obtain ⟨hb, x, hx, -⟩ := (hL p.1 p.2).1 hpL
      exact ⟨t x.1 x.2, by rw [ht]; exact ⟨hb, x, hx, rfl⟩⟩
    refine ⟨j, funext fun k => ?_⟩
    rw [hj]
    refine Set.ext fun q => ⟨fun hq => ⟨hq, ?_⟩, fun hq => hq.1⟩
    rw [ht] at hq
    obtain ⟨hb, x, rfl, -⟩ := hq
    exact ⟨_, (hL _ _).2 ⟨hb, x, rfl, rfl⟩⟩
  · have hnE : ∀ x : Fin nE × Bool, False := fun x => by
      obtain ⟨nC₁, nE₁, c₁, e₁, s₁, hp₁, hf₁, -, -⟩ := W.exists_param
      by_cases hb : (endFrame e x).proj.1 ∈ I.boundary S
      · obtain ⟨x', -⟩ := exists_endFrame_eq hp hp₁ (hf.symm.trans hf₁) hb
        exact hn ⟨s₁ x'.1 x'.2⟩
      · have hcard := (hp.2.2.2.2.2.2.2 x (by rwa [← I.compl_boundary, mem_compl_iff])).1
        obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun h => hn ⟨⟨0, h⟩⟩
        exact (Set.ncard_ne_zero_of_mem (s := {y | (endFrame e y).proj = (endFrame e x).proj})
          (a := x) rfl) hcard
    obtain ⟨j, hj⟩ := exists_endStates_eq (R := R) (v := v) W.states hu L fun p hpL =>
      ((hL p.1 p.2).1 hpL).2.elim fun x _ => (hnE x).elim
    exact ⟨j, funext fun k => (hn ⟨k⟩).elim⟩

/-- **Every row of states occurs.** -/
theorem IsEndWord.exists_restate (h : IsEndWord W L)
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) :
    ∃ W' : FramedWeb I S n, W'.frames = W.frames ∧ W'.vertices = W.vertices ∧
      W'.states = endStates L j := by
  obtain ⟨hs, nC, nE, c, e, hp, hf, hL⟩ := h
  obtain ⟨nC', nE', c', e', s', hp', hf', hv', -⟩ := W.exists_param
  have hkey : ∀ x : Fin nE' × Bool, (endFrame e' x).proj.1 ∈ I.boundary S →
      ∃ k, (endFrame e' x).proj ∈ endStates L j k := fun x hb => by
    obtain ⟨y, hy, -⟩ := exists_endFrame_eq hp' hp (hf'.symm.trans hf) hb
    exact exists_mem_endStates L j ((hL _ (!y.2)).2 ⟨hb, y, hy, rfl⟩)
  classical
  let t : Fin nE' → Bool → Fin n := fun i b =>
    if hb : (endFrame e' (i, b)).proj.1 ∈ I.boundary S then (hkey (i, b) hb).choose else s' i b
  refine ⟨⟨W.frames, W.vertices, webStates e' t, nC', nE', c', e', t, hp', hf', hv', rfl⟩,
    rfl, rfl, funext fun k => Set.ext fun q => ⟨?_, fun hq => ?_⟩⟩
  · rintro ⟨hb, x, rfl, rfl⟩
    simp only [t, dif_pos hb]
    exact (hkey x hb).choose_spec
  · obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates L j hq
    obtain ⟨hb, y, rfl, -⟩ := (hL q d).1 hd
    obtain ⟨x, hx, -⟩ := exists_endFrame_eq hp hp' (hf.symm.trans hf') hb
    have hbx : (endFrame e' x).proj.1 ∈ I.boundary S := hx ▸ hb
    refine ⟨hb, x, hx, ?_⟩
    simp only [t, dif_pos hbx]
    exact endStates_disjoint L hs j (hkey x hbx).choose_spec (hx.symm ▸ hq)

omit [T2Space S] in
/-- **Over a connected wall the ends of a web form a word.** -/
theorem exists_isEndWord (h : IsPreconnected (I.boundary S)) (W : FramedWeb I S n) :
    ∃ L, IsEndWord W L := by
  obtain ⟨nC, nE, c, e, s, hp, hf, -, -⟩ := W.exists_param
  classical
  let ends := Finset.univ.filter fun x : Fin nE × Bool => (endFrame e x).proj.1 ∈ I.boundary S
  let hts := ends.image fun x => (endFrame e x).proj.2
  have hsel : ∀ a ∈ hts.sort, ∃ x ∈ ends, (endFrame e x).proj.2 = a := fun a ha =>
    Finset.mem_image.1 ((Finset.mem_sort (α := ℝ) (· ≤ ·)).1 ha)
  let at' : {a // a ∈ hts.sort} → (S × ℝ) × Bool := fun a =>
    ((endFrame e (hsel a.1 a.2).choose).proj, !(hsel a.1 a.2).choose.2)
  refine ⟨Word.ofList (hts.sort.attach.map at'), ?_, nC, nE, c, e, hp, hf, fun p d => ?_⟩
  · rw [Word.leaves_ofList, List.pairwise_map]
    have hlt := (Finset.sortedLT_sort hts).pairwise
    have hlt' : (hts.sort.attach.map Subtype.val).Pairwise (· < ·) :=
      (congrArg (List.Pairwise (· < ·)) (List.attach_map_subtype_val hts.sort)).mpr hlt
    refine (List.pairwise_map.1 hlt').imp fun {a b} hab => ?_
    simp only [at', (hsel a.1 a.2).choose_spec.2, (hsel b.1 b.2).choose_spec.2]
    exact hab
  · rw [Word.leaves_ofList, List.mem_map]
    constructor
    · rintro ⟨a, -, ha⟩
      simp only [at', Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨(Finset.mem_filter.1 (hsel a.1 a.2).choose_spec.1).2, _, rfl, rfl⟩
    · rintro ⟨hb, x, rfl, rfl⟩
      have hmem : (endFrame e x).proj.2 ∈ hts.sort :=
        (Finset.mem_sort (α := ℝ) (· ≤ ·)).2
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, hb⟩))
      refine ⟨⟨_, hmem⟩, List.mem_attach _ _, ?_⟩
      obtain ⟨hy, hy'⟩ := (hsel _ hmem).choose_spec
      have hby := (Finset.mem_filter.1 hy).2
      have hcomp : connectedComponentIn (I.boundary S)
          (endFrame e (hsel _ hmem).choose).proj.1 =
            connectedComponentIn (I.boundary S) (endFrame e x).proj.1 :=
        (connectedComponentIn_eq (h.subset_connectedComponentIn hby subset_rfl hb)).trans rfl
      simp only [at', hp.2.2.2.2.2.2.1 _ x hby hb hcomp hy']

end Skein.SLnTriangle
