/-
The square of the erasures of an edge and of a vertex off it.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# The square of an edge erasure and a vertex erasure

When a vertex of valency two lies off an edge that can be erased, it has valency two after the
edge is erased, and the edge can be erased after the vertex.  The four erasures commute on darts.

## Main results

* `exists_eraseSquare`: the square.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'} {κ : D₁ → D} {v : D} {ι : D' → D} {d : D} {d₁ : D₁}

/-- The rotation after an edge is erased, at a dart followed by a dart off the edge. -/
theorem apply_rot_of_notMem (hE : M.IsEdgeErasure M' ι d) {x : D'}
    (hx : M.rot (ι x) ∉ ({d, M.flip d} : Set D)) : ι (M'.rot x) = M.rot (ι x) := by
  obtain ⟨n, hn, hlt⟩ := hE.rot_apply x
  rcases n with _ | n
  · exact hn
  · exact absurd (hlt 0 n.succ_pos) hx

/-- **The square of the erasures of an edge and of a vertex off it.** -/
theorem exists_eraseSquare (h : M.IsVertexErasure M₁ κ v) (hE : M.IsEdgeErasure M' ι d)
    (hd : κ d₁ = d) (hne : κ d₁ ≠ M.flip v) (hne' : κ d₁ ≠ M.flip (M.rot v)) :
    ∃ (D₁' V₁' E₁' F₁' : Type t) (_ : Finite D₁') (M₁' : CombinatorialMapB D₁' V₁' E₁' F₁')
      (κ' : D₁' → D') (ι₁ : D₁' → D₁) (v' : D'),
      M'.IsVertexErasure M₁' κ' v' ∧ M₁.IsEdgeErasure M₁' ι₁ d₁ ∧
        (∀ x, ι (κ' x) = κ (ι₁ x)) ∧ ι v' = v := by
  subst hd
  have hfl : κ (M₁.flip d₁) = M.flip (κ d₁) := h.flip_apply d₁ hne hne'
  have hpair : ∀ z, κ z ∈ ({κ d₁, M.flip (κ d₁)} : Set D) ↔ z ∈ ({d₁, M₁.flip d₁} : Set D₁) :=
    fun z => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hfl, h.injective.eq_iff]
  have hv₁ : M₁.vert d₁ ≠ M₁.vert (M₁.flip d₁) := by
    rw [Ne, h.vert_eq_iff, hfl]
    exact hE.vert_ne
  have hf₁ : M₁.face d₁ ≠ M₁.face (M₁.flip d₁) := by
    rw [Ne, h.face_eq_iff, hfl]
    exact hE.face_ne
  obtain ⟨D₁', V₁', E₁', F₁', _, M₁', ι₁, hE₁⟩ := M₁.exists_isEdgeErasure hv₁ hf₁
  have hout : ∀ y, y ∉ Set.range κ → y ∉ ({κ d₁, M.flip (κ d₁)} : Set D) := fun y hy e => by
    rcases e with rfl | rfl
    exacts [hy ⟨d₁, rfl⟩, hy ⟨_, hfl⟩]
  have hv : v ∉ Set.range κ := by simp [h.range_eq]
  have hr : M.rot v ∉ Set.range κ := by simp [h.range_eq]
  have hκ : ∀ x, κ (ι₁ x) ∈ Set.range ι := fun x => by
    rw [hE.range_eq, Set.mem_compl_iff, hpair]
    exact fun e => e.elim (hE₁.ne_left x) (hE₁.ne_right x)
  choose κ' hκ' using hκ
  obtain ⟨v', hv'⟩ : v ∈ Set.range ι := by
    rw [hE.range_eq]
    exact hout v hv
  subst hv'
  have hrot : ι (M'.rot v') = M.rot (ι v') := apply_rot_of_notMem hE (hout _ hr)
  have hrot₂ : ι (M'.rot (M'.rot v')) = ι v' := by
    rw [apply_rot_of_notMem hE (by rw [hrot, h.rot_rot]; exact hout _ hv), hrot, h.rot_rot]
  have hit : ∀ (z : D₁) (n : ℕ), κ ((⇑M₁.rot)^[n] z) = (⇑M.rot)^[n] (κ z) := fun z n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.rot_apply, ih]
  refine ⟨D₁', V₁', E₁', F₁', ‹_›, M₁', κ', ι₁, v', ⟨hE.injective hrot₂, fun e => h.rot_ne ?_,
    fun e => h.rot_ne_flip ?_, fun x y e => ?_, ?_, fun x => ?_, fun x hx hx' => ?_,
    fun x hx => ?_⟩, hE₁, hκ', rfl⟩
  · rw [← hrot, e]
  · rw [← hrot, e, hE.flip_apply]
  · exact hE₁.injective (h.injective (by rw [← hκ', e, hκ']))
  · ext y
    have hy : ι y ∈ Set.range κ ↔ y ∉ ({v', M'.rot v'} : Set D') := by
      rw [h.range_eq, Set.mem_compl_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hrot, hE.injective.eq_iff]
    refine ⟨?_, fun hy' => ?_⟩
    · rintro ⟨x, rfl⟩
      exact hy.1 ⟨ι₁ x, (hκ' x).symm⟩
    · obtain ⟨z, hz⟩ := hy.2 hy'
      have hzn : z ∉ ({d₁, M₁.flip d₁} : Set D₁) := by
        rw [← hpair, hz]
        exact fun e => e.elim (hE.ne_left y) (hE.ne_right y)
      obtain ⟨x, rfl⟩ := hE₁.exists_eq (fun e => hzn (Or.inl e)) (fun e => hzn (Or.inr e))
      exact ⟨x, hE.injective ((hκ' x).trans hz)⟩
  · apply hE.injective
    obtain ⟨n, hn, hlt⟩ := hE₁.rot_apply x
    obtain ⟨m, hm, hlt'⟩ := hE.rot_apply (κ' x)
    rw [hκ', hn, hit, hm, hκ']
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · have := hlt' n hnm
      rw [hκ', ← hit, ← hn, hpair] at this
      exact absurd this fun e => e.elim (hE₁.ne_left _) (hE₁.ne_right _)
    · rfl
    · have := hlt m hnm
      rw [← hpair, hit, ← hκ', ← hm] at this
      exact absurd this fun e => e.elim (hE.ne_left _) (hE.ne_right _)
  · apply hE.injective
    rw [hκ', hE₁.flip_apply, hE.flip_apply, hκ']
    refine h.flip_apply _ (fun e => hx ?_) fun e => hx' ?_
    · exact hE.injective (by rw [hκ', e, hE.flip_apply])
    · exact hE.injective (by rw [hκ', e, hE.flip_apply, hrot])
  · apply hE.injective
    rw [hκ', hE₁.flip_apply, hE.flip_apply, hrot,
      h.flip_apply_flip _ (by rw [← hκ', hx, hE.flip_apply])]

end ShortProofs.TuraevViroExtended
