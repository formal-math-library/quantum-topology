import Canon.Lemmas.StateCircles.CurvesAvoiding
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The alternating sum of the state sums of the sublinks

Setting of `Canon.Lemmas.StateCircles.Basic`, with a set `L` of crossings that carry over and
under information and a fixed pairing `g₀` at the other crossings.  When the crossings of `L` are
passed straight through, the darts fall into closed curves, the components of a link.  For a
union `T` of components let the crossings of `L` with all four darts in `T` be smoothed in all
ways and the others be passed through: the state sum is that of the sublink `T`, times one loop
value for each component outside `T`.  Their alternating sum over the unions `T` that contain a
set `S` of darts is `StateCircles.sublinkSum`; for `S = ∅` it is the Kauffman bracket of the link
with `z - δ` on every component, `δ = -A² - A⁻²`.

## Main results

* `StateCircles.sublinkSum_sub_swapAt`: the change of the sum under a crossing change is
  `A - A⁻¹` times the difference of the sums at the two smoothings of the crossing.
* `StateCircles.pow_dvd_sublinkSum_sub_swapAt`: hence, if for both smoothings the sums are
  divisible by `η` to the number of components avoiding the set, and `η` divides `A - A⁻¹`, then
  so is the change.
-/

open Finset

namespace StateCircles

variable {H C : Type*}

section Swap

variable [DecidableEq C]

/-- The smoothing `a` with its value at the crossing `c` replaced by that of `b`. -/
def swapAt (cr : H → C) (c : C) (a b : H → H) : H → H :=
  fun d => if cr d = c then b d else a d

variable {α a b : H → H} {cr : H → C}

/-- Passing straight through is not affected by a crossing change, and neither is any pairing
away from the changed crossing. -/
theorem triPairing_swapAt (hS : IsSmoothingPair α a b cr) (c : C) (g g' : C → Fin 3)
    (hoff : ∀ x, x ≠ c → g x = g' x)
    (hc : g c = 0 ∧ g' c = 1 ∨ g c = 1 ∧ g' c = 0 ∨ g c = 2 ∧ g' c = 2) :
    triPairing (StateCircles.swapAt cr c a b) (StateCircles.swapAt cr c b a) cr g =
      triPairing a b cr g' := by
  funext d
  unfold triPairing StateCircles.swapAt
  by_cases h : cr d = c
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h, h1, h2]
    · simp [h, h1, h2]
    · simp [h, h1, h2, hS.cr_a, hS.a_b]
  · simp [h, hS.cr_b, hoff _ h]

variable {R : Type*} [CommRing R]

/-- The state sum expanded at one live crossing. -/
theorem stateSumAt_of_mem (A : Rˣ) (α a b : H → H) (cr : H → C) (g : C → Fin 3) {L : Finset C}
    {c : C} (hc : c ∈ L) :
    stateSumAt A α a b cr g L =
      (A : R) * stateSumAt A α a b cr (Function.update g c 0) (L.erase c) +
      ((A⁻¹ : Rˣ) : R) * stateSumAt A α a b cr (Function.update g c 1) (L.erase c) := by
  obtain ⟨L', hcL', rfl⟩ : ∃ L', c ∉ L' ∧ L = insert c L' :=
    ⟨L.erase c, Finset.notMem_erase c L, (Finset.insert_erase hc).symm⟩
  rw [Finset.erase_insert hcL']
  unfold stateSumAt
  rw [Finset.sum_powerset_insert hcL', add_comm, Finset.mul_sum, Finset.mul_sum]
  have hst : ∀ T ∈ L'.powerset, ∀ k : Fin 3, ∀ T' : Finset C,
      (∀ x, x ∈ L' → (x ∈ T' ↔ x ∈ T)) → (c ∈ T' ↔ k = 0) → (k = 0 ∨ k = 1) →
      liveState g (insert c L') T' = liveState (Function.update g c k) L' T := by
    intro T _ k T' h1 h2 h3
    funext x
    unfold liveState
    by_cases hx : x = c
    · subst hx
      rw [if_pos (Finset.mem_insert_self _ _), if_neg hcL', Function.update_self]
      rcases h3 with rfl | rfl
      · rw [if_pos (h2.2 rfl)]
      · rw [if_neg fun h => absurd (h2.1 h) (by decide)]
    · by_cases hxL : x ∈ L'
      · rw [if_pos (Finset.mem_insert_of_mem hxL), if_pos hxL]
        exact if_congr (h1 x hxL) rfl rfl
      · rw [if_neg hxL, if_neg fun h => hxL ((Finset.mem_insert.1 h).resolve_left hx),
          Function.update_of_ne hx]
  congr 1 <;> refine Finset.sum_congr rfl fun T hT => ?_
  · have hcT : c ∉ T := fun h => hcL' (Finset.mem_powerset.1 hT h)
    rw [hst T hT 0 (insert c T)
        (fun x hx => ⟨fun h => (Finset.mem_insert.1 h).resolve_left fun e => hcL' (e ▸ hx),
          Finset.mem_insert_of_mem⟩) (by simp) (Or.inl rfl),
      Finset.card_insert_of_notMem hcT, Finset.card_insert_of_notMem hcL', Nat.add_sub_add_right,
      pow_succ]
    ring
  · have hcT : c ∉ T := fun h => hcL' (Finset.mem_powerset.1 hT h)
    have hle : T.card ≤ L'.card := Finset.card_le_card (Finset.mem_powerset.1 hT)
    rw [hst T hT 1 T (fun x _ => Iff.rfl) (by simp [hcT]) (Or.inr rfl),
      Finset.card_insert_of_notMem hcL',
      show L'.card + 1 - T.card = L'.card - T.card + 1 by omega, pow_succ]
    ring

/-- A crossing change at a live crossing exchanges the two terms of its expansion. -/
theorem stateSumAt_sub_swapAt (A : Rˣ) (hS : IsSmoothingPair α a b cr) (g : C → Fin 3)
    {L : Finset C} {c : C} (hc : c ∈ L) :
    stateSumAt A α a b cr g L -
        stateSumAt A α (StateCircles.swapAt cr c a b) (StateCircles.swapAt cr c b a) cr g L =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) * (stateSumAt A α a b cr (Function.update g c 0) (L.erase c) -
        stateSumAt A α a b cr (Function.update g c 1) (L.erase c)) := by
  have key : ∀ k k' : Fin 3, (k = 0 ∧ k' = 1 ∨ k = 1 ∧ k' = 0) →
      stateSumAt A α (StateCircles.swapAt cr c a b) (StateCircles.swapAt cr c b a) cr
          (Function.update g c k) (L.erase c) =
        stateSumAt A α a b cr (Function.update g c k') (L.erase c) := by
    intro k k' hk
    unfold stateSumAt
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [triPairing_swapAt hS c _ (liveState (Function.update g c k') (L.erase c) T)]
    · intro x hx
      simp [liveState, Function.update_of_ne hx]
    · have e : ∀ k : Fin 3, liveState (Function.update g c k) (L.erase c) T c = k := by
        intro k
        simp [liveState]
      rw [e, e]
      rcases hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rw [stateSumAt_of_mem A α a b cr g hc, stateSumAt_of_mem A α (StateCircles.swapAt cr c a b)
    (StateCircles.swapAt cr c b a) cr g hc, key 0 1 (Or.inl ⟨rfl, rfl⟩),
    key 1 0 (Or.inr ⟨rfl, rfl⟩)]
  ring

/-- A crossing change at a crossing that is passed straight through changes nothing. -/
theorem stateSumAt_swapAt_of_notMem (A : Rˣ) (hS : IsSmoothingPair α a b cr) (g : C → Fin 3)
    {L : Finset C} {c : C} (hc : c ∉ L) (hg : g c = 2) :
    stateSumAt A α (StateCircles.swapAt cr c a b) (StateCircles.swapAt cr c b a) cr g L =
      stateSumAt A α a b cr g L := by
  unfold stateSumAt
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [triPairing_swapAt hS c _ (liveState g L T) (fun _ _ => rfl)]
  have e : liveState g L T c = 2 := by rw [liveState_of_notMem_live hc, hg]
  exact Or.inr (Or.inr ⟨e, e⟩)

end Swap

section Sum

variable [Fintype H] [DecidableEq H] [DecidableEq C]

/-- The crossings of `L` all of whose darts lie in `T`. -/
def liveWithin (cr : H → C) (L : Finset C) (T : Finset H) : Finset C :=
  L.filter fun c => ∀ d, cr d = c → d ∈ T

open Classical in
/-- The unions of closed curves of `τ` that contain the set `S`. -/
noncomputable def saturatedOver (α τ : H → H) (S : Finset H) : Finset (Finset H) :=
  Finset.univ.filter fun T => S ⊆ T ∧ (circleSetoid α τ).IsSaturated (T : Set H)

/-- A set lies in `saturatedOver α τ S` when it contains `S` and is saturated for the circles. -/
theorem mem_saturatedOver {α τ : H → H} {S T : Finset H} :
    T ∈ saturatedOver α τ S ↔ S ⊆ T ∧ (circleSetoid α τ).IsSaturated (T : Set H) := by
  simp [saturatedOver]

variable {R : Type*} [CommRing R]

/-- The term of a union `T` of components in the alternating sum: a sign for every component
outside `T` times the state sum in which only the crossings inside `T` are smoothed. -/
noncomputable def sublinkTerm (A : Rˣ) (α a b : H → H) (cr : H → C) (g₀ : C → Fin 3)
    (L : Finset C) (T : Finset H) : R :=
  (-1) ^ curvesAvoiding α (triPairing a b cr (passOn g₀ L)) (T : Set H) *
    stateSumAt A α a b cr (passOn g₀ L) (liveWithin cr L T)

/-- The alternating sum of the state sums of the sublinks that contain the set `S` of darts. -/
noncomputable def sublinkSum (A : Rˣ) (α a b : H → H) (cr : H → C) (g₀ : C → Fin 3)
    (L : Finset C) (S : Finset H) : R :=
  ∑ T ∈ saturatedOver α (triPairing a b cr (passOn g₀ L)) S, sublinkTerm A α a b cr g₀ L T

/-- Passing through the remaining crossings after smoothing one. -/
theorem passOn_update_erase (g₀ : C → Fin 3) {L : Finset C} (c : C) (k : Fin 3) :
    passOn (Function.update g₀ c k) (L.erase c) = Function.update (passOn g₀ L) c k := by
  funext x
  unfold passOn
  by_cases hx : x = c
  · subst hx
    rw [if_neg (Finset.notMem_erase _ _), Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    simp [Finset.mem_erase, hx]

variable {α a b : H → H} {cr : H → C}

omit [Fintype H] [DecidableEq H] in
/-- A set of darts that contains all or none of the darts of a crossing is saturated for two
pairings that agree away from this crossing together. -/
theorem isSaturated_iff_of_agree_off (hS : IsSmoothingPair α a b cr) {c : C}
    (g g' : C → Fin 3) (hoff : ∀ x, x ≠ c → g x = g' x) {T : Set H}
    (hT : (∀ d, cr d = c → d ∈ T) ∨ ∀ d, cr d = c → d ∉ T) :
    (circleSetoid α (triPairing a b cr g)).IsSaturated T ↔
      (circleSetoid α (triPairing a b cr g')).IsSaturated T := by
  have key : ∀ g g' : C → Fin 3, (∀ x, x ≠ c → g x = g' x) →
      (circleSetoid α (triPairing a b cr g)).IsSaturated T →
      (circleSetoid α (triPairing a b cr g')).IsSaturated T := by
    intro g g' hoff h
    refine isSaturated_circleSetoid (fun x => ?_) fun x => ?_
    · exact ⟨h _ _ (circleSetoid_apply_left α _ x),
        h _ _ (Setoid.symm' _ (circleSetoid_apply_left α _ x))⟩
    · by_cases hx : cr x = c
      · have hx' : cr (triPairing a b cr g' x) = c := (hS.cr_triPairing g' x).trans hx
        rcases hT with hT | hT
        · exact iff_of_true (hT x hx) (hT _ hx')
        · exact iff_of_false (hT x hx) (hT _ hx')
      · rw [← triPairing_congr (hoff _ hx)]
        exact ⟨h _ _ (circleSetoid_apply_right α _ x),
          h _ _ (Setoid.symm' _ (circleSetoid_apply_right α _ x))⟩
  exact ⟨key g g' hoff, key g' g fun x hx => (hoff x hx).symm⟩

omit [Fintype H] [DecidableEq H] [DecidableEq C] in
/-- For a set that contains all darts of a crossing the number of curves avoiding it is the same
for two pairings that agree away from this crossing. -/
theorem curvesAvoiding_congr_off (hS : IsSmoothingPair α a b cr) {c : C}
    (g g' : C → Fin 3) (hoff : ∀ x, x ≠ c → g x = g' x) {T : Set H}
    (hT : ∀ d, cr d = c → d ∈ T) :
    curvesAvoiding α (triPairing a b cr g) T = curvesAvoiding α (triPairing a b cr g') T :=
  curvesAvoiding_congr (hS.triPairing_triPairing g) (hS.triPairing_triPairing g')
    fun x hx => triPairing_congr (hoff _ fun e => hx (hT x e))

open Classical in
/-- **The alternating sum under a crossing change.**  The change is `A - A⁻¹` times the
difference of the sums at the two smoothings, over the sets that contain the darts of the
crossing. -/
theorem sublinkSum_sub_swapAt (A : Rˣ) (hS : IsSmoothingPair α a b cr) (g₀ : C → Fin 3)
    {L : Finset C} {c : C} (hc : c ∈ L) (S : Finset H) :
    sublinkSum A α a b cr g₀ L S -
        sublinkSum A α (swapAt cr c a b) (swapAt cr c b a) cr g₀ L S =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) *
        (sublinkSum A α a b cr (Function.update g₀ c 0) (L.erase c)
            (S ∪ Finset.univ.filter fun d => cr d = c) -
          sublinkSum A α a b cr (Function.update g₀ c 1) (L.erase c)
            (S ∪ Finset.univ.filter fun d => cr d = c)) := by
  set g := passOn g₀ L with hg
  have hgc : g c = 2 := if_pos hc
  set K := Finset.univ.filter fun d => cr d = c with hK
  have hπ : triPairing (swapAt cr c a b) (swapAt cr c b a) cr g = triPairing a b cr g :=
    triPairing_swapAt hS c g g (fun _ _ => rfl) (Or.inr (Or.inr ⟨hgc, hgc⟩))
  unfold sublinkSum
  rw [← hg, hπ, ← Finset.sum_sub_distrib]
  have hsets : ∀ k : Fin 3, saturatedOver α (triPairing a b cr
      (passOn (Function.update g₀ c k) (L.erase c))) (S ∪ K) =
      saturatedOver α (triPairing a b cr g) (S ∪ K) := by
    intro k
    ext T
    rw [mem_saturatedOver, mem_saturatedOver, passOn_update_erase, ← hg]
    refine and_congr_right fun hT => isSaturated_iff_of_agree_off hS _ _
      (fun x hx => Function.update_of_ne hx _ _) (Or.inl fun d hd => ?_)
    exact hT (Finset.mem_union_right _ (by simp [hK, hd]))
  rw [hsets 0, hsets 1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro T hT
    rw [mem_saturatedOver] at hT ⊢
    exact ⟨Finset.subset_union_left.trans hT.1, hT.2⟩
  · intro T hT
    rw [Finset.mem_sdiff, mem_saturatedOver, mem_saturatedOver] at hT
    have hlive : c ∉ liveWithin cr L T := by
      intro h
      refine hT.2 ⟨Finset.union_subset hT.1.1 fun d hd => ?_, hT.1.2⟩
      exact (Finset.mem_filter.1 h).2 d (by simpa [hK] using hd)
    unfold sublinkTerm
    rw [← hg, hπ, stateSumAt_swapAt_of_notMem A hS g hlive hgc, sub_self]
  · intro T hT
    rw [mem_saturatedOver] at hT
    have hTc : ∀ d, cr d = c → d ∈ T := fun d hd =>
      hT.1 (Finset.mem_union_right _ (by simp [hK, hd]))
    have hlive : c ∈ liveWithin cr L T := Finset.mem_filter.2 ⟨hc, hTc⟩
    have hsub : liveWithin cr (L.erase c) T = (liveWithin cr L T).erase c :=
      Finset.filter_erase _ _ _
    have hcurves : ∀ k : Fin 3,
        curvesAvoiding α (triPairing a b cr (Function.update g c k)) (T : Set H) =
          curvesAvoiding α (triPairing a b cr g) (T : Set H) := fun k =>
      curvesAvoiding_congr_off hS _ _ (fun x hx => Function.update_of_ne hx _ _) hTc
    unfold sublinkTerm
    rw [passOn_update_erase, passOn_update_erase, ← hg, hsub, hcurves, hcurves, hπ, ← mul_sub,
      ← mul_sub, stateSumAt_sub_swapAt A hS g hlive]
    ring

omit [Fintype H] [DecidableEq H] in
/-- Two curves through a crossing are merged by either smoothing. -/
theorem circleSetoid_update_of_not_rel [Finite H] (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (g : C → Fin 3) {d₀ : H} (hg : g (cr d₀) = 2)
    (h : ¬ circleSetoid α (triPairing a b cr g) d₀ (a d₀)) {k : Fin 3} (hk : k = 0 ∨ k = 1)
    {d : H} (hd : cr d = cr d₀) :
    circleSetoid α (triPairing a b cr (Function.update g (cr d₀) k)) d d₀ := by
  classical
  set τ2 := triPairing a b cr g with hτ2
  set τ := triPairing a b cr (Function.update g (cr d₀) k) with hτ
  -- the crossing removed
  set f : H → H := fun x => if cr x = cr d₀ then x else τ2 x with hf
  have hf2 : ∀ x, f (f x) = x := by
    intro x
    by_cases hx : cr x = cr d₀
    · simp [hf, hx]
    · have hx' : cr (τ2 x) ≠ cr d₀ := by rwa [hτ2, hS.cr_triPairing]
      simp only [hf, if_neg hx, if_neg hx']
      exact hS.triPairing_triPairing g x
  have hle : ∀ σ : H → H, (∀ x, cr x ≠ cr d₀ → σ x = τ2 x) →
      circleSetoid α f ≤ circleSetoid α σ := by
    intro σ hσ
    refine circleSetoid_le (fun x => circleSetoid_apply_left α σ x) fun x => ?_
    by_cases hx : cr x = cr d₀
    · simp only [hf, if_pos hx]
      exact Setoid.refl' _ x
    · simp only [hf, if_neg hx, ← hσ x hx]
      exact circleSetoid_apply_right α σ x
  obtain ⟨p, hpne, hpfix, hprel, -, -⟩ :=
    exists_partner (α := Function.Involutive.toPerm α hS.α_α)
      (τ := Function.Involutive.toPerm f hf2) hS.α_α hS.α_ne hf2 (s := d₀) (if_pos rfl)
  have hpc : cr p = cr d₀ := by
    by_contra hne'
    refine hS.triPairing_ne hne g p ?_
    have : f p = p := hpfix
    simpa [hf, hne'] using this
  have hp2 : circleSetoid α τ2 d₀ p := hle τ2 (fun _ _ => rfl) hprel
  obtain rfl : p = a (b d₀) := by
    rcases hS.fibre d₀ p hpc with h' | h' | h' | h'
    · exact absurd h' hpne
    · exact absurd (h' ▸ hp2) h
    · refine absurd (Setoid.trans' _ (h' ▸ hp2) (Setoid.symm' _ ?_)) h
      have e : τ2 (a d₀) = b d₀ := by
        rw [hτ2, triPairing_two (by rw [hS.cr_a]; exact hg), ← hS.a_b, hS.a_a]
      exact e ▸ circleSetoid_apply_right α τ2 (a d₀)
    · exact h'
  have hp : circleSetoid α τ d₀ (a (b d₀)) :=
    hle τ (fun x hx => triPairing_congr (Function.update_of_ne hx _ _)) hprel
  have hat : ∀ x, cr x = cr d₀ → Function.update g (cr d₀) k (cr x) = k :=
    fun x hx => by rw [hx, Function.update_self]
  have hax : ∀ x, cr x = cr d₀ → circleSetoid α τ x (if k = 0 then a x else b x) := by
    intro x hx
    have e : τ x = if k = 0 then a x else b x := by
      rcases hk with rfl | rfl
      · exact (triPairing_zero (hat x hx)).trans (if_pos rfl).symm
      · exact (triPairing_one (hat x hx)).trans (if_neg (by decide)).symm
    exact e ▸ circleSetoid_apply_right α τ x
  have h1 := hax d₀ rfl
  have h2 := hax (a (b d₀)) hpc
  rcases hk with rfl | rfl
  · rw [if_pos rfl] at h1 h2
    rw [hS.a_a] at h2
    rcases hS.fibre d₀ d hd with rfl | rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact Setoid.symm' _ h1
    · exact Setoid.symm' _ (Setoid.trans' _ hp h2)
    · exact Setoid.symm' _ hp
  · rw [if_neg (by decide)] at h1 h2
    rw [← hS.a_b, hS.b_b] at h2
    rcases hS.fibre d₀ d hd with rfl | rfl | rfl | rfl
    · exact Setoid.refl' _ _
    · exact Setoid.symm' _ (Setoid.trans' _ hp h2)
    · exact Setoid.symm' _ h1
    · exact Setoid.symm' _ hp

open Classical in
/-- **Divisibility of the change.**  Let `η` divide `A - A⁻¹`, and let the sums at the two
smoothings of the crossing of `d₀` be divisible by `η` to the number of components avoiding the
set.  Then so is the change of the sum under changing this crossing. -/
theorem pow_dvd_sublinkSum_sub_swapAt (A : Rˣ) (hS : IsSmoothingPair α a b cr)
    (hne : ∀ d, a d ≠ b d) (g₀ : C → Fin 3) {L : Finset C} {d₀ : H} (hd₀ : cr d₀ ∈ L) (η : R)
    (hz : η ∣ (A : R) - ((A⁻¹ : Rˣ) : R))
    (hrec : ∀ k : Fin 3, k = 0 ∨ k = 1 → ∀ S : Finset H,
      η ^ curvesAvoiding α (triPairing a b cr
          (passOn (Function.update g₀ (cr d₀) k) (L.erase (cr d₀)))) (S : Set H) ∣
        sublinkSum A α a b cr (Function.update g₀ (cr d₀) k) (L.erase (cr d₀)) S)
    (S : Finset H) :
    η ^ curvesAvoiding α (triPairing a b cr (passOn g₀ L)) (S : Set H) ∣
      sublinkSum A α a b cr g₀ L S -
        sublinkSum A α (swapAt cr (cr d₀) a b) (swapAt cr (cr d₀) b a) cr g₀ L S := by
  set c := cr d₀ with hc
  set g := passOn g₀ L with hg
  have hgc : g c = 2 := if_pos hd₀
  set π := triPairing a b cr g with hπ
  set K := Finset.univ.filter fun d => cr d = c with hK
  have hmemK : ∀ d, d ∈ K ↔ cr d = c := fun d => by simp [hK]
  set u := curvesAvoiding α π ((S ∪ K : Finset H) : Set H) with hu
  have hu' : ∀ k : Fin 3, curvesAvoiding α (triPairing a b cr
      (passOn (Function.update g₀ c k) (L.erase c))) ((S ∪ K : Finset H) : Set H) = u := fun k => by
    rw [passOn_update_erase, ← hg, hu, hπ]
    exact curvesAvoiding_congr_off hS _ _ (fun x hx => Function.update_of_ne hx _ _)
      fun d hd => Finset.mem_coe.2 (Finset.mem_union_right _ ((hmemK d).2 hd))
  rw [sublinkSum_sub_swapAt A hS g₀ hd₀ S, ← hK]
  have hπd : π d₀ = a (b d₀) := triPairing_two hgc
  have hπa : π (a d₀) = b d₀ := by
    rw [hπ, triPairing_two (by rw [hS.cr_a]; exact hgc), ← hS.a_b, hS.a_a]
  have hmeet : curvesAvoiding α π (insert d₀ (insert (a d₀) (S : Set H))) = u := by
    refine curvesAvoiding_eq_of_meet (fun y hy => ?_) fun y hy => ?_
    · refine ⟨y, ?_, Setoid.refl' _ y⟩
      rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK]
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact Or.inr rfl
      · rcases Set.mem_insert_iff.1 hy with rfl | hy
        · exact Or.inr (hS.cr_a d₀)
        · exact Or.inl hy
    · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK] at hy
      rcases hy with hy | hy
      · exact ⟨y, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy), Setoid.refl' _ y⟩
      · rcases hS.fibre d₀ y hy with rfl | rfl | rfl | rfl
        · exact ⟨_, Set.mem_insert _ _, Setoid.refl' _ _⟩
        · exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert _ _), Setoid.refl' _ _⟩
        · exact ⟨a d₀, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
            Setoid.symm' _ (hπa ▸ circleSetoid_apply_right α π (a d₀))⟩
        · exact ⟨d₀, Set.mem_insert _ _,
            Setoid.symm' _ (hπd ▸ circleSetoid_apply_right α π d₀)⟩
  have hle : ∀ (x : H) (X : Set H),
      curvesAvoiding α π X ≤ curvesAvoiding α π (insert x X) + 1 := fun x X => by
    by_cases h : ∃ y ∈ X, circleSetoid α π x y
    · obtain ⟨y, hy, hxy⟩ := h
      rw [curvesAvoiding_insert_of_rel hy hxy]
      exact Nat.le_succ _
    · rw [curvesAvoiding_insert_add_one fun y hy hxy => h ⟨y, hy, hxy⟩]
  by_cases hsep : (∀ y ∈ (S : Set H), ¬ circleSetoid α π (a d₀) y) ∧
      ∀ y ∈ insert (a d₀) (S : Set H), ¬ circleSetoid α π d₀ y
  swap
  · -- at most one curve through the crossing avoids the set
    have hcount : curvesAvoiding α π (S : Set H) ≤ u + 1 := by
      have h1 := hle (a d₀) (S : Set H)
      have h2 := hle d₀ (insert (a d₀) (S : Set H))
      rw [hmeet] at h2
      by_cases hfirst : ∀ y ∈ (S : Set H), ¬ circleSetoid α π (a d₀) y
      · obtain ⟨y, hy, hxy⟩ : ∃ y ∈ insert (a d₀) (S : Set H), circleSetoid α π d₀ y := by
          by_contra hcon
          exact hsep ⟨hfirst, fun y hy hxy => hcon ⟨y, hy, hxy⟩⟩
        rw [curvesAvoiding_insert_of_rel hy hxy] at hmeet
        omega
      · obtain ⟨y, hy, hxy⟩ : ∃ y ∈ (S : Set H), circleSetoid α π (a d₀) y := by
          by_contra hcon
          exact hfirst fun y hy hxy => hcon ⟨y, hy, hxy⟩
        rw [curvesAvoiding_insert_of_rel hy hxy] at h2
        omega
    refine (pow_dvd_pow η hcount).trans ?_
    rw [pow_succ']
    refine mul_dvd_mul hz (dvd_sub ?_ ?_)
    · have := hrec 0 (Or.inl rfl) (S ∪ K)
      rwa [hu'] at this
    · have := hrec 1 (Or.inr rfl) (S ∪ K)
      rwa [hu'] at this
  -- two curves through the crossing avoid the set, and the smoothings merge them
  obtain ⟨hsa, hsd⟩ := hsep
  have hnrel : ¬ circleSetoid α π d₀ (a d₀) := hsd _ (Set.mem_insert _ _)
  have hcount : curvesAvoiding α π (S : Set H) = u + 1 + 1 := by
    rw [← curvesAvoiding_insert_add_one hsa, ← curvesAvoiding_insert_add_one hsd, hmeet]
  have hmerge : ∀ k : Fin 3, k = 0 ∨ k = 1 → ∀ d, cr d = c →
      circleSetoid α (triPairing a b cr (Function.update g c k)) d d₀ := fun k hk d hd =>
    circleSetoid_update_of_not_rel hS hne g hgc hnrel hk hd
  have hsat : ∀ k : Fin 3, ∀ T : Finset H,
      ((∀ d, cr d = c → d ∈ (T : Set H)) ∨ ∀ d, cr d = c → d ∉ (T : Set H)) →
      ((circleSetoid α (triPairing a b cr (Function.update g c k))).IsSaturated (T : Set H) ↔
        (circleSetoid α π).IsSaturated (T : Set H)) := fun k T hT =>
    isSaturated_iff_of_agree_off hS _ _ (fun x hx => Function.update_of_ne hx _ _) hT
  have havoid : ∀ k : Fin 3, k = 0 ∨ k = 1 → ∀ X : Finset H,
      (∀ y ∈ (X : Set H), ¬ circleSetoid α π (a d₀) y) →
      (∀ y ∈ (X : Set H), ¬ circleSetoid α π d₀ y) →
      curvesAvoiding α (triPairing a b cr (Function.update g c k)) (X : Set H) =
        curvesAvoiding α π ((X ∪ K : Finset H) : Set H) + 1 := by
    intro k hk X hXa hXd
    have hX : ∀ y ∈ (X : Set H),
        ¬ circleSetoid α (triPairing a b cr (Function.update g c k)) d₀ y := by
      intro y hy hxy
      let Z : Finset H :=
        Finset.univ.filter fun z => circleSetoid α π d₀ z ∨ circleSetoid α π (a d₀) z
      have hZ : (circleSetoid α π).IsSaturated (Z : Set H) := by
        intro p q hpq hp
        simp only [Z, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
        exact hp.imp (fun h => Setoid.trans' _ h hpq) fun h => Setoid.trans' _ h hpq
      have hZK : ∀ d, cr d = c → d ∈ (Z : Set H) := by
        intro d hd
        simp only [Z, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rcases hS.fibre d₀ d hd with rfl | rfl | rfl | rfl
        · exact Or.inl (Setoid.refl' _ _)
        · exact Or.inr (Setoid.refl' _ _)
        · exact Or.inr (hπa ▸ circleSetoid_apply_right α π (a d₀))
        · exact Or.inl (hπd ▸ circleSetoid_apply_right α π d₀)
      have := (hsat k Z (Or.inl hZK)).2 hZ d₀ y hxy (hZK d₀ rfl)
      simp only [Z, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at this
      exact this.elim (hXd y hy) (hXa y hy)
    rw [← curvesAvoiding_insert_add_one hX]
    congr 1
    have h1 : curvesAvoiding α (triPairing a b cr (Function.update g c k))
        (insert d₀ (X : Set H)) = curvesAvoiding α (triPairing a b cr (Function.update g c k))
          ((X ∪ K : Finset H) : Set H) := by
      refine curvesAvoiding_eq_of_meet (fun y hy => ⟨y, ?_, Setoid.refl' _ y⟩) fun y hy => ?_
      · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK]
        exact (Set.mem_insert_iff.1 hy).elim (fun e => Or.inr (e ▸ rfl)) Or.inl
      · rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe, hmemK] at hy
        rcases hy with hy | hy
        · exact ⟨y, Set.mem_insert_of_mem _ hy, Setoid.refl' _ y⟩
        · exact ⟨d₀, Set.mem_insert _ _, hmerge k hk y hy⟩
    rw [h1]
    exact curvesAvoiding_congr_off hS _ _ (fun x hx => Function.update_of_ne hx _ _)
      fun d hd => Finset.mem_coe.2 (Finset.mem_union_right _ ((hmemK d).2 hd))
  -- the sets that miss the crossing contribute the same to both smoothings
  have hsplit : ∀ k : Fin 3, k = 0 ∨ k = 1 →
      sublinkSum A α a b cr (Function.update g₀ c k) (L.erase c) S =
        sublinkSum A α a b cr (Function.update g₀ c k) (L.erase c) (S ∪ K) +
          ∑ T ∈ (saturatedOver α π S).filter fun T => ∀ d, cr d = c → d ∉ T,
            sublinkTerm A α a b cr (Function.update g₀ c k) (L.erase c) T := by
    intro k hk
    unfold sublinkSum
    rw [passOn_update_erase, ← hg, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_union, Finset.mem_filter, mem_saturatedOver]
      constructor
      · rintro ⟨hST, hT⟩
        by_cases hd : d₀ ∈ T
        · refine Or.inl ⟨Finset.union_subset hST fun d hdK => ?_, hT⟩
          exact hT d₀ d (Setoid.symm' _ (hmerge k hk d ((hmemK d).1 hdK))) hd
        · have hnot : ∀ d, cr d = c → d ∉ T := fun d hdc hdT =>
            hd (hT d d₀ (hmerge k hk d hdc) hdT)
          exact Or.inr ⟨⟨hST, (hsat k T (Or.inr hnot)).1 hT⟩, hnot⟩
      · rintro (⟨hST, hT⟩ | ⟨⟨hST, hT⟩, hnot⟩)
        · exact ⟨Finset.subset_union_left.trans hST, hT⟩
        · exact ⟨hST, (hsat k T (Or.inr hnot)).2 hT⟩
    · rw [Finset.disjoint_left]
      intro T hT hT'
      exact (Finset.mem_filter.1 hT').2 d₀ rfl
        ((mem_saturatedOver.1 hT).1 (Finset.mem_union_right _ ((hmemK d₀).2 rfl)))
  have hsame : ∀ T ∈ (saturatedOver α π S).filter fun T => ∀ d, cr d = c → d ∉ T,
      sublinkTerm A α a b cr (Function.update g₀ c 0) (L.erase c) T =
        sublinkTerm A α a b cr (Function.update g₀ c 1) (L.erase c) T := by
    intro T hT
    obtain ⟨hT, hnot⟩ := Finset.mem_filter.1 hT
    obtain ⟨-, hTsat⟩ := mem_saturatedOver.1 hT
    have hTavoid : ∀ x, cr x = c → ∀ y ∈ (T : Set H), ¬ circleSetoid α π x y :=
      fun x hx y hy hxy => hnot x hx (hTsat y x (Setoid.symm' _ hxy) hy)
    have hclive : c ∉ liveWithin cr L T := fun h =>
      hnot d₀ rfl ((Finset.mem_filter.1 h).2 d₀ rfl)
    have hlive : liveWithin cr (L.erase c) T = liveWithin cr L T :=
      (Finset.filter_erase _ _ _).trans (Finset.erase_eq_of_notMem hclive)
    unfold sublinkTerm stateSumAt
    rw [passOn_update_erase, passOn_update_erase, ← hg, hlive,
      havoid 0 (Or.inl rfl) T (hTavoid _ (hS.cr_a d₀)) (hTavoid d₀ rfl),
      havoid 1 (Or.inr rfl) T (hTavoid _ (hS.cr_a d₀)) (hTavoid d₀ rfl)]
    congr 1
    refine Finset.sum_congr rfl fun T' _ => ?_
    congr 2
    set g' := liveState g (liveWithin cr L T) T' with hg'
    have hg'c : g' c = 2 := by rw [hg', liveState_of_notMem_live hclive, hgc]
    have e : ∀ k : Fin 3, liveState (Function.update g c k) (liveWithin cr L T) T' =
        Function.update g' c k := by
      intro k
      funext x
      by_cases hx : x = c
      · subst hx
        rw [liveState_of_notMem_live hclive, Function.update_self, Function.update_self]
      · rw [hg', Function.update_of_ne hx]
        unfold liveState
        rw [Function.update_of_ne hx]
    have hagree : ∀ x, x ∉ (T : Set H) → π x = triPairing a b cr g' x := by
      intro x hx
      refine triPairing_congr (liveState_of_notMem_live fun h => hx ?_).symm
      exact (Finset.mem_filter.1 h).2 x rfl
    have hnrel' : ¬ circleSetoid α (triPairing a b cr g') d₀ (a d₀) := fun h =>
      hnrel ((circleSetoid_iff_of_avoiding (hS.triPairing_triPairing g') hagree
        (hTavoid d₀ rfl) (a d₀)).1 h)
    have hone : ∀ k : Fin 3, k = 0 ∨ k = 1 →
        curvesAvoiding α (triPairing a b cr (Function.update g' c k)) (K : Set H) + 1 =
          numCircles α (triPairing a b cr (Function.update g' c k)) := fun k hk =>
      curvesAvoiding_add_one_eq_numCircles (x := d₀) (Finset.mem_coe.2 ((hmemK d₀).2 rfl))
        fun y hy => circleSetoid_update_of_not_rel hS hne g' hg'c hnrel' hk
          ((hmemK y).1 (Finset.mem_coe.1 hy))
    rw [e, e, ← hone 0 (Or.inl rfl), ← hone 1 (Or.inr rfl)]
    congr 1
    refine curvesAvoiding_congr_off hS _ _ (fun x hx => ?_)
      fun d hd => Finset.mem_coe.2 ((hmemK d).2 hd)
    rw [Function.update_of_ne hx, Function.update_of_ne hx]
  have key : sublinkSum A α a b cr (Function.update g₀ c 0) (L.erase c) (S ∪ K) -
      sublinkSum A α a b cr (Function.update g₀ c 1) (L.erase c) (S ∪ K) =
      sublinkSum A α a b cr (Function.update g₀ c 0) (L.erase c) S -
        sublinkSum A α a b cr (Function.update g₀ c 1) (L.erase c) S := by
    rw [hsplit 0 (Or.inl rfl), hsplit 1 (Or.inr rfl), Finset.sum_congr rfl hsame]
    ring
  rw [key, hcount, pow_succ']
  refine mul_dvd_mul hz (dvd_sub ?_ ?_)
  all_goals
    refine Dvd.dvd.trans (dvd_of_eq ?_) (hrec _ (by decide) S)
    rw [passOn_update_erase, ← hg, havoid _ (by decide) S hsa
      fun y hy => hsd y (Set.mem_insert_of_mem _ hy)]

end Sum

end StateCircles
