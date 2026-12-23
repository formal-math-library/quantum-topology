import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# Codes read off from the order of visits

The edges of the code of a projection are fixed by the circular order in which each component
visits the crossings. Keeping that order gives an isomorphic code, forgetting some visits gives
an erasure, and visits that follow each other directly give kinks and bigons.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D D' : LinkDiagram} {ι ι' : Type*}

/-- The two strands through a crossing are visits; the positions `v` of the visits on circles
indexed by `ι` are distinct and each edge leads from a visit to the next one on its circle. -/
def FollowsOrder (D : LinkDiagram) (v : Fin D.numCrossings × Bool → ι × ℝ) : Prop :=
  (∀ x y, (v x).1 = (v y).1 → (∃ k : ℤ, (v x).2 = (v y).2 + k) → x = y) ∧
    ∀ x, ∃ y, D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) ∧ (v y).1 = (v x).1 ∧
      ∀ z, (v z).1 = (v x).1 → circleGap (v x).2 (v y).2 ≤ circleGap (v x).2 (v z).2

/-- A map of visits that keeps circles apart and keeps the circular order on each. -/
def KeepsOrder (v : Fin D.numCrossings × Bool → ι × ℝ)
    (v' : Fin D'.numCrossings × Bool → ι' × ℝ)
    (φ : Fin D.numCrossings × Bool → Fin D'.numCrossings × Bool) : Prop :=
  (∀ x y, (v x).1 = (v y).1 ↔ (v' (φ x)).1 = (v' (φ y)).1) ∧
    ∀ x y z, (v y).1 = (v x).1 → (v z).1 = (v x).1 →
      circleGap (v x).2 (v y).2 < circleGap (v x).2 (v z).2 →
        circleGap (v' (φ x)).2 (v' (φ y)).2 < circleGap (v' (φ x)).2 (v' (φ z)).2

lemma inSlot_injective {y z : Fin D.numCrossings × Bool}
    (h : ((y.1, D.inSlot y.1 y.2) : Fin D.numCrossings × Fin 4) = (z.1, D.inSlot z.1 z.2)) :
    y = z := by
  have hu := congrArg isUpper h
  rw [isUpper_inSlot, isUpper_inSlot] at hu
  exact Prod.ext (congrArg Prod.fst h :) hu

namespace FollowsOrder

variable {v : Fin D.numCrossings × Bool → ι × ℝ}

lemma eq_of_circleGap_eq (hv : D.FollowsOrder v) {x y z : Fin D.numCrossings × Bool}
    (hy : (v y).1 = (v x).1) (hz : (v z).1 = (v x).1)
    (h : circleGap (v x).2 (v y).2 = circleGap (v x).2 (v z).2) : y = z :=
  hv.1 y z (hy.trans hz.symm) (exists_eq_add_of_circleGap_eq h)

/-- A visit nearer than all others is the next one. -/
theorem edge_eq (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool}
    (hy : (v y).1 = (v x).1)
    (h : ∀ z, (v z).1 = (v x).1 → z ≠ y → circleGap (v x).2 (v y).2 < circleGap (v x).2 (v z).2) :
    D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2) := by
  obtain ⟨w, he, hw, hmin⟩ := hv.2 x
  obtain rfl : w = y := by
    by_contra hne
    exact (h w hw hne).not_ge (hmin y hy)
  exact he

end FollowsOrder

section KeepsOrder

variable {v : Fin D.numCrossings × Bool → ι × ℝ} {v' : Fin D'.numCrossings × Bool → ι' × ℝ}
  {φ : Fin D.numCrossings × Bool → Fin D'.numCrossings × Bool}

/-- An edge of `D` becomes a path of `D'` through the crossings left out. -/
theorem KeepsOrder.rel (hk : KeepsOrder v v' φ) (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    {S : Finset (Fin D'.numCrossings)} (hS : ∀ y, y ∉ Set.range φ → y.1 ∈ S)
    {x y : Fin D.numCrossings × Bool}
    (he : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)) :
    D'.throughSetoid S ((φ x).1, D'.outSlot (φ x).1 (φ x).2)
      ((φ y).1, D'.inSlot (φ y).1 (φ y).2) := by
  classical
  obtain ⟨y', he', hy, hmin⟩ := hv.2 x
  obtain rfl := inSlot_injective (he.symm.trans he')
  -- the visits of `D'` strictly before the image of `y`
  let B : Fin D'.numCrossings × Bool → Finset (Fin D'.numCrossings × Bool) := fun w =>
    Finset.univ.filter fun z => (v' z).1 = (v' w).1 ∧
      circleGap (v' w).2 (v' z).2 < circleGap (v' w).2 (v' (φ y)).2
  suffices key : ∀ (n : ℕ) (w : Fin D'.numCrossings × Bool), (B w).card ≤ n →
      (v' (φ y)).1 = (v' w).1 → (∀ z ∈ B w, z ∉ Set.range φ) →
      D'.throughSetoid S (w.1, D'.outSlot w.1 w.2) ((φ y).1, D'.inSlot (φ y).1 (φ y).2) by
    refine key _ (φ x) le_rfl ((hk.1 y x).1 hy) ?_
    rintro _ hz ⟨z, rfl⟩
    obtain ⟨hz₁, hz₂⟩ := (Finset.mem_filter.1 hz).2
    have hzc : (v z).1 = (v x).1 := (hk.1 z x).2 hz₁
    rcases (hmin z hzc).eq_or_lt with h | h
    · obtain rfl := hv.eq_of_circleGap_eq hy hzc h
      exact lt_irrefl _ hz₂
    · exact lt_asymm hz₂ (hk.2 x y z hy hzc h)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw hB
    obtain ⟨u, hu, huc, humin⟩ := hv'.2 w
    rcases (humin (φ y) hw).eq_or_lt with h | h
    · obtain rfl := hv'.eq_of_circleGap_eq huc hw h
      exact .rel _ _ (Or.inl hu)
    · have humem : u ∈ B w := Finset.mem_filter.2 ⟨Finset.mem_univ _, huc, h⟩
      have huS : u.1 ∈ S := hS u (hB u humem)
      have hstep : D'.throughSetoid S (w.1, D'.outSlot w.1 w.2) (u.1, D'.outSlot u.1 u.2) :=
        .trans _ _ _ (.rel _ _ (Or.inl hu)) (.rel _ _ (Or.inr (by
          simp only [UnorientedDiagram.passThrough, huS, if_true]
          exact opposite_inSlot u.1 u.2)))
      have hgap := circleGap_sub h
      have hsub : B u ⊆ (B w).erase u := by
        intro z hz
        obtain ⟨hz₁, hz₂⟩ := (Finset.mem_filter.1 hz).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₁.trans huc, ?_⟩⟩
        · rintro rfl
          rw [circleGap_self] at hz₂
          exact (circleGap_le_one _ _).not_gt hz₂
        · rw [circleGap_add (a := (v' w).2) (b := (v' u).2) (c := (v' z).2)]
          · linarith
          · linarith [circleGap_le_one (v' w).2 (v' (φ y)).2]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem humem] at hcard
      have := Finset.card_pos.2 ⟨u, humem⟩
      exact .trans _ _ _ hstep (ih (n - 1) (by omega) u (by omega) (hw.trans huc.symm)
        fun z hz => hB z (Finset.mem_of_mem_erase (hsub hz)))

/-- If no visit is left out, edges go to edges. -/
theorem KeepsOrder.edge_eq (hk : KeepsOrder v v' φ) (hv : D.FollowsOrder v)
    (hv' : D'.FollowsOrder v') (hφ : Function.Surjective φ) {x y : Fin D.numCrossings × Bool}
    (he : D.edge (x.1, D.outSlot x.1 x.2) = (y.1, D.inSlot y.1 y.2)) :
    D'.edge ((φ x).1, D'.outSlot (φ x).1 (φ x).2) = ((φ y).1, D'.inSlot (φ y).1 (φ y).2) := by
  have h := hk.rel hv hv' (S := ∅) (fun z hz => absurd (hφ z) hz) he
  set a : Fin D'.numCrossings × Fin 4 := ((φ x).1, D'.outSlot (φ x).1 (φ x).2)
  have key : ∀ p q, D'.throughSetoid ∅ p q → q = p ∨ q = D'.edge p := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      rcases h with rfl | rfl
      · exact Or.inr rfl
      · simp [UnorientedDiagram.passThrough]
    | refl p => exact Or.inl rfl
    | symm p q _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (D'.edge_edge p).symm
    | trans p q r _ _ h₁ h₂ =>
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [D'.edge_edge]
  rcases key _ _ h with heq | heq
  · exfalso
    have ho := congrArg D'.isOutgoing heq
    have hout : ∀ c b, D'.isOutgoing (c, D'.outSlot c b) = true ∧
        D'.isOutgoing (c, D'.inSlot c b) = false := fun c b => by
      unfold isOutgoing outSlot inSlot
      cases b <;> cases D'.isPositive c <;> simp
    rw [(hout _ _).2, (hout _ _).1] at ho
    simp at ho
  · exact heq.symm

end KeepsOrder

/-- A map of visits keeps the order if it keeps the whole parts of all differences of
positions. -/
theorem keepsOrder_of_floor {v : Fin D.numCrossings × Bool → ι × ℝ}
    {v' : Fin D'.numCrossings × Bool → ι' × ℝ}
    {φ : Fin D.numCrossings × Bool → Fin D'.numCrossings × Bool}
    (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v') (hφ : Function.Injective φ)
    (hcomp : ∀ x y, (v x).1 = (v y).1 ↔ (v' (φ x)).1 = (v' (φ y)).1)
    (hfloor : ∀ x y, (v x).1 = (v y).1 → x ≠ y →
      ⌊(v y).2 - (v x).2⌋ = ⌊(v' (φ y)).2 - (v' (φ x)).2⌋) : KeepsOrder v v' φ := by
  refine ⟨hcomp, fun x y z hy hz h => ?_⟩
  have hy' := (hcomp y x).1 hy
  have hz' := (hcomp z x).1 hz
  have hxy : x ≠ y := fun e => by
    rw [← e, circleGap_self] at h
    exact h.not_ge (circleGap_le_one _ _)
  have hnxy' : ¬ ∃ k : ℤ, (v' (φ x)).2 = (v' (φ y)).2 + k := fun hk =>
    hxy (hφ (hv'.1 _ _ hy'.symm hk))
  rcases eq_or_ne x z with rfl | hxz
  · rw [circleGap_self]
    exact circleGap_lt_one hnxy'
  have hnxz' : ¬ ∃ k : ℤ, (v' (φ x)).2 = (v' (φ z)).2 + k := fun hk =>
    hxz (hφ (hv'.1 _ _ hz'.symm hk))
  have hnxy : ¬ ∃ k : ℤ, (v x).2 = (v y).2 + k := fun hk => hxy (hv.1 _ _ hy.symm hk)
  have hnxz : ¬ ∃ k : ℤ, (v x).2 = (v z).2 + k := fun hk => hxz (hv.1 _ _ hz.symm hk)
  rw [circleGap_lt_iff hnxy hnxz] at h
  rw [circleGap_lt_iff hnxy' hnxz']
  have hyz : z ≠ y := fun e => by simp [e] at h
  rwa [← hfloor x y hy.symm hxy, ← hfloor x z hz.symm hxz,
    ← hfloor z y (hz.trans hy.symm) hyz]

/-- Every slot that an edge enters is the end of an edge leaving a visit. -/
lemma exists_outgoing (x : Fin D.numCrossings × Fin 4) :
    ∃ z : Fin D.numCrossings × Bool,
      x = (z.1, D.outSlot z.1 z.2) ∨ x = D.edge (z.1, D.outSlot z.1 z.2) := by
  by_cases h : D.isOutgoing x = true
  · exact ⟨(x.1, isUpper x), Or.inl (eq_outSlot_of_isOutgoing h)⟩
  · have h' : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge]; simpa using h
    exact ⟨((D.edge x).1, isUpper (D.edge x)),
      Or.inr (by rw [← eq_outSlot_of_isOutgoing h', D.edge_edge])⟩

section Erasure

variable {v : Fin D.numCrossings × Bool → ι × ℝ} {v' : Fin D'.numCrossings × Bool → ι' × ℝ}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- Forgetting the visits of some crossings erases those crossings. -/
theorem isErasure_of_keepsOrder (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    {S : Finset (Fin D.numCrossings)} (he : Function.Injective e)
    (hr : ∀ c, c ∈ Set.range e ↔ c ∉ S) (hsign : ∀ c, D'.isPositive c = D.isPositive (e c))
    (hk : KeepsOrder v' v (Prod.map e id)) (hc : D'.numComponents = D.numComponents) :
    D.IsErasure S D'.toUnorientedDiagram e := by
  refine ⟨he, hr, fun x => ?_, hc⟩
  rw [UnorientedDiagram.mem_closureUnder_passThrough_iff]
  have hS : ∀ y, y ∉ Set.range (Prod.map e (id : Bool → Bool)) → y.1 ∈ S := fun y hy =>
    by_contra fun h => hy (((hr _).2 h).elim fun c hc => ⟨(c, y.2), Prod.ext hc rfl⟩)
  have key : ∀ z : Fin D'.numCrossings × Bool,
      D.throughSetoid S (Prod.map e id (z.1, D'.outSlot z.1 z.2))
        (Prod.map e id (D'.edge (z.1, D'.outSlot z.1 z.2))) := by
    intro z
    obtain ⟨y, hy, -⟩ := hv'.2 z
    have h := hk.rel hv' hv hS hy
    rw [hy]
    simpa [outSlot, inSlot, hsign] using h
  obtain ⟨z, rfl | rfl⟩ := exists_outgoing x
  · exact key z
  · rw [D'.edge_edge]
    exact .symm _ _ (key z)

/-- If the visits come in the same order, the renumbering carries the edges and the free circles
are as many. -/
theorem edge_of_keepsOrder {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (hk : KeepsOrder v v' (Prod.map e id)) (hc : D.numComponents = D'.numComponents) :
    D.numFreeCircles = D'.numFreeCircles ∧
      ∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x) := by
  have h := isErasure_of_keepsOrder (S := ∅) hv' hv e.injective
    (fun c => by simp) (fun c => (hsign c).symm) hk hc
  have hid : D'.IsErasure ∅ D'.toUnorientedDiagram id :=
    ⟨Function.injective_id, fun c => by simp, fun x =>
      (UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 (.rel _ _ (Or.inl rfl)), rfl⟩
  refine ⟨(h.isIso hid).1, fun x => ?_⟩
  set z : Fin D.numCrossings × Fin 4 :=
    (e.symm (D'.edge (Prod.map e id x)).1, (D'.edge (Prod.map e id x)).2)
  have hz : D'.edge (Prod.map e id x) = Prod.map e id z := by simp [z]
  rw [hz, h.edge_eq_of_edge hz]

/-- Codes whose visits come in the same order are isomorphic. -/
theorem isIso_of_keepsOrder {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hv : D.FollowsOrder v) (hv' : D'.FollowsOrder v')
    (hsign : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (hk : KeepsOrder v v' (Prod.map e id)) (hc : D.numComponents = D'.numComponents) :
    D.IsIso D' :=
  ⟨(edge_of_keepsOrder hv hv' hsign hk hc).1, e, hsign,
    (edge_of_keepsOrder hv hv' hsign hk hc).2⟩

end Erasure

/-- A visit followed by the other visit of the same crossing gives a kink. -/
theorem exists_isKink {c : Fin D.numCrossings} {b : Bool}
    (h : D.edge (c, D.outSlot c b) = (c, D.inSlot c (!b))) : ∃ s, D.IsKink c s := by
  have h' := congrArg D.edge h
  rw [D.edge_edge] at h'
  unfold UnorientedDiagram.IsKink
  cases b <;> cases hp : D.isPositive c <;> simp [outSlot, inSlot, hp] at h h'
  · exact ⟨1, h'.symm⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨0, h'.symm⟩

/-- Two crossings of opposite signs joined directly along both strands, each strand keeping its
height, bound a bigon. -/
theorem exists_isBigon {c d : Fin D.numCrossings} {b : Bool} (hne : c ≠ d)
    (hs : D.isPositive c ≠ D.isPositive d)
    (h₁ : D.edge (c, D.outSlot c b) = (d, D.inSlot d b))
    (h₂ : D.edge (c, D.outSlot c (!b)) = (d, D.inSlot d (!b)) ∨
      D.edge (d, D.outSlot d (!b)) = (c, D.inSlot c (!b))) : ∃ s t, D.IsBigon c d s t := by
  replace h₂ : D.edge (c, D.outSlot c (!b)) = (d, D.inSlot d (!b)) ∨
      D.edge (c, D.inSlot c (!b)) = (d, D.outSlot d (!b)) :=
    h₂.imp_right fun h => by rw [← h, D.edge_edge]
  unfold UnorientedDiagram.IsBigon
  cases b <;> cases hp : D.isPositive c <;> cases hq : D.isPositive d <;>
    simp_all [outSlot, inSlot] <;>
    rcases h₂ with h₂ | h₂ <;>
    first
    | exact ⟨_, _, h₁, by simpa using h₂, by decide⟩
    | exact ⟨_, _, h₂, by simpa using h₁, by decide⟩

/-- The strands of a projection follow the order of the parameters. -/
theorem IsProjectionVia.followsOrder {L : Link}
    {v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ} (h : D.IsProjectionVia L v) :
    D.FollowsOrder v := by
  obtain ⟨hinj, hrange, -, hedge, -⟩ := h
  have hmem : ∀ x, (v x).2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint (v x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  refine ⟨fun x y h ⟨k, hk⟩ => ?_, fun x => ?_⟩
  · have := (hmem x).1
    have := (hmem y).1
    simp only [Set.mem_Ico] at *
    have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at *
    obtain rfl : k = 0 := by omega
    exact hinj (Prod.ext h (by simpa using hk))
  · obtain ⟨c', b', he, hc, δ, hδ, hδ1, hk, hgap⟩ := hedge x.1 x.2
    refine ⟨(c', b'), he, hc, fun z hz => le_of_not_gt fun hlt => ?_⟩
    rw [circleGap_eq hδ hδ1 hk] at hlt
    obtain ⟨m, hm⟩ := exists_add_circleGap (v x).2 (v z).2
    have hnot := hgap ((v x).2 + circleGap (v x).2 (v z).2)
      ⟨by linarith [circleGap_pos (v x).2 (v z).2], by linarith⟩
    rw [hm, ← hz] at hnot
    exact hnot ((L.isDoublePoint_iff_of_eq_add_int _ _ m).2 (hmem z).2)

/-- The code of a projection follows the order of the parameters. -/
theorem IsProjectionOf.exists_followsOrder {L : Link} (hD : D.IsProjectionOf L) :
    ∃ v : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ,
      D.FollowsOrder v ∧ Function.Injective v ∧
      (∀ p, p ∈ Set.range v ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p) ∧
      D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (v x).1 ≠ i} ∧
      ∀ c, L.shadow (v (c, true)).1 (v (c, true)).2 = L.shadow (v (c, false)).1 (v (c, false)).2 ∧
        L.curve (v (c, false)).1 (v (c, false)).2 2 < L.curve (v (c, true)).1 (v (c, true)).2 2 ∧
        (D.isPositive c = true ↔
          0 < Link.planeCross (deriv (L.shadow (v (c, true)).1) (v (c, true)).2)
            (deriv (L.shadow (v (c, false)).1) (v (c, false)).2)) := by
  obtain ⟨-, v, h⟩ := hD
  exact ⟨v, h.followsOrder, h.1, h.2.1, h.2.2.2.2, h.2.2.1⟩

end LinkDiagram

end Canon
