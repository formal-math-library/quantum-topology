import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Third moves in standard form from the order of visits

A triangle in two codes that follow lists of visits gives a third Reidemeister move in standard
form once its crossings are numbered last. The parity of its three signs says which of the two
configurations it is; mirror images exchange the two.

## Main results

* `LinkDiagram.exists_three`;
* `LinkDiagram.exists_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkDiagram

open LinkHomology

variable {D D' : LinkDiagram} {ι ι' : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ}
  {v' : Fin D'.numCrossings × Bool → ι' × ℝ}

/-- The visits of a mirror image are those of the code, with over and under exchanged. -/
theorem FollowsOrder.mirror (hv : D.FollowsOrder v) :
    D.mirror.FollowsOrder fun x => v (x.1, !x.2) := by
  refine ⟨fun x y h hk => ?_, fun x => ?_⟩
  · have h' := hv.1 _ _ h hk
    exact Prod.ext (congrArg Prod.fst h' :) (by simpa using congrArg Prod.snd h')
  · obtain ⟨y, hy, hc, hmin⟩ := hv.2 (x.1, !x.2)
    let k : Fin D.numCrossings → Fin 4 := fun c => if D.isPositive c then 3 else 1
    refine ⟨(y.1, !y.2), ?_, (by simpa only [Bool.not_not] using hc), fun z hz => ?_⟩
    · show (D.rotateSlots k).symm (D.edge (D.rotateSlots k (x.1, D.mirror.outSlot x.1 x.2))) =
        (y.1, D.mirror.inSlot y.1 (!y.2))
      rw [Equiv.symm_apply_eq]
      show D.edge (x.1, D.mirror.outSlot x.1 x.2 + k x.1) =
        (y.1, D.mirror.inSlot y.1 (!y.2) + k y.1)
      refine ((congrArg (fun s => D.edge (x.1, s)) (D.outSlot_mirror x.1 x.2)).trans hy).trans ?_
      exact Prod.ext rfl ((D.inSlot_mirror y.1 (!y.2)).trans (by rw [Bool.not_not])).symm
    · have := hmin (z.1, !z.2) hz
      simpa only [Bool.not_not] using this

/-- The slot at a side, read in a mirror image. -/
lemma sideSlot_mirror (x : Fin D.numCrossings × Bool) (o : Bool) :
    D.mirror.sideSlot x o + (if D.isPositive x.1 then 3 else 1) = D.sideSlot (x.1, !x.2) o := by
  cases o
  exacts [D.inSlot_mirror x.1 x.2, D.outSlot_mirror x.1 x.2]

/-- If the visits of two codes change places in pairs along the sides of a triangle whose
crossings are numbered last, with the parity of signs of the first configuration, there is a
third move in standard form; its old and new sides are the sides named by the visits, and every
side named so is one of them at one of its two ends. -/
theorem exists_three (hn : D.numCrossings = D'.numCrossings) (h3 : 3 ≤ D.numCrossings)
    (hfree : D.numFreeCircles = D'.numFreeCircles) (hv : D.FollowsOrder v)
    (hv' : D'.FollowsOrder v')
    {a b c : Fin D.numCrossings} (ha : a = lastThreeCrossing h3 0)
    (hb : b = lastThreeCrossing h3 1) (hc : c = lastThreeCrossing h3 2)
    (hsign : ∀ d, D'.isPositive (Fin.cast hn (Equiv.swap a b d)) = D.isPositive d)
    (hparity : ((D.isPositive a == D.isPositive b) == D.isPositive c) = false)
    (htwin : ∀ x, triangleVisits a b c x ≠ x → (v (triangleVisits a b c x)).1 = (v x).1)
    (hnext : ∀ x, triangleVisits a b c x ≠ x → (v x).2 < (v (triangleVisits a b c x)).2 →
      ∀ z, (v z).1 = (v x).1 → z ≠ triangleVisits a b c x →
        circleGap (v x).2 (v (triangleVisits a b c x)).2 < circleGap (v x).2 (v z).2)
    (hM : decide ((v (a, false)).2 < (v (c, true)).2) =
      ((decide ((v (a, true)).2 < (v (b, true)).2) == D.isPositive b) == D.isPositive c))
    (hB : decide ((v (b, false)).2 < (v (c, false)).2) =
      (decide ((v (a, true)).2 < (v (b, true)).2) == (D.isPositive a == D.isPositive c)))
    (hk : KeepsOrder v v'
      (Prod.map (fun d => Fin.cast hn (Equiv.swap a b d)) id ∘ triangleVisits a b c)) :
    ∃ M : ReidemeisterThreeData D D',
      (∀ z ∈ (ReidemeisterMove.three M).oldSides, ∃ x, triangleVisits a b c x ≠ x ∧
        z = (x.1, D.sideSlot x (decide ((v x).2 < (v (triangleVisits a b c x)).2)))) ∧
      (∀ z ∈ (ReidemeisterMove.three M).newSides, ∃ x, triangleVisits a b c x ≠ x ∧
        let y := Prod.map (fun d => Fin.cast hn (Equiv.swap a b d)) id (triangleVisits a b c x)
        z = (y.1, D'.sideSlot y (decide ((v x).2 < (v (triangleVisits a b c x)).2)))) ∧
      ∀ x, triangleVisits a b c x ≠ x →
        let z := (x.1, D.sideSlot x (decide ((v x).2 < (v (triangleVisits a b c x)).2)))
        let y := Prod.map (fun d => Fin.cast hn (Equiv.swap a b d)) id (triangleVisits a b c x)
        let z' := (y.1, D'.sideSlot y (decide ((v x).2 < (v (triangleVisits a b c x)).2)))
        (z ∈ (ReidemeisterMove.three M).oldSides ∨
            D.edge z ∈ (ReidemeisterMove.three M).oldSides) ∧
          (z' ∈ (ReidemeisterMove.three M).newSides ∨
            D'.edge z' ∈ (ReidemeisterMove.three M).newSides) := by
  have hne : ∀ {i j : Fin 3}, i ≠ j → lastThreeCrossing h3 i ≠ lastThreeCrossing h3 j :=
    fun {i j} hij h => hij (Fin.ext (by simpa [lastThreeCrossing] using congrArg Fin.val h))
  have h₁₂ : a ≠ b := ha ▸ hb ▸ hne (by decide)
  have h₂₃ : b ≠ c := hb ▸ hc ▸ hne (by decide)
  have h₁₃ : a ≠ c := ha ▸ hc ▸ hne (by decide)
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, -⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
  set π := triangleVisits a b c
  have hππ : ∀ x, π (π x) = x := fun x => by
    obtain ⟨d, β⟩ := x
    obtain ⟨-, -, -, -, -, -, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
    by_cases hd : d = a ∨ d = b ∨ d = c
    · rcases hd with rfl | rfl | rfl <;> cases β <;> simp only [π, r₁, r₂, r₃, r₄, r₅, r₆]
    · simp only [not_or] at hd
      simp only [π, r₇ (d, β) hd.1 hd.2.1 hd.2.2]
  let o : Fin D.numCrossings × Bool → Bool := fun x => decide ((v x).2 < (v (π x)).2)
  have hside : ∀ x, π x ≠ x → D.IsSide x (π x) (o x) := fun x hx =>
    hv.isSide_of_next (htwin x hx) hx.symm (hnext x hx) fun hlt z hz hzy => by
      have := hnext (π x) (by rw [hππ]; exact hx.symm) (by rwa [hππ]) z hz
      rw [hππ] at this
      exact this hzy
  have hflip : ∀ x, π x ≠ x → o (π x) = !o x := fun x hx => by
    have hne' : (v x).2 ≠ (v (π x)).2 := fun h =>
      hx (hv.1 _ _ (htwin x hx) ⟨0, by simp [h]⟩)
    rw [← decide_not]
    simp only [o, hππ, decide_eq_decide, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne hne'.symm⟩
  set oT := decide ((v (a, true)).2 < (v (b, true)).2)
  set oM := decide ((v (a, false)).2 < (v (c, true)).2)
  set oB := decide ((v (b, false)).2 < (v (c, false)).2)
  have hT : D.IsSide (a, true) (b, true) oT := by
    simpa only [o, r₁] using hside (a, true) (by simp [r₁, h₁₂.symm])
  have hM' : D.IsSide (a, false) (c, true) oM := by
    simpa only [o, r₃] using hside (a, false) (by simp [r₃])
  have hB' : D.IsSide (b, false) (c, false) oB := by
    simpa only [o, r₅] using hside (b, false) (by simp [r₅, h₂₃.symm])
  -- the slots at the corners turn as in the first configuration
  have hturn : ∀ δ p₁ p₂ p₃ : Bool, ((p₁ == p₂) == p₃) = false →
      let oT := δ; let oM := (δ == p₂) == p₃; let oB := δ == (p₁ == p₃)
      let out : Bool → Bool → Fin 4 := fun p b => if b then (if p then 1 else 3) else 2
      let inn : Bool → Bool → Fin 4 := fun p b => if b then (if p then 3 else 1) else 0
      let T₁ := if oT then out p₁ true else inn p₁ true
      let T₂ := if !oT then out p₂ true else inn p₂ true
      let M₁ := if oM then out p₁ false else inn p₁ false
      let M₃ := if !oM then out p₃ true else inn p₃ true
      let B₂ := if oB then out p₂ false else inn p₂ false
      let B₃ := if !oB then out p₃ false else inn p₃ false
      B₂ = T₂ + 1 ∧ M₃ = B₃ + 1 ∧ M₁ = T₁ + 3 := by decide
  obtain ⟨e₁, e₂, e₃⟩ := hturn oT (D.isPositive a) (D.isPositive b) (D.isPositive c) hparity
  rw [← hB] at e₁ e₂
  rw [← hM] at e₂ e₃
  change D.sideSlot (b, false) oB = D.sideSlot (b, true) (!oT) + 1 at e₁
  change D.sideSlot (c, true) (!oM) = D.sideSlot (c, false) (!oB) + 1 at e₂
  change D.sideSlot (a, false) oM = D.sideSlot (a, true) oT + 3 at e₃
  have hodd : ∀ d o, ((D.sideSlot (d, true) o : Fin 4) : ℕ) % 2 = 1 := fun d o => by
    unfold sideSlot inSlot outSlot
    cases o <;> cases D.isPositive d <;> simp
  have heven : ∀ d o, ((D.sideSlot (d, false) o : Fin 4) : ℕ) % 2 = 0 := fun d o => by
    unfold sideSlot inSlot outSlot
    cases o <;> simp
  set s := D.sideSlot (a, true) oT
  set t := D.sideSlot (b, true) (!oT)
  set u := D.sideSlot (c, false) (!oB)
  have hcorner : cornerTurn s = 1 := if_pos (hodd _ _)
  let e : Fin D.numCrossings ≃ Fin D'.numCrossings := (Equiv.swap a b).trans (finCongr hn)
  have hslot : ∀ z, slidSlot hn h3 s t u z = Prod.map e id (D.triangleSlide a b c s t u z) :=
    fun z => by
      have hs : (s : ℕ) % 2 = 1 := hodd _ _
      subst ha hb hc
      simp only [slidSlot, hs, if_true]
      rfl
  have hslide := triangleSlide_visits h₁₂ h₂₃ h₁₃ e₁ e₂ e₃
  have hvisit : ∀ x q, slidSlot hn h3 s t u (x.1, D.sideSlot x q) =
      ((Prod.map e id (π x)).1, D'.sideSlot (Prod.map e id (π x)) q) := fun x q => by
    rw [hslot, hslide]
    have hp : D'.isPositive (e (π x).1) = D.isPositive (π x).1 := hsign _
    simp [sideSlot, inSlot, outSlot, hp, π]
  have hedge : ∀ z, slidSlot hn h3 s t u (D.edge z) = D'.edge (slidSlot hn h3 s t u z) := by
    have key : ∀ x : Fin D.numCrossings × Bool,
        slidSlot hn h3 s t u (D.edge (x.1, D.outSlot x.1 x.2)) =
          D'.edge (slidSlot hn h3 s t u (x.1, D.outSlot x.1 x.2)) := fun x => by
      obtain ⟨y, hy, -⟩ := hv.2 x
      have h := hk.edge_eq hv hv' ((e.surjective.prodMap Function.surjective_id).comp
        π.surjective) hy
      exact (congrArg _ hy).trans ((hvisit y false).trans
        (h.symm.trans (congrArg D'.edge (hvisit x true).symm)))
    intro z
    obtain ⟨x, rfl | rfl⟩ := exists_outgoing z
    · exact key x
    · rw [D.edge_edge, key x, D'.edge_edge]
  refine ⟨{
      numCrossings_eq := hn
      three_le := h3
      numFreeCircles_eq := hfree
      s := s
      t := t
      u := u
      t_parity := (hodd _ _).trans (hodd _ _).symm
      u_parity := by rw [heven, hodd]; simp
      edge_ab := by rw [← ha, ← hb]; exact hT
      edge_bc := by rw [hcorner, ← hb, ← hc, ← e₁]; exact hB'
      edge_ca := by
        rw [hcorner, ← hc, ← ha, ← e₂,
          (by decide : ∀ r : Fin 4, r - 1 = r + 3), ← e₃]
        exact (congrArg D.edge hM'.symm).trans (D.edge_edge _)
      edge_eq := hedge
      isPositive_eq := fun d => by rw [← ha, ← hb]; exact hsign d }, ?_⟩
  have hsides : ∀ z ∈ ([(lastThreeCrossing h3 0, s),
      (lastThreeCrossing h3 1, t + cornerTurn s),
      (lastThreeCrossing h3 2, u + cornerTurn s)] : List _),
      ∃ x, π x ≠ x ∧ z = (x.1, D.sideSlot x (o x)) := by
    intro z hz
    rw [hcorner, ← ha, ← hb, ← hc, ← e₁, ← e₂] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨(a, true), by simp [r₁, h₁₂.symm], by simp [o, r₁, s, oT]⟩
    · exact ⟨(b, false), by simp [r₅, h₂₃.symm], by simp [o, r₅, oB]⟩
    · refine ⟨(c, true), by simp [r₄], ?_⟩
      have hf := hflip (a, false) (by simp [r₃])
      simp only [r₃] at hf
      rw [hf]
      simp [o, r₃, oM]
  have hends : ∀ x, π x ≠ x → (x.1, D.sideSlot x (o x)) ∈ ([(lastThreeCrossing h3 0, s),
      (lastThreeCrossing h3 1, t + cornerTurn s),
      (lastThreeCrossing h3 2, u + cornerTurn s)] : List _) ∨
      D.edge (x.1, D.sideSlot x (o x)) ∈ ([(lastThreeCrossing h3 0, s),
      (lastThreeCrossing h3 1, t + cornerTurn s),
      (lastThreeCrossing h3 2, u + cornerTurn s)] : List _) := by
    rw [hcorner, ← ha, ← hb, ← hc, ← e₁, ← e₂]
    intro x hx
    have hf := hflip x hx
    have hs' : D.edge (x.1, D.sideSlot x (o x)) = ((π x).1, D.sideSlot (π x) (!o x)) := hside x hx
    rw [← hf] at hs'
    obtain ⟨d, β⟩ := x
    have hd : d = a ∨ d = b ∨ d = c := by
      by_contra hd
      simp only [not_or] at hd
      exact hx ((triangleVisits_apply h₁₂ h₂₃ h₁₃).2.2.2.2.2.2 (d, β) hd.1 hd.2.1 hd.2.2)
    have hca : o (c, true) = !oM := by
      have hf := hflip (a, false) (by simp [r₃])
      simp only [r₃] at hf
      rw [hf]
      simp [o, r₃, oM]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rw [hs']
    rcases hd with rfl | rfl | rfl <;> cases β
    · rw [r₃, hca]
      simp
    · exact .inl (.inl ⟨rfl, by simp [o, r₁, s, oT]⟩)
    · exact .inl (.inr (.inl ⟨rfl, by simp [o, r₅, oB]⟩))
    · rw [r₂]
      simp [o, r₁, s, oT]
    · rw [r₆]
      simp [o, r₅, oB]
    · exact .inl (.inr (.inr ⟨rfl, by rw [hca]⟩))
  refine ⟨hsides, fun z hz => ?_, fun x hx => ⟨hends x hx, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x, hx, rfl⟩ := hsides w hw
    exact ⟨x, hx, hvisit x _⟩
  · refine (hends x hx).imp (fun h => List.mem_map.2 ⟨_, h, hvisit x _⟩)
      fun h => List.mem_map.2 ⟨_, h, ?_⟩
    rw [hedge, hvisit x]
    rfl

/-- If the visits of two codes change places in pairs along the sides of a triangle whose
crossings are numbered last, the top and middle strands meeting in the last, with the parity of
signs of the second configuration, there is a third move of the mirror images; its old and new
sides are the sides named by the visits. -/
theorem exists_mirrorThree (hn : D.numCrossings = D'.numCrossings) (h3 : 3 ≤ D.numCrossings)
    (hfree : D.numFreeCircles = D'.numFreeCircles) (hv : D.FollowsOrder v)
    (hv' : D'.FollowsOrder v')
    {a b c : Fin D.numCrossings} (ha : a = lastThreeCrossing h3 2)
    (hb : b = lastThreeCrossing h3 1) (hc : c = lastThreeCrossing h3 0)
    (hsign : ∀ d, D'.isPositive (Fin.cast hn (Equiv.swap c b d)) = D.isPositive d)
    (hparity : ((D.isPositive a == D.isPositive b) == D.isPositive c) = true)
    (htwin : ∀ x, triangleVisits a b c x ≠ x → (v (triangleVisits a b c x)).1 = (v x).1)
    (hnext : ∀ x, triangleVisits a b c x ≠ x → (v x).2 < (v (triangleVisits a b c x)).2 →
      ∀ z, (v z).1 = (v x).1 → z ≠ triangleVisits a b c x →
        circleGap (v x).2 (v (triangleVisits a b c x)).2 < circleGap (v x).2 (v z).2)
    (hM : decide ((v (a, false)).2 < (v (c, true)).2) =
      ((decide ((v (a, true)).2 < (v (b, true)).2) == D.isPositive b) == D.isPositive c))
    (hB : decide ((v (b, false)).2 < (v (c, false)).2) =
      (decide ((v (a, true)).2 < (v (b, true)).2) == (D.isPositive a == D.isPositive c)))
    (hk : KeepsOrder v v'
      (Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id ∘ triangleVisits a b c)) :
    ∃ M : ReidemeisterThreeData D.mirror D'.mirror,
      (∀ z ∈ (ReidemeisterMove.mirrorThree M).oldSides, ∃ x, triangleVisits a b c x ≠ x ∧
        z = (x.1, D.sideSlot x (decide ((v x).2 < (v (triangleVisits a b c x)).2)))) ∧
      (∀ z ∈ (ReidemeisterMove.mirrorThree M).newSides, ∃ x, triangleVisits a b c x ≠ x ∧
        let y := Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id (triangleVisits a b c x)
        z = (y.1, D'.sideSlot y (decide ((v x).2 < (v (triangleVisits a b c x)).2)))) ∧
      ∀ x, triangleVisits a b c x ≠ x →
        let z := (x.1, D.sideSlot x (decide ((v x).2 < (v (triangleVisits a b c x)).2)))
        let y := Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id (triangleVisits a b c x)
        let z' := (y.1, D'.sideSlot y (decide ((v x).2 < (v (triangleVisits a b c x)).2)))
        (z ∈ (ReidemeisterMove.mirrorThree M).oldSides ∨
            D.edge z ∈ (ReidemeisterMove.mirrorThree M).oldSides) ∧
          (z' ∈ (ReidemeisterMove.mirrorThree M).newSides ∨
            D'.edge z' ∈ (ReidemeisterMove.mirrorThree M).newSides) := by
  have hne : ∀ {i j : Fin 3}, i ≠ j → lastThreeCrossing h3 i ≠ lastThreeCrossing h3 j :=
    fun {i j} hij h => hij (Fin.ext (by simpa [lastThreeCrossing] using congrArg Fin.val h))
  have h₁₂ : a ≠ b := ha ▸ hb ▸ hne (by decide)
  have h₂₃ : b ≠ c := hb ▸ hc ▸ hne (by decide)
  have h₁₃ : a ≠ c := ha ▸ hc ▸ hne (by decide)
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ := triangleVisits_apply h₁₂ h₂₃ h₁₃
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ := triangleVisits_apply h₂₃.symm h₁₂.symm h₁₃.symm
  -- in the mirror the bottom strand is on top
  let f : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool := fun x => (x.1, !x.2)
  have hff : ∀ x, f (f x) = x := fun x => Prod.ext rfl (Bool.not_not x.2)
  have hconj : ∀ x, f (triangleVisits c b a x) = triangleVisits a b c (f x) := by
    rintro ⟨d, β⟩
    by_cases hd : d = a ∨ d = b ∨ d = c
    · rcases hd with rfl | rfl | rfl <;> cases β <;>
        simp [f, r₁, r₂, r₃, r₄, r₅, r₆, q₁, q₂, q₃, q₄, q₅, q₆]
    · simp only [not_or] at hd
      simp [f, r₇ (d, !β) hd.1 hd.2.1 hd.2.2, q₇ (d, β) hd.2.2 hd.2.1 hd.1]
  have hne_f : ∀ x, triangleVisits c b a x ≠ x → triangleVisits a b c (f x) ≠ f x :=
    fun x hx h => hx (by rw [← hff (triangleVisits c b a x), hconj, h, hff])
  let v₁ : Fin D.numCrossings × Bool → ι × ℝ := fun x => v (f x)
  have hv₁ : ∀ x, v (f (triangleVisits c b a x)) = v (triangleVisits a b c (f x)) := fun x =>
    congrArg v (hconj x)
  let σ : Fin D.numCrossings → Fin D'.numCrossings := fun d => Fin.cast hn (Equiv.swap c b d)
  have hφ : ∀ x, v' (Prod.map σ id (f (triangleVisits c b a x))) =
      v' (Prod.map σ id (triangleVisits a b c (f x))) := fun x =>
    congrArg (fun z => v' (Prod.map σ id z)) (hconj x)
  have hlt : ∀ x y : Fin D.numCrossings × Bool, (v x).1 = (v y).1 → x ≠ y →
      decide ((v y).2 < (v x).2) = !decide ((v x).2 < (v y).2) := fun x y h hxy => by
    rw [← decide_not, decide_eq_decide, not_lt]
    exact ⟨le_of_lt, fun hle => hle.lt_of_ne fun e => hxy (hv.1 x y h ⟨0, by simp [e]⟩)⟩
  have hT := htwin (a, true) (by simp [r₁, h₁₂.symm])
  have hMid := htwin (a, false) (by simp [r₃])
  have hBot := htwin (b, false) (by simp [r₅, h₂₃.symm])
  rw [r₁] at hT
  rw [r₃] at hMid
  rw [r₅] at hBot
  have hbool : ∀ oT p₁ p₂ p₃ : Bool, ((p₁ == p₂) == p₃) = true →
      (!((oT == p₂) == p₃)) = (((!(oT == (p₁ == p₃))) == !p₂) == !p₁) ∧
      (!oT) = ((!(oT == (p₁ == p₃))) == ((!p₃) == (!p₁))) ∧
      (((!p₃) == (!p₂)) == (!p₁)) = false := by decide
  obtain ⟨g₁, g₂, g₃⟩ := hbool (decide ((v (a, true)).2 < (v (b, true)).2))
    (D.isPositive a) (D.isPositive b) (D.isPositive c) hparity
  have hswap : decide ((v (c, false)).2 < (v (b, false)).2) =
      !decide ((v (b, false)).2 < (v (c, false)).2) :=
    hlt _ _ hBot.symm (by simp [h₂₃])
  obtain ⟨M, hold, hnew, hends⟩ := exists_three (D := D.mirror) (D' := D'.mirror) (v := v₁)
    (v' := fun y => v' (y.1, !y.2)) hn h3 hfree hv.mirror hv'.mirror (a := c) (b := b) (c := a)
    hc hb ha (fun d => congrArg (! ·) (hsign d)) g₃
    (fun x hx => (congrArg Prod.fst (hv₁ x)).trans (htwin (f x) (hne_f x hx)))
    (fun x hx hl z hz hzy => (congrArg (fun p => circleGap (v (f x)).2 p.2) (hv₁ x)).trans_lt
      (hnext (f x) (hne_f x hx) (hl.trans_eq (congrArg Prod.snd (hv₁ x))) (f z) hz fun h =>
        hzy (((hff z).symm.trans (congrArg f (h.trans (hconj x).symm))).trans (hff _))))
    (by
      show decide ((v (c, true)).2 < (v (a, false)).2) =
        ((decide ((v (c, false)).2 < (v (b, false)).2) == !D.isPositive b) == !D.isPositive a)
      rw [hlt _ _ hMid.symm (by simp), hswap, hM, hB]
      exact g₁)
    (by
      show decide ((v (b, true)).2 < (v (a, true)).2) =
        (decide ((v (c, false)).2 < (v (b, false)).2) ==
          ((!D.isPositive c) == (!D.isPositive a)))
      rw [hlt _ _ hT.symm (by simp [h₁₂]), hswap, hB]
      exact g₂)
    ⟨fun x y => (hk.1 (f x) (f y)).trans
      (iff_of_eq (congrArg₂ (fun p q => p.1 = q.1) (hφ x).symm (hφ y).symm)),
      fun x y z hy hz h => ((congrArg₂ (fun p q => circleGap p.2 q.2) (hφ x) (hφ y)).trans_lt
        (hk.2 (f x) (f y) (f z) hy hz h)).trans_eq
          (congrArg₂ (fun p q => circleGap p.2 q.2) (hφ x) (hφ z)).symm⟩
  -- slots of the mirror image, read in the code
  refine ⟨M, fun z hz => ?_, fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (show z ∈ ((ReidemeisterMove.three M).oldSides).map
      (D.rotateSlots fun d => if D.isPositive d then 3 else 1) from hz)
    obtain ⟨x, hx, rfl⟩ := hold w hw
    refine ⟨f x, hne_f x hx, Prod.ext rfl ((D.sideSlot_mirror x _).trans ?_)⟩
    exact congrArg (fun p => D.sideSlot (f x) (decide ((v (f x)).2 < p.2))) (hv₁ x)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x, hx, he⟩ := hnew (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u w)
      (List.mem_map.2 ⟨w, hw, rfl⟩)
    refine ⟨f x, hne_f x hx, ?_⟩
    refine Eq.trans ?_ (congrArg₂ (fun z p => ((Prod.map σ id z).1,
      D'.sideSlot (Prod.map σ id z) (decide ((v (f x)).2 < p.2)))) (hconj x) (hv₁ x))
    exact (congrArg (D'.rotateSlots fun d => if D'.isPositive d then 3 else 1) he).trans
      (Prod.ext rfl (D'.sideSlot_mirror _ _))
  · set k : Fin D.numCrossings → Fin 4 := fun d => if D.isPositive d then 3 else 1
    set k' : Fin D'.numCrossings → Fin 4 := fun d => if D'.isPositive d then 3 else 1
    have hx' : triangleVisits c b a (f x) ≠ f x := fun h => hx (by
      have := hconj (f x)
      rw [h, hff] at this
      exact this.symm)
    obtain ⟨h₁, h₂⟩ := hends (f x) hx'
    have hv' : v₁ (f x) = v x := congrArg v (hff x)
    have hv'' : v₁ (triangleVisits c b a (f x)) = v (triangleVisits a b c x) :=
      (hv₁ (f x)).trans (congrArg (fun w => v (triangleVisits a b c w)) (hff x))
    rw [show decide ((v x).2 < (v (triangleVisits a b c x)).2) =
        decide ((v₁ (f x)).2 < (v₁ (triangleVisits c b a (f x))).2) from
      (congrArg₂ (fun p q : ι × ℝ => decide (p.2 < q.2)) hv' hv'').symm]
    set o := decide ((v₁ (f x)).2 < (v₁ (triangleVisits c b a (f x))).2)
    have hz : D.rotateSlots k ((f x).1, D.mirror.sideSlot (f x) o) = (x.1, D.sideSlot x o) :=
      Prod.ext rfl ((D.sideSlot_mirror (f x) o).trans (congrArg (D.sideSlot · o) (hff x)))
    have hedge : ∀ (E : LinkDiagram) (w : Fin E.numCrossings × Fin 4),
        E.rotateSlots (fun d => if E.isPositive d then 3 else 1) (E.mirror.edge w) =
          E.edge (E.rotateSlots (fun d => if E.isPositive d then 3 else 1) w) := fun E w =>
      Equiv.apply_symm_apply _ _
    refine ⟨?_, ?_⟩
    · simp only [ReidemeisterMove.oldSides] at h₁
      rcases h₁ with h | h
      · exact .inl (hz ▸ List.mem_map_of_mem (f := D.rotateSlots k) h)
      · refine .inr ?_
        have := List.mem_map_of_mem (f := D.rotateSlots k) h
        exact ((hedge D _).trans (congrArg D.edge hz)) ▸ this
    set y' := Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id (triangleVisits c b a (f x))
    set y := Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id (triangleVisits a b c x)
    have hy : f (triangleVisits c b a (f x)) = triangleVisits a b c x :=
      (hconj (f x)).trans (congrArg _ (hff x))
    have hyy : ((y'.1, !y'.2) : Fin D'.numCrossings × Bool) = y :=
      congrArg (Prod.map (fun d => Fin.cast hn (Equiv.swap c b d)) id) hy
    have hz' : D'.rotateSlots k' (y'.1, D'.mirror.sideSlot y' o) = (y.1, D'.sideSlot y o) :=
      (show D'.rotateSlots k' (y'.1, D'.mirror.sideSlot y' o) =
          (y'.1, D'.sideSlot (y'.1, !y'.2) o) from Prod.ext rfl (D'.sideSlot_mirror y' o)).trans
        (congrArg (fun w : Fin D'.numCrossings × Bool => (w.1, D'.sideSlot w o)) hyy)
    simp only [ReidemeisterMove.newSides, List.mem_map] at h₂ ⊢
    rcases h₂ with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
    · exact .inl ⟨w, hw, (congrArg (D'.rotateSlots k') he).trans hz'⟩
    · exact .inr ⟨w, hw, (congrArg (D'.rotateSlots k') he).trans ((hedge D' _).trans
        (congrArg D'.edge hz'))⟩

end Canon.LinkDiagram
