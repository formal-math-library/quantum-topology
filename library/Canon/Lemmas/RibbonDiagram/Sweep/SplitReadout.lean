import Canon.Lemmas.RibbonDiagram.Sweep.TokensStep
import Canon.Lemmas.RibbonDiagram.Sweep.Code

/-!
# Split pictures have a vanishing read-out

If a cap before the last one joins a region to itself, the read-out of the label model vanishes
when the first strand of the first such cap is cut just before it.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-! ### Helper lemmas -/

/-- The label model has no history after a list of events if it has none before. -/
theorem labelRun_nil_right (es : List (SweepEvent C)) : labelRun es [] = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

/-- Only a cap whose two outer intervals lie in one region changes the number of caps that
joined a region to itself. -/
theorem exists_cap_of_selfMerges_ne (e : SweepEvent C) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) (h : (e.regionStep x r).selfMerges ≠ r.selfMerges) :
    ∃ p y m z post, e = SweepEvent.cap p ∧ r.row.drop p = y :: m :: z :: post ∧
      r.name y = r.name z := by
  cases e with
  | cross p o =>
    exfalso; apply h
    simp only [regionStep]
    split <;> rfl
  | curl p o =>
    exfalso; apply h
    simp only [regionStep]
    split <;> rfl
  | cup p V =>
    exfalso; apply h
    simp only [regionStep]
    split <;> rfl
  | cap p =>
    simp only [regionStep] at h
    split at h
    · rename_i y m z post hrow
      split at h
      · rename_i hname
        exact ⟨p, y, m, z, post, rfl, hrow, hname⟩
      · exact absurd rfl h
    · exact absurd rfl h

/-- A list of events that changes the number of caps joining a region to itself has a first
event that does. -/
theorem exists_first_selfMerge (es : List (SweepEvent C))
    (x : List (LinkStrand C) × LinkState C) (r : RegionState)
    (h : r.selfMerges < (regionRun es x r).selfMerges) :
    ∃ pre e post, es = pre ++ e :: post ∧ (regionRun pre x r).selfMerges = r.selfMerges ∧
      (e.regionStep (drawAll pre x) (regionRun pre x r)).selfMerges ≠ r.selfMerges := by
  induction es generalizing x r with
  | nil => exact absurd h (lt_irrefl _)
  | cons e es ih =>
    by_cases hstep : (e.regionStep x r).selfMerges = r.selfMerges
    · have h' : (e.regionStep x r).selfMerges <
          (regionRun es (e.draw x) (e.regionStep x r)).selfMerges := by
        rw [hstep]; exact h
      obtain ⟨pre, e', post, rfl, hpre, hne⟩ := ih (e.draw x) (e.regionStep x r) h'
      exact ⟨e :: pre, e', post, rfl, hpre.trans hstep, fun hh => hne (hh.trans hstep.symm)⟩
    · exact ⟨[], e, es, rfl, rfl, hstep⟩

/-- A history that is balanced for a cut of the strand at the position `p` has no successor under
the cap at `p` when the two outer intervals of the cap lie in one region: that region contains a
side of the cut strand, so neither interval is marked `true`. -/
theorem labelSucc_cap_eq_nil {r : RegionState} {p y m z c : ℕ} {post : List ℕ}
    (hrow : r.row.drop p = y :: m :: z :: post) (hname : r.name y = r.name z)
    (hy : y < r.fresh) {h : LabelHist} (hb : r.Balanced [r.row.getD p 0, c] h) :
    (SweepEvent.cap p : SweepEvent C).labelSucc h.1 = [] := by
  obtain ⟨hlen, -, hbal⟩ := hb
  have hget : r.row.getD p 0 = y := by
    have h0 : (r.row.drop p)[0]? = some y := by rw [hrow]; rfl
    rw [List.getElem?_drop, add_zero] at h0
    rw [List.getD_eq_getElem?_getD, h0]; rfl
  have htok : r.tokens h.1 y = 0 := by
    have h1 := hbal y hy
    have h2 : 1 ≤ r.cutMarks [r.row.getD p 0, c] y := by
      rw [hget, RegionState.cutMarks, List.countP_cons_of_pos (by simp)]
      exact Nat.le_add_left _ _
    omega
  have hrow' : r.row = r.row.take p ++ y :: m :: z :: post := by
    rw [← hrow, List.take_append_drop]
  have hlrow : p + 3 ≤ r.row.length := by
    have := congrArg List.length hrow
    simp only [List.length_drop, List.length_cons] at this
    omega
  obtain ⟨b₀, b₁, b₂, rest, hdrop⟩ : ∃ b₀ b₁ b₂ rest, h.1.drop p = b₀ :: b₁ :: b₂ :: rest := by
    have hl : 3 ≤ (h.1.drop p).length := by rw [List.length_drop]; omega
    match hd : h.1.drop p, hl with
    | b₀ :: b₁ :: b₂ :: rest, _ => exact ⟨b₀, b₁, b₂, rest, rfl⟩
  have hl' : h.1 = h.1.take p ++ b₀ :: b₁ :: b₂ :: rest := by
    rw [← hdrop, List.take_append_drop]
  have hzip : r.row.zip h.1 =
      (r.row.take p).zip (h.1.take p) ++ (y, b₀) :: (m, b₁) :: (z, b₂) :: post.zip rest := by
    conv_lhs => rw [hrow', hl']
    rw [List.zip_append (by simp only [List.length_take]; omega)]
    rfl
  rw [RegionState.tokens, List.countP_eq_zero, hzip] at htok
  have hb₀ : b₀ = false := by
    have := htok (y, b₀) (by simp)
    simpa using this
  have hb₂ : b₂ = false := by
    have := htok (z, b₂) (by simp)
    simpa [hname] using this
  subst hb₀ hb₂
  simp only [labelSucc, hdrop]
  cases b₁ <;> rfl

/-- If a cap before the last one joins a region to itself, the read-out of the label model
vanishes when the first strand of the first such cap is cut just before it. -/
theorem exists_readout_eq_zero
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hself : 0 < (regionRun es emptyPicture RegionState.init).selfMerges) :
    ∃ t q, t ≤ es.length ∧ q < (drawAll (es.take t) emptyPicture).1.length ∧
      ∀ wt : ℕ → ZMod 4 → R, readout wt es t q = 0 := by
  obtain ⟨pre, e, post, rfl, hpre, hstep⟩ :=
    exists_first_selfMerge es emptyPicture RegionState.init hself
  obtain ⟨p, y, m, z, post', rfl, hrow, hname⟩ :=
    exists_cap_of_selfMerges_ne e _ _ (fun hh => hstep (hh.trans hpre))
  have hfit₁ : AllFit pre emptyPicture := (allFit_append.mp (allFit_append.mp hfit).1).1
  have hfit₂ : (SweepEvent.cap p : SweepEvent C).Fits (drawAll pre emptyPicture).1 :=
    (allFit_append.mp (allFit_append.mp hfit).1).2.1
  have hreach : Reach (drawAll pre emptyPicture) (regionRun pre emptyPicture RegionState.init) :=
    reach_drawAll Reach.init pre hfit₁
  have hp : p < (drawAll pre emptyPicture).1.length := by
    obtain ⟨a, b, ha, -⟩ := hfit₂
    exact (List.getElem?_eq_some_iff.mp ha).1
  have hy : y < (regionRun pre emptyPicture RegionState.init).fresh :=
    hreach.wf.row_lt y (List.mem_of_mem_drop (hrow ▸ List.mem_cons_self))
  have hex := exact_labelRun_cut hfit₁ hpre (t := pre.length) (q := p)
    (by rw [List.take_length]; exact hp)
  rw [List.take_length, List.drop_length] at hex
  have hnil : (SweepEvent.cap p : SweepEvent C).labelStep
      (labelCut p (labelRun pre [([true], [])])) = [] := by
    rw [labelStep, List.flatMap_eq_nil_iff]
    intro h hh
    rw [labelSucc_cap_eq_nil hrow hname hy
      ((((RegionState.exact_iff _ _ _).mp hex).2 h).mp hh)]
    rfl
  refine ⟨pre.length, p, by simp, by rw [List.take_left']; exact hp; rfl, fun wt => ?_⟩
  rw [readout, List.take_left' rfl, List.drop_left' rfl]
  show (((labelRun post ((SweepEvent.cap p : SweepEvent C).labelStep
    (labelCut p (labelRun pre [([true], [])])))).filter _).map _).sum = 0
  rw [hnil, labelRun_nil_right]
  rfl

end RibbonDiagramB
