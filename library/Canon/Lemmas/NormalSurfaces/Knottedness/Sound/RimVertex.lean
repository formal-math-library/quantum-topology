/-
An old mark that meets the boundary of the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Rim

/-!
# A mark through the boundary of the surface

Where one old mark meets the boundary of the surface it goes on in the other copy. A stay between
two crossings of the surface that turns round such a vertex, crossing the mark, shifts to a walk
beside the other copy that crosses the mark there.

## Main definitions

* `PatternedComplex.Sheets.IsBypass`: a detour that misses the surface and crosses one mark.

## Main results

* `PatternedComplex.Sheets.IsProper.isBypass_of_tripod`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Sheets

open Equiv StateCircles

variable {C : PatternedComplex} (S : C.Sheets)

/-- Crossing `a`, moving by `s₁`, crossing the mark `m`, moving by `s₂` and crossing `b` shifts to a
walk that misses the surface and crosses one mark. -/
def IsBypass (a : Fin C.size) (s₁ : List (Fin C.size)) (m : Fin C.size) (s₂ : List (Fin C.size))
    (b : Fin C.size) : Prop :=
  ∃ σ τ M A B, C.Slide m σ M τ ∧ C.mark M = true ∧ C.kind M = .lake ∧
    S.mem (S.openMate M) = false ∧ S.IsClearPath a A M ∧
    S.IsClearPath (C.boundaryMate M) B (C.boundaryMate b) ∧
    C.faceValue [a] * C.faceValue s₁ * σ = C.faceValue A ∧
    τ * C.faceValue s₂ * C.faceValue [b] = C.faceValue B

variable {S}

/-- Clear paths one after the other. -/
theorem IsClearPath.append {x y z : Fin C.size} {l m : List (Fin C.size)}
    (hl : S.IsClearPath x l y) (hm : S.IsClearPath y m z) : S.IsClearPath x (l ++ m) z :=
  ⟨hl.1.append hm.1, fun e he => (List.mem_append.1 he).elim (hl.2 e) (hm.2 e)⟩

/-- The end of a clear path may be moved in its region. -/
theorem IsClearPath.congr_right {x y y' : Fin C.size} {l : List (Fin C.size)}
    (h : C.SameRegion y y') (hl : S.IsClearPath x l y) : S.IsClearPath x l y' :=
  ⟨hl.1.congr_right h, hl.2⟩

/-- The value of one crossing backwards. -/
theorem faceValue_single_boundaryMate {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (hm : C.mark d = false) : C.faceValue [C.boundaryMate d] = (C.faceValue [d])⁻¹ := by
  simp only [faceValue, walkValue_cons, walkValue_nil, mul_one]
  exact eq_inv_of_mul_eq_one_left (C.faceCochain.crossing_mate d hk hm)

/-- A bypass backwards. -/
theorem IsBypass.reverse (hC : C.HasSeparateCaps) {a m b : Fin C.size}
    {s₁ s₂ : List (Fin C.size)} (h : S.IsBypass a s₁ m s₂ b)
    (ha : C.kind a = .lake ∧ C.mark a = false) (hb : C.kind b = .lake ∧ C.mark b = false)
    (hs₁ : ∀ e ∈ s₁, C.kind e = .lake ∧ C.mark e = false)
    (hs₂ : ∀ e ∈ s₂, C.kind e = .lake ∧ C.mark e = false) :
    S.IsBypass (C.boundaryMate b) (C.revPath s₂) (C.boundaryMate m) (C.revPath s₁)
      (C.boundaryMate a) := by
  obtain ⟨σ, τ, M, A, B, hsl, hM, hk, hold, hA, hB, hA', hB'⟩ := h
  have hne : ∀ {e}, C.kind e = .lake → C.kind e ≠ .glued := fun h => by
    rw [h]; exact RegionKind.noConfusion
  have hrev : ∀ s, (∀ e ∈ s, C.kind e = .lake ∧ C.mark e = false) →
      C.faceValue (C.revPath s) = (C.faceValue s)⁻¹ := fun s hs =>
    walkValue_revPath _ fun e he => C.faceCochain.crossing_mate e (hne (hs e he).1) (hs e he).2
  obtain ⟨hA₂, hAv⟩ := hA.reverse hC
  obtain ⟨hB₂, hBv⟩ := hB.reverse hC
  have hMo : S.IsOld M := by
    refine ⟨?_, hold, hne hk⟩
    cases h : S.mem M
    · rfl
    · exact absurd (S.kind_of_mem M h) (hne hk)
  refine ⟨τ⁻¹, σ⁻¹, C.boundaryMate M, C.revPath B, C.revPath A, hsl.reverse,
    by rw [mark_boundaryMate]; exact hM, hC M hk, ?_, hB₂, ?_, ?_, ?_⟩
  · rw [hMo.boundaryMate_eq, S.openMate_openMate]
    exact hMo.1
  · simpa [boundaryMate_boundaryMate] using hA₂
  · rw [hBv, ← hB', hrev s₂ hs₂, faceValue_single_boundaryMate (hne hb.1) hb.2]
    group
  · rw [hAv, ← hA', hrev s₁ hs₁, faceValue_single_boundaryMate (hne ha.1) ha.2]
    group

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- Crossing the boundary of the surface out of the old dart at it. -/
theorem faceValue_exit {u : Fin C.size} (hu : S.IsExit u) : C.faceValue [S.openMate u] =
    C.faceCorner (S.openTurn u) * (C.faceCorner (S.openMate (C.glue u)))⁻¹ := by
  have hu₂ := hS.isExit_glue hu
  have hk : C.kind (S.openMate (C.glue u)) ≠ .glued := by
    rw [hS.kind_openMate_exit hu₂]; exact RegionKind.noConfusion
  have hcm := C.faceCochain.crossing_mate _ hk (hS.mark_exit hu₂)
  rw [hS.boundaryMate_exit hu₂, C.glue_glue] at hcm
  have ht : C.turn (S.openMate (C.glue u)) = S.openTurn u := by
    rw [turn_apply, hS.boundaryMate_exit hu₂, C.glue_glue, S.openTurn_apply]
  rw [faceValue, walkValue_cons, walkValue_nil, mul_one, eq_inv_of_mul_eq_one_left hcm, crossing,
    ht, mul_inv_rev, inv_inv]
  rfl

omit hS in
/-- The lakes of a run do not repeat. -/
theorem injective_run {z : Fin C.size} (hz : S.IsExit z) {n : ℕ}
    (hrun : ∀ i ≤ n, S.mem ((S.openTurn ^ (i + 1)) z) = false) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : (S.openTurn ^ (i + 1)) z = (S.openTurn ^ (j + 1)) z) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi h.symm (Ne.symm hne) (by omega)
  have e : (S.openTurn ^ (j - i)) z = z := by
    apply (S.openTurn ^ (i + 1)).injective
    rw [← Perm.mul_apply, ← pow_add, show i + 1 + (j - i) = j + 1 by omega]
    exact h.symm
  have := hrun (j - i - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), e, hz.1] at this
  exact Bool.noConfusion this

/-- After the last lake of a run comes the first one of the other copy. -/
theorem turn_run {z w : Fin C.size}
    (hw : S.mem (S.openMate w) = true) {n : ℕ} (hn : (S.openTurn ^ (n + 1)) z = w)
    (hrun : ∀ i ≤ n, C.kind ((S.openTurn ^ (i + 1)) z) = .lake ∧
      (C.turn ^ i) (S.openTurn z) = (S.openTurn ^ (i + 1)) z) :
    (C.turn ^ (n + 1)) (S.openTurn z) = S.openTurn (C.glue (S.openMate w)) := by
  rw [pow_succ', Perm.mul_apply, (hrun n le_rfl).2, hn]
  refine hS.turn_of_mem ?_ hw
  rw [← hn, (hrun n le_rfl).1]
  exact RegionKind.noConfusion

omit hS in
/-- Two marks met on two runs that follow one another round a vertex follow one another. -/
private theorem sector_of_runs {T T' x m : Fin C.size} {n n' i j : ℕ}
    (hTT' : (C.turn ^ (n + 1)) T = T') (hx : (C.turn ^ i) T = x) (hm : (C.turn ^ j) T' = m)
    (hi : i ≤ n) (hj : j ≤ n') (hxm : C.mark x = true) (hmm : C.mark m = true)
    (hclean : ∀ k ≤ n, k ≠ i → C.mark ((C.turn ^ k) T) = false)
    (hclean' : ∀ k ≤ n', k ≠ j → C.mark ((C.turn ^ k) T') = false) : C.Sector x m := by
  have hadd : ∀ (k i : ℕ) (u : Fin C.size), (C.turn ^ k) ((C.turn ^ i) u) = (C.turn ^ (k + i)) u :=
    fun k i u => by rw [pow_add, Perm.mul_apply]
  refine ⟨hxm, hmm, n + 1 - i + j, by omega, ?_, fun k hk hlt => ?_⟩
  · rw [← hx, hadd, show n + 1 - i + j + i = j + (n + 1) by omega, ← hadd, hTT', hm]
  · rw [← hx, hadd]
    rcases Nat.lt_or_ge (k + i) (n + 1) with h | h
    · exact hclean _ (by omega) (by omega)
    · rw [show k + i = k + i - (n + 1) + (n + 1) by omega, ← hadd, hTT']
      exact hclean' _ (by omega) (by omega)

omit hS in
/-- Some steps round a vertex off the surface and the marks are a clear path with its value. -/
private theorem exists_clearPath {u v : Fin C.size} {k : ℕ} (hv : (C.turn ^ k) u = v)
    (hold : ∀ i < k, S.mem (S.openMate ((C.turn ^ i) u)) = false ∧
      C.mark ((C.turn ^ i) u) = false ∧ C.kind ((C.turn ^ i) u) = .lake) :
    ∃ p, S.IsClearPath u p v ∧ C.faceValue p = C.faceCorner u * (C.faceCorner v)⁻¹ := by
  refine ⟨C.turnPath u k, ⟨hv ▸ isPath_turnPath u k, fun e he => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_turnPath.1 he
    exact hold i hi
  · refine (walkValue_turnPath _ _ _).trans ?_
    rw [hv]
    rfl

/-- The mirror of an exit lies round another vertex. -/
private theorem not_sameCycle_mirror {x₀ x₂ z' u : Fin C.size} (hx₀ : S.IsExit x₀)
    (hx₂ : S.IsExit (S.openMate x₂)) (hc₂ : S.openTurn.SameCycle x₀ x₂)
    (hz'def : z' = C.glue (S.openMate x₂)) (hz' : S.openTurn.SameCycle (mirrorDart x₀) z')
    (hu : S.openTurn.SameCycle x₀ u) : ¬ S.openTurn.SameCycle (mirrorDart x₀) u := by
  intro hu'
  have hz'exit : S.IsExit z' := hz'def ▸ hS.isExit_glue hx₂
  have hzz : x₀ = z' := hS.exit_unique hx₀ hz'exit (hu.trans (hu'.symm.trans hz'))
  have hne : S.mem (S.openTurn x₂) = true := (S.mem_openTurn x₂).trans hx₂.1
  have hs := hS.side_eq_of_sameCycle hx₀.1 hne (Perm.sameCycle_apply_right.2 hc₂)
  rw [S.openTurn_apply, S.side_next _ (of_decide_eq_true hx₂.1)] at hs
  have hs' : S.side z' = !S.side (S.openMate x₂) := hz'def ▸ S.side_glue _ (of_decide_eq_true hx₂.1)
  rw [← hzz, hs] at hs'
  revert hs'
  cases S.side (S.openMate x₂) <;> simp

/-- Where one old mark meets the first copy of a vertex of the boundary, one old mark meets the
other copy. It slides to that one, and clear paths lead from that one to the crossings of the
boundary at the other copy. -/
private theorem exists_other_mark (hC : C.HasSeparateCaps) {x₀ x₁ x₂ : Fin C.size}
    (hx₀ : S.IsExit x₀) (hx₁ : S.IsOld x₁) (hx₁mark : C.mark x₁ = true)
    (hx₂ : S.IsExit (S.openMate x₂)) (hc₁ : S.openTurn.SameCycle x₀ x₁)
    (hc₂ : S.openTurn.SameCycle x₀ x₂)
    (honly : ∀ u, S.openTurn.SameCycle x₀ u → C.mark u = true → u = x₁) :
    ∃ m', S.IsOld m' ∧ C.mark m' = true ∧ C.kind (C.boundaryMate m') = .lake ∧
      C.Slide x₁ (C.faceCorner x₁ * (C.faceCorner (C.turn m'))⁻¹) (C.boundaryMate m')
        (C.faceCorner m' * (C.faceCorner (C.turn x₁))⁻¹) ∧
      (∃ p, S.IsClearPath (C.turn m') p (S.openMate (C.glue x₀)) ∧ C.faceValue p =
        C.faceCorner (C.turn m') * (C.faceCorner (S.openMate (C.glue x₀)))⁻¹) ∧
      ∃ p, S.IsClearPath (S.openTurn (C.glue (S.openMate x₂))) p m' ∧ C.faceValue p =
        C.faceCorner (S.openTurn (C.glue (S.openMate x₂))) * (C.faceCorner m')⁻¹ := by
  have hx₂m : S.mem x₂ = false := S.openMate_openMate x₂ ▸ hx₂.2
  have hset : {u | S.openTurn.SameCycle x₀ u ∧ C.mark u = true} = {x₁} :=
    Set.ext fun u => ⟨fun h => honly u h.1 h.2,
      fun h => by rw [Set.mem_singleton_iff.1 h]; exact ⟨hc₁, hx₁mark⟩⟩
  obtain ⟨n, hrun, -, hlast, hall⟩ := hS.exists_run hC hx₀
  obtain ⟨i₁, hi₁, hix₁⟩ := hall x₁ hc₁ hx₁.1
  have hnx₂ : (S.openTurn ^ (n + 1)) x₀ = x₂ := hS.entry_unique (hrun n le_rfl).1 hlast hx₂m hx₂.1
    ((Perm.SameCycle.symm ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans hc₂)
  -- the other copy
  obtain ⟨hA, hz'⟩ := hS.mirror_rim hx₀ hx₂.1 hc₂
  set z' := C.glue (S.openMate x₂) with hz'def
  have hz'exit : S.IsExit z' := hS.isExit_glue hx₂
  have hrim := hS.rim_mark x₀ hx₀.1 hx₀.2
  rw [hset, Set.ncard_singleton, eq_comm, Set.ncard_eq_one] at hrim
  obtain ⟨m', hm'⟩ := hrim
  have hm'iff : ∀ u, S.openTurn.SameCycle (mirrorDart x₀) u ∧ C.mark u = true ↔ u = m' :=
    fun u => by simpa using Set.ext_iff.1 hm' u
  obtain ⟨hm'cyc, hm'mark⟩ := (hm'iff m').2 rfl
  obtain ⟨hm'mem, hm'mate, -⟩ := hS.of_mark hm'mark
  obtain ⟨n', hrun', hbefore', hlast', hall'⟩ := hS.exists_run hC hz'exit
  have hcycle' : ∀ i, S.openTurn.SameCycle (mirrorDart x₀) ((S.openTurn ^ i) z') := fun i =>
    hz'.trans ⟨(i : ℕ), by simp⟩
  obtain ⟨j, hj, hjm'⟩ := hall' m' (hz'.symm.trans hm'cyc) hm'mem
  set A₀ := S.openMate (C.glue x₀) with hA₀
  have hx₀g := hS.isExit_glue hx₀
  have hA₀mate : S.openMate A₀ = C.glue x₀ := S.openMate_openMate _
  have hnA : (S.openTurn ^ (n' + 1)) z' = A₀ := hS.entry_unique (hrun' n' le_rfl).1 hlast' hx₀g.2
    (by rw [hA₀mate]; exact hx₀g.1) ((hcycle' _).symm.trans hA)
  have hjn : j < n' := by
    refine lt_of_le_of_ne hj fun e => ?_
    rw [e, hnA] at hjm'
    rw [← hjm', hA₀mate, hx₀g.1] at hm'mate
    exact Bool.noConfusion hm'mate
  -- the two copies are two vertices
  have hdiff : ∀ u, S.openTurn.SameCycle x₀ u → ¬ S.openTurn.SameCycle (mirrorDart x₀) u :=
    fun u => hS.not_sameCycle_mirror hx₀ hx₂ hc₂ hz'def hz'
  -- the vertex in the complex
  set T := S.openTurn x₀ with hT
  set T' := S.openTurn z' with hT'
  have hTT' : (C.turn ^ (n + 1)) T = T' :=
    hS.turn_run hx₂.1 hnx₂ fun i hi => (hrun i hi).2
  have hT'T : (C.turn ^ (n' + 1)) T' = T := by
    have := hS.turn_run (z := z') (by rw [hA₀mate]; exact hx₀g.1) hnA fun i hi => (hrun' i hi).2
    rwa [hA₀mate, C.glue_glue] at this
  have hTi : (C.turn ^ i₁) T = x₁ := (hrun i₁ hi₁).2.2.trans hix₁
  have hTj : (C.turn ^ j) T' = m' := (hrun' j hj).2.2.trans hjm'
  have hclean : ∀ i ≤ n, i ≠ i₁ → C.mark ((C.turn ^ i) T) = false := fun i hi hne => by
    rw [(hrun i hi).2.2]
    cases h : C.mark ((S.openTurn ^ (i + 1)) x₀)
    · rfl
    · have e := honly _ ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩ h
      exact absurd (injective_run hx₀ (fun i hi => (hrun i hi).1) hi hi₁ (e.trans hix₁.symm)) hne
  have hclean' : ∀ i ≤ n', i ≠ j → C.mark ((C.turn ^ i) T') = false := fun i hi hne => by
    rw [(hrun' i hi).2.2]
    cases h : C.mark ((S.openTurn ^ (i + 1)) z')
    · rfl
    · have e := (hm'iff _).1 ⟨hcycle' _, h⟩
      exact absurd
        (injective_run hz'exit (fun i hi => (hrun' i hi).1) hi hj (e.trans hjm'.symm)) hne
  have hadd : ∀ (k i : ℕ) (u : Fin C.size), (C.turn ^ k) ((C.turn ^ i) u) = (C.turn ^ (k + i)) u :=
    fun k i u => by rw [pow_add, Perm.mul_apply]
  have h12 : C.Sector x₁ m' :=
    sector_of_runs hTT' hTi hTj hi₁ hj hx₁mark hm'mark hclean hclean'
  have h21 : C.Sector m' x₁ :=
    sector_of_runs hT'T hTj hTi hj hi₁ hm'mark hx₁mark hclean' hclean
  have hxm : m' ≠ x₁ := fun e => hdiff x₁ hc₁ (e ▸ hm'cyc)
  have hv : C.Slide x₁ (C.faceCorner x₁ * (C.faceCorner (C.turn m'))⁻¹) (C.boundaryMate m')
      (C.faceCorner m' * (C.faceCorner (C.turn x₁))⁻¹) := by
    have := (Slide.vertex h21 h12 hxm).reverse.symm
    simpa [boundaryMate_boundaryMate] using this
  have hm'old : S.IsOld m' := by
    refine ⟨hm'mem, hm'mate, ?_⟩
    rw [← hjm', (hrun' j hj).2.1]
    exact RegionKind.noConfusion
  have hrun₀ : ∀ i, (C.turn ^ i) (C.turn m') = (C.turn ^ (i + (j + 1))) T' := fun i => by
    rw [← hTj, ← Perm.mul_apply C.turn, ← pow_succ', hadd]
  have hold : ∀ i ≤ n', i ≠ j → i < n' → S.mem (S.openMate ((C.turn ^ i) T')) = false ∧
      C.mark ((C.turn ^ i) T') = false ∧ C.kind ((C.turn ^ i) T') = .lake := fun i hi hne hlt => by
    refine ⟨?_, hclean' _ hi hne, ?_⟩ <;> rw [(hrun' _ hi).2.2]
    exacts [hbefore' _ hlt, (hrun' _ hi).2.1]
  obtain ⟨pA, hpA⟩ := exists_clearPath (k := n' - (j + 1)) (v := A₀) (u := C.turn m') (S := S)
    (by rw [hrun₀, show n' - (j + 1) + (j + 1) = n' by omega, (hrun' n' le_rfl).2.2, hnA])
    fun i hi => by rw [hrun₀]; exact hold _ (by omega) (by omega) (by omega)
  obtain ⟨pB, hpB⟩ := exists_clearPath (S := S) hTj
    fun i hi => hold i (by omega) (by omega) (by omega)
  exact ⟨m', hm'old, hm'mark, hC m' (hjm' ▸ (hrun' j hj).2.1), hv, ⟨pA, hpA⟩, ⟨pB, hpB⟩⟩

/-- **A mark through the boundary**: a stay that goes round a vertex where two marks of the
boundary of the surface meet an old one has a bypass beside the other copy. -/
theorem isBypass_of_tripod (hC : C.HasSeparateCaps) {a b m x₀ x₁ x₂ : Fin C.size}
    {s₁ s₂ : List (Fin C.size)} {a₀ b₀ a₁ b₁ a₂ b₂ : S.unglue.FacePi}
    (ha : S.IsExit (S.openMate a)) (hb : S.IsExit (S.openMate b)) (hm : S.IsOld m)
    (hsl₀ : S.unglue.Slide (C.glue (S.openMate a)) a₀ x₀ b₀) (hsl₁ : S.unglue.Slide m a₁ x₁ b₁)
    (hsl₂ : S.unglue.Slide b a₂ x₂ b₂) (h₀₁ : S.unglue.Sector x₀ x₁)
    (h₁₂ : S.unglue.Sector x₁ x₂) (h₂₀ : S.unglue.Sector x₂ x₀)
    (hs₁ : hS.retract.hom b₀ * C.faceValue s₁ * hS.retract.hom a₁ =
      C.faceCorner (S.openTurn x₀) * (C.faceCorner x₁)⁻¹)
    (hs₂ : hS.retract.hom b₁ * C.faceValue s₂ * hS.retract.hom a₂ =
      C.faceCorner (C.turn x₁) * (C.faceCorner x₂)⁻¹) :
    S.IsBypass a s₁ m s₂ b := by
  obtain ⟨hx₀iff, -, hshift₀, -⟩ := hS.slide_rim hC hsl₀
  have hx₀ : S.IsExit x₀ := hx₀iff.1 (hS.isExit_glue ha)
  obtain ⟨-, hx₂iff, -, hshift₂⟩ := hS.slide_rim hC hsl₂
  have hx₂ : S.IsExit (S.openMate x₂) := hx₂iff.1 hb
  obtain ⟨holdiff, hslide⟩ := hS.slide_of_isOld hsl₁
  have hx₁ : S.IsOld x₁ := holdiff.1 hm
  have hcyc : ∀ {u v}, S.unglue.Sector u v → S.openTurn.SameCycle u v := by
    rintro u v ⟨-, -, k, -, e, -⟩
    exact ⟨(k : ℕ), by rw [zpow_natCast]; exact e⟩
  have hM : ∀ u ∈ ({x₀, x₁, x₂} : Set (Fin C.size)), ∃ v ∈ ({x₀, x₁, x₂} : Set (Fin C.size)),
      S.unglue.Sector u v := by
    rintro u (rfl | rfl | rfl)
    exacts [⟨x₁, by simp, h₀₁⟩, ⟨x₂, by simp, h₁₂⟩, ⟨x₀, by simp, h₂₀⟩]
  -- the first copy
  have honly : ∀ u, S.openTurn.SameCycle x₀ u → C.mark u = true → u = x₁ := fun u hu hum => by
    obtain ⟨h₁, h₂, h₃⟩ := hS.of_mark hum
    rcases mark_mem_of_sectors hM (Or.inl rfl) hu h₃ with rfl | rfl | rfl
    · rw [hx₀.1] at h₁
      exact Bool.noConfusion h₁
    · rfl
    · rw [hx₂.1] at h₂
      exact Bool.noConfusion h₂
  have hx₁mark : C.mark x₁ = true := hx₁.mark_eq.symm.trans h₁₂.1
  obtain ⟨m', hm'old, hm'mark, hm'kind, hv, ⟨pA, hpA, hvalA⟩, pB, hpB, hvalB⟩ :=
    hS.exists_other_mark hC hx₀ hx₁ hx₁mark hx₂ (hcyc h₀₁) (hcyc h₂₀).symm honly
  set z' := C.glue (S.openMate x₂) with hz'def
  have hz'exit : S.IsExit z' := hS.isExit_glue hx₂
  set A₀ := S.openMate (C.glue x₀) with hA₀
  set T := S.openTurn x₀ with hT
  set T' := S.openTurn z' with hT'
  have hx₀g := hS.isExit_glue hx₀
  -- the values
  obtain ⟨p₀, hp₀, hv₀⟩ := hshift₀ (hS.isExit_glue ha)
  obtain ⟨p₂, hp₂, hv₂⟩ := hshift₂ hb
  rw [C.glue_glue, S.openMate_openMate] at hp₀
  rw [map_inv, inv_inv, S.openMate_openMate] at hv₂
  obtain ⟨hp₂', hp₂v⟩ := hp₂.reverse hC
  obtain ⟨hpA', hpAv⟩ := hpA.reverse hC
  obtain ⟨hpB', hpBv⟩ := hpB.reverse hC
  have hea : C.boundaryMate a = S.openMate (C.glue (S.openMate a)) := by
    have := hS.boundaryMate_exit ha
    rwa [S.openMate_openMate] at this
  have heb : C.boundaryMate b = S.openMate (C.glue (S.openMate b)) := by
    have := hS.boundaryMate_exit hb
    rwa [S.openMate_openMate] at this
  have hka : C.kind a ≠ .glued := by
    rw [← S.openMate_openMate a, hS.kind_openMate_exit ha]
    exact RegionKind.noConfusion
  have hca : C.faceValue [a] * C.faceValue [C.boundaryMate a] = 1 := by
    rw [faceValue_single_boundaryMate hka (S.openMate_openMate a ▸ hS.mark_exit ha),
      mul_inv_cancel]
  rw [← hea] at hv₀
  refine ⟨hS.retract.hom a₁ * (C.faceCorner x₁ * (C.faceCorner (C.turn m'))⁻¹),
    C.faceCorner m' * (C.faceCorner (C.turn x₁))⁻¹ * hS.retract.hom b₁, C.boundaryMate m',
    p₀ ++ C.revPath pA, C.revPath pB ++ C.revPath p₂,
    (hslide hm).trans hv, by rw [mark_boundaryMate]; exact hm'mark, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hm'kind
  · rw [hm'old.boundaryMate_eq, S.openMate_openMate]
    exact hm'old.1
  · exact (hp₀.append hpA').congr_right (Perm.SameCycle.symm ⟨1, by simp [turn_apply]⟩)
  · rw [boundaryMate_boundaryMate, heb]
    exact (hpB'.congr_right
      (Perm.SameCycle.symm ⟨1, by simp [hT', hz'def, S.openTurn_apply]⟩)).append hp₂'
  · rw [faceValue_append, hpAv, hvalA]
    have e : C.faceValue s₁ = (hS.retract.hom b₀)⁻¹ *
        (C.faceCorner T * (C.faceCorner x₁)⁻¹) * (hS.retract.hom a₁)⁻¹ := by
      rw [← hs₁]; group
    have hA₀v : C.faceValue [A₀] = C.faceCorner A₀ * (C.faceCorner T)⁻¹ := by
      have ht : C.turn A₀ = T := by
        rw [turn_apply, hA₀, hS.boundaryMate_exit hx₀g, C.glue_glue, hT, S.openTurn_apply]
      rw [faceValue, walkValue_cons, walkValue_nil, mul_one, crossing, ht]
      rfl
    rw [e, hv₀, hA₀v]
    calc _ = (C.faceValue [a] * C.faceValue [C.boundaryMate a]) * C.faceValue p₀ *
          C.faceCorner A₀ * (C.faceCorner (C.turn m'))⁻¹ := by group
      _ = _ := by rw [hca]; group
  · rw [faceValue_append, hpBv, hvalB, hp₂v]
    have e : C.faceValue s₂ = (hS.retract.hom b₁)⁻¹ *
        (C.faceCorner (C.turn x₁) * (C.faceCorner x₂)⁻¹) * (hS.retract.hom a₂)⁻¹ := by
      rw [← hs₂]; group
    have hback : S.openMate (C.glue z') = x₂ := by
      rw [hz'def, C.glue_glue, S.openMate_openMate]
    rw [e, hv₂, ← hz'def, hS.faceValue_exit hz'exit, hback, hT']
    group

end IsProper

end NormalSurfaces.Knottedness.PatternedComplex.Sheets
