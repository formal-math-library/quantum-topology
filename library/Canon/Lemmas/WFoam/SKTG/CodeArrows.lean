import Canon.Lemmas.WFoam.LoopCode
import Canon.Lemmas.WFoam.SKTG.AlphaRelators
import Canon.Lemmas.WFoam.SKTG.NooseFoam
import Canon.Lemmas.WFoam.StrandMap.FlipSum
import Canon.Lemmas.WFoam.Unique.StrandsPush
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.ChordDiagram.Algebra

/-!
# Chord diagrams on a circle as arrows on a strand

Cut a chord diagram on a circle open on a strand and direct each of its chords in both ways. This
is a homomorphism of algebras from the chord diagrams on a circle modulo 4T to the arrow
diagrams on one strand, and drawing the result on the loop of the noose is `α` of the code on
the loop (Bar-Natan–Dancso II, Theorem 4.27).

## Main results

* `WFoamB.ArrowAlgebra.exists_codeArrows`: the homomorphism.
-/

namespace WFoamB

open SKTG LoopCode ArrowAlgebra

variable {K : Type*} [Field K]

namespace StrandDiagram

theorem flatMap_finRange_one {α : Type*} (ms : List α) :
    (List.finRange 1).flatMap (fun _ => ms) = ms := by
  simp [List.finRange_succ]

theorem place_ofMarks {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) :
    place (ArrowSpace.strands false 1) (fun i : Fin 1 => End.tangle i)
        (ofMarks fun _ : Fin 1 => ms) = lineDiag ms n := by
  obtain ⟨e1, e2⟩ := ofMarks_val (M := fun _ : Fin 1 => ms) (n := n)
    (by rwa [flatMap_finRange_one])
  rw [place, e1, e2]
  have hms : (ms.map markEnd).map (Sum.elim Mark.over Mark.under) = ms := by
    rw [List.map_map]
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id ms)
    exact endMark_markEnd (lt_of_mem_allMarks (h.mem_iff.1 hz)).1
  simp [ArrowSpace.strands, lineDiag, Diagram.setStrands, Diagram.setChords, Diagram.mk,
    Diagram.strands, Diagram.loops, Diagram.ends, Diagram.vertices, Diagram.caps,
    List.finRange_succ, List.range_succ, hms]
  rfl

theorem fillIn_ofMarks {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) :
    (ofMarks fun _ : Fin 1 => ms).fillIn nooseFrame = Diagram.mk 1 [true] 0
      [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, ms, End.leg 0 1)] []
        (List.replicate n ()) := by
  obtain ⟨e1, e2⟩ := ofMarks_val (M := fun _ : Fin 1 => ms) (n := n)
    (by rwa [flatMap_finRange_one])
  have hms : (ms.map markEnd).map endMark = ms := by
    rw [List.map_map]
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id ms)
    exact endMark_markEnd (lt_of_mem_allMarks (h.mem_iff.1 hz)).1
  rw [fillIn, e2, e1]
  simp [nooseFrame, Diagram.reword, Diagram.mk, Diagram.strands, Diagram.loops, Diagram.ends,
    Diagram.vertices, Diagram.caps, Mark.over, hms]
  change (1, [true], 0, [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, ms ++ [], End.leg 0 1)],
    [], List.replicate n ()) = _
  rw [List.append_nil]

end StrandDiagram

/-- Directing the chords of a code on the loop of the noose. -/
theorem toFoam_loopDiag (ms : List Mark) (n : ℕ) :
    IsFoamOf.toFoam (loopDiag ms n) = Diagram.mk 1 [true] 0
      [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, ms, End.leg 0 1)] []
        (List.replicate n ()) :=
  rfl

namespace ArrowSpace

theorem mk_alphaLin_single (d : ChordRel.Diag) :
    mk K true (IsCompatible.alphaLin K (Finsupp.single d 1)) =
      ∑ T ∈ (Finset.range d.1.chords.length).powerset,
        of K true ((IsFoamOf.toFoam d.1).mapMarks (flipMark T)) := by
  rw [IsCompatible.alphaLin, Finsupp.linearCombination_single, one_smul, map_sum]
  rfl

/-- **Directed chords on the loop of the noose** are `α` of the chords. -/
theorem mk_alphaLin_loopDiag {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) :
    mk K true (IsCompatible.alphaLin K
        (Finsupp.single ⟨loopDiag ms n, isChordDiagram_loopDiag h⟩ 1)) =
      fill K true nooseFrame (flipSum K (fun _ : Fin 1 => ms) n) := by
  rw [mk_alphaLin_single, flipSum, map_sum]
  refine Finset.sum_congr (by rw [show (loopDiag ms n).chords = List.replicate n () from rfl,
    List.length_replicate]) fun T _ => ?_
  rw [fill_of K true isFrame_nooseFrame, StrandDiagram.fillIn_ofMarks (map_flipMark_perm h T),
    toFoam_loopDiag]
  rfl

end ArrowSpace

namespace ArrowAlgebra

theorem exists_codeArrows_linearMap :
    ∃ β : ChordDiagram.Space K 1 →ₗ[K] ArrowAlgebra K 1,
      ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
        ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
          β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) =
            flipSum K (fun _ => ms) n := by
  obtain ⟨L, hL⟩ := exists_linearMap_carrier K false
  obtain ⟨Φ, -, hΦ⟩ := ArrowSpace.exists_leftInverse_placeMap_strands K true (n := 1)
  let A : (ChordRel.Diag →₀ K) →ₗ[K] ArrowSpace.Raw K true :=
    (ArrowSpace.mk K true).comp (IsCompatible.alphaLin K)
  have hA : ChordRel K ≤ LinearMap.ker A := fun r hr => LinearMap.mem_ker.2 <| by
    have h := IsCompatible.mk_alphaLin_eq (K := K) (c := r) (c' := 0)
      ((Submodule.Quotient.eq _).2 (by rwa [sub_zero]))
    rwa [map_zero, map_zero] at h
  refine ⟨Φ ∘ₗ (ChordRel K).liftQ A hA ∘ₗ L, fun w h ms n ν hp hν he => ?_⟩
  have hcount : ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
    have := h 0 a ha
    rwa [Fin.sum_univ_one] at this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL,
    ← cls_eq_codeClass K false hp hcount ν hν he]
  change Φ ((ChordRel K).liftQ A hA (ChordRel.cls K (lineDiag ms n))) = _
  rw [show lineDiag ms n = (⟨lineDiag ms n, isChordDiagram_carrier false hp⟩ : ChordRel.Diag).1
      from rfl, ChordRel.cls, ChordRel.chordSum_singleton, Submodule.liftQ_apply]
  change Φ (ArrowSpace.mk K true (IsCompatible.alphaLin K _)) = _
  rw [ArrowSpace.mk_alphaLin_single, map_sum, flipSum]
  refine Finset.sum_congr (by rw [show (lineDiag ms n).chords = List.replicate n () from rfl,
    List.length_replicate]) fun T _ => ?_
  rw [← hΦ (ArrowAlgebra.of K _), ArrowSpace.strandsPlace_of,
    StrandDiagram.place_ofMarks (map_flipMark_perm hp T)]
  rfl

/-- **Codes as arrows on a strand.** A homomorphism sends every code to the sum of its directed
diagrams on a strand. -/
theorem exists_codeArrows :
    ∃ β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1,
      ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
        ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
          β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) =
            flipSum K (fun _ => ms) n := by
  obtain ⟨β, hβ⟩ := exists_codeArrows_linearMap (K := K)
  have h1 : β 1 = 1 :=
    (hβ (fun _ => []) ChordDiagram.isCode_empty [] 0 id (by simp [allMarks])
      (Set.injOn_id _) rfl).trans flipSum_nil
  have hmul : ∀ x y, β (x * y) = β x * β y := by
    intro x y
    have h2 : ∀ D E : ChordDiagram.OnCircles 1,
        β (ChordDiagram.Space.of K D * ChordDiagram.Space.of K E) =
          β (ChordDiagram.Space.of K D) * β (ChordDiagram.Space.of K E) := by
      intro D E
      obtain ⟨u, hu, rfl⟩ := D.exists_mk
      obtain ⟨v, hv, rfl⟩ := E.exists_mk
      have hcount : ∀ {w : Fin 1 → List ℕ}, ChordDiagram.IsCode w →
          ∀ a ∈ w 0, (w 0).count a = 2 := fun {w} h a ha => by
        have := h 0 a ha
        rwa [Fin.sum_univ_one] at this
      set νu := (u 0).dedup.idxOf
      set νv := (v 0).dedup.idxOf
      set p := (u 0).dedup.length
      set q := (v 0).dedup.length
      have hνu : Set.InjOn νu {a | a ∈ u 0} := fun a ha b hb e =>
        (List.idxOf_inj (List.mem_dedup.2 ha)).1 e
      have hνv : Set.InjOn νv {a | a ∈ v 0} := fun a ha b hb e =>
        (List.idxOf_inj (List.mem_dedup.2 ha)).1 e
      have hu' := firstMarks_perm (hcount hu)
      have hv' := firstMarks_perm (hcount hv)
      rw [hβ u hu _ p νu hu' hνu (num_firstMarks _ _), hβ v hv _ q νv hv' hνv (num_firstMarks _ _),
        flipSum_mul (M := fun _ : Fin 1 => firstMarks νu (u 0))
          (M' := fun _ : Fin 1 => firstMarks νv (v 0))
          (by rwa [StrandDiagram.flatMap_finRange_one])
          (by rwa [StrandDiagram.flatMap_finRange_one]),
        show ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk u hu) *
            ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk v hv) =
          ChordDiagram.Space.connectedSum 0
            (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk u hu))
            (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk v hv)) from rfl,
        ChordDiagram.Space.connectedSum_of_mk_eq_of]
      have hw : ChordDiagram.sumWords 0 u v 0 =
          (u 0).map (fun a => 2 * a + 1) ++ (v 0).map (fun a => 2 * a) := by
        simp [ChordDiagram.sumWords, ChordDiagram.spliceWords, ChordDiagram.prependAt]
      refine hβ _ _ _ (p + q)
        (fun b => if b % 2 = 1 then νu (b / 2) else νv (b / 2) + p) ?_ ?_ ?_
      · refine (hu'.append (hv'.map _)).trans (List.Perm.of_eq ?_)
        simp only [allMarks]
        rw [List.range_add, List.flatMap_append, List.map_flatMap, List.flatMap_map]
        simp [Mark.over, Mark.under, Nat.add_comm]
        rfl
      · have hlt : ∀ a ∈ u 0, νu a < p := fun a ha =>
          List.idxOf_lt_length_of_mem (List.mem_dedup.2 ha)
        intro a ha b hb e
        simp only [Set.mem_ofPred_eq, hw, List.mem_append, List.mem_map] at ha hb
        rcases ha with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hb with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
        all_goals
          simp only [Nat.mul_add_mod_self_left, Nat.mul_mod_right, Nat.one_mod, zero_ne_one,
            if_true, if_false, Nat.mul_add_div two_pos, Nat.mul_div_cancel_left _ two_pos,
            show 1 / 2 = 0 from rfl, Nat.add_zero] at e
        · rw [hνu ha hb e]
        · have := hlt a ha
          omega
        · have := hlt b hb
          omega
        · rw [hνv ha hb (by omega)]
      · rw [hw, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · rw [num_firstMarks]
          refine List.map_congr_left fun a _ => ?_
          simp [Nat.mul_add_div two_pos]
        · have e : num ∘ Mark.map (fun c => c + p) =
              fun z => if z = Mark.wen then 0 else num z + p :=
            funext fun z => by rcases z with (c | c) | ⟨⟩ <;> rfl
          rw [e]
          refine (List.map_congr_left (g := fun z => num z + p) fun z hz => ?_).trans ?_
          · rw [if_neg (lt_of_mem_allMarks (hv'.mem_iff.1 hz)).1]
          · rw [show (fun z => num z + p) = (· + p) ∘ num from rfl, ← List.map_map, num_firstMarks,
              List.map_map]
            refine List.map_congr_left fun a _ => ?_
            simp
    have h3 : ∀ E : ChordDiagram.OnCircles 1,
        β ∘ₗ LinearMap.mulRight K (ChordDiagram.Space.of K E) =
          LinearMap.mulRight K (β (ChordDiagram.Space.of K E)) ∘ₗ β := fun E =>
      ChordDiagram.Space.hom_ext fun D => h2 D E
    have h4 : β ∘ₗ LinearMap.mulLeft K x = LinearMap.mulLeft K (β x) ∘ₗ β :=
      ChordDiagram.Space.hom_ext fun E => LinearMap.congr_fun (h3 E) x
    exact LinearMap.congr_fun h4 y
  exact ⟨AlgHom.ofLinearMap β h1 hmul, hβ⟩

/-- The codes of order `d` go to degree `d`. -/
theorem codeArrows_mem_degreePart {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    (d : ℕ) {x : ChordDiagram.Space K 1} (hx : x ∈ ChordDiagram.Space.degree K 1 d) :
    β x ∈ degreePart K 1 d := by
  refine (Submodule.span_le (p := (degreePart K 1 d).comap β.toLinearMap)).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hcount : ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
    have := hw 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hp := firstMarks_perm hcount
  simp only [Submodule.mem_comap, SetLike.mem_coe, AlgHom.toLinearMap_apply]
  rw [hβ w hw _ _ _ hp (fun a ha b hb e => (List.idxOf_inj (List.mem_dedup.2 ha)).1 e)
    (num_firstMarks _ _)]
  have hd : (w 0).dedup.length = d := by
    rw [← show (ChordDiagram.OnCircles.mk w hw).order = d from hD, ChordDiagram.OnCircles.order_mk,
      Fin.sum_univ_one, LoopCode.length_eq hcount, Nat.mul_div_cancel_left _ two_pos]
  rw [← hd]
  exact flipSum_mem_degreePart (by rwa [StrandDiagram.flatMap_finRange_one])

/-- **A code on the loop of the noose.** -/
theorem mk_alphaLin_codeDiagram {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    {w : Fin 1 → List ℕ} (hw : ChordDiagram.IsCode w) {c : ChordRel.Diag →₀ K}
    (hc : ChordSpace.mk K c = ChordSpace.of K (IsNooseValue.codeDiagram (w 0))) :
    ArrowSpace.mk K true (IsCompatible.alphaLin K c) = ArrowSpace.fill K true SKTG.nooseFrame
      (β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w hw))) := by
  have hcount : ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
    have := hw 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hp := firstMarks_perm hcount
  rw [hβ w hw _ _ _ hp (fun a ha b hb e => (List.idxOf_inj (List.mem_dedup.2 ha)).1 e)
    (num_firstMarks _ _), ← ArrowSpace.mk_alphaLin_loopDiag hp]
  refine IsCompatible.mk_alphaLin_eq (hc.trans ?_)
  unfold ChordSpace.of
  exact congrArg _ (ChordRel.chordSum_singleton ⟨_, isChordDiagram_loopDiag hp⟩)

end ArrowAlgebra

end WFoamB
