/-
The shadow on a surface of a disc in the complex cut along it.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Anchor
import Canon.Lemmas.LowDimensionalTopology.Tower.DiscTracks
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopTracks
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses

/-!
# The shadow of a compressing disc

Let a disc in the complex cut along a surface meet no old lake, with all its points on cuts on one
side. Its rim runs on that side of the surface from a point `p₀`. Every point of the disc gets a
track from the vertex of `p₀` so that steps along the disc go to `p₀` within boundedly many moves,
the anchor of every point is joined to `p₀` in the split graph along the track, and at a point on
a cut this is done along the surface: a disc has one boundary circle.

## Main definitions

* `PatternedComplex.Pattern.cutDart`: the dart of a point of the cut complex.
* `PatternedComplex.Pattern.IsShadow`: the tracks with their shortcuts.

## Main results

* `PatternedComplex.Pattern.exists_shadow`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {D : (C.cut P).Pattern}

/-- The dart of the cut complex that carries a point. -/
noncomputable def cutDart {count : Fin (C.cut P).size → ℕ} (q : Point count) : P.CutDart :=
  (cutEquiv P).symm q.1

/-- The number of the dart of a point. -/
theorem cutEquiv_cutDart {count : Fin (C.cut P).size → ℕ} (q : Point count) :
    cutEquiv P (cutDart q) = q.1 :=
  (cutEquiv P).apply_symm_apply q.1

/-- The dart of a flipped point. -/
theorem cutDart_flipPoint (q : Point D.count) :
    cutDart (D.flipPoint q) = P.cutFlip (cutDart q) := by
  rw [cutDart, fst_flipPoint, ← cutEquiv_cutDart q, cut_flip, Equiv.symm_apply_apply]

/-- The dart of a glued point. -/
theorem cutDart_gluePoint (q : Point D.count) :
    cutDart (D.gluePoint q) = P.cutGlue (cutDart q) := by
  rw [cutDart, fst_gluePoint, ← cutEquiv_cutDart q, cut_glue, Equiv.symm_apply_apply]

/-- The ends of an arc lie on the rim of one region. -/
theorem sameRegion_cutDart_arc (q : Point D.count) :
    (C.cut P).SameRegion (cutEquiv P (cutDart q)) (cutEquiv P (cutDart (D.arc q))) := by
  rw [cutEquiv_cutDart, cutEquiv_cutDart]
  exact D.sameRegion_arc q

/-- The points of a new lake are on one curve. -/
theorem sameCurve_of_sameRegion_beside {p p' : Point P.count}
    (h : (C.cut P).SameRegion (cutEquiv P (.beside p)) (cutEquiv P (.beside p'))) :
    P.SameCurve p p' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow, iterate_cut_next] at hn
  replace hn := (cutEquiv P).injective hn
  clear h
  induction n generalizing p with
  | zero =>
    obtain rfl : p = p' := by simpa using hn
    exact SameCurve.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    exact ((P.sameCurve_flipPoint p).trans (P.sameCurve_arc _)).trans
      (ih (p := P.arc (P.flipPoint p)) hn)

/-- The tracks `τ` and the point `p₀` shadow the disc `D` on the side `b` of the surface. -/
structure IsShadow (B : ℕ) (s : Point P.count → Bool) (b : Bool) (p₀ : Point P.count)
    (τ : Point D.count → List C.Vertex) : Prop where
  /-- Every point has a track from the start of the rim. -/
  track : ∀ q, IsTrack C.CellFill B (τ q) (pointVertex p₀) (C.vertexOf (P.origin (cutDart q)))
  /-- A step along the disc goes back to the start. -/
  loop : ∀ q q', D.SurfaceStep q q' →
    MovesWithin C.CellFill B (τ q ++ (τ q').reverse) [pointVertex p₀]
  /-- The anchor of a point is reached along its track. -/
  anchor : ∀ q, IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B
    (τ q ++ [P.nodeVertex (anchor s (cutDart q))]) (.inl (p₀, b)) (anchor s (cutDart q))
  /-- A point on a cut is reached along the surface. -/
  rim : ∀ q p, cutDart q = .along p ∨ cutDart q = .beside p →
    IsShortcut C.CellFill P.SurfaceStep pointVertex B (τ q ++ [pointVertex p]) p₀ p

variable {s : Point P.count → Bool}

/-- **A disc on one side has a shadow.** -/
theorem exists_shadow (hs : P.IsCoorientation s) (hD : D.IsDisc)
    (hlake : ∀ q : Point D.count, (C.cut P).kind q.1 ≠ .glued →
      ∃ p, q.1 = cutEquiv P (.beside p))
    {b : Bool} (hside : ∀ q : Point D.count, ∀ p, q.1 = cutEquiv P (.beside p) → (!s p) = b) :
    ∃ p₀ τ, IsShadow
      ((8 * (Fintype.card (Point D.count) + Fintype.card P.CutDart +
        Fintype.card (Point P.count) + 1) + 8) ^ (2 * Fintype.card (Point D.count) + 5))
      s b p₀ (τ : Point D.count → List C.Vertex) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Point D.count) = n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card P.CutDart = M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Point P.count) = N := ⟨_, rfl⟩
  rw [hn, hM, hN]
  obtain ⟨hconn, hχ, x₀, hx₀⟩ := hD
  obtain ⟨px, hpx⟩ := hlake x₀ (by rw [hx₀]; decide)
  have hox₀ : cutDart x₀ = .beside px := by rw [cutDart, hpx, Equiv.symm_apply_apply]
  have hfix₀ : D.gluePoint x₀ = x₀ := D.gluePoint_eq_self (by rw [hx₀]; decide)
  -- one vertex for each point of the disc
  let O := circleSetoid D.flipPoint D.gluePoint
  let π : Point D.count → C.Vertex := fun q =>
    C.vertexOf (P.origin (cutDart (Quotient.mk O q).out))
  have hO : ∀ {q q'}, O q q' → edgeEnds (cutDart q') = edgeEnds (cutDart q) ∧
      chordEnds (cutDart q') = chordEnds (cutDart q) := fun {q q'} h => by
    have := circleSetoid_le (r := Setoid.ker fun x : Point D.count =>
      (edgeEnds (cutDart x), chordEnds (cutDart x))) (fun x => ?_) (fun x => ?_) h
    · exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
    · show (edgeEnds _, chordEnds _) = (edgeEnds _, chordEnds _)
      rw [cutDart_flipPoint, edgeEnds_cutFlip, chordEnds_cutFlip]
    · show (edgeEnds _, chordEnds _) = (edgeEnds _, chordEnds _)
      rw [cutDart_gluePoint, edgeEnds_cutGlue, chordEnds_cutGlue]
  have hπ : ∀ {q q'}, O q q' → π q' = π q := fun h => by
    show C.vertexOf _ = C.vertexOf _
    rw [Quotient.sound h]
  have hπmem : ∀ q, π q ∈ edgeEnds (cutDart q) := fun q => by
    have h : O q (Quotient.mk O q).out :=
      Setoid.symm' _ (Quotient.exact (Quotient.out_eq (Quotient.mk O q)))
    rw [← (hO h).1]
    exact vertexOf_origin_mem_edgeEnds _
  let S : Point D.count → Set C.Vertex := fun q => C.cellVertices (P.origin (cutDart q))
  have hends : ∀ q, edgeEnds (cutDart q) ⊆ S q := fun q => edgeEnds_subset _
  have hS : ∀ q, ∀ a ∈ S q, ∀ b ∈ S q, ∀ c ∈ S q, C.CellFill a b c := fun q =>
    cellFill_of_mem _
  have hSeq : ∀ {q q'}, (C.cut P).cellSetoid q.1 q'.1 → S q' = S q := fun {q q'} h => by
    refine cellVertices_eq (SameCutCell.cellSetoid_origin ?_)
    rwa [SameCutCell, cutEquiv_cutDart, cutEquiv_cutDart]
  have hSpoly : ∀ {q q'}, circleSetoid D.arc D.flipPoint q q' → S q' = S q := fun {q q'} h => by
    have := circleSetoid_le (r := Setoid.ker S) (fun x => ?_) (fun x => ?_) h
    · exact this.symm
    · exact (hSeq (cellSetoid_of_sameRegion (D.sameRegion_arc x))).symm
    · exact (hSeq (D.fst_flipPoint x ▸ circleSetoid_right _ _ _)).symm
  have hc : FlagSurface.IsConnected D.arc D.flipPoint D.gluePoint := fun q q' => by
    induction hconn q q' with
    | rel a c e =>
      rcases e with rfl | rfl | rfl
      exacts [FlagSurface.flagSetoid_apply₀ _ _ _ _, FlagSurface.flagSetoid_apply₁ _ _ _ _,
        FlagSurface.flagSetoid_apply₂ _ _ _ _]
    | refl a => exact Setoid.refl' _ _
    | symm a c _ ih => exact Setoid.symm' _ ih
    | trans a c d _ _ ih ih' => exact Setoid.trans' _ ih ih'
  obtain ⟨τd, hτd, hτinv, hτloop⟩ := exists_tracks_of_disc (F := C.CellFill) (π := π)
    D.isBorderedSurface hc hχ ⟨x₀, hfix₀⟩
    (fun x => hπ (circleSetoid_left _ _ x)) (fun x => hπ (circleSetoid_right _ _ x))
    (fun _ _ _ h => h.symm)
    (fun x a c d ha hc' hd => hS x _ (hSpoly ha ▸ hends a (hπmem a)) _
      (hSpoly hc' ▸ hends c (hπmem c)) _ (hSpoly hd ▸ hends d (hπmem d))) x₀
  set c := π x₀
  have hτO : ∀ {q q'}, O q q' → τd q' = τd q := fun h =>
    (circleSetoid_le (r := Setoid.ker τd) (fun x => (hτinv x).1.symm) (fun x => (hτinv x).2.symm)
      h).symm
  rw [hn] at hτd hτloop
  obtain ⟨L, hL⟩ : ∃ L, (8 * n + 8) ^ (2 * n + 1) + 2 * n = L := ⟨_, rfl⟩
  have hcirc : ∀ {q q'}, O q q' → MovesWithin C.CellFill L (τd q ++ (τd q').reverse) [c] :=
    fun {q q'} h => by
      rw [hτO h]
      exact (hτd q).moves_append_reverse.mono (by omega)
  have hsteploop : ∀ {q q'}, D.SurfaceStep q q' →
      MovesWithin C.CellFill L (τd q ++ (τd q').reverse) [c] := fun {q q'} h => by
    rcases h with rfl | rfl | rfl
    exacts [(hτloop q).mono (by omega), hcirc (circleSetoid_left _ _ q),
      hcirc (circleSetoid_right _ _ q)]
  -- what a step along the disc sees lies in one cell
  let z : Point D.count → C.Vertex := fun q => P.nodeVertex (anchor s (cutDart q))
  let w : Point D.count → C.Vertex := fun q => C.vertexOf (P.origin (cutDart q))
  have hown : ∀ q, π q ∈ edgeEnds (cutDart q) ∧ z q ∈ edgeEnds (cutDart q) ∧
      w q ∈ edgeEnds (cutDart q) := fun q =>
    ⟨hπmem q, nodeVertex_anchor_mem_edgeEnds _, vertexOf_origin_mem_edgeEnds _⟩
  have hcommon : ∀ {q q'}, (q' = D.arc q ∨ O q q') →
      π q' ∈ S q ∧ z q' ∈ S q ∧ w q' ∈ S q := fun {q q'} h => by
    obtain ⟨h₁, h₂, h₃⟩ := hown q'
    rcases h with rfl | h
    · have e := hSpoly (circleSetoid_left D.arc D.flipPoint q)
      exact ⟨e ▸ hends _ h₁, e ▸ hends _ h₂, e ▸ hends _ h₃⟩
    · rw [(hO h).1] at h₁ h₂ h₃
      exact ⟨hends _ h₁, hends _ h₂, hends _ h₃⟩
  have hcommon' : ∀ {q q'}, D.SurfaceStep q q' → π q' ∈ S q ∧ z q' ∈ S q ∧ w q' ∈ S q := by
    rintro q q' (h | rfl | rfl)
    exacts [hcommon (Or.inl h), hcommon (Or.inr (circleSetoid_left _ _ q)),
      hcommon (Or.inr (circleSetoid_right _ _ q))]
  have hmine : ∀ q, π q ∈ S q ∧ z q ∈ S q ∧ w q ∈ S q := fun q =>
    hcommon (Or.inr (Setoid.refl' _ _))
  -- the tracks
  set p₀ := P.arc px with hp₀
  set a := pointVertex p₀ with ha
  have hzx₀ : z x₀ = a := by simp only [z, hox₀, anchor]; rfl
  have hac : IsTrack C.CellFill 2 [a, c] a c := ⟨rfl, rfl, List.isChain_pair.2
    ⟨hS x₀ _ (hzx₀ ▸ (hmine x₀).2.1) _ (hmine x₀).1 _ (hzx₀ ▸ (hmine x₀).2.1),
      hS x₀ _ (hmine x₀).1 _ (hzx₀ ▸ (hmine x₀).2.1) _ (hmine x₀).1⟩, le_rfl⟩
  have hpre : IsTrack C.CellFill (2 + n) ([a, c] ++ (τd x₀).reverse) a c :=
    hac.append (hτd x₀).reverse (cellFill_self c)
  let body : Point D.count → List C.Vertex := fun q => [a, c] ++ (τd x₀).reverse ++ τd q
  have hbody : ∀ q, IsTrack C.CellFill (2 + n + n) (body q) a (π q) := fun q =>
    hpre.append (hτd q) (cellFill_self c)
  let τ : Point D.count → List C.Vertex := fun q => body q ++ [π q, w q]
  have htrack : ∀ q, IsTrack C.CellFill (2 + n + n + 2) (τ q) a (w q) := fun q =>
    (hbody q).append ⟨rfl, rfl, List.isChain_pair.2
      ⟨hS q _ (hmine q).1 _ (hmine q).2.2 _ (hmine q).1,
        hS q _ (hmine q).2.2 _ (hmine q).1 _ (hmine q).2.2⟩, le_rfl⟩ (cellFill_self _)
  have hloop : ∀ q q', D.SurfaceStep q q' →
      MovesWithin C.CellFill (L + 2 * n + 13) (τ q ++ (τ q').reverse) [a] := fun q q' h => by
    obtain ⟨m₁, -, m₃⟩ := hcommon' h
    have e₁ : MovesWithin C.CellFill 6 [π q, w q, w q', π q'] [π q, π q'] :=
      MovesWithin.of_filled_pair (l := [π q, w q, w q', π q']) (l' := [π q, π q']) (hS q)
        (by simp [hmine q, m₁, m₃]) (by simp [hmine q, m₁]) rfl rfl rfl rfl
    have e₂ : MovesWithin C.CellFill 2 (τd q ++ [π q, π q'] ++ (τd q').reverse)
        (τd q ++ (τd q').reverse) := by
      have f₁ := (MovesWithin.repeat_join (F := C.CellFill) (hτd q).last
        (π q' :: (τd q').reverse)).symm
      have f₂ := ((MovesWithin.repeat_last (F := C.CellFill) (hτd q').last).reverse
        (fun _ _ _ h => h.symm)).symm.append_left (τd q)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at f₂
      simpa using f₁.trans f₂
    have e₃ := (((e₁.congr (τd q) (τd q').reverse).trans e₂).trans (hsteploop h)).congr
      ([a, c] ++ (τd x₀).reverse) ([a, c] ++ (τd x₀).reverse).reverse
    have e₄ := ((MovesWithin.repeat_join (F := C.CellFill) hpre.last
      ([a, c] ++ (τd x₀).reverse).reverse).symm).trans hpre.moves_append_reverse
    refine (MovesWithin.trans (m := 6 + 2 + L) (n := 1 + 2 * (2 + n)) ?_ e₄).mono (by omega)
    simpa [τ, body, List.append_assoc] using e₃
  -- the anchors
  obtain ⟨K, hK⟩ : ∃ K, 3 * M + N + 12 = K := ⟨_, rfl⟩
  have hstep : ∀ p q, D.SurfaceStep p q → IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex K
      [z p, π p, π q, z q] (anchor s (cutDart p)) (anchor s (cutDart q)) := fun p q h => by
    obtain ⟨m₁, m₂, -⟩ := hcommon' h
    have e : MovesWithin C.CellFill 6 [z p, z q] [z p, π p, π q, z q] :=
      MovesWithin.of_filled_pair (l := [z p, z q]) (l' := [z p, π p, π q, z q]) (hS p)
        (by simp [hmine p, m₂]) (by simp [hmine p, m₁, m₂])
        rfl rfl rfl rfl
    rcases h with rfl | rfl | rfl
    · exact ((isShortcut_anchor_of_sameRegion hs (sameRegion_cutDart_arc p)).moves e).mono
        (by omega)
    · simp only [z, cutDart_flipPoint] at e ⊢
      exact ((isShortcut_anchor_cutFlip hs (cutDart p)).moves e).mono (by omega)
    · simp only [z, cutDart_gluePoint] at e ⊢
      exact ((isShortcut_anchor_cutGlue hs (cutDart p)).moves e).mono (by omega)
  obtain ⟨T, hT⟩ : ∃ T, (10 * (K + L + n + 4) + 10) * (n + 1) = T := ⟨_, rfl⟩
  have hanchor : ∀ q, IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex (T + 6)
      (τ q ++ [z q]) (.inl (p₀, b)) (anchor s (cutDart q)) := fun q => by
    obtain ⟨l, hl₀, hl₁, hl, hlen⟩ := exists_chain_length_le_card (R := D.SurfaceStep)
      (fun _ _ e => e.symm) (hconn x₀ q)
    have h := (IsShortcut.of_tracks (r := fun q => anchor s (cutDart q)) hτd
      (fun _ _ => hsteploop) (fun q => ⟨hS q _ (hmine q).2.1 _ (hmine q).1 _ (hmine q).2.1,
        hS q _ (hmine q).1 _ (hmine q).2.1 _ (hmine q).1⟩) hstep hl hl₀ hl₁).mono
      (hT ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right (hn ▸ hlen) 1))
    have e : MovesWithin C.CellFill 5 ([π q, z q]) [π q, w q, z q] :=
      MovesWithin.of_filled_pair (l := [π q, z q]) (l' := [π q, w q, z q]) (hS q)
        (by simp [hmine q]) (by simp [hmine q]) rfl rfl rfl rfl
    have hz : anchor s (cutDart x₀) = .inl (p₀, b) := by
      rw [hox₀, ← hside x₀ px hpx]
      rfl
    rw [hz] at h
    refine (h.moves (w' := τ q ++ [z q]) (B' := 5) ?_).mono (by omega)
    show MovesWithin C.CellFill 5 ([a, π x₀] ++ (τd x₀).reverse ++ τd q ++ [π q, z q]) _
    simpa [τ, body, List.append_assoc] using e.congr (body q) []
  -- the rim
  have hboundary : ∀ q : Point D.count, D.gluePoint q = q → ∃ p, cutDart q = .beside p := by
    intro q hq
    obtain ⟨p, hp⟩ := hlake q fun hk => (C.cut P).glue_ne_iff q.1 |>.2 hk
      ((D.fst_gluePoint q).symm.trans (congrArg Sigma.fst hq))
    exact ⟨p, by rw [cutDart, hp, Equiv.symm_apply_apply]⟩
  let rb : Point D.count → Point P.count := fun q =>
    match cutDart q with
    | .beside p => P.arc p
    | _ => p₀
  have hrb : ∀ {q p}, cutDart q = .beside p → rb q = P.arc p ∧ z q = pointVertex (rb q) :=
    fun {q p} h => by
      have : rb q = P.arc p := by simp only [rb, h]
      refine ⟨this, ?_⟩
      rw [this]
      simp only [z, h, anchor]
      rfl
  let R : Point D.count → Point D.count → Prop := fun q q' =>
    D.gluePoint q = q ∧ D.gluePoint q' = q' ∧ (q' = D.arc q ∨ O q q')
  have hR : ∀ q q', R q q' → R q' q := fun q q' ⟨h₁, h₂, h₃⟩ =>
    ⟨h₂, h₁, h₃.imp (fun e => by rw [e, D.arc_arc]) (Setoid.symm' _)⟩
  have hrimstep : ∀ q q', R q q' → IsShortcut C.CellFill P.SurfaceStep pointVertex K
      [pointVertex (rb q), π q, π q', pointVertex (rb q')] (rb q) (rb q') := by
    intro q q' hqq
    obtain ⟨hq, hq', h⟩ := hqq
    obtain ⟨p, hp⟩ := hboundary q hq
    obtain ⟨p', hp'⟩ := hboundary q' hq'
    obtain ⟨m₁, m₂, -⟩ := hcommon h
    have hcurve : IsShortcut C.CellFill P.SurfaceStep pointVertex (N + 2)
        [pointVertex (rb q), pointVertex (rb q')] (rb q) (rb q') := by
      rw [(hrb hp).1, (hrb hp').1, ← hN]
      rcases h with rfl | h
      · have := sameRegion_cutDart_arc q
        rw [hp, hp'] at this
        exact isShortcut_of_sameCurve (((P.sameCurve_arc p).symm.trans
          (sameCurve_of_sameRegion_beside this)).trans (P.sameCurve_arc p')) (Or.inl rfl)
          (Or.inl rfl)
      · have hmem : p' ∈ chordEnds (cutDart q') := by rw [hp']; exact Or.inl rfl
        rw [(hO h).2, hp] at hmem
        rcases hmem with rfl | rfl
        · exact isShortcut_of_sameCurve (SameCurve.refl _) (Or.inl rfl) (Or.inl rfl)
        · exact isShortcut_of_sameCurve (q := p) (P.sameCurve_arc p).symm (Or.inl rfl)
            (Or.inr (by rw [P.arc_gluePoint, P.arc_arc]))
    rw [← (hrb hp).2, ← (hrb hp').2] at hcurve ⊢
    exact (hcurve.moves (MovesWithin.of_filled_pair (hS q) (by simp [hmine q, m₂])
      (by simp [hmine q, m₁, m₂]) rfl rfl rfl rfl)).mono (by simp; omega)
  have hrim : ∀ q p, cutDart q = .along p ∨ cutDart q = .beside p →
      IsShortcut C.CellFill P.SurfaceStep pointVertex (T + 20) (τ q ++ [pointVertex p]) p₀ p := by
    intro q p hqp
    obtain ⟨ψ, hψ, hψp⟩ : ∃ ψ, O q ψ ∧ cutDart ψ = .beside p := by
      rcases hqp with h | h
      · exact ⟨_, circleSetoid_left _ _ q, by rw [cutDart_flipPoint, h]; rfl⟩
      · exact ⟨q, Setoid.refl' _ _, h⟩
    have hψfix : D.gluePoint ψ = ψ := D.gluePoint_eq_self (by
      rw [← cutEquiv_cutDart ψ, hψp, cut_kind]
      simp [cutKind])
    obtain ⟨l, hl₀, hl₁, hl, hlen⟩ := exists_chain_length_le_card hR
      (D.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one hc hχ hfix₀ hψfix)
    have hall : ∀ {l : List (Point D.count)}, l.IsChain R → ∀ x, l.head? = some x →
        D.gluePoint x = x → ∀ y ∈ l, D.gluePoint y = y := by
      intro l
      induction l with
      | nil => simp
      | cons u l ih =>
        intro hl x hx hfix y hy
        obtain rfl : u = x := by simpa using hx
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hfix
        cases l with
        | nil => simp at hy
        | cons u' l =>
          obtain ⟨huu, hl'⟩ := List.isChain_cons_cons.1 hl
          exact ih hl' u' rfl huu.2.1 y hy
    lift l to List {x : Point D.count // D.gluePoint x = x} using hall hl x₀ hl₀ hfix₀
    rw [List.isChain_map] at hl
    rw [List.length_map, hn] at hlen
    rw [List.head?_map, Option.map_eq_some_iff] at hl₀
    rw [List.getLast?_map, Option.map_eq_some_iff] at hl₁
    obtain ⟨x', hl₀, hx'⟩ := hl₀
    obtain ⟨ψ', hl₁, hψ'⟩ := hl₁
    have h := (IsShortcut.of_tracks
      (r := fun x : {x : Point D.count // D.gluePoint x = x} => rb x.1)
      (π' := fun x => π x.1) (τ := fun x => τd x.1) (F := C.CellFill) (B := K)
      (fun x => hτd x.1)
      (fun x y e => by
        rcases e.2.2 with e | e
        exacts [hsteploop (Or.inl e), hcirc e])
      (fun x => by
        obtain ⟨p, hp⟩ := hboundary x.1 x.2
        simp only [← (hrb hp).2]
        exact ⟨hS x.1 _ (hmine _).2.1 _ (hmine _).1 _ (hmine _).2.1,
          hS x.1 _ (hmine _).1 _ (hmine _).2.1 _ (hmine _).1⟩)
      (fun x y e => hrimstep x.1 y.1 e) hl hl₀ hl₁).mono
      (hT ▸ Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen 1))
    simp only [hx', hψ', (hrb hox₀).1, (hrb hψp).1] at h
    have hend : IsShortcut C.CellFill P.SurfaceStep pointVertex 2
        [pointVertex (P.arc p), pointVertex p] (P.arc p) p :=
      ⟨[P.arc p, p], rfl, rfl, List.isChain_pair.2 (Or.inl (P.arc_arc p).symm), le_rfl, .refl _ _⟩
    have hmem : pointVertex (P.arc p) ∈ S q ∧ pointVertex p ∈ S q := by
      constructor <;> refine hends q ?_ <;>
        rcases hqp with e | e <;> simp [e, edgeEnds, pointVertex]
    have e : MovesWithin C.CellFill 7
        [π q, pointVertex (P.arc p), pointVertex (P.arc p), pointVertex p]
        [π q, w q, pointVertex p] :=
      MovesWithin.of_filled_pair (l := [π q, _, _, _]) (l' := [π q, w q, pointVertex p]) (hS q)
        (by simp [hmine q, hmem]) (by simp [hmine q, hmem]) rfl rfl rfl rfl
    refine ((h.trans hend).moves (w' := τ q ++ [pointVertex p]) (B' := 7) ?_).mono (by omega)
    rw [hτO hψ, hπ hψ]
    show MovesWithin C.CellFill 7 ([a, π x₀] ++ (τd x₀).reverse ++ τd q ++
      [π q, pointVertex (P.arc p)] ++ [pointVertex (P.arc p), pointVertex p]) _
    simpa [τ, body, List.append_assoc] using e.congr (body q) []
  -- the bound
  obtain ⟨A, hA⟩ : ∃ A, 8 * (n + M + N + 1) + 8 = A := ⟨_, rfl⟩
  have h₁ : (8 * n + 8) ^ (2 * n + 1) ≤ A ^ (2 * n + 1) := Nat.pow_le_pow_left (by omega) _
  have h₂ : A ≤ A ^ (2 * n + 1) := Nat.le_self_pow (by omega) _
  have hA₁ : K + L + n + 4 ≤ 2 * A ^ (2 * n + 1) := by omega
  have hA₂ : T ≤ 3 * A ^ (2 * n + 1) * (A * A) := by
    have e : (10 * (K + L + n + 4) + 10) * (n + 1) ≤ (30 * A ^ (2 * n + 1)) * A :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [← hT]
    refine e.trans ?_
    rw [show 3 * A ^ (2 * n + 1) * (A * A) = (3 * A) * A ^ (2 * n + 1) * A by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hA₃ : T + 20 + L + 2 * n + 13 ≤ A ^ (2 * n + 5) := by
    have e : A ^ (2 * n + 5) = A ^ (2 * n + 1) * (A * A) * (A * A) := by ring
    have h16 : 256 ≤ A * A := Nat.mul_le_mul (show 16 ≤ A by omega) (show 16 ≤ A by omega)
    rw [e]
    have := Nat.mul_le_mul_left (A ^ (2 * n + 1) * (A * A)) h16
    have := Nat.mul_le_mul_left (A ^ (2 * n + 1)) h16
    nlinarith
  rw [hA]
  exact ⟨p₀, τ, fun q => (htrack q).mono (by omega), fun q q' h => (hloop q q' h).mono (by omega),
    fun q => (hanchor q).mono (by omega), fun q p h => (hrim q p h).mono (by omega)⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
