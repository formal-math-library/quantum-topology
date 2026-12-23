import Canon.Lemmas.Surface.DartPattern.Ear

/-!
# Making an edge a sink or a source by flips

An interior dart `y` of a dart pattern is in *sink position* when the next dart after `y` and
the next dart after its twin are boundary darts, and in *source position* when the darts before
`y` and before its twin are boundary darts.  Starting from a dart that is not a loop and that has
a boundary dart after it (or before it) in its triangle, flips of other edges bring it to sink
(or source) position.  The flips are found by clearing a vertex of the pattern cut along the
edge; they do not touch the triangle of the dart, and they keep the cut along the third side of
that triangle safe.
-/

namespace Surface

namespace DartPattern

variable {D : Type*} [DecidableEq D] {P P' : DartPattern D}

/-- One flip at an interior dart. -/
def FlipStep (P P' : DartPattern D) : Prop := ∃ x, P.tw x ≠ x ∧ P' = P.flip x

/-- Finitely many flips at interior darts. -/
def Flips : DartPattern D → DartPattern D → Prop := Relation.ReflTransGen FlipStep

/-- No flip. -/
theorem Flips.refl (P : DartPattern D) : Flips P P := Relation.ReflTransGen.refl

/-- Flips can be composed. -/
theorem Flips.trans {P'' : DartPattern D} (h : Flips P P') (h' : Flips P' P'') : Flips P P'' :=
  Relation.ReflTransGen.trans h h'

/-- A flip followed by flips. -/
theorem Flips.head {x : D} (hx : P.tw x ≠ x) (h : Flips (P.flip x) P') : Flips P P' :=
  Relation.ReflTransGen.head ⟨x, hx, rfl⟩ h

/-- A single flip. -/
theorem Flips.single {x : D} (hx : P.tw x ≠ x) : Flips P (P.flip x) :=
  Flips.head hx (Flips.refl _)

/-- Flips do not change the gluing. -/
theorem Flips.tw_eq (h : Flips P P') : P'.tw = P.tw := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨x, _, rfl⟩ := h
    exact ih

/-- Flips at interior darts create no interior vertex. -/
theorem Flips.noPuncture (h : Flips P P') (hP : P.NoPuncture) : P'.NoPuncture := by
  induction h with
  | refl => exact hP
  | tail h1 h ih =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ih.flip hx

/-- Flips keep the components. -/
theorem Flips.conn_iff (h : Flips P P') (hP : P.NoPuncture) {d e : D} :
    P'.Conn d e ↔ P.Conn d e := by
  induction h with
  | refl => exact Iff.rfl
  | tail h1 h ih =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ((Flips.noPuncture h1 hP).conn_flip hx).trans ih

/-- Flips keep two boundary darts in every component. -/
theorem Flips.twoBdry (h : Flips P P') (hP : P.NoPuncture) (h2 : P.TwoBdry) : P'.TwoBdry := by
  induction h with
  | refl => exact h2
  | tail h1 h ih =>
    obtain ⟨x, hx, rfl⟩ := h
    exact (Flips.noPuncture h1 hP).twoBdry_flip hx ih

/-- The fan of a corner in the cut pattern is an initial part of its fan in the pattern: the
lengths add up. -/
theorem NoPuncture.dist_eq_of_reach_cut (hP : P.NoPuncture) {x : D} {n : ℕ} {e b : D}
    (h : (P.cut x).Reach n e b) : P.dist e = P.dist b + n := by
  induction h with
  | base _ => rfl
  | @step n d b hd _ ih =>
    rw [cut_rot hd] at ih
    rw [hP.dist_rot (cut_interior hd).2.2.1, ih]
    rfl

/-- Flips of a pattern cut along an edge, at darts that leave a vertex `v`, are flips of the
pattern itself; they keep a cut safe when neither end of the edge cut is at `v`. -/
theorem FanFlips.exists_of_cut {v y t : D} {R R' : DartPattern D} (h : FanFlips v R R') :
    ∀ P : DartPattern D, P.NoPuncture → R = P.cut y → R.out t ≠ v → R.out (P.tw t) ≠ v →
      ∃ P', Flips P P' ∧ R' = P'.cut y ∧ (P.Safe t → P'.Safe t) := by
  induction h with
  | refl R => exact fun P _ hR _ _ => ⟨P, Flips.refl P, hR, id⟩
  | @step R R' x hx hv _ ih =>
    intro P hP hR ht ht'
    subst hR
    obtain ⟨hxy, hxy', hxi, hxt⟩ := cut_interior hx
    have hR := hP.cut y
    have h1 : t ≠ x := fun h => ht (h ▸ hv)
    have h2 : P.tw t ≠ x := fun h => ht' (h ▸ hv)
    have h3 : t ≠ (P.cut y).tw x := by
      rw [hxt]
      exact fun h => h2 (by rw [h, P.tw_tw])
    have h4 : P.tw t ≠ (P.cut y).tw x := by
      rw [hxt]
      exact fun h => h1 (P.tw_injective h)
    obtain ⟨P', hf, hc, hs⟩ := ih (P.flip x) (hP.flip hxi) (flip_cut hxy hxy')
      (by rw [hR.out_flip_of_ne hx h1 h3]; exact ht)
      (by rw [flip_tw, hR.out_flip_of_ne hx h2 h4]; exact ht')
    refine ⟨P', Flips.head hxi hf, hc, fun hsafe => hs ?_⟩
    exact (hP.safe_flip hxi (Ne.symm h1) (fun h => h2 h.symm)).2 hsafe

/-- **Sink position.**  Let `y` be an interior dart that is not a loop and whose successor is a
boundary dart.  Then flips that do not touch the triangle of `y` make the successor of the twin
of `y` a boundary dart as well, and they keep the cut along the third side of the triangle of
`y` safe. -/
theorem NoPuncture.exists_flips_sink [Finite D] (hP : P.NoPuncture) {y : D} (hy : P.tw y ≠ y)
    (hβ : P.tw (P.nx y) = P.nx y) (hl : P.out y ≠ P.out (P.tw y)) :
    ∃ P', Flips P P' ∧ P'.nx y = P.nx y ∧ P'.nx (P.nx y) = P.nx (P.nx y) ∧
      P.tw (P'.nx (P.tw y)) = P'.nx (P.tw y) ∧
      (P.Safe (P.nx (P.nx y)) → P'.Safe (P.nx (P.nx y))) := by
  have hR := hP.cut y
  have hy' : (P.cut y).tw (P.tw y) = P.tw y := cut_tw_right y
  have hyb : (P.cut y).tw y = y := cut_tw_left y
  have hβ' : (P.cut y).tw (P.nx y) = P.nx y := cut_tw_of_bdry hβ
  obtain ⟨v, hv⟩ : ∃ v, (P.cut y).out (P.nx (P.tw y)) = v := ⟨_, rfl⟩
  have hvb : (P.cut y).tw v = v := by rw [← hv]; exact hR.tw_out _
  have hPv : P.out v = P.out y := by
    rw [← hv, ← hP.out_eq_of_reach_cut (hR.reach (P.nx (P.tw y)))]
    exact hP.out_rot hy
  have hv1 : v ≠ P.tw y := fun h => hl (by rw [← hPv, h])
  have hv2 : v ≠ y := by
    intro h
    have h1 := hP.dist_eq_of_reach_cut (hR.reach (P.nx (P.tw y)))
    rw [hv, h] at h1
    have h2 := hP.dist_rot hy
    rw [rot] at h2
    omega
  have hv3 : P.tw v = v := by
    rcases cut_tw_eq_self_iff.1 hvb with h | h | h
    · exact absurd h hv2
    · exact absurd h hv1
    · exact h
  have hv4 : v ≠ P.nx y := by
    intro h
    apply hl
    rw [← hPv, h, out_of_bdry hβ]
    exact (hP.out_tw hy).symm ▸ (out_of_bdry hβ).symm
  have hne : (P.cut y).out ((P.cut y).nx v) ≠ v := by
    intro h
    exact hv1 (hR.eq_of_out_nx_eq hy' hvb (hv.trans h.symm)).symm
  have hz : (P.cut y).out (P.nx (P.nx y)) ≠ v := by
    intro h
    have h1 := hR.eq_of_out_nx_eq hβ' hy' (h.trans hv.symm)
    have h2 := hβ
    rw [h1, P.tw_tw] at h2
    exact hy h2.symm
  obtain ⟨R', hf, hear⟩ := hR.exists_fanFlips_ear hne
  have hoff : (P.cut y).Off v y := ⟨by rw [out_of_bdry hyb]; exact hv2.symm,
    by rw [cut_nx, out_of_bdry hβ']; exact hv4.symm, hz⟩
  obtain ⟨n1, hoff1⟩ := hf.nx_eq hR hoff
  obtain ⟨n2, -⟩ := hf.nx_eq hR hoff.nx
  have n3 : R'.nx (P.tw y) = v := hear _ ((hf.out_nx_of_bdry hR hy').trans hv)
  have hz' : (P.cut y).out (P.tw (P.nx (P.nx y))) ≠ v := by
    by_cases hzi : P.tw (P.nx (P.nx y)) = P.nx (P.nx y)
    · rw [hzi]
      exact hz
    · have hc := P.tw_tw_ne hzi
      have e1 : P.tw (P.nx (P.nx y)) ≠ y := fun h => hP.tw_ne_nx_nx y (by
        have h3 := congrArg P.tw h
        rw [P.tw_tw] at h3
        exact h3.symm)
      have e2 : P.tw (P.nx (P.nx y)) ≠ P.tw y := fun h => P.nx_nx_ne y (P.tw_injective h)
      have hci : (P.cut y).tw (P.tw (P.nx (P.nx y))) ≠ P.tw (P.nx (P.nx y)) := by
        rw [cut_tw_of_ne e1 e2]
        exact hc
      rw [← hR.out_rot hci, cut_rot hci, P.rot_tw, P.nx_cube, out_of_bdry hyb]
      exact hv2.symm
  obtain ⟨P', hfl, hcut, hsafe⟩ := hf.exists_of_cut P hP rfl hz hz'
  have hnx : P'.nx = R'.nx := by rw [hcut]; rfl
  refine ⟨P', hfl, ?_, ?_, ?_, hsafe⟩
  · rw [hnx]
    exact n1
  · rw [hnx]
    exact n2
  · rw [hnx, n3]
    exact hv3

/-- **Source position.**  Let `z` be an interior dart that is not a loop and whose predecessor
is a boundary dart.  Then flips that do not touch the triangle of `z` make the predecessor of the
twin of `z` a boundary dart as well, and they keep the cut along the third side of the triangle
of `z` safe. -/
theorem NoPuncture.exists_flips_source [Finite D] (hP : P.NoPuncture) {z : D} (hz : P.tw z ≠ z)
    (hβ : P.tw (P.nx (P.nx z)) = P.nx (P.nx z)) (hl : P.out z ≠ P.out (P.tw z)) :
    ∃ P', Flips P P' ∧ P'.nx z = P.nx z ∧ P'.nx (P.nx z) = P.nx (P.nx z) ∧
      P.tw (P'.nx (P'.nx (P.tw z))) = P'.nx (P'.nx (P.tw z)) ∧
      (P.Safe (P.nx z) → P'.Safe (P.nx z)) := by
  have hR := hP.cut z
  have hz' : (P.cut z).tw (P.tw z) = P.tw z := cut_tw_right z
  have hzb : (P.cut z).tw z = z := cut_tw_left z
  have hzi' := P.tw_tw_ne hz
  have hβ' : (P.cut z).tw (P.nx (P.nx z)) = P.nx (P.nx z) := cut_tw_of_bdry hβ
  have hne : (P.cut z).out ((P.cut z).nx (P.tw z)) ≠ P.tw z := by
    intro h
    apply hl
    rw [← hP.out_rot hz, rot, hP.out_eq_of_reach_cut (hR.reach (P.nx (P.tw z)))]
    exact congrArg P.out h
  have h1 : (P.cut z).out (P.nx z) ≠ P.tw z := by
    intro h
    have h1 := hP.dist_eq_of_reach_cut (hR.reach (P.nx z))
    rw [h] at h1
    have h2 := hP.dist_rot hzi'
    rw [P.rot_tw] at h2
    omega
  have h2 : P.nx (P.nx z) ≠ P.tw z := fun h => hzi' (by rw [← h]; exact hβ)
  obtain ⟨R', hf, hear⟩ := hR.exists_fanFlips_ear hne
  have hoff : (P.cut z).Off (P.tw z) z := ⟨by rw [out_of_bdry hzb]; exact fun h => hz h.symm,
    h1, by rw [cut_nx, cut_nx, out_of_bdry hβ']; exact h2⟩
  obtain ⟨n1, hoff1⟩ := hf.nx_eq hR hoff
  obtain ⟨n2, -⟩ := hf.nx_eq hR hoff.nx
  have hR' := hf.noPuncture hR
  have htw : R'.tw = (P.cut z).tw := hf.tw_eq
  have hb : R'.tw (R'.nx (R'.nx (P.tw z))) = R'.nx (R'.nx (P.tw z)) := by
    by_contra hw
    have hc := R'.tw_tw_ne hw
    have h3 := hR'.out_rot hc
    rw [R'.rot_tw, R'.nx_cube, out_of_bdry (by rw [htw]; exact hz')] at h3
    have h4 := hear _ h3.symm
    have h5 := congrArg R'.tw h4
    rw [R'.tw_tw, htw, hz'] at h5
    exact R'.nx_nx_ne _ h5
  have hb' : P.tw (R'.nx (R'.nx (P.tw z))) = R'.nx (R'.nx (P.tw z)) := by
    rw [htw] at hb
    rcases cut_tw_eq_self_iff.1 hb with h | h | h
    · have h3 := congrArg R'.nx h
      rw [R'.nx_cube, n1] at h3
      exact absurd h3 (hP.tw_ne_nx z)
    · exact absurd h (R'.nx_nx_ne _)
    · exact h
  have ht' : (P.cut z).out (P.tw (P.nx z)) ≠ P.tw z := by
    by_cases hti : P.tw (P.nx z) = P.nx z
    · rw [hti]
      exact h1
    · have hc := P.tw_tw_ne hti
      have e1 : P.tw (P.nx z) ≠ z := fun h => hP.tw_ne_nx z (by
        have h3 := congrArg P.tw h
        rw [P.tw_tw] at h3
        exact h3.symm)
      have e2 : P.tw (P.nx z) ≠ P.tw z := fun h => P.nx_ne z (P.tw_injective h)
      have hci : (P.cut z).tw (P.tw (P.nx z)) ≠ P.tw (P.nx z) := by
        rw [cut_tw_of_ne e1 e2]
        exact hc
      rw [← hR.out_rot hci, cut_rot hci, P.rot_tw, out_of_bdry hβ']
      exact h2
  obtain ⟨P', hfl, hcut, hsafe⟩ := hf.exists_of_cut P hP rfl h1 ht'
  have hnx : P'.nx = R'.nx := by rw [hcut]; rfl
  refine ⟨P', hfl, ?_, ?_, ?_, hsafe⟩
  · rw [hnx]
    exact n1
  · rw [hnx]
    exact n2
  · rw [hnx]
    exact hb'

end DartPattern

end Surface
