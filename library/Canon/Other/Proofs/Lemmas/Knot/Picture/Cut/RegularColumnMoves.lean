import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscEvent
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillingUnique
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SliceColumn
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves

/-!
# The codes over the disc of a regular column

During a column without critical points the slices of a fine surface form near each time a moving
link in general position, so the codes over the disc near that time, at the ends carried by the
column, are equivalent by moves. Hence so are those at any two times of general position, in
particular the pieces of a pair of cuts.

## Main results

* `Link.IsTangleIn.moveEquiv`;
* `LinkCobordism.ColumnCut.moveEquiv_of_regular`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- Two codes of one link over one disc with the same numbered ends are equivalent by moves. -/
theorem Link.IsTangleIn.moveEquiv {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
    {T T' : VirtualTangleDiagram m} {e : Fin m → PictureEnd} {point ends circle}
    (h : L.IsTangleIn c r T point ends e circle) {point' ends' circle'}
    (h' : L.IsTangleIn c r T' point' ends' e circle') : T.MoveEquiv T' := by
  obtain ⟨σ, τ, -, -, -, hsign, hσ⟩ := h.isFilling.exists_renumbering h'.isFilling
  exact .rel _ _ (.inl ⟨by simpa using Fintype.card_congr τ,
    funext fun o => (h.isInward_eq o).trans (h'.isInward_eq o).symm, σ, hsign, hσ⟩)

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {t : ℝ}

/-- Two slices at one time have the same codes over a disc. -/
theorem IsSliceAt.isTangleIn_congr (hL : T.IsSliceAt t L) (hL' : T.IsSliceAt t L') {c : ℝ × ℝ}
    {r : ℝ} {m : ℕ} {U : VirtualTangleDiagram m} {e : Fin m → PictureEnd} {point ends circle}
    (h : L.IsTangleIn c r U point ends e circle) : L'.IsTangleIn c r U point ends e circle :=
  ⟨hL.isPiece_congr hL' h.isPiece, h.isPositive_eq, h.isInward_eq⟩

/-- Near a time without critical points of a fine surface the slices form a moving link, in
general position save at that time, where there is at most a standard event. -/
theorem IsFine.exists_sliceFamily_near (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t → ¬ T.IsCriticalPoint p) :
    ∃ η > 0, ∀ u v, u < v → t ∈ Icc u v → Icc u v ⊆ Icc (t - η) (t + η) ∩ Icc 0 1 →
      T.IsGenericOver u univ → T.IsGenericOver v univ →
        ∃ F : CurveFamily, T.IsSliceFamily u v F ∧ F.IsInGeneralPosition := by
  have hclosed : IsClosed ({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} \ {t}) :=
    (hT.finite.subset sdiff_subset).isClosed
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl t fun h => h.2 rfl
  have hother : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| < η₀ → τ ≠ t → T.IsGenericOver τ univ :=
    fun τ hτ hd hne => not_not.1 fun hn =>
      hball (by rwa [Metric.mem_ball, Real.dist_eq]) ⟨⟨hτ, hn⟩, hne⟩
  -- the slices over an interval in general position save at the time
  have hgp : ∀ {u v : ℝ} {F : CurveFamily}, T.IsSliceFamily u v F →
      (∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), (u + τ * (v - u) = t → (F.link hτ).IsGeneric ∨
        τ ∈ Ioo (0 : ℝ) 1 ∧
          ((∃ x, F.IsCuspAt τ x) ∨ (∃ x y, F.IsTangencyAt τ x y) ∨
            ∃ x y z, F.IsTripleAt τ x y z))) →
      Icc u v ⊆ Icc (t - η₀ / 2) (t + η₀ / 2) ∩ Icc 0 1 → F.IsInGeneralPosition := by
    intro u v F hF hat hsub τ hτ
    have hI : u + τ * (v - u) ∈ Icc u v :=
      ⟨by nlinarith [hF.1, hτ.1], by nlinarith [hF.1, hτ.2]⟩
    by_cases h : u + τ * (v - u) = t
    · exact hat τ hτ h
    obtain ⟨⟨h₁, h₂⟩, h01⟩ := hsub hI
    exact .inl ((hF.2 τ hτ).isGeneric (hother _ h01
      (abs_lt.2 ⟨by linarith, by linarith⟩) h))
  by_cases hgen : T.IsGenericOver t univ
  · obtain ⟨δ, hδ, hfam⟩ := T.exists_isSliceFamily_of_regular ht hreg
    refine ⟨min δ (η₀ / 2), lt_min hδ (half_pos hη₀), fun u v huv _ hsub _ _ => ?_⟩
    obtain ⟨F, hF⟩ := hfam u v huv (hsub.trans (inter_subset_inter_left _
      (Icc_subset_Icc (by linarith [min_le_left δ (η₀ / 2)])
        (by linarith [min_le_left δ (η₀ / 2)]))))
    refine ⟨F, hF, hgp hF (fun τ hτ e => .inl ((hF.2 τ hτ).isGeneric (e.symm ▸ hgen))) ?_⟩
    exact hsub.trans (inter_subset_inter_left _ (Icc_subset_Icc
      (by linarith [min_le_right δ (η₀ / 2)]) (by linarith [min_le_right δ (η₀ / 2)])))
  obtain ⟨p, hp, hnd, -⟩ | ⟨a, b, F, s, hF, hs, hst, hev⟩ := hT.event t ht hgen
  · exact absurd hnd.1 (hreg p hnd.1.1 hp)
  have hab : 0 < b - a := sub_pos.2 hF.1
  refine ⟨min (η₀ / 2) (min (s * (b - a)) ((1 - s) * (b - a))),
    lt_min (half_pos hη₀) (lt_min (mul_pos hs.1 hab) (mul_pos (by linarith [hs.2]) hab)),
    fun u v huv htuv hsub hu hv => ?_⟩
  have hη₁ := min_le_left (η₀ / 2) (min (s * (b - a)) ((1 - s) * (b - a)))
  have hη₂ := (min_le_right (η₀ / 2) (min (s * (b - a)) ((1 - s) * (b - a)))).trans
    (min_le_left (s * (b - a)) ((1 - s) * (b - a)))
  have hη₃ := (min_le_right (η₀ / 2) (min (s * (b - a)) ((1 - s) * (b - a)))).trans
    (min_le_right (s * (b - a)) ((1 - s) * (b - a)))
  have hmem : ∀ x ∈ Icc u v, (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨h₁, h₂⟩ := (hsub hx).1
    rw [mem_Icc, le_div_iff₀ hab, div_le_iff₀ hab]
    constructor <;> nlinarith
  have hα := hmem u (left_mem_Icc.2 huv.le)
  have hβ := hmem v (right_mem_Icc.2 huv.le)
  have hαβ : (u - a) / (b - a) < (v - a) / (b - a) :=
    div_lt_div_of_pos_right (by linarith) hab
  have hG : T.IsSliceFamily u v (F.subFamily hα hβ) := by
    convert hF.subFamily hα hβ hαβ using 2 <;>
      rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel]
  refine ⟨_, hG, hgp hG (fun τ hτ e => ?_) (hsub.trans (inter_subset_inter_left _
    (Icc_subset_Icc (by linarith) (by linarith))))⟩
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hτ.1.lt_of_ne fun h0 => hgen ?_, hτ.2.lt_of_ne fun h1 => hgen ?_⟩
    · obtain rfl : u = t := by rw [← e, ← h0]; ring
      exact hu
    · obtain rfl : v = t := by rw [← e, h1]; ring
      exact hv
  have hσ : (u - a) / (b - a) + τ * ((v - a) / (b - a) - (u - a) / (b - a)) = s := by
    field_simp
    linarith
  subst hσ
  exact .inr ⟨hτ', hev.imp (fun ⟨x, hx⟩ => ⟨x, hx.subFamily hα hβ hαβ.ne⟩) <|
    Or.imp (fun ⟨x, y, hxy⟩ => ⟨x, y, hxy.subFamily hα hβ hαβ.ne⟩)
      fun ⟨x, y, z, hz⟩ => ⟨x, y, z, hz.subFamily hα hβ hαβ.ne⟩⟩

namespace ColumnCut

variable {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- Near each time of a regular column the codes over the disc at the carried ends are equivalent
by moves. -/
private theorem exists_moveEquiv_about (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) {σ : ℝ} (hσ : σ ∈ Icc a b)
    (hreg : ∀ p ∈ T.carrier, p.2 = σ → ¬ T.IsCriticalPoint p) :
    ∃ ε > 0, ∀ u v, a ≤ u → u ≤ v → v ≤ b → σ - ε < u → v < σ + ε →
      T.IsGenericOver u univ → T.IsGenericOver v univ → ∀ {L L' : Link}, T.IsSliceAt u L →
        T.IsSliceAt v L' → ∀ {U U' : VirtualTangleDiagram (K.numEnds (Fin.castAdd K.numOutside 0))}
          {point ends circle},
          L.IsTangleIn c r U point ends (K.holeAt u (Fin.castAdd K.numOutside 0)) circle →
          ∀ {point' ends' circle'},
            L'.IsTangleIn c r U' point' ends' (K.holeAt v (Fin.castAdd K.numOutside 0)) circle' →
              U.MoveEquiv U' := by
  obtain ⟨η, hη, hfam⟩ := hT.exists_sliceFamily_near (hcol.subset hσ) hreg
  have hclosed : IsClosed ({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} \ {σ}) :=
    (hT.finite.subset sdiff_subset).isClosed
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl σ fun h => h.2 rfl
  -- an interval about the time with ends in general position
  set ζ := min η η₀ / 2 with hζdef
  have hζ : 0 < ζ := half_pos (lt_min hη hη₀)
  have hgen : ∀ τ ∈ Icc a b, |τ - σ| ≤ ζ → τ ≠ σ → T.IsGenericOver τ univ := fun τ hτ hd hne =>
    not_not.1 fun hn => hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hd.trans_lt ((half_lt_self (lt_min hη hη₀)).trans_le (min_le_right _ _)))
      ⟨⟨hcol.subset hτ, hn⟩, hne⟩
  set u₀ := max a (σ - ζ)
  set v₀ := min b (σ + ζ)
  have hu₀ : u₀ ≤ σ := max_le hσ.1 (by linarith)
  have hv₀ : σ ≤ v₀ := le_min hσ.2 (by linarith)
  have huv : u₀ < v₀ := max_lt (lt_min hcol.lt (by linarith [hσ.1]))
    (lt_min (by linarith [hσ.2]) (by linarith))
  have hgu : T.IsGenericOver u₀ univ := by
    rcases le_total (σ - ζ) a with h | h
    · rw [show u₀ = a from max_eq_left h]
      exact hcol.generic_start
    · rw [show u₀ = σ - ζ from max_eq_right h]
      exact hgen _ ⟨h, by linarith [hσ.2]⟩
        (le_of_eq (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hζ])) (by linarith)
  have hgv : T.IsGenericOver v₀ univ := by
    rcases le_total b (σ + ζ) with h | h
    · rw [show v₀ = b from min_eq_left h]
      exact hcol.generic_end
    · rw [show v₀ = σ + ζ from min_eq_right h]
      exact hgen _ ⟨by linarith [hσ.1], h⟩
        (le_of_eq (by rw [add_sub_cancel_left, abs_of_pos hζ])) (by linarith)
  have hsub : Icc u₀ v₀ ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨F, hF, hGP⟩ := hfam u₀ v₀ huv ⟨hu₀, hv₀⟩ (fun x hx => ⟨⟨
    by linarith [hx.1, le_max_right a (σ - ζ), min_le_left η η₀],
    by linarith [hx.2, min_le_right b (σ + ζ), min_le_left η η₀]⟩, hcol.subset (hsub hx)⟩) hgu hgv
  have hcol' := hcol.restrict (le_max_left _ _) huv (min_le_left _ _) hgu hgv
  have hd : 0 < v₀ - u₀ := sub_pos.2 huv
  set σ' := (σ - u₀) / (v₀ - u₀) with hσ'def
  have hσ' : σ' ∈ Icc (0 : ℝ) 1 := by
    rw [hσ'def, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> linarith
  obtain ⟨ε, hε, hnear⟩ := CurveFamily.exists_moveEquiv_near hGP (hF.crossesCleanly hcol')
    (hF.isCalmOutside hcol') hcol.radius_pos hσ'
  refine ⟨min ζ (ε * (v₀ - u₀)), lt_min hζ (mul_pos hε hd),
    fun u v hau huv' hvb hσu hvσ hgenu hgenv L L' hL hL' U U' point ends circle hU point' ends'
      circle' hU' => ?_⟩
  rcases huv'.eq_or_lt with rfl | hlt
  · exact hU.moveEquiv (hL'.isTangleIn_congr hL hU')
  have hζ' := min_le_left ζ (ε * (v₀ - u₀))
  have hε' := min_le_right ζ (ε * (v₀ - u₀))
  have hu : u ∈ Icc u₀ v₀ :=
    ⟨max_le hau (by linarith), le_min (huv'.trans hvb) (by linarith)⟩
  have hv : v ∈ Icc u₀ v₀ :=
    ⟨max_le (hau.trans huv') (by linarith), le_min hvb (by linarith)⟩
  have hmem : ∀ x ∈ Icc u₀ v₀, (x - u₀) / (v₀ - u₀) ∈ Icc (0 : ℝ) 1 := fun x hx => by
    rw [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> linarith [hx.1, hx.2]
  have hclose : ∀ x, σ - ε * (v₀ - u₀) < x → x < σ + ε * (v₀ - u₀) →
      |(x - u₀) / (v₀ - u₀) - σ'| < ε := fun x h₁ h₂ => by
    rw [hσ'def, ← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd, abs_lt]
    constructor <;> linarith
  have htime : ∀ x, u₀ + (x - u₀) / (v₀ - u₀) * (v₀ - u₀) = x := fun x => by
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have hα := hmem u hu
  have hβ := hmem v hv
  have hslice : ∀ {x τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1), u₀ + τ * (v₀ - u₀) = x →
      T.IsSliceAt x (F.link hτ) := fun {x τ} hτ e => e ▸ hF.2 τ hτ
  set j := Fin.castAdd K.numOutside (0 : Fin 1)
  refine hnear _ _ hα hβ (div_lt_div_of_pos_right (by linarith) hd)
    (hclose u (by linarith) (by linarith)) (hclose v (by linarith) (by linarith))
    ((hslice hα (htime u)).isGeneric hgenu) ((hslice hβ (htime v)).isGeneric hgenv)
    (fun τ => K.holeAt (u₀ + τ * (v₀ - u₀)) j)
    (fun τ hτ _ => K.isRimList_at hcol hX (hsub ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩)
      (hF.2 τ hτ))
    (fun i => ((K.motion.continuous_spaceAt _).comp (by fun_prop)).continuousOn)
    (fun _ _ _ => rfl) (point := point) (ends := ends) (circle := circle) ?_ (point' := point')
    (ends' := ends') (circle' := circle') ?_
  · rw [htime]
    exact hL.isTangleIn_congr (hslice hα (htime u)) hU
  · rw [htime]
    exact hL'.isTangleIn_congr (hslice hβ (htime v)) hU'

/-- **The pieces over the disc of a regular column are equivalent by moves.** -/
theorem moveEquiv_of_regular (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p) :
    (K.tangle (Fin.castAdd K.numOutside 0)).MoveEquiv
      (K.tangle' (Fin.castAdd K.numOutside 0)) := by
  set j := Fin.castAdd K.numOutside (0 : Fin 1)
  have hfill := K.isFilling j
  rw [K.region_hole_disc] at hfill
  have hfill' := K.isFilling' j
  rw [K.region_hole_disc] at hfill'
  simp only [PictureHole.map] at hfill'
  have hK : X.link.IsTangleIn c r (K.tangle j) (K.point j) (K.ends j) (K.holeAt a j)
      (K.innerCircle j) := by
    rw [K.holeAt_start]
    exact ⟨hfill.isPiece, hfill.isPositive_eq, hfill.isInward_eq⟩
  have hK' : Y.link.IsTangleIn c r (K.tangle' j) (K.point' j) (K.ends' j) (K.holeAt b j)
      (K.innerCircle' j) :=
    ⟨hfill'.isPiece, hfill'.isPositive_eq, hfill'.isInward_eq⟩
  set S : Set ℝ := {v ∈ Icc a b | T.IsGenericOver v univ ∧ ∀ {L : Link}, T.IsSliceAt v L →
    ∀ {U : VirtualTangleDiagram (K.numEnds j)} {point ends circle},
      L.IsTangleIn c r U point ends (K.holeAt v j) circle → (K.tangle j).MoveEquiv U}
  have haS : a ∈ S := ⟨left_mem_Icc.2 hcol.lt.le, hcol.generic_start,
    fun hL _ _ _ _ hU => hK.moveEquiv (hL.isTangleIn_congr hX hU)⟩
  have hbdd : BddAbove S := ⟨b, fun v hv => hv.1.2⟩
  set m := sSup S
  have ham : a ≤ m := le_csSup hbdd haS
  have hmb : m ≤ b := csSup_le ⟨a, haS⟩ fun v hv => hv.1.2
  obtain ⟨ε, hε, hnear⟩ := K.exists_moveEquiv_about hT hcol hX ⟨ham, hmb⟩
    fun p hp hpt => hreg p hp (hpt ▸ ⟨ham, hmb⟩)
  obtain ⟨w, ⟨hw, hwgen, hwval⟩, hwm⟩ :=
    exists_lt_of_lt_csSup ⟨a, haS⟩ (show m - ε < m by linarith)
  have hwle : w ≤ m := le_csSup hbdd ⟨hw, hwgen, hwval⟩
  obtain ⟨D, L, hL, ⟨V⟩⟩ := T.exists_drawing_of_isGenericOver (hcol.subset hw) hwgen
  obtain ⟨W, pt, en, ci, -, hW⟩ := Link.exists_isTangleIn (hL.isGeneric hwgen) hcol.radius_pos
    (K.isRimList_at hcol hX hw hL)
  have hreach : ∀ v, w ≤ v → v < m + ε → v ≤ b → T.IsGenericOver v univ → ∀ {L' : Link},
      T.IsSliceAt v L' → ∀ {U : VirtualTangleDiagram (K.numEnds j)} {point ends circle},
        L'.IsTangleIn c r U point ends (K.holeAt v j) circle → (K.tangle j).MoveEquiv U :=
    fun v hwv hvm hvb hgv L' hL' U point ends circle hU =>
      .trans _ _ _ (hwval hL hW) (hnear w v hw.1 hwv hvb hwm hvm hwgen hgv hL hL' hW hU)
  by_cases hbm : b < m + ε
  · exact hreach b hw.2 hbm le_rfl hcol.generic_end hY hK'
  obtain ⟨z, hz, hzgen⟩ : ∃ z ∈ Ioo m (m + ε), T.IsGenericOver z univ := by
    obtain ⟨z, hz, hzn⟩ := ((Ioo_infinite (show m < m + ε by linarith)).sdiff hT.finite).nonempty
    exact ⟨z, hz, not_not.1 fun hn =>
      hzn ⟨hcol.subset ⟨by linarith [hz.1], by linarith [hz.2]⟩, hn⟩⟩
  exact absurd (le_csSup hbdd (show z ∈ S from ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hzgen,
    fun hL' _ _ _ _ hU => hreach z (by linarith [hz.1]) hz.2 (by linarith [hz.2]) hzgen hL' hU⟩))
    (not_le.2 hz.1)

end ColumnCut

end LinkCobordism

end Canon

end
