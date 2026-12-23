import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Flow
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Split

/-!
# The split at a face met twice at a circle

When every circle has its bands on one side and a face meets a circle at two places with bands on
either way between them, the bands whose far ends are linked to the bands of the one interval,
avoiding the circle, form one part and the others the second.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- Every circle has its bands of `S` on one side. -/
def OneSided (S : Finset (Fin D.numCrossings)) : Prop :=
  ∀ a b, D.FacesBand a → D.FacesBand b → a.1 ∈ S → b.1 ∈ S → D.circleAt a = D.circleAt b →
    D.side a = D.side b

/-- The slots of two bands of `S` are joined by bands of `S`. -/
def Reaches (S : Finset (Fin D.numCrossings)) :
    (Fin D.numCrossings × Fin 4) → (Fin D.numCrossings × Fin 4) → Prop :=
  Relation.EqvGen fun a b => D.circleAt a = D.circleAt b ∨ (b = D.arcPartner true a ∧ a.1 ∈ S)

variable {D} {S : Finset (Fin D.numCrossings)}

/-- A slot or its arc partner faces the band. -/
theorem exists_facesBand (x : Fin D.numCrossings × Fin 4) :
    ∃ z, D.FacesBand z ∧ z.1 = x.1 ∧ D.circleAt z = D.circleAt x := by
  by_cases h : D.FacesBand x
  · exact ⟨x, h, rfl, rfl⟩
  · exact ⟨_, (facesBand_arcPartner x).2 h, rfl, circleAt_arcPartner x⟩

/-- On the side of a band of a one-sided circle no slot of `S` turns away from its band. -/
theorem OneSided.facesBand (h : D.OneSided S) {q z : Fin D.numCrossings × Fin 4}
    (hq : D.FacesBand q) (hqS : q.1 ∈ S) (hz : z.1 ∈ S) (hs : D.side z = D.side q) :
    D.FacesBand z := by
  by_contra hf
  have := h _ q ((facesBand_arcPartner z).2 hf) hq hz hqS
    ((circleAt_arcPartner z).trans (circleAt_eq_of_side_eq hs))
  rw [side_arcPartner, ← hs] at this
  exact side_edge_ne z this

/-- A slot of a side, as an iterate at the least distance. -/
theorem exists_least_iterate {a y : Fin D.numCrossings × Fin 4} (h : D.side a = D.side y) :
    ∃ j, D.nextSlot^[j] a = y ∧ ∀ i < j, D.nextSlot^[i] a ≠ y := by
  classical
  exact ⟨Nat.find (exists_iterate_eq h), Nat.find_spec (exists_iterate_eq h),
    fun i hi => Nat.find_min (exists_iterate_eq h) hi⟩

open scoped Classical in
/-- A face met twice at a one-sided circle, with bands both ways between, splits `S`. -/
theorem IsPlanar.exists_lobeSplit (hD : D.IsPlanar) (hA : D.IsAAdequate) (h1 : D.OneSided S)
    {a₀ w : Fin D.numCrossings × Fin 4} {j₀ k : ℕ} (hj₀ : 1 ≤ j₀) (hjk : j₀ ≤ k)
    (hif : D.FacesBand (D.nextSlot^[j₀] a₀)) (hiS : (D.nextSlot^[j₀] a₀).1 ∈ S)
    (hconn : ∀ x, x.1 ∈ S → D.Reaches S (D.nextSlot^[j₀] a₀) x)
    (hface : D.leftFace S (D.nextSlot^[k] a₀) = D.leftFace S a₀)
    (hw : D.side w = D.side a₀) (hwf : D.FacesBand w) (hwS : w.1 ∈ S)
    (hwI : ∀ j, 1 ≤ j → j ≤ k → D.nextSlot^[j] a₀ ≠ w) :
    ∃ σ : D.BandSplit S, ∀ P, (σ.part P).card < S.card := by
  set i₀ := D.nextSlot^[j₀] a₀ with hi₀
  set O := D.side a₀ with hO
  set v := D.circleAt a₀ with hv
  let I : (Fin D.numCrossings × Fin 4) → Prop := fun y =>
    (∃ j, 1 ≤ j ∧ j ≤ k ∧ D.nextSlot^[j] a₀ = y) ∧ D.FacesBand y ∧ y.1 ∈ S
  have hI : ∀ y, I y → D.side y = O ∧ D.circleAt y = v := fun y hy => by
    obtain ⟨⟨j, -, -, rfl⟩, -⟩ := hy
    exact ⟨side_iterate j a₀, circleAt_eq_of_side_eq (side_iterate j a₀)⟩
  let inX : Fin D.numCrossings → Prop := fun c =>
    ∃ x y, x.1 = c ∧ D.circleAt x ≠ v ∧ I y ∧ Linked S v x (D.arcPartner true y)
  let part : Bool → Finset (Fin D.numCrossings) := fun P =>
    if P then S.filter inX else S.filter fun c => ¬ inX c
  have hsub : ∀ P, part P ⊆ S := by intro P; cases P <;> simp [part]
  have hmem : ∀ {c P}, c ∈ part P → c ∈ S ∧ (P = true ↔ inX c) := by
    intro c P; cases P <;> simp [part]
  have hmem' : ∀ {c} P, c ∈ S → (P = true ↔ inX c) → c ∈ part P := by
    intro c P; cases P <;> simp [part] <;> tauto
  -- linked slots are in one part
  have hlink : ∀ {x}, x.1 ∈ S → inX x.1 → D.circleAt x ≠ v →
      ∃ y, I y ∧ Linked S v x (D.arcPartner true y) := by
    rintro x hxS ⟨x', y, hx', hxv', hy, hl⟩ hxv
    refine ⟨y, hy, .trans _ x' _ ?_ hl⟩
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    obtain rfl : c' = c := hx'
    have h01 : D.circleAt (c', 1) = D.circleAt (c', 0) := circleAt_arcPartner (c', 0) |> fun h => by
      rwa [arcPartner_false_apply] at h
    have h23 : D.circleAt (c', 3) = D.circleAt (c', 2) := circleAt_arcPartner (c', 2) |> fun h => by
      rwa [arcPartner_false_apply] at h
    have hband : ∀ p q : Fin D.numCrossings × Fin 4, p.1 = c' → q = D.arcPartner true p →
        D.circleAt p ≠ v → D.circleAt q ≠ v → Linked S v p q :=
      fun p q hp hq hpv hqv => .rel _ _ (.inr ⟨hq, hp ▸ hxS, hpv, hqv⟩)
    have hcases : D.circleAt (c', s) = D.circleAt (c', s') ∨
        D.circleAt (D.arcPartner true (c', s)) = D.circleAt (c', s') := by
      fin_cases s <;> fin_cases s' <;> simp [arcPartner_true_apply, h01, h23]
    rcases hcases with h | h
    · exact .rel _ _ (.inl h)
    · exact .trans _ _ _ (hband _ _ rfl rfl hxv (h ▸ hxv')) (.rel _ _ (.inl h))
  have hsep : ∀ {x y}, x.1 ∈ S → y.1 ∈ S → D.circleAt x = D.circleAt y → D.circleAt x ≠ v →
      inX x.1 → inX y.1 := fun {x y} hxS _ hxy hxv hX => by
    obtain ⟨z, hz, hl⟩ := hlink hxS hX hxv
    exact ⟨y, z, rfl, hxy ▸ hxv, hz, .trans _ _ _ (.rel _ _ (.inl hxy.symm)) hl⟩
  -- no band of the interval is linked to one outside it
  have hkey : ∀ y z, I y → D.FacesBand z → z.1 ∈ S → D.side z = O →
      Linked S v (D.arcPartner true y) (D.arcPartner true z) → I z := by
    intro y z hy hz hzS hzO hl
    by_contra hzI
    rw [← (hI y hy).2] at hl
    obtain ⟨ψ, hψ⟩ := hD.exists_potential_of_linked hA hy.2.1 hz hy.2.2 hzS
      ((hI y hy).1.trans hzO.symm) hl
    have hstep : ∀ j, j < k → ψ (D.leftFace S (D.nextSlot^[j + 1] a₀)) -
        ψ (D.leftFace S (D.nextSlot^[j] a₀)) =
          -(if D.nextSlot^[j + 1] a₀ = y then 1 else 0) := fun j hj => by
      rw [Function.iterate_succ_apply', hψ _ ((side_iterate j a₀).trans (hI y hy).1.symm),
        if_neg, zero_sub]
      intro h
      exact hzI ⟨⟨j + 1, by omega, by omega, by rw [Function.iterate_succ_apply', h]⟩, hz, hzS⟩
    have htel := Finset.sum_range_sub (fun j => ψ (D.leftFace S (D.nextSlot^[j] a₀))) k
    rw [Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.1 hj), hface,
      Function.iterate_zero_apply, sub_self, Finset.sum_neg_distrib, neg_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> norm_num] at htel
    obtain ⟨⟨j, hj1, hj2, hj⟩, -⟩ := hy
    have := htel (j - 1) (Finset.mem_range.2 (by omega))
    rw [show j - 1 + 1 = j by omega, if_pos hj] at this
    exact one_ne_zero this
  have hXI : ∀ z, D.FacesBand z → z.1 ∈ S → D.side z = O → (inX z.1 ↔ I z) := by
    intro z hz hzS hzO
    have hQ : D.circleAt (D.arcPartner true z) ≠ v := fun h =>
      hA.circleAt_ne z (h.trans (circleAt_eq_of_side_eq hzO).symm)
    refine ⟨fun hX => ?_, fun hzI => ⟨_, z, arcPartner_fst .., hQ, hzI, .refl _⟩⟩
    obtain ⟨y, hy, hl⟩ := hlink (x := D.arcPartner true z) (by rwa [arcPartner_fst])
      (by rwa [arcPartner_fst]) hQ
    exact hkey y z hy hz hzS hzO (.symm _ _ hl)
  have hi₀I : I i₀ := ⟨⟨j₀, hj₀, hjk, rfl⟩, hif, hiS⟩
  have honO : ∀ {x}, x.1 ∈ S → D.side x = O → D.FacesBand x := fun {x} hx h =>
    h1.facesBand hif hiS hx (h.trans (hI i₀ hi₀I).1.symm)
  -- on the chosen side one of the two classes is that of the face met twice
  set fX := D.leftFace (part true) a₀ with hfX
  set fY := D.leftFace (part false) a₀ with hfY
  have hbefore : ∀ j, j ≤ k → D.leftFace (part false) (D.nextSlot^[j] a₀) = fY := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', leftFace_nextSlot, ih (by omega)]
      rintro ⟨hf, hc⟩
      have hX := (hXI _ hf (hsub _ hc) ((side_nextSlot _).trans (side_iterate j a₀))).2
        ⟨⟨j + 1, by omega, hj, Function.iterate_succ_apply' ..⟩, hf, hsub _ hc⟩
      exact Bool.false_ne_true ((hmem hc).2.2 hX)
  have hafter : ∀ y j, k ≤ j → D.nextSlot^[j] a₀ = y → (∀ i < j, D.nextSlot^[i] a₀ ≠ y) →
      D.leftFace (part true) y = fX := by
    intro y j hkj
    induction j, hkj using Nat.le_induction generalizing y with
    | base =>
      rintro rfl -
      rw [hfX, ← coarsen_leftFace (hsub true), hface, coarsen_leftFace]
    | succ j hkj ih =>
      rintro rfl hmin
      have hmin' : ∀ i < j, D.nextSlot^[i] a₀ ≠ D.nextSlot^[j] a₀ := fun i hi h => by
        refine hmin (i + 1) (by omega) ?_
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]
      rw [Function.iterate_succ_apply', leftFace_nextSlot, ih _ rfl hmin']
      rintro ⟨hf, hc⟩
      obtain ⟨⟨i, -, hi, he⟩, -⟩ :=
        (hXI _ hf (hsub _ hc) ((side_nextSlot _).trans (side_iterate j a₀))).1 ((hmem hc).2.1 rfl)
      exact hmin i (by omega) (he.trans (Function.iterate_succ_apply' ..).symm)
  have hpure : ∀ y, D.side y = O →
      D.leftFace (part false) y = fY ∨ D.leftFace (part true) y = fX := fun y hy => by
    obtain ⟨j, hj, hmin⟩ := exists_least_iterate hy.symm
    rcases le_total j k with hjk | hjk
    · exact Or.inl (hj ▸ hbefore j hjk)
    · exact Or.inr (hafter y j hjk hj hmin)
  have hpureX : ∀ y, D.side y = O → y.1 ∈ part true → D.leftFace (part false) y = fY := by
    intro y hy hc
    obtain ⟨⟨j, -, hj, rfl⟩,
        -⟩ := (hXI y (honO (hsub _ hc) hy) (hsub _ hc) hy).1 ((hmem hc).2.1 rfl)
    exact hbefore j hj
  have hpureY : ∀ y, D.side y = O → y.1 ∈ part false → D.leftFace (part true) y = fX := by
    intro y hy hc
    have hf := honO (hsub _ hc) hy
    obtain ⟨j, hj, hmin⟩ := exists_least_iterate hy.symm
    rcases Nat.lt_or_ge k j with hjk | hjk
    · exact hafter y j hjk.le hj hmin
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · exact hj ▸ rfl
      · exact absurd ((hXI y hf (hsub _ hc) hy).2 ⟨⟨j, hj1, hjk, hj⟩, hf, hsub _ hc⟩)
          fun hX => Bool.false_ne_true ((hmem hc).2.2 hX)
  -- the bands of the second part see the face met twice in the first
  have hG : ∀ x, x.1 ∈ S → D.circleAt x ≠ v → ∀ z, D.FacesBand z → z.1 ∈ part false →
      D.circleAt z = D.circleAt x → D.leftFace (part true) z = fX := by
    let G : (Fin D.numCrossings × Fin 4) → Prop := fun y => D.circleAt y = v ∨
      ∀ z, D.FacesBand z → z.1 ∈ part false → D.circleAt z = D.circleAt y →
        D.leftFace (part true) z = fX
    have hband : ∀ y, y.1 ∈ S → G y → G (D.arcPartner true y) := by
      intro y hyS hGy
      by_cases hQv : D.circleAt (D.arcPartner true y) = v
      · exact Or.inl hQv
      refine Or.inr fun z hz hzY hzc => ?_
      have hzv : D.circleAt z ≠ v := hzc ▸ hQv
      have hyY : ¬ inX y.1 := fun hX => Bool.false_ne_true ((hmem hzY).2.2
        (hsep (x := D.arcPartner true y) (by rwa [arcPartner_fst]) (hsub _ hzY) hzc.symm hQv
          (by rwa [arcPartner_fst])))
      have hnot : y.1 ∉ part true := fun h => hyY ((hmem h).2.1 rfl)
      have hy' : y.1 ∈ part false := hmem' _ hyS (by simp [hyY])
      obtain ⟨p, hpf, hp1, hpc⟩ := exists_facesBand y
      obtain ⟨q, hqf, hq1, hqc⟩ := exists_facesBand (D.arcPartner true y)
      rw [arcPartner_fst] at hq1
      have hp : D.leftFace (part true) p = fX := by
        rcases hGy with hyv | hGy
        · have hpO : D.side p = O := (h1 p i₀ hpf hif (hp1 ▸ hyS) hiS
            (hpc.trans (hyv.trans (hI i₀ hi₀I).2.symm))).trans (hI i₀ hi₀I).1
          exact hpureY p hpO (hp1 ▸ hy')
        · exact hGy p hpf (hp1 ▸ hy') hpc
      have hpq : D.leftFace (part true) q = D.leftFace (part true) p := by
        obtain ⟨c, s⟩ := p
        obtain ⟨c', s'⟩ := q
        obtain rfl : c = c' := hp1.trans hq1.symm
        have hn : c ∉ part true := fun h => hnot (hp1 ▸ h)
        rcases hpf with rfl | rfl <;> rcases hqf with rfl | rfl <;>
          simp [leftFace_eq_of_notMem hn]
      have hzq : D.side z = D.side q :=
        h1 z q hz hqf (hsub _ hzY) (hq1 ▸ hyS) (hzc.trans hqc.symm)
      rw [← hp, ← hpq]
      refine leftFace_eq_of_side_eq hzq fun u hu huf huX => ?_
      have huc : D.circleAt u = D.circleAt z := circleAt_eq_of_side_eq hu
      exact Bool.false_ne_true ((hmem hzY).2.2
        (hsep (hsub _ huX) (hsub _ hzY) huc (huc ▸ hzv) ((hmem huX).2.1 rfl)))
    have hcirc : ∀ y y', D.circleAt y = D.circleAt y' → (G y ↔ G y') := fun y y' h => by
      simp only [G, h]
    have hiff : ∀ y y', D.Reaches S y y' → (G y ↔ G y') := by
      intro y y' h
      induction h with
      | rel a b hr =>
        rcases hr with hr | ⟨rfl, haS⟩
        · exact hcirc a b hr
        · exact ⟨hband a haS, fun h => by
            have := hband (D.arcPartner true a) (by rwa [arcPartner_fst]) h
            rwa [arcPartner_arcPartner] at this⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ i1 i2 => exact i1.trans i2
    intro x hxS hxv
    exact ((hiff i₀ x (hconn x hxS)).1 (Or.inl (hI i₀ hi₀I).2)).resolve_left hxv
  let ev : D.GluedFace S → FreeGroup (Σ P, D.GluedFace (part P)) := fun f =>
    FreeGroup.of ⟨true, coarsen (hsub true) f⟩ * (FreeGroup.of ⟨true, fX⟩)⁻¹ *
      FreeGroup.of ⟨false, coarsen (hsub false) f⟩
  have hev : ∀ x, ev (D.leftFace S x) = FreeGroup.of ⟨true, D.leftFace (part true) x⟩ *
      (FreeGroup.of ⟨true, fX⟩)⁻¹ * FreeGroup.of ⟨false, D.leftFace (part false) x⟩ := fun _ => rfl
  -- away from the chosen side one part sees one face along a side
  have hoff : ∀ x y, D.side x = D.side y → D.side x ≠ O →
      D.leftFace (part false) x = D.leftFace (part false) y ∨
        (D.leftFace (part true) x = fX ∧ D.leftFace (part true) y = fX) := by
    intro x y h hxO
    by_cases hband : ∃ z, D.side z = D.side x ∧ D.FacesBand z ∧ z.1 ∈ part false
    · obtain ⟨z, hz, hzf, hzY⟩ := hband
      have hzv : D.circleAt z ≠ v := fun hc => hxO (hz ▸ (h1 z i₀ hzf hif (hsub _ hzY) hiS
        (hc.trans (hI i₀ hi₀I).2.symm)).trans (hI i₀ hi₀I).1)
      have hX : ∀ u, D.side u = D.side z → D.FacesBand u → u.1 ∉ part true := fun u hu huf huX => by
        have huc : D.circleAt u = D.circleAt z := circleAt_eq_of_side_eq hu
        exact Bool.false_ne_true ((hmem hzY).2.2
          (hsep (hsub _ huX) (hsub _ hzY) huc (huc ▸ hzv) ((hmem huX).2.1 rfl)))
      have hzX := hG z (hsub _ hzY) hzv z hzf hzY rfl
      exact Or.inr ⟨(leftFace_eq_of_side_eq hz hX).symm.trans hzX,
        (leftFace_eq_of_side_eq (hz.trans h) hX).symm.trans hzX⟩
    · push Not at hband
      exact Or.inl (leftFace_eq_of_side_eq h fun z hz hzf => hband z hz hzf)
  have hconstv : ∀ x y, D.side x = D.side y → D.side x ≠ O → D.circleAt x = v →
      ∀ P, D.leftFace (part P) x = D.leftFace (part P) y := fun x y h hxO hxv P =>
    leftFace_eq_of_side_eq h fun z hz hzf hzP => hxO (hz ▸ (h1 z i₀ hzf hif (hsub _ hzP) hiS
      ((circleAt_eq_of_side_eq hz).trans (hxv.trans (hI i₀ hi₀I).2.symm))).trans (hI i₀ hi₀I).1)
  have hconst : ∀ P x y, D.side x = D.side y → D.circleAt x ≠ v → x.1 ∈ part P →
      D.leftFace (part !P) x = D.leftFace (part !P) y := fun P x y h hxv hxP => by
    refine leftFace_eq_of_side_eq h fun z hz hzf hzP => ?_
    have hzc : D.circleAt z = D.circleAt x := circleAt_eq_of_side_eq hz
    cases P
    · exact Bool.false_ne_true ((hmem hxP).2.2
        (hsep (hsub _ hzP) (hsub _ hxP) hzc (hzc ▸ hxv) ((hmem hzP).2.1 rfl)))
    · exact Bool.false_ne_true ((hmem hzP).2.2
        (hsep (hsub _ hxP) (hsub _ hzP) hzc.symm hxv ((hmem hxP).2.1 rfl)))
  have heqX : ∀ x y, D.leftFace (part true) x = fX → D.leftFace (part true) y = fX →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable false (D.transfer (part false) x y) := fun x y hx hy => by
    rw [hev, hev, hx, hy]; simp [transfer, syllable]
  have heqY : ∀ x y, D.leftFace (part false) x = D.leftFace (part false) y →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable true (D.transfer (part true) x y) := fun x y hy => by
    rw [hev, hev, hy]; simp [transfer, syllable, mul_assoc]
  have hboth : ∀ x y, (D.leftFace (part false) x = D.leftFace (part false) y ∨
        (D.leftFace (part true) x = fX ∧ D.leftFace (part true) y = fX)) →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
          syllable true (D.transfer (part true) x y) *
            syllable false (D.transfer (part false) x y) ∧
        ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
          syllable false (D.transfer (part false) x y) *
            syllable true (D.transfer (part true) x y) := fun x y h => by
    rcases h with h | ⟨hx, hy⟩
    · simp only [heqY x y h, transfer_eq_one_iff.2 h, map_one, mul_one, one_mul, and_self]
    · simp only [heqX x y hx hy, transfer_eq_one_iff.2 (hx.trans hy.symm), map_one, mul_one,
        one_mul, and_self]
  have hsame : ∀ x y P, D.side x = D.side y →
      (D.leftFace (part false) x = D.leftFace (part false) y ∨
        (D.leftFace (part true) x = fX ∧ D.leftFace (part true) y = fX)) →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable P (D.transfer (part P) x y) * syllable (!P) (D.transfer (part !P) x y) := by
    intro x y P hxy' h
    have both := hboth x y h
    cases P
    · exact both.2
    · exact both.1
  have hxy : ∀ x y, D.side x = D.side y →
      (D.leftFace (part false) x = fY ∧ D.leftFace (part true) y = fX) →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable true (D.transfer (part true) x y) * syllable false (D.transfer (part false) x y) :=
    fun x y _ h => by
      rw [hev, hev, h.1, h.2]; simp [transfer, syllable, h.1, h.2, mul_assoc]
  have hyx : ∀ x y, D.side x = D.side y →
      (D.leftFace (part true) x = fX ∧ D.leftFace (part false) y = fY) →
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable false (D.transfer (part false) x y) * syllable true (D.transfer (part true) x y) :=
    fun x y _ h => by
      rw [hev, hev, h.1, h.2]; simp [transfer, syllable, h.1, h.2, mul_assoc]
  refine ⟨⟨part, hsub, fun c hc => ?_, v, ev, fun P x y h hx => ?_, fun P x y h hy => ?_, hconst,
    fun P q x y hxq hyq hx hy hne => ?_, fun P x y h hx hy hne q hq => ?_,
    fun P x y hc hx hy => ?_⟩, fun P => Finset.card_lt_card ?_⟩
  · by_cases hX : inX c
    · exact ⟨true, hmem' _ hc (by simpa using hX)⟩
    · exact ⟨false, hmem' _ hc (by simpa using hX)⟩
  · by_cases hxO : D.side x = O
    swap; · exact hsame x y P h (hoff x y h hxO)
    cases P
    · have h1 := hpureY x hxO hx
      rcases hpure y (h ▸ hxO) with h2 | h2
      · exact hyx x y h ⟨h1, h2⟩
      · exact hsame x y _ h (Or.inr ⟨h1, h2⟩)
    · have h1 := hpureX x hxO hx
      rcases hpure y (h ▸ hxO) with h2 | h2
      · exact hsame x y _ h (Or.inl (h1.trans h2.symm))
      · exact hxy x y h ⟨h1, h2⟩
  · by_cases hxO : D.side x = O
    swap
    · have := hsame x y (!P) h (hoff x y h hxO)
      rwa [Bool.not_not] at this
    cases P
    · have h2 := hpureY y (h ▸ hxO) hy
      rcases hpure x hxO with h1 | h1
      · exact hxy x y h ⟨h1, h2⟩
      · exact (hboth x y (Or.inr ⟨h1, h2⟩)).1
    · have h2 := hpureX y (h ▸ hxO) hy
      rcases hpure x hxO with h1 | h1
      · exact (hboth x y (Or.inl (h1.trans h2.symm))).2
      · exact hyx x y h ⟨h1, h2⟩
  · by_cases hqO : D.side q = O
    · cases P
      · have hb := hpureX y (hyq.trans hqO) hy
        rcases hpure q hqO with hq | hq
        · exact absurd (hq.trans hb.symm) hne
        · exact hq.trans (hpureY x (hxq.trans hqO) hx).symm
      · have hb := hpureY y (hyq.trans hqO) hy
        rcases hpure q hqO with hq | hq
        · exact hq.trans (hpureX x (hxq.trans hqO) hx).symm
        · exact absurd (hq.trans hb.symm) hne
    · by_cases hqv : D.circleAt q = v
      · exact absurd (hconstv q y hyq.symm hqO hqv P) hne
      · have := hconst (!P) y q hyq ((circleAt_eq_of_side_eq hyq) ▸ hqv) hy
        rw [Bool.not_not] at this
        exact absurd this.symm hne
  · by_cases hxO : D.side x = O
    · cases P
      · exact absurd ((hpureY x hxO hx).trans (hpureY y (h ▸ hxO) hy).symm) hne
      · exact absurd ((hpureX x hxO hx).trans (hpureX y (h ▸ hxO) hy).symm) hne
    · by_cases hxv : D.circleAt x = v
      · exact absurd (hconstv x y h hxO hxv _) hne
      · exact absurd (hconst P x y h hxv hx) hne
  · by_contra hxv
    cases P
    · exact Bool.false_ne_true ((hmem hx).2.2
        (hsep (hsub _ hy) (hsub _ hx) hc.symm (hc ▸ hxv) ((hmem hy).2.1 rfl)))
    · exact Bool.false_ne_true ((hmem hy).2.2
        (hsep (hsub _ hx) (hsub _ hy) hc hxv ((hmem hx).2.1 rfl)))
  · refine ⟨hsub P, fun hS => ?_⟩
    cases P
    · exact Bool.false_ne_true ((hmem (hS hiS)).2.2 ((hXI i₀ hif hiS (hI i₀ hi₀I).1).2 hi₀I))
    · obtain ⟨⟨j, hj1, hj2, hj⟩, -⟩ := (hXI w hwf hwS hw).1 ((hmem (hS hwS)).2.1 rfl)
      exact hwI j hj1 hj2 hj

end Canon.UnorientedDiagram

end
