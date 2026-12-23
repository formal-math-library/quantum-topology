/-
A summand of an exact surface is exact.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Switched
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TwinStep

/-!
# Summands of exact surfaces

Let the surface of `x` be exact in a space with exact cocycles modulo two, let no trace of the
crossing curves of a naming close up, and let twins lie in different components.  Then the
surface of the first summand is exact: a cocycle on it, with no value on the other summand,
extends over the crossings to the regions of `x`, so it is the difference of a function of the
regions, and as the patches form a forest straight ahead, a value for each patch makes this
function the same straight ahead.

## Main results

* `NormalSurfaces.Haken.Naming.isExactSurface_summand`: the summand is exact.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

namespace Naming

variable {τ : Type} {x y : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

variable {N}

/-- The change of the face is not the change of the end. -/
theorem sideFlip_ne_endFlip (φ : CellFlag x) : φ.sideFlip ≠ φ.endFlip := by
  intro h
  have e : φ.sideFlip.face = fourthCorner φ.face φ.corner φ.far := flagAt_face ..
  rw [congrArg CellFlag.face h] at e
  exact (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1 e.symm

omit N in
/-- The change of the tetrahedron is not the change of the end. -/
theorem sheetFlip_ne_endFlip (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (ψ : CellFlag y) : g.sheetFlip hgy ψ ≠ ψ.endFlip := fun he =>
  g.partner_ne (ψ.tetrahedron, ψ.face)
    (congrArg (fun χ : CellFlag y => (χ.tetrahedron, χ.face)) he)

/-- The odd region beside a trace is a region. -/
theorem IsTrace.isRegion_summandRegion {φ : CellFlag x} {j : ℕ} (h : N.IsTrace φ j) :
    N.IsRegion φ (summandRegion j) := by
  obtain ⟨s, t, hc⟩ := (N.isTrace_iff φ j).1 h
  exact isRegion_of_surrounds (surrounds_summandRegion hc)

/-- The odd region beside a trace, across the change of the face. -/
theorem summandRegion_traceHeight {φ : CellFlag x} {j : ℕ} (h : N.IsTrace φ j) :
    summandRegion (traceHeight φ (N.total φ) j) =
      sideHeight φ (N.total φ) (summandRegion j) := by
  have := h.isRegion.2.le_total N
  unfold summandRegion traceHeight sideHeight
  split_ifs <;> omega

variable {H : Type} [Group H]

open scoped Classical in
/-- A function of the flags of `y` at the odd regions. -/
noncomputable def summandValue (F : CellFlag y → H) (φ : CellFlag x) (h : ℕ) : H :=
  if hh : Odd h ∧ h / 2 < edgeCount y φ.edge then F (summandFlag φ h hh.2) else 1

/-- The difference of such a function across the change of the end. -/
noncomputable def summandStep (F : CellFlag y → H) (φ : CellFlag x) (h : ℕ) : H :=
  (summandValue F φ h)⁻¹ * summandValue F φ.endFlip h

/-- The difference across the change of the end, when `b` is `a` with the end changed. -/
noncomputable def endDifference (F : CellFlag y → H) (a b : CellFlag y) : H :=
  open scoped Classical in if b = a.endFlip then (F a)⁻¹ * F b else 1

/-- Regions between the piece and the arc, and across the change of the end. -/
theorem isRegion_endFlip {φ : CellFlag x} {h : ℕ} (hs : Surrounds φ N.piece N.arc h) :
    N.IsRegion φ h ∧ N.IsRegion φ.endFlip h := by
  have h' := isRegion_of_endStep (p := (φ, h)) (q := (φ.endFlip, h)) ⟨hs, rfl⟩
  dsimp only at h'
  exact h'

/-- The value at an odd region. -/
theorem summandValue_of_odd (F : CellFlag y → H) {φ : CellFlag x} {h : ℕ} (ho : Odd h)
    (hh : h / 2 < edgeCount y φ.edge) : summandValue F φ h = F (summandFlag φ h hh) :=
  dif_pos ⟨ho, hh⟩

/-- The value at an even region. -/
theorem summandValue_of_not_odd (F : CellFlag y → H) (φ : CellFlag x) {h : ℕ} (ho : ¬Odd h) :
    summandValue F φ h = 1 :=
  dif_neg fun hh => ho hh.1

/-- The values at a region and across the change of the end. -/
theorem summandStep_eq (hy : N.IsSummand y) (F : CellFlag y → H) {φ : CellFlag x} {h : ℕ}
    (hs : Surrounds φ N.piece N.arc h) (ho : Odd h) (hh : h / 2 < edgeCount y φ.edge) :
    summandStep F φ h = (F (summandFlag φ h hh))⁻¹ * F (summandFlag φ h hh).endFlip := by
  rw [summandStep, summandValue_of_odd F ho hh,
    summandValue_of_odd F ho (hy.half_lt (isRegion_endFlip hs).2 ho),
    summandFlag_endFlip hy hs ho hh]

/-- The value does not see the change of the face. -/
theorem summandValue_sideFlip (hy : N.IsSummand y) {F : CellFlag y → H}
    (hF : ∀ ψ, F ψ.sideFlip = F ψ) {φ : CellFlag x} {h : ℕ}
    (hs : Surrounds φ N.piece N.point h) :
    summandValue F φ.sideFlip (sideHeight φ (N.total φ) h) = summandValue F φ h := by
  have hstep : N.SideStep (φ, h) (φ.sideFlip, sideHeight φ (N.total φ) h) := ⟨hs, rfl⟩
  obtain ⟨hr, hr'⟩ := isRegion_of_sideStep hstep
  dsimp only at hr hr'
  have hpar := N.odd_iff_of_patch (p := (φ, h)) (q := (φ.sideFlip, sideHeight φ (N.total φ) h))
    (.rel _ _ (Or.inr (Or.inl hstep)))
  dsimp only at hpar
  by_cases ho : Odd h
  · rw [summandValue_of_odd F ho (hy.half_lt hr ho),
      summandValue_of_odd F (hpar.1 ho) (hy.half_lt hr' (hpar.1 ho)),
      summandFlag_sideFlip hy ho (hy.half_lt hr ho), hF]
  · rw [summandValue_of_not_odd F _ ho, summandValue_of_not_odd F _ fun h => ho (hpar.2 h)]

variable (hy : N.IsSummand y)
  (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) {F : CellFlag y → H}
include hy hgy

/-- The difference does not see the change of the tetrahedron at the height of the arc. -/
theorem summandStep_sheetFlip
    (hF : ∀ ψ, (F (g.sheetFlip hgy ψ))⁻¹ * F (g.sheetFlip hgy ψ).endFlip =
      (F ψ)⁻¹ * F ψ.endFlip) (φ : CellFlag x) :
    summandStep F (g.sheetFlip hx φ) (flagHeight N.arc φ) =
      summandStep F φ (flagHeight N.arc φ) := by
  obtain ⟨ha, -⟩ := N.flagHeight_arc_sheetFlip φ
  have hs := (surrounds_self φ N.piece N.arc).2
  have hs' : Surrounds (g.sheetFlip hx φ) N.piece N.arc (flagHeight N.arc φ) := by
    rw [← ha]
    exact (surrounds_self _ N.piece N.arc).2
  by_cases ho : Odd (flagHeight N.arc φ)
  · have hh := hy.half_lt (isRegion_endFlip hs).1 ho
    have hh' := hy.half_lt (isRegion_endFlip hs').1 ho
    rw [summandStep_eq hy F hs ho hh, summandStep_eq hy F hs' ho hh',
      summandFlag_sheetFlip hgy hh hh', hF]
  · simp only [summandStep, summandValue_of_not_odd F _ ho]

/-- **A function of the regions** with the differences of `F` across the changes of the end at
the odd regions, and none across the other changes. -/
theorem exists_summandPotential
    (hex : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hinf : ∀ p, N.IsTrace p.1 p.2 → {q | N.traceSetoid p q}.Infinite)
    (hF₁ : ∀ ψ, F ψ.sideFlip = F ψ)
    (hF₂ : ∀ ψ, (F (g.sheetFlip hgy ψ))⁻¹ * F (g.sheetFlip hgy ψ).endFlip =
      (F ψ)⁻¹ * F ψ.endFlip) :
    ∃ q : CellFlag x → ℕ → H,
      (∀ φ h, Surrounds φ N.piece N.arc h → q φ.endFlip h = q φ h * summandStep F φ h) ∧
      (∀ φ h, Surrounds φ N.piece N.point h →
        q φ.sideFlip (sideHeight φ (N.total φ) h) = q φ h) ∧
      ∀ φ h, Surrounds φ N.arc N.point h → q (g.sheetFlip hx φ) h = q φ h := by
  obtain ⟨μ, hμe, hμs, hμt⟩ := N.exists_tracePotential hinf (summandStep F) fun φ j _ => by
    simp only [summandStep, show φ.endFlip.endFlip = φ from (g.isFlagSurface hx).invol₀ φ,
      mul_inv_rev, inv_inv]
  let lam : CellFlag x → ℕ → H := fun φ j => if j % 2 = 0 then μ φ j else (μ φ j)⁻¹
  obtain ⟨q, hqe, hqs, hqt, -⟩ := N.exists_regionPotential hex lam (summandStep F)
    (fun φ => summandValue F φ (flagHeight N.piece φ))
    (fun φ j hj hj' => by
      have h := hμs φ j (crossesSide_of_surrounds hj hj')
      have hT := (isRegion_of_surrounds (N := N) (a := 0) (b := 2) hj').le_total N
      refine ⟨fun hcor => ?_, fun hcor => ?_⟩
      · rw [traceHeight, if_pos hcor] at h
        simp only [lam, h]
      · rw [traceHeight, if_neg hcor, show 2 * N.total φ - (j + 1) = 2 * N.total φ - 1 - j by omega]
          at h
        simp only [lam, h]
        split_ifs <;> first | omega | rfl | rw [inv_inv])
    (fun φ j hj hj' => by
      simp only [lam, hμt φ j (crossesSide_of_surrounds hj hj')])
    (fun φ j hj hj' => by
      have h := hμe φ j (crossesSide_of_surrounds hj hj')
      have hev : ∀ {i}, ¬Odd i → summandStep F φ i = 1 := fun hi => by
        simp only [summandStep, summandValue_of_not_odd F _ hi, inv_one, one_mul]
      simp only [lam]
      by_cases hj₀ : j % 2 = 0
      · rw [if_pos hj₀, if_pos hj₀, h,
          show summandRegion j = j + 1 by unfold summandRegion; omega,
          hev (show ¬Odd j by rw [Nat.odd_iff]; omega), one_mul]
      · rw [if_neg hj₀, if_neg hj₀, h, show summandRegion j = j by unfold summandRegion; omega,
          hev (show ¬Odd (j + 1) by rw [Nat.odd_iff]; omega), mul_one, mul_inv_rev,
          mul_inv_cancel_left])
    (summandStep_sheetFlip hy hgy hF₂)
    (fun φ => by
      rw [(N.flagHeight_piece_sideFlip φ).1]
      exact summandValue_sideFlip hy hF₁ (surrounds_self φ N.piece N.point).1)
    fun φ => by rw [(N.flagHeight_piece_endFlip φ).1]; rfl
  exact ⟨q, hqe, hqs, hqt⟩

variable {q : CellFlag x → ℕ → H}

/-- The values beside a trace change along a step by the difference of `F`. -/
theorem TraceStep.eq_mul_endDifference
    (hqe : ∀ φ h, Surrounds φ N.piece N.arc h → q φ.endFlip h = q φ h * summandStep F φ h)
    (hqs : ∀ φ h, Surrounds φ N.piece N.point h →
      q φ.sideFlip (sideHeight φ (N.total φ) h) = q φ h)
    (hqt : ∀ φ h, Surrounds φ N.arc N.point h → q (g.sheetFlip hx φ) h = q φ h)
    {p r : CellFlag x × ℕ} (h : N.TraceStep p r)
    (h₁ : summandRegion p.2 / 2 < edgeCount y p.1.edge)
    (h₂ : summandRegion r.2 / 2 < edgeCount y r.1.edge) :
    q r.1 (summandRegion r.2) = q p.1 (summandRegion p.2) *
      endDifference F (summandFlag p.1 _ h₁) (summandFlag r.1 _ h₂) := by
  obtain ⟨φ, j⟩ := p
  have ht := h.isTrace.1
  dsimp only at ht h₁ ⊢
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> dsimp only at hc h₂ ⊢
  · have hs := surrounds_summandRegion hc
    have ho := odd_summandRegion j
    rw [hqe φ _ hs, summandFlag_endFlip hy hs ho h₁ h₂, summandStep_eq hy F hs ho h₁,
      endDifference, if_pos rfl]
  · have hs := surrounds_summandRegion hc
    have e₁ := summandRegion_traceHeight ht
    simp only [e₁] at h₂ ⊢
    rw [hqs φ _ hs, summandFlag_sideFlip hy (odd_summandRegion j) h₁ h₂, endDifference,
      if_neg, mul_one]
    exact sideFlip_ne_endFlip _
  · rw [hqt φ _ (surrounds_summandRegion hc), summandFlag_sheetFlip hgy h₁ h₂, endDifference,
      if_neg, mul_one]
    exact sheetFlip_ne_endFlip hgy _

/-- **A value for every patch** that makes the function of the regions the same straight ahead. -/
theorem exists_patchValue
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hne : ∀ p : CellFlag x × ℕ, N.IsTrace p.1 p.2 →
      ¬flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (N.twin p).1 p.1)
    (hqe : ∀ φ h, Surrounds φ N.piece N.arc h → q φ.endFlip h = q φ h * summandStep F φ h)
    (hqs : ∀ φ h, Surrounds φ N.piece N.point h →
      q φ.sideFlip (sideHeight φ (N.total φ) h) = q φ h)
    (hqt : ∀ φ h, Surrounds φ N.arc N.point h → q (g.sheetFlip hx φ) h = q φ h) :
    ∃ C : N.PatchClass → H, ∀ p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2},
      C (N.traceEnd p true) * q p.1.1 (summandRegion p.1.2) =
        C (N.traceEnd ⟨N.twin p.1, N.isTrace_twin p.2⟩ true) *
          q (N.twin p.1).1 (summandRegion (N.twin p.1).2) := by
  let v : CellFlag x × ℕ → H := fun p => q p.1 (summandRegion p.2)
  let c : CellFlag x × ℕ → H := fun p => v p * (v (N.twin p))⁻¹
  have hflag : ∀ p : CellFlag x × ℕ, N.IsTrace p.1 p.2 →
      summandRegion p.2 / 2 < edgeCount y p.1.edge :=
    fun p hp => hy.half_lt hp.isRegion_summandRegion (odd_summandRegion _)
  have hc : ∀ p r, N.traceSetoid p r → c p = c r := by
    intro p r h
    induction h with
    | rel p r h =>
      have h' := h.twin
      have hp := N.summandFlag_twin hy h.isTrace.1 (hflag p h.isTrace.1) (hflag _ h'.isTrace.1)
      have hr := N.summandFlag_twin hy h.isTrace.2 (hflag r h.isTrace.2) (hflag _ h'.isTrace.2)
      simp only [c, v]
      rw [h.eq_mul_endDifference hy hgy hqe hqs hqt (hflag p h.isTrace.1) (hflag r h.isTrace.2),
        h'.eq_mul_endDifference hy hgy hqe hqs hqt (hflag _ h'.isTrace.1) (hflag _ h'.isTrace.2),
        hp, hr, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨T, hT⟩ := (N.switched hexact hsurf hne).exists_straightForest
  obtain ⟨C, hC⟩ := T.exists_potential fun e => c (N.lineTrace e.1 false).1
  rw [hT] at hC
  have hline : ∀ ℓ k, C (N.traceEnd (N.lineTrace ℓ (!k)) true) =
      C (N.traceEnd (N.lineTrace ℓ k) true) * c (N.lineTrace ℓ k).1 := by
    intro ℓ k
    have h : C (N.traceEnd (N.lineTrace ℓ true) true) =
        C (N.traceEnd (N.lineTrace ℓ false) true) * c (N.lineTrace ℓ false).1 := hC (ℓ, true)
    cases k
    · exact h
    · have e : c (N.lineTrace ℓ true).1 = (c (N.lineTrace ℓ false).1)⁻¹ := by
        simp only [c, twin_lineTrace, Bool.not_true, Bool.not_false, mul_inv_rev, inv_inv]
      rw [Bool.not_true, h, e, mul_inv_cancel_right]
  refine ⟨C, fun p => ?_⟩
  obtain ⟨k, hk, hk'⟩ := N.exists_linePend p
  have h := hline (Quotient.mk _ p) k
  rw [N.traceEnd_congr (q := ⟨N.twin p.1, N.isTrace_twin p.2⟩) hk' true,
    N.traceEnd_congr (q := p) hk true, hc _ _ hk] at h
  rw [h]
  simp only [c, v, mul_assoc, inv_mul_cancel, mul_one]

omit hy hgy

/-- **A summand of an exact surface is exact**, when the space is exact modulo two, no trace
closes up and twins lie in different components. -/
theorem isExactSurface_summand (hy : N.IsSummand y)
    (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c → IsExactCocycle g c)
    (hsurf : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (hne : ∀ p : CellFlag x × ℕ, N.IsTrace p.1 p.2 →
      ¬flagSetoid (endPerm x) (sidePerm x) (g.sheetPerm hx) (N.twin p).1 p.1)
    (hinf : ∀ p, N.IsTrace p.1 p.2 → {q | N.traceSetoid p q}.Infinite) :
    IsExactSurface (endPerm y) (sidePerm y) (g.sheetPerm hgy) := by
  classical
  intro H _ F hF₁ hF₂
  simp only [endPerm_apply, sidePerm_apply, sheetPerm_apply] at hF₁ hF₂
  obtain ⟨q, hqe, hqs, hqt⟩ := exists_summandPotential hy hgy hsurf hinf hF₁ hF₂
  obtain ⟨C, hC⟩ := exists_patchValue hy hgy hexact hsurf hne hqe hqs hqt
  let Q : CellFlag x → ℕ → H := fun φ h =>
    if hr : N.IsRegion φ h then C (Quotient.mk _ ⟨(φ, h), hr⟩) * q φ h else 1
  have hpair : ∀ (p : {p : CellFlag x × ℕ // N.IsTrace p.1 p.2}),
      Q p.1.1 (summandRegion p.1.2) = C (N.traceEnd p true) * q p.1.1 (summandRegion p.1.2) := by
    intro p
    have e : (p.1.1, summandRegion p.1.2) = traceSide p.1 true := by
      refine Prod.ext rfl ?_
      unfold traceSide summandRegion
      dsimp only
      rcases Nat.mod_two_eq_zero_or_one p.1.2 with h | h <;> simp [h] <;> omega
    refine (dif_pos p.2.isRegion_summandRegion).trans (congrArg (C · * _) ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext e)
  have hQ : ∀ φ c (ht : N.IsTrace φ (2 * c)), Q φ (2 * c + 1) =
      Q (N.upperRegion φ c (N.index_add_one_lt ht)).1
        (N.upperRegion φ c (N.index_add_one_lt ht)).2 := by
    intro φ c ht
    have h := (hpair ⟨(φ, 2 * c), ht⟩).trans ((hC ⟨(φ, 2 * c), ht⟩).trans
      (hpair ⟨N.twin (φ, 2 * c), N.isTrace_twin (p := (φ, 2 * c)) ht⟩).symm)
    have e : ((N.twin (φ, 2 * c)).1, summandRegion (N.twin (φ, 2 * c)).2) =
        N.upperRegion φ c (N.index_add_one_lt ht) := by
      rw [N.twin_even ht]
      refine Prod.ext rfl ?_
      unfold upperTwin upperRegion summandRegion
      dsimp only
      split_ifs <;> omega
    dsimp only at h
    rw [show summandRegion (2 * c) = 2 * c + 1 by unfold summandRegion; omega] at h
    exact h.trans (congrArg (fun r : CellFlag x × ℕ => Q r.1 r.2) e)
  choose Φp hhp hop hpp using fun ψ => exists_summandFlag_piece (N := N) hy ψ
  let P : CellFlag y → H := fun ψ => Q (Φp ψ) (flagHeight N.piece (Φp ψ))
  have hP : ∀ {φ h} (hr : N.IsRegion φ h) (ho : Odd h),
      P (summandFlag φ h (hy.half_lt hr ho)) = C (Quotient.mk _ ⟨(φ, h), hr⟩) * q φ h :=
    fun hr ho => (eq_of_summandFlag_eq hy Q hQ
      (isRegion_of_surrounds (a := 0) (b := 2) (surrounds_self _ N.piece N.point).1) hr
      (hop _) ho (hpp _)).trans (dif_pos hr)
  have hpatch : ∀ (φ : CellFlag x) (h : ℕ) (ψ : CellFlag x) (v : ℕ) (hp : N.IsRegion φ h)
      (hr : N.IsRegion ψ v),
      N.EndStep (φ, h) (ψ, v) ∨ N.SideStep (φ, h) (ψ, v) ∨ N.SheetStep (φ, h) (ψ, v) →
        C (Quotient.mk _ ⟨(ψ, v), hr⟩) = C (Quotient.mk _ ⟨(φ, h), hp⟩) :=
    fun φ h ψ v hp hr hst => congrArg C
      (Quotient.sound (s := N.regionSetoid) (Setoid.symm' N.patchSetoid (.rel _ _ hst)))
  refine ⟨P, fun ψ => ?_, fun ψ => ?_, fun ψ => ?_⟩
  · obtain ⟨φ, hh, ho, rfl⟩ := exists_summandFlag_piece (N := N) hy ψ
    have hs := (surrounds_self φ N.piece N.point).1
    have hst : N.SideStep (φ, flagHeight N.piece φ)
        (φ.sideFlip, sideHeight φ (N.total φ) (flagHeight N.piece φ)) := ⟨hs, rfl⟩
    obtain ⟨hr, hr'⟩ := isRegion_of_sideStep hst
    dsimp only at hr hr'
    have hpar := N.odd_iff_of_patch (p := (φ, flagHeight N.piece φ))
      (q := (φ.sideFlip, sideHeight φ (N.total φ) (flagHeight N.piece φ)))
      (.rel _ _ (Or.inr (Or.inl hst)))
    dsimp only at hpar
    have ho' := hpar.1 ho
    rw [sidePerm_apply, ← summandFlag_sideFlip hy ho hh (hy.half_lt hr' ho'), hP hr' ho', hP hr ho,
      hpatch φ _ φ.sideFlip _ hr hr' (Or.inr (Or.inl hst)),
      hqs φ _ hs]
  · obtain ⟨φ, hh, ho, rfl⟩ := exists_summandFlag_arc (N := N) hy ψ
    have hs := (surrounds_self φ N.arc N.point).1
    have hst : N.SheetStep (φ, flagHeight N.arc φ) (g.sheetFlip hx φ, flagHeight N.arc φ) :=
      ⟨hs, rfl⟩
    obtain ⟨hr, hr'⟩ := isRegion_of_sheetStep hst
    dsimp only at hr hr'
    rw [sheetPerm_apply, ← summandFlag_sheetFlip hgy hh (hy.half_lt hr' ho), hP hr' ho, hP hr ho,
      hpatch φ _ (g.sheetFlip hx φ) _ hr hr' (Or.inr (Or.inr hst)), hqt φ _ hs]
  · obtain ⟨φ, hh, ho, rfl⟩ := exists_summandFlag_piece (N := N) hy ψ
    have hs := (surrounds_self φ N.piece N.arc).1
    have hst : N.EndStep (φ, flagHeight N.piece φ) (φ.endFlip, flagHeight N.piece φ) := ⟨hs, rfl⟩
    obtain ⟨hr, hr'⟩ := isRegion_endFlip hs
    rw [endPerm_apply, ← summandStep_eq hy F hs ho hh,
      ← summandFlag_endFlip hy hs ho hh (hy.half_lt hr' ho), hP hr' ho, hP hr ho,
      hpatch φ _ φ.endFlip _ hr hr' (Or.inl hst),
      hqe φ _ hs]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end Naming

end NormalSurfaces.Haken
