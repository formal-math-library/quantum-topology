import Canon.Other.Proofs.Lemmas.Floer.Grid.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Families of curves given column by column

A piece of curve is given for every column, joined smoothly to the piece of the following column.
Along the components these pieces form closed curves. A family of such pieces which are regular
and meet nowhere is an isotopy of links.
-/

noncomputable section

open Real Set Filter Function
open scoped ContDiff Topology

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The closed curve along a component with the given piece in each column. -/
def unitCurve (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (c : G.Component) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  P (G.columnAt (Quotient.out c) ((minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * t))
    (Int.fract ((minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * t))

/-- A family, over the unit interval, of pieces for the columns: the piece of a column goes on
along `C` past its end, as does the piece of the following column before its beginning. -/
structure IsUnitFamily (P C : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i p, p.1 ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ ∞ (P i) p
  smooth_joint : ∀ i p, p.1 ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ ∞ (C i) p
  after : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Ico (0 : ℝ) (1 / 2), P i (u, 1 + ε) = C i (u, ε)
  before : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Ioc (-(1 / 2) : ℝ) 0,
    P (G.componentPerm i) (u, ε) = C i (u, ε)
  injective : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ f ∈ Ico (0 : ℝ) 1, ∀ g ∈ Ico (0 : ℝ) 1,
    P i (u, f) = P j (u, g) → i = j ∧ f = g
  regular : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ f ∈ Ico (0 : ℝ) 1, deriv (fun t => P i (u, t)) f ≠ 0

namespace IsUnitFamily

variable {G} {P C : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The member of a family along a component, the parameter kept in the unit interval. -/
private def member (G : GridDiagram n) (P : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (b : Fin n)
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  P (G.columnAt b p.2) (smoothTransition p.1, Int.fract p.2)

/-- The two pieces round a whole unit of time, as one formula. -/
private def joint (G : GridDiagram n) (P C : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  P i (smoothTransition p.1, 1 + p.2) + P (G.componentPerm i) (smoothTransition p.1, p.2) -
    C i (smoothTransition p.1, p.2)

private lemma mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

private lemma contDiff_clamp : ContDiff ℝ ∞ fun u : ℝ => smoothTransition u :=
  smoothTransition.contDiff

private lemma member_eq_joint (hP : G.IsUnitFamily P C) (b : Fin n) (m : ℤ) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo ((m : ℝ) - 1 / 2) (m + 1 / 2)) :
    member G P b p = joint G P C ((G.componentPerm ^ (m - 1)) b) (p.1, p.2 - m) := by
  obtain ⟨h₁, h₂⟩ := hp
  have hcol : G.componentPerm ((G.componentPerm ^ (m - 1)) b) = (G.componentPerm ^ m) b := by
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  rcases lt_or_ge p.2 (m : ℝ) with hlt | hge
  · have hfl : ⌊p.2⌋ = m - 1 := Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith)
    have hfr : Int.fract p.2 = 1 + (p.2 - m) := by rw [Int.fract, hfl]; push_cast; ring
    simp only [member, joint, columnAt, hfl, hfr, hP.before _ _ (mem p.1) (p.2 - m)
      ⟨by linarith, by linarith⟩]
    simp
  · have hfl : ⌊p.2⌋ = m := Int.floor_eq_iff.2 ⟨hge, by linarith⟩
    have hfr : Int.fract p.2 = p.2 - m := by rw [Int.fract, hfl]
    simp only [member, joint, columnAt, hfl, hfr, hP.after _ _ (mem p.1) (p.2 - m)
      ⟨by linarith, by linarith⟩, hcol]
    simp

private lemma member_eq_piece (b : Fin n) (m : ℤ) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ico (m : ℝ) (m + 1)) :
    member G P b p = P ((G.componentPerm ^ m) b) (smoothTransition p.1, p.2 - m) := by
  have hfl : ⌊p.2⌋ = m := Int.floor_eq_iff.2 ⟨hp.1, hp.2⟩
  simp only [member, columnAt, Int.fract, hfl]

private lemma contDiff_member (hP : G.IsUnitFamily P C) (b : Fin n) :
    ContDiff ℝ ∞ (member G P b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hs : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => (smoothTransition q.1, c + q.2) := fun c =>
    (contDiff_clamp.comp contDiff_fst).prodMk (contDiff_const.add contDiff_snd)
  by_cases h : p.2 = ⌊p.2⌋
  · have hj : ∀ i, ContDiff ℝ ∞ (joint G P C i) := fun i => by
      rw [contDiff_iff_contDiffAt]
      intro q
      have h₀ : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => (smoothTransition r.1, r.2)) q :=
        ((contDiff_clamp.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
      exact (((hP.smooth _ _ (mem q.1)).comp q (hs 1).contDiffAt).add
        ((hP.smooth _ _ (mem q.1)).comp q h₀)).sub ((hP.smooth_joint _ _ (mem q.1)).comp q h₀)
    refine ContDiffAt.congr_of_eventuallyEq
      (f := fun q : ℝ × ℝ => joint G P C ((G.componentPerm ^ (⌊p.2⌋ - 1)) b) (q.1, q.2 - ⌊p.2⌋))
      ((hj _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (show ((⌊p.2⌋ : ℤ) : ℝ) - 1 / 2 < p.2 by linarith) (show p.2 < ⌊p.2⌋ + 1 / 2 by linarith))]
      with q hq
    exact hP.member_eq_joint b _ hq
  · refine ContDiffAt.congr_of_eventuallyEq
      (f := fun q : ℝ × ℝ => P ((G.componentPerm ^ ⌊p.2⌋) b)
        (smoothTransition q.1, q.2 - ⌊p.2⌋))
      ((hP.smooth _ _ (mem p.1)).comp (f := fun q : ℝ × ℝ => (smoothTransition q.1,
        q.2 - (⌊p.2⌋ : ℝ))) p
        ((contDiff_clamp.comp contDiff_fst).prodMk
          (contDiff_snd.sub contDiff_const)).contDiffAt) ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (lt_of_le_of_ne (Int.floor_le p.2) (Ne.symm h)) (Int.lt_floor_add_one p.2))] with q hq
    exact member_eq_piece b _ (Ioo_subset_Ico_self hq)

private lemma deriv_member_ne_zero (hP : G.IsUnitFamily P C) (b : Fin n) (u s : ℝ) :
    deriv (fun t => member G P b (u, t)) s ≠ 0 := by
  set m : ℤ := ⌊s⌋
  set i := (G.componentPerm ^ m) b
  set v := smoothTransition u
  have hf : s - m ∈ Ico (0 : ℝ) 1 := ⟨by linarith [Int.floor_le s],
    by linarith [Int.lt_floor_add_one s]⟩
  have hd : HasDerivAt (fun t => P i (v, t)) (deriv (fun t => P i (v, t)) (s - m)) (s - m) :=
    (((hP.smooth i (v, s - m) (mem u)).differentiableAt (by simp)).comp (s - m)
      (differentiableAt_const v |>.prodMk differentiableAt_id)).hasDerivAt
  have hd' : HasDerivWithinAt (fun t => member G P b (u, t))
      (deriv (fun t => P i (v, t)) (s - m)) (Ici s) s := by
    refine ((HasDerivAt.scomp s hd ((hasDerivAt_id' s).sub_const (m : ℝ))).hasDerivWithinAt
      |>.congr_of_eventuallyEq ?_ ?_).congr_deriv (one_smul _ _)
    · filter_upwards [inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds (Int.lt_floor_add_one s))]
        with t ht
      exact member_eq_piece (p := (u, t)) b m ⟨(Int.floor_le s).trans ht.1, ht.2⟩
    · exact member_eq_piece (p := (u, s)) b m ⟨Int.floor_le s, Int.lt_floor_add_one s⟩
  have hfull := (((hP.contDiff_member b).comp (f := fun t : ℝ => (u, t))
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
  rw [show deriv (fun t => member G P b (u, t)) s = deriv (fun t => P i (v, t)) (s - m) from
    (uniqueDiffWithinAt_Ici s).eq_deriv _ hfull.hasDerivWithinAt hd']
  exact hP.regular v (mem u) i _ hf

private lemma member_clamp (b : Fin n) (u : ℝ) (c : G.Component) (t : ℝ)
    (hb : b = Quotient.out c) :
    member G P b (u, (minimalPeriod G.componentPerm b : ℝ) * t) =
      G.unitCurve (fun i f => P i (smoothTransition u, f)) c t := by
  subst hb; rfl

/-- Each member of a family forms a link. -/
theorem exists_link (hP : G.IsUnitFamily P C) (u : ℝ) :
    ∃ (L : Link) (e : G.Component ≃ Fin L.numComponents),
      ∀ c t, L.curve (e c) t = G.unitCurve (fun i f => P i (smoothTransition u, f)) c t := by
  let γ : G.Component → ℝ → EuclideanSpace ℝ (Fin 3) := fun c t =>
    member G P (Quotient.out c) (u, (minimalPeriod G.componentPerm (Quotient.out c) : ℝ) * t)
  let e := Fintype.equivFin G.Component
  refine ⟨{ numComponents := Fintype.card G.Component
            curve := fun k => γ (e.symm k)
            smooth := fun k => (hP.contDiff_member _).comp
              (contDiff_const.prodMk (contDiff_const.mul contDiff_id))
            periodic := fun k t => ?_
            deriv_ne_zero := fun k t => ?_
            eq_imp := fun k l s t h => ?_ }, e, fun c t => by
              change γ (e.symm (e c)) t = _
              rw [Equiv.symm_apply_apply]
              rfl⟩
  · set b := Quotient.out (e.symm k)
    have hfix := G.componentPerm_zpow_minimalPeriod b
    set N := minimalPeriod G.componentPerm b
    have hN : (N : ℝ) * (t + 1) = (N : ℝ) * t + ((N : ℤ) : ℝ) := by push_cast; ring
    show member G P b (u, (N : ℝ) * (t + 1)) = member G P b (u, (N : ℝ) * t)
    simp only [member, columnAt, hN, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add,
      Equiv.Perm.mul_apply, hfix]
  · set b := Quotient.out (e.symm k)
    have h := (((hP.contDiff_member b).comp (f := fun r : ℝ => (u, r))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt.scomp t
      ((hasDerivAt_id' t).const_mul (minimalPeriod G.componentPerm b : ℝ))
    rw [show γ (e.symm k) = ((member G P b) ∘ fun r : ℝ => (u, r)) ∘
      fun y => (minimalPeriod G.componentPerm b : ℝ) * y from rfl, h.deriv]
    refine smul_ne_zero ?_ (hP.deriv_member_ne_zero b u _)
    have := G.minimalPeriod_pos b
    positivity
  · obtain ⟨hcol, hfr⟩ := hP.injective _ (mem u) _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
    obtain ⟨hc, hk⟩ := G.eq_of_columnAt_eq_of_fract_eq hcol hfr
    exact ⟨e.symm.injective hc, hk⟩

/-- An ambient isotopy carries one end of a family onto the other, parameter by parameter. -/
theorem exists_ambientIsotopy (hP : G.IsUnitFamily P C) :
    ∃ ψ : AmbientIsotopy, ∀ c t, ψ.toFun 1 (G.unitCurve (fun i f => P i (0, f)) c t) =
      G.unitCurve (fun i f => P i (1, f)) c t := by
  let e := Fintype.equivFin G.Component
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family
    (H := fun k u t => member G P (Quotient.out (e.symm k))
      (u, (minimalPeriod G.componentPerm (Quotient.out (e.symm k)) : ℝ) * t))
    (fun k => (hP.contDiff_member _).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))) (a := 0) (b := 1)
    fun u _ => by
      obtain ⟨L, eL, hL⟩ := hP.exists_link u
      exact ⟨L, e.symm.trans eL, fun k => funext fun t => hL _ t⟩
  refine ⟨ψ, fun c t => ?_⟩
  simpa only [e.symm_apply_apply, member_clamp _ _ _ _ rfl, smoothTransition.zero,
    smoothTransition.one] using hψ (e c) t

/-- The ends of a family are isotopic links. -/
theorem isIsotopic (hP : G.IsUnitFamily P C) {L₀ L₁ : Link}
    (e₀ : G.Component ≃ Fin L₀.numComponents) (e₁ : G.Component ≃ Fin L₁.numComponents)
    (h₀ : ∀ c t, L₀.curve (e₀ c) t = G.unitCurve (fun i f => P i (0, f)) c t)
    (h₁ : ∀ c t, L₁.curve (e₁ c) t = G.unitCurve (fun i f => P i (1, f)) c t) :
    L₀.IsIsotopic L₁ := by
  obtain ⟨ψ, hψ⟩ := hP.exists_ambientIsotopy
  refine ⟨e₀.symm.trans e₁, ψ, fun _ => .id, fun j t => ?_⟩
  rw [← e₀.apply_symm_apply j, h₀, hψ]
  simp [h₁, CircleReparam.id]

end IsUnitFamily

end Canon.GridDiagram
