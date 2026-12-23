/-
The orientation of a plane in the kernel of a path of operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli

/-!
# Oriented planes of kernel vectors

On two independent vectors of the kernel the determinants of two framings by two equations have
the relative sign of the framings.  So for a framing with the sign `σ` between framings of the
ends, the plane of two vectors is positive exactly when `σ` times its determinant is positive.

* `FarTopology.InstantonClosed.relSign_eq_sign_planeDet`: the relative sign.
* `FarTopology.InstantonClosed.IsSwitchable.isPositivePlane_iff`: positive planes.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

section Plane

variable {U T : Type*}

/-- The determinant of the two equations of a border on the vectors `v`, `w`. -/
def planeDet (b : Border U T) (hn : b.n = 2) (v w : U) : ℝ :=
  b.Q v (Fin.cast hn.symm 0) * b.Q w (Fin.cast hn.symm 1) -
    b.Q v (Fin.cast hn.symm 1) * b.Q w (Fin.cast hn.symm 0)

variable [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- **Framings by two equations compare on the plane of the kernel**: on two independent vectors
of the kernel neither determinant vanishes and the relative sign is that of their product. -/
theorem relSign_eq_sign_planeDet (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hfm : f.m = 0) (hfn : f.n = 2) (hgm : g.m = 0) (hgn : g.n = 2)
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) {v w : U} (hv : v ∈ U0)
    (hw : w ∈ U0) (hDv : D v = 0) (hDw : D w = 0) (hind : LinearIndependent ℝ ![v, w]) :
    planeDet g hgn v w ≠ 0 ∧ relSign D U0 T0 Q0 f g =
      (SignType.sign (planeDet f hfn v w * planeDet g hgn v w) : ℤ) := by
  obtain ⟨mf, nf, ψf, Qf, Mf⟩ := f
  obtain ⟨mg, ng, ψg, Qg, Mg⟩ := g
  obtain ⟨rfl, rfl⟩ : mf = 0 ∧ nf = 2 := ⟨hfm, hfn⟩
  obtain ⟨rfl, rfl⟩ : mg = 0 ∧ ng = 2 := ⟨hgm, hgn⟩
  set f : Border U T := ⟨0, 2, ψf, Qf, Mf⟩ with hfdef
  set g : Border U T := ⟨0, 2, ψg, Qg, Mg⟩ with hgdef
  have hf' := hf.isUniquelySolvable_pad 0 (μ := 0) (ν := 2) rfl rfl
  have hg' := hg.isUniquelySolvable_pad 0 (μ := 0) (ν := 2) rfl rfl
  have hpad : ∀ (Q : U → Fin 2 → ℝ) ψ Mx (u : U) (i : Fin 2),
      Border.padQ (U := U) (T := T) ⟨0, 2, ψ, Q, Mx⟩ 2 u i = Q u i := fun Q ψ Mx u i => by
    simp [Border.padQ]; rfl
  have hlin : ∀ (b : Border U T), (IsLinearMap ℝ fun u : U0 => b.padQ 2 u) → ∀ (r s : ℝ) i,
      b.padQ 2 (r • v + s • w) i = r * b.padQ 2 v i + s * b.padQ 2 w i := fun b hb r s i => by
    have h1 := congrFun (hb.map_add (r • ⟨v, hv⟩) (s • ⟨w, hw⟩)) i
    have h2 := congrFun (hb.map_smul r ⟨v, hv⟩) i
    have h3 := congrFun (hb.map_smul s ⟨w, hw⟩) i
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3]
  have hDl : ∀ r s : ℝ, D (r • v + s • w) = 0 := fun r s => by
    have h := hD.map_add (r • ⟨v, hv⟩) (s • ⟨w, hw⟩)
    rw [hD.map_smul, hD.map_smul] at h
    simpa [hDv, hDw] using h
  have hmem : ∀ r s : ℝ, r • v + s • w ∈ U0 := fun r s =>
    U0.add_mem (U0.smul_mem r hv) (U0.smul_mem s hw)
  have hext : ∀ (r s : ℝ) (y : Fin 2 → ℝ), (∀ i, r * Qg v i + s * Qg w i = y i) →
      Border.extend D (g.padψ 0) (g.padQ 2) (g.padM 0 2) (r • v + s • w, 0) = (0, y) :=
    fun r s y hy => Prod.ext (by simp [Border.extend, hDl]) (funext fun i => by
      simp only [Border.extend, Matrix.mulVec_zero, add_zero]
      rw [hlin g hg'.isLinearMap]
      simp [hgdef, hpad, hy])
  have hzero : ∀ r s : ℝ, (∀ i, r * Qg v i + s * Qg w i = 0) → r = 0 ∧ s = 0 := fun r s h => by
    have h0 := (hg'.existsUnique 0 T0.zero_mem 0).unique
      (y₁ := (r • v + s • w, 0)) (y₂ := (((0 : ℝ) • v + (0 : ℝ) • w), 0))
      ⟨hmem r s, hext r s 0 h⟩ ⟨hmem 0 0, hext 0 0 0 fun i => by simp⟩
    exact LinearIndependent.pair_iff.1 hind r s (by simpa using congrArg Prod.fst h0)
  set G := Qg v 0 * Qg w 1 - Qg v 1 * Qg w 0 with hG
  have hG0 : G ≠ 0 := fun h0 => by
    have h1 := hzero (Qg w 1) (-Qg v 1) (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta]; linarith [hG]
      · simp only [Fin.mk_one]; ring)
    have h2 := hzero (Qg w 0) (-Qg v 0) (fun i => by
      fin_cases i
      · simp only [Fin.zero_eta]; ring
      · simp only [Fin.mk_one]; linarith [hG])
    exact one_ne_zero (hzero 1 0 fun i => by
      fin_cases i
      · simpa using h2.2
      · simpa using h1.2).1
  refine ⟨hG0, ?_⟩
  have hsolve : ∀ (r s : ℝ) (y : Fin 2 → ℝ), (∀ i, r * Qg v i + s * Qg w i = y i) →
      Border.solve D (U0 : Set U) (g.padψ 0) (g.padQ 2) (g.padM 0 2) ((0 : T), y) =
        (r • v + s • w, 0) := fun r s y hy =>
    Border.solve_eq (hg'.existsUnique 0 T0.zero_mem _) ⟨hmem r s, hext r s y hy⟩
  have s0 := hsolve (Qg w 1 / G) (-Qg v 1 / G) (Pi.single 0 1) fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, Pi.single_eq_same]; field_simp; linarith [hG]
    · simp only [Fin.mk_one, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]; ring
  have s1 := hsolve (-Qg w 0 / G) (Qg v 0 / G) (Pi.single 1 1) fun i => by
    fin_cases i
    · simp only [Fin.zero_eta, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne]; ring
    · simp only [Fin.mk_one, Pi.single_eq_same]; field_simp; linarith [hG]
  rw [SingularInstanton.relSign_eq hD hf hg (μ := 0) (ν := 2) (a := 0) (b := 0) rfl rfl rfl rfl,
    ← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 2)).symm, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Equiv.emptySum_symm_apply, Border.compMatrix,
    Matrix.of_apply, Sum.elim_inr, s0, s1, Matrix.one_apply, Pi.sub_apply,
    Matrix.mulVec_zero, add_zero, hlin g hg'.isLinearMap, hlin f hf'.isLinearMap]
  simp only [hfdef, hgdef, hpad, Sum.inr.injEq, Fin.reduceEq, if_true, if_false]
  show _ = (SignType.sign ((Qf v 0 * Qf w 1 - Qf v 1 * Qf w 0) * G) : ℤ)
  have hFG : (Qf v 0 * Qf w 1 - Qf v 1 * Qf w 0) * G =
      (Qf v 0 * Qf w 1 - Qf v 1 * Qf w 0) / G * (G * G) := by field_simp
  rw [hFG, sign_mul (α := ℝ), sign_pos (mul_self_pos.2 hG0), mul_one]
  congr 2
  field_simp
  ring

end Plane

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {L : ℝ → Pair M → Pair M} {fα fβ b : Border (PairPath M) (PairPath M)}

/-- **Positive planes from any framing by two equations**: the plane of two independent vectors of
the kernel is positive exactly when the sign of the framing times its determinant is positive. -/
theorem IsSwitchable.isPositivePlane_iff (h : IsSwitchable e L fα fβ) (hb : IsPathFraming e L b)
    (hm : b.m = 0) (hn : b.n = 2) {σ : ℤ} (hs : IsPathSign e L b fα fβ σ) {v k : PairPath M}
    (hv : v ∈ orientationSubmodule e) (hk : k ∈ orientationSubmodule e)
    (hLv : pathOperator L (fun _ => 0) v = 0) (hLk : pathOperator L (fun _ => 0) k = 0)
    (hind : LinearIndependent ℝ ![v, k]) :
    IsPositivePlane e L fα fβ v k ↔ 0 < (σ : ℝ) * planeDet b hn v k := by
  have hne : planeDet b hn v k ≠ 0 :=
    (relSign_eq_sign_planeDet h.linear hm hn hm hn hb.2 hb.2 hv hk hLv hLk hind).1
  constructor
  · rintro ⟨b', hn', hm', hb', hs', hpos⟩
    have hσ := h.eq_relSign_mul hb' hb hs' hs
    rw [mul_one, (relSign_eq_sign_planeDet h.linear hm hn hm' hn' hb.2 hb'.2 hv hk hLv hLk
      hind).2, sign_mul, sign_pos (show 0 < planeDet b' hn' v k from hpos), mul_one] at hσ
    rcases lt_or_gt_of_ne hne with hd | hd
    · rw [sign_neg hd] at hσ
      simp [hσ, hd]
    · rw [sign_pos hd] at hσ
      simp [hσ, hd]
  · intro hpos
    rcases Int.isUnit_iff.1 (h.isUnit_of_isPathSign hb hs) with rfl | rfl
    · exact ⟨b, hn, hm, hb, hs, by simpa [planeDet] using hpos⟩
    · have hd : planeDet b hn v k < 0 := by simpa using hpos
      set i : Fin b.n := Fin.cast hn.symm 0
      have hneg : ∀ q ∈ evalForms M, (fun u => -q u) ∈ evalForms M := by
        rintro q ⟨p, w, rfl⟩
        exact ⟨p, -w, funext fun u => by simp [Finset.sum_neg_distrib]; ring⟩
      have hb' : IsPathFraming e L (b.negRow i) := ⟨hb.1, hb.2.negRow hneg i⟩
      have hd' : planeDet (b.negRow i) hn v k = -planeDet b hn v k := by
        have h1 : (Fin.cast hn.symm 1 : Fin b.n) ≠ i := fun h1 => by
          simpa [i] using congrArg Fin.val h1
        simp only [planeDet]
        change Function.update (b.Q v) i (-b.Q v i) i *
            Function.update (b.Q k) i (-b.Q k i) (Fin.cast hn.symm 1) -
          Function.update (b.Q v) i (-b.Q v i) (Fin.cast hn.symm 1) *
            Function.update (b.Q k) i (-b.Q k i) i = _
        rw [Function.update_self, Function.update_self, Function.update_of_ne h1,
          Function.update_of_ne h1]
        ring
      obtain ⟨s', -, hs'⟩ := h.exists_isPathSign hb'
      have hσ := h.eq_relSign_mul hb hb' hs hs'
      rw [(relSign_eq_sign_planeDet h.linear (f := b.negRow i) hm hn hm hn hb'.2 hb.2 hv hk hLv
        hLk hind).2, hd', sign_mul, sign_pos (neg_pos.2 hd), sign_neg hd] at hσ
      obtain rfl : s' = 1 := by simpa using hσ
      exact ⟨b.negRow i, hn, hm, hb', hs', show 0 < planeDet (b.negRow i) hn v k by
        rw [hd']; exact neg_pos.2 hd⟩

end FarTopology.InstantonClosed

end
