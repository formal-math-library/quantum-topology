/-
Solutions of monopole equations on moving cylinders with a constant metric.
-/
import Canon.Lemmas.MonopoleFloer.Lines.MovingFrames

/-!
# Solutions as trajectories

If the metric of a path of data does not change, then the solutions of the equations on a moving
cylinder are trajectories of the perturbations, up to gauge transformations.  They converge to
monopoles of the classes of the ends, and the dimension is the difference of their degrees.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_tendsToField_of_isAsymptotic`: pairs with limits are
  equivalent to paths with limits.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isFlowOn_of_isShift`,
  `FurtherProofs.MonopoleKnot.DataPath.exists_isFlowOn`: the trajectories.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P Q : DataPath Y}

/-- Data with the same frames have the same geometry. -/
theorem datum_congr (h : P.direction = Q.direction) {t r : ℝ} (he : P.frame t = Q.frame r)
    {α : Sort*} (F : ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y},
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ →
        ((y : Y) → TangentSpace (𝓡 3) y) → α) :
    F (P.isLocalFrameOn t) (P.datum t).field = F (Q.isLocalFrameOn r) (Q.datum r).field := by
  have h1 {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (h : e = e')
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) :
      F he (fun y => ∑ k, P.direction y k • e k y) =
        F he' fun y => ∑ k, P.direction y k • e' k y := by
    subst h
    rfl
  exact (h1 he _ _).trans (by rw [h]; rfl)

/-- Monopoles in temporal gauge follow the gradients if the frames do not move. -/
private theorem IsLineSolution.timeDeriv_eq (hPQ : P.direction = Q.direction) {r : ℝ}
    (hP : ∀ t, P.frame t = Q.frame r) {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y}
    (h : P.IsLineSolution p ((Q.datum r).pathEquiv (0, z))) (t : ℝ) :
    timeDeriv 1 z t = -gradient (Q.datum r).isLocalFrameOn (Q.datum r).field (p t) (z t) := by
  have h1 := h.timeDeriv_add t
  have h0 := (Q.datum r).pathEquiv.symm_apply_apply (0, z)
  rw [show (Q.datum r).pathEquiv.symm = (P.datum 0).pathEquiv.symm from
    congrArg Equiv.symm (pathEquiv_datum (P := P) hPQ r 0)] at h0
  have h2 : P.slice ((Q.datum r).pathEquiv (0, z)) = z := congrArg Prod.snd h0
  have h3 : P.height ((Q.datum r).pathEquiv (0, z)) = 0 := congrArg Prod.fst h0
  have h4 (s : ℝ) : P.frame s = P.frame t := (hP s).trans (hP t).symm
  have h5 : P.rate t = 0 := by
    funext y i j
    simp only [rate, h4, deriv_const]
    rfl
  have h6 (s : ℝ) (x : MonopoleFloer.Field Y) : P.transfer s t x = x := by
    refine Eq.trans ?_ (transfer_self (P := P) (t := s))
    simp only [transfer, (h4 s).symm]
  simp only [h2, h3, h5, h6, Pi.zero_apply, map_zero, zero_mul] at h1
  refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h1)
  refine Eq.trans ?_ ((add_zero _).symm.trans (congrArg (_ + ·) orbitDirection_zero.symm))
  exact congrArg (timeDeriv 1 z t + ·)
    (datum_congr hPQ (hP t) fun he u => gradient he u (p t) (z t)).symm

section Paths

variable {s s' : ℝ} {L : TimeLine s s'} (hP : ∀ t, P.frame t = P.frame 0)
  {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum}
include hP

/-- Pairs with limits at both ends are equivalent to paths with limits, if the metric does not
change. The first limit may be given. -/
theorem exists_tendsToField_of_isAsymptotic (hW : ((P.toLine L).change c c').cylinders.IsShift W)
    {v : ℝ × Y → PairSpace} {x} (hv : SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) v x)
    (hx : ∀ k, IsSmoothField (x k)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∃ z, IsSmoothFamily z ∧ IsGaugeEquivalent (P.lineFrame L) v ((P.datum 0).pathEquiv (0, z)) ∧
      TendsToField (P.frame 0) atBot z
        (gaugeField (P.isLocalFrameOn s) (P.datum s).field g (x (.inl ()))) ∧
      ∃ h ∈ gaugeGroup Y, TendsToField (P.frame 0) atTop z
        (gaugeField (P.isLocalFrameOn s') (P.datum s').field h (x (.inr ()))) := by
  obtain ⟨z, hz, hvz, hzx, h, hh, hzy⟩ := exists_path_of_isAsymptotic hW hv hx hg
  rw [P.pathEquiv_datum (Q := P.comp L.contDiff) rfl 0 0] at hvz
  exact ⟨z, hz, hvz, (congrArg (TendsToField · atBot z _) (hP s)).mp hzx, h, hh,
    (congrArg (TendsToField · atTop z _) (hP s')).mp hzy⟩

variable {F : (P.line L).Family Unit} (hF1 : F.metric () = 1)
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : ∀ v, (P.line L).theory.IsField v → F.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
    (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
include hF1 hp

/-- Paths with limits that are equivalent to solutions are trajectories. -/
theorem isFlowOn_of_isGaugeEquivalent {v : ℝ × Y → PairSpace}
    (hv : (F.problem fun _ _ => ()).IsSolution ((), v)) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z)
    (hvz : IsGaugeEquivalent (P.lineFrame L) v ((P.datum 0).pathEquiv (0, z)))
    {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hzx : TendsToField (P.frame 0) atBot z x) (hzy : TendsToField (P.frame 0) atTop z y) :
    (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, z)) ∧
      IsFlowOn (P.isLocalFrameOn 0) (P.datum 0).field p univ z := by
  obtain ⟨A, hA⟩ := exists_norm_le_of_eventually hz.1.continuous hx.1.continuous
    hy.1.continuous (hzx.1 [] 1 one_pos) (hzy.1 [] 1 one_pos)
  obtain ⟨B, hB⟩ := exists_norm_le_of_eventually hz.2.continuous hx.2.continuous
    hy.2.continuous (hzx.2 [] 1 one_pos) (hzy.2 [] 1 one_pos)
  have hzf : (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, z)) :=
    ⟨hvz.isSmooth hv.isField.1, A + B, fun p =>
      ((P.datum 0).norm_pathEquiv_le z p).trans (add_le_add (hA p.1 p.2) (hB p.1 p.2))⟩
  have hzv := (F.isGaugeInvariant_problem ((P.line L).theory.isCondition_of_contDiff
    (f := fun _ : Unit => ()) contDiff_const)).equation_eq_zero hv hvz
  have hzl : (P.comp L.contDiff).IsLineSolution p ((P.datum 0).pathEquiv (0, z)) := by
    refine ⟨hzf, fun q => ?_⟩
    have h1 : (P.line L).theory.equation (F.metric ()) ((P.datum 0).pathEquiv (0, z)) q +
        F.term () ((P.datum 0).pathEquiv (0, z)) q = 0 := congrFun hzv q
    rwa [hF1, hp _ hzf] at h1
  exact ⟨hzf, hz, fun t _ => hzl.timeDeriv_eq (P := P.comp L.contDiff) (Q := P) rfl
    (fun t => hP (L.toFun t)) t⟩

end Paths

variable {s s' : ℝ} {L : TimeLine s s'} (hP : ∀ t, P.frame t = P.frame 0)
  {c : (P.datum s).Change} {c' : (P.datum s').Change} {hr : c.datum.IsRegular} {d}
  {hr' : c'.datum.IsRegular} {d'} {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
  (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
  (hF1 : F.metric () = 1) (hF : F.IsCylindrical W)
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hp : ∀ v, (P.line L).theory.IsField v → F.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
    (0, fun τ => p τ ((P.comp L.contDiff).slice v τ)))
include hP hW hF1 hF hp

/-- **Solutions on a moving cylinder are trajectories** up to gauge transformations, if the metric
does not change. The first limit may be given. -/
theorem exists_isFlowOn_of_isShift {a b} {v : ℝ × Y → PairSpace}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b))
    (hz : (F.problem fun _ _ => ()).IsSolution ((), v)) {x : MonopoleFloer.Field Y}
    (hx : a.IsRepresentedBy x) :
    ∃ z y, IsFlowOn (P.isLocalFrameOn 0) (P.datum 0).field p univ z ∧
      TendsToField (P.frame 0) atBot z x ∧ TendsToField (P.frame 0) atTop z y ∧
      b.IsRepresentedBy y ∧ (P.line L).theory.IsGaugeEquivalent v ((P.datum 0).pathEquiv (0, z)) ∧
      ∀ {j k : ℤ}, (F.problem fun _ _ => ()).HasDimension ((), v) (-j) →
        c.datum.HasDegree x k → c'.datum.HasDegree y (k + j) := by
  obtain ⟨w, y, hvw, hw, h0, hwx, hwy, hy, -, hd⟩ :=
    exists_isLineSolution_of_isShift hW hF1 hF hp hv hz hx
  have hs := contMDiff_slice (P := P.comp L.contDiff) hw.isField.1
  have h1 : (P.datum 0).pathEquiv ((P.comp L.contDiff).height w, (P.comp L.contDiff).slice w) = w :=
    ((P.datum 0).pathEquiv.eq_symm_apply).1 (congrFun (congrArg DFunLike.coe (congrArg
      Equiv.symm (P.pathEquiv_datum (Q := P.comp L.contDiff) rfl 0 0))) w)
  rw [h0] at h1
  refine ⟨_, y, ⟨⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hs,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hs⟩, fun t _ => (h1.symm ▸ hw).timeDeriv_eq
      (P := P.comp L.contDiff) (Q := P) rfl (fun t => hP (L.toFun t)) t⟩,
    (congrArg (TendsToField · atBot _ x) (hP s)).mp hwx,
    (congrArg (TendsToField · atTop _ y) (hP s')).mp hwy, hy, h1.symm ▸ hvw, hd⟩

omit hW hF1 hF hp in
/-- The same for the ends of the line between changed data. -/
theorem exists_isFlowOn (L : TimeLine s s') (hr : c.datum.IsRegular) (d) (hr' : c'.datum.IsRegular)
    (d') {F : (P.line L).Family Unit} :
    let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
      ((P.toLine L).change c c').ends
    F.metric () = 1 → F.IsCylindrical W →
    ∀ {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
      (∀ v, (P.line L).theory.IsField v → F.term () v = ((P.comp L.contDiff).datum 0).pathEquiv
        (0, fun τ => p τ ((P.comp L.contDiff).slice v τ))) →
      ∀ {a b v}, v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b) →
        (F.problem fun _ _ => ()).IsSolution ((), v) →
        ∃ z x y, IsFlowOn (P.isLocalFrameOn 0) (P.datum 0).field p univ z ∧
          TendsToField (P.frame 0) atBot z x ∧ TendsToField (P.frame 0) atTop z y ∧
          a.IsRepresentedBy x ∧ b.IsRepresentedBy y ∧
          ∀ {j k : ℤ}, (F.problem fun _ _ => ()).HasDimension ((), v) (-j) →
            c.datum.HasDegree x k → c'.datum.HasDegree y (k + j) := by
  intro W hF1 hF p hp a b v hv hz
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  obtain ⟨z, y, h1, h2, h3, h4, -, h5⟩ := exists_isFlowOn_of_isShift hP (W := W)
    (SpincBundle.Ends.isShift_late _ _) hF1 hF hp hv hz hx
  exact ⟨z, x, y, h1, h2, h3, hx, h4, h5⟩

end DataPath

end FurtherProofs.MonopoleKnot
