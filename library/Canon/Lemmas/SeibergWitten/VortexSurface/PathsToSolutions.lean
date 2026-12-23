/-
Paths of pairs that solve moving equations are counted solutions.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock

/-!
# Paths of pairs as solutions on moving cylinders

If the metric does not change, then a path of pairs that solves the equations with the small further
terms, and tends to monopoles of the ends, is one of the counted solutions on the moving cylinder.
Far out it is a trajectory of one of the ends, so it tends to its limits exponentially.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isAsymptotic_of_isPerturbedLine`: solutions that tend to
  their limits exponentially.
* `FurtherProofs.MonopoleKnot.DataPath.mem_solutions_of_isPerturbedLine`: counted solutions.
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hP : ∀ t, P.frame t = P.frame 0) {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
  {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
  (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
  (hF : F.IsCylindrical W) {R : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E}
  {ε : E × E} {θ : ℝ → Y → Fin 3 → ℝ} (hs : IsSmallChange P L R ε θ F)
include hP hW hF hs

/-- **Paths that solve the equations** on a moving cylinder and tend to non-degenerate monopoles of
the ends are solutions that do so exponentially, if the metric does not change. -/
theorem isAsymptotic_of_isPerturbedLine {x y y' : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsPerturbedLine (P.datum 0).isLocalFrameOn
      (P.datum 0).field (SliceDatum.smallChange R (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε)
        x y z) (hzy : TendsToField (P.frame 0) atTop z y')
    (hx : c.datum.IsNondegenerate x) (hy : c'.datum.IsNondegenerate y') :
    (F.problem fun _ _ => ()).IsSolution ((), (P.datum 0).pathEquiv (0, z)) ∧
      SpincBundle.IsAsymptotic (SpincBundle.Ends.toEnd W) ((P.datum 0).pathEquiv (0, z)) (fun
        | .inl _ => x
        | .inr _ => y') := by
  let D := P.datum 0
  let v := D.pathEquiv (0, z)
  let V : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
    ((P.toLine L).change c c').cylinders
  have hv : (P.line L).theory.IsField v := isField_pathEquiv hP hz.smooth hz.tendsto_atBot hzy
  -- the path solves the equations
  have hv0 : (F.problem fun _ _ => ()).equation ((), v) = 0 := by
    funext p
    have h1 : (P.line L).theory.equation (F.metric ()) v p = D.spinc.equation v p := by
      rw [hs.metric_eq_one]
      exact ((P.line L).theory_equation_eq hv.1 (.of_forall fun _ => rfl)).trans
        (SpincBundle.equation_comp (cylinderNeck hP L).isIdentification_plus (mem_univ p)
          (hv.1.isDiffAt p)).symm
    have h2 : F.term () v p = D.pathEquiv (0, fun t => SliceDatum.smallChange R
        (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε p.1 ((D.pathEquiv.symm v).2 t)) p :=
      (congrFun (hs.term_eq v hv) p).trans (SliceDatum.pathEquiv_congr _ rfl rfl)
    refine (congrArg₂ (· + ·) h1 h2).trans ((congrFun (SliceDatum.equation_path
      ((isSmooth_line hP).1 hv.1)) p).trans (Eq.trans (D.pathEquiv_congr (by rfl) ?_)
        (congrFun (SliceDatum.pathEquiv_zero (D := D)) p)))
    refine (congrArg₂ (· + gradient _ _ _ _ + ·) (hz.flow p.1) orbitDirection_zero).trans ?_
    exact (add_zero _).trans (neg_add_cancel _)
  -- it converges at the ends
  have hV : F.IsCylindrical V := hW.symm.isCylindrical hF
  obtain ⟨r, -, h⟩ := hV.hasEnds.isAdapted.exists_equation_eq V.isEndSystem
  have h1 (k : Unit ⊕ Unit) (t : ℝ) (y) (ht : r < (SpincBundle.Ends.toEnd V k).sign * t) :
      (P.line L).equation v ((SpincBundle.Ends.toEnd V k).map (t, y)) +
        (SpincBundle.Ends.toEnd V k).term 1 v ((SpincBundle.Ends.toEnd V k).map (t, y)) = 0 := by
    have h2 := h k () v _ y hv.1 ht
    rw [← mul_assoc, (SpincBundle.Ends.toEnd V k).sign_mul_self, one_mul] at h2
    exact h2.symm.trans (congrFun hv0 _)
  have h2 (t a : ℝ) : (P.datum t).pathEquiv.symm (fun p => v (p.1 + a, p.2)) =
      (0, fun τ => z (τ + a)) :=
    (P.datum t).pathEquiv.symm_apply_eq.2
      (congrFun (congrArg DFunLike.coe (P.pathEquiv_datum rfl t 0)) (0, fun τ => z (τ + a))).symm
  refine ⟨⟨hv, hv0, rfl⟩, hW.isAsymptotic ⟨hv.1, ?_⟩⟩
  rintro (k | k)
  · exact exists_isAsymptotic_of_tendsToField (SpincBundle.Ends.toEnd V (.inl k)) hv.1 (h1 _)
      hz.smooth (h2 s (-1 * L.bound)) hx
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
      ((congrArg (TendsToField · atBot z x) (hP s)).mpr hz.tendsto_atBot)
  · exact exists_isAsymptotic_of_tendsToField (SpincBundle.Ends.toEnd V (.inr k)) hv.1 (h1 _)
      hz.smooth (h2 s' (1 * L.bound)) hy
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop one_pos))
      ((congrArg (TendsToField · atTop z y') (hP s')).mpr hzy)

/-- **Paths that solve the equations are counted solutions** on a moving cylinder, if the metric
does not change. -/
theorem mem_solutions_of_isPerturbedLine {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsPerturbedLine (P.datum 0).isLocalFrameOn
      (P.datum 0).field (SliceDatum.smallChange R (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε)
        x y z) {a : c.datum.CriticalClass} {a' : c'.datum.CriticalClass}
    (ha : a.IsRepresentedBy x) (ha' : a'.IsRepresentedBy y) :
    ((), (P.datum 0).pathEquiv (0, z)) ∈ (F.problem fun _ _ => ()).solutions
      {v | v.2 ∈ withLimits (SpincBundle.Ends.toEnd W) (SpincBundle.Continuation.limits a a')} := by
  obtain ⟨y', hy, hzy⟩ : ∃ y', a'.IsRepresentedBy y' ∧ TendsToField (P.frame 0) atTop z y' := by
    obtain ⟨g, hg, h⟩ := hz.exists_tendsto_atTop
    have h0 (x : MonopoleFloer.Field Y) : P.transfer 0 s' x = x := by
      refine Eq.trans ?_ (transfer_self (P := P) (t := 0))
      simp only [transfer, hP s']
    have h1 := transfer_gaugeField (P := P) (s := 0) (t := s') (x := y) g
    rw [h0, h0] at h1
    exact ⟨_, ha'.gaugeField hg, (congrArg (TendsToField (P.frame 0) atTop z) h1).mp h⟩
  obtain ⟨h1, h2⟩ := isAsymptotic_of_isPerturbedLine hP hW hF hs hz hzy
    (hr.isNondegenerate ha.isMonopole) (hr'.isNondegenerate hy.isMonopole)
  exact ⟨h1, h2.mem_withLimits W.isEndSystem (by
    rintro (_ | _)
    exacts [ha, hy])⟩

end DataPath

end FurtherProofs.MonopoleKnot
