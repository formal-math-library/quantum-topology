/-
Counted solutions near a rigid one for moving one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPerturbations
import Canon.Lemmas.SeibergWitten.VortexSurface.PathsToSolutions

/-!
# Counted solutions near a rigid one

The ends of the solutions that are counted on a cylinder with a moving one-form are stationary
pairs. The dimension of a solution is the difference of their degrees.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isNearbySequence`: solutions with ends near those of a
  rigid solution and with its dimension.
-/

open Filter MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum}

/-- The extended Hessians at smooth pairs see the perturbation of smooth pairs only. -/
theorem zeroPart_perturb_eq {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {hq : IsTame D.isLocalFrameOn D.field q} (h : ∀ x, IsSmoothField x → q x = D.perturbation x)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
    (D.perturb hq).zeroPart x = D.zeroPart x := by
  have h1 := norm_zeroPart_perturb_sub_le hq hx le_rfl fun v hv => by
    have h2 (s : ℝ) : q (x + s • v) - D.perturbation (x + s • v) = 0 :=
      sub_eq_zero.2 (h _ (isSmoothField_add_smul hx hv s))
    simp [fieldNorm, derivNormSq, fieldDerivative, h2]
  rw [mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  (hP : ∀ t, P.frame t = P.frame 0) {s s' : ℝ} {x : MonopoleFloer.Field Y}
include hP

/-- Stationary pairs at different times. -/
private theorem isStationary_datum {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : q x = q' x) (hx : IsStationary (P.datum s).isLocalFrameOn (P.datum s).field q x) :
    IsStationary (P.datum 0).isLocalFrameOn (P.datum 0).field q' x := by
  obtain ⟨frame, _, _, _, _, _, _, _, _⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, frame = fun _ => e := ⟨frame 0, funext hP⟩
  exact ⟨hx.smooth, (congrArg (fun w => gradient (datum _ 0).isLocalFrameOn (datum _ 0).field
    (fun _ => w) x) h.symm).trans hx.gradient_eq_zero⟩

/-- Degrees at different times. -/
private theorem hasDegree_datum {c : (P.datum s).Change}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {hq : IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field q}
    (h : ∀ x, IsSmoothField x → c.perturbation x = q x) (hx : IsSmoothField x) {k : ℤ}
    (hk : c.datum.HasDegree x k) : ((P.datum 0).perturb hq).HasDegree x k := by
  obtain ⟨frame, _, _, _, _, _, _, _, _⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, frame = fun _ => e := ⟨frame 0, funext hP⟩
  exact (congrArg (fun T => SliceDatum.HasFlow _ T k) (SliceDatum.zeroPart_perturb_eq
    (D := (datum _ 0).perturb hq) (hq := c.isTame) h hx)).mp hk

variable {L : TimeLine s s'} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E} {l : ℕ}

/-- The ends of solutions are stationary pairs whose degrees differ by the dimension. -/
private theorem exists_hasDegree {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'}
    {W : (P.line L).Continuation (hr.counted d) (hr'.counted d')}
    (hW : ((P.toLine L).change c c').cylinders.IsShift W) {F : (P.line L).Family Unit}
    (hF : F.IsCylindrical W) {ε : E × E} {θ : ℝ → Y → Fin 3 → ℝ} (hs : IsSmallChange P L Q ε θ F)
    (hθ : ∀ t, L.bound + 21 ≤ |t| → θ t = 0)
    (hw : ∀ t, IsTame (P.datum 0).isLocalFrameOn (P.datum 0).field
      fun _ => (P.form (L.toFun t), 0)) {y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsPerturbedLine (P.datum 0).isLocalFrameOn
      (P.datum 0).field (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε)
        x y z) (hzy : TendsToField (P.frame 0) atTop z y) {a : c.datum.CriticalClass}
    {a' : c'.datum.CriticalClass} (ha : a.IsRepresentedBy x) (ha' : a'.IsRepresentedBy y)
    (hd : (F.problem fun _ _ => ()).HasDimension ((), (P.datum 0).pathEquiv (0, z)) l) :
    IsStationary (P.datum 0).isLocalFrameOn (P.datum 0).field
      (((P.datum 0).perturb (hw (-(L.bound + 21)))).change Q ε.1).perturbation x ∧
    IsStationary (P.datum 0).isLocalFrameOn (P.datum 0).field
      (((P.datum 0).perturb (hw (L.bound + 21))).change Q ε.2).perturbation y ∧
    ∃ k, (((P.datum 0).perturb (hw (-(L.bound + 21)))).change Q ε.1).HasDegree x (k + l) ∧
      (((P.datum 0).perturb (hw (L.bound + 21))).change Q ε.2).HasDegree y k := by
  have hx := hr.isNondegenerate ha.isMonopole
  have hy := hr'.isNondegenerate ha'.isMonopole
  have hxs := hx.1.smooth
  have hys := hy.1.smooth
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (D := c.datum) (SliceDatum.zeroPart_mem_symmOps hxs)
  obtain ⟨m, hm⟩ := SliceDatum.exists_hasFlow (D := c'.datum) (SliceDatum.zeroPart_mem_symmOps hys)
  obtain rfl : k = m + l := by
    obtain ⟨L₁, hL₁, -, h1⟩ := (P.comp L.contDiff).hasDimension_of_isShift (Q := P) rfl
      L.one_le_bound (fun τ hτ => congrArg P.frame (L.eq_left τ hτ))
      (fun τ hτ => congrArg P.frame (L.eq_right τ hτ)) hW hF
      ((P.line L).theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const)
      hx hy hk hm (l := ()) (isAsymptotic_of_isPerturbedLine hP hW hF hs hz hzy hx hy).2
    obtain ⟨L₂, hL₂, -, h2⟩ := hd
    rw [hL₁.eq hL₂, h2] at h1
    linarith
  have h1 : P.form (L.toFun (-(L.bound + 21))) = P.form s :=
    congrArg P.form (L.eq_left _ (by linarith))
  have h2 : P.form (L.toFun (L.bound + 21)) = P.form s' :=
    congrArg P.form (L.eq_right _ (by linarith))
  have h3 (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) : c.perturbation x =
      (((P.datum 0).perturb (hw (-(L.bound + 21)))).change Q ε.1).perturbation x := by
    refine (hs.perturbation_eq hW hF hθ hx).1.trans ?_
    rw [← h1]
    rfl
  have h4 (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) : c'.perturbation x =
      (((P.datum 0).perturb (hw (L.bound + 21))).change Q ε.2).perturbation x := by
    refine (hs.perturbation_eq hW hF hθ hx).2.trans ?_
    rw [← h2]
    rfl
  exact ⟨isStationary_datum hP (h3 _ hxs) hx.1.1, isStationary_datum hP (h4 _ hys) hy.1.1, m,
    hasDegree_datum hP h3 hxs hk, hasDegree_datum hP h4 hys hm⟩

/-- **Counted solutions** for small changes of the equations, whose ends are near those of a rigid
solution and whose dimension is the same. -/
theorem isNearbySequence {b : Fin l → ℝ → ℝ} {η : Fin l → Y → Fin 3 → ℝ}
    {y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (h : (P.datum 0).IsRigidLine (fun t => P.form (L.toFun t)) (L.bound + 21) b η x y z)
    {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
    (hθS : ∀ n t, L.bound + 21 ≤ |t| → θ n t = 0)
    (hθ0 : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      TendsToPath (P.frame 0) univ (fun n t => (θ n t, 0)) 0)
    {c : ∀ _ : ℕ, (P.datum s).Change} {c' : ∀ _ : ℕ, (P.datum s').Change}
    {hr : ∀ n, (c n).datum.IsRegular} {d : ∀ n, (c n).datum.OrientationData}
    {hr' : ∀ n, (c' n).datum.IsRegular} {d' : ∀ n, (c' n).datum.OrientationData}
    {W : ∀ n, (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n))}
    (hW : ∀ n, ((P.toLine L).change (c n) (c' n)).cylinders.IsShift (W n))
    {F : ℕ → (P.line L).Family Unit} (hF : ∀ n, (F n).IsCylindrical (W n))
    (hs : ∀ n, IsSmallChange P L Q (ε n) (θ n) (F n)) {a : ∀ n, (c n).datum.CriticalClass}
    {a' : ∀ n, (c' n).datum.CriticalClass} {x' y' : ℕ → MonopoleFloer.Field Y}
    {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (ha : ∀ n, (a n).IsRepresentedBy (x' n) ∧ (a' n).IsRepresentedBy (y' n))
    (hxy : ∀ r > 0, ∀ᶠ n in atTop,
      IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r (x' n) x ∧
        IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r (y' n) y)
    (hz : ∀ n, IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
      (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) (θ n) (L.bound + 21) (ε n)) (x' n)
        (y' n) (z' n) ∧ TendsToField (P.frame 0) atTop (z' n) (y' n) ∧
          ((F n).problem fun _ _ => ()).HasDimension ((), (P.datum 0).pathEquiv (0, z' n)) l) :
    h.IsNearbySequence Q ε θ x' y' z' := by
  have h1 (n : ℕ) := exists_hasDegree hP (hW n) (hF n) (hs n) (hθS n) h.isTame (hz n).1 (hz n).2.1
    (ha n).1 (ha n).2 (hz n).2.2
  exact {
    tendsto_term := hε
    contMDiff_form := hθ
    form_eq_zero := hθS
    tendsToPath_form := hθ0
    isStationary := fun n => ⟨(h1 n).1, (h1 n).2.1⟩
    isNearPair := hxy
    isPerturbedLine := fun n => (hz n).1
    tendsToField := fun n => (hz n).2.1
    exists_hasDegree := fun n => (h1 n).2.2 }

end DataPath

end FurtherProofs.MonopoleKnot
