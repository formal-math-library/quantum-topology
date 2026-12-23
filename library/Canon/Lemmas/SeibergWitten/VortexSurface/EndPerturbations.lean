/-
The perturbations at the ends of a cylinder with moving equations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The perturbations at the ends

The equations on a moving cylinder are those of monopole Floer theory far out on its ends. If they
are also those of a moving one-form with small further terms, then these terms agree there.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsSmallChange.exists_perturbation_eq`: far out the
  equations are those of the ends.
* `FurtherProofs.MonopoleKnot.DataPath.IsSmallChange.perturbation_eq`: the perturbations at the
  ends.
-/

open MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The pair on the cylinder determines the pairs on its slices. -/
theorem SliceDatum.eq_of_pathEquiv_eq {D : SliceDatum} {z z' : ℝ → MonopoleFloer.Field D.Slice}
    {t t' : ℝ} (h : ∀ y, D.pathEquiv (0, z) (t, y) = D.pathEquiv (0, z') (t', y)) :
    z t = z' t' := by
  have h1 : D.pathEquiv (0, fun _ => z t) = D.pathEquiv (0, fun _ => z' t') :=
    funext fun p => h p.2
  exact congrFun (congrArg Prod.snd (D.pathEquiv.injective h1)) 0

/-- The perturbation of the slices at a pair that does not change along the neck. -/
theorem SpincBundle.Neck.term_of_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} (N : S.Neck) {v : M → PairSpace} {x : MonopoleFloer.Field N.datum.Slice}
    (h : ∀ p, v (N.map p) = N.datum.pathEquiv (0, fun _ => x) p) {p : ℝ × N.datum.Slice}
    (hp : p.1 ∈ N.times) :
    N.term 1 v (N.map p) = N.datum.pathEquiv (0, fun _ => N.datum.perturbation x) p := by
  have hp' : p ∈ N.map.source := N.source_map ▸ ⟨hp, mem_univ _⟩
  rw [term, if_pos (N.map.map_source hp'), N.map.left_inv hp', slice, funext h,
    N.datum.pathEquiv.symm_apply_apply]
  exact one_smul _ _

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E} {ε : E × E}
  {θ : ℝ → Y → Fin 3 → ℝ} {F : (P.line L).Family Unit} (hs : IsSmallChange P L Q ε θ F)
  {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {W : (P.line L).Cobordism (fun _ : Unit => c.datum) fun _ : Unit => c'.datum}
  (hW : ((P.toLine L).change c c').cylinders.IsShift W) (hF : F.IsCylindrical W)
include hs hW hF

/-- **Far out the equations are those of the ends.** -/
theorem IsSmallChange.exists_perturbation_eq : ∃ R, ∀ x, IsSmoothField x →
    (∀ t < -R, c.perturbation x =
      SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t x) ∧
    ∀ t > R, c'.perturbation x =
      SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t x := by
  obtain ⟨R, hR⟩ := (hW.symm.isCylindrical hF).hasEnds.isAdapted
  let V := SpincBundle.Ends.toEnd ((P.toLine L).change c c').cylinders
  refine ⟨L.bound + max R 0, fun x hx => ?_⟩
  have h1 : (P.line L).theory.IsField ((P.datum 0).pathEquiv (0, fun _ => x)) := by
    obtain ⟨C, hC⟩ := (isCompact_range (hx.1.continuous.norm.add hx.2.continuous.norm)).bddAbove
    rw [(P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0]
    exact ⟨isSmooth_pairs_line.2 ⟨contMDiff_const, isSmoothFamily_const hx⟩,
      C, fun p => (SliceDatum.norm_pathEquiv_zero_le _ _ p).trans (hC ⟨p.2, rfl⟩)⟩
  have h2 := hs.term_eq _ h1
  rw [(P.datum 0).pathEquiv.symm_apply_apply] at h2
  have h3 (r : ℝ) (x : MonopoleFloer.Field Y) (p : ℝ × Y) :
      (P.datum 0).pathEquiv (0, fun _ => x) p = (P.datum r).pathEquiv (0, fun _ => x) p := by
    rw [P.pathEquiv_datum rfl r 0]
    rfl
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · refine SliceDatum.eq_of_pathEquiv_eq (D := P.datum 0) (z := fun _ => c.perturbation x)
      (t := t + L.bound)
      (z' := fun t => SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t x)
      (t' := t) fun y => ?_
    have h4 : (V (.inl ())).map (t + L.bound, y) = (t, y) := by
      refine Prod.ext ?_ rfl
      show t + L.bound + -1 * L.bound = t
      ring
    have h5 : max R 0 < -1 * (t + L.bound) := by linarith
    exact (h3 s _ _).trans (((V (.inl ())).term_of_const (p := (t + L.bound, y))
      (fun p => h3 s x p) ((le_max_right _ _).trans_lt h5)).symm.trans ((hR (.inl ()) () _ _ y
        ((le_max_left _ _).trans_lt h5)).symm.trans ((congrArg _ h4).trans (congrFun h2 _))))
  · refine SliceDatum.eq_of_pathEquiv_eq (D := P.datum 0) (z := fun _ => c'.perturbation x)
      (t := t - L.bound)
      (z' := fun t => SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t x)
      (t' := t) fun y => ?_
    have h4 : (V (.inr ())).map (t - L.bound, y) = (t, y) := by
      refine Prod.ext ?_ rfl
      show t - L.bound + 1 * L.bound = t
      ring
    have h5 : max R 0 < 1 * (t - L.bound) := by linarith
    exact (h3 s' _ _).trans (((V (.inr ())).term_of_const (p := (t - L.bound, y))
      (fun p => h3 s' x p) ((le_max_right _ _).trans_lt h5)).symm.trans ((hR (.inr ()) () _ _ y
        ((le_max_left _ _).trans_lt h5)).symm.trans ((congrArg _ h4).trans (congrFun h2 _))))

/-- **The perturbations at the ends** are members of the family, up to the one-forms of the path. -/
theorem IsSmallChange.perturbation_eq (hθ : ∀ t, L.bound + 21 ≤ |t| → θ t = 0)
    {x : MonopoleFloer.Field (P.datum 0).Slice} (hx : IsSmoothField x) :
    c.perturbation x = ((P.form s, 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map ε.1 x ∧
      c'.perturbation x =
        ((P.form s', 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map ε.2 x := by
  obtain ⟨R, hR⟩ := hs.exists_perturbation_eq hW hF
  obtain ⟨h1, h2⟩ := hR x hx
  have h3 := L.one_le_bound
  have h4 := le_abs_self R
  have h0 := abs_nonneg R
  have h5 {t t' : ℝ} (ht : L.bound + 21 ≤ |t|) (h' : L.toFun t = t') {e : E}
      (he : smoothTransition (-t - (L.bound + 21)) • ε.1 +
        smoothTransition (t - (L.bound + 21)) • ε.2 = e) :
      SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) θ (L.bound + 21) ε t x =
        ((P.form t', 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map e x := by
    have h6 : P.form (L.toFun t) + θ t = P.form t' := by rw [hθ t ht, add_zero, h']
    exact congrArg₂ (fun (w : Y → Fin 3 → ℝ) e =>
      ((w, 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map e x) h6 he
  refine ⟨(h1 (-(|R| + L.bound + 22)) (by linarith)).trans (h5 ?_ (L.eq_left _ (by linarith)) ?_),
    (h2 (|R| + L.bound + 22) (by linarith)).trans (h5 ?_ (L.eq_right _ (by linarith)) ?_)⟩
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith
  · rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith),
      one_smul, zero_smul, add_zero]
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.one_of_one_le (by linarith),
      zero_smul, one_smul, zero_add]

end DataPath

end FurtherProofs.MonopoleKnot
