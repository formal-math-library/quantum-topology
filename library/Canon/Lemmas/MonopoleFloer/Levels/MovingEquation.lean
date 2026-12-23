/-
The Seiberg-Witten equations on cylinders whose metrics move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice

/-!
# The equations on moving cylinders

The product of the line and a framed three-manifold has metrics whose slices change with the time.
At a time at which the slice has the given frame, the equations are those of the product metric and
one more term, a linear function of the rates of the frame which acts on the spinor.  So solutions
follow the gradient of the functional, up to this term and infinitesimal gauge transformations.

## Main definition

* `FurtherProofs.MonopoleKnot.rateTerm`: the quaternion by which the new term multiplies.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.equation_stretch_of_toFun_eq_one`: the equations at a
  point at which two metrics are the same.
* `FurtherProofs.MonopoleKnot.timeDeriv_add_of_equation_stretch`: solutions on moving cylinders.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {G : T.Stretch}
  {x : M} {w : M → PairSpace}

/-- The difference of the Levi-Civita connections at a point at which the metrics are the same, if
the frame is its own gauge. -/
private theorem stretchForm_apply (hT : ∀ y, T.turn (T.index x) y = 1) (hG : G.toFun x = 1)
    (i j m : Fin 4) :
    let d (i j m : Fin 4) : ℝ := frameDeriv T.frame i (fun y => G.toFun y j m) x -
      frameDeriv T.frame j (fun y => G.toFun y i m) x
    stretchForm G i x j m = (d i j m - d j m i + d m i j) / 2 := by
  intro d
  set k := T.index x
  have hk : x ∈ T.source k := T.mem_source_index x
  have ht (y : M) : G.turned k y = G.toFun y := by
    rw [MetricFrame.Stretch.turned, hT, Matrix.transpose_one, one_mul, mul_one]
  have hg : T.gauge k = T.frame := by
    funext i y
    rw [MetricFrame.gauge, hT]
    simp [Matrix.one_apply]
  have h1 (i : Fin 4) (f : M → ℝ) :
      frameDeriv ((T.stretch G).gauge k) i f x = frameDeriv T.frame i f x := by
    rw [G.frameDeriv_gauge, ht, hG, hg]
    simp [Matrix.one_apply]
  have h2 (i j m : Fin 4) : (T.stretch G).bracket k i j m x = T.bracket k i j m x + d i j m := by
    have h := G.sum_bracket_mul_turned hk i j m
    simp only [h1, ht] at h
    rw [hG] at h
    simpa [Matrix.one_apply, add_sub_assoc] using h
  have h3 (T : MetricFrame I M 4) (k : T.Index) (hT : T.turn k x = 1) (i j m : Fin 4) :
      T.connection k i x j m = T.leviCivita k i j m x := by
    rw [MetricFrame.connection, hT]
    simp [Matrix.one_apply]
  have h4 : (T.stretch G).connection k i x j m = (T.stretch G).leviCivita k i j m x :=
    h3 (T.stretch G) k (hT x) i j m
  have h5 : (∑ n, (1 : Matrix (Fin 4) (Fin 4) ℝ) i n • T.connection k n x) j m =
      T.leviCivita k i j m x := by
    rw [← h3 _ _ (hT x)]
    simp [Matrix.one_apply]
  have h6 : stretchForm G i x j m =
      (T.stretch G).leviCivita k i j m x - T.leviCivita k i j m x := by
    rw [← h4, ← h5, stretchForm, hT, Matrix.transpose_one, one_mul, mul_one, gaugeStretchForm, hG]
    rfl
  rw [h6]
  simp only [MetricFrame.leviCivita, h2]
  ring

namespace SpincBundle

/-- **The equations at a point at which two metrics are the same.** -/
theorem equation_stretch_of_toFun_eq_one [BoundarylessManifold I M] (hw : S.pairs.IsSmooth w)
    (hG : G.toFun x = 1) :
    (S.stretch G).equation (stretchPair G w) x = S.equation w x - WithLp.toLp 2 (0,
      ∑ i, clifford (EuclideanSpace.single i 1) (leftPart (stretchForm G i x) * (w x).snd)) := by
  have h1 (i j : Fin 4) : (S.stretch G).curvature (fun y => (stretchPair G w y).fst) i j x =
      S.curvature (fun y => (w y).fst) i j x := by
    refine (S.curvature_stretch (MetricBundle.isSmooth_prod.1 hw).1 G i j x).trans ?_
    rw [hG, PropertyP.rotated_one]
  have h2 (i : Fin 4) : (S.stretch G).covariant (fun y => (stretchPair G w y).fst)
      (fun y => (stretchPair G w y).snd) i x =
        S.covariant (fun y => (w y).fst) (fun y => (w y).snd) i x -
          leftPart (stretchForm G i x) * (w x).snd := by
    have h3 : (stretchPair G w x).fst = (w x).fst := by
      ext i
      simp [stretchPair, MetricFrame.Stretch.components_apply, hG, Matrix.one_apply]
    rw [covariant, covariant, S.deriv_stretch_plus, hG, h3]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact sub_add_eq_add_sub _ _ _
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp only [equation, h1]
    exact (sub_zero _).symm
  · show (S.stretch G).dirac _ _ x = S.dirac _ _ x - ∑ i, _
    simp only [dirac, h2, map_sub, Finset.sum_sub_distrib]

/-- Smooth pairs are the same for all metrics. -/
theorem isSmooth_pairs_stretch : (S.stretch G).pairs.IsSmooth w ↔ S.pairs.IsSmooth w := by
  have h1 (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
      (MetricBundle.trivial (T.stretch G) ℝ).forms.turn k x a =
        (MetricBundle.trivial T ℝ).forms.turn k x a := PiLp.ext fun i =>
    ((MetricBundle.trivial (T.stretch G) ℝ).forms_turn_apply k x a i).trans
      ((MetricBundle.trivial T ℝ).forms_turn_apply k x a i).symm
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 h
  · exact MetricBundle.isSmooth_prod.2 ⟨fun k => (h2 k).congr fun x _ => (h1 k x _).symm, h3⟩
  · exact MetricBundle.isSmooth_prod.2 ⟨fun k => (h2 k).congr fun x _ => h1 k x _, h3⟩

/-- A pair is smooth if it is smooth in the frames of another metric. -/
theorem isSmooth_of_stretchPair (h : S.pairs.IsSmooth (stretchPair G w)) : S.pairs.IsSmooth w := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 (isSmooth_pairs_stretch (S := S) (G := G).2 h)
  exact MetricBundle.isSmooth_prod.2 ⟨((MetricBundle.trivial T ℝ).isSmooth_components G).1 h1, h2⟩

end SpincBundle

end General

/-- The term of the Dirac operator which comes from frames that move with the rates `W`: half the
trace of `W` and the skew part of `W`. -/
def rateTerm : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)).symm.toLinearMap ∘ₗ LinearMap.pi
    ![(2⁻¹ : ℝ) • Matrix.traceLinearMap (Fin 3) ℝ ℝ,
      (4⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 2 1 - Matrix.entryLinearMap ℝ ℝ 1 2),
      (4⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 0 2 - Matrix.entryLinearMap ℝ ℝ 2 0),
      (4⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 1 0 - Matrix.entryLinearMap ℝ ℝ 0 1)]

/-- The term of the Dirac operator in terms of the derivatives `V` of the frames. -/
private theorem sum_clifford_leftPart {W : Matrix (Fin 3) (Fin 3) ℝ} {V : Matrix (Fin 4) (Fin 4) ℝ}
    (hV : ∀ j, V 0 j = 0 ∧ V j 0 = 0) (hW : ∀ i j : Fin 3, V i.succ j.succ = W i j)
    {B : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ i j m, B i j m =
      (((if i = 0 then V j m else 0) - if j = 0 then V i m else 0) -
        ((if j = 0 then V m i else 0) - if m = 0 then V j i else 0) +
          ((if m = 0 then V i j else 0) - if i = 0 then V m j else 0)) / 2) (φ : ℍ[ℝ]) :
    ∑ i, clifford (EuclideanSpace.single i 1) (leftPart (B i) * φ) = rateTerm W * φ := by
  have hl (B : Matrix (Fin 4) (Fin 4) ℝ) : (leftPart B).re = 0 ∧
      (leftPart B).imI = 2⁻¹ * (B 1 0 + B 3 2) ∧ (leftPart B).imJ = 2⁻¹ * (B 2 0 + B 1 3) ∧
        (leftPart B).imK = 2⁻¹ * (B 3 0 + B 2 1) := ⟨rfl, rfl, rfl, rfl⟩
  have hr : (rateTerm W).re = 2⁻¹ * W.trace ∧ (rateTerm W).imI = 4⁻¹ * (W 2 1 - W 1 2) ∧
      (rateTerm W).imJ = 4⁻¹ * (W 0 2 - W 2 0) ∧ (rateTerm W).imK = 4⁻¹ * (W 1 0 - W 0 1) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h1 (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
      ⟨rfl, rfl, rfl, rfl⟩
  have h2 : ∑ i, star (toQuaternion (EuclideanSpace.single i 1)) * leftPart (B i) = rateTerm W := by
    have h3 : V 1 1 = W 0 0 ∧ V 2 2 = W 1 1 ∧ V 3 3 = W 2 2 ∧ V 2 1 = W 1 0 ∧ V 1 2 = W 0 1 ∧
      V 3 2 = W 2 1 ∧ V 2 3 = W 1 2 ∧ V 1 3 = W 0 2 ∧ V 3 1 = W 2 0 :=
        ⟨hW 0 0, hW 1 1, hW 2 2, hW 1 0, hW 0 1, hW 2 1, hW 1 2, hW 0 2, hW 2 0⟩
    ext <;> simp [Fin.sum_univ_four, hl, hr, h1, hB, hV, h3, Matrix.trace_fin_three] <;> ring
  simp only [clifford_apply, ← mul_assoc, ← Finset.sum_mul, h2]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem timeDeriv_eq {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ) :
    timeDeriv 1 z t =
      (fun y i => deriv (fun t => (z t).1 y i) t, fun y => deriv (fun t => (z t).2 y) t) := by
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => deriv_pi fun i => ?_) rfl
  exact (contDiff_pi.1 (hz.1.comp (contMDiff_id.prodMk contMDiff_const)).contDiff i).differentiable
    (by simp) t

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- A path of pairs that vanishes at one time. -/
private theorem eq_zero_of_toPath_eq_zero {c : ℝ → Y → ℝ} {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
    (h : ∀ y, toPath he hu h0 c z (t, y) = 0) : z t = 0 := by
  have h1 : toPath he hu h0 (fun _ => c t) (fun _ => z t) = toPath he hu h0 0 0 := by
    funext p
    refine (h p.2).trans (WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_))
    · exact Fin.cases rfl (fun i => (zero_div 2).symm) i
    · exact (zero_mul _).symm
  exact congrFun (congrArg Prod.snd ((bijective_toPath he hu h0).injective
    (a₁ := (fun _ => c t, fun _ => z t)) (a₂ := (0, 0)) h1)) t

variable {G : (sliceCover he hu h0).toMetricFrame.cylinder.Stretch}
  {A : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ p, G.toFun p = cylinderTurn (A p.1 p.2))
include hG

/-- A path of pairs in moving frames. -/
theorem stretchPair_toPath (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y) :
    stretchPair G (toPath he hu h0 c z) =
      toPath he hu h0 c fun t => (fun y => A t y *ᵥ (z t).1 y, (z t).2) := by
  funext p
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  show ∑ j, G.toFun p i j • (toPath he hu h0 c z p).fst j = _
  rw [hG]
  refine (Fin.sum_univ_succ _).trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [toPath]
  · simp [toPath, Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

variable (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => A p.1 p.2 i j) {t : ℝ}
  (ht : ∀ y, A t y = 1)
include hA ht

/-- **The equations on a moving cylinder** at a time at which the metric is that of the cylinder. -/
theorem equation_cylinderSpinors_stretch {w : ℝ × Y → PairSpace}
    (hw : (cylinderSpinors he hu h0).pairs.IsSmooth w) (y : Y) :
    ((cylinderSpinors he hu h0).stretch G).equation (stretchPair G w) (t, y) =
      (cylinderSpinors he hu h0).equation w (t, y) - WithLp.toLp 2
        (0, rateTerm (fun i j => deriv (fun s => A s y i j) t) * (w (t, y)).snd) := by
  let T := (sliceCover he hu h0).toMetricFrame.cylinder
  have h1 : cylinderTurn (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]
  have hT (k : T.Index) (p : ℝ × Y) : T.turn k p = 1 :=
    (congrArg cylinderTurn (sliceCover_turn he hu h0 k p.2)).trans h1
  have hG1 (y : Y) : G.toFun (t, y) = 1 := by rw [hG, ht, h1]
  have hd (j m : Fin 4) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => G.toFun p j m := by
    simp only [hG]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun m => ?_) m
    exacts [contMDiff_const, contMDiff_const, contMDiff_const, hA j m]
  let V : Matrix (Fin 4) (Fin 4) ℝ := fun j m => deriv (fun s => G.toFun (s, y) j m) t
  have hV (j m : Fin 4) : V j m = deriv (fun s => cylinderTurn (A s y) j m) t := by
    simp only [V, hG]
  have h2 (i j m : Fin 4) : frameDeriv T.frame i (fun p => G.toFun p j m) (t, y) =
      if i = 0 then V j m else 0 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact frameDeriv_cylinderFrame_zero ((hd j m).mdifferentiableAt (by simp))
    · refine (frameDeriv_cylinderFrame_succ ((hd j m).mdifferentiableAt (by simp)) i).trans ?_
      exact (congrArg (fun f => frameDeriv e i f y) (funext fun y => by rw [hG1])).trans
        (frameDeriv_fun_const e i ((1 : Matrix (Fin 4) (Fin 4) ℝ) j m) y)
  refine (SpincBundle.equation_stretch_of_toFun_eq_one hw (hG1 y)).trans ?_
  refine congrArg (fun q => _ - WithLp.toLp 2 (0, q)) (sum_clifford_leftPart (V := V) (fun j => ?_)
    (fun i j => hV i.succ j.succ) (fun i j m =>
      (stretchForm_apply (hT _) (hG1 y) i j m).trans ?_) _)
  · rw [hV, hV]
    refine Fin.cases ?_ (fun j => ?_) j <;> exact ⟨deriv_const t _, deriv_const t _⟩
  · simp only [h2]

/-- **Solutions on moving cylinders** follow the gradient at a time at which the metric is that of
the cylinder, up to the term of the motion and an infinitesimal gauge transformation. -/
theorem timeDeriv_add_of_equation_stretch {c : ℝ → Y → ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : (cylinderSpinors he hu h0).pairs.IsSmooth (toPath he hu h0 c z)) {v : ℝ × Y → PairSpace}
    (hv : stretchPair G (toPath he hu h0 c z) = v) {x w : MonopoleFloer.Field Y} (hx : z t = x)
    (h : ∀ y, ((cylinderSpinors he hu h0).stretch G).equation v (t, y) +
      toPath he hu h0 0 (fun _ => w) (t, y) = 0) :
    timeDeriv 1 z t + gradient he u (fun _ => w) x + orbitDirection he u x (c t) =
      (0, fun y => rateTerm (fun i j => deriv (fun s => A s y i j) t) * x.2 y) := by
  subst hv hx
  set R : MonopoleFloer.Field Y :=
    (0, fun y => rateTerm (fun i j => deriv (fun s => A s y i j) t) * (z t).2 y)
  have hz' := (isSmooth_toPath he hu h0).1 hz
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz',
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz'⟩
  let T (w : MonopoleFloer.Field Y) (y : Y) : PairSpace := toPath he hu h0 0 (fun _ => w) (t, y)
  have hT (a b : MonopoleFloer.Field Y) (y : Y) : T (a + b) y = T a y + T b y := by
    have h := toPath_add he hu h0 0 0 (fun _ => a) (fun _ => b) (t, y)
    rwa [add_zero] at h
  have h1 (y : Y) : WithLp.toLp 2 (0, rateTerm (fun i j => deriv (fun s => A s y i j) t) *
      (toPath he hu h0 c z (t, y)).snd) = T R y := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 y
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · exact Fin.cases rfl (fun i => (zero_div _).symm) i
    · exact (congrArg (_ * ·) (hr _)).trans ((mul_assoc _ _ _).symm.trans (hr R.2).symm)
  have h2 (y : Y) : (cylinderSpinors he hu h0).equation (toPath he hu h0 c z) (t, y) =
      T (timeDeriv 1 z t + gradient he u 0 (z t) + orbitDirection he u (z t) (c t)) y := by
    rw [timeDeriv_eq hzs]
    exact congrFun (equation_toPath he hu h0 hz') (t, y)
  have h3 : timeDeriv 1 z t + gradient he u 0 (z t) + orbitDirection he u (z t) (c t) + w = R := by
    refine eq_of_sub_eq_zero (eq_zero_of_toPath_eq_zero he hu h0 (c := 0) (t := t) (z := fun _ => _)
      fun y => ?_)
    have h4 := h y
    rw [equation_cylinderSpinors_stretch he hu h0 hG hA ht hz, h1, h2] at h4
    have h5 := hT (timeDeriv 1 z t + gradient he u 0 (z t) + orbitDirection he u (z t) (c t) + w -
      R) R y
    rw [sub_add_cancel, hT] at h5
    refine (eq_sub_of_add_eq h5.symm).trans (Eq.trans ?_ h4)
    exact add_sub_right_comm _ _ _
  have h6 : gradient he u (fun _ => w) (z t) = gradient he u 0 (z t) + w := gradient_eq_add he u _ _
  rw [← h3, h6]
  abel

end FurtherProofs.MonopoleKnot
