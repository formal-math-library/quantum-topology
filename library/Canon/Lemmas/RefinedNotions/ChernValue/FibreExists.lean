/-
Maps of closed oriented three-manifolds to the circle have regular fibres.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.RefinedNotions.ChernValue.OrientedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# The existence of regular fibres

A smooth map of a closed oriented three-manifold to the circle has regular values, and its fibre
over each of them is a closed oriented surface.

## Main results

* `RefinedNotions.exists_angularForm_ne_zero`: the regular value.
* `RefinedNotions.exists_isOrientedFibre`: the surface.
-/

open Function Manifold Module Set
open scoped ContDiff ComplexConjugate

noncomputable section

namespace RefinedNotions

/-- Let a hyperplane of even dimension be oriented so that its orientation, followed by a vector, is
the one of the space.  Then a basis of it is positive exactly when it is so after the vector is put
first. -/
theorem orientation_iff_of_carriesOrientation {V V' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (h : finrank ℝ V + 1 = finrank ℝ V') (h2 : Even (finrank ℝ V))
    {R : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {o : _root_.Orientation ℝ V' (Fin (finrank ℝ V'))} {ι : V →L[ℝ] V'}
    {l : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ} (hl : ∀ i, l i = 1)
    {b : Basis (Fin (finrank ℝ V)) ℝ V} {c : Basis (Fin (finrank ℝ V')) ℝ V'}
    (hc : ∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = ι (b i))
    (H : CarriesOrientation (E := V × ℝ) (_root_.Orientation.prod R l.orientation) o
      (normalExtension ι (c (Fin.cast h 0)))) : b.orientation = R ↔ c.orientation = o := by
  obtain ⟨A, hA, rfl⟩ := H
  let e := (_root_.Orientation.finSumFinrankEquiv ℝ V ℝ).trans (finCongr A.finrank_eq)
  let P : Equiv.Perm (Fin (finrank ℝ V')) := (finCongr h).permCongr (finRotate _)
  let B : Basis (Fin (finrank ℝ V')) ℝ V' := ((b.prod l).map A).reindex e
  have hB : (B : Fin (finrank ℝ V') → V') = c ∘ P := by
    funext k
    obtain ⟨s | s, rfl⟩ := e.surjective k
    · have h1 : (finCongr h).symm (e (Sum.inl s)) = s.castSucc :=
        Fin.ext (by simp [e, _root_.Orientation.finSumFinrankEquiv])
      simp only [comp_apply, P, Equiv.permCongr_apply, h1, finRotate_apply, Fin.coeSucc_eq_succ]
      simp [B, hA, ← hc]
    · have h1 : (finCongr h).symm (e (Sum.inr s)) = Fin.last _ := Fin.ext (by
        have := s.isLt.trans_eq (finrank_self ℝ)
        simp [e, _root_.Orientation.finSumFinrankEquiv]
        omega)
      simp only [comp_apply, P, Equiv.permCongr_apply, h1, finRotate_last]
      simp [B, hA, hl]
  have h1 : B.orientation = c.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, hB, AlternatingMap.map_perm, Basis.det_self,
      Equiv.Perm.sign_permCongr, sign_finRotate, Nat.add_sub_cancel, h2.neg_one_pow, one_smul]
    exact one_pos
  have h3 : B.orientation = _root_.Orientation.reindex ℝ V' (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A (_root_.Orientation.prod b.orientation l.orientation)) := by
    rw [_root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
      ← Basis.orientation_reindex]
    exact congrArg _ (Basis.eq_of_apply_eq fun k => by simp [B, e])
  rw [← h1, h3, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => by rw [h], eq_of_orientation_prod_eq⟩

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ}

/-- **Regular values exist.** -/
theorem exists_angularForm_ne_zero (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ y, θ y = ζ → angularForm (𝓡 3) θ y ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero (I := 𝓡 3) (f := fun y => (θ y).im)
    (fun _ => BoundarylessManifold.isInteriorPoint) (Complex.imCLM.contDiff.comp_contMDiff hθ)
    (show (-1 : ℝ) < 1 by norm_num)
  refine ⟨⟨√(1 - c ^ 2), c⟩, ?_, fun y hy h0 => h y (by rw [hy]) ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith [hc.1, hc.2])]
    simp [sq]
  · obtain ⟨g, V, -, hyV, hg, hexp, hd⟩ := CircleLattice.exists_angle hθ h1 y
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g y 0 :=
      ((hg y hyV).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext fun v => (hd y hyV v).symm.trans (by rw [h0]; rfl))
    have h3 : Differentiable ℝ fun t => (CircleLattice.turn t).im :=
      Complex.imCLM.differentiable.comp (CircleLattice.contDiff_turn.differentiable (by simp))
    rw [show (fun y => (θ y).im) = _ from funext fun y => congrArg Complex.im (hexp y)]
    exact ((h3 (g y)).hasFDerivAt.hasMFDerivAt.comp y h2).mfderiv.trans
      (ContinuousLinearMap.comp_zero _)

/-- **Regular fibres** are closed oriented surfaces. -/
theorem exists_isOrientedFibre [T2Space Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hr : ∀ y, θ y = ζ → angularForm (𝓡 3) θ y ≠ 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (oS : Manifold.Orientation (𝓡 2) S) (j : S → Y), IsOrientedFibre o oS θ ζ j := by
  -- turn the value to one
  let G : Y → ℂ := fun y => conj ζ * θ y
  have hζ1 : conj ζ * ζ = 1 := by rw [Complex.conj_mul', hζ]; simp
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G := (contDiff_const.mul contDiff_id).comp_contMDiff hθ
  have hG1 : ∀ y, ‖G y‖ = 1 := fun y => by simp [G, hζ, h1]
  have hGθ : ∀ y, G y = 1 ↔ θ y = ζ := fun y => by
    rw [← hζ1]
    exact mul_right_inj' (left_ne_zero_of_mul_eq_one hζ1)
  have ha : angularForm (𝓡 3) G = angularForm (𝓡 3) θ := by
    funext y
    rw [angularForm_mul _ mdifferentiableAt_const (hθ.mdifferentiableAt (by simp)) (by simp [hζ])
      (h1 y), CircleLattice.angularForm_const, Pi.zero_apply, zero_add]
  have hr' : ∀ y, G y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G y ≠ 0 := fun y hy h => by
    refine hr y ((hGθ y).1 hy) ?_
    rw [← ha]
    unfold angularForm
    rw [h]
    ext v
    show (2 * Real.pi)⁻¹ * (conj (G y) * (0 : ℂ)).im = 0
    simp
  -- the middle of the tube
  obtain ⟨S, _, _, _, _, _, J, ρ, hρ, -, hJ, hi, hl, hGJ, hs⟩ :=
    FurtherProofs.PropertyP.exists_fibreTube hG hG1 hr'
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ, hρ⟩
  have hG0 : ∀ s, G (J (s, 0)) = 1 := fun s => by simp [hGJ s 0 h0]
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.comp (contMDiff_id.prodMk contMDiff_const)
  have hj' : ∀ s, Injective (mfderiv (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s) := fun s v w h => by
    have h2 := ((hJ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const (0 : ℝ) s))).mfderiv
    rw [show mfderiv (𝓡 2) (𝓡 3) (fun s => J (s, 0)) s = _ from h2] at h
    exact congrArg Prod.fst (((hl s 0 h0).mfderivToContinuousLinearEquiv (by simp)).injective h)
  -- the orientation
  have hd : ∀ s (v : EuclideanSpace ℝ (Fin 3)),
      (mvfderiv (𝓡 3) (fun x => (G x).im) (J (s, 0)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v =
        2 * Real.pi * angularForm (𝓡 3) θ (J (s, 0)) fun _ => v := fun s v => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G (J (s, 0))
    have h2 : angularForm (𝓡 3) θ (J (s, 0)) (fun _ => v) =
        (2 * Real.pi)⁻¹ * (conj (G (J (s, 0))) * D v).im := by
      rw [← ha]
      rfl
    rw [h2, hG0, map_one, one_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    exact DFunLike.congr_fun (Complex.imCLM.hasMFDerivAt.comp _
      (hG.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  obtain ⟨R, hR⟩ := o.exists_coorientation (I := 𝓡 2) (Y := S) (F := fun x => (G x).im)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
    (hj.of_le (by simp)) ((Complex.imCLM.contDiff.comp_contMDiff hG).of_le (by simp))
    (fun s => by rw [hG0, Complex.one_im]) hj'
    (fun s h => hr _ ((hGθ _).1 (hG0 s)) (by
      ext v
      rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
      refine (mul_eq_zero.1 ((hd s (v 0)).symm.trans ?_)).resolve_left Real.two_pi_pos.ne'
      rw [h]
      rfl)) (by simp)
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, R, fun s => J (s, 0), hζ, hj, fun s t h => ?_, hj', ?_,
    fun s => hr _ ((hGθ _).1 (hG0 s)), fun s b c h h2 h3 => ?_⟩
  · exact congrArg Prod.fst (hi ⟨trivial, h0⟩ ⟨trivial, h0⟩ h)
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨s, rfl⟩
      exact (hGθ _).1 (hG0 s)
    · have h2 : Complex.arg (G y) = 0 := by rw [(hGθ y).2 hy, Complex.arg_one]
      simpa [h2, hρ] using hs y
  · refine orientation_iff_of_carriesOrientation (V := EuclideanSpace ℝ (Fin 2))
      (V' := EuclideanSpace ℝ (Fin 3)) h (by simp) (fun i => by simp) h3 (hR s _ ?_)
    exact (mul_pos Real.two_pi_pos h2).trans_eq (hd s _).symm

end RefinedNotions
