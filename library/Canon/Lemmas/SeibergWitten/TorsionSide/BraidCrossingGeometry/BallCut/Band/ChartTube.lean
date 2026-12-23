/-
Tubes read in charts of solid tori around the components.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Manifold3.OrientedSurgery

/-!
# Tubes in given charts

If each component of a link is the core of an embedded solid torus, the solid tori disjoint, then
the link has a tube which is, in these charts, the product of a parametrisation of the core with
the plane, conjugated where the orientation asks for it.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_circleDiffeo`: the parameter of a component.
* `SeibergWitten.TorsionSide.BallCut.exists_chartTube`: the tube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {m : ℕ} {L : Link (𝓡 3) Y m}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A component in the core of an embedded solid torus is that core, reparametrised. -/
theorem exists_circleDiffeo {P : Circle × ℂ → Y}
    (hP : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ P) (hinj : Function.Injective P)
    {i : Fin m} (hcore : range (L i) ⊆ range fun a => P (a, 0)) :
    ∃ β : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, ∀ t, L i t = P (β (Circle.exp t), 0) := by
  choose h hh using fun t => hcore (mem_range_self t)
  have hh' : ∀ t, P (h t, 0) = L i t := hh
  have hsmooth : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ h t := fun t => by
    have hloc := hP (h t, 0)
    have hs := hloc.localInverse_contMDiffAt
    have hev := hloc.localInverse_eventuallyEq_right
    rw [hh' t] at hs hev
    refine ((contMDiff_fst.contMDiffAt.comp _ (hs.comp t (L.contMDiff i).contMDiffAt)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(L.contMDiff i).continuous.continuousAt.eventually hev] with s hs'
    exact congrArg Prod.fst (hinj ((hh' s).trans hs'.symm))
  have hd : ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ h t := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hsmooth) ?_
    have hne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) h t ≠ 0 := fun h0 => by
      refine L.mfderiv_ne_zero i t ?_
      have hpair : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (fun s => (h s, (0 : ℂ))) t :=
        ((hsmooth t).mdifferentiableAt (by simp)).prodMk mdifferentiableAt_const
      rw [show (L i : ℝ → Y) = P ∘ fun s => (h s, (0 : ℂ)) from funext fun s => (hh' s).symm,
        mfderiv_comp t ((hP _).mdifferentiableAt (by simp)) hpair,
        mfderiv_prodMk ((hsmooth t).mdifferentiableAt (by simp)) mdifferentiableAt_const, h0,
        mfderiv_const]
      refine ContinuousLinearMap.ext fun v => ?_
      exact map_zero (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) P (h t, 0))
    let A : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) h t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).toLinearMap
    have hA : Function.Injective A := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      refine hne (ContinuousLinearMap.ext fun w => ?_)
      show A w = 0
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, r • (v : ℝ) = w :=
        ⟨(show ℝ from w) / v, div_mul_cancel₀ (show ℝ from w) hv0⟩
      exact (A.map_smul r v).trans (by rw [hv, smul_zero])
    exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by simp)).1 hA⟩
  have hper : ∀ s t, Circle.exp s = Circle.exp t ↔ h s = h t := fun s t => by
    constructor
    · intro e
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
      have hL : L i s = L i t := by
        rw [hk]
        exact (L.periodic i).int_mul k t
      exact congrArg Prod.fst (hinj (((hh' s).trans hL).trans (hh' t).symm))
    · intro e
      obtain ⟨-, k, hk⟩ := L.injective ((hh' s).symm.trans ((congrArg (fun a => P (a, 0)) e).trans
        (hh' t)))
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  let b : Circle → Circle := fun a => h (Complex.arg (a : ℂ))
  have hb : ∀ t, b (Circle.exp t) = h t := fun t =>
    (hper _ _).1 (Circle.exp_arg (Circle.exp t))
  have hbd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ b := fun a => by
    obtain ⟨t, rfl⟩ := (⟨Complex.arg (a : ℂ), Circle.exp_arg a⟩ : ∃ t, Circle.exp t = a)
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (I := 𝓘(ℝ, ℝ)) (j := Circle.exp) (w := t)
      (Manifold.isLocalDiffeomorph_circleExp t) ?_
    rw [show b ∘ Circle.exp = h from funext hb]
    exact hd t
  have hbi : Function.Injective b := fun a a' e => by
    rw [← Circle.exp_arg a, ← Circle.exp_arg a']
    exact (hper _ _).2 e
  have hbs : Function.Surjective b := range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range hbd.contMDiff.continuous).isClosed,
      hbd.isOpen_range⟩ (range_nonempty b))
  refine ⟨hbd.diffeomorphOfBijective ⟨hbi, hbs⟩, fun t => ?_⟩
  show L i t = P (b (Circle.exp t), 0)
  rw [hb, hh']

/-- **A tube in given charts.** -/
theorem exists_chartTube (oY : Manifold.Orientation (𝓡 3) Y) (P : Fin m → Circle × ℂ → Y)
    (hP : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (P i))
    (hinj : ∀ i j p q, P i p = P j q → i = j ∧ p = q)
    (hcore : ∀ i, range (L i) ⊆ range fun a => P i (a, 0)) :
    ∃ T : Tube L, T.PreservesOrientation oY ∧ (∀ i, range (T i) ⊆ range (P i)) ∧
      ∀ i, ∃ (β : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (flip : Bool), ∀ t w,
        T i (t, w) = P i (β (Circle.exp t), if flip then (starRingEnd ℂ) w else w) := by
  choose β hβ using fun i => exists_circleDiffeo (hP i)
    (fun p q e => (hinj i i p q e).2) (hcore i)
  let F : Bool → (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := fun b =>
    cond b ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE)
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℂ))
  have hF : ∀ b p, F b p = (p.1, if b then (starRingEnd ℂ) p.2 else p.2) := fun b p => by
    cases b <;> rfl
  let φ : Fin m → ℝ × ℂ → Y := fun i p => P i (β i (Circle.exp p.1), p.2)
  have hφ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (φ i) := fun i p => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : ℝ × ℂ => ((β i (Circle.exp q.1) : Circle), q.2)) p := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (IsLocalDiffeomorph.prodMap (fun t => IsLocalDiffeomorphAt.comp (𝓡 1) Circle
        (Manifold.isLocalDiffeomorph_circleExp t) ((β i).isLocalDiffeomorph _))
        (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) p
    exact IsLocalDiffeomorphAt.comp (𝓡 3) Y h1 (hP i _)
  let om := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hsign : ∀ i, ∃ b : Bool, ∀ p, om.PreservesAt oY (φ i ∘ F b) p := by
    intro i
    have hdet : ∀ p, om.PreservesAt (-om) (F true) p := fun p => by
      refine ⟨(F true).toLinearEquiv, fun v => ?_, ?_⟩
      · rw [mfderiv_eq_fderiv, (F true).fderiv]
        rfl
      · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
        refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2 ?_
        have e : ((F true).toLinearEquiv : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
            LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearMap := by
          ext <;> rfl
        show LinearMap.det ((F true).toLinearEquiv : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) < 0
        rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul, Complex.det_conjAe]
        norm_num
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg om oY (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hφ i x) with h | h
    · exact ⟨false, fun p => h p (mem_univ p)⟩
    · refine ⟨true, fun p => ?_⟩
      have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (F true p) (mem_univ _))
      rw [Manifold.Orientation.neg_neg] at h'
      exact h'.comp (hdet p) ((hφ i _).mdifferentiableAt (by simp))
        ((F true).differentiableAt.mdifferentiableAt)
  choose b hb using hsign
  have hloc : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (φ i ∘ F (b i)) := fun i p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) Y ((F (b i)).toDiffeomorph.isLocalDiffeomorph p) (hφ i _)
  refine ⟨{ toFun := fun i => φ i ∘ F (b i)
            contMDiff' := fun i => ?_
            periodic' := fun i t w => ?_
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' e => ?_
            core' := fun i t => ?_ }, fun i p => hb i p, ?_, fun i => ⟨β i, b i, fun t w => ?_⟩⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hloc i).contMDiff
  · show P i _ = P i _
    rw [hF, hF]
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  · have h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ i ∘ F (b i)) p) :=
      ((hloc i p).mfderivToContinuousLinearEquiv (by simp)).injective
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · obtain ⟨rfl, e'⟩ := hinj _ _ _ _ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    simp only [hF] at e1 e2
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((β i).injective e1)
    refine ⟨rfl, ?_, k, by linarith⟩
    cases hbi : b i <;> simp only [hbi, if_true, Bool.false_eq_true, if_false] at e2
    · exact e2
    · exact (starRingEnd ℂ).injective e2
  · show P i _ = _
    rw [hF, hβ i t]
    simp
  · rintro i _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · show P i _ = _
    rw [hF]

end SeibergWitten.TorsionSide.BallCut

end
