import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Tube
import Canon.Other.Proofs.Lemmas.Topology.FirstHomologyBasePoint
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tubes and curves that represent homology classes

In an oriented three-manifold every class in first homology is that of the core of an oriented
tube, and every torsion class is that of a curve off the knot of which a multiple is homologous,
in the complement of the knot, to a multiple of the meridian.

## Main results

* `Canon.exists_isOrientedTube_class`
* `Canon.IsOrientedTube.exists_linked_curve`
-/

noncomputable section

open Set Topology Function Module
open scoped Manifold ContDiff

namespace Canon

/-- A closed curve that traces a loop has its class, at any base point. -/
theorem AbelianizedFundamentalGroup.conj_curveClass {X : Type*} [TopologicalSpace X] {y : X}
    (c : C(Circle, X)) (l : Path y y) (h : ∀ t, c (circlePath t) = l t) (r : Path (c 1) y) :
    conj r (abelianizedClass (curveClass c)) =
      abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
  have e : c 1 = y := by simpa using h 0
  subst e
  obtain rfl : l = circlePath.map c.continuous := Path.ext (funext fun t => (h t).symm)
  rw [conj_eq r (Path.refl _)]
  refine (conj (Path.refl (c 1))).injective ?_
  rw [← conj_trans, conj_eq ((Path.refl _).trans (Path.refl _)) (Path.refl _)]
  rfl

/-- A map takes the class of a closed curve to the class of its image. -/
theorem AbelianizedFundamentalGroup.map_curveClass {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : C(Circle, X)) :
    map f (c 1) (abelianizedClass (curveClass c)) = abelianizedClass (curveClass (f.comp c)) := rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

variable (o) in
/-- Every class in first homology is that of the core of an oriented tube. -/
theorem exists_isOrientedTube_class (x₀ : M) (b : AbelianizedFundamentalGroup M x₀) :
    ∃ (K : Set M) (τ : Circle × ℂ → M) (hτ : IsOrientedTube o K τ) (q : Path (τ (1, 0)) x₀),
      AbelianizedFundamentalGroup.conj q (abelianizedClass (curveClass
        (⟨fun z => τ (z, 0), hτ.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, M)))) =
        b := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul b)
  obtain rfl : abelianizedClass g = b := congrArg Additive.ofMul hg
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨L, hn, hL⟩ := Skein.exists_knot_loopRepresents (I := 𝓡 3) hE x₀ g
  let i : Fin L.numComponents := ⟨0, by omega⟩
  obtain ⟨ψ, hψ, hper, hmid, -, ε, hε, himm, hinj⟩ := Skein.exists_tubes hE o L
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hL i
  let f : ℂ → ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  let B := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have hf : ContDiff ℝ ∞ f := OpenPartialHomeomorph.contDiff_univBall
  have hfball : ∀ z, ‖f z‖ ≤ ε := fun z => by
    have h : B z ∈ B.target := B.map_source (by simp [B])
    rw [OpenPartialHomeomorph.univBall_target _ hε, Metric.mem_ball, dist_zero_right] at h
    exact h.le
  have hfinj : Injective f := fun z w h => B.injOn (by simp [B]) (by simp [B]) h
  have hf0 : f 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 ε
  have hfd : ∀ z, Injective (fderiv ℝ f z) := fun z => by
    have hs : ContDiffAt ℝ ∞ B.symm (f z) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (by
          have h : B z ∈ B.target := B.map_source (by simp [B])
          rwa [OpenPartialHomeomorph.univBall_target _ hε] at h))
    have h1 := ((hs.differentiableAt (by simp)).hasFDerivAt.comp z
      (hf.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => (B.left_inv (by simp [B])).symm)
    exact Injective.of_comp (f := fderiv ℝ B.symm (f z)) (by
      rw [← ContinuousLinearMap.coe_comp, h1.unique (hasFDerivAt_id z)]
      exact injective_id)
  let R : ℂ →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
  have hR : Injective R := fun z w h =>
    Complex.ext (congrFun h 0) (congrFun h 1)
  have hw : ∀ z, ‖R (f z)‖ ≤ ε := fun z => (pi_norm_le_iff_of_nonneg hε.le).2 fun j => by
    fin_cases j
    · exact ((f z).abs_re_le_norm).trans (hfball z)
    · exact ((f z).abs_im_le_norm).trans (hfball z)
  let P : ℝ × ℂ → M := fun v => ψ i (v.1, R (f v.2))
  have hPper : ∀ t z, P (t + 1, z) = P (t, z) := fun t z => hper i t _
  have hΦ : ContDiff ℝ ∞ fun v : ℝ × ℂ => (v.1, R (f v.2)) :=
    contDiff_fst.prodMk (R.contDiff.comp (hf.comp contDiff_snd))
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P := (hψ i).comp hΦ.contMDiff
  have hPd : ∀ v, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P v) := fun v => by
    have hd : HasFDerivAt (fun v : ℝ × ℂ => (v.1, R (f v.2)))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((R.comp (fderiv ℝ f v.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) v :=
      hasFDerivAt_fst.prodMk ((R.hasFDerivAt.comp v.2
        (hf.differentiable (by simp) v.2).hasFDerivAt).comp v hasFDerivAt_snd)
    have h := ((hψ i).mdifferentiableAt (x := (v.1, R (f v.2))) (by simp)).hasMFDerivAt.comp v
      hd.hasMFDerivAt
    rw [show P = ψ i ∘ fun v : ℝ × ℂ => (v.1, R (f v.2)) from rfl, h.mfderiv]
    let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ i) (v.1, R (f v.2))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((R.comp (fderiv ℝ f v.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)))
    have hD : Injective D := (himm i v.1 _ (hw v.2)).2.comp fun a b e =>
      Prod.ext (congrArg Prod.fst e :) (hfd v.2 (hR (congrArg Prod.snd e :)))
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hD⟩
  have hPl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P := fun v => by
    refine isLocalDiffeomorphAt_of_injOn
      ((isOpen_Ioo (a := v.1 - 1 / 2) (b := v.1 + 1 / 2)).prod isOpen_univ) hP.contMDiffOn
      (fun a ha a' ha' e => ?_) (fun a _ => hPd a)
      ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    obtain ⟨-, h2, k, hk⟩ := hinj i i _ _ _ _ (hw a.2) (hw a'.2) e
    have hk0 : k = 0 := by
      have h1 := abs_lt.2 (show -1 < (k : ℝ) ∧ (k : ℝ) < 1 by
        constructor <;> linarith [ha.1.1, ha.1.2, ha'.1.1, ha'.1.2])
      exact_mod_cast abs_eq_zero.1 (le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast
        (show ((|k| : ℤ) : ℝ) < (((0 : ℤ) + 1 : ℤ) : ℝ) by simpa using h1))) (abs_nonneg k))
    exact Prod.ext (by simpa [hk0] using hk.symm) (hfinj (hR h2))
  let T : Circle × ℂ → M := Link.onSolidTorus P
  have hT : T ∘ Link.tubeCover = P := funext (Link.onSolidTorus_tubeCover hPper)
  have hTl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T := fun v => by
    obtain ⟨v, rfl⟩ := Link.surjective_tubeCover v
    exact (CircleSurgery.isLocalDiffeomorph_tubeCover v).of_comp_right (hT ▸ hPl v)
  have hTi : Injective T := fun v v' e => by
    obtain ⟨v, rfl⟩ := Link.surjective_tubeCover v
    obtain ⟨v', rfl⟩ := Link.surjective_tubeCover v'
    rw [show T (Link.tubeCover v) = P v from congrFun hT v,
      show T (Link.tubeCover v') = P v' from congrFun hT v'] at e
    obtain ⟨-, h2, k, hk⟩ := hinj i i _ _ _ _ (hw v.2) (hw v'.2) e
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-k, ?_⟩) (hfinj (hR h2))
    rw [hk]; push_cast; ring
  rcases isOrientedTube_or_discConj (o := o) (K := range fun z : Circle => T (z, 0))
    (hTl.isLocalHomeomorph.isOpenEmbedding_of_injective hTi) hTl rfl with h | h
  on_goal 1 => refine ⟨_, T, h, ?_⟩
  on_goal 2 => refine ⟨_, T ∘ discConj, h, ?_⟩
  all_goals
    let c : C(Circle, M) := ⟨_, h.isOpenEmbedding.continuous.comp
      ((continuous_id.prodMk continuous_const : Continuous fun z : Circle => (z, (0 : ℂ))))⟩
    have hc : ∀ t : unitInterval, c (circlePath t) = ℓ t := fun t => by
      rw [hℓ]
      refine Eq.trans ?_ ((congrFun hT ((t : ℝ), 0)).trans ?_)
      · first | rfl | exact congrArg T (Prod.ext rfl (map_zero Complex.conjCLE))
      · simp [P, hf0, hmid]
    have h0 : c 1 = L.curve i 0 := by simpa using (hc 0).trans ℓ.source
    refine ⟨((Path.refl _).cast h0 rfl).trans p.symm, ?_⟩
    refine (AbelianizedFundamentalGroup.conj_trans _ p.symm
      (abelianizedClass (curveClass c))).trans ?_
    rw [AbelianizedFundamentalGroup.conj_curveClass c ℓ hc,
      AbelianizedFundamentalGroup.conj_homologyClass]
    refine congrArg abelianizedClass ?_
    show (Path.Homotopic.Quotient.mk p.symm).symm.trans ((Path.Homotopic.Quotient.mk ℓ).trans
      (Path.Homotopic.Quotient.mk p.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]

/-- A class of finite order is that of a curve off the knot of an oriented tube, and its multiple
by the order is homologous in the complement to a multiple of the meridian. -/
theorem IsOrientedTube.exists_linked_curve [ConnectedSpace M] (hτ : IsOrientedTube o K τ)
    (μ : C(Circle, ↥Kᶜ)) (hμ : ∀ z : Circle, (μ z : M) = τ (1, (z : ℂ))) {x₀ : M}
    (a : AbelianizedFundamentalGroup M x₀) {k : ℤ} (hk : k • a = 0) :
    ∃ (γ : C(Circle, ↥Kᶜ)) (p : Path (γ 1 : M) x₀) (r : Path (γ 1) (μ 1)) (m : ℤ),
      AbelianizedFundamentalGroup.conj p (abelianizedClass (curveClass
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)).comp γ))) = a ∧
      k • AbelianizedFundamentalGroup.conj r (abelianizedClass (curveClass γ)) =
        m • abelianizedClass (curveClass μ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let τ' : SolidTorus → M := fun v => τ (v.1, v.2)
  have ht : IsTube τ' := ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  obtain rfl : K = tubeCore τ' := hτ.range_core.symm
  have := ht.pathConnectedSpace_knotExterior
  let incl : C(↥(tubeCore τ')ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain rfl : μ = ht.torusInCompl.comp ⟨fun w => (1, w), by fun_prop⟩ :=
    ContinuousMap.ext fun w => Subtype.ext (hμ w)
  let b₀ : ↥(tubeCore τ')ᶜ := ht.torusInCompl (1, 1)
  let a₀ : knotExterior τ' := ht.isTubeFamily.boundaryTorus () (1, 1)
  let u : Path x₀ (b₀ : M) := PathConnectedSpace.somePath _ _
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _
    (Additive.toMul (AbelianizedFundamentalGroup.conj u a))
  obtain ⟨x, hx⟩ := ht.isDehnFillingBy_meridian.surjective_map a₀ g
  obtain ⟨l, hl⟩ := Quotient.exists_rep (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x)
  let γ : C(Circle, ↥(tubeCore τ')ᶜ) := l.circleCurve
  let r : Path (γ 1) b₀ := (Path.refl _).cast l.circleCurve_one rfl
  have hγ : AbelianizedFundamentalGroup.conj r (abelianizedClass (curveClass γ)) =
      abelianizedClass (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x) := by
    rw [← hl]
    exact AbelianizedFundamentalGroup.conj_curveClass γ l (fun t => l.circleCurve_exp t) r
  have hgx : abelianizedClass (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(knotExterior τ', M)) a₀ x) = AbelianizedFundamentalGroup.conj u a :=
    (congrArg abelianizedClass hx).trans (congrArg Additive.ofMul hg)
  have hincl : AbelianizedFundamentalGroup.map incl b₀
      (abelianizedClass (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x)) =
        AbelianizedFundamentalGroup.conj u a := by
    rw [← hgx]
    refine congrArg abelianizedClass ?_
    induction x using Quotient.inductionOn
    rfl
  refine ⟨γ, (r.map incl.continuous).trans u.symm, r, ?_⟩
  -- the homomorphism that kills the meridian
  let μ₀ : Abelianization (FundamentalGroup ↥(tubeCore τ')ᶜ b₀) :=
    Abelianization.of (ht.slopeLoopClass 1 0)
  let Q : FundamentalGroup ↥(tubeCore τ')ᶜ b₀ →*
      Abelianization (FundamentalGroup ↥(tubeCore τ')ᶜ b₀) ⧸ Subgroup.zpowers μ₀ :=
    (QuotientGroup.mk' _).comp Abelianization.of
  obtain ⟨Φ, hΦ⟩ := ht.exists_perm_surgery_exterior ht.isDehnFillingBy_meridian (p := 1) (q := 0)
    (hpq := isCoprime_one_left) rfl (EuclideanSpace ℝ (Fin 3)) Q
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _))
  obtain ⟨χ, hχ⟩ := exists_hom_of_mulRight _
    (ht.isDehnFillingBy_meridian.surjective_map a₀)
    (Q.comp (FundamentalGroup.map (knotExteriorToCompl τ') a₀)) Φ hΦ
  have hQ : Q (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x) ^ k = 1 := by
    have h0 : k • abelianizedClass (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(knotExterior τ', M)) a₀ x) = 0 :=
      (congrArg (k • ·) hgx).trans ((map_zsmul (AbelianizedFundamentalGroup.conj u) k a).symm.trans
        ((congrArg (AbelianizedFundamentalGroup.conj u) hk).trans (map_zero _)))
    have h1 := congrArg (Abelianization.lift χ) (congrArg Additive.toMul h0)
    rw [toMul_zsmul, map_zpow, toMul_zero, map_one] at h1
    rw [show Q (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x) =
      χ (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(knotExterior τ', M))
        a₀ x) from (hχ x).symm]
    exact (congrArg (· ^ k) (Abelianization.lift_apply_of χ _).symm).trans h1
  obtain ⟨m, hm⟩ := (QuotientGroup.eq_one_iff _).1 ((map_zpow Q _ k).trans hQ)
  refine ⟨m, ?_, ?_⟩
  · have h1 : AbelianizedFundamentalGroup.conj (r.map incl.continuous)
        (abelianizedClass (curveClass (incl.comp γ))) = AbelianizedFundamentalGroup.conj u a := by
      rw [← AbelianizedFundamentalGroup.map_curveClass,
        ← AbelianizedFundamentalGroup.map_conj, hγ]
      exact hincl
    refine (AbelianizedFundamentalGroup.conj_trans (r.map incl.continuous) u.symm
      (abelianizedClass (curveClass (incl.comp γ)))).trans ?_
    rw [h1]
    exact AbelianizedFundamentalGroup.conj_conj u u.symm a
  · let μt : C(Circle, Torus) := ⟨fun w => (1, w), by fun_prop⟩
    have hz : ∀ z, torusCurve 1 0 z = μt z := fun z => by simp [torusCurve, μt]
    have hy : ht.torusInCompl 1 = (ht.torusInCompl.comp μt) 1 :=
      (congrArg ht.torusInCompl (show (1 : Torus) = μt 1 from rfl)).trans
        (ContinuousMap.comp_apply _ _ _).symm
    have hμ0 := mapOfEq_torusBaseClass ht.torusInCompl (ht.torusInCompl.comp μt) 1 0
      (fun z => (congrArg ht.torusInCompl (hz z)).trans (ContinuousMap.comp_apply _ _ _).symm) hy
    have hr : ∀ y (hy : ht.torusInCompl 1 = y) (r' : Path (γ 1) y),
        k • AbelianizedFundamentalGroup.conj r' (abelianizedClass (curveClass γ)) =
          m • abelianizedClass (FundamentalGroup.mapOfEq ht.torusInCompl hy
            (torusBaseClass 1 0)) := by
      intro y hy r'
      subst hy
      rw [AbelianizedFundamentalGroup.conj_eq r' r, hγ]
      apply Additive.toMul.injective
      exact ((map_zpow Abelianization.of _ k).symm.trans hm.symm)
    exact (hr _ hy r).trans (congrArg (fun s => m • abelianizedClass s) hμ0)

end Canon

end
