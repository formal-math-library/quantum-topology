/-
The integrals over small spheres in a piece and in the union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.BoundaryKernel.SphereSwap
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Transport

/-!
# Small spheres in two atlases

The integrals over small spheres of a form smooth on blown-up pairs have limits at interior
points.  By Stokes' theorem the limit is an integral over the boundary minus one over the
manifold, so it does not depend on the charts: it is the same in an open piece and in the whole.

## Main results

* `QuantisationTheory.BVBFV.Union.exists_tendsto_integral_spherePair`: the limit exists.
* `QuantisationTheory.BVBFV.Union.tendsto_integral_spherePair_of_pieces`: it is that of the piece.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Module
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}

/-- **The integrals over small spheres have a limit.** -/
theorem exists_tendsto_integral_spherePair {P : PolarisedManifold n} {η : P.PairForm n}
    (h : IsSmoothOnTwoPoints P η) {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    ∃ L, Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 L) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨δ, hδ, hball, F, hF, hFη⟩ := h.exists_continuousOn_extension hy
  set e := extChartAt (𝓡∂ (n + 1)) y
  set Φ : E × ℝ × E → E × E := fun c => (c.1, c.1 + c.2.1 • c.2.2)
  set R : ℝ × E → E × ℝ × E := fun p => (e y + p.1 • p.2, p.1, -p.2) with hR
  have hRc : ContDiff ℝ ∞ R := (contDiff_const.add (contDiff_fst.smul contDiff_snd)).prodMk
    (contDiff_fst.prodMk contDiff_snd.neg)
  have hmem : ∀ r ∈ Icc (0 : ℝ) δ, ∀ u : sphere (0 : E) 1, R (r, (u : E)) ∈
      {c : E × ℝ × E | c.1 ∈ closedBall (e y) δ ∧ c.1 + c.2.1 • c.2.2 ∈ closedBall (e y) δ ∧
        0 ≤ c.2.1 ∧ c.2.2 ≠ 0} := fun r hr u => by
    refine ⟨?_, ?_, hr.1, neg_ne_zero.2 (ne_zero_of_mem_unit_sphere u)⟩
    · simp [hR, norm_smul, abs_of_nonneg hr.1, hr.2]
    · simp [hR, hδ.le]
  have hc := (continuousOn_integral_pullback_sphere (k := n) finrank_euclideanSpace_fin.symm hRc
    hF hmem 0 (left_mem_Icc.2 hδ.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hδ) Ioc_subset_Icc_self : Icc 0 δ ∈ 𝓝[>] (0 : ℝ))
  refine ⟨_, (hc.tendsto.congr' ?_).const_mul _⟩
  filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
  refine congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)) (funext fun u => ?_)
  obtain ⟨h1, h2, -, h4⟩ := hmem r (Ioc_subset_Icc_self hr) u
  have hRd : HasFDerivAt (fun v : E => R (r, v)) (fderiv ℝ (fun v : E => R (r, v)) u) (u : E) :=
    ((hRc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasFDerivAt
  have hΦd : DifferentiableAt ℝ Φ (R (r, (u : E))) := by fun_prop
  have hι : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : sphere (0 : E) 1 → E) u :=
    (contMDiff_coe_sphere (n := n) (m := ∞) u).mdifferentiableAt (by simp)
  have hg := HasMFDerivAt.comp u (hΦd.hasFDerivAt.comp (u : E) hRd).hasMFDerivAt hι.hasMFDerivAt
  have hg' := HasMFDerivAt.comp u hRd.hasMFDerivAt hι.hasMFDerivAt
  have hpair : spherePair P y r = fun v : sphere (0 : E) 1 => (e.symm (Φ (R (r, (v : E)))).1,
      e.symm (Φ (R (r, (v : E)))).2) := by
    funext v
    simp only [spherePair, Φ, hR, smul_neg, add_neg_cancel_right,
      show e.symm (e y) = y from e.left_inv (mem_extChartAt_source y), e]
  ext w
  rw [hpair]
  refine Eq.trans ?_ (Manifold.BoundaryKernel.pullback_symm_comp
    (g := fun v : sphere (0 : E) 1 => Φ (R (r, (v : E)))) hg.mdifferentiableAt (hball h1)
    (hball h2) w).symm
  rw [show (fun v : sphere (0 : E) 1 => Φ (R (r, (v : E)))) =
    (Φ ∘ fun v => R (r, v)) ∘ Subtype.val from rfl, hg.mfderiv]
  refine (Manifold.pullback_apply (I' := 𝓘(ℝ, E × ℝ × E)) _ F u w).trans ?_
  rw [show (fun v : sphere (0 : E) 1 => R (r, (v : E))) = (fun v => R (r, v)) ∘ Subtype.val from rfl,
    hg'.mfderiv]
  show F (R (r, (u : E))) _ = _
  rw [hFη _ h1 h2 hr.1 h4]
  rfl

/-- **The limit over small spheres in a piece is that in the whole.**  The manifold consists of
the piece `Q` and a rest `R`, and the form vanishes between the rest and the piece. -/
theorem tendsto_integral_spherePair_of_pieces {Q R P : PolarisedManifold n} {f : Q.M → P.M}
    {g : R.M → P.M} {j : Q.N → P.N} {k : R.N → P.N}
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hfi : Function.Injective f)
    (hg : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g) (hne : ∀ a b, g b ≠ f a)
    (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (hk : ContMDiff (𝓡 n) (𝓡 n) ∞ k)
    (hji : ∀ z, P.incl (j z) = f (Q.incl z)) (hki : ∀ z, P.incl (k z) = g (R.incl z))
    (hsum : ∀ χ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ →
      Manifold.integral (𝓡∂ (n + 1)) P.orientation χ =
        Manifold.integral (𝓡∂ (n + 1)) Q.orientation
            (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f χ) +
          Manifold.integral (𝓡∂ (n + 1)) R.orientation
            (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) g χ))
    (hbd : ∀ β : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 n) β →
      Manifold.integral (𝓡 n) P.boundaryOrientation β =
        Manifold.integral (𝓡 n) Q.boundaryOrientation (Manifold.pullback (𝓡 n) (𝓡 n) j β) +
          Manifold.integral (𝓡 n) R.boundaryOrientation (Manifold.pullback (𝓡 n) (𝓡 n) k β))
    {η : P.PairForm n} (hη : IsSmoothOnTwoPoints P η) {D : P.PairForm (n + 1)}
    (hD : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hdη : ∀ z, z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = D z)
    (hzero : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map g f) η = 0)
    {y : Q.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) {L : ℝ}
    (hL : Tendsto (fun r => chartSign Q y *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair Q y r)
          (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map f f) η))) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => chartSign P (f y) *
      Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P (f y) r) η))
      (𝓝[>] 0) (𝓝 L) := by
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  set x := f y
  have hx : I.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_apply_iff hf,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hy
  obtain ⟨L', hL'⟩ := exists_tendsto_integral_spherePair hη hx
  suffices h : L' = L by rwa [h] at hL'
  have hfs : ContMDiff I I ∞ f := hf.contMDiff
  set ιP : P.M → P.M × P.M := fun a => (a, x)
  set ιQ : Q.M → Q.M × Q.M := fun a => (a, y)
  have hιP : ContMDiff I II ∞ ιP := contMDiff_id.prodMk contMDiff_const
  have hιQ : ContMDiff I II ∞ ιQ := contMDiff_id.prodMk contMDiff_const
  have hff : ContMDiff II II ∞ (Prod.map f f) := hfs.prodMap hfs
  have hgf : ContMDiff II II ∞ (Prod.map g f) := hg.prodMap hfs
  set θ := Manifold.pullback I II ιP η
  set χ := Manifold.pullback I II ιP D with hχdef
  have hχ : Manifold.IsSmoothForm I χ := hD.pullback hιP
  have hθ : ∀ a, a ≠ x → ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I a θ) (range I)
      (extChartAt I a a) := fun a ha =>
    Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun a' => hιP a')
      (hη.contDiffWithinAt (a, x) ha)
  have hdθ : ∀ a, a ≠ x → Manifold.extDeriv I θ a = χ a := by
    intro a ha
    rw [Manifold.extDeriv_pullback_apply (Eventually.of_forall fun a' => hιP a')
      ((hη.contDiffWithinAt (ιP a) ha).differentiableWithinAt (by simp))]
    ext v
    rw [Manifold.pullback_apply, hχdef, Manifold.pullback_apply, hdη _ ha]
  -- the forms on the rest and on the piece
  have hιR : ContMDiff I II ∞ fun b : R.M => (b, y) := contMDiff_id.prodMk contMDiff_const
  have hgθ : Manifold.pullback I I g θ = 0 := by
    rw [← Manifold.pullback_comp (hιP.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
      show ιP ∘ g = Prod.map g f ∘ fun b => (b, y) from rfl,
      Manifold.pullback_comp (hgf.mdifferentiable (by simp)) (hιR.mdifferentiable (by simp)),
      hzero, Manifold.pullback_zero]
  set η₁ := Manifold.pullback II II (Prod.map f f) η
  have hfθ : Manifold.pullback I I f θ = Manifold.pullback I II ιQ η₁ := by
    rw [← Manifold.pullback_comp (hιP.mdifferentiable (by simp)) (hfs.mdifferentiable (by simp)),
      ← Manifold.pullback_comp (hff.mdifferentiable (by simp)) (hιQ.mdifferentiable (by simp))]
    rfl
  have hθ₁ : ∀ a, a ≠ y → ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB I a (Manifold.pullback I I f θ)) (range I) (extChartAt I a a) :=
    fun a ha => Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun a' => hfs a') (hθ _ fun e => ha (hfi e))
  have hdθ₁ : ∀ a, a ≠ y → Manifold.extDeriv I (Manifold.pullback I I f θ) a =
      Manifold.pullback I I f χ a := by
    intro a ha
    have ha' : f a ≠ x := fun e => ha (hfi e)
    rw [Manifold.extDeriv_pullback_apply (Eventually.of_forall fun a' => hfs a')
      ((hθ _ ha').differentiableWithinAt (by simp))]
    ext v
    rw [Manifold.pullback_apply, Manifold.pullback_apply, hdθ _ ha']
  have hdθ₂ : Manifold.pullback I I g χ = 0 := by
    funext b
    have h0 : Manifold.extDeriv I (Manifold.pullback I I g θ) b = 0 := by
      rw [hgθ]
      exact congrFun ((Manifold.extDerivLinear I R.M n).map_zero) b
    refine Eq.trans ?_ h0
    rw [Manifold.extDeriv_pullback_apply (Eventually.of_forall fun b' => hg b')
      ((hθ _ (hne y b)).differentiableWithinAt (by simp))]
    ext v
    show χ (g b) _ = Manifold.extDeriv I θ (g b) _
    rw [hdθ _ (hne y b)]
  have hinc : ∀ z, P.incl z ≠ x := fun z e => by
    have hb : P.incl z ∈ I.boundary P.M := P.isBoundary.2.2.1 ▸ mem_range_self z
    rw [e] at hb
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx) hb
  have hbs : Manifold.IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) I P.incl θ) :=
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun z =>
      Manifold.contDiffWithinAt_formInChart_pullback
        (Eventually.of_forall fun z' => P.smooth_incl z') (hθ _ (hinc z))
  have hjθ : Manifold.pullback (𝓡 n) (𝓡 n) j (Manifold.pullback (𝓡 n) I P.incl θ) =
      Manifold.pullback (𝓡 n) I Q.incl (Manifold.pullback I I f θ) := by
    rw [← Manifold.pullback_comp (P.smooth_incl.mdifferentiable (by simp))
      (hj.mdifferentiable (by simp)), ← Manifold.pullback_comp (hfs.mdifferentiable (by simp))
      (Q.smooth_incl.mdifferentiable (by simp)), show P.incl ∘ j = f ∘ Q.incl from funext hji]
  have hkθ : Manifold.pullback (𝓡 n) (𝓡 n) k (Manifold.pullback (𝓡 n) I P.incl θ) = 0 := by
    rw [← Manifold.pullback_comp (P.smooth_incl.mdifferentiable (by simp))
      (hk.mdifferentiable (by simp)), show P.incl ∘ k = g ∘ R.incl from funext hki,
      Manifold.pullback_comp (hg.mdifferentiable (by simp))
      (R.smooth_incl.mdifferentiable (by simp)), hgθ, Manifold.pullback_zero]
  -- the limits as integrals of slices
  have hsphere : ∀ (S : PolarisedManifold n) (σ : S.PairForm n) (s : S.M),
      I.IsInteriorPoint s → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        Manifold.pullback (𝓡 n) II (spherePair S s r) σ =
          Manifold.pullback (𝓡 n) I (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
            (extChartAt I s).symm (extChartAt I s s + r • (u : EuclideanSpace ℝ (Fin (n + 1)))))
            (Manifold.pullback I II (fun a => (a, s)) σ) := by
    intro S σ s hs
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
    obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hs) :
        interior (extChartAt I s).target ∈ 𝓝 (extChartAt I s s))
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hι : ContMDiff I II ∞ fun a : S.M => (a, s) := contMDiff_id.prodMk contMDiff_const
    have hc : ContMDiff (𝓡 n) I ∞ fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (extChartAt I s).symm (extChartAt I s s + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm s).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [I, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← Manifold.pullback_comp (hι.mdifferentiable (by simp)) (hc.mdifferentiable (by simp))]
    rfl
  have hP := Manifold.BoundaryKernel.integral_boundary_eq_add P.isBoundary P.smooth_incl hx hθ hχ
    hdθ (L := L') (hL'.congr' ((hsphere P η x hx).mono fun r hr => by rw [hr]; rfl))
  have hQ := Manifold.BoundaryKernel.integral_boundary_eq_add Q.isBoundary Q.smooth_incl hy hθ₁
    (hχ.pullback hfs) hdθ₁ (L := L) (hL.congr' ((hsphere Q η₁ y hy).mono fun r hr => by
      rw [hfθ, hr]; rfl))
  have hz₁ : Manifold.integral (𝓡 n) R.boundaryOrientation
      (0 : (z : R.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
    rw [← zero_smul ℝ (0 : (z : R.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ),
      Manifold.LocalCohomology.integral_smul_form _ (0 : ℝ) _ finrank_euclideanSpace_fin.symm,
      zero_mul]
  have hz₂ : Manifold.integral (𝓡∂ (n + 1)) R.orientation
      (0 : (z : R.M) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ) = 0 := by
    rw [← zero_smul ℝ (0 : (z : R.M) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      Manifold.LocalCohomology.integral_smul_form _ (0 : ℝ) _ finrank_euclideanSpace_fin.symm,
      zero_mul]
  rw [hbd _ hbs, hsum _ hχ, hjθ, hkθ, hdθ₂, hz₁, hz₂] at hP
  linarith

end QuantisationTheory.BVBFV.Union
