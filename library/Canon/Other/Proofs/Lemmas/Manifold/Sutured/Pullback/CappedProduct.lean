import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.GlueAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutGlue.ProductCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.ParallelAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.ConnectedLeaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SutureRim
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# Capped product sheets

A capped product disc has a connected rim across the sutures, so no leaves. An annulus whose two
circles are parallel to filled sutures has no filling; otherwise the capped annulus is an annulus,
or a disc with one cap, so a connected sheet of Euler characteristic at least zero, and has no bad
leaf when its narrow children are taut.

## Main results

* `Canon.Sutured.IsCappedSheet.hasNoBadLeaf_of_isProductSheet`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ}
  {Q : Piece M} {ψ : M → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Being parallel to a filled suture is a property of a circle of the rim. -/
private theorem isParallelToFilled_of_mem {x y : N} (hx : P.IsParallelToFilled φ x)
    (hy : y ∈ connectedComponentIn (P.rim φ) x) :
    P.IsParallelToFilled φ y ∧ y ∉ P.sutures := by
  obtain ⟨-, c, hc, hci, hcE, hc0, hc1, hcs⟩ := hx
  refine ⟨⟨connectedComponentIn_subset _ _ hy, c, hc, hci, hcE,
    hc0.trans (connectedComponentIn_eq hy), hc1, hcs⟩, fun hs => ?_⟩
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hc0.ge hy
  obtain rfl : t = 0 := ht
  exact hcs z 0 ⟨le_rfl, one_pos⟩ hs.2

namespace IsCappedSheet

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M] in
/-- A capped annulus with a circle that is not parallel to a filled suture is an annulus or, with
one cap, a disc, so a connected surface of Euler characteristic at least zero. -/
private theorem exists_shape (h : IsCappedSheet ι γ P φ Q ψ)
    {a : Circle × unitInterval → N} (ha : IsEmbedding a) (har : range a = P.sheet φ)
    (hrim : P.rim φ = (range fun u => a (u, 0)) ∪ range (fun u => a (u, 1)))
    (hone : ∃ x ∈ P.rim φ, ¬ P.IsParallelToFilled φ x)
    (hcomp : ∀ u, connectedComponentIn (P.rim φ) (a (u, 0)) = (range fun v => a (v, 0)) ∧
      connectedComponentIn (P.rim φ) (a (u, 1)) = range fun v => a (v, 1)) :
    IsPreconnected (Q.sheet ψ) ∧ ∃ s : ℤ, 0 ≤ s ∧ HasEulerChar (Q.sheet ψ) s := by
  classical
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := h.isFilling.exists_nhds
  have hinj : InjOn ι U := injOn_iff_injective.2 hιo.injective
  have hιc : ContinuousOn ι U := continuousOn_iff_continuous_domRestrict.2 hιo.continuous
  have hSU : P.sheet φ ⊆ U := fun y hy => hPU hy.1
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hsub : ι '' P.sheet φ ⊆ Q.sheet ψ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨h.isFilling.subset (mem_image_of_mem ι hy.1), (h.apply_image y hy.1).trans hy.2⟩
  obtain ⟨e, τ, θ, hd, hconst, hdisj, hcover, hpar⟩ := h.exists_charts
  -- a level of the sheet in a handle bounds a circle of the rim
  have hcircle : ∀ x ∈ P.filled, ∀ p ∈ handleBox, ‖p.1‖ = 1 →
      Circle.exp (θ x p.2) = 1 → ∃ y ∈ P.rim φ, P.IsParallelToFilled φ y ∧ ι y = e x p := by
    intro x hx p hp hp1 h1
    obtain ⟨y, hy, hye, -⟩ := (hd x hx).1.exists_edge_point hU hPU hιo hp hp1
    have hyr : y ∈ P.rim φ := ⟨hy, by
      rw [← h.apply_image y (Piece.edge_subset_side hy), hye, (hd x hx).2.2 p hp hp1.le, h1,
        Circle.coe_one]⟩
    exact ⟨y, hyr, (hpar y hyr).2 ⟨x, hx, p, hp, hye.symm⟩, hye⟩
  have hbox : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ t ∈ Ioo (-2 : ℝ) 2, (z, t) ∈ handleBox := fun z hz t ht =>
    ⟨mem_ball_zero_iff.2 (by linarith), ht⟩
  -- a point of the sheet outside the moved sheet is on a level in a handle
  have hout : ∀ w ∈ Q.sheet ψ, w ∉ ι '' P.sheet φ → ∃ x ∈ P.filled, ∃ p ∈ handleBox,
      ‖p.1‖ ≤ 1 ∧ e x p = w ∧ Circle.exp (θ x p.2) = 1 := by
    intro w hw hwS
    by_cases hwP : w ∈ ι '' P.side
    · obtain ⟨y, hy, rfl⟩ := hwP
      exact absurd (mem_image_of_mem ι
        (show y ∈ P.sheet φ from ⟨hy, (h.apply_image y hy).symm.trans hw.2⟩)) hwS
    · obtain ⟨x, hx, p, hp, rfl⟩ := hcover w ⟨hw.1, hwP⟩
      have hp1 : ‖p.1‖ ≤ 1 := not_lt.1 fun hlt => hwP (((hd x hx).1.mem_side p hp).2 hlt.le)
      exact ⟨x, hx, p, hp, hp1, rfl,
        Subtype.ext (by rw [← (hd x hx).2.2 p hp hp1, hw.2, Circle.coe_one])⟩
  by_cases hnone : ∀ y ∈ P.rim φ, ¬ P.IsParallelToFilled φ y
  · have heq : Q.sheet ψ = ι '' P.sheet φ := by
      refine subset_antisymm (fun w hw => by_contra fun hwS => ?_) hsub
      obtain ⟨x, hx, p, hp, -, -, h1⟩ := hout w hw hwS
      obtain ⟨y, hy, hyp, -⟩ := hcircle x hx (1, p.2) (hbox 1 (by simp) p.2 hp.2) (by simp) h1
      exact hnone y hy hyp
    have hc : Continuous (ι ∘ a) :=
      hιc.comp_continuous ha.continuous fun q => hSU (har.le (mem_range_self q))
    have hi : Injective (ι ∘ a) := fun p q hpq => ha.injective
      (hinj (hSU (har.le (mem_range_self p))) (hSU (har.le (mem_range_self q))) hpq)
    have hr : range (ι ∘ a) = Q.sheet ψ := by rw [range_comp, har, heq]
    have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      Convex.contractibleSpace (convex_Icc _ _) ⟨0, by simp⟩
    exact ⟨hr ▸ isPreconnected_range hc, 0, le_rfl,
      hasEulerChar_circle.prod_contractible.of_homeomorph
        ((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))⟩
  push Not at hnone
  obtain ⟨y₀, hy₀, hy₀p⟩ := hnone
  obtain ⟨x₀, hx₀, p₀, hp₀, hp₀e⟩ := (hpar y₀ hy₀).1 hy₀p
  obtain ⟨he₀, hθ₀, hψ₀⟩ := hd x₀ hx₀
  have hp₀1 : ‖p₀.1‖ = 1 := he₀.norm_eq_one_of_mem_edge hU hPU hιo hp₀ hy₀.1 hp₀e
  set K := connectedComponentIn (P.rim φ) y₀
  have hKr : K ⊆ P.rim φ := connectedComponentIn_subset _ _
  have hKU : K ⊆ U := fun y hy => hPU (Piece.edge_subset_side (hKr hy).1)
  -- the end that is capped
  obtain ⟨F, hF, hFK⟩ : ∃ F : Circle × unitInterval ≃ₜ Circle × unitInterval,
      (∀ q, (F q).1 = q.1) ∧ K = range fun u => a (F (u, 1)) := by
    rcases hrim.le hy₀ with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨(Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph, fun q => rfl, ?_⟩
      rw [show K = connectedComponentIn (P.rim φ) (a (u, 0)) from
        congrArg (connectedComponentIn (P.rim φ)) hu.symm, (hcomp u).1]
      simp
    · exact ⟨Homeomorph.refl _, fun q => rfl, by
        rw [show K = connectedComponentIn (P.rim φ) (a (u, 1)) from
        congrArg (connectedComponentIn (P.rim φ)) hu.symm, (hcomp u).2]
        rfl⟩
  -- only that circle is parallel
  have honly : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y → y ∈ K := by
    intro y hy hyp
    by_contra hyK
    obtain ⟨z, hz, hzp⟩ := hone
    rcases hrim.le hy₀ with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases hrim.le hy with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hyK (((congrArg (connectedComponentIn (P.rim φ)) hu.symm).trans (hcomp u).1).ge
        ⟨v, hv⟩)
    · rcases hrim.le hz with hz' | hz'
      · exact hzp (isParallelToFilled_of_mem hy₀p (by rw [← hu, (hcomp u).1]; exact hz')).1
      · exact hzp (isParallelToFilled_of_mem hyp (by rw [← hv, (hcomp v).2]; exact hz')).1
    · rcases hrim.le hz with hz' | hz'
      · exact hzp (isParallelToFilled_of_mem hyp (by rw [← hv, (hcomp v).1]; exact hz')).1
      · exact hzp (isParallelToFilled_of_mem hy₀p (by rw [← hu, (hcomp u).2]; exact hz')).1
    · exact hyK (((congrArg (connectedComponentIn (P.rim φ)) hu.symm).trans (hcomp u).2).ge
        ⟨v, hv⟩)
  set t₀ := p₀.2
  have ht₀ : Circle.exp (θ x₀ t₀) = 1 := Subtype.ext (by
    rw [← hψ₀ p₀ hp₀ hp₀1.le, hp₀e, h.apply_image y₀ hy₀.1.ge, hy₀.2, Circle.coe_one])
  -- it lies on one level
  set S := e x₀ '' (sphere (0 : ℂ) 1 ×ˢ {t₀})
  have hScpt : IsCompact S :=
    ((isCompact_sphere _ _).prod isCompact_singleton).image_of_continuousOn
      (he₀.continuousOn.mono fun p hp => by
        obtain ⟨hp1, hp2⟩ := hp
        rw [← Prod.mk.eta (p := p), mem_singleton_iff.1 hp2]
        exact hbox _ (mem_sphere_zero_iff_norm.1 hp1).le _ hp₀.2)
  have hKS : ι '' K = S := by
    refine subset_antisymm ?_ ?_
    · obtain ⟨η, hη, hgood⟩ : ∃ η > 0, ∀ t ∈ ball t₀ η,
          t ∈ Ioo (-2 : ℝ) 2 ∧ (Circle.exp (θ x₀ t) = 1 → t = t₀) := by
        obtain ⟨-, hder⟩ := hθ₀.level t₀ hp₀.2 ht₀
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ht₀
        have hI := isOpen_Ioo.mem_nhds (show t₀ ∈ Ioo (-2 : ℝ) 2 from hp₀.2)
        have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (-2 : ℝ) 2 ∧ 0 < deriv (θ x₀) t ∧
            |θ x₀ t - n * (2 * Real.pi)| < 2 * Real.pi := by
          refine Eventually.and hI ((((hθ₀.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo
            (by simp)).continuousAt hI).eventually_const_lt hder).and ?_)
          exact (((hθ₀.contDiffOn.continuousOn.continuousAt hI).sub continuousAt_const).abs
            ).eventually (gt_mem_nhds (by simpa [hn] using Real.two_pi_pos))
        obtain ⟨η, hη, hgood⟩ := Metric.eventually_nhds_iff.1 hev
        refine ⟨η, hη, fun t ht => ⟨(hgood ht).1, fun h1 => ?_⟩⟩
        have hmono : StrictMonoOn (θ x₀) (ball t₀ η) := strictMonoOn_of_deriv_pos (convex_ball _ _)
          (hθ₀.contDiffOn.continuousOn.mono fun s hs => (hgood hs).1)
          fun s hs => (hgood (show s ∈ ball t₀ η from interior_subset hs)).2.1
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
        have hlt := (hgood ht).2.2
        rw [hm, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
        have hmn : |((m - n : ℤ) : ℝ)| < 1 := by
          push_cast
          nlinarith [Real.two_pi_pos]
        obtain rfl : m = n := by
          have := abs_lt.1 (show |m - n| < 1 by exact_mod_cast hmn)
          omega
        exact hmono.injOn ht (mem_ball_self hη) (hm.trans hn.symm)
      set V := e x₀ '' (handleBox ∩ {p | p.2 ∈ ball t₀ η})
      have hV : IsOpen V := he₀.isOpen_image
        ((isOpen_ball.prod isOpen_Ioo).inter (isOpen_ball.preimage continuous_snd))
        inter_subset_left
      have hKc : IsPreconnected (ι '' K) :=
        isPreconnected_connectedComponentIn.image ι (hιc.mono hKU)
      have hsame : ∀ w ∈ ι '' K, w ∈ V → w ∈ S := by
        rintro _ ⟨y, hy, rfl⟩ ⟨p, ⟨hp, hpη⟩, hpy⟩
        have hp1 : ‖p.1‖ = 1 := he₀.norm_eq_one_of_mem_edge hU hPU hιo hp (hKr hy).1 hpy
        have h1 : Circle.exp (θ x₀ p.2) = 1 := Subtype.ext (by
          rw [← hψ₀ p hp hp1.le, hpy, h.apply_image y (hKr hy).1.ge, (hKr hy).2, Circle.coe_one])
        exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 hp1, (hgood p.2 hpη).2 h1⟩, hpy⟩
      have hcov : ι '' K ⊆ V ∪ Sᶜ := fun v _ => by
        refine or_iff_not_imp_right.2 fun hvS => ?_
        obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzv⟩ := not_not.1 hvS
        obtain rfl : t = t₀ := ht
        exact ⟨(z, t₀), ⟨hbox z (mem_sphere_zero_iff_norm.1 hz).le _ hp₀.2, mem_ball_self hη⟩, hzv⟩
      intro w hw
      refine by_contra fun hwS => ?_
      obtain ⟨v, hv, hvV, hvS⟩ := hKc V Sᶜ hV hScpt.isClosed.isOpen_compl hcov
        ⟨ι y₀, mem_image_of_mem ι (mem_connectedComponentIn hy₀),
          ⟨p₀, ⟨hp₀, mem_ball_self hη⟩, hp₀e⟩⟩
        ⟨w, hw, hwS⟩
      exact hvS (hsame v hv hvV)
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain rfl : t = t₀ := ht
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨y, hy, hyp, hye⟩ := hcircle x₀ hx₀ (z, t₀) (hbox z hz1.le t₀ hp₀.2) hz1 ht₀
      exact ⟨y, honly y hy hyp, hye⟩
  -- the cap
  set D := e x₀ '' (closedBall (0 : ℂ) 1 ×ˢ {t₀})
  have hsheet : Q.sheet ψ = ι '' P.sheet φ ∪ D := by
    refine subset_antisymm (fun w hw => or_iff_not_imp_left.2 fun hwS => ?_)
      (union_subset hsub ?_)
    · obtain ⟨x, hx, p, hp, hp1, rfl, h1⟩ := hout w hw hwS
      obtain ⟨y, hy, hyp, hye⟩ := hcircle x hx (1, p.2) (hbox 1 (by simp) p.2 hp.2) (by simp) h1
      obtain ⟨q, ⟨hq1, hq2⟩, hqe⟩ := hKS.le (mem_image_of_mem ι (honly y hy hyp))
      have hq : q ∈ handleBox := by
        rw [← Prod.mk.eta (p := q), mem_singleton_iff.1 hq2]
        exact hbox _ (mem_sphere_zero_iff_norm.1 hq1).le _ hp₀.2
      have hxx : x ∈ connectedComponentIn P.filled x₀ := by_contra fun hne =>
        disjoint_left.1 (hdisj x₀ hx₀ x hx hne) ⟨q, hq, hqe⟩
          ⟨(1, p.2), hbox 1 (by simp) p.2 hp.2, hye.symm⟩
      obtain ⟨hee, -, -⟩ := hconst x₀ hx₀ x hxx
      rw [hee] at hye ⊢
      have := he₀.injOn hq (hbox 1 (by simp) p.2 hp.2) (hqe.trans hye)
      refine ⟨p, ⟨mem_closedBall_zero_iff.2 hp1, ?_⟩, rfl⟩
      rw [this] at hq2
      exact hq2
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain rfl : t = t₀ := ht
      have hz1 := mem_closedBall_zero_iff.1 hz
      have hb := hbox z hz1 t₀ hp₀.2
      refine ⟨((he₀.height_pos_iff hb).2
        (he₀.pos _ ⟨hz, abs_le.1 (hθ₀.level t₀ hp₀.2 ht₀).1.le⟩)).le, ?_⟩
      show ψ (e x₀ (z, t₀)) = 1
      rw [hψ₀ _ hb hz1, ht₀, Circle.coe_one]
  have hmeet : D ∩ ι '' P.sheet φ ⊆ S := by
    rintro _ ⟨⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩, y, hy, hye⟩
    obtain rfl : t = t₀ := ht
    have hz1 := mem_closedBall_zero_iff.1 hz
    have h1 := (he₀.mem_side (z, t₀) (hbox z hz1 t₀ hp₀.2)).1 ⟨y, hy.1, hye⟩
    exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2 (le_antisymm hz1 h1), rfl⟩
  -- the disc and the annulus
  let c : planeDisc → ℂ := fun p => Complex.orthonormalBasisOneI.repr.symm p.1
  have hcn : ∀ p : planeDisc, ‖c p‖ ≤ 1 := fun p =>
    (LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 p.2)
  let d : planeDisc → M := fun p => e x₀ (c p, t₀)
  have hdc : Continuous d := he₀.continuousOn.comp_continuous
    ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).prodMk
      continuous_const) fun p => hbox _ (hcn p) _ hp₀.2
  have hdi : Injective d := fun p q hpq => Subtype.ext
    (Complex.orthonormalBasisOneI.repr.symm.injective
      (Prod.ext_iff.1 (he₀.injOn (hbox _ (hcn p) _ hp₀.2) (hbox _ (hcn q) _ hp₀.2) hpq)).1)
  have hdD : range d = D := by
    refine subset_antisymm (range_subset_iff.2 fun p =>
      mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 (hcn p), rfl⟩) ?_
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    obtain rfl : t = t₀ := ht
    exact ⟨⟨Complex.orthonormalBasisOneI.repr z,
      mem_closedBall_zero_iff.2 ((LinearIsometryEquiv.norm_map _ _).trans_le
        (mem_closedBall_zero_iff.1 hz))⟩, by simp [d, c]⟩
  let B : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval → M :=
    fun q => ι (a (F (circleToPlaneSphere.symm q.1, q.2)))
  have haS : ∀ q, a q ∈ P.sheet φ := fun q => har.le (mem_range_self q)
  have hBc : Continuous B := hιc.comp_continuous
    (ha.continuous.comp (F.continuous.comp (by fun_prop))) fun q => hSU (haS _)
  have hBi : Injective B := fun p q hpq => by
    have h2 := Prod.ext_iff.1 (F.injective (ha.injective (hinj (hSU (haS _)) (hSU (haS _)) hpq)))
    exact Prod.ext (circleToPlaneSphere.symm.injective h2.1) h2.2
  have hBr : range B = ι '' P.sheet φ := by
    refine subset_antisymm (range_subset_iff.2 fun q => mem_image_of_mem ι (haS _)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, rfl⟩ := har.ge hy
    exact ⟨(circleToPlaneSphere (F.symm q).1, (F.symm q).2), by simp [B]⟩
  have hB1 : B '' {q | q.2 = 1} = ι '' K := by
    rw [hFK]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, rfl, rfl⟩
      exact mem_image_of_mem ι ⟨_, rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨(circleToPlaneSphere u, 1), rfl, by simp [B]⟩
  obtain ⟨g, hgc, hgi, hgr, -⟩ := exists_disc_union_annulus hdc hdi hBc hBi (by
    rw [hB1, hKS]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ _).trans hp), rfl⟩
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain rfl : t = t₀ := ht
      have hz' := (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr z).trans
        (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨⟨Complex.orthonormalBasisOneI.repr z, mem_closedBall_zero_iff.2 hz'.le⟩, hz',
        by simp [d, c]⟩) (by rw [hdD, hBr, hB1, hKS]; exact hmeet)
  rw [hdD, hBr, union_comm, ← hsheet] at hgr
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace planeDisc :=
    Convex.contractibleSpace (convex_closedBall _ _) ⟨0, by simp⟩
  refine ⟨hgr ▸ isPreconnected_range hgc, 1, zero_le_one, ?_⟩
  exact (hasEulerChar_of_contractible (X := planeDisc)).of_homeomorph
    ((hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgr))

variable [SigmaCompactSpace M]

/-- A capped product sheet with taut narrow children has no bad leaf. -/
theorem hasNoBadLeaf_of_isProductSheet (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (h : IsCappedSheet ι γ P φ Q ψ)
    (hφ : IsProductSheet P φ)
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q', Q.IsChildOfWidth ψ δ Q' → Q'.IsTaut) :
    Q.HasNoBadLeaf ψ := by
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := h.isFilling.exists_nhds
  have hιc : ContinuousOn ι U := continuousOn_iff_continuous_domRestrict.2 hιo.continuous
  have hrimU : P.rim φ ⊆ U := fun y hy => hPU hy.1.ge
  rcases hφ.2 with hA | ⟨hs, -, -, hD, hn⟩
  swap
  · -- a disc
    obtain ⟨q, hqr, hqs⟩ := nonempty_of_ncard_ne_zero (hn.trans_ne two_ne_zero)
    have hR := hs.isPreconnected_rim hD
    have hnone : ∀ y ∈ P.rim φ, ¬ P.IsParallelToFilled φ y := fun y hy hp =>
      (isParallelToFilled_of_mem hp (hR.subset_connectedComponentIn hy subset_rfl hqr)).2 hqs
    have hrim : Q.rim ψ = ι '' P.rim φ := by
      rw [h.rim_eq, sep_eq_self_iff_mem_true.2 hnone]
    refine h.isSheet.hasNoBadLeaf_of_sutures (hrim ▸ hR.image ι (hιc.mono hrimU)) ?_
    exact ⟨ι q, hrim.ge (mem_image_of_mem ι hqr),
      (hrim.ge (mem_image_of_mem ι hqr)).1, (h.sign_rim hqr (hnone q hqr)).2.1 hqs.2⟩
  -- an annulus
  by_cases hall : ∀ y ∈ P.rim φ, P.IsParallelToFilled φ y
  · exact absurd h.isFilling (not_isFilling_of_parallel_annulus hM o hA hall ι Q)
  push Not at hall
  obtain ⟨hs, -, hnull, hsheet, hd, hp, hm, -⟩ := hA
  obtain ⟨a, ha, har, hrim, hsign, hcomp⟩ := hs.exists_annulus_ends hsheet hd hp hm
  obtain ⟨hQc, s, hs0, hχ⟩ := h.exists_shape ha har hrim hall hcomp
  -- each part of the rim comes from one circle
  have hend : ∀ i : unitInterval, i = 0 ∨ i = 1 →
      IsPreconnected (ι '' {y | y ∈ (range fun u => a (u, i)) ∧
        ¬ P.IsParallelToFilled φ y}) := by
    intro i hi
    by_cases hpar : ∃ u, P.IsParallelToFilled φ (a (u, i))
    · obtain ⟨u, hu⟩ := hpar
      rw [show {y | y ∈ (range fun u => a (u, i)) ∧ ¬ P.IsParallelToFilled φ y} = ∅ from
        eq_empty_of_forall_notMem fun y hy => hy.2 (isParallelToFilled_of_mem hu (by
          rcases hi with rfl | rfl
          exacts [(hcomp u).1.ge hy.1, (hcomp u).2.ge hy.1])).1, image_empty]
      exact isPreconnected_empty
    · rw [show {y | y ∈ (range fun u => a (u, i)) ∧ ¬ P.IsParallelToFilled φ y} =
          range fun u => a (u, i) from sep_eq_self_iff_mem_true.2 (by
            rintro _ ⟨u, rfl⟩ hu
            exact hpar ⟨u, hu⟩)]
      have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      refine (isPreconnected_range (ha.continuous.comp (Continuous.prodMk_left i))).image ι
        (hιc.mono ?_)
      rintro _ ⟨u, rfl⟩
      exact hPU (har.le (mem_range_self _)).1
  have hparts : IsPreconnected {l : Q.rim ψ | 0 < Q.sign l.1} ∧
      IsPreconnected {l : Q.rim ψ | Q.sign l.1 < 0} := by
    have hneg : ∀ y ∈ P.rim φ, ¬ P.IsParallelToFilled φ y →
        (Q.sign (ι y) < 0 ↔ P.sign y < 0) := fun y hy hyp => by
      obtain ⟨h1, h2⟩ := h.sign_rim hy hyp
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (a := (0 : ℝ)),
        h1, h2]
    constructor <;> refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    · convert hend 0 (.inl rfl) using 1
      ext w
      simp only [Subtype.exists, mem_image, mem_ofPred_eq, exists_and_left, exists_prop,
        exists_eq_right_right]
      constructor
      · rintro ⟨hw, hwr⟩
        obtain ⟨y, ⟨hy, hyp⟩, rfl⟩ := h.rim_eq.le hwr
        refine ⟨y, ⟨?_, hyp⟩, rfl⟩
        rcases hrim.le hy with hy' | ⟨u, rfl⟩
        · exact hy'
        · exact absurd ((h.sign_rim hy hyp).1.2 hw) (hsign u).2.not_gt
      · rintro ⟨_, ⟨⟨u, rfl⟩, hyp⟩, rfl⟩
        have hy := hrim.ge (.inl (mem_range_self u))
        exact ⟨(h.sign_rim hy hyp).1.1 (hsign u).1, h.rim_eq.ge (mem_image_of_mem ι ⟨hy, hyp⟩)⟩
    · convert hend 1 (.inr rfl) using 1
      ext w
      simp only [Subtype.exists, mem_image, mem_ofPred_eq, exists_and_left, exists_prop,
        exists_eq_right_right]
      constructor
      · rintro ⟨hw, hwr⟩
        obtain ⟨y, ⟨hy, hyp⟩, rfl⟩ := h.rim_eq.le hwr
        refine ⟨y, ⟨?_, hyp⟩, rfl⟩
        rcases hrim.le hy with ⟨u, rfl⟩ | hy'
        · exact absurd ((hneg _ hy hyp).1 hw) (hsign u).1.not_gt
        · exact hy'
      · rintro ⟨_, ⟨⟨u, rfl⟩, hyp⟩, rfl⟩
        have hy := hrim.ge (.inr (mem_range_self u))
        exact ⟨(hneg _ hy hyp).2 (hsign u).2, h.rim_eq.ge (mem_image_of_mem ι ⟨hy, hyp⟩)⟩
  have hdQ : Disjoint (Q.rim ψ) Q.sutures := disjoint_left.2 fun w hw hw' => by
    obtain ⟨y, ⟨hy, hyp⟩, rfl⟩ := h.rim_eq.le hw
    exact disjoint_left.1 hd hy ⟨hy.1, (h.sign_rim hy hyp).2.2 hw'.2⟩
  have hnullQ : ¬ IsNullSheet Q ψ := fun ⟨θ, hθ, hexp⟩ => hnull ⟨θ ∘ ι,
    hθ.comp (hιc.mono hPU) fun y hy => h.isFilling.subset (mem_image_of_mem ι hy),
    fun y hy => (hexp _ (h.isFilling.subset (mem_image_of_mem ι hy))).trans (h.apply_image y hy)⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  exact h.isSheet.hasNoBadLeaf (isOrientableManifold_of_manifoldOrientation o) hQc hnullQ hχ hs0
    hdQ hparts.1 hparts.2 ht

end IsCappedSheet

end Canon.Sutured

end
