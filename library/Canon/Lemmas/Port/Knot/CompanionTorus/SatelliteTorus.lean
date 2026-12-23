import Canon.Lemmas.Port.Knot.CompanionTorus.SolidTorusMotion
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusCurve
import Canon.Lemmas.Port.Knot.SolidTorusPattern
import Canon.Lemmas.Port.Manifold.ConvexBody
import Canon.Lemmas.Port.Knot.CompanionTorus.InjectiveTorus
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusRegion
import Canon.Lemmas.Port.Manifold.Bicollar
import Canon.Lemmas.Port.Manifold.ProjectivePlane
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Manifold.ProductLine
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Lemmas.Port.Manifold.Surface.Transport
import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Mathlib.Topology.LocalAtTarget

/-!
# The exterior of a satellite knot contains an essential torus

The boundary torus of the companion's tube is incompressible in the exterior; were it boundary
parallel, the pattern would be isotopic to the core.

## Main results

* `Port.exists_homeomorph_image_core_of_isBoundaryParallel`
* `Port.exists_homeomorph_image_core_of_parallelMap`
* `Port.IsSatelliteKnot.exists_isEssentialTorus`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Manifold

namespace Port

open SolidTorus

variable {g f : Circle × ℂ → SphereThree}

/-- The exterior of a tube read in an open one. -/
theorem knotExterior_eq (f : Circle × ℂ → SphereThree) :
    knotExterior (fun p : SolidTorus => f (p.1, p.2)) = (f '' (univ ×ˢ ball 0 1))ᶜ := by
  simp only [tubeExterior, iUnion_const, image_openPart_eq]

/-- The points of the outer boundary torus lie outside the open tube. -/
theorem boundary_notMem_image_ball (hg : IsOpenEmbedding g) (u : Torus) :
    g (u.1, (u.2 : ℂ)) ∉ g '' (univ ×ˢ ball 0 1) := by
  rintro ⟨q, ⟨-, hq⟩, e⟩
  rw [hg.injective e, mem_ball_zero_iff] at hq
  simp [Circle.norm_coe] at hq

/-- Such a product fills the space between the two tubes. -/
theorem exists_parallelMap_fills (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ g '' (univ ×ˢ ball 0 1))
    {a : Torus × I → SphereThree} (hac : Continuous a) (hai : Function.Injective a)
    (ha0 : ∀ u, a (u, 0) = g (u.1, u.2)) (hbd : ∀ u, a (u, 1) ∈ f '' (univ ×ˢ sphere 0 1))
    (haE : ∀ w, a w ∉ f '' (univ ×ˢ ball 0 1)) :
    Disjoint (a '' {w | 0 < (w.2 : ℝ) ∧ (w.2 : ℝ) < 1}) (f '' (univ ×ˢ closedBall 0 1)) ∧
      (∀ u (t : I), 0 < (t : ℝ) → a (u, t) ∈ g '' (univ ×ˢ ball 0 1)) ∧
      g '' (univ ×ˢ ball 0 1) \ f '' (univ ×ˢ closedBall 0 1) ⊆ range a ∧
      ∃ k : Torus → Torus, Continuous k ∧ Function.Injective k ∧
        ∀ v : Torus, a (k v, 1) = f (v.1, v.2) := by
  have hgT := boundary_notMem_image_ball hg
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  set D := f '' (univ ×ˢ closedBall (0 : ℂ) 1) with hD
  have hUo : IsOpen U := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hUc : IsPreconnected U := (isPreconnected_univ.prod
    (convex_ball (0 : ℂ) 1).isPreconnected).image _ hg.continuous.continuousOn
  -- the open product
  set A := a '' {w | 0 < (w.2 : ℝ) ∧ (w.2 : ℝ) < 1} with hA
  have hAo : IsOpen A := by
    let c : Torus × Ioo (0 : ℝ) 1 → SphereThree := fun w => a (w.1, ⟨w.2, w.2.2.1.le, w.2.2.2.le⟩)
    have hco : IsOpenMap c := by
      refine isOpenMap_of_injective_interior (n := 3) (fun w => ?_)
        (fun y : SphereThree => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
        (hac.comp (by fun_prop)) fun w w' e => ?_
      · have hw : IsOpenEmbedding fun w : Torus × Ioo (0 : ℝ) 1 =>
            UnknotTube.tube (collarPoint (w.1, (w.2 : ℝ))) :=
          UnknotTube.isOpenEmbedding_tube.comp (isOpenEmbedding_collarPoint.comp
            (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))
        have : Nonempty (Torus × Ioo (0 : ℝ) 1) := ⟨w⟩
        exact ⟨hw.toOpenPartialHomeomorph _, mem_univ w⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hai e)
        exact Prod.ext h1 (Subtype.ext (congrArg (fun t : I => (t : ℝ)) h2 : (w.2 : ℝ) = w'.2))
    convert hco.isOpen_range using 1
    ext x
    exact ⟨fun ⟨w, hw, e⟩ => ⟨(w.1, ⟨w.2, hw⟩), e⟩,
      fun ⟨w, e⟩ => ⟨_, w.2.2, e⟩⟩
  have hclo : D ⊆ closure (f '' (univ ×ˢ ball (0 : ℂ) 1)) := by
    refine subset_trans ?_ (image_closure_subset_closure_image hf.continuous)
    rw [closure_prod_eq, closure_ball (0 : ℂ) one_ne_zero, closure_univ]
  have hAD : Disjoint A D := by
    refine Disjoint.mono_right hclo (Disjoint.closure_right ?_ hAo)
    refine disjoint_left.2 ?_
    rintro _ ⟨w, -, rfl⟩
    exact haE w
  have ht0 : ∀ u, a (u, 1) ∈ U := fun u => hsub (image_mono
    (prod_mono_right (sphere_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)))
    (hbd u))
  have hpos : ∀ u (t : I), 0 < (t : ℝ) → a (u, t) ∈ U := by
    intro u t ht
    have hcomp : IsPreconnected (a '' ({u} ×ˢ {s : I | 0 < (s : ℝ)})) := by
      refine (isPreconnected_singleton.prod ?_).image _ hac.continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_Ioc (a := (0 : ℝ)) (b := 1) using 1
      ext s
      exact ⟨fun ⟨s', hs', e⟩ => e ▸ ⟨hs', s'.2.2⟩, fun hs => ⟨⟨s, hs.1.le, hs.2⟩, hs.1, rfl⟩⟩
    have hcl : a '' ({u} ×ˢ {s : I | 0 < (s : ℝ)}) ⊆
        U ∪ (g '' (univ ×ˢ closedBall 0 1))ᶜ := by
      rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
      by_cases hin : a w ∈ g '' (univ ×ˢ closedBall 0 1)
      · obtain ⟨q, ⟨-, hq⟩, e⟩ := hin
        rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
        · exact Or.inl ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, e⟩
        · have h2 := hai (e.symm.trans (ha0 (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩)).symm)
          rw [h2] at hw
          simp at hw
      · exact Or.inr hin
    exact hcomp.subset_left_of_subset_union hUo
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono (prod_mono_right ball_subset_closedBall))) hcl
      ⟨a (u, 1), mem_image_of_mem _ ⟨rfl, by simp⟩, ht0 u⟩ (mem_image_of_mem _ ⟨rfl, ht⟩)
  -- the product fills the space between the tubes
  set R := U \ D
  have hAR : A ⊆ R := fun x hx => ⟨by
    obtain ⟨w, hw, rfl⟩ := hx
    exact hpos w.1 w.2 hw.1, disjoint_left.1 hAD hx⟩
  have hRa : R ⊆ range a := by
    have hR : IsPreconnected R := isPreconnected_diff_tube hUc hf one_pos
      ((image_mono (prod_mono_right (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))))).trans hsub)
    intro x hx
    by_contra hxa
    have hne : A.Nonempty := ⟨_, mem_image_of_mem a
      (x := ((1, 1), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))
      (show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num)⟩
    obtain ⟨y, hyR, hyA, hyB⟩ := hR A (range a)ᶜ hAo (isCompact_range hac).isClosed.isOpen_compl
      (fun y hy => by
        by_cases hya : y ∈ range a
        · obtain ⟨⟨u, t⟩, rfl⟩ := hya
          refine Or.inl ⟨(u, t), ⟨?_, ?_⟩, rfl⟩
          · refine t.2.1.lt_of_ne' fun ht => hgT u ?_
            rw [← ha0 u, ← show t = 0 from Subtype.ext ht]
            exact hy.1
          · refine t.2.2.lt_of_ne fun ht => hy.2 ?_
            rw [show t = 1 from Subtype.ext ht]
            exact image_mono (prod_mono_right sphere_subset_closedBall) (hbd u)
        · exact Or.inr hya)
      (hne.mono fun y hy => ⟨hAR hy, hy⟩) ⟨x, hx, hxa⟩
    obtain ⟨w, -, e⟩ := hyA
    exact hyB ⟨w, e⟩
  have hsph : ∀ v : Torus, ∃ u, a (u, 1) = f (v.1, v.2) := by
    intro v
    have h1 : f (v.1, (v.2 : ℂ)) ∈ closure R := by
      let p : ℝ → SphereThree := fun s => f (v.1, s • (v.2 : ℂ))
      have hp : p 1 = f (v.1, v.2) := by simp [p]
      rw [← hp]
      refine map_mem_closure (s := Ioo (1 : ℝ) 2) (hf.continuous.comp (by fun_prop))
        (by rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]; exact ⟨le_rfl, by norm_num⟩)
        fun s hs => ?_
      have hn : ‖s • (v.2 : ℂ)‖ = s := by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
      refine ⟨hsub ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (hn.trans_le hs.2.le)⟩, rfl⟩, ?_⟩
      rintro ⟨q, ⟨-, hq⟩, e⟩
      rw [hf.injective e, mem_closedBall_zero_iff] at hq
      exact absurd hs.1 (not_lt.2 (hn.ge.trans hq))
    obtain ⟨⟨u, t⟩, hut⟩ := closure_minimal hRa (isCompact_range hac).isClosed h1
    refine ⟨u, ?_⟩
    rcases t.2.2.lt_or_eq with ht | ht
    · rcases t.2.1.lt_or_eq with ht' | ht'
      · refine absurd ?_ (disjoint_left.1 hAD ⟨(u, t), ⟨ht', ht⟩, hut⟩)
        exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, rfl⟩
      · rw [show t = 0 from Subtype.ext ht'.symm, ha0] at hut
        refine absurd (hsub ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩) (hut ▸ hgT u)
        exact mem_closedBall_zero_iff.2 ((Circle.norm_coe _).trans_le one_le_two)
    · rw [← hut, show t = 1 from Subtype.ext ht]
  choose k hk using hsph
  have hkc : Continuous k := by
    have hemb : IsEmbedding fun u => a (u, 1) :=
      ((hac.comp (by fun_prop)).isClosedEmbedding (hai.comp (Prod.mk_left_injective _))).isEmbedding
    rw [hemb.continuous_iff]
    exact (hf.continuous.comp (by fun_prop : Continuous fun v : Torus => (v.1, (v.2 : ℂ)))).congr
      fun v => (hk v).symm
  have hki : Function.Injective k := fun v v' e => by
    have h1 := hf.injective ((hk v).symm.trans ((congrArg (fun u => a (u, 1)) e).trans (hk v')))
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
  exact ⟨hAD, hpos, hRa, k, hkc, hki, hk⟩

end Port

end
