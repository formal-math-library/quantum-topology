import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CoreImage
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusRegion
import Canon.Other.Proofs.Lemmas.Manifold.EssentialTorus
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus

/-!
# The exterior of a satellite knot contains an essential torus

The boundary torus of the companion's tube is incompressible in the exterior; were it boundary
parallel, the pattern would be isotopic to the core.

## Main results

* `Canon.exists_homeomorph_image_core_of_isBoundaryParallel`
* `Canon.exists_homeomorph_image_core_of_parallelMap`
* `Canon.IsSatelliteKnot.exists_isEssentialTorus`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Manifold

namespace Canon

open SolidTorus

variable {g f : Circle × ℂ → SphereThree}

/-- An essential torus stays essential under a homeomorphism of the manifold. -/
theorem IsEssentialTorus.image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}
    (h : IsEssentialTorus S) (e : M ≃ₜ N) : IsEssentialTorus (e '' S) := by
  obtain ⟨⟨⟨φ⟩, hint, hts, hinj⟩, hbp, hcp⟩ := h
  refine ⟨⟨⟨(e.image S).symm.trans φ⟩, ?_, hts.image e, hinj.image e⟩, fun hp => hbp ?_,
    fun ⟨k, hk, hk₀⟩ => hcp ⟨_, e.symm.isClosedEmbedding.comp (hk.comp
      ((e.image S).prodCongr (Homeomorph.refl _)).isClosedEmbedding), fun x => ?_⟩⟩
  · rw [← image_manifoldInterior (n := 3) e]
    exact image_mono hint
  · simpa [← image_comp] using hp.image e.symm
  · exact (congrArg e.symm (hk₀ _)).trans (e.symm_apply_apply x)

/-- The closed solid torus read in an open one. -/
theorem range_tube_eq (g : Circle × ℂ → SphereThree) :
    (range fun p : SolidTorus => g (p.1, p.2)) = g '' (univ ×ˢ closedBall 0 1) := by
  ext x
  exact ⟨fun ⟨p, hp⟩ => ⟨_, ⟨mem_univ _, p.2.2⟩, hp⟩, fun ⟨q, ⟨_, hq⟩, e⟩ => ⟨(q.1, ⟨q.2, hq⟩), e⟩⟩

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

/-- The boundary torus of a tube avoids the open part of a thinner tube inside it. -/
theorem boundary_mem_knotExterior (hg : IsOpenEmbedding g)
    (hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ g '' (univ ×ˢ ball 0 1)) (u : Torus) :
    g (u.1, (u.2 : ℂ)) ∈ knotExterior fun p : SolidTorus => f (p.1, p.2) := by
  rw [knotExterior_eq]
  exact fun h => boundary_notMem_image_ball hg u (hsub (image_mono (prod_mono_right fun w hw =>
    mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hw).le.trans one_le_two)) h))

/-- A boundary parallel boundary torus gives a product in the sphere, off the thin open tube. -/
theorem exists_parallelMap (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ g '' (univ ×ˢ ball 0 1))
    {T : Set ↥(knotExterior fun p : SolidTorus => f (p.1, p.2))}
    (hT : ∀ x, x ∈ T ↔ (x : SphereThree) ∈ range fun u : Torus => g (u.1, u.2))
    (hbp : IsBoundaryParallel T) :
    ∃ a : Torus × I → SphereThree, Continuous a ∧ Function.Injective a ∧
      (∀ u, a (u, 0) = g (u.1, u.2)) ∧ (∀ u, a (u, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      ∀ w, a w ∉ f '' (univ ×ˢ ball 0 1) := by
  have hτ : IsTube fun p : SolidTorus => f (p.1, p.2) := ⟨f, hf, fun _ => rfl⟩
  have hmem := boundary_mem_knotExterior hg hsub
  -- the torus, parametrised
  let j : Torus → T := fun u => ⟨⟨_, hmem u⟩, (hT ⟨_, hmem u⟩).2 ⟨u, rfl⟩⟩
  obtain ⟨h, hh, hh0, hh1, -⟩ := hbp
  let a : Torus × I → SphereThree := fun w => h (j w.1, w.2)
  have hac : Continuous a := continuous_subtype_val.comp (hh.continuous.comp
    ((Continuous.subtype_mk (Continuous.subtype_mk (hg.continuous.comp (by fun_prop)) _) _).prodMk
      continuous_snd))
  have hai : Function.Injective a := fun w w' e => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hh.injective (Subtype.ext e))
    have h3 := hg.injective (congrArg (fun x : T => (x.1 : SphereThree)) h1)
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 h3).1 (Subtype.ext (Prod.ext_iff.1 h3).2)) h2
  have ha0 : ∀ u, a (u, 0) = g (u.1, u.2) := fun u => congrArg Subtype.val (hh0 _)
  have hbd : ∀ u, a (u, 1) ∈ f '' (univ ×ˢ sphere 0 1) := fun u => by
    have h1 := (hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace) ▸
      hh1 (j u)
    obtain ⟨v, hv⟩ := h1
    exact ⟨(v.1, (v.2 : ℂ)), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
      congrArg Subtype.val hv⟩
  exact ⟨a, hac, hai, ha0, hbd, fun w => (knotExterior_eq f).le (h (j w.1, w.2)).2⟩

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

/-- If a product joins the boundary torus of a tube to that of a thinner tube inside it, then a
homeomorphism of the solid torus carries its core onto the thinner tube's. -/
theorem exists_homeomorph_image_core_of_parallelMap (hg : IsOpenEmbedding g)
    (hf : IsOpenEmbedding f) (hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ g '' (univ ×ˢ ball 0 1))
    {a : Torus × I → SphereThree} (hac : Continuous a) (hai : Function.Injective a)
    (ha0 : ∀ u, a (u, 0) = g (u.1, u.2)) (hbd : ∀ u, a (u, 1) ∈ f '' (univ ×ˢ sphere 0 1))
    (haE : ∀ w, a w ∉ f '' (univ ×ˢ ball 0 1)) {P : Set SolidTorus}
    (hP : (fun p : SolidTorus => g (p.1, p.2)) '' P = range fun z => f (z, 0)) :
    ∃ Φ : SolidTorus ≃ₜ SolidTorus, Φ '' range core = P := by
  classical
  obtain ⟨hAD, hpos, hRa, k, hkc, hki, hk⟩ :=
    exists_parallelMap_fills hg hf hsub hac hai ha0 hbd haE
  have hgT := boundary_notMem_image_ball hg
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  set D := f '' (univ ×ˢ closedBall (0 : ℂ) 1) with hD
  -- the homeomorphism, as a map into the sphere
  let dir : SolidTorus → Torus := fun p => (p.1, Manifold.CollaredDisc.direction (p.2 : ℂ))
  let lev : SolidTorus → I := fun p => Set.projIcc 0 1 zero_le_one (2 * (1 - ‖(p.2 : ℂ)‖))
  have hlevc : Continuous lev := continuous_projIcc.comp (by fun_prop)
  let φ : SolidTorus → SphereThree := fun p =>
    if ‖(p.2 : ℂ)‖ ≤ 1 / 2 then f (p.1, (2 : ℝ) • (p.2 : ℂ)) else a (k (dir p), lev p)
  have hdir : ContinuousOn dir {p | (p.2 : ℂ) ≠ 0} :=
    continuousOn_fst.prodMk (Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp
      (by fun_prop) fun p hp => hp)
  have hagree : ∀ p : SolidTorus, ‖(p.2 : ℂ)‖ = 1 / 2 →
      f (p.1, (2 : ℝ) • (p.2 : ℂ)) = a (k (dir p), 1) := fun p hp => by
    have h0 : (p.2 : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hp]; norm_num)
    rw [hk]
    refine congrArg f (Prod.ext rfl ?_)
    show (2 : ℝ) • (p.2 : ℂ) = _
    rw [Manifold.CollaredDisc.coe_direction h0, hp, Complex.real_smul]
    norm_num
  have hφc : Continuous φ := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hf.continuous.comp (by fun_prop)).continuousOn ?_ fun p hp => ?_
    · refine hac.comp_continuousOn ((hkc.comp_continuousOn (hdir.mono ?_)).prodMk
        hlevc.continuousOn)
      intro p hp h0
      rw [mem_ofPred_eq, h0, norm_zero] at hp
      norm_num at hp
    · rw [hagree p hp]
      congr 2
      exact Subtype.ext (by norm_num [lev, hp])
  have hval : ∀ p : SolidTorus, ¬ ‖(p.2 : ℂ)‖ ≤ 1 / 2 →
      (lev p : ℝ) = 2 * (1 - ‖(p.2 : ℂ)‖) ∧ 2 * (1 - ‖(p.2 : ℂ)‖) < 1 := fun p hp => by
    have := mem_closedBall_zero_iff.1 p.2.2
    have := not_le.1 hp
    refine ⟨?_, by linarith⟩
    rw [show lev p = _ from Set.projIcc_of_mem zero_le_one
      (show 2 * (1 - ‖(p.2 : ℂ)‖) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)]
  have hlev0 : ∀ p : SolidTorus, ‖(p.2 : ℂ)‖ = 1 → lev p = 0 := fun p hp =>
    Subtype.ext (by norm_num [lev, hp])
  have hsep : ∀ p q : SolidTorus, ‖(p.2 : ℂ)‖ ≤ 1 / 2 → ∀ hq : ¬ ‖(q.2 : ℂ)‖ ≤ 1 / 2,
      f (p.1, (2 : ℝ) • (p.2 : ℂ)) ≠ a (k (dir q), lev q) := by
    intro p q hp hq e
    have hpD : f (p.1, (2 : ℝ) • (p.2 : ℂ)) ∈ D := ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_two]; linarith)⟩, rfl⟩
    rcases (mem_closedBall_zero_iff.1 q.2.2).lt_or_eq with h' | h'
    · refine disjoint_left.1 hAD ⟨_, ⟨?_, ?_⟩, rfl⟩ (e ▸ hpD)
      · show (0 : ℝ) < lev q
        rw [(hval q hq).1]; linarith
      · show (lev q : ℝ) < 1
        rw [(hval q hq).1]; exact (hval q hq).2
    · rw [hlev0 q h', ha0] at e
      exact hgT _ (e ▸ hsub (image_mono (prod_mono_right
        (closedBall_subset_closedBall one_le_two)) hpD))
  have hφi : Function.Injective φ := by
    intro p q e
    by_cases hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2 <;> by_cases hq : ‖(q.2 : ℂ)‖ ≤ 1 / 2 <;>
      simp only [φ, hp, hq, if_true, if_false] at e
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective e)
      exact Prod.ext h1 (Subtype.ext (smul_right_injective ℂ (two_ne_zero : (2 : ℝ) ≠ 0) h2))
    · exact (hsep p q hp hq e).elim
    · exact (hsep q p hq hp e.symm).elim
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hai e)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hki h1)
      have h5 : ‖(p.2 : ℂ)‖ = ‖(q.2 : ℂ)‖ := by
        have := congrArg Subtype.val h2
        simp only [(hval p hp).1, (hval q hq).1] at this
        linarith
      refine Prod.ext h3 (Subtype.ext ?_)
      have h6 : ∀ r : SolidTorus, ¬ ‖(r.2 : ℂ)‖ ≤ 1 / 2 → (r.2 : ℂ) ≠ 0 := fun r hr h0 => by
        rw [h0, norm_zero] at hr
        norm_num at hr
      rw [← Manifold.PantsDomain.norm_mul_coe_direction (h6 p hp),
        ← Manifold.PantsDomain.norm_mul_coe_direction (h6 q hq), h5]
      exact congrArg (fun u : Circle => (‖(q.2 : ℂ)‖ : ℂ) * (u : ℂ)) h4
  have hrange : range φ = range fun p : SolidTorus => g (p.1, p.2) := by
    rw [range_tube_eq]
    refine subset_antisymm (range_subset_iff.2 fun p => ?_) fun x hx => ?_
    · by_cases hp : ‖(p.2 : ℂ)‖ ≤ 1 / 2
      · simp only [φ, hp, if_true]
        refine image_mono (prod_mono_right ball_subset_closedBall) (hsub ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩)
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
        linarith
      · simp only [φ, hp, if_false]
        rcases (mem_closedBall_zero_iff.1 p.2.2).lt_or_eq with h' | h'
        · exact image_mono (prod_mono_right ball_subset_closedBall)
            (hpos _ _ (by rw [(hval p hp).1]; linarith))
        · rw [hlev0 p h', ha0]
          exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, rfl⟩
    · by_cases hxD : x ∈ D
      · obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hxD
        have hw1 := mem_closedBall_zero_iff.1 hw
        refine ⟨(z, ⟨(2 : ℝ)⁻¹ • w, mem_closedBall_zero_iff.2 (by
          rw [norm_smul]; norm_num; linarith)⟩), ?_⟩
        have : ‖(2 : ℝ)⁻¹ • w‖ ≤ 1 / 2 := by rw [norm_smul]; norm_num; linarith
        simp only [φ, this, if_true, smul_inv_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      · have hxa : x ∈ range a := by
          obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
          rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
          · exact hRa ⟨⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩, hxD⟩
          · exact ⟨((q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩), 0), ha0 _⟩
        obtain ⟨⟨u, t⟩, rfl⟩ := hxa
        obtain ⟨v, rfl⟩ : ∃ v, k v = u := by
          obtain ⟨q, ⟨-, hq⟩, e⟩ := hbd u
          refine ⟨(q.1, ⟨q.2, hq⟩), ?_⟩
          exact (Prod.ext_iff.1 (hai ((hk (q.1, ⟨q.2, hq⟩)).trans e))).1
        have ht : (t : ℝ) < 1 := t.2.2.lt_of_ne fun ht => hxD (by
          rw [show t = 1 from Subtype.ext ht]
          exact image_mono (prod_mono_right sphere_subset_closedBall) (hbd _))
        set s : ℝ := 1 - (t : ℝ) / 2 with hs
        have hs0 : 1 / 2 < s := by rw [hs]; linarith
        have hn : ‖s • (v.2 : ℂ)‖ = s := by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
        refine ⟨(v.1, ⟨s • (v.2 : ℂ), mem_closedBall_zero_iff.2 (hn.trans_le
          (by linarith [t.2.1]))⟩), ?_⟩
        simp only [φ, hn, not_le.2 hs0, if_false]
        have hdv : Manifold.CollaredDisc.direction (s • (v.2 : ℂ)) = v.2 := by
          rw [Complex.real_smul]
          exact Manifold.PantsDomain.direction_smul_circle (by linarith) _
        simp only [dir, hdv, Prod.mk.eta]
        congr 2
        refine Subtype.ext ?_
        show (Set.projIcc 0 1 zero_le_one (2 * (1 - ‖s • (v.2 : ℂ)‖)) : ℝ) = t
        rw [hn, hs, show 2 * (1 - (1 - (t : ℝ) / 2)) = t by ring, Set.projIcc_val zero_le_one t]
  let χ : SolidTorus → SphereThree := fun p => g (p.1, p.2)
  have hχ : IsEmbedding χ := IsTube.isEmbedding ⟨g, hg, fun _ => rfl⟩
  let e : SolidTorus ≃ₜ SolidTorus :=
    ((hφc.isClosedEmbedding hφi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      hχ.toHomeomorph.symm
  have he : ∀ p, χ (e p) = φ p := fun p =>
    congrArg Subtype.val (hχ.toHomeomorph.apply_symm_apply _)
  refine ⟨e, image_injective.2 hχ.injective ?_⟩
  rw [hP, ← range_comp, ← range_comp]
  congr 1
  funext z
  show χ (e (core z)) = _
  rw [he]
  simp [φ, core]

/-- If the boundary torus of a tube is parallel to that of a thinner tube inside it, then a
homeomorphism of the solid torus carries its core onto the thinner tube's. -/
theorem exists_homeomorph_image_core_of_isBoundaryParallel (hg : IsOpenEmbedding g)
    (hf : IsOpenEmbedding f) (hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ g '' (univ ×ˢ ball 0 1))
    {T : Set ↥(knotExterior fun p : SolidTorus => f (p.1, p.2))}
    (hT : ∀ x, x ∈ T ↔ (x : SphereThree) ∈ range fun u : Torus => g (u.1, u.2))
    (hbp : IsBoundaryParallel T) {P : Set SolidTorus}
    (hP : (fun p : SolidTorus => g (p.1, p.2)) '' P = range fun z => f (z, 0)) :
    ∃ Φ : SolidTorus ≃ₜ SolidTorus, Φ '' range core = P := by
  obtain ⟨a, hac, hai, ha0, hbd, haE⟩ := exists_parallelMap hg hf hsub hT hbp
  exact exists_homeomorph_image_core_of_parallelMap hg hf hsub hac hai ha0 hbd haE hP

/-- Where handles can be straightened, the exterior of a satellite knot contains an essential
torus. -/
theorem IsSatelliteKnot.exists_isEssentialTorus (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {K : Set SphereThree} (hK : IsSatelliteKnot K) {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτK : tubeCore τ = K) : ∃ T : Set (knotExterior τ), IsEssentialTorus T := by
  obtain ⟨P, C, hP, hC, χ, hχ, rfl, rfl⟩ := hK
  obtain ⟨g, hg, hgχ⟩ := id hχ
  obtain ⟨f₀, hf₀, hfτ⟩ := hτ
  obtain rfl : χ = fun p => g (p.1, p.2) := funext hgχ
  obtain rfl : τ = fun p => f₀ (p.1, p.2) := funext hfτ
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  have hU : IsOpen U := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hcoreU : ∀ z, f₀ (z, 0) ∈ U := fun z => by
    obtain ⟨p, hp, e⟩ : f₀ (z, 0) ∈ (fun p : SolidTorus => g (p.1, p.2)) '' P :=
      hτK ▸ ⟨z, rfl⟩
    exact ⟨_, ⟨mem_univ _,
      mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hP.subset_openPart hp)⟩, e⟩
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_pos_image_subset hf₀.continuous hU hcoreU
  obtain ⟨ψ, -, hψ⟩ := exists_homeomorph_knotExterior_radius hf₀ (r := r / 2) (by linarith)
    (by linarith)
  let f : Circle × ℂ → SphereThree := fun q => f₀ (q.1, (r / 2 : ℝ) * q.2)
  have hf : IsOpenEmbedding f := hf₀.comp (IsOpenEmbedding.id.prodMap
    (Homeomorph.mulLeft₀ ((r / 2 : ℝ) : ℂ) (by
      exact_mod_cast (by linarith : r / 2 ≠ 0))).isOpenEmbedding)
  have hsub : f '' (univ ×ˢ closedBall 0 2) ⊆ U := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    refine hr ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
    nlinarith [mem_closedBall_zero_iff.1 hq]
  suffices ∃ T : Set (knotExterior fun p : SolidTorus => f (p.1, p.2)), IsEssentialTorus T by
    obtain ⟨T, hT⟩ := this
    let e := ((ψ.image _).trans (Homeomorph.setCongr hψ)).symm
    exact ⟨e '' T, hT.image e⟩
  set τ' : SolidTorus → SphereThree := fun p => f (p.1, p.2)
  set χ : SolidTorus → SphereThree := fun p => g (p.1, p.2)
  have hτ' : IsTube τ' := ⟨f, hf, fun _ => rfl⟩
  have hcore : χ '' P = range fun z => f (z, 0) := by
    rw [← hτK]
    simp [tubeCore, Function.comp_def, core, f]
  have hgT := boundary_notMem_image_ball hg
  have hmem : ∀ u : Torus, g (u.1, u.2) ∈ knotExterior τ' := boundary_mem_knotExterior hg hsub
  let j : Torus → knotExterior τ' := fun u => ⟨_, hmem u⟩
  have hj : IsEmbedding j := by
    refine ((hg.continuous.comp (by fun_prop)).subtype_mk _).isClosedEmbedding (fun u v e => ?_)
      |>.isEmbedding
    have h1 := hg.injective (congrArg Subtype.val e)
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
  let φ := hj.toHomeomorph
  have hPc : IsCompact P := by
    obtain ⟨τP, hτP, rfl⟩ := hP.isTameKnot
    exact isCompact_range (hτP.isEmbedding.continuous.comp (by unfold core; fun_prop))
  have : CompactSpace (knotExterior τ') := isCompact_iff_compactSpace.1 (knotExterior_eq f ▸
    (hf.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact)
  refine ⟨range j, ⟨⟨φ.symm⟩, ?_, ?_, ?_⟩, fun hbp => ?_,
    not_isCuspParallel_of_compactSpace (range_nonempty j)⟩
  · rintro _ ⟨u, rfl⟩
    by_contra hn
    obtain ⟨v, hv⟩ :=
      (hτ'.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace).le hn
    exact hgT u (hsub ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2
      ((Circle.norm_coe v.2).trans_le one_le_two)⟩, congrArg Subtype.val hv⟩)
  · -- a product neighbourhood in the exterior
    obtain ⟨η, hη, hηE⟩ : ∃ η : ℝ, 0 < η ∧ ∀ u : Torus, ∀ t : ℝ, |t| ≤ η →
        g (collarPoint (u, t)) ∈ (f '' (univ ×ˢ closedBall 0 1))ᶜ := by
      have hc : Continuous fun w : Torus × ℝ => g (collarPoint w) :=
        hg.continuous.comp isOpenEmbedding_collarPoint.continuous
      have hDc : IsClosed (f '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
      obtain ⟨A, B, -, hB, hA', hB', hAB⟩ := generalized_tube_lemma isCompact_univ
        (isCompact_singleton (x := (0 : ℝ))) (hDc.isOpen_compl.preimage hc) (by
          rintro ⟨u, t⟩ ⟨-, rfl⟩ h
          refine hgT u (hsub ?_)
          simpa [collarPoint] using image_mono (prod_mono_right
            (closedBall_subset_closedBall one_le_two)) h)
      obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB 0 (hB' rfl)
      refine ⟨η / 2, by linarith, fun u t ht => hAB ⟨hA' (mem_univ u), hηB ?_⟩⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith
    let F : Torus × Ioo (-1 : ℝ) 1 → SphereThree := fun w => g (collarPoint (w.1, η * w.2))
    have hF : IsOpenEmbedding F :=
      hg.comp (isOpenEmbedding_collarPoint.comp (IsOpenEmbedding.id.prodMap
        ((Homeomorph.mulLeft₀ η hη.ne').isOpenEmbedding.comp
          isOpen_Ioo.isOpenEmbedding_subtypeVal)))
    have hFE : ∀ w, F w ∈ knotExterior τ' := fun w => by
      rw [knotExterior_eq]
      refine fun h => hηE w.1 _ ?_ (image_mono (prod_mono_right ball_subset_closedBall) h)
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le (abs_le.2 ⟨w.2.2.1.le, w.2.2.2.le⟩)
    let c : range j × Ioo (-1 : ℝ) 1 → knotExterior τ' := fun w =>
      ⟨F (φ.symm w.1, w.2), hFE _⟩
    refine ⟨c, ⟨?_, ?_⟩, fun x => Subtype.ext ?_⟩
    · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        (hF.isEmbedding.comp (φ.symm.prodCongr (Homeomorph.refl _)).isEmbedding)
    · have : range c = Subtype.val ⁻¹' range F := by
        ext x
        exact ⟨fun ⟨w, hw⟩ => ⟨_, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ =>
          ⟨(φ w.1, w.2), Subtype.ext (by simpa [c] using hw)⟩⟩
      rw [this]
      exact hF.isOpen_range.preimage continuous_subtype_val
    · obtain ⟨u, rfl⟩ := φ.surjective x
      show g (collarPoint (φ.symm (φ u), η * 0)) = _
      rw [φ.symm_apply_apply]
      simp [collarPoint, φ, j]
  · intro x
    have hQ : ∀ u : Torus, χ (boundaryMap u) ∈ (χ '' P)ᶜ := fun u ⟨p, hp, e⟩ =>
      boundaryMap_notMem_openPart u
        ((IsTube.isEmbedding (τ := χ) ⟨g, hg, fun _ => rfl⟩).injective e ▸ hP.subset_openPart hp)
    let ι : C(Torus, ↥(χ '' P)ᶜ) := ⟨fun u => ⟨χ (boundaryMap u), hQ u⟩,
      ((hg.continuous.comp (by fun_prop : Continuous fun p : SolidTorus => (p.1, (p.2 : ℂ)))).comp
        continuous_boundaryMap).subtype_mk _⟩
    let incl : C(knotExterior τ', ↥(χ '' P)ᶜ) := ⟨fun y => ⟨y, by
      rw [mem_compl_iff, hcore]
      rintro ⟨z, hz⟩
      exact (knotExterior_eq f).le y.2 ⟨(z, 0), ⟨mem_univ _, by simp⟩, hz⟩⟩, by fun_prop⟩
    have h1 := injective_map_companionTorus hH ⟨g, hg, fun _ => rfl⟩ hC hPc hP.subset_openPart
      hP.not_subset_ball ι (fun _ => rfl) (φ.symm x)
    refine fundamentalGroup_map_injective_of_comp (g := incl) ?_
    have hcomp : incl.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(range j, knotExterior τ')) =
        ι.comp (φ.symm : C(range j, Torus)) := ContinuousMap.ext fun y => by
      obtain ⟨u, rfl⟩ := φ.surjective y
      refine Subtype.ext ?_
      show g (u.1, (u.2 : ℂ)) = χ (boundaryMap (φ.symm (φ u)))
      rw [φ.symm_apply_apply]
      rfl
    rw [hcomp]
    intro p q hpq
    refine (fundamentalGroup_map_bijective_of_homeomorph φ.symm x).1 (h1 ?_)
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact hpq
  · obtain ⟨Φ, hΦ⟩ := exists_homeomorph_image_core_of_isBoundaryParallel hg hf hsub
      (T := range j) (fun x => ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩,
        fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩) hbp hcore
    exact hP.not_isotopic_core (hΦ ▸ areAmbientIsotopic_image_core Φ)

end Canon

end
