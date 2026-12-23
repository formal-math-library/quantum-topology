import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternBall
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.OpenExtension
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusBicollar
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusTheorem
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.UnknotKernel
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.NestedTubes

/-!
# An essential torus in the exterior makes a knot a satellite

An essential torus bounds a solid torus in the sphere. The knot lies in it, the core of that solid
torus is knotted, and the knot is a satellite pattern there.

## Main results

* `Canon.IsEssentialTorus.isSatelliteKnot`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

open SolidTorus

variable {g f : Circle × ℂ → SphereThree}

/-- The meridian of the boundary torus is not null-homotopic in it. -/
theorem not_nullhomotopic_meridianCurve :
    ¬ (⟨fun z : Circle => ((1, z) : Torus), by fun_prop⟩ : C(Circle, Torus)).Nullhomotopic :=
  fun h => by
    have := h.comp_right (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle))
    exact not_nullhomotopic_id_sphere (E := ℂ) this

/-- Two parametrisations of one embedded torus differ by a homeomorphism of the torus. -/
theorem exists_homeomorph_of_range_eq {a b : Torus → SphereThree} (ha : IsEmbedding a)
    (hb : Continuous b) (hbi : Injective b) (h : range a = range b) :
    ∃ M : Torus ≃ₜ Torus, ∀ u, a (M u) = b u := by
  have hmem : ∀ u, b u ∈ range a := fun u => h.ge (mem_range_self u)
  choose m hm using hmem
  have hmc : Continuous m := ha.continuous_iff.2 (hb.congr fun v => (hm v).symm)
  have hmi : Injective m := fun u v e => hbi ((hm u).symm.trans ((congrArg a e).trans (hm v)))
  have hms : Surjective m := fun v => by
    obtain ⟨u, hu⟩ : a v ∈ range b := h.le (mem_range_self v)
    exact ⟨u, ha.injective ((hm u).trans hu)⟩
  exact ⟨hmc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m ⟨hmi, hms⟩), hm⟩

/-- A connected set off the boundary of a solid torus lies in its open part, provided the
boundary torus does not compress into the complement of a part of the set. -/
theorem subset_image_ball_of_essential (hg : IsOpenEmbedding g) {D K : Set SphereThree}
    (hD : IsPreconnected D) (hKD : K ⊆ D) (hoff : ∀ u : Torus, g (u.1, u.2) ∉ D)
    (hess : ∀ γ : C(Circle, Torus), ∀ c : C(Circle, ↥Kᶜ),
      (∀ z, (c z : SphereThree) = g ((γ z).1, ((γ z).2 : ℂ))) → c.Nullhomotopic →
        γ.Nullhomotopic) :
    D ⊆ g '' (univ ×ˢ ball 0 1) := by
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  have hUo : IsOpen U := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hVc : IsClosed (g '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed
  have hcl : D ⊆ U ∪ (g '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ := fun x hx => by
    by_cases h : x ∈ g '' (univ ×ˢ closedBall (0 : ℂ) 1)
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
      · exact Or.inl ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
      · exact absurd hx (hoff (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩))
    · exact Or.inr h
  have hdis : Disjoint U (g '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ :=
    disjoint_compl_right.mono_left (image_mono (prod_mono_right ball_subset_closedBall))
  by_cases hne : (D ∩ U).Nonempty
  · exact hD.subset_left_of_subset_union hUo hVc.isOpen_compl hdis hcl hne
  exfalso
  -- otherwise the meridian disc avoids the knot
  have hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 → g (1, w) ∈ Kᶜ := fun w hw h => by
    rcases hcl (hKD h) with h' | h'
    · exact hne ⟨_, hKD h, h'⟩
    · exact h' ⟨(1, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  refine not_nullhomotopic_meridianCurve (hess _
    ⟨fun z : Circle => ⟨g (1, (z : ℂ)), hdisc _ (Circle.norm_coe z).le⟩,
      (hg.continuous.comp (by fun_prop)).subtype_mk _⟩ (fun z => rfl) ?_)
  refine ⟨⟨g (1, 0), hdisc 0 (by simp)⟩, ⟨⟨⟨fun w => ⟨g (1, (1 - (w.1 : ℝ)) • (w.2 : ℂ)),
    hdisc _ (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 w.1.2.2)]; linarith [w.1.2.1])⟩,
    (hg.continuous.comp (by fun_prop)).subtype_mk _⟩,
    fun z => Subtype.ext (by simp), fun z => Subtype.ext (by simp)⟩⟩⟩

/-- A knot whose closed tube lies in the open part of a solid torus is the image of a tame knot
there. -/
theorem exists_pattern (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : (range fun z => f (z, 0)) ⊆ g '' (univ ×ˢ ball 0 1)) :
    ∃ P : Set SolidTorus, IsTameKnot P ∧ P ⊆ openPart ∧
      (fun p : SolidTorus => g (p.1, p.2)) '' P = range fun z => f (z, 0) := by
  set χ : SolidTorus → SphereThree := fun p => g (p.1, p.2)
  have hχ : IsTube χ := ⟨g, hg, fun _ => rfl⟩
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_pos_image_subset hf.continuous
    (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)) fun z => hsub ⟨z, rfl⟩
  have hfr : ∀ p, f (squeezeTube r p) ∈ range χ := fun p => by
    obtain ⟨q, ⟨-, hq⟩, e⟩ :=
      hr ⟨squeezeTube r p, ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt hr0 p).le⟩,
        rfl⟩
    exact ⟨(q.1, ⟨q.2, ball_subset_closedBall hq⟩), e⟩
  let j : Circle × ℂ → SolidTorus := fun p => hχ.isEmbedding.toHomeomorph.symm ⟨_, hfr p⟩
  have hj : ∀ p, χ (j p) = f (squeezeTube r p) := fun p =>
    congrArg Subtype.val (hχ.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hfs : IsOpenEmbedding fun p => f (squeezeTube r p) :=
    hf.comp (isOpenEmbedding_squeezeTube r)
  have hjo : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp ?_ hχ.isEmbedding.continuous
      (by simpa only [Function.comp_def, hj] using hfs.isEmbedding), ?_⟩
    · exact hχ.isEmbedding.toHomeomorph.symm.continuous.comp (hfs.continuous.subtype_mk _)
    · have : range j = χ ⁻¹' range fun p => f (squeezeTube r p) := by
        ext x
        exact ⟨fun ⟨p, hp⟩ => ⟨p, (hj p).symm.trans (congrArg χ hp)⟩,
          fun ⟨p, hp⟩ => ⟨p, hχ.isEmbedding.injective ((hj p).trans hp)⟩⟩
      rw [this]
      exact hfs.isOpen_range.preimage hχ.isEmbedding.continuous
  set P := range fun z => j (z, 0) with hP
  have hPK : χ '' P = range fun z => f (z, 0) := by
    rw [hP, ← range_comp]
    congr 1
    funext z
    exact (hj (z, 0)).trans (congrArg f (squeezeTube_zero r z))
  refine ⟨P, ⟨fun p => j (p.1, p.2), ⟨j, hjo, fun _ => rfl⟩, by
    rw [hP]; simp [tubeCore, Function.comp_def, core]⟩, fun p hp => ?_, hPK⟩
  obtain ⟨q, ⟨-, hq⟩, e⟩ := hsub (hPK ▸ mem_image_of_mem χ hp)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hg.injective e)
  show ‖(p.2 : ℂ)‖ < 1
  rw [← show q.2 = (p.2 : ℂ) from h2]
  exact mem_ball_zero_iff.1 hq

/-- If the knot is the image of a pattern isotopic to the core of a solid torus whose boundary is
a torus `T` of the exterior, then `T` is boundary parallel. -/
theorem isBoundaryParallel_of_isotopic_core (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hDU : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1))
    {T : Set ↥(knotExterior fun p : SolidTorus => f (p.1, p.2))}
    {s : Torus → SphereThree} (hs : IsEmbedding s) (hsT : range s = Subtype.val '' T)
    (M : Torus ≃ₜ Torus) (hM : ∀ u, s (M u) = g (u.1, u.2)) {P : Set SolidTorus}
    (hP : (fun p : SolidTorus => g (p.1, p.2)) '' P = range fun z => f (z, 0))
    (hcore : AreAmbientIsotopic P (range core)) : IsBoundaryParallel T := by
  obtain ⟨h, -, hh⟩ := hcore
  obtain ⟨F, hF, hFh⟩ := exists_openEmbedding_extension h.symm
  have hg' : IsOpenEmbedding (g ∘ F) := hg.comp hF
  have hgh : ∀ p : SolidTorus, g (F (p.1, p.2)) = (fun p : SolidTorus => g (p.1, p.2)) (h.symm p) :=
    fun p => congrArg g (hFh p)
  have hball' : g ∘ F '' (univ ×ˢ closedBall 0 1) = g '' (univ ×ˢ closedBall 0 1) := by
    rw [← range_tube_eq (g ∘ F), ← range_tube_eq g]
    exact (congrArg range (funext hgh)).trans
      (h.symm.surjective.range_comp fun p : SolidTorus => g (p.1, p.2))
  obtain ⟨b, hb⟩ := exists_boundary_restriction h.symm
  have hgb : ∀ u : Torus, g (F (u.1, u.2)) = g ((b u).1, (b u).2) := fun u =>
    (hgh (boundaryMap u)).trans (congrArg (fun p : SolidTorus => g (p.1, p.2)) (hb u))
  have hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g ∘ F '' (univ ×ˢ ball 0 1) := fun x hx => by
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hball'.ge
      (image_mono (prod_mono_right ball_subset_closedBall) (hDU hx))
    rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
    · exact ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
    · refine absurd (hDU hx) ?_
      rw [show (g ∘ F) q = g ((b (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩)).1,
        (b (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩)).2) from
          hgb (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩)]
      exact boundary_notMem_image_ball hg _
  obtain ⟨k, hk, hk0, hk1, hkr⟩ := exists_product_of_nested_tubes hH hg' hf (by
    rw [← hP, ← show h.symm '' range core = P by
      rw [← hh]; exact h.symm_image_image P, ← range_comp, ← range_comp]
    exact congrArg range (funext fun z => (hgh (core z)).symm)) hsub
  have hkE : ∀ w, k w ∈ knotExterior fun p : SolidTorus => f (p.1, p.2) := fun w => by
    rw [knotExterior_eq]
    exact (hkr.le (mem_range_self w)).2
  let N : Torus ≃ₜ Torus := b.trans M
  have hN : ∀ u, k (u, 0) = s (N u) := fun u => by
    rw [hk0]
    exact (hgb u).trans (hM (b u)).symm
  have hev : ∀ u, s u ∈ Subtype.val '' T := fun u => hsT ▸ ⟨u, rfl⟩
  choose v hvT hv using hev
  let t : Torus → T := fun u => ⟨v u, hvT u⟩
  have htc : Continuous t := Continuous.subtype_mk (IsEmbedding.subtypeVal.continuous_iff.2
    (hs.continuous.congr fun u => (hv u).symm)) _
  have htb : Bijective t := by
    refine ⟨fun u u' h => ?_, fun x => ?_⟩
    · have h1 := congrArg (fun y : T => (y.1 : SphereThree)) h
      simp only [t, hv] at h1
      exact hs.injective h1
    · obtain ⟨u, hu⟩ := hsT.ge (mem_image_of_mem Subtype.val x.2)
      exact ⟨u, Subtype.ext (Subtype.ext ((hv u).trans hu))⟩
  let Tt : Torus ≃ₜ T := htc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective t htb)
  have := Tt.compactSpace
  refine ⟨fun w => ⟨k (N.symm (Tt.symm w.1), w.2), hkE _⟩, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · refine (((hk.continuous.comp (by fun_prop)).subtype_mk _)).isClosedEmbedding fun w w' h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hk.injective (congrArg Subtype.val h))
    exact Prod.ext (Tt.symm.injective (N.symm.injective h1)) h2
  · obtain ⟨u, rfl⟩ := Tt.surjective x
    refine Subtype.ext ?_
    show k (N.symm (Tt.symm (Tt u)), 0) = _
    rw [Tt.symm_apply_apply, hN, N.apply_symm_apply]
    exact (hv u).symm
  · rw [IsTube.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
      ⟨f, hf, fun _ => rfl⟩]
    obtain ⟨q, ⟨-, hq⟩, e'⟩ := hk1 (N.symm (Tt.symm x))
    exact ⟨(q.1, ⟨q.2, hq⟩), Subtype.ext e'⟩
  · intro x hx
    rw [manifoldBoundary_eq_empty_of_homeomorph_torus Tt.symm] at hx
    exact hx.elim

/-- Where handles can be straightened, a knot whose exterior contains an essential torus is a
satellite knot. -/
theorem IsEssentialTorus.isSatelliteKnot (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {K : Set SphereThree} {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hτK : tubeCore τ = K)
    {T : Set (knotExterior τ)} (hT : IsEssentialTorus T) : IsSatelliteKnot K := by
  obtain ⟨f, hf, hfτ⟩ := hτ
  obtain rfl : τ = fun p => f (p.1, p.2) := funext hfτ
  obtain rfl : K = range fun z => f (z, 0) := by
    rw [← hτK]
    simp [tubeCore, Function.comp_def, core]
  obtain ⟨e, he, heD, heT, hinj⟩ := exists_bicollar_of_isIncompressibleTorus hf hT.1
  obtain ⟨χ, ⟨g, hg, hgχ⟩, hχb⟩ := exists_tube_of_bicollared_torus hH he
  obtain rfl : χ = fun p => g (p.1, p.2) := funext hgχ
  have hemb : IsEmbedding fun u : Torus => e (u, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨M, hM⟩ := exists_homeomorph_of_range_eq hemb
    (hg.continuous.comp (by fun_prop : Continuous fun v : Torus => (v.1, (v.2 : ℂ))))
    (hg.injective.comp fun u v h => Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2))
    (by rw [← hχb, ← range_comp]; rfl)
  set K := range fun z => f (z, 0) with hK
  set D := f '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hKD : K ⊆ D := range_subset_iff.2 fun z => ⟨(z, 0), ⟨mem_univ _, by simp⟩, rfl⟩
  have hoff : ∀ u : Torus, g (u.1, u.2) ∉ D := fun u h => heD (M u, 0) ((hM u).symm ▸ h)
  have hess : ∀ γ : C(Circle, Torus), ∀ c : C(Circle, ↥Kᶜ),
      (∀ z, (c z : SphereThree) = g ((γ z).1, ((γ z).2 : ℂ))) → c.Nullhomotopic →
        γ.Nullhomotopic := by
    intro γ c hc hnull
    let ι : C(Torus, ↥Kᶜ) := ⟨fun u => ⟨e (u, 0), fun h => heD _ (hKD h)⟩,
      (he.continuous.comp (by fun_prop)).subtype_mk _⟩
    have h1 := nullhomotopic_of_injective ι ((M : C(Torus, Torus)).comp γ)
      (hinj ι (fun _ => rfl) _) (by
        convert hnull using 1
        exact ContinuousMap.ext fun z => Subtype.ext ((hM (γ z)).trans (hc z).symm))
    have h2 := h1.comp_right (M.symm : C(Torus, Torus))
    convert h2 using 1
    exact ContinuousMap.ext fun z => (M.symm_apply_apply (γ z)).symm
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  -- the tube of the knot lies in the open solid torus
  have hDU : D ⊆ g '' (univ ×ˢ ball 0 1) := subset_image_ball_of_essential hg
    ((isPreconnected_univ.prod (convex_closedBall (0 : ℂ) 1).isPreconnected).image _
      hf.continuous.continuousOn) hKD hoff hess
  obtain ⟨P, hPt, hPo, hPK⟩ := exists_pattern hg hf (hKD.trans hDU)
  have hχ : IsTube fun p : SolidTorus => g (p.1, p.2) := ⟨g, hg, fun _ => rfl⟩
  refine ⟨P, _, ⟨hPt, hPo, ?_, ?_⟩, ?_, _, hχ, rfl, hPK⟩
  · -- the pattern lies in no ball
    rintro ⟨b, hb, hPb⟩
    obtain ⟨tP, htP, htPc⟩ := hPt
    have hPc : IsCompact P := htPc ▸ isCompact_range (htP.isEmbedding.continuous.comp
      (by unfold core; fun_prop))
    obtain ⟨c, hc, hnull⟩ := exists_meridian_nullhomotopic_of_subset_ball hPc hb hPb
    let X : C(↥Pᶜ, ↥Kᶜ) := ⟨fun x => ⟨g (x.1.1, x.1.2), fun h => x.2 (by
      rw [hK, ← hPK] at h
      exact hχ.isEmbedding.injective.mem_set_image.1 h)⟩,
      (hχ.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
    exact not_nullhomotopic_meridianCurve (hess _ (X.comp c)
      (fun z => congrArg (fun p : SolidTorus => g (p.1, p.2)) (hc z)) (hnull.comp_right X))
  · -- the pattern is not isotopic to the core
    exact fun hcore =>
      hT.2.1 (isBoundaryParallel_of_isotopic_core hH hg hf hDU hemb heT M hM hPK hcore)
  · -- the companion is knotted
    intro hC
    have hT0 := hC.not_injective_map_torus hχ.torusInCompl (1, 1)
    obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ hT0
    obtain ⟨rr, hrr⟩ := hχ.exists_retraction
    let X : C(knotExterior fun p : SolidTorus => g (p.1, p.2), ↥Kᶜ) := ⟨fun x => ⟨x, fun h =>
      (knotExterior_eq g).le x.2 (hDU (hKD h))⟩, by fun_prop⟩
    refine hγ (hess γ ((X.comp rr).comp (hχ.torusInCompl.comp γ)) (fun z => ?_) ?_)
    · exact congrArg Subtype.val (hrr _)
    · exact hnull.comp_right _

end Canon

end
