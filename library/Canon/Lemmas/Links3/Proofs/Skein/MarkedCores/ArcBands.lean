import Canon.Lemmas.Links3.Proofs.Skein.MarkedCores.FramedArcs

/-!
# Rectangles along framed arcs with framing along the boundary

A framed arc of a thickened surface which leaves the boundary transversally, with framing along the
boundary there, is the middle line of a rectangle with horizontal ends.  Thin rectangles about
disjoint arcs and thin annuli about disjoint loops are disjoint and embedded.

## Main results

* `Published3.Links.MarkedCores.exists_motion_along_boundary`: motions of the surface along its
  boundary.
* `Published3.Links.MarkedCores.IsFramedArc.exists_germ`: rectangles along framed arcs.
* `Published3.Links.MarkedCores.IsRectangleGerm.exists_pos_forall_isBandSystem`: thin bands are
  disjoint and embedded.
-/

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.MarkedCores

open Published3.Links.Tangles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A motion of the surface which moves a boundary point along the boundary with a given
velocity. -/
theorem exists_motion_along_boundary [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {x : F}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    ∃ (P : EuclideanSpace ℝ (Fin 2) × F → F) (σ : EuclideanSpace ℝ (Fin 2)),
      IsMotion P ∧ pushVec P x σ = v := by
  obtain ⟨ψ, hψ, hψ0, -⟩ := exists_isPositiveHalfPlaneChart (o := o) hx (W := univ) univ_mem
  have hd : ∀ p, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p) := hψ.bijective_differential
  obtain ⟨δ, P, hδ, hP, hPv⟩ := exists_halfPlaneMove hψ.1 hψ.2.1 hd contDiff_squareBump
    (fun v hv => squareBump_eq_zero hv) (EuclideanSpace.single 1 1) (k := fun _ => 0)
    (fun v => by simp) (fun v => by simp)
  have h00 : (𝓡∂ 2) (halfPlanePoint 0) = 0 := by
    change (halfPlanePoint 0).1 = 0
    rw [val_halfPlanePoint (by simp)]
    ext i
    fin_cases i <;> simp
  have hne : pushVec P x 1 ≠ 0 := by
    rw [← hψ0, hPv, h00, squareBump_eq_one (by simp), mul_one]
    intro h
    have : δ • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      (hd _).1 (h.trans (map_zero _).symm)
    exact hδ.ne' ((smul_eq_zero.1 this).resolve_right (by simp))
  have h0 : pushVec P x 1 0 = 0 := hP.pushVec_apply_zero hx 1
  have h1 : pushVec P x 1 1 ≠ 0 := fun h1 => hne (by
    ext i
    fin_cases i
    exacts [h0, h1])
  -- the parameter is read off the second coordinate
  have hpr : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
      (fun σ : EuclideanSpace ℝ (Fin 2) => σ 1) 0 (EuclideanSpace.proj (1 : Fin 2)) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
  refine ⟨fun q => P (q.1 1, q.2), !₂[0, v 1 / pushVec P x 1 1], ⟨?_, fun y => ?_, fun σ => ?_⟩, ?_⟩
  · exact hP.contMDiff.comp (((contDiff_piLp_apply 2).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  · exact hP.zero y
  · exact hP.exists_diffeomorph (σ 1)
  · have h2 := (HasMFDerivAt.comp (g := fun r => P (r, x)) (0 : EuclideanSpace ℝ (Fin 2))
      ((hP.contMDiff_orbit x).mdifferentiableAt (by simp)).hasMFDerivAt hpr).mfderiv
    refine (DFunLike.congr_fun h2 _).trans ?_
    change pushVec P x (v 1 / pushVec P x 1 1) = v
    rw [show v 1 / pushVec P x 1 1 = (v 1 / pushVec P x 1 1) • (1 : ℝ) by simp, map_smul]
    ext i
    fin_cases i
    · simp [h0, hv]
    · simp [h1]

/-- **Germs of rectangles along framed arcs** whose framing runs along the boundary at the ends. -/
theorem IsFramedArc.exists_germ [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {γ : ℝ → FramedPoint F} (h : IsFramedArc γ)
    (htr : ∀ b, (arcVelocity (fun u => (γ u).proj) (endTime b)).1 0 ≠ 0)
    (ht : ∀ b, (γ (endTime b)).vector.1 0 = 0 ∧ (γ (endTime b)).vector.2 = 0) :
    ∃ G : ℝ × ℝ → F × ℝ, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ G (Icc 0 1 ×ˢ univ) ∧
      (∀ t, G (t, 0) = (γ t).proj) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, differential 𝓘(ℝ) thickeningModel (fun s => G (t, s)) 0 1 =
        (γ t).vector) ∧
      ∀ b s, (𝓡∂ 2).IsBoundaryPoint (G (endTime b, s)).1 ∧
        (G (endTime b, s)).2 = (γ (endTime b)).proj.2 := by
  have hI : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ t).proj.1 := fun t ht' =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((h.boundary_iff t (Ioo_subset_Icc_self ht')).1 hb).elim ht'.1.ne' ht'.2.ne
  have hB : ∀ b, (𝓡∂ 2).IsBoundaryPoint (γ (endTime b)).proj.1 := fun b =>
    (h.boundary_iff _ (by cases b <;> simp [endTime])).2 (by cases b <;> simp [endTime])
  choose P σ hP hσ using fun b => exists_motion_along_boundary o (hB b) (ht b).1
  -- the part of the framing which vanishes at the ends
  set w : ℝ → Vec3 := fun t => (γ t).vector -
    ((1 - t) • ((pushVec (P false) (γ t).proj.1 (σ false), 0) : Vec3) +
      t • ((pushVec (P true) (γ t).proj.1 (σ true), 0) : Vec3)) with hw
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (γ t).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn h.smooth
  have hwγ : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(γ t).proj, w t⟩ : FramedPoint F)) (Icc 0 1) := by
    have h1 : ∀ b, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => liftVec (P b) (γ t).proj (σ b, 0)) (Icc 0 1) := fun b =>
      (contMDiff_liftVec (hP b)).comp_contMDiffOn (hγ.prodMk contMDiffOn_const)
    have h2 := contMDiffOn_combination (r := fun t => 1 - t) (r' := fun t => t) (h1 false) (h1 true)
      (contDiffOn_const.sub contDiffOn_id) contDiffOn_id
    refine (contMDiffOn_combination (v := fun t => (γ t).vector) (r := fun _ => 1)
      (r' := fun _ => -1) h.smooth h2 contDiffOn_const contDiffOn_const).congr fun t _ => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change w t = (1 : ℝ) • (γ t).vector + (-1 : ℝ) • _
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
  have hw0 : ∀ b, w (endTime b) = 0 := fun b => by
    have e : ((pushVec (P b) (γ (endTime b)).proj.1 (σ b), 0) : Vec3) = (γ (endTime b)).vector :=
      Prod.ext (hσ b) (ht b).2.symm
    cases b
    · change (γ 0).vector - ((1 - 0 : ℝ) • _ + (0 : ℝ) • _) = 0
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact sub_eq_zero.2 e.symm
    · change (γ 1).vector - ((1 - 1 : ℝ) • _ + (1 : ℝ) • _) = 0
      rw [sub_self, one_smul, zero_smul, zero_add]
      exact sub_eq_zero.2 e.symm
  -- the vectors along the surface which vanish at the ends
  have hV : IsShadowFamily fun z : ℝ × ℝ =>
      surfacePart (⟨(γ z.2).proj, w z.2⟩ : FramedPoint F) := by
    have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, endTime b = t := by
      rintro t (rfl | rfl)
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨contMDiff_surfacePart.comp_contMDiffOn
      (hwγ.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2),
      fun u _ t ht => hI t ht, fun u _ t ht => ?_, fun u _ t ht => ?_, fun u _ t ht => ?_⟩
    · obtain ⟨b, rfl⟩ := hend t ht
      exact hB b
    · obtain ⟨b, rfl⟩ := hend t ht
      exact congrArg Prod.fst (hw0 b)
    · obtain ⟨b, rfl⟩ := hend t ht
      have htI : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
      have h1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => (γ t).proj.1) (Icc 0 1) (endTime b) :=
        ((contMDiff_fst.comp_contMDiffOn hγ) _ htI).mdifferentiableWithinAt (by simp)
      have h2 : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t => (γ t).proj.2) (Icc 0 1) (endTime b) :=
        ((contMDiff_snd.comp_contMDiffOn hγ) _ htI).mdifferentiableWithinAt (by simp)
      have h3 := htr b
      rw [show (fun t => (γ t).proj) = fun t => ((γ t).proj.1, (γ t).proj.2) from rfl,
        arcVelocity_prodMk_fst htI h1 h2] at h3
      rw [← derivWithin_extChartAt_apply h1 htI] at h3
      exact h3
  have hC : IsCompact ((fun t => (γ t).proj.1) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn (contMDiff_fst.comp_contMDiffOn hγ).continuousOn
  obtain ⟨k, E, hE, hk⟩ := exists_isFlowOut hC
  set p : ℝ → TangentBundle (𝓡∂ 2) F := fun t => surfacePart (⟨(γ t).proj, w t⟩ : FramedPoint F)
  set R : ℝ × ℝ → F := fun z => P false (z.2 • (1 - z.1) • σ false, E (scale z.2 (p z.1))) with hR
  set S : ℝ × ℝ → F := fun z => P true (z.2 • z.1 • σ true, R z) with hS
  have hE0 : ∀ t, E (scale 0 (p t)) = (γ t).proj.1 := fun t => hE.zero _ (zero_smul ℝ _)
  have hEs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => E (scale z.2 (p z.1)))
      (Icc 0 1 ×ˢ univ) := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (((0 : ℝ), z.1), z.2) := by fun_prop
    exact (hE.contMDiffOn _ hV).comp h1.contMDiff.contMDiffOn
      fun z hz => ⟨⟨left_mem_Icc.2 zero_le_one, hz.1⟩, hz.2⟩
  have hRs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ R (Icc 0 1 ×ˢ univ) := by
    have h0 : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 • (1 - z.1) • σ false := by fun_prop
    exact (hP false).contMDiff.comp_contMDiffOn (h0.contMDiff.contMDiffOn.prodMk hEs)
  have hSs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ S (Icc 0 1 ×ˢ univ) := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 • z.1 • σ true := by fun_prop
    exact (hP true).contMDiff.comp_contMDiffOn (h1.contMDiff.contMDiffOn.prodMk hRs)
  refine ⟨fun z => (S z, (γ z.1).proj.2 + z.2 * (γ z.1).vector.2), ?_, fun t => ?_, fun t ht => ?_,
    fun b s => ⟨?_, ?_⟩⟩
  · have h1 : ContDiffOn ℝ ∞ (fun t => (γ t).proj.2) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hγ)
    have h2 : ContDiffOn ℝ ∞ (fun t => (γ t).vector.2) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_vector_snd.comp_contMDiffOn h.smooth)
    exact hSs.prodMk ((h1.comp contDiffOn_fst fun z hz => hz.1).add
      (contDiffOn_snd.mul (h2.comp contDiffOn_fst fun z hz => hz.1))).contMDiffOn
  · refine Prod.ext ?_ ?_
    · change S (t, 0) = _
      simp only [hS, hR, zero_smul, (hP _).zero, hE0]
    · change (γ t).proj.2 + 0 * _ = _
      rw [zero_mul, add_zero]
  · have hslice : ∀ {f : ℝ × ℝ → F}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (Icc 0 1 ×ˢ univ) →
        MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun s => f (t, s)) 0 := fun hf =>
      (contMDiffOn_univ.1 (hf.comp (contDiff_prodMk_right t).contMDiff.contMDiffOn
        fun s _ => ⟨ht, mem_univ s⟩)).mdifferentiableAt (by simp)
    have hI : (𝓡∂ 2).IsInteriorPoint (γ t).proj.1 ∨ (w t).1 = 0 := by
      by_cases hte : t ∈ Ioo (0 : ℝ) 1
      · exact .inl (hI t hte)
      · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
          rcases ht.1.eq_or_lt with rfl | h0
          · exact ⟨false, rfl⟩
          · exact ⟨true, (ht.2.eq_of_not_lt fun h1 => hte ⟨h0, h1⟩).symm⟩
        exact .inr (congrArg Prod.fst (hw0 b))
    have hheight : ∀ c : ℝ, HasDerivAt (fun s : ℝ => (γ t).proj.2 + s * c) c 0 := fun c => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (γ t).proj.2
    have hpair : ∀ {f : ℝ → F} (c : ℝ), MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) f 0 →
        (differential 𝓘(ℝ) thickeningModel (fun s => (f s, (γ t).proj.2 + s * c)) 0 1 : Vec3) =
          (differential 𝓘(ℝ) (𝓡∂ 2) f 0 1, c) := fun c hf => by
      refine (congrArg (fun L : ℝ →L[ℝ] Vec3 => L 1)
        (hf.hasMFDerivAt.prodMk (hheight c).hasFDerivAt.hasMFDerivAt).mfderiv).trans
        (Prod.ext rfl ?_)
      change (ContinuousLinearMap.toSpanSingleton ℝ c : ℝ →L[ℝ] ℝ) 1 = c
      simp
    have hEv : differential 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => E (scale s (p t))) 0 1 = (w t).1 :=
      congrArg Prod.fst ((hpair (w t).2 (hslice hEs)).symm.trans
        (hE.differential_follow (p := (⟨(γ t).proj, w t⟩ : FramedPoint F)) (hk _ ⟨t, ht, rfl⟩) hI))
    refine (hpair (γ t).vector.2 (hslice hSs)).trans (Prod.ext (Eq.trans
      (differential_push (hP true).contMDiff (hP true).zero (hslice hRs) (t • σ true)) ?_) rfl)
    have h1 : differential 𝓘(ℝ) (𝓡∂ 2) (fun s => R (t, s)) 0 1 = _ :=
      differential_push (hP false).contMDiff (hP false).zero (hslice hEs) ((1 - t) • σ false)
    have hR0 : R (t, 0) = (γ t).proj.1 := by simp only [hR, zero_smul, (hP _).zero, hE0]
    rw [h1, hEv, hR0, hE0, map_smul, map_smul]
    change _ + (_ + ((γ t).vector.1 - ((1 - t) • _ + t • _))) = (γ t).vector.1
    abel
  · change (𝓡∂ 2).IsBoundaryPoint (S (endTime b, s))
    rw [hS, hR]
    simp only [(hP _).isBoundaryPoint_iff]
    rw [hE.zero _ (show vec (scale s (p (endTime b))) = 0 from
      (congrArg (fun v : Vec3 => s • v.1) (hw0 b)).trans (smul_zero s))]
    exact hB b
  · change (γ (endTime b)).proj.2 + s * _ = _
    rw [(ht b).2, mul_zero, add_zero]

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {G : Fin m → ℝ × ℝ → F × ℝ}

/-- Maps of rectangles with their ends over the boundary, which are embedded along their middle
lines and transversal to the boundary there. -/
structure IsRectangleGerm (G : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  smooth : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (G j) Skein.bandRect
  boundary : ∀ j, ∀ p ∈ Skein.bandRect, p.1 = 0 ∨ p.1 = 1 →
    G j p ∈ thickeningModel.boundary (F × ℝ)
  independent : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![bandVel (G j) (t, 0), bandAcross (G j) (t, 0)]
  interior : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G j (t, 0)).1
  transverse : ∀ j b, (bandVel (G j) (endTime b, 0)).1 0 ≠ 0
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    G i (s, 0) = G j (t, 0) → i = j ∧ s = t

/-- Thin bands about annuli and germs of rectangles are systems of bands. -/
theorem IsRectangleGerm.exists_pos_forall_isBandSystem [T2Space F] (h : IsRectangleGerm G)
    (hc : Skein.IsBandFamily thickeningModel c)
    (hd : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, c i (s, 0) ≠ G j (t, 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Skein.IsBandSystem thickeningModel (Skein.thinBand r c) (Skein.thinBand r G) := by
  have hI : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the rectangles
  obtain ⟨ε₁, hε₁, hnear, hinj⟩ := exists_pos_forall_isBand_near (P := ℝ)
    (Φ := fun j x => G j x.2)
    (fun j => (h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
    (fun j x hx => h.boundary j x.2 hx.2) (K := {0} ×ˢ Skein.bandRect)
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)) (prod_mono_left (subset_univ _))
    (h := fun x => |x.2.2|) continuous_snd.snd.abs
    (fun j x hx h0 => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = 0 := abs_nonpos_iff.1 h0
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' := (band_apply (G j) (t, 0) v).symm.trans hv
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.independent j t hx.2.1) _ _ hv'
      exact Prod.ext h1 h2)
    (fun i j x hx y hy h0 h0' he heq => by
      obtain ⟨u, t, s⟩ := x
      obtain ⟨u', t', s'⟩ := y
      obtain rfl : u = u' := he
      obtain rfl : s = 0 := abs_nonpos_iff.1 h0
      obtain rfl : s' = 0 := abs_nonpos_iff.1 h0'
      obtain ⟨rfl, rfl⟩ := h.injective i j t hx.2.1 t' hy.2.1 heq
      exact ⟨rfl, rfl⟩)
    (fun j x hx h0 hb => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = 0 := abs_nonpos_iff.1 h0
      by_contra hne
      push Not at hne
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (Skein.TangleStack.mem_boundary_prod_real_iff.1 hb)
        (h.interior j t ⟨hx.2.1.1.lt_of_ne' hne.1, hx.2.1.2.lt_of_ne hne.2⟩))
    fun j x hx h0 hte => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = 0 := abs_nonpos_iff.1 h0
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
        rcases hte with e' | e'
        exacts [⟨false, e'.symm⟩, ⟨true, e'.symm⟩]
      exact h.transverse j b
  -- annuli and rectangles
  have hcross : ∀ q : Fin n × Fin m, ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Skein.bandRect, |p.2| + |p'.2| ≤ δ → c q.1 p ≠ G q.2 p' := by
    rintro ⟨i, j⟩
    obtain ⟨δ, hδ, H⟩ := exists_pos_forall_notMem_of_isCompact
      (K := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Skein.bandRect)
      (g := fun x : (ℝ × ℝ) × (ℝ × ℝ) => (c i x.1, G j x.2))
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
      (((hc.1 i).continuous.comp continuous_fst).continuousOn.prodMk
        ((h.smooth j).continuousOn.comp continuousOn_snd fun x hx => hx.2))
      isClosed_diagonal (h := fun x => |x.1.2| + |x.2.2|)
      (continuous_fst.snd.abs.add continuous_snd.snd.abs)
      fun x hx h0 he => by
        obtain ⟨⟨t, s⟩, t', s'⟩ := x
        have e1 : s = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg s'])
        have e2 : s' = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg s])
        subst e1 e2
        exact hd i j t t' hx.2.1 he
    exact ⟨δ, hδ, fun p hp p' hp' hle => H (p, p') ⟨hp, hp'⟩ hle⟩
  choose ε₂ hε₂ hcross using hcross
  have hsmall : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ ε := fun hε =>
    nhdsWithin_le_nhds (eventually_le_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hsmall (show (0 : ℝ) < 1 / 2 by norm_num), hsmall hε₁,
    eventually_all.2 fun q => hsmall (half_pos (hε₂ q))] with r hr hr2 hr₁ hr₂
  have hr0 : 0 < r := hr
  have habs : ∀ {s : ℝ}, |s| ≤ 1 → |r * s| ≤ r := fun {s} hs => by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le hs
  have hmap : ∀ p ∈ Skein.bandRect, ((p.1, r * p.2) : ℝ × ℝ) ∈ Skein.bandRect := fun p hp =>
    ⟨hp.1, abs_le.1 ((habs (abs_le.2 hp.2)).trans (by linarith))⟩
  have hN : ∀ j, ∀ p ∈ Skein.bandRect, _ := fun j p hp =>
    hnear j (0, (p.1, r * p.2)) ⟨rfl, hmap p hp⟩ ((habs (abs_le.2 hp.2)).trans hr₁)
  have hthin : ∀ j, Skein.thinBand r G j = G j ∘ Skein.widthAffine (r * 0) r := fun j => by
    funext p
    simp [Skein.thinBand]
  have happ : ∀ j p, Skein.thinBand r G j p = G j (p.1, r * p.2) := fun j p =>
    Skein.thinBand_apply r G j p.1 p.2
  have hw : ∀ p : ℝ × ℝ, Skein.widthAffine (r * 0) r p = (p.1, r * p.2) := fun p => by
    simp [Skein.widthAffine]
  refine ⟨hc.thinBand hr0 (by linarith), fun j => ?_, fun j p hp v w e => ?_,
    fun i j p hp q hq e => ?_, fun j p hp => ?_, ?_⟩
  · refine ((h.smooth j).comp (f := fun p : ℝ × ℝ => (p.1, r * p.2)) ?_ hmap).congr
      fun p _ => happ j p
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, r * p.2) := by fun_prop
    exact h1.contMDiff.contMDiffOn
  · rw [hthin] at e
    have h1 := fun v => mfderivWithin_thinArc hr0 hr2 (e := 0) (by simp) hp (h.smooth j) v
    have h2 := (hN j p hp).1 (a₁ := (v.1, r * v.2)) (a₂ := (w.1, r * w.2))
      (((hw p) ▸ (h1 v).symm).trans (e.trans ((hw p) ▸ h1 w)))
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h2
    exact Prod.ext e₁ (mul_left_cancel₀ hr0.ne' e₂)
  · rw [happ, happ] at e
    obtain ⟨hij, h1⟩ := hinj i j (0, (p.1, r * p.2)) ⟨rfl, hmap p hp⟩ (0, (q.1, r * q.2))
      ⟨rfl, hmap q hq⟩ ((habs (abs_le.2 hp.2)).trans hr₁) ((habs (abs_le.2 hq.2)).trans hr₁) rfl e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 h1).2
    exact ⟨hij, Prod.ext e₁ (mul_left_cancel₀ hr0.ne' e₂)⟩
  · rw [happ]
    exact (hN j p hp).2.1
  · rw [disjoint_left]
    rintro z ⟨i, t, s, hs, rfl⟩ hz
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hz
    refine hcross (i, j) (Int.fract t, r * s) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      abs_le.1 ((habs hs).trans (by linarith))⟩ _ (hmap p hp) ?_ ?_
    · linarith [habs hs, habs (abs_le.2 hp.2), hr₂ (i, j)]
    · rw [← happ, e, Skein.thinBand_apply,
        ← Skein.apply_add_int_of_periodic (hc.2.1 i) ⌊t⌋ (Int.fract t), Int.fract_add_floor]

end Published3.Links.MarkedCores
