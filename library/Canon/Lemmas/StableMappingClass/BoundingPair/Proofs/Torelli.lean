/-
Bounding pair maps lie in the Torelli group.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.StableMappingClass.BoundingPair.CapHomology
import Canon.Lemmas.StableMappingClass.BoundingPair.HomologyTwist
import Canon.Lemmas.StableMappingClass.BoundingPair.SeparatingPair
import Canon.Lemmas.Surface.TwistTransvection.Twist
import Canon.Surface.BoundingPair
import Canon.Surface.CutSystem.Action.Proofs.Transitive
import Canon.Surface.MeyerCocycle.Proofs.IntersectionForm
import Canon.Surface.TorelliGroup
import Canon.Surface.Wajnryb.Proofs.Twists.Smooth

/-!
# Bounding pair maps act trivially on first homology

On a closed surface the twists about two curves that separate together and neither alone add
the same transvection to first homology: a diffeomorphism carries the one curve to the other and
conjugates the twists, it keeps the intersection form, and the dual maps have one class up to
sign.  A surface with one boundary circle is capped, which is injective on first homology.

## Main results

* `StableMappingClass.action_eq_of_separatingPair`: the closed surface;
* `StableMappingClass.mul_inv_mem_torelliGroup`: one boundary circle.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface (IsDehnTwist IsPositiveDehnTwist Mod diffeoGroup torelliGroup)

section Closed

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {g : ℕ}

/-- A diffeomorphism carries one smooth non-separating curve to another. -/
theorem exists_diffeoGroup_image_eq [PreconnectedSpace X] (o : Manifold.Orientation (𝓡 2) X)
    {a b : Set X} {φ ψ : Mod o (∅ : Set X)} (ha : IsDehnTwist o ∅ a φ)
    (hb : IsDehnTwist o ∅ b ψ) (hac : IsPreconnected aᶜ) (hbc : IsPreconnected bᶜ) :
    ∃ f : diffeoGroup o (∅ : Set X), (f : X ≃ₜ X) '' a = b := by
  obtain ⟨eA, hA, -, -, -, hAc, -⟩ :=
    Surface.exists_band_of_isDehnTwist ha isOpen_univ (subset_univ a)
  obtain ⟨eB, hB, -, -, -, hBc, -⟩ :=
    Surface.exists_band_of_isDehnTwist hb isOpen_univ (subset_univ b)
  have hra : (hA.parallel 0).range = a := hAc
  have hrb : (hB.parallel 0).range = b := hBc
  obtain ⟨T, hT, -, himg⟩ := Canon.isTwistEquivalentIn_of_isPreconnected_diff o.toOther
    isOpen_univ isPreconnected_univ (subset_univ (hA.parallel 0).range)
    (subset_univ (hB.parallel 0).range) (by rwa [hra, ← compl_eq_univ_sdiff])
    (by rwa [hrb, ← compl_eq_univ_sdiff])
  obtain ⟨f, rfl, hf⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o hT
  rw [hra, hrb] at himg
  refine ⟨⟨f.toHomeomorph, ⟨⟨f.contMDiff, f.symm.contMDiff, hf⟩, fun z hz => ?_⟩,
    image_empty _⟩, himg⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
  exact absurd hz (notMem_empty z)

/-- The class of the core of an annulus. -/
private def coreClass (e : C(Circle × Icc (0 : ℝ) 1, X)) :
    (singularChainComplexB ℤ X).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1
    (singularChainComplexB.ofSimplex ℤ 1 ((Surface.core e).comp Circle.loopSimplex))

/-- **Two curves that separate only together have twists with one action on homology.** -/
theorem action_eq_of_separatingPair (Sg : Surface.ClosedOriented X g)
    {eA eB : C(Circle × Icc (0 : ℝ) 1, X)}
    (hA : IsEmbedding eA) (hAsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ eA)
    (hAbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) eA p))
    (hB : IsEmbedding eB) (hBsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ eB)
    (hBbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) eB p))
    (hd : Disjoint (range eA) (range eB))
    (ha : IsPreconnected (eA '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hb : IsPreconnected (eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    (hab : ¬ IsPreconnected
      (eA '' {p | (p.2 : ℝ) = 1 / 2} ∪ eB '' {p | (p.2 : ℝ) = 1 / 2})ᶜ)
    {fA fB : diffeoGroup Sg.orientation (∅ : Set X)}
    (hfA : ∀ p, (fA : X ≃ₜ X) (eA p) = eA (Surface.AnnulusTwist.twist 1 p))
    (hfAo : ∀ x, x ∉ range eA → (fA : X ≃ₜ X) x = x)
    (hfB : ∀ p, (fB : X ≃ₜ X) (eB p) = eB (Surface.AnnulusTwist.twist 1 p))
    (hfBo : ∀ x, x ∉ range eB → (fB : X ≃ₜ X) x = x)
    (hDA : IsDehnTwist Sg.orientation ∅ (eA '' {p | (p.2 : ℝ) = 1 / 2}) (QuotientGroup.mk fA))
    (hDB : IsDehnTwist Sg.orientation ∅ (eB '' {p | (p.2 : ℝ) = 1 / 2}) (QuotientGroup.mk fB)) :
    torelliGroup.action Sg.orientation
        (QuotientGroup.mk fA : Mod Sg.orientation (∅ : Set X)) =
      torelliGroup.action Sg.orientation (QuotientGroup.mk fB) := by
  have := Sg.isOfType.connectedSpace
  have := Sg.isOfType.pathConnectedSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨dA, hdA, hdAo⟩ := Surface.exists_dualMap hA hAsm hAbij
  obtain ⟨dB, hdB, hdBo⟩ := Surface.exists_dualMap hB hBsm hBbij
  -- the twists as transvections
  have hNA : ∀ x, (HomologicalComplex.homologyMap
      (singularChainMap ℤ ((fA : X ≃ₜ X) : C(X, X))) 1).hom x =
      x + windingNumber dA x • coreClass eA :=
    homologyMap_eq_add_of_cls_comp Sg.isOfType
      fun u => Surface.cls_comp_twist hA hAsm hAbij hfA hfAo hdA hdAo u
  have hNB : ∀ x, (HomologicalComplex.homologyMap
      (singularChainMap ℤ ((fB : X ≃ₜ X) : C(X, X))) 1).hom x =
      x + windingNumber dB x • coreClass eB :=
    homologyMap_eq_add_of_cls_comp Sg.isOfType
      fun u => Surface.cls_comp_twist hB hBsm hBbij hfB hfBo hdB hdBo u
  -- the twists are conjugate
  obtain ⟨f, hf⟩ := exists_diffeoGroup_image_eq Sg.orientation hDA hDB ha hb
  have hPA : IsPositiveDehnTwist Sg.orientation ∅ (eA '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk fA⁻¹) := by
    rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]
  have hPB : IsPositiveDehnTwist Sg.orientation ∅ (eB '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk fB⁻¹) := by
    rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]
  have hu := Sg.isPositiveDehnTwist_unique (hf ▸ Surface.isPositiveDehnTwist_image hPA f) hPB
  have hcomm : (QuotientGroup.mk fB : Mod Sg.orientation (∅ : Set X)) * QuotientGroup.mk f =
      QuotientGroup.mk f * QuotientGroup.mk fA := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv] at hu
    rw [← inv_inj] at hu
    simp only [mul_inv_rev, inv_inv] at hu
    rw [← hu]
    group
  -- the intersection form
  obtain ⟨Q, hQ, halt, hbij⟩ := Sg.exists_isHomologyIntersectionForm
  let Q' : (singularChainComplexB ℤ X).homology 1 →+
      (singularChainComplexB ℤ X).homology 1 →+ ℤ :=
    LinearMap.toAddMonoidHom'.comp Q.toAddMonoidHom
  have halt' : ∀ x, Q' x x = 0 := halt
  have hswap : ∀ x y, Q' x y = 0 → Q' y x = 0 := fun x y hxy => by
    have h := halt' (x + y)
    simp only [map_add, AddMonoidHom.add_apply, halt' x, halt' y, hxy] at h
    linarith
  have hnd : ∀ y, (∀ x, Q' x y = 0) → y = 0 := fun y hy => hbij.1 <| Eq.trans (b := 0)
    (LinearMap.ext fun x => hswap x y (hy x)) (map_zero Q).symm
  have hiso : ∀ (d : diffeoGroup Sg.orientation (∅ : Set X))
      (x y : (singularChainComplexB ℤ X).homology 1),
      Q' ((HomologicalComplex.homologyMap (singularChainMap ℤ ((d : X ≃ₜ X) : C(X, X))) 1).hom x)
        ((HomologicalComplex.homologyMap (singularChainMap ℤ ((d : X ≃ₜ X) : C(X, X))) 1).hom y) =
      Q' x y := fun d x y =>
    hQ.apply_map_diffeomorph hQ
      ⟨(d : X ≃ₜ X).toEquiv, Surface.contMDiff_of_mem_diffeoGroup d.2,
        Surface.contMDiff_symm_of_mem_diffeoGroup d.2⟩ d.2.1.1.2.2 x y
  let σ : (singularChainComplexB ℤ X).homology 1 ≃+ (singularChainComplexB ℤ X).homology 1 :=
    (torelliGroup.action Sg.orientation (QuotientGroup.mk f)).toLinearEquiv.toAddEquiv
  have hσ : ∀ x, (HomologicalComplex.homologyMap (singularChainMap ℤ
      ((fB : X ≃ₜ X) : C(X, X))) 1).hom (σ x) =
      σ ((HomologicalComplex.homologyMap (singularChainMap ℤ
        ((fA : X ≃ₜ X) : C(X, X))) 1).hom x) := fun x => by
    have h := congrArg (torelliGroup.action Sg.orientation) hcomm
    rw [map_mul, map_mul] at h
    exact congrArg (fun F : Aut (torelliGroup.homology.obj (TopCat.of X)) => F.hom.hom x) h
  have hconj : ∀ y, windingNumber dB y • coreClass eB =
      windingNumber dA (σ.symm y) • σ (coreClass eA) := fun y => by
    have h := hσ (σ.symm y)
    rw [hNA, hNB, σ.apply_symm_apply, map_add, σ.apply_symm_apply, map_zsmul] at h
    exact add_left_cancel h
  have hψ : windingNumber dB = windingNumber dA ∨ windingNumber dB = -windingNumber dA := by
    rcases exists_cls_eq_or_neg hA hAsm hAbij hB hBsm hBbij hd ha hb hab hdA hdAo hdB hdBo with
      h | h
    · refine Or.inl (AddMonoidHom.ext fun c => ?_)
      obtain ⟨L, hL⟩ := exists_pairing_eq_windingNumber c
      rw [← hL, ← hL, h]
    · refine Or.inr (AddMonoidHom.ext fun c => ?_)
      obtain ⟨L, hL⟩ := exists_pairing_eq_windingNumber c
      rw [AddMonoidHom.neg_apply, ← hL, ← hL, h, map_neg]
  refine Aut.ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine (hNA x).trans (Eq.trans ?_ (hNB x).symm)
  rw [smul_eq_smul_of_isometry Q' halt' hnd (windingNumber dA) (windingNumber dB) (coreClass eA)
    (coreClass eB) (fun x y => by rw [← hNA, ← hNA]; exact hiso fA x y) σ
    (fun x y => hiso f x y) hψ hconj x]

end Closed

section Narrow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- The parametrisation of a sub-annulus has bijective derivative: it has a left inverse which is
smooth on its image. -/
private theorem bijective_mfderiv_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
      (Surface.AnnulusExtension.rescale α β) p) := by
  let ρ := Surface.AnnulusExtension.rescale α β
  let r : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := fun q =>
    (q.1, Set.projIcc 0 1 zero_le_one (((q.2 : ℝ) - α) * β⁻¹))
  have hval : ∀ q, ((q : Circle × Icc (0 : ℝ) 1).2 : ℝ) * β + α = (ρ q).2 := fun q => by
    rw [Surface.AnnulusExtension.coe_rescale_snd hα hβ.le hαβ]; ring
  have hinv : r ∘ ρ = id := funext fun q => Prod.ext rfl (by
    change Set.projIcc 0 1 zero_le_one ((((ρ q).2 : ℝ) - α) * β⁻¹) = q.2
    rw [← hval, add_sub_cancel_right, mul_inv_cancel_right₀ hβ.ne', Set.projIcc_val])
  have hr : MDifferentiableWithinAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) r (range ρ)
      (ρ p) := by
    refine ContMDiffWithinAt.mdifferentiableWithinAt (n := ∞) ?_ (by simp)
    refine (contMDiff_fst.contMDiffOn.prodMk (contMDiffOn_projIcc.comp
      (((contMDiff_subtypeVal_Icc.comp contMDiff_snd).sub contMDiff_const).mul
        contMDiff_const).contMDiffOn ?_)) _ (mem_range_self p)
    rintro _ ⟨q, rfl⟩
    change (((ρ q).2 : ℝ) - α) * β⁻¹ ∈ Icc (0 : ℝ) 1
    rw [← hval, add_sub_cancel_right, mul_inv_cancel_right₀ hβ.ne']
    exact q.2.2
  have hρ : MDifferentiable ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ρ :=
    (Surface.AnnulusExtension.contMDiff_rescale hα hβ.le hαβ).mdifferentiable (by simp)
  have hcomp := mfderivWithin_comp p (f := ρ) (g := r) (s := univ) hr
    (hρ p).mdifferentiableWithinAt (fun q _ => mem_range_self q) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ, hinv, mfderiv_id] at hcomp
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ρ p) := fun v w h => by
    have hv := congrArg (fun L => L v) hcomp
    have hw := congrArg (fun L => L w) hcomp
    exact hv.trans ((congrArg (mfderivWithin ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) r
      (range ρ) (ρ p)) h).trans hw.symm)
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ρ p).toLinearMap
  exact ⟨hinj, L.surjective_of_injective hinj⟩

omit [FiniteDimensional ℝ E] in
/-- A Dehn twist has a representative supported in an annulus inside any given neighbourhood of
the curve. -/
theorem exists_twist_subset {c U : Set S} {φ : Mod o (∅ : Set S)} (h : IsDehnTwist o ∅ c φ)
    (hU : IsOpen U) (hc : c ⊆ U) :
    ∃ (e : C(Circle × Icc (0 : ℝ) 1, S)) (f : diffeoGroup o (∅ : Set S)),
      IsEmbedding e ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
      (∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p)) ∧
      range e ⊆ U ∧ e '' {p | (p.2 : ℝ) = 1 / 2} = c ∧
      (∀ p, (f : S ≃ₜ S) (e p) = e (Surface.AnnulusTwist.twist 1 p)) ∧
      (∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) ∧ (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ := by
  obtain ⟨e, f, he, hsm, hor, -, rfl, hfe, hfo, rfl⟩ := h
  obtain ⟨u, v, -, hv, hu, hhv, hs⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (⟨1 / 2, by norm_num⟩ :
      Icc (0 : ℝ) 1))) (hU.preimage he.continuous)
    (fun p hp => hc ⟨p, congrArg Subtype.val hp.2, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv _ (hhv rfl)
  set β := min ε 1 with hβ
  set α := (1 - β) / 2 with hα
  have hβ0 : 0 < β := lt_min hε one_pos
  have hβ1 : β ≤ 1 := min_le_right ε 1
  have hβε : β ≤ ε := min_le_left ε 1
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαβ : α + β ≤ 1 := by rw [hα]; linarith
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨f', hfe', hfo', hmk⟩ := Surface.AnnulusExtension.exists_twist_rescale o he.injective
    hsm hbij (disjoint_empty _) hfe hfo hα0 hβ0 hαβ
  have hr := Surface.AnnulusExtension.contMDiff_rescale hα0 hβ0.le hαβ
  refine ⟨⟨e ∘ Surface.AnnulusExtension.rescale α β, (hsm.comp hr).continuous⟩, f',
    he.comp (Surface.AnnulusExtension.isEmbedding_rescale hα0 hβ0 hαβ), hsm.comp hr,
    fun p => ?_, ?_, ?_, hfe', hfo', hmk⟩
  · change Bijective (mfderiv _ _ (e ∘ Surface.AnnulusExtension.rescale α β) p)
    rw [mfderiv_comp p (hsm.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
    exact (hbij _).comp (bijective_mfderiv_rescale hα0 hβ0 hαβ p)
  · rintro _ ⟨p, rfl⟩
    refine hs ⟨hu (mem_univ _), hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      Surface.AnnulusExtension.coe_rescale_snd hα0 hβ0.le hαβ, abs_lt]
    have := p.2.2.1
    have := p.2.2.2
    constructor <;> nlinarith
  · change e ∘ Surface.AnnulusExtension.rescale α β '' _ = _
    rw [image_comp, Surface.AnnulusExtension.rescale_image hα0 hβ0 hαβ (by norm_num) (by norm_num),
      show α + β * (1 / 2) = 1 / 2 by rw [hα]; ring]

end Narrow

section Bordered

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Off the boundary the complement in the capped surface is preconnected when that in the
surface is. -/
private theorem isPreconnected_compl_image {X : Type} [TopologicalSpace X]
    {D : EuclideanSpace ℝ (Fin 2) → X} (hD : Continuous D) {ι : S → X} (hι : Continuous ι)
    (hinj : Injective ι) (hrange : range ι = (D '' ball 0 1)ᶜ)
    (hbd : ι '' (𝓡∂ 2).boundary S = D '' sphere 0 1) {K : Set S}
    (hK : Disjoint K ((𝓡∂ 2).boundary S)) (hc : IsPreconnected Kᶜ) :
    IsPreconnected (ι '' K)ᶜ := by
  have hball : IsPreconnected (D '' closedBall 0 1) :=
    ((convex_closedBall 0 1).isPreconnected).image D hD.continuousOn
  have hoff : D '' closedBall 0 1 ⊆ (ι '' K)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact (hrange ▸ mem_range_self x : ι x ∈ (D '' ball 0 1)ᶜ)
        ⟨z, mem_ball_zero_iff.2 h, hxz.symm⟩
    · obtain ⟨y, hy, hyz⟩ : D z ∈ ι '' (𝓡∂ 2).boundary S :=
        hbd ▸ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
      exact disjoint_left.1 hK hx (hinj (hxz.trans hyz.symm) ▸ hy)
  have heq : (ι '' K)ᶜ = ι '' Kᶜ ∪ D '' closedBall 0 1 := by
    refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ hoff)
    · by_cases h : y ∈ range ι
      · obtain ⟨x, rfl⟩ := h
        exact Or.inl ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
      · rw [hrange, mem_compl_iff, not_not] at h
        exact Or.inr (image_mono ball_subset_closedBall h)
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact hx (hinj hyx ▸ hy)
  rw [heq]
  obtain ⟨y, hy, hyz⟩ : D (Surface.circlePlane 1) ∈ ι '' (𝓡∂ 2).boundary S :=
    hbd ▸ ⟨_, mem_sphere_zero_iff_norm.2 (Surface.norm_circlePlane 1), rfl⟩
  exact (hc.image ι hι.continuousOn).union _ ⟨y, fun h => disjoint_left.1 hK h hy, rfl⟩
    ⟨_, mem_closedBall_zero_iff.2 (Surface.norm_circlePlane 1).le, hyz.symm⟩ hball

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A set off the boundary that separates the surface separates the capped surface. -/
private theorem not_isPreconnected_compl_image [CompactSpace S] {X : Type} [TopologicalSpace X]
    [T2Space X] {D : EuclideanSpace ℝ (Fin 2) → X} (hD : Continuous D) {ι : S → X}
    (hι : IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ)
    (hbd : ι '' (𝓡∂ 2).boundary S = D '' sphere 0 1) {K : Set S}
    (hK : Disjoint K ((𝓡∂ 2).boundary S)) (hc : ¬ IsPreconnected Kᶜ) :
    ¬ IsPreconnected (ι '' K)ᶜ := by
  intro hX
  refine hc (isPreconnected_closed_iff.2 fun s t hs ht hcov hns hnt => ?_)
  have hC : IsPreconnected ((𝓡∂ 2).boundary S) := by
    rw [← hι.isInducing.isPreconnected_image, hbd]
    exact (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin];
                                     norm_num)
      (0 : EuclideanSpace ℝ (Fin 2)) 1).image D hD.continuousOn
  have hCK : (𝓡∂ 2).boundary S ⊆ Kᶜ := fun x hx h => disjoint_left.1 hK h hx
  have main : ∀ s t : Set S, IsClosed s → IsClosed t → Kᶜ ⊆ s ∪ t → (Kᶜ ∩ s).Nonempty →
      (Kᶜ ∩ t).Nonempty → ((𝓡∂ 2).boundary S ∩ t) = ∅ → (Kᶜ ∩ (s ∩ t)).Nonempty := by
    intro s t hs ht hcov hns hnt hCt
    have hcover : (ι '' K)ᶜ ⊆ ι '' s ∪ D '' closedBall 0 1 ∪ ι '' t := fun y hy => by
      by_cases h : y ∈ range ι
      · obtain ⟨x, rfl⟩ := h
        exact (hcov fun hx => hy ⟨x, hx, rfl⟩).imp (fun h => Or.inl ⟨x, h, rfl⟩)
          fun h => ⟨x, h, rfl⟩
      · rw [hrange, mem_compl_iff, not_not] at h
        exact Or.inl (Or.inr (image_mono ball_subset_closedBall h))
    obtain ⟨y, hy, hys, x, hxt, rfl⟩ := isPreconnected_closed_iff.1 hX
      (ι '' s ∪ D '' closedBall 0 1) (ι '' t)
      ((hs.isCompact.image hι.continuous).isClosed.union
        ((isCompact_closedBall 0 1).image hD).isClosed)
      (ht.isCompact.image hι.continuous).isClosed hcover
      (hns.elim fun x hx => ⟨ι x, fun h => hx.1 ((hι.injective.mem_set_image).1 h),
        Or.inl ⟨x, hx.2, rfl⟩⟩)
      (hnt.elim fun x hx => ⟨ι x, fun h => hx.1 ((hι.injective.mem_set_image).1 h),
        ⟨x, hx.2, rfl⟩⟩)
    have hxK : x ∈ Kᶜ := fun h => hy ⟨x, h, rfl⟩
    rcases hys with ⟨x', hx', he⟩ | ⟨z, hz, he⟩
    · exact ⟨x, hxK, hι.injective he ▸ hx', hxt⟩
    · exfalso
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact (hrange ▸ mem_range_self x : ι x ∈ (D '' ball 0 1)ᶜ)
          ⟨z, mem_ball_zero_iff.2 h, he⟩
      · obtain ⟨x', hx', he'⟩ : D z ∈ ι '' (𝓡∂ 2).boundary S :=
          hbd ▸ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
        exact (Set.ext_iff.1 hCt x).1 ⟨hι.injective (he'.trans he) ▸ hx', hxt⟩
  by_cases h1 : ((𝓡∂ 2).boundary S ∩ t) = ∅
  · exact main s t hs ht hcov hns hnt h1
  by_cases h2 : ((𝓡∂ 2).boundary S ∩ s) = ∅
  · rw [inter_comm s t]
    exact main t s ht hs (union_comm s t ▸ hcov) hnt hns h2
  obtain ⟨x, hx, hxst⟩ := isPreconnected_closed_iff.1 hC s t hs ht (hCK.trans hcov)
    (nonempty_iff_ne_empty.2 h2) (nonempty_iff_ne_empty.2 h1)
  exact ⟨x, hCK hx, hxst⟩

/-- **Bounding pair maps lie in the Torelli group.** -/
theorem mul_inv_mem_torelliGroup (hS : Surface.IsOfType S g 1 0) {a b : Set S}
    {Ta Tb : Mod o (∅ : Set S)} (hab : Surface.IsBoundingPair a b)
    (hbd : Disjoint (a ∪ b) ((𝓡∂ 2).boundary S)) (hTa : IsPositiveDehnTwist o ∅ a Ta)
    (hTb : IsPositiveDehnTwist o ∅ b Tb) : Ta * Tb⁻¹ ∈ torelliGroup o := by
  obtain ⟨-, -, hdis, hac, hbc, habc, -⟩ := hab
  have := hS.compactSpace
  obtain ⟨eA, fA, hA, hAsm, hAor, -, rfl, hfA, hfAo, hmA⟩ := hTa
  obtain ⟨eB, fB, hB, hBsm, hBor, -, rfl, hfB, hfBo, hmB⟩ := hTb
  -- the capped surface
  obtain ⟨h₀⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  let Sg : Surface.ClosedOriented (Canon.HandlebodyProfile.Surface g) g :=
    ⟨QuantumRep.closedModelOrientation g, Surface.isOfType_of_homeomorph_standard h₀⟩
  obtain ⟨p⟩ := Sg.isOfType.nonempty
  obtain ⟨ι, D, hιsm, hιinj, -, hιor, hD, -, hrange, hιbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ => p) (injective_of_subsingleton _)
      (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ p⟩
  rw [show ∀ t : Fin 1 → Set (Canon.HandlebodyProfile.Surface g), (⋃ i, t i) = t 0 from
    fun t => iSup_unique (f := t)] at hrange hιbd
  have := Sg.isOfType.t2Space
  have hιe : IsEmbedding ι := (hιsm.continuous.isClosedEmbedding hιinj).isEmbedding
  have hDo : IsOpenEmbedding (D 0) :=
    .of_continuous_injective_isOpenMap (hD 0).1.continuous (hD 0).2.1
      (IsLocalDiffeomorph.isOpenMap fun z =>
        Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint (hD 0).1
          BoundarylessManifold.isInteriorPoint ((hD 0).2.2.1 z))
  let EA : C(Circle × Icc (0 : ℝ) 1, Canon.HandlebodyProfile.Surface g) :=
    ⟨ι ∘ eA, hιsm.continuous.comp hA.continuous⟩
  let EB : C(Circle × Icc (0 : ℝ) 1, Canon.HandlebodyProfile.Surface g) :=
    ⟨ι ∘ eB, hιsm.continuous.comp hB.continuous⟩
  have hEor : ∀ {e : Circle × Icc (0 : ℝ) 1 → S},
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e →
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e →
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        Sg.orientation (ι ∘ e) := fun hsm hor x =>
    Manifold.Orientation.PreservesAt.comp (hιor _) (hor x) (hιsm.mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  obtain ⟨FA, hFA, hFAo⟩ := Surface.AnnulusExtension.exists_twist Sg.orientation (P := ∅)
    (e := EA) (hιinj.comp hA.injective) (hιsm.comp hAsm)
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves (hEor hAsm hAor)) (disjoint_empty _)
  obtain ⟨FB, hFB, hFBo⟩ := Surface.AnnulusExtension.exists_twist Sg.orientation (P := ∅)
    (e := EB) (hιinj.comp hB.injective) (hιsm.comp hBsm)
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves (hEor hBsm hBor)) (disjoint_empty _)
  have hDA : IsDehnTwist Sg.orientation ∅ (ι ∘ eA '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk FA) :=
    ⟨EA, FA, hιe.comp hA, hιsm.comp hAsm, hEor hAsm hAor, disjoint_empty _, rfl, hFA, hFAo, rfl⟩
  have hDB : IsDehnTwist Sg.orientation ∅ (ι ∘ eB '' {p | (p.2 : ℝ) = 1 / 2})
      (QuotientGroup.mk FB) :=
    ⟨EB, FB, hιe.comp hB, hιsm.comp hBsm, hEor hBsm hBor, disjoint_empty _, rfl, hFB, hFBo, rfl⟩
  have hsq : ∀ (e : Circle × Icc (0 : ℝ) 1 → S) (f : diffeoGroup o (∅ : Set S))
      (F : diffeoGroup Sg.orientation (∅ : Set (Canon.HandlebodyProfile.Surface g))),
      (∀ p, (f : S ≃ₜ S) (e p) = e (Surface.AnnulusTwist.twist 1 p)) →
      (∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) →
      (∀ p, (F : _ ≃ₜ _) (ι (e p)) = ι (e (Surface.AnnulusTwist.twist 1 p))) →
      (∀ y, y ∉ range (ι ∘ e) → (F : _ ≃ₜ _) y = y) →
      ∀ x, (F : _ ≃ₜ _) (ι x) = ι ((f : S ≃ₜ S) x) := by
    intro e f F hf hfo hF hFo x
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hF, hf]
    · rw [hfo x hx, hFo _ fun ⟨p, hp⟩ => hx ⟨p, hιinj hp⟩]
  have hmid : ∀ e : Circle × Icc (0 : ℝ) 1 → S, ι ∘ e '' {p | (p.2 : ℝ) = 1 / 2} =
      ι '' (e '' {p | (p.2 : ℝ) = 1 / 2}) := fun e => image_comp _ _ _
  have hcpt : ∀ {e : Circle × Icc (0 : ℝ) 1 → S}, IsEmbedding e →
      IsCompact (ι ∘ e '' {p | (p.2 : ℝ) = 1 / 2}) := fun he =>
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
      (hιsm.continuous.comp he.continuous)
  obtain ⟨U, V, hU, hV, hUa, hVb, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hcpt hA) (hcpt hB)
    (by rw [hmid, hmid]; exact (disjoint_image_iff hιinj).2 hdis)
  -- narrow annuli in the capped surface
  obtain ⟨eA', FA', hA', hAsm', hAbij', hAU, hAc, hFA', hFAo', hmA'⟩ :=
    exists_twist_subset hDA hU hUa
  obtain ⟨eB', FB', hB', hBsm', hBbij', hBV, hBc, hFB', hFBo', hmB'⟩ :=
    exists_twist_subset hDB hV hVb
  have key : torelliGroup.action Sg.orientation (QuotientGroup.mk FA) =
      torelliGroup.action Sg.orientation (QuotientGroup.mk FB) := by
    rw [← hmA', ← hmB']
    refine action_eq_of_separatingPair Sg hA' hAsm' hAbij' hB' hBsm' hBbij' (hUV.mono hAU hBV)
      ?_ ?_ ?_ hFA' hFAo' hFB' hFBo' (by rw [hAc, hmA']; exact hDA) (by rw [hBc, hmB']; exact hDB)
    · rw [hAc, hmid]
      exact isPreconnected_compl_image hDo.continuous hιsm.continuous hιinj hrange hιbd
        (hbd.mono_left subset_union_left) hac.isPreconnected
    · rw [hBc, hmid]
      exact isPreconnected_compl_image hDo.continuous hιsm.continuous hιinj hrange hιbd
        (hbd.mono_left subset_union_right) hbc.isPreconnected
    · rw [hAc, hBc, hmid, hmid, ← image_union]
      refine not_isPreconnected_compl_image hDo.continuous hιe hrange hιbd hbd fun hpre => ?_
      have := isPreconnected_iff_preconnectedSpace.1 hpre
      obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 habc
      exact hxy (Subsingleton.elim x y)
  have heq : torelliGroup.action o (QuotientGroup.mk fA) =
      torelliGroup.action o (QuotientGroup.mk fB) := by
    refine Aut.ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    refine injective_map_of_compl_disc hS Sg.isOfType (D 0) hDo ⟨ι, hιsm.continuous⟩ hιe hrange ?_
    have hnat : ∀ (f : diffeoGroup o (∅ : Set S))
        (F : diffeoGroup Sg.orientation (∅ : Set (Canon.HandlebodyProfile.Surface g))),
        (∀ x, (F : _ ≃ₜ _) (ι x) = ι ((f : S ≃ₜ S) x)) →
        (torelliGroup.homology.map (TopCat.ofHom ⟨ι, hιsm.continuous⟩)).hom
            ((torelliGroup.action o (QuotientGroup.mk f)).hom.hom x) =
          (torelliGroup.action Sg.orientation (QuotientGroup.mk F)).hom.hom
            ((torelliGroup.homology.map (TopCat.ofHom ⟨ι, hιsm.continuous⟩)).hom x) := by
      intro f F h
      have hc : TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) ≫ TopCat.ofHom ⟨ι, hιsm.continuous⟩ =
          TopCat.ofHom ⟨ι, hιsm.continuous⟩ ≫ TopCat.ofHom ((F : Canon.HandlebodyProfile.Surface
              g ≃ₜ
              Canon.HandlebodyProfile.Surface g) :
            C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) :=
        TopCat.hom_ext (ContinuousMap.ext fun y => (h y).symm)
      have h' := congrArg torelliGroup.homology.map hc
      rw [Functor.map_comp, Functor.map_comp] at h'
      exact congrArg (fun m => m.hom x) h'
    exact (hnat fA FA (hsq eA fA FA hfA hfAo hFA hFAo)).trans
      ((congrArg (fun F : Aut (torelliGroup.homology.obj
          (TopCat.of (Canon.HandlebodyProfile.Surface g))) => F.hom.hom
            ((torelliGroup.homology.map (TopCat.ofHom ⟨ι, hιsm.continuous⟩)).hom x)) key).trans
        (hnat fB FB (hsq eB fB FB hfB hfBo hFB hFBo)).symm)
  change torelliGroup.action o (Ta * Tb⁻¹) = 1
  rw [map_mul, ← inv_inv Ta, map_inv, ← hmA, heq, hmB, map_inv, inv_mul_cancel]

end Bordered

end StableMappingClass
