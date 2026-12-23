/-
The annulus around a circle of the seam of a glued surface.
-/
import Canon.Lemmas.Bordism.TorusSum
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Annuli along the seam of a gluing

A diffeomorphism from a glued surface carries the bicollar of each circle of the seam to an
annulus whose lower half lies in the first piece and whose upper half lies in the second.

## Main results

* `StableMappingClass.exists_annulus_of_seam`: the annulus.
* `StableMappingClass.isOfType_carrier_of_hom`: the type of a piece from its class.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold Surface

/-- A bordism with connected class has the type given by the genus of the class and the circles of
its ends. -/
theorem isOfType_carrier_of_hom {M N : BordismB.ClosedOrientedManifold 1}
    (W : BordismB M N) {g m n : ℕ} (h1 : Hom.compCount (Hom.mk W : M ⟶ N) = 1)
    (h2 : Hom.genusSum (Hom.mk W : M ⟶ N) = g)
    (hm : Fintype.card (ConnectedComponents M.carrier) = m)
    (hn : Fintype.card (ConnectedComponents N.carrier) = n) :
    IsOfType W.carrier g (m + n) 0 := by
  have := connectedSpace_of_compCount_mk W h1
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  have h := isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)
  rwa [genus_eq_genusSum, h2, hm, hn] at h

/-- A boundary point of a surface is not planar. -/
theorem not_isPlanarAt_of_mem_boundary {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] {x : X}
    (hx : x ∈ (𝓡∂ 2).boundary X) : ¬ IsPlanarAt x := fun h =>
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin).1 h) hx

/-- An embedded annulus with bijective differential becomes orientation preserving after, at most,
inverting the angle. -/
theorem exists_preserves_of_annulus {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {e : Circle × Icc (0 : ℝ) 1 → S} (he : IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p)) :
    ∃ ι : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1, Bijective ι ∧ (∀ p, (ι p).2 = p.2) ∧
      IsEmbedding (e ∘ ι) ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (e ∘ ι) ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (e ∘ ι) := by
  let q₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 2) S,
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o' e q₀ →
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o' e := fun o' h x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hsm.contMDiffAt.of_le (by simp)) (fun y _ => hbij y) (mem_univ q₀) h (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)) o (hbij q₀) with h | h
  · exact ⟨id, bijective_id, fun p => rfl, he, hsm, key o h⟩
  let ι : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (fun z => z⁻¹) id
  have hιι : Involutive ι := fun p => Prod.ext (inv_inv _) rfl
  have hιsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ι :=
    ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk contMDiff_snd
  have hιor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))) ι := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.Preserves.prodMap reverses_circleOrientation_inv
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
  have hor' : (-(circleOrientation.prod (Manifold.Orientation.icc 0 1))).Preserves o e :=
    Manifold.Orientation.neg_preserves_iff.2 (key (-o) h)
  exact ⟨ι, hιι.bijective, fun p => rfl,
    he.comp (hιι.toPerm.toHomeomorphOfContinuousOpen hιsm.continuous
      fun s hs => by rw [hιι.toPerm.image_eq_preimage_symm]; exact hs.preimage hιsm.continuous
        ).isEmbedding,
    hsm.comp hιsm, fun x => (hor' (ι x)).comp (hιor x) (hsm.mdifferentiableAt (by simp))
      (hιsm.mdifferentiableAt (by simp))⟩

/-- **The annulus of a circle of the seam.**  A diffeomorphism `Φ` from a gluing and a
parametrisation `i` of a circle of the seam give an oriented annulus in the surface which is cut by
the images of the pieces at the height `1 / 2` and whose core is the image of that circle. -/
theorem exists_annulus_of_seam {M₀ M₁ M₂ : BordismB.ClosedOrientedManifold 1}
    (W₁ : BordismB M₀ M₁) (W₂ : BordismB M₁ M₂) {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (Φ : (glue W₁ W₂).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {i : Circle → M₁.carrier} (hi : Injective i)
    (his : ContMDiff (𝓡 1) (𝓡 1) ∞ i) (hib : ∀ z, Bijective (mfderiv (𝓡 1) (𝓡 1) i z)) :
    ∃ e : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding e ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
      (∀ p, ((e p ∈ range (Φ ∘ glueInl W₁ W₂) ↔ (p.2 : ℝ) ≤ 1 / 2) ∧
        (e p ∈ range (Φ ∘ glueInr W₁ W₂) ↔ 1 / 2 ≤ (p.2 : ℝ)))) ∧
      (∀ p, ∃ z, e p =
        Φ (bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂) (2 * (p.2 : ℝ) - 1, i z))) ∧
      e '' {p | (p.2 : ℝ) = 1 / 2} =
        (fun z => Φ (bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂) (0, i z))) '' univ ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  have hg := isGluing_glue W₁ W₂
  let B₀ : ℝ × M₁.carrier → (glue W₁ W₂).carrier :=
    bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂)
  let T : Circle × ℝ → ℝ × M₁.carrier := fun p => (2 * p.2 - 1, i p.1)
  let j : Circle × ℝ → S := fun p => Φ (B₀ (T p))
  have hT : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ T :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
      contMDiff_snd).prodMk (his.comp contMDiff_fst)
  have hTinj : Injective T := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    exact Prod.ext (hi h2) (by linarith)
  have hTb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) T p) := by
    intro p
    let P : Circle × ℝ → Circle × ℝ := fun q => (q.1, 2 * q.2 - 1)
    let Q : Circle × ℝ → ℝ × M₁.carrier := fun q => (q.2, i q.1)
    have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ P :=
      contMDiff_fst.prodMk
        (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp contMDiff_snd)
    have hP' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : Circle × ℝ => (q.1, (q.2 + 1) / 2)) :=
      contMDiff_fst.prodMk
        (((contDiff_id.add contDiff_const).div_const 2).contMDiff.comp contMDiff_snd)
    have hPb : Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) P p) := by
      refine Manifold.bijective_mfderiv_of_inverse (hP.mdifferentiable (by simp) p)
        (hP'.mdifferentiable (by simp) _) (Filter.Eventually.of_forall fun q => ?_)
        (Filter.Eventually.of_forall fun q => ?_)
      · exact Prod.ext rfl (by show ((2 * q.2 - 1) + 1) / 2 = q.2; ring)
      · exact Prod.ext rfl (by show 2 * ((q.2 + 1) / 2) - 1 = q.2; ring)
    have hQd : ∀ q v, mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) Q q v =
        (v.2, mfderiv (𝓡 1) (𝓡 1) i q.1 v.1) := by
      intro q v
      have h1 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) (i ∘ Prod.fst) q =
          (mfderiv (𝓡 1) (𝓡 1) i q.1).comp (ContinuousLinearMap.fst ℝ _ _) := by
        rw [mfderiv_comp q (his.mdifferentiable (by simp) _) mdifferentiableAt_fst, mfderiv_fst]
        rfl
      rw [show Q = fun q => (Prod.snd q, (i ∘ Prod.fst) q) from rfl,
        mfderiv_prodMk mdifferentiableAt_snd
          ((his.mdifferentiable (by simp) _).comp q mdifferentiableAt_fst), h1, mfderiv_snd]
      rfl
    have hQb : ∀ q, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) Q q) := by
      intro q
      constructor
      · intro v w hvw
        rw [hQd, hQd] at hvw
        obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
        exact Prod.ext ((hib q.1).1 h2) h1
      · rintro ⟨a, b⟩
        obtain ⟨c, hc⟩ := (hib q.1).2 b
        exact ⟨(c, a), (hQd q (c, a)).trans (congrArg (Prod.mk a) hc)⟩
    have hQs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ Q :=
      contMDiff_snd.prodMk (his.comp contMDiff_fst)
    show Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) (Q ∘ P) p)
    rw [mfderiv_comp p (hQs.mdifferentiable (by simp) _) (hP.mdifferentiable (by simp) p)]
    exact (hQb _).comp hPb
  have hjs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ j :=
    Φ.contMDiff.comp (hg.contMDiff_bicollar.comp hT)
  have hjb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) j p) := by
    intro p
    show Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (Φ ∘ (B₀ ∘ T)) p)
    rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _)
        ((hg.contMDiff_bicollar.comp hT).mdifferentiable (by simp) p),
      mfderiv_comp p (hg.contMDiff_bicollar.mdifferentiable (by simp) _)
        (hT.mdifferentiable (by simp) p)]
    exact ((Φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
      (((hg.isLocalDiffeomorph_bicollar _).bijective_mfderiv (by simp)).comp (hTb p))
  have hjo : IsOpenMap j := IsLocalDiffeomorph.isOpenMap fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hjs q) (hjb p)
  let L : Circle × Icc (0 : ℝ) 1 → Circle × ℝ := Prod.map id Subtype.val
  have hL : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ L :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hLb : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L p) := by
    intro p
    let R : Circle × ℝ → Circle × Icc (0 : ℝ) 1 := fun q => (q.1, projIcc 0 1 zero_le_one q.2)
    have hproj : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
      contMDiffOn_projIcc
    have hR : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞ R
        {q | q.2 ∈ Icc (0 : ℝ) 1} :=
      contMDiffOn_fst.prodMk (hproj.comp contMDiffOn_snd fun q hq => hq)
    have hRL : ∀ q, R (L q) = q := fun q => Prod.ext rfl (projIcc_val (zero_le_one' ℝ) q.2)
    let B := mfderivWithin ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) R
      {q | q.2 ∈ Icc (0 : ℝ) 1} (L p)
    have h1 := ((hR (L p) p.2.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp p
      (hasMFDerivWithinAt_univ.2 (hL.mdifferentiable (by simp) p).hasMFDerivAt)
      (fun q _ => q.2.2)
    have h2 := hasMFDerivAt_unique (hasMFDerivAt_id p)
      ((hasMFDerivWithinAt_univ.1 h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => (hRL q).symm))
    have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L p) :=
      fun v w hvw => (DFunLike.congr_fun h2 v).trans
        ((congrArg (fun u => B u) hvw).trans (DFunLike.congr_fun h2 w).symm)
    let A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L p).toLinearMap
    have hA : Injective A ↔ Surjective A :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    exact ⟨hinj, hA.1 hinj⟩
  have heinj : Injective (j ∘ L) :=
    ((Φ.injective.comp hg.injective_bicollar).comp hTinj).comp
      (injective_id.prodMap Subtype.val_injective)
  have hesm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (j ∘ L) := hjs.comp hL
  obtain ⟨ι, hι, hι₂, hemb, hsm, hor⟩ := exists_preserves_of_annulus o
    (hesm.continuous.isClosedEmbedding heinj).isEmbedding hesm fun p => by
      rw [mfderiv_comp p (hjs.mdifferentiable (by simp) _) (hL.mdifferentiable (by simp) p)]
      exact (hjb _).comp (hLb p)
  have hval : ∀ p, j (L (ι p)) = Φ (B₀ (2 * (p.2 : ℝ) - 1, i (ι p).1)) := fun p => by
    show Φ (B₀ (2 * ((ι p).2 : ℝ) - 1, i (ι p).1)) = _
    rw [hι₂]
  refine ⟨j ∘ L ∘ ι, hemb, hsm, hor, fun p => ?_, fun p => ⟨_, hval p⟩, ?_, ?_⟩
  · have h1 : ∀ s (y : M₁.carrier),
        (Φ (B₀ (s, y)) ∈ range (Φ ∘ glueInl W₁ W₂) ↔ s ≤ 0) ∧
        (Φ (B₀ (s, y)) ∈ range (Φ ∘ glueInr W₁ W₂) ↔ 0 ≤ s) := fun s y =>
      ⟨⟨fun ⟨w, hw⟩ => (hg.bicollar_mem_range_left_iff (s, y)).1 ⟨w, Φ.injective hw⟩, fun hs =>
          let ⟨w, hw⟩ := (hg.bicollar_mem_range_left_iff (s, y)).2 hs
          ⟨w, congrArg Φ hw⟩⟩,
        ⟨fun ⟨w, hw⟩ => (hg.bicollar_mem_range_right_iff (s, y)).1 ⟨w, Φ.injective hw⟩, fun hs =>
          let ⟨w, hw⟩ := (hg.bicollar_mem_range_right_iff (s, y)).2 hs
          ⟨w, congrArg Φ hw⟩⟩⟩
    show (j (L (ι p)) ∈ _ ↔ _) ∧ (j (L (ι p)) ∈ _ ↔ _)
    rw [hval, (h1 _ _).1, (h1 _ _).2]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(ι p).1, mem_univ _, ?_⟩
      show _ = j (L (ι p))
      rw [hval, show (p.2 : ℝ) = 1 / 2 from hp]
      norm_num
      rfl
    · rintro ⟨z, -, rfl⟩
      obtain ⟨p, hp⟩ := hι.2 (z, ⟨1 / 2, by norm_num, by norm_num⟩)
      have hp2 : (p.2 : ℝ) = 1 / 2 := by rw [← hι₂ p, hp]
      refine ⟨p, hp2, ?_⟩
      show j (L (ι p)) = _
      rw [hval, hp2, show (ι p).1 = z from congrArg Prod.fst hp]
      norm_num
      rfl
  · have : (j ∘ L ∘ ι) '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} = j '' {q | 0 < q.2 ∧ q.2 < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨L (ι p), by show 0 < ((ι p).2 : ℝ) ∧ ((ι p).2 : ℝ) < 1; rw [hι₂]; exact hp, rfl⟩
      · rintro ⟨⟨z, t⟩, ⟨h0, h1⟩, rfl⟩
        obtain ⟨p, hp⟩ := hι.2 (z, ⟨t, h0.le, h1.le⟩)
        have hp2 : (p.2 : ℝ) = t := by rw [← hι₂ p, hp]
        refine ⟨p, ⟨hp2.symm ▸ h0, hp2.symm ▸ h1⟩, ?_⟩
        show j (L (ι p)) = _
        rw [hp]
        rfl
    rw [this]
    exact hjo _ ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

end StableMappingClass
