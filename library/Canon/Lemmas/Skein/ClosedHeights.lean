/-
The skein algebra of a surface, with a closed interval of heights.
-/
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.MixedLemmas.Skein.Squeeze

/-!
# The skein algebra with a closed interval of heights

The inclusion of `F × [0, 1]` in the thickened surface `F × ℝ` is an isomorphism of Kauffman
bracket skein modules.  Under it the product of the skein algebra places the first link in the
upper half of `F × [0, 1]` and the second one in the lower half.

## Main results

* `Skein.SkeinModule.bijective_map_prodMap_unitInterval`: the isomorphism of skein modules.
* `Skein.SkeinAlgebra.exists_linearEquiv_unitInterval`: the isomorphism with the product.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F)

/-- The inclusion of `F × [0, 1]` in `F × ℝ` preserves orientation. -/
theorem preserves_prodMap_unitInterval :
    (o.prod (Manifold.Orientation.icc 0 1)).Preserves (thickenedOrientation o)
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
    Manifold.Orientation.preserves_subtypeVal_Icc mdifferentiable_id
    (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero)

/-- A change of heights of `F × [0, 1]` with positive derivative preserves orientation. -/
theorem preserves_prodMap_of_deriv_pos {h : unitInterval → unitInterval} {g : ℝ → ℝ}
    (hs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ h) (hg : Differentiable ℝ g)
    (hd : ∀ t : unitInterval, 0 < deriv g t) (hh : ∀ t, (h t : ℝ) = g t) :
    (o.prod (Manifold.Orientation.icc 0 1)).Preserves (o.prod (Manifold.Orientation.icc 0 1))
      (Prod.map (id : F → F) h) := by
  have e : (Subtype.val ∘ h : unitInterval → ℝ) = g ∘ Subtype.val := funext hh
  refine Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
    (fun t => Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.preserves_subtypeVal_Icc _) (e ▸ ?_)
      (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero _) (hs.mdifferentiable (by simp) t))
    mdifferentiable_id (hs.mdifferentiable (by simp))
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hg t).hasDerivAt (hd t) _)
    (Manifold.Orientation.preserves_subtypeVal_Icc t) hg.mdifferentiable.mdifferentiableAt
    (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero t)

/-- The heights of `F × [0, 1]` move to their images under the sigmoid function, by changes of
heights which preserve orientation. -/
theorem exists_family_sigmoid :
    ∃ h : ℝ → unitInterval → unitInterval,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun p : ℝ × unitInterval => h p.1 p.2) ∧
      (∀ u, Injective (h u)) ∧
      (∀ u, (o.prod (Manifold.Orientation.icc 0 1)).Preserves
        (o.prod (Manifold.Orientation.icc 0 1)) (Prod.map (id : F → F) (h u))) ∧
      h 0 = id ∧ h 1 = unitInterval.sigmoid ∘ Subtype.val := by
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hσ' (t : ℝ) : 0 < deriv Real.sigmoid t := by
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  -- the heights move along a clamped straight line
  have hmem (u : ℝ) (t : unitInterval) : Height.mix id Real.sigmoid u t ∈ unitInterval :=
    (convex_Icc (0 : ℝ) 1) t.2 ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩
      (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
      (sub_add_cancel _ _)
  let h : ℝ → unitInterval → unitInterval := fun u t => ⟨Height.mix id Real.sigmoid u t, hmem u t⟩
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × unitInterval => Height.mix id Real.sigmoid p.1 p.2 :=
    (Height.contDiff_mix contDiff_id hσ).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ fun p : ℝ × unitInterval => h p.1 p.2 :=
    contMDiff_iff_comp_subtypeVal_Icc.2 ⟨hm.continuous.subtype_mk _, hm⟩
  exact ⟨h, hh, fun u t t' e => Subtype.ext ((Height.strictMono_mix differentiable_id
      (hσ.differentiable (by simp)) (by simp) hσ' u).injective (congrArg Subtype.val e)),
    fun u => preserves_prodMap_of_deriv_pos o (hh.comp (contMDiff_const.prodMk contMDiff_id))
      ((Height.contDiff_mix_apply contDiff_id hσ u).differentiable (by simp))
      (fun t => Height.deriv_mix_pos differentiable_id (hσ.differentiable (by simp)) (by simp)
        hσ' u t) fun _ => rfl,
    funext fun t => Subtype.ext (Height.mix_zero _ _ _),
    funext fun t => Subtype.ext (Height.mix_one _ _ _)⟩

variable [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

/-- **A closed interval of heights.** The inclusion of `F × [0, 1]` in the thickened surface `F × ℝ`
is an isomorphism of skein modules. -/
theorem SkeinModule.bijective_map_prodMap_unitInterval :
    Bijective (map (o.prod (Manifold.Orientation.icc 0 1)) (thickenedOrientation o) R A
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ))) := by
  have hc : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ)) :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hci := (injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval)))
  have hco := preserves_prodMap_unitInterval o
  have hs := MixedLemmas.Skein.contMDiff_squeeze (I := I) (F := F)
  have hsi := (injective_id (α := F)).prodMap unitInterval.sigmoid_injective
  have hso := MixedLemmas.Skein.preserves_squeeze o
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hσ' (t : ℝ) : 0 < deriv Real.sigmoid t := by
    rw [(Real.hasDerivAt_sigmoid t).deriv]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  have h1 : (map (thickenedOrientation o) (o.prod (Manifold.Orientation.icc 0 1)) R A
      (Prod.map (id : F → F) unitInterval.sigmoid)).comp
        (map (o.prod (Manifold.Orientation.icc 0 1)) (thickenedOrientation o) R A
          (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ))) = LinearMap.id := by
    rw [← map_comp hs hsi hso hc hci hco, ← map_id]
    obtain ⟨h, hh, hhi, hho, e0, e1⟩ := exists_family_sigmoid o
    have key := map_eq_of_family (o := o.prod (Manifold.Orientation.icc 0 1))
      (o' := o.prod (Manifold.Orientation.icc 0 1)) (R := R) (A := A)
      (G := fun u => Prod.map (id : F → F) (h u))
      ((contMDiff_fst.comp contMDiff_snd).prodMk
        (hh.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
      (fun u _ => injective_id.prodMap (hhi u)) fun u _ => hho u
    beta_reduce at key
    rw [e0, e1, Prod.map_id] at key
    exact key.symm
  have h2 : (map (o.prod (Manifold.Orientation.icc 0 1)) (thickenedOrientation o) R A
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ))).comp
        (map (thickenedOrientation o) (o.prod (Manifold.Orientation.icc 0 1)) R A
          (Prod.map (id : F → F) unitInterval.sigmoid)) = LinearMap.id := by
    refine hom_ext _ _ _ fun L => ?_
    rw [LinearMap.comp_apply, map_mk hs hsi hso, map_mk hc hci hco]
    refine mk_eq_of_isotopic _ _ _ (FramedLink.bandIsotopic_heightChange (L := L) hσ hσ'
      contDiff_id
      (by simp) ?_ ?_).isotopic
    · rw [FramedLink.coe_map hc hci hco, FramedLink.coe_map hs hsi hso, ← image_comp]
      rfl
    · rw [Prod.map_id, image_id]
  exact ⟨LeftInverse.injective (LinearMap.congr_fun h1),
    RightInverse.surjective (LinearMap.congr_fun h2)⟩

/-- **The skein algebra with a closed interval of heights.** The skein algebra of the surface `F` is
the skein module of `F × [0, 1]`, by the inclusion in `F × ℝ`: a link with `L₁` in the upper half
and `L₂` in the lower half represents the product of the classes of `L₁` and `L₂`. -/
theorem SkeinAlgebra.exists_linearEquiv_unitInterval :
    ∃ e : SkeinModule (o.prod (Manifold.Orientation.icc 0 1)) R A ≃ₗ[R]
        SkeinModule (thickenedOrientation o) R A,
      (∀ (L : FramedLink (I.prod (𝓡∂ 1)) (F × unitInterval))
          (L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (L' : Set (F × ℝ)) = (fun q => (q.1, (q.2 : ℝ))) '' (L : Set (F × unitInterval)) →
          e (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A L') ∧
      ∀ L₁ L₂ L : FramedLink (I.prod (𝓡∂ 1)) (F × unitInterval),
        (∀ q, q ∈ L ↔ (∃ p ∈ L₁, q.1 = p.1 ∧ (q.2 : ℝ) = (p.2 + 1) / 2) ∨
          ∃ p ∈ L₂, q.1 = p.1 ∧ (q.2 : ℝ) = p.2 / 2) →
        e (SkeinModule.mk _ R A L) =
          SkeinAlgebra.mul o R A (e (SkeinModule.mk _ R A L₁)) (e (SkeinModule.mk _ R A L₂)) := by
  have hc : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ)) :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hci := (injective_id (α := F)).prodMap (Subtype.val_injective (p := (· ∈ unitInterval)))
  have hco := preserves_prodMap_unitInterval o
  refine ⟨LinearEquiv.ofBijective _ (SkeinModule.bijective_map_prodMap_unitInterval o R A),
    fun L L' h => SkeinModule.map_mk_of_coe_eq hc hci hco h, fun L₁ L₂ L hL => ?_⟩
  simp only [LinearEquiv.ofBijective_apply, SkeinModule.map_mk hc hci hco]
  -- both links are squeezed into their halves
  have hd (a : ℝ) (t : ℝ) : 0 < deriv (fun t : ℝ => (t + a) / 2) t := by simp
  have hh (a : ℝ) : ContDiff ℝ ∞ fun t : ℝ => (t + a) / 2 :=
    (contDiff_id.add contDiff_const).div_const _
  have hho (a : ℝ) := thickenedOrientation_preserves_prodMap_id o
    ((hh a).differentiable (by simp)) (hd a)
  have hhc (a : ℝ) : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) fun t : ℝ => (t + a) / 2) := contMDiff_id.prodMap (hh a).contMDiff
  have hhi (a : ℝ) : Injective (Prod.map (id : F → F) fun t : ℝ => (t + a) / 2) :=
    injective_id.prodMap fun s t e => by
      have := congrArg (· * 2) e
      simpa using this
  have key (a : ℝ) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
      SkeinModule.mk (thickenedOrientation o) R A K = SkeinModule.mk (thickenedOrientation o) R A
        (K.map (Prod.map (id : F → F) fun t : ℝ => (t + a) / 2)) :=
    SkeinModule.mk_eq_of_isotopic _ _ _ (FramedLink.bandIsotopic_heightChange (L := K) contDiff_id
      (by simp) (hh a) (hd a) (by rw [Prod.map_id, image_id])
      (FramedLink.coe_map (hhc a) (hhi a) (hho a) K)).isotopic
  have hlt (K : FramedLink (I.prod (𝓡∂ 1)) (F × unitInterval)) {q} (hq : q ∈ K) :
      (q.2 : ℝ) < 1 := by
    obtain ⟨n, b, hb, hK⟩ := K.exists_bands
    obtain ⟨i, s, t, ht, rfl⟩ : q ∈ bandSet b := hK ▸ hq
    have h : b i (s, t) ∈ (I.prod (𝓡∂ 1)).interior (F × unitInterval) := hb.2.2.2.2 i s t ht
    rw [ModelWithCorners.interior_prod, ← ModelWithCorners.compl_boundary (I := 𝓡∂ 1),
      boundary_Icc] at h
    exact unitInterval.lt_one_iff_ne_one.2 fun e => h.2 (Or.inr e)
  have hcoe (a : ℝ) (K : FramedLink (I.prod (𝓡∂ 1)) (F × unitInterval)) :
      (((K.map (Prod.map (id : F → F) (Subtype.val : unitInterval → ℝ)) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).map (Prod.map (id : F → F) fun t : ℝ => (t + a) / 2) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      (fun q => (q.1, ((q.2 : ℝ) + a) / 2)) '' (K : Set (F × unitInterval)) := by
    rw [FramedLink.coe_map (hhc a) (hhi a) (hho a), FramedLink.coe_map hc hci hco, ← image_comp]
    rfl
  rw [key 1 (L₁.map _), key 0 (L₂.map _)]
  refine (SkeinAlgebra.mk_mul_mk_of_above o R A ?_ ?_).symm
  · rw [hcoe, hcoe]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ -
    have h1 := hlt L₂ hq
    have h2 := p.2.2.1
    dsimp only
    linarith
  · rw [hcoe, hcoe, FramedLink.coe_map hc hci hco]
    ext ⟨x, t⟩
    constructor
    · rintro ⟨q, hq, e⟩
      obtain rfl : q.1 = x := congrArg Prod.fst e
      obtain rfl : (q.2 : ℝ) = t := congrArg Prod.snd e
      rcases (hL q).1 hq with ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩
      · exact Or.inl ⟨p, hp, Prod.ext h1.symm h2.symm⟩
      · exact Or.inr ⟨p, hp, Prod.ext h1.symm ((congrArg (· / 2) (add_zero _)).trans h2.symm)⟩
    · rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
      · have h : ((p.2 : ℝ) + 1) / 2 ∈ unitInterval := by
          constructor <;> linarith [p.2.2.1, p.2.2.2]
        exact ⟨(p.1, ⟨_, h⟩), (hL _).2 (Or.inl ⟨p, hp, rfl, rfl⟩), e⟩
      · have h : ((p.2 : ℝ) + 0) / 2 ∈ unitInterval := by
          constructor <;> linarith [p.2.2.1, p.2.2.2]
        exact ⟨(p.1, ⟨_, h⟩), (hL _).2 (Or.inr ⟨p, hp, rfl, congrArg (· / 2) (add_zero _)⟩), e⟩

end Skein
