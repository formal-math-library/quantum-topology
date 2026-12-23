import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Diffeomorphisms supported in a chart

A smooth family of bijections of a chart domain with bijective differentials, each the identity
outside a compact set, extends by the identity to a smooth family of diffeomorphisms. Maps of the
plane that keep the closed half plane restrict to it.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- A family of self-maps of a chart domain supported in a compact set extends to a family of
diffeomorphisms supported in the image of that set. -/
theorem exists_diffeomorph_extend [Nonempty M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {ψ : M → F} (hψo : Topology.IsOpenEmbedding ψ)
    (hψs : ContMDiff J I ∞ ψ) (hψd : ∀ p, Bijective (mfderiv J I ψ p)) {g : P → M → M}
    (hg : ContMDiff (𝓘(ℝ, P).prod J) J ∞ fun p : P × M => g p.1 p.2)
    (hbij : ∀ s, Bijective (g s)) (hd : ∀ s p, Bijective (mfderiv J J (g s) p)) {C : Set M}
    (hC : IsCompact C) (hgC : ∀ s p, p ∉ C → g s p = p) :
    ∃ Φ : P → F ≃ₘ^∞⟮I, I⟯ F,
      ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × F => Φ p.1 p.2) ∧
      (∀ s p, Φ s (ψ p) = ψ (g s p)) ∧ (∀ s, g s = id → ∀ x, Φ s x = x) ∧
      ∀ s x, x ∉ ψ '' C → Φ s x = x := by
  set T : P → F → F := fun s => Function.extend ψ (ψ ∘ g s) id
  have hin : ∀ s p, T s (ψ p) = ψ (g s p) := fun s p => hψo.injective.extend_apply _ _ p
  have hout : ∀ s x, x ∉ ψ '' C → T s x = x := fun s x hx => by
    by_cases h : x ∈ range ψ
    · obtain ⟨p, rfl⟩ := h
      rw [hin, hgC s p fun hp => hx ⟨p, hp, rfl⟩]
    · exact extend_apply' _ _ _ h
  have hinv : ContMDiffOn I J ∞ (invFun ψ) (range ψ) := by
    refine contMDiffOn_of_rightInvOn isOpen_univ hψo.isOpen_range hψs.contMDiffOn ?_
      (fun _ _ => mem_univ _) (fun y hy => invFun_eq hy) fun y _ => hψd _
    refine (continuousOn_open_iff hψo.isOpen_range).2 fun W hW => ?_
    rw [show range ψ ∩ invFun ψ ⁻¹' W = ψ '' W by
      ext y
      refine ⟨fun ⟨hy, hyW⟩ => ⟨_, hyW, invFun_eq hy⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, by rwa [mem_preimage, leftInverse_invFun hψo.injective p]⟩]
    exact hψo.isOpenMap W hW
  have hK : IsClosed (ψ '' C) := (hC.image hψo.continuous).isClosed
  have hsmooth : ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun p : P × F => T p.1 p.2 := by
    rintro ⟨s, x⟩
    by_cases h : x ∈ range ψ
    · have hi : ContMDiffAt (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).prod J) ∞
          (fun p : P × F => (p.1, invFun ψ p.2)) (s, x) :=
        contMDiffAt_fst.prodMk ((hinv.contMDiffAt (hψo.isOpen_range.mem_nhds h)).comp
          (f := fun p : P × F => p.2) (s, x) contMDiffAt_snd)
      refine ((hψs _).comp _ ((hg _).comp _ hi)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hψo.isOpen_range.mem_nhds h)] with p hp
      obtain ⟨y, hy⟩ := hp
      show T p.1 p.2 = ψ (g p.1 (invFun ψ p.2))
      rw [← hy, hin, leftInverse_invFun hψo.injective y]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hK.isOpen_compl.mem_nhds fun hx => h (image_subset_range _ _ hx))] with p hp
      exact hout _ _ hp
  have hs : ∀ s, ContMDiff I I ∞ (T s) := fun s =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hTbij : ∀ s, Bijective (T s) := fun s => by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range ψ <;> by_cases hy : y ∈ range ψ
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [hin, hin] at e
        rw [(hbij s).1 (hψo.injective e)]
      · obtain ⟨p, rfl⟩ := hx
        rw [hin, hout s y fun h => hy (image_subset_range _ _ h)] at e
        exact absurd ⟨_, e⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hin, hout s x fun h => hx (image_subset_range _ _ h)] at e
        exact absurd ⟨_, e.symm⟩ hx
      · rwa [hout s x fun h => hx (image_subset_range _ _ h),
          hout s y fun h => hy (image_subset_range _ _ h)] at e
    · by_cases hy : y ∈ range ψ
      · obtain ⟨q, rfl⟩ := hy
        obtain ⟨p, rfl⟩ := (hbij s).2 q
        exact ⟨ψ p, hin s p⟩
      · exact ⟨y, hout s y fun h => hy (image_subset_range _ _ h)⟩
  have hTd : ∀ s x, Bijective (mfderiv I I (T s) x) := fun s x => by
    by_cases h : x ∈ range ψ
    · obtain ⟨p, rfl⟩ := h
      have e₁ := mfderiv_comp p ((hs s).mdifferentiableAt (by simp))
        (hψs.mdifferentiableAt (by simp))
      have e₂ := mfderiv_comp p (f := g s) (hψs.mdifferentiableAt (by simp))
        ((hg.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      rw [show T s ∘ ψ = ψ ∘ g s from funext (hin s)] at e₁
      refine (Bijective.of_comp_iff _ (hψd p)).1 ?_
      refine cast ?_ ((hψd (g s p)).comp (hd s p))
      exact congrArg Bijective (funext fun v => (DFunLike.congr_fun (e₂.symm.trans e₁) v :))
    · have he : T s =ᶠ[𝓝 x] id := by
        filter_upwards [hK.isOpen_compl.mem_nhds fun hx => h (image_subset_range _ _ hx)] with y hy
        exact hout s y hy
      rw [he.mfderiv_eq, mfderiv_id]
      exact bijective_id
  have hclosed : ∀ s, IsClosedMap (T s) := fun s A hA => by
    have hfix : ∀ x ∈ closure (ψ '' C)ᶜ, T s x = x :=
      fun x hx => Set.EqOn.closure (f := T s) (g := id) (fun y hy => hout s y hy)
        (hs s).continuous continuous_id hx
    have e : T s '' A = T s '' (A ∩ ψ '' C) ∪ (A ∩ closure (ψ '' C)ᶜ) := by
      refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) ?_)
      · rintro _ ⟨x, hx, rfl⟩
        by_cases h : x ∈ ψ '' C
        · exact .inl ⟨x, ⟨hx, h⟩, rfl⟩
        · rw [hfix x (subset_closure h)]
          exact .inr ⟨hx, subset_closure h⟩
      · exact fun x hx => ⟨x, hx.1, hfix x hx.2⟩
    rw [e]
    exact (((hC.image hψo.continuous).inter_left hA).image (hs s).continuous).isClosed.union
      (hA.inter isClosed_closure)
  let e : P → F ≃ F := fun s => Equiv.ofBijective (T s) (hTbij s)
  let Φ : P → F ≃ₘ^∞⟮I, I⟯ F := fun s =>
    { toEquiv := e s
      contMDiff_toFun := hs s
      contMDiff_invFun := contMDiffOn_univ.1 <| contMDiffOn_of_rightInvOn isOpen_univ isOpen_univ
        (hs s).contMDiffOn (continuous_iff_isClosed.2 fun A hA => by
          rw [← Equiv.image_eq_preimage_symm]
          exact hclosed s A hA).continuousOn
        (fun _ _ => mem_univ _) (fun y _ => (e s).apply_symm_apply y) fun y _ => hTd s _ }
  refine ⟨Φ, hsmooth, hin, fun s hid x => ?_, hout⟩
  by_cases h : x ∈ range ψ
  · obtain ⟨p, rfl⟩ := h
    exact (hin s p).trans (by rw [hid]; rfl)
  · exact extend_apply' _ _ _ h

/-- A map of the plane, used on the closed half plane. -/
def halfPlaneMap (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (g ((𝓡∂ 2) x))

variable {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The coordinates of the image when the map keeps the half plane. -/
lemma coe_halfPlaneMap (hg : MapsTo g (range (𝓡∂ 2)) (range (𝓡∂ 2))) (x : EuclideanHalfSpace 2) :
    (𝓡∂ 2) (halfPlaneMap g x) = g ((𝓡∂ 2) x) :=
  (𝓡∂ 2).right_inv (hg (mem_range_self x))

/-- A smooth family of maps that keep the half plane is smooth on it. -/
lemma contMDiff_halfPlaneMap {γ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => γ z.1 z.2)
    (hm : ∀ s, MapsTo (γ s) (range (𝓡∂ 2)) (range (𝓡∂ 2))) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun z : ℝ × EuclideanHalfSpace 2 => halfPlaneMap (γ z.1) z.2 := by
  refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2) (n := ∞)).comp_contMDiff
    (f := fun z : ℝ × EuclideanHalfSpace 2 => γ z.1 ((𝓡∂ 2) z.2)) ?_
    fun z => hm z.1 (mem_range_self z.2)
  exact hγ.contMDiff.comp (contMDiff_fst.prodMk_space
    ((ModelWithCorners.contMDiff (I := 𝓡∂ 2)).comp contMDiff_snd))

/-- A smooth map that keeps the half plane is smooth on it. -/
lemma contMDiff_halfPlaneMap_of_contDiff (hg : ContDiff ℝ ∞ g)
    (hm : MapsTo g (range (𝓡∂ 2)) (range (𝓡∂ 2))) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfPlaneMap g) :=
  (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2) (n := ∞)).comp_contMDiff
    (f := fun x => g ((𝓡∂ 2) x))
    (hg.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))) fun x => hm (mem_range_self x)

/-- Its differential is that of the map of the plane. -/
lemma mfderiv_halfPlaneMap (hg : ContDiff ℝ ∞ g)
    (hm : MapsTo g (range (𝓡∂ 2)) (range (𝓡∂ 2))) (x : EuclideanHalfSpace 2) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (halfPlaneMap g) x = fderiv ℝ g ((𝓡∂ 2) x) := by
  refine HasMFDerivAt.mfderiv ⟨?_, ?_⟩
  · exact ((𝓡∂ 2).continuous_symm.comp (hg.continuous.comp (𝓡∂ 2).continuous)).continuousAt
  · refine (((hg.differentiable (by simp)) _).hasFDerivAt.hasFDerivWithinAt).congr ?_ ?_
    · rintro _ ⟨y, rfl⟩
      show (𝓡∂ 2) (halfPlaneMap g ((𝓡∂ 2).symm ((𝓡∂ 2) y))) = g ((𝓡∂ 2) y)
      rw [coe_halfPlaneMap hm, (𝓡∂ 2).left_inv]
    · show (𝓡∂ 2) (halfPlaneMap g ((𝓡∂ 2).symm ((𝓡∂ 2) x))) = g ((𝓡∂ 2) x)
      rw [coe_halfPlaneMap hm, (𝓡∂ 2).left_inv]

end Canon

end
