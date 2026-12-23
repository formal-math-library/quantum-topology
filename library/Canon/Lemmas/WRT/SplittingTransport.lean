/-
Heegaard splittings of the 3-sphere which a diffeomorphism carries to each other have the same
space.
-/
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.WRT.SkeinOperator

/-!
# Heegaard splittings carried to each other

An orientation-preserving diffeomorphism of the 3-sphere which carries the first handlebody of a
splitting onto that of another carries the second handlebodies to each other too, and so the Hopf
pairings.  The spaces of the two splittings are therefore isomorphic, the vector of a framed link
going to that of its image.  The surfaces along which the sphere is cut, and their collars, need
not correspond; where they do, so do the operators of links of the thickened surfaces.

## Main results

* `WRT.HeegaardSplitting.mem_upper_iff`: the second handlebody is the exterior of the first.
* `WRT.HeegaardSplitting.exists_splitting_of_diffeomorph`: a splitting seen along a copy of its
  surface.
* `WRT.HeegaardSplitting.exists_linearEquiv_of_diffeomorph`: the isomorphism.
* `WRT.HeegaardSplitting.exists_linearEquiv_of_bicollar`: it carries operators to each other.
-/

open scoped Manifold ContDiff Topology
open Metric Set Skein

noncomputable section

namespace WRT.HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {G₁ : Type*} [TopologicalSpace G₁] {J' : ModelWithCorners ℝ E₁ G₁}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace G₁ F'] [IsManifold J' ∞ F']
  {oF' : Manifold.Orientation J' F'} {g' : ℕ} (s' : HeegaardSplitting oF' g')

/-- The open second handlebody is the exterior of the first. -/
theorem mem_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ s.upper ↔ x ∉ closure (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine ⟨fun hx hc => ?_, fun hx => by_contra fun hu => hx ?_⟩
  · obtain ⟨y, hy, hl⟩ := mem_closure_iff.1 hc _ s.upper.isOpen hx
    exact Set.disjoint_left.1 s.isSplittingCollar.disjoint hl hy
  · by_cases hl : x ∈ s.lower
    · exact subset_closure hl
    obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩ : x ∈ s.bicollar '' (univ ×ˢ {0}) := by
      rw [s.image_zero]
      exact fun h => h.elim hl hu
    refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun t => s.bicollar (p, t)) ?_
      (eventually_nhdsWithin_of_forall fun t ht => s.mem_lower p t ht)
    exact ((s.isLocalDiffeomorph.contMDiff.continuous.comp
      (Continuous.prodMk_right p)).tendsto 0).mono_left nhdsWithin_le_nhds

/-- The same splitting along a copy of the surface. -/
theorem exists_splitting_of_diffeomorph (φ : F' ≃ₘ^∞⟮J', J⟯ F) (hφ : oF'.Preserves oF φ) :
    ∃ t : HeegaardSplitting oF' g, t.lower = s.lower ∧ t.orientation = s.orientation ∧
      ∀ q, t.bicollar q = s.bicollar (φ q.1, q.2) := by
  let ψ := φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  exact ⟨{ s with
    bicollar := s.bicollar ∘ ψ
    isLocalDiffeomorph := ψ.isLocalDiffeomorph_comp_diffeomorph_iff.2 s.isLocalDiffeomorph
    injective := s.injective.comp ψ.injective
    preserves := fun p => (s.preserves (ψ p)).comp
      ((Manifold.Orientation.Preserves.prodMap hφ
        (Manifold.Orientation.preserves_diffeomorph_refl Manifold3.realLine)
        (φ.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) mdifferentiable_id) p)
      (s.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _)
      (ψ.contMDiff_toFun.mdifferentiable (by simp) _)
    image_zero := by
      rw [← s.image_zero, Set.image_comp]
      refine congrArg _ (Set.ext fun q => ⟨?_, fun hq => ⟨(φ.symm q.1, q.2), hq, ?_⟩⟩)
      · rintro ⟨p, hp, rfl⟩
        exact hp
      · exact Prod.ext (φ.apply_symm_apply q.1) rfl
    mem_lower := fun p u hu => s.mem_lower _ u hu
    mem_upper := fun p u hu => s.mem_upper _ u hu }, rfl, rfl, fun _ => rfl⟩

variable {s s'}

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] {Φ : M ≃ₘ^∞⟮I, I⟯ M'}
  {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens M'} (h : ∀ x, Φ x ∈ V ↔ x ∈ U)

/-- A diffeomorphism restricts to open sets that it carries to each other. -/
private def restrict : U ≃ₘ^∞⟮I, I⟯ V where
  toFun x := ⟨Φ x, (h x).2 x.2⟩
  invFun y := ⟨Φ.symm y, (h _).1 (by rw [Φ.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y)
  contMDiff_toFun := Manifold.contMDiff_opens_iff.2 (Φ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := Manifold.contMDiff_opens_iff.2 (Φ.symm.contMDiff.comp contMDiff_subtype_val)

private theorem preserves_restrict [IsManifold I 1 M] [IsManifold I 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} (hΦ : o.Preserves o' Φ) :
    (o.restrictOpens U).Preserves (o'.restrictOpens V) (restrict h) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (Φ.contMDiff.of_le (by simp))
    (fun x => hΦ x) fun _ => rfl

/-- The image of a framed link under the restriction. -/
private theorem image_map_restrict [IsManifold I ∞ M] [IsManifold I ∞ M'] [T2Space M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'} (hΦ : o.Preserves o' Φ)
    (L : FramedLink I U) :
    Subtype.val '' ((L.map (restrict h) : FramedLink I V) : Set V) =
      Φ '' (Subtype.val '' (L : Set U)) := by
  rw [FramedLink.coe_map (restrict h).contMDiff (restrict h).injective (preserves_restrict h hΦ),
    image_image, image_image]
  rfl

end Restriction

/-- **Splittings which correspond under a diffeomorphism of the sphere have isomorphic spaces**, and
the vector of a framed link corresponds to the vector of its image. -/
theorem exists_linearEquiv_of_diffeomorph
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : s.orientation.Preserves s'.orientation Φ) (hl : ∀ x, Φ x ∈ s'.lower ↔ x ∈ s.lower)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : BHMVSpace s R A ≃ₗ[R] BHMVSpace s' R A,
      ∀ (L : FramedLink (𝓡 3) s.lower) (L' : FramedLink (𝓡 3) s'.lower),
        Subtype.val '' (L' : Set s'.lower) = Φ '' (Subtype.val '' (L : Set s.lower)) →
          e (BHMVSpace.ofLink s R A L) = BHMVSpace.ofLink s' R A L' := by
  have hu : ∀ x, Φ x ∈ s'.upper ↔ x ∈ s.upper := fun x => by
    rw [mem_upper_iff, mem_upper_iff, show (s.lower : Set _) = Φ.toHomeomorph ⁻¹' s'.lower from
      Set.ext fun y => (hl y).symm, ← Φ.toHomeomorph.preimage_closure]
    rfl
  let f : SkeinModule s.lowerOrientation R A ≃ₗ[R] SkeinModule s'.lowerOrientation R A :=
    SkeinModule.mapEquiv (restrict hl) (preserves_restrict hl hΦ)
  let k : SkeinModule s.upperOrientation R A ≃ₗ[R] SkeinModule s'.upperOrientation R A :=
    SkeinModule.mapEquiv (restrict hu) (preserves_restrict hu hΦ)
  let m := SkeinModule.mapEquiv (R := R) (A := A) Φ hΦ
  have hp : ∀ u v, BHMVSpace.hopfPairing s' R A (f u) (k v) =
      m (BHMVSpace.hopfPairing s R A u v) := by
    suffices e : (BHMVSpace.hopfPairing s' R A).compl₁₂ f.toLinearMap k.toLinearMap =
        (BHMVSpace.hopfPairing s R A).compr₂ m.toLinearMap from
      fun u v => LinearMap.congr_fun₂ e u v
    refine SkeinModule.hom_ext _ R A fun L₁ => SkeinModule.hom_ext _ R A fun L₂ => ?_
    obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
      s.preserves_upper
      (by rw [Subtype.range_coe, Subtype.range_coe]; exact s.isSplittingCollar.disjoint) L₁ L₂
    show BHMVSpace.hopfPairing s' R A (f _) (k _) = m (BHMVSpace.hopfPairing s R A _ _)
    have hf : f (SkeinModule.mk s.lowerOrientation R A L₁) =
        SkeinModule.mk s'.lowerOrientation R A (L₁.map (restrict hl)) :=
      SkeinModule.map_mk (restrict hl).contMDiff (restrict hl).injective
        (preserves_restrict hl hΦ) L₁
    have hk : k (SkeinModule.mk s.upperOrientation R A L₂) =
        SkeinModule.mk s'.upperOrientation R A (L₂.map (restrict hu)) :=
      SkeinModule.map_mk (restrict hu).contMDiff (restrict hu).injective
        (preserves_restrict hu hΦ) L₂
    have hm : m (SkeinModule.mk s.orientation R A L) =
        SkeinModule.mk s'.orientation R A (L.map Φ) :=
      SkeinModule.map_mk Φ.contMDiff Φ.injective hΦ L
    rw [hf, hk, s.isUnionPairing_hopfPairing R A L₁ L₂ L hL, hm]
    refine s'.isUnionPairing_hopfPairing R A _ _ _ ?_
    rw [FramedLink.coe_map Φ.contMDiff Φ.injective hΦ, hL, image_union,
      image_map_restrict hl hΦ, image_map_restrict hu hΦ]
  have hker : (BHMVSpace.kernel s R A).map f.toLinearMap = BHMVSpace.kernel s' R A := by
    ext w
    obtain ⟨u, rfl⟩ := f.surjective w
    have hu0 : f u ∈ (BHMVSpace.kernel s R A).map f.toLinearMap ↔ u ∈ BHMVSpace.kernel s R A :=
      ⟨fun ⟨_, h, e⟩ => f.injective e ▸ h, fun h => ⟨u, h, rfl⟩⟩
    rw [hu0, BHMVSpace.kernel, BHMVSpace.kernel, LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨fun h => LinearMap.ext fun w => ?_, fun h => LinearMap.ext fun v => m.injective ?_⟩
    · obtain ⟨v, rfl⟩ := k.surjective w
      rw [hp, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [← hp, h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  refine ⟨Submodule.Quotient.equiv _ _ f hker, fun L L' hL => ?_⟩
  have hf : f (SkeinModule.mk s.lowerOrientation R A L) =
      SkeinModule.mk s'.lowerOrientation R A L' :=
    (SkeinModule.map_mk (restrict hl).contMDiff (restrict hl).injective
      (preserves_restrict hl hΦ) L).trans (congrArg _ (FramedLink.ext
        (Subtype.val_injective.image_injective ((image_map_restrict hl hΦ L).trans hL.symm))))
  exact congrArg (BHMVSpace.mk s' R A) hf

/-- Where the diffeomorphism carries the collars to each other too, the operators of framed links of
the thickened surfaces correspond. -/
theorem exists_linearEquiv_of_bicollar
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : s.orientation.Preserves s'.orientation Φ) (hl : ∀ x, Φ x ∈ s'.lower ↔ x ∈ s.lower)
    {φ : F ≃ F'} (hb : ∀ q, Φ (s.bicollar q) = s'.bicollar (φ q.1, q.2)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ e : BHMVSpace s R A ≃ₗ[R] BHMVSpace s' R A,
      (∀ (L : FramedLink (𝓡 3) s.lower) (L' : FramedLink (𝓡 3) s'.lower),
        Subtype.val '' (L' : Set s'.lower) = Φ '' (Subtype.val '' (L : Set s.lower)) →
          e (BHMVSpace.ofLink s R A L) = BHMVSpace.ofLink s' R A L') ∧
      ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' : FramedLink (J'.prod 𝓘(ℝ, ℝ)) (F' × ℝ)),
        (L' : Set (F' × ℝ)) = Prod.map φ id '' (L : Set (F × ℝ)) → ∀ v,
          e (skeinOperator s R A (SkeinModule.mk (thickenedOrientation oF) R A L) v) =
            skeinOperator s' R A (SkeinModule.mk (thickenedOrientation oF') R A L') (e v) := by
  have := s.compactSpace
  obtain ⟨e, he⟩ := exists_linearEquiv_of_diffeomorph hΦ hl R A
  refine ⟨e, he, fun L L' hL v => ?_⟩
  have hc : ∀ q, restrict hl (s.collar q) = s'.collar (φ q.1, q.2) := fun q => Subtype.ext (hb _)
  have key : ∀ K : FramedLink (𝓡 3) s.lower, ((K.map (restrict hl) : FramedLink (𝓡 3) s'.lower) :
      Set s'.lower) = restrict hl '' (K : Set s.lower) := fun K =>
    FramedLink.coe_map (restrict hl).contMDiff (restrict hl).injective (preserves_restrict hl hΦ) K
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) v
  suffices h : (e.toLinearMap.comp (skeinOperator s R A (SkeinModule.mk _ R A L))).comp
      (BHMVSpace.mk s R A) = ((skeinOperator s' R A (SkeinModule.mk _ R A L')).comp
        e.toLinearMap).comp (BHMVSpace.mk s R A) from LinearMap.congr_fun h u
  refine SkeinModule.hom_ext _ R A fun K₀ => ?_
  obtain ⟨K, hiso, hoff⟩ := s.isSplittingCollar.exists_isotopic_disjoint_collar
    s.preserves_lower s.coe_collar K₀
  rw [SkeinModule.mk_eq_of_isotopic _ R A hiso]
  obtain ⟨W, hW⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
    s.coe_collar L hoff
  have h1 : skeinOperator s R A (SkeinModule.mk (thickenedOrientation oF) R A L)
      (BHMVSpace.ofLink s R A K) = BHMVSpace.ofLink s R A W :=
    (s.skeinOperator_mk R A _ _).trans
      (congrArg _ (s.isCollarAction_collarAction R A L K W hoff hW))
  have h2 : skeinOperator s' R A (SkeinModule.mk (thickenedOrientation oF') R A L')
      (BHMVSpace.ofLink s' R A (K.map (restrict hl))) =
        BHMVSpace.ofLink s' R A (W.map (restrict hl)) := by
    refine (s'.skeinOperator_mk R A _ _).trans
      (congrArg _ (s'.isCollarAction_collarAction R A L' _ _ ?_ ?_))
    · rw [key, Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨x, hx, hxq⟩
      refine Set.disjoint_left.1 hoff ⟨(φ.symm q.1, q.2), ?_⟩ hx
      refine (restrict hl).injective ((hc _).trans (Eq.trans ?_ hxq.symm))
      simp
    · rw [key, key, hW, image_union, hL, image_image, image_image]
      simp only [hc]
      rfl
  have h3 : ∀ K : FramedLink (𝓡 3) s.lower,
      e (BHMVSpace.ofLink s R A K) = BHMVSpace.ofLink s' R A (K.map (restrict hl)) :=
    fun K => he _ _ (image_map_restrict hl hΦ K)
  exact (congrArg e h1).trans ((h3 W).trans (h2.symm.trans (congrArg _ (h3 K).symm)))

end WRT.HeegaardSplitting

end
