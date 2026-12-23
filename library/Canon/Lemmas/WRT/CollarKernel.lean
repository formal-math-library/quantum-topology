/-
Skeins that vanish in every embedding into Euclidean space vanish in the 3-sphere and act by zero
through a separating collar.
-/
import Canon.Lemmas.Skein.Bracket.Projections
import Canon.Lemmas.WRT.HeegaardCollar

/-!
# Skeins that vanish in space act by zero through a collar

A skein `x` of an oriented manifold `M` *vanishes in* an oriented manifold `M₀` when, for every
smooth injective orientation-preserving map `j : M → M₀` and every framed link `L'` of `M₀`
outside the range of `j`, the map `[L] ↦ [j(L) ∪ L']` sends `x` to zero.  For `M₀ = ℝ³` these
skeins form the radical by which the operator space of a surface is defined.

This file shows that a skein vanishing in `ℝ³` also vanishes in the 3-sphere, for the embeddings
that miss an open set, and that it therefore acts by zero on the space which a separating collar
in the 3-sphere defines: for the collar action `act` and the union pairing `P` of the two sides,
`P (act x u) v = 0` for all skeins `u` and `v` of the two sides.

## Main results

* `Skein.SkeinModule.unionRight_comp_map`: the maps `[L] ↦ [j(L) ∪ L']` are compatible with
  induced maps, so that the induced map of an embedding carries skeins vanishing in `M₀` to
  skeins vanishing in `M₀` (`Skein.SkeinModule.unionRight_map_eq_zero`).
* `Skein.SkeinModule.unionRight_eq_zero_of_hasProjections`: if `N` has projections to `M₀`, a
  skein vanishing in `M₀` is sent to zero by `[L] ↦ [ι(L) ∪ K]` for every embedding `ι` into `N`
  and every framed link `K` outside its range such that both lie in a compact proper subset.
* `Skein.SkeinModule.unionRight_sphere_eq_zero`: the case of the 3-sphere and `ℝ³`.
* `WRT.IsSplittingCollar.pairing_action_eq_zero`: for a separating collar of a compact nonempty
  surface in the 3-sphere, a skein of the thickened surface vanishing in `ℝ³` acts by zero.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  [IsManifold I₀ ∞ M₀]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁}
  {oN : Manifold.Orientation I' N} {o₀ : Manifold.Orientation I₀ M₀}
  {R : Type*} [CommRing R] {A : Rˣ}
  [T2Space N]
  [T2Space M₀]
  [T2Space M]

/-- The map `[L] ↦ [j(L) ∪ L']` composed with the map induced by a smooth injective
orientation-preserving map `k` is the map `[L] ↦ [j(k(L)) ∪ L']`. -/
theorem unionRight_comp_map {k : M₁ → M} (hk : ContMDiff I₁ I ∞ k) (hki : Injective k)
    (hko : o₁.Preserves o k) {j : M → N} (hj : ContMDiff I I' ∞ j) (hji : Injective j)
    (hjo : o.Preserves oN j) {L' : FramedLink I' N} (hL' : Disjoint (range j) (L' : Set N)) :
    (unionRight o oN R A j L').comp (map o₁ o R A k) = unionRight o₁ oN R A (j ∘ k) L' := by
  have hjko : o₁.Preserves oN (j ∘ k) := fun x =>
    (hjo (k x)).comp (hko x) (hj.mdifferentiable (by simp) _) (hk.mdifferentiable (by simp) _)
  have hd : Disjoint (range (j ∘ k)) (L' : Set N) := hL'.mono_left (range_comp_subset_range k j)
  refine hom_ext o₁ R A fun L => ?_
  rw [LinearMap.comp_apply, map_mk hk hki hko, unionRight_mk hj hji hjo hL',
    unionRight_mk (hj.comp hk) (hji.comp hki) hjko hd,
    FramedLink.map_map (FramedLink.coe_map hk hki hko L)]

/-- The map induced by a smooth injective orientation-preserving map `k : M₁ → M` carries the
skeins of `M₁` that vanish in `M₀` to skeins of `M` that vanish in `M₀`. -/
theorem unionRight_map_eq_zero {k : M₁ → M} (hk : ContMDiff I₁ I ∞ k) (hki : Injective k)
    (hko : o₁.Preserves o k) {x : SkeinModule o₁ R A}
    (hx : ∀ (j : M₁ → M₀) (L' : FramedLink I₀ M₀), ContMDiff I₁ I₀ ∞ j → Injective j →
      o₁.Preserves o₀ j → Disjoint (range j) (L' : Set M₀) → unionRight o₁ o₀ R A j L' x = 0)
    (j : M → M₀) (L' : FramedLink I₀ M₀) (hj : ContMDiff I I₀ ∞ j) (hji : Injective j)
    (hjo : o.Preserves o₀ j) (hL' : Disjoint (range j) (L' : Set M₀)) :
    unionRight o o₀ R A j L' (map o₁ o R A k x) = 0 := by
  rw [← LinearMap.comp_apply, unionRight_comp_map hk hki hko hj hji hjo hL']
  exact hx (j ∘ k) L' (hj.comp hk) (hji.comp hki)
    (fun y => (hjo (k y)).comp (hko y) (hj.mdifferentiable (by simp) _)
      (hk.mdifferentiable (by simp) _))
    (hL'.mono_left (range_comp_subset_range k j))

/-- **Skeins vanishing in `M₀` vanish in a manifold with projections to `M₀`.**  Let `N` have
projections to `M₀` inverse to the smooth injective orientation-preserving map `j₀ : M₀ → N`,
let `ι : M → N` be a smooth injective orientation-preserving map and `K` a framed link of `N`
outside the range of `ι`, both inside a compact proper subset `C` of `N`.  If the skein `x` of
`M` vanishes in `M₀`, then the map `[L] ↦ [ι(L) ∪ K]` sends `x` to zero: projecting `C` to `M₀`
turns this map into such a map for `M₀`, followed by the map induced by `j₀`. -/
theorem unionRight_eq_zero_of_hasProjections {j₀ : M₀ → N} (hp : HasProjections oN o₀ j₀)
    (hj₀ : ContMDiff I₀ I' ∞ j₀) (hj₀i : Injective j₀) (hj₀o : o₀.Preserves oN j₀)
    {ι : M → N} (hι : ContMDiff I I' ∞ ι) (hιi : Injective ι) (hιo : o.Preserves oN ι)
    {K : FramedLink I' N} (hK : Disjoint (range ι) (K : Set N))
    {C : Set N} (hC : IsCompact C) (hCne : C ≠ univ) (hιC : range ι ⊆ C)
    (hKC : (K : Set N) ⊆ C) {x : SkeinModule o R A}
    (hx : ∀ (j : M → M₀) (L' : FramedLink I₀ M₀), ContMDiff I I₀ ∞ j → Injective j →
      o.Preserves o₀ j → Disjoint (range j) (L' : Set M₀) → unionRight o o₀ R A j L' x = 0) :
    unionRight o oN R A ι K x = 0 := by
  obtain ⟨g, V, hg, hCV, hV, hgo, hiso⟩ := hp C hC hCne
  have hιV : ∀ y, ι y ∈ V := fun y => hCV (hιC (mem_range_self y))
  -- the projected embedding and the projected link
  have hj : ContMDiff I I₀ ∞ (g ∘ ι) := hg.comp hι
  have hji : Injective (g ∘ ι) := fun a b hab => hιi (hV (hιV a) (hιV b) hab)
  have hjo : o.Preserves o₀ (g ∘ ι) := fun y =>
    (hgo (ι y) (hιV y)).comp (hιo y) (hg.mdifferentiable (by simp) _)
      (hι.mdifferentiable (by simp) _)
  obtain ⟨K', hK'⟩ := K.exists_coe_eq_image_of_preservesAt hg hV hgo (hKC.trans hCV)
  have hd : Disjoint (range (g ∘ ι)) (K' : Set M₀) := by
    rw [hK', Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb, hba⟩
    exact Set.disjoint_left.1 hK (mem_range_self a)
      (hV (hιV a) (hCV (hKC hb)) hba.symm ▸ hb)
  -- the two maps agree on the classes of framed links
  have key : unionRight o oN R A ι K =
      (map o₀ oN R A j₀).comp (unionRight o o₀ R A (g ∘ ι) K') := by
    refine hom_ext o R A fun L => ?_
    rw [LinearMap.comp_apply, unionRight_mk hι hιi hιo hK, unionRight_mk hj hji hjo hd,
      map_mk hj₀ hj₀i hj₀o]
    refine mk_eq_of_isotopic oN R A (hiso _ _ ?_ ?_)
    · rw [FramedLink.coe_map_union hι hιi hιo L hK]
      exact union_subset ((image_subset_range ι _).trans (hιC.trans hCV)) (hKC.trans hCV)
    · rw [FramedLink.coe_map_union hj hji hjo L hd, FramedLink.coe_map_union hι hιi hιo L hK,
        image_union, image_image, hK']
      rfl
  rw [key, LinearMap.comp_apply, hx (g ∘ ι) K' hj hji hjo hd, map_zero]

/-- **Skeins vanishing in `ℝ³` vanish in the 3-sphere.**  Let `ι` be a smooth injective
orientation-preserving map of `M` into the 3-sphere and `K` a framed link of the sphere outside
the range of `ι`, such that the closure of the range of `ι` and `K` do not cover the sphere.  If
the skein `x` of `M` vanishes in `ℝ³`, then the map `[L] ↦ [ι(L) ∪ K]` sends `x` to zero. -/
theorem unionRight_sphere_eq_zero
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hι : ContMDiff I (𝓡 3) ∞ ι)
    (hιi : Injective ι) (hιo : o.Preserves oN ι)
    {K : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : Disjoint (range ι) (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (hne : closure (range ι) ∪ (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≠ univ)
    {x : SkeinModule o R A}
    (hx : ∀ (j : M → EuclideanSpace ℝ (Fin 3))
      (L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))), ContMDiff I (𝓡 3) ∞ j → Injective j →
      o.Preserves (Manifold.Orientation.euclidean 3) j →
      Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      unionRight o (Manifold.Orientation.euclidean 3) R A j L' x = 0) :
    unionRight o oN R A ι K x = 0 := by
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves oN
  exact unionRight_eq_zero_of_hasProjections (hasProjections_sphere hε hεo)
    (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo hι hιi hιo hK
    ((isClosed_closure.union K.isClosed_coe).isCompact) hne
    (subset_closure.trans subset_union_left) subset_union_right hx

end SkeinModule

end Skein

namespace WRT

open Skein

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S] [CompactSpace S]
  [Nonempty S]
  {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {B : S × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {U₁ U₂ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {o₁ : Manifold.Orientation (𝓡 3) U₁} {o₂ : Manifold.Orientation (𝓡 3) U₂} {i : S × ℝ → U₁}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **Skeins vanishing in `ℝ³` act by zero through a separating collar of the 3-sphere.**  Let
`B` be a two-sided collar of a compact nonempty surface `S` separating two open subsets of the
3-sphere, `act` the collar action of the skeins of `S × ℝ` on the skeins of the lower side and
`P` the union pairing of the two sides.  If the skein `x` of `S × ℝ` vanishes in `ℝ³`, then
`P (act x u) v = 0` for all skeins `u` of the lower side and `v` of the upper side: for framed
links `L₁`, off the collar, and `L₂` of the two sides, the map `x ↦ P (act x [L₁]) [L₂]` is the
map `[L] ↦ [i(L) ∪ L₁ ∪ L₂]` into the skein module of the sphere, and the collar with the two
links misses a point of the upper side. -/
theorem IsSplittingCollar.pairing_action_eq_zero (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hi : ∀ q, (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    {P : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule oN R A}
    (hP : IsUnionPairing o₁ o₂ oN
      (Subtype.val : U₁ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Subtype.val : U₂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R A P)
    {x : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A}
    (hx : ∀ (j : S × ℝ → EuclideanSpace ℝ (Fin 3))
      (L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
      ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j → Injective j →
      (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves
        (Manifold.Orientation.euclidean 3) j →
      Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
      SkeinModule.unionRight (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR))
        (Manifold.Orientation.euclidean 3) R A j L' x = 0)
    (u : SkeinModule o₁ R A) (v : SkeinModule o₂ R A) : P (act x u) v = 0 := by
  -- it is enough to treat the classes of framed links
  suffices key : ∀ (L₁ : FramedLink (𝓡 3) U₁) (L₂ : FramedLink (𝓡 3) U₂),
      P (act x (SkeinModule.mk o₁ R A L₁)) (SkeinModule.mk o₂ R A L₂) = 0 by
    have h1 : ∀ L₁ : FramedLink (𝓡 3) U₁, P (act x (SkeinModule.mk o₁ R A L₁)) = 0 := fun L₁ =>
      SkeinModule.hom_ext o₂ R A fun L₂ => by
        rw [key L₁ L₂]
        rfl
    have h2 : P.comp (act x) = 0 := SkeinModule.hom_ext o₁ R A fun L₁ => by
      rw [LinearMap.comp_apply, h1 L₁]
      rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun h2 u) v
  intro L₁ L₂
  obtain ⟨L₁', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L₁
  rw [SkeinModule.mk_eq_of_isotopic o₁ R A hiso]
  -- the collar as a map into the sphere
  have hic := h.contMDiff_collar hi
  have hιs : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    contMDiff_subtype_val.comp hic
  have hιi : Injective (fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Subtype.val_injective.comp (h.injective_collar hi)
  have hιo : (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)).Preserves oN
      (fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun q =>
    (hU₁ (i q)).comp (h.preserves_collar hU₁ hi q)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (hic.mdifferentiable (by simp) _)
  -- the two links as one framed link of the sphere, outside the collar
  have hvd : Disjoint
      (range (Subtype.val : U₁ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (range (Subtype.val : U₂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact h.disjoint
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
    Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd L₁' L₂
  have hKd : Disjoint (range fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [hK, Set.disjoint_union_right]
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨y, hy, hyq⟩
      have hyq' : y = i q := Subtype.val_injective hyq
      exact Set.disjoint_left.1 hoff (mem_range_self q) (hyq' ▸ hy)
    · rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨y, -, hyq⟩
      have hyq' : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = i q := hyq
      exact Set.disjoint_left.1 h.disjoint (i q).2 (hyq' ▸ y.2)
  -- the map `x ↦ P (act x [L₁']) [L₂]` is the map `[L] ↦ [i(L) ∪ K]`
  have hΦ : (P.flip (SkeinModule.mk o₂ R A L₂)).comp (act.flip (SkeinModule.mk o₁ R A L₁')) =
      SkeinModule.unionRight (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) oN R A
        (fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) K := by
    refine SkeinModule.hom_ext _ R A fun L => ?_
    obtain ⟨K₁, hK₁⟩ := h.exists_coe_eq_collar_union hU₁ hi L hoff
    obtain ⟨W, hW⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd K₁ L₂
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      hact L L₁' K₁ hoff hK₁, hP K₁ L₂ W hW]
    refine (SkeinModule.unionRight_mk_of_coe_eq hιs hιi hιo hKd ?_).symm
    rw [hW, hK₁, hK, image_union, image_image, union_assoc]
  -- a point of the upper side off the link `L₂` is outside the collar and the two links
  have hne : closure (range fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪
      (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≠ univ := by
    obtain ⟨p⟩ := ‹Nonempty S›
    have hy : ∃ y : U₂, y ∉ (L₂ : Set U₂) := by
      by_contra hall
      have huniv : (L₂ : Set U₂) = univ :=
        eq_univ_of_forall fun y => not_not.1 fun hy => hall ⟨y, hy⟩
      have hint := FramedLink.interior_coe (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) L₂
      rw [huniv, interior_univ] at hint
      exact (hint ▸ mem_univ (⟨B (p, 1), (h.mem_right_iff p 1).2 one_pos⟩ : U₂) :
        (⟨B (p, 1), (h.mem_right_iff p 1).2 one_pos⟩ : U₂) ∈ (∅ : Set U₂))
    obtain ⟨y, hy⟩ := hy
    have hZ : IsClosed (B '' (univ ×ˢ Icc (-1 : ℝ) 0)) :=
      ((isCompact_univ.prod isCompact_Icc).image h.isLocalDiffeomorph.contMDiff.continuous).isClosed
    have hrange : closure (range fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆
        B '' (univ ×ˢ Icc (-1 : ℝ) 0) := by
      refine closure_minimal ?_ hZ
      rintro _ ⟨q, rfl⟩
      exact ⟨(q.1, lowerCollar q.2), ⟨mem_univ _, (neg_one_lt_lowerCollar q.2).le,
        (lowerCollar_neg q.2).le⟩, (hi q).symm⟩
    intro hcov
    have hmem : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        closure (range fun q => (i q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪
          (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := hcov ▸ mem_univ _
    rcases hmem with hmem | hmem
    · obtain ⟨⟨a, t⟩, ⟨-, -, ht⟩, hat⟩ := hrange hmem
      have : 0 < t := (h.mem_right_iff a t).1 (hat ▸ y.2)
      exact absurd ht (not_le.2 this)
    · rw [hK] at hmem
      rcases hmem with ⟨z, -, hz⟩ | ⟨z, hz, hzy⟩
      · exact Set.disjoint_left.1 h.disjoint (hz ▸ z.2) y.2
      · exact hy (Subtype.val_injective hzy ▸ hz)
  haveI : T2Space (S × ℝ) := T2Space.of_injective_continuous hιi hιs.continuous
  have hzero := SkeinModule.unionRight_sphere_eq_zero hιs hιi hιo hKd hne hx
  rw [← hΦ] at hzero
  exact hzero

end WRT
