import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Skein modules of open subsets in charts

A smooth injective orientation-preserving map `j : N → M` of manifolds of the same dimension is
a diffeomorphism of `N` onto its range, an open subset `U` of `M`, so the skein module of `N` is
the skein module of `U` with the restricted orientation.

This is used to rewrite a statement about the inclusions of open subsets `W ⊆ U₁`, `W ⊆ U₂` of
`M` in charts: if `W`, `U₁`, `U₂` are the ranges of `j : N → M`, `T₁ : N₁ → M`, `T₂ : N₂ → M`,
with `j = T₁ ∘ s₁ = T₂ ∘ s₂`, the inclusions are the maps `s₁ : N → N₁` and `s₂ : N → N₂`.

## Main results

* `Skein.exists_diffeomorph_opens_of_range`: the diffeomorphism of `N` onto the range of `j`.
* `Skein.SkeinModule.surjective_and_ker_map_of_charts`: if the skein module of `W` maps onto
  that of `M` with kernel the sum of the kernels of the maps to the skein modules of `U₁` and
  `U₂`, then the map induced by `j` is onto with kernel the sum of the kernels of the maps
  induced by `s₁` and `s₂`.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [BoundarylessManifold I' N] {oN : Manifold.Orientation I' N}

/-- A smooth injective orientation-preserving map `j` from a finite-dimensional manifold without
boundary is a diffeomorphism onto its range `U`, an open subset of the target, and this
diffeomorphism preserves orientation when `U` carries the restricted orientation. -/
theorem exists_diffeomorph_opens_of_range [FiniteDimensional ℝ E'] {j : N → M} (hj : ContMDiff I' I ∞ j)
    (hinj : Injective j) (ho : oN.Preserves o j) {U : Opens M} (hU : range j = U) :
    ∃ Φ : N ≃ₘ^∞⟮I', I⟯ U, (∀ x, (Φ x : M) = j x) ∧ oN.Preserves (o.restrictOpens U) Φ := by
  have hmem : ∀ x, j x ∈ U := fun x => by
    have h : j x ∈ (U : Set M) := hU ▸ mem_range_self x
    exact h
  let r : N → U := fun x => ⟨j x, hmem x⟩
  have hloc : ∀ x, IsLocalDiffeomorphAt I' I ∞ j x := fun x => by
    obtain ⟨B, hB, -⟩ := ho x
    have B' : E' ≃ₗ[ℝ] E := B
    have : FiniteDimensional ℝ E := B'.finiteDimensional
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hj y) ?_
    have h : ⇑(mfderiv I' I j x) = ⇑B := funext fun v => (hB v).symm
    rw [h]
    exact B.bijective
  have hr : IsLocalDiffeomorph I' I ∞ r := by
    intro x
    have h1 : IsLocalDiffeomorphAt I' I ∞ ((Subtype.val : U → M) ∘ r) x := hloc x
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r x)) h1 ?_
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt
  have hbij : Bijective r := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun u => ?_⟩
    have hu : (u : M) ∈ range j := hU ▸ u.2
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨hr.diffeomorphOfBijective hbij, fun x => rfl, fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (o.restrictOpens_preserves U (r x)) (ho x)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U (r x)).mdifferentiableAt (by simp))
    ((hr x).mdifferentiableAt (by simp))

namespace SkeinModule

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type*} [TopologicalSpace N₁]
  [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [BoundarylessManifold I₁ N₁]
  {o₁ : Manifold.Orientation I₁ N₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂]
  [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂] [BoundarylessManifold I₂ N₂]
  {o₂ : Manifold.Orientation I₂ N₂} {R : Type*} [CommRing R] {A : Rˣ}

/-- The inclusion of an open subset in a larger one preserves the restricted orientations. -/
theorem preserves_inclusion (o : Manifold.Orientation I M) {W U : Opens M} (h : W ≤ U) :
    (o.restrictOpens W).Preserves (o.restrictOpens U) (Opens.inclusion h) :=
  Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
    (fun v => (contMDiff_inclusion (n := ∞) h).mdifferentiableAt (by simp))
    (fun _ _ => mdifferentiableAt_id) (fun x _ => o.preservesAt_id x)

omit [BoundarylessManifold I' N] [BoundarylessManifold I₁ N₁] in
/-- The map of skein modules induced by an inclusion of open subsets, read in charts: if `W` and
`U` are the ranges of the charts `j` and `T`, with diffeomorphisms `ΦW` and `ΦU` onto them, and
`j = T ∘ s`, then the kernel of the inclusion after `ΦW` is the kernel of the map induced by
`s`. -/
theorem ker_map_inclusion_comp [T2Space M] [T2Space N₁] {j : N → M} {T : N₁ → M} {s : N → N₁}
    (hs : ContMDiff I' I₁ ∞ s) (hso : oN.Preserves o₁ s) (hjinj : Injective j)
    (hT : ∀ x, T (s x) = j x) {W U : Opens M} (hWU : W ≤ U)
    (ΦW : N ≃ₘ^∞⟮I', I⟯ W) (hΦW : ∀ x, (ΦW x : M) = j x)
    (hΦWo : oN.Preserves (o.restrictOpens W) ΦW)
    (ΦU : N₁ ≃ₘ^∞⟮I₁, I⟯ U) (hΦU : ∀ x, (ΦU x : M) = T x)
    (hΦUo : o₁.Preserves (o.restrictOpens U) ΦU) :
    LinearMap.ker ((map (o.restrictOpens W) (o.restrictOpens U) R A (Opens.inclusion hWU)).comp
        (map oN (o.restrictOpens W) R A ΦW)) = LinearMap.ker (map oN o₁ R A s) := by
  have hsinj : Injective s := fun x y h => hjinj (by rw [← hT x, ← hT y, h])
  have key : (map (o.restrictOpens W) (o.restrictOpens U) R A (Opens.inclusion hWU)).comp
      (map oN (o.restrictOpens W) R A ΦW)
      = (map o₁ (o.restrictOpens U) R A ΦU).comp (map oN o₁ R A s) := by
    rw [← map_comp (contMDiff_inclusion hWU) (inclusion_injective hWU)
        (preserves_inclusion o hWU) ΦW.contMDiff ΦW.injective hΦWo,
      ← map_comp ΦU.contMDiff ΦU.injective hΦUo hs hsinj hso]
    congr 1
    funext x
    apply Subtype.ext
    show (ΦW x : M) = ΦU (s x)
    rw [hΦW, hΦU, hT]
  rw [key]
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr (mapEquiv (R := R) (A := A) ΦU hΦUo).injective)

/-- **A Mayer–Vietoris statement read in charts.**  Let `W ⊆ U₁, U₂` be open subsets of `M`, the
ranges of smooth injective orientation-preserving maps `j : N → M`, `T₁ : N₁ → M` and
`T₂ : N₂ → M`, with `j = T₁ ∘ s₁ = T₂ ∘ s₂` for smooth orientation-preserving maps
`s₁ : N → N₁` and `s₂ : N → N₂`.  If the skein module of `W` maps onto the skein module of `M`,
with kernel the sum of the kernels of the maps to the skein modules of `U₁` and `U₂`, then the
map induced by `j` is onto, and its kernel is the sum of the kernels of the maps induced by `s₁`
and `s₂`. -/
theorem surjective_and_ker_map_of_charts [T2Space N] [T2Space N₂] [T2Space N₁] [T2Space M]
    [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] {j : N → M} {T₁ : N₁ → M} {T₂ : N₂ → M}
    {s₁ : N → N₁} {s₂ : N → N₂} (hj : ContMDiff I' I ∞ j) (hjinj : Injective j)
    (hjo : oN.Preserves o j) (hT₁ : ContMDiff I₁ I ∞ T₁) (hT₁inj : Injective T₁)
    (hT₁o : o₁.Preserves o T₁) (hT₂ : ContMDiff I₂ I ∞ T₂) (hT₂inj : Injective T₂)
    (hT₂o : o₂.Preserves o T₂) (hs₁ : ContMDiff I' I₁ ∞ s₁) (hs₁o : oN.Preserves o₁ s₁)
    (hs₂ : ContMDiff I' I₂ ∞ s₂) (hs₂o : oN.Preserves o₂ s₂) (h₁ : ∀ x, T₁ (s₁ x) = j x)
    (h₂ : ∀ x, T₂ (s₂ x) = j x) {W U₁ U₂ : Opens M} (hW : range j = W) (hU₁ : range T₁ = U₁)
    (hU₂ : range T₂ = U₂) (hWU₁ : W ≤ U₁) (hWU₂ : W ≤ U₂)
    (hsurj : Surjective (map (o.restrictOpens W) o R A (Subtype.val : W → M)))
    (hker : LinearMap.ker (map (o.restrictOpens W) o R A (Subtype.val : W → M)) =
      LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U₁) R A (Opens.inclusion hWU₁)) ⊔
        LinearMap.ker
          (map (o.restrictOpens W) (o.restrictOpens U₂) R A (Opens.inclusion hWU₂))) :
    Surjective (map oN o R A j) ∧
      LinearMap.ker (map oN o R A j) =
        LinearMap.ker (map oN o₁ R A s₁) ⊔ LinearMap.ker (map oN o₂ R A s₂) := by
  obtain ⟨ΦW, hΦW, hΦWo⟩ := exists_diffeomorph_opens_of_range hj hjinj hjo hW
  obtain ⟨Φ₁, hΦ₁, hΦ₁o⟩ := exists_diffeomorph_opens_of_range hT₁ hT₁inj hT₁o hU₁
  obtain ⟨Φ₂, hΦ₂, hΦ₂o⟩ := exists_diffeomorph_opens_of_range hT₂ hT₂inj hT₂o hU₂
  have hjW : map oN o R A j = (map (o.restrictOpens W) o R A (Subtype.val : W → M)).comp
      (map oN (o.restrictOpens W) R A ΦW) := by
    rw [← map_comp contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves W)
      ΦW.contMDiff ΦW.injective hΦWo]
    congr 1
    exact funext fun x => (hΦW x).symm
  let e := mapEquiv (R := R) (A := A) ΦW hΦWo
  have he : map oN (o.restrictOpens W) R A ΦW = e.toLinearMap := rfl
  refine ⟨?_, ?_⟩
  · rw [hjW, LinearMap.coe_comp]
    exact hsurj.comp e.surjective
  · rw [hjW, LinearMap.ker_comp, hker, he, Submodule.comap_equiv_eq_map_symm, Submodule.map_sup,
      ← Submodule.comap_equiv_eq_map_symm, ← Submodule.comap_equiv_eq_map_symm,
      ← LinearMap.ker_comp, ← LinearMap.ker_comp, ← he,
      ker_map_inclusion_comp hs₁ hs₁o hjinj h₁ hWU₁ ΦW hΦW hΦWo Φ₁ hΦ₁ hΦ₁o,
      ker_map_inclusion_comp hs₂ hs₂o hjinj h₂ hWU₂ ΦW hΦW hΦWo Φ₂ hΦ₂ hΦ₂o]

end SkeinModule

end Skein
