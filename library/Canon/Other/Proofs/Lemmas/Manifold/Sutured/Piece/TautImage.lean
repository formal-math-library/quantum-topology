import Canon.Other.Proofs.Lemmas.Analysis.StarShrink
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.SwapChain
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Tautness under diffeomorphisms

Tautness of a piece only depends on its side and on the signs on its edge, and moves along a
diffeomorphism of a neighbourhood of the side.

## Main results

* `Canon.Sutured.Piece.IsTaut.image`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

omit [T2Space N] [T2Space M] in
/-- An injective immersion of an open set is a smooth chart of it. -/
private theorem exists_chart [Nonempty N] {ι : N → M} {U : Set N} (hU : IsOpen U)
    (he : IsOpenEmbedding (U.domRestrict ι)) (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι U)
    (hd : ∀ y ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) ι y)) :
    ∃ Ψ : OpenPartialHomeomorph N M, Ψ.source = U ∧ EqOn Ψ ι U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target := by
  have hinj : InjOn ι U := injOn_iff_injective.2 he.injective
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv ι U)
    hs.continuousOn he.isOpenMap hU, rfl, fun _ _ => rfl, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ((contMDiffAt_invFunOn_of_immersion rfl hU hinj hs hx (hd x hx).1
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint).1).contMDiffWithinAt

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Composed with a chart a function stays regular. -/
private theorem mfderiv_comp_ne_zero (Ψ : OpenPartialHomeomorph N M)
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target) {g : M → ℝ} {x : N} (hx : x ∈ Ψ.source)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (Ψ x))
    (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (Ψ x) ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ Ψ) x ≠ 0 := fun hz => h0 <| by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ Ψ) (Ψ.symm (Ψ x)) := by
    rw [Ψ.left_inv hx]
    exact hg.comp x ((hΨ.contMDiffAt (Ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ.symm (Ψ x) :=
    (hΨ'.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hx))).mdifferentiableAt (by simp)
  have hev : g =ᶠ[𝓝 (Ψ x)] (g ∘ Ψ) ∘ Ψ.symm := by
    filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source hx)] with z hz
    simp [Ψ.right_inv hz]
  rw [hev.mfderiv_eq, mfderiv_comp _ h1 h2, Ψ.left_inv hx, hz]
  exact ContinuousLinearMap.zero_comp _

variable {P : Piece N} {Q : Piece M}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Spheres bound balls in the image of an open set by a chart when they do in the set. -/
private theorem spheresBoundBalls_image {O : Set N} (hO : Chartwise.SpheresBoundBalls O)
    (Ψ : OpenPartialHomeomorph N M) (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source)
    (hΨ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target) (hsub : O ⊆ Ψ.source) :
    Chartwise.SpheresBoundBalls (Ψ '' O) := by
  intro V f hV hf hreg hZ ⟨ψ⟩
  set S := {y | y ∈ V ∧ f y = 0}
  set U := Ψ.source ∩ Ψ ⁻¹' V
  set S' := {x | x ∈ U ∧ (f ∘ Ψ) x = 0}
  have hU : IsOpen U := Ψ.isOpen_inter_preimage hV
  have hSt : S ⊆ Ψ.target := fun y hy =>
    (image_mono hsub).trans Ψ.image_source_eq_target.subset (hZ hy)
  have himg : Ψ '' S' = S := by
    ext y
    refine ⟨?_, fun hy => ⟨Ψ.symm y, ⟨⟨Ψ.map_target (hSt hy), ?_⟩, ?_⟩, Ψ.right_inv (hSt hy)⟩⟩
    · rintro ⟨x, ⟨⟨-, hxV⟩, hx0⟩, rfl⟩
      exact ⟨hxV, hx0⟩
    · show Ψ (Ψ.symm y) ∈ V
      rw [Ψ.right_inv (hSt hy)]
      exact hy.1
    · show f (Ψ (Ψ.symm y)) = 0
      rw [Ψ.right_inv (hSt hy)]
      exact hy.2
  have hS' : S' ⊆ Ψ.source := fun x hx => hx.1.1
  obtain ⟨Φ, hΦ, hΦ', hΦt, hΦS, hΦB⟩ := hO U (f ∘ Ψ) hU
    (hf.comp (hΨ.mono inter_subset_left) fun x hx => hx.2)
    (fun x hx hx0 => mfderiv_comp_ne_zero Ψ hΨ hΨ' hx.1
      ((hf.contMDiffAt (hV.mem_nhds hx.2)).mdifferentiableAt (by simp)) (hreg _ hx.2 hx0))
    (fun x hx => by
      obtain ⟨z, hz, hzx⟩ := hZ (himg.subset ⟨x, hx, rfl⟩)
      exact Ψ.injOn (hsub hz) (hS' hx) hzx ▸ hz)
    ⟨(((Ψ.homeomorphOfImageSubsetSource hS' himg).trans ψ))⟩
  -- shrink the chart of the ball into the source
  set W : Set E3 := Φ.target ∩ Φ.symm ⁻¹' Ψ.source
  have hW : IsOpen W := Φ.isOpen_inter_preimage_symm Ψ.open_source
  have hKW : closedBall (0 : E3) 1 ⊆ W := fun v hv =>
    ⟨hΦt ▸ mem_univ v, hsub (hΦB (mem_image_of_mem _ hv))⟩
  obtain ⟨χ, hχ, hχi, hχW, hχ1, hχd⟩ := exists_starShrink (isCompact_closedBall 0 1)
    ((convex_closedBall (0 : E3) 1).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) hW hKW
  have hχb : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) χ v) := fun v => by
    obtain ⟨L, hL, hdet⟩ := hχd v
    rw [mfderiv_eq_fderiv, hL.fderiv]
    exact (L.toLinearMap.equivOfDetNeZero hdet.ne').bijective
  let T := (hχi.injOn (s := univ)).toPartialEquiv χ univ
  let Θ : OpenPartialHomeomorph E3 E3 := OpenPartialHomeomorph.ofContinuousOpenRestrict T
    hχ.continuous.continuousOn
    ((isOpenMap_iff_nhds_le.2 fun v => by
      obtain ⟨L, hL, hdet⟩ := hχd v
      exact (hχ.contDiffAt.hasStrictFDerivAt' hL (by simp)).map_nhds_eq_of_equiv
        (f' := (L.toLinearMap.equivOfDetNeZero hdet.ne').toContinuousLinearEquiv) |>.ge).domRestrict
      isOpen_univ) isOpen_univ
  have hΘt : ∀ w ∈ Θ.target, w ∈ W := by
    rintro _ ⟨v, -, rfl⟩
    exact hχW v
  have hΘs : ∀ v, Θ v = χ v := fun _ => rfl
  have hΘ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Θ.symm Θ.target := by
    rintro _ ⟨v, -, rfl⟩
    exact ((contMDiffAt_invFunOn_of_immersion rfl isOpen_univ (hχi.injOn (s := univ))
      hχ.contMDiff.contMDiffOn (mem_univ v) (hχb v).1
      BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint).1).contMDiffWithinAt
  let C := ((Θ.trans Φ.symm).trans Ψ).symm
  have hC : ∀ v, C.symm v = Ψ (Φ.symm (χ v)) := fun _ => rfl
  have hCK : ∀ v ∈ closedBall (0 : E3) 1, C.symm v = Ψ (Φ.symm v) := fun v hv => by
    rw [hC, hχ1 v hv]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContMDiffOn.congr (f := Θ.symm ∘ Φ ∘ Ψ.symm) (hΘ'.comp ?_ fun y hy => hy.2.2)
      fun _ _ => rfl
    exact hΦ.comp (hΨ'.mono inter_subset_left) fun y hy => hy.2.1
  · refine ((hΨ.comp ((hΦ'.comp hχ.contMDiff.contMDiffOn fun v _ => (hχW v).1))
      fun v hv => (hχW v).2)).mono (subset_univ _)
  · refine eq_univ_of_forall fun v => ⟨⟨mem_univ v, (hχW v).1⟩, (hχW v).2⟩
  · rw [← himg, show S' = Φ.symm '' sphere 0 1 from hΦS, image_image]
    exact image_congr fun v hv => (hCK v (sphere_subset_closedBall hv)).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [hCK v hv]
    exact mem_image_of_mem Ψ (hΦB (mem_image_of_mem _ hv))

omit [T2Space N] in
/-- Heights with the same regular zeros are transversal to the same functions. -/
private theorem surjective_prod_of_zeros {h k g : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {U : Set N} (hU : IsOpen U) (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ k U)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N} (hxU : x ∈ U) (hx : h x = 0)
    (hz : ∀ y ∈ U, h y = 0 → k y = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, g y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x) := by
  set e := chartAt E3 x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hk' := hk.contMDiffAt (hU.mem_nhds hxU)
  rw [surjective_mfderiv_iff x hxe ((hk'.prodMk_space (hg x)).mdifferentiableAt (by simp))] at hs
  rw [surjective_mfderiv_iff x hxe ((hh.prodMk_space hg x).mdifferentiableAt (by simp))]
  have hd : ∀ {f : N → ℝ}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x →
      HasStrictFDerivAt (f ∘ e.symm) (fderiv ℝ (f ∘ e.symm) (e x)) (e x) := fun {f} hf => by
    refine (ContDiffAt.hasStrictFDerivAt (n := ∞) ?_ (by simp))
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm (e x) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))
    exact (hf.comp_of_eq hs (e.left_inv hxe)).contDiffAt
  set A := fderiv ℝ (h ∘ e.symm) (e x)
  set B := fderiv ℝ (k ∘ e.symm) (e x)
  set G := fderiv ℝ (g ∘ e.symm) (e x)
  have hex : IsLocalExtrOn (k ∘ e.symm) {z | (h ∘ e.symm) z = (h ∘ e.symm) (e x)} (e x) := by
    refine .inl ?_
    have hU' : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ U :=
      (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
        (by rw [e.left_inv hxe]; exact hU.mem_nhds hxU)
    filter_upwards [nhdsWithin_le_nhds hU', self_mem_nhdsWithin] with z hzU (hz0 : _ = _)
    rw [comp_apply, comp_apply, e.left_inv hxe, hx] at hz0
    simp [hz _ hzU hz0, hz _ hxU hx, e.left_inv hxe]
  obtain ⟨a, b, hab, hab'⟩ := hex.exists_multipliers_of_hasStrictFDerivAt_1d (hd (hh x)) (hd hk')
  have hlin : ∀ v, a * A v + b * B v = 0 := fun v => by
    have := DFunLike.congr_fun hab' v
    simpa using this
  have hprod : ∀ {p q : N → ℝ}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ p x →
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ q x → fderiv ℝ ((fun y => (p y, q y)) ∘ e.symm) (e x) =
        (fderiv ℝ (p ∘ e.symm) (e x)).prod (fderiv ℝ (q ∘ e.symm) (e x)) := fun hp hq =>
    ((hd hp).hasFDerivAt.prodMk (hd hq).hasFDerivAt).fderiv
  rw [hprod hk' (hg x)] at hs
  rw [hprod (hh x) (hg x)]
  -- the differential of `h` is a multiple of that of `k`, not zero
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hs (1, 0)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hv
    change B v = 1 ∧ _ at hv
    exact hab (by simpa [hv.1] using hlin v)
  have hb : b ≠ 0 := by
    rintro rfl
    refine hreg (ContinuousLinearMap.ext fun v => ?_)
    rw [Chartwise.mfderiv_eq_fderiv_chartAt ((hh x).mdifferentiableAt (by simp)) v]
    exact (mul_eq_zero.1 (by simpa using hlin v)).resolve_left ha
  rintro ⟨u, v⟩
  obtain ⟨p, hp⟩ := hs (-(a / b) * u, v)
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
  refine ⟨p, Prod.ext ?_ hp.2⟩
  have h1 := hlin p
  rw [hp.1] at h1
  field_simp at h1
  show A p = u
  exact mul_left_cancel₀ ha (by linarith)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A bijection of compact parts preserves the Euler characteristic. -/
private theorem eulerCharacteristic_eq_of_bijOn {S : Set N} {T : Set M} {ρ : N → M}
    (hS : IsCompact S) (hρ : ContinuousOn ρ S) (hb : BijOn ρ S T) :
    eulerCharacteristic S = eulerCharacteristic T := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let e : S ≃ₜ T := Continuous.homeoOfEquivCompactToT2 (f := hb.equiv ρ)
    ((hρ.domRestrict.subtype_mk fun y => hb.mapsTo y.2) : Continuous _)
  exact eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv

variable [SigmaCompactSpace N]

/-- Tautness moves along a diffeomorphism of a neighbourhood that keeps the signs. -/
theorem IsTaut.image {ι : N → M} (hP : P.IsTaut) {U : Set N} (hU : IsOpen U) (hsub : P.side ⊆ U)
    (he : IsOpenEmbedding (U.domRestrict ι)) (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι U)
    (hd : ∀ y ∈ U, Bijective (mfderiv (𝓡 3) (𝓡 3) ι y)) (hside : Q.side = ι '' P.side)
    (hsign : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < Q.sign (ι x)) ∧
      (P.sign x = 0 ↔ Q.sign (ι x) = 0)) : Q.IsTaut := by
  have : Nonempty N := P.isConnected.nonempty.to_type
  obtain ⟨Ψ, hΨs, hΨι, hΨ, hΨ'⟩ := exists_chart hU he hs hd
  have hside' : Q.side = Ψ '' P.side :=
    hside.trans (image_congr fun x hx => (hΨι (hsub hx)).symm)
  have hsrc : P.side ⊆ Ψ.source := hΨs ▸ hsub
  -- points of the interior and of the edge correspond
  have hint : Ψ '' {x | 0 < P.height x} = {y | 0 < Q.height y} := by
    rw [← P.isCompactSide.interior_eq, ← Q.isCompactSide.interior_eq]
    refine Eq.trans ?_ (congrArg interior hside'.symm)
    refine Subset.antisymm (interior_maximal (image_mono interior_subset)
      (Ψ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hsrc))) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    exact ⟨x, mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem (Ψ.open_source.mem_nhds
      (hsrc hx)) ((Ψ.continuousAt (hsrc hx)).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hy)))
      fun z ⟨hz, w, hw, hwz⟩ => Ψ.injOn (hsrc hw) hz hwz ▸ hw), rfl⟩
  have hedge : ∀ x ∈ P.side, Q.height (Ψ x) = 0 ↔ P.height x = 0 := fun x hx => by
    have hQ : (0 : ℝ) ≤ Q.height (Ψ x) := hside'.ge (mem_image_of_mem Ψ hx)
    have hP' : (0 : ℝ) ≤ P.height x := hx
    constructor <;> intro h0
    · by_contra hne
      exact (hint.le (mem_image_of_mem Ψ (lt_of_le_of_ne hP' (Ne.symm hne)))).ne' h0
    · by_contra hne
      obtain ⟨z, hz, hzx⟩ := hint.ge (lt_of_le_of_ne hQ (Ne.symm hne))
      rw [Ψ.injOn
        (hsrc (show z ∈ P.side from (le_of_lt hz : (0 : ℝ) ≤ P.height z))) (hsrc hx) hzx] at hz
      exact hz.ne' h0
  have hbij : ∀ {p : N → Prop} {q : M → Prop}, (∀ x ∈ P.side, p x ↔ q (Ψ x)) →
      BijOn Ψ {x | x ∈ P.side ∧ p x} {y | y ∈ Q.side ∧ q y} := fun {p q} hpq => by
    refine ⟨fun x hx => ⟨hside'.ge (mem_image_of_mem Ψ hx.1), (hpq x hx.1).1 hx.2⟩,
      Ψ.injOn.mono fun x hx => hsrc hx.1, ?_⟩
    rintro y ⟨hy, hqy⟩
    obtain ⟨x, hx, rfl⟩ := hside'.le hy
    exact ⟨x, ⟨hx, (hpq x hx).2 hqy⟩, rfl⟩
  have hsgn : ∀ x ∈ P.edge, (0 < Q.sign (Ψ x) ↔ 0 < P.sign x) ∧
      (Q.sign (Ψ x) = 0 ↔ P.sign x = 0) := fun x hx => by
    rw [hΨι (hsub (show (0 : ℝ) ≤ P.height x from hx.ge))]
    exact ⟨(hsign x hx).1.symm, (hsign x hx).2.symm⟩
  have hcont : ContinuousOn Ψ P.side := Ψ.continuousOn.mono hsrc
  have key : ∀ (r : ℝ → Prop), (∀ a b : ℝ, (0 < a ↔ 0 < b) → (a = 0 ↔ b = 0) → (r a ↔ r b)) →
      IsCompact {x | P.height x = 0 ∧ r (P.sign x)} →
      eulerCharacteristic ↥{x | P.height x = 0 ∧ r (P.sign x)} =
        eulerCharacteristic ↥{y | Q.height y = 0 ∧ r (Q.sign y)} := fun r hr hc => by
    refine eulerCharacteristic_eq_of_bijOn (ρ := Ψ) hc
      (hcont.mono fun x hx => show (0 : ℝ) ≤ P.height x from hx.1.ge) ?_
    have h := hbij (p := fun x => P.height x = 0 ∧ r (P.sign x))
      (q := fun y => Q.height y = 0 ∧ r (Q.sign y)) fun x hx => by
        rw [hedge x hx]
        exact and_congr_right fun h0 => (hr _ _ (hsgn x h0).1 (hsgn x h0).2).symm
    convert h using 1
    · exact Set.ext fun x => ⟨fun h => ⟨h.1.ge, h⟩, fun h => h.2⟩
    · exact Set.ext fun y => ⟨fun h => ⟨h.1.ge, h⟩, fun h => h.2⟩
  have hplus := key (0 ≤ ·) (fun a b h1 h2 => by
    simp only [le_iff_lt_or_eq, @eq_comm _ (0 : ℝ), h1, h2]) P.isCompact_rPlus
  have hminus := key (· ≤ 0) (fun a b h1 _ => by simp only [← not_lt, h1]) P.isCompact_rMinus
  refine ⟨hint ▸ spheresBoundBalls_image hP.spheresBoundBalls Ψ hΨ hΨ'
    (fun x hx => hsrc (show (0 : ℝ) ≤ P.height x from le_of_lt hx)),
    hplus.symm.trans (hP.balanced.trans hminus), fun g hg => ?_⟩
  -- a competitor pulled back
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨O, hO, hPO, hOU, -⟩ :=
    exists_open_between_and_isCompact_closure P.isCompact_side Ψ.open_source hsrc
  obtain ⟨V, hV, hPV, hVO, -⟩ :=
    exists_open_between_and_isCompact_closure P.isCompact_side hO hPO
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl isClosed_closure
    (disjoint_left.2 fun x hx hxV => hx (hVO hxV))
  have hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => ρ x * g (Ψ x) := by
    refine contMDiff_of_contMDiffOn_union_of_isOpen (s := Ψ.source) (t := (closure O)ᶜ) ?_ ?_
      (eq_univ_of_forall fun x => ?_) Ψ.open_source isClosed_closure.isOpen_compl
    · exact ρ.contMDiff.contMDiffOn.mul (hg.contMDiff.comp_contMDiffOn hΨ)
    · exact contMDiffOn_const.congr fun x hx => by
        rw [hρ0 fun h => hx (subset_closure h), Pi.zero_apply, zero_mul]
    · exact (em (x ∈ closure O)).imp (fun h => hOU h) id
  set g' := fun x => ρ x * g (Ψ x)
  have hev : ∀ x ∈ P.side, g' =ᶠ[𝓝 x] g ∘ Ψ := fun x hx => by
    filter_upwards [hV.mem_nhds (hPV hx)] with y hy using by
      simp [g', hρ1 (subset_closure hy)]
  have hval : ∀ x ∈ P.side, g' x = g (Ψ x) := fun x hx => (hev x hx).eq_of_nhds
  have hcomp : P.IsCompetitor g' := by
    refine ⟨hg', fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ⟨fun E => ?_⟩⟩
    · rw [(hev x hx).mfderiv_eq]
      exact mfderiv_comp_ne_zero Ψ hΨ hΨ' (hsrc hx) ((hg.contMDiff _).mdifferentiableAt (by simp))
        (hg.regular _ (hside'.ge (mem_image_of_mem Ψ hx)) (by rw [← hval x hx, h0]))
    · have hxs : x ∈ P.side := show (0 : ℝ) ≤ P.height x from hx.ge
      have hQ0 : Q.height (Ψ x) = 0 := (hedge x hxs).2 hx
      have hgz : g (Ψ x) = 0 := by rw [← hval x hxs, h0]
      refine surjective_prod_of_zeros P.isCompactSide.contMDiff Ψ.open_source
        (Q.isCompactSide.contMDiff.comp_contMDiffOn hΨ) hg' (hsrc hxs) hx
        (fun y hy hy0 => (hedge y (show (0 : ℝ) ≤ P.height y from hy0.ge)).2 hy0)
        (P.isCompactSide.regular x hx) ?_
      -- the pair pulled back
      have hΦd : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ x :=
        (hΨ.contMDiffAt (Ψ.open_source.mem_nhds (hsrc hxs))).mdifferentiableAt (by simp)
      have hbj : Surjective (mfderiv (𝓡 3) (𝓡 3) Ψ x) := by
        have hev : ι =ᶠ[𝓝 x] Ψ := by
          filter_upwards [hU.mem_nhds (hsub hxs)] with y hy using (hΨι hy).symm
        rw [← hev.mfderiv_eq]
        exact (hd x (hsub hxs)).2
      rw [Filter.EventuallyEq.mfderiv_eq (show (fun y => ((Q.height ∘ Ψ) y, g' y)) =ᶠ[𝓝 x]
          fun y => ((Q.height ∘ Ψ) y, (g ∘ Ψ) y) from (hev x hxs).mono fun y hy => by simp [hy]),
        show (fun y => ((Q.height ∘ Ψ) y, (g ∘ Ψ) y)) = (fun y => (Q.height y, g y)) ∘ Ψ
        from rfl, mfderiv_comp x
          ((Q.isCompactSide.contMDiff.prodMk_space hg.contMDiff).mdifferentiableAt (by simp)) hΦd]
      exact (hg.transverse _ hQ0 hgz).comp hbj
    · rw [hval x (show (0 : ℝ) ≤ P.height x from hx.ge),
        hg.zero_iff _ ((hedge x hx.ge).2 hx), (hsgn x hx).2]
    · rw [hval x (show (0 : ℝ) ≤ P.height x from hx.ge),
        hg.pos_iff _ ((hedge x hx.ge).2 hx), (hsgn x hx).1]
    · have hb := hbij (p := fun y => g' y = 0) (q := fun y => g y = 0) fun y hy => by rw [hval y hy]
      obtain ⟨E'⟩ := Chartwise.nonempty_homeomorph_connectedComponentIn
        (S := {y | y ∈ P.side ∧ g' y = 0})
        (P.isCompact_side.inter_right (isClosed_eq hg'.continuous continuous_const))
        (hcont.mono fun y hy => hy.1) hb hx
      exact (hg.not_sphere (Ψ x) (hb.mapsTo hx)).false (E'.symm.trans E)
  have hχ : eulerCharacteristic ↥(P.side ∩ g' ⁻¹' {0}) =
      eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) :=
    eulerCharacteristic_eq_of_bijOn
      (P.isCompact_side.inter_right (isClosed_eq hg'.continuous continuous_const))
      (hcont.mono inter_subset_left)
      (hbij (p := fun y => g' y = 0) (q := fun y => g y = 0) fun y hy => by rw [hval y hy])
  exact hχ ▸ (hP.chi_le g' hcomp).trans hplus.le

end Canon.Sutured.Piece

end
