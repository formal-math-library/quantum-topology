import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSubdivisionLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeShrink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SmoothShift

/-!
# Cores and a link shifted smoothly onto subcomplexes

Thinned new solid tori of a surgery and thin tubes of a link in its exterior are disjoint, and
every charge holds for the thinned tori. So one homeomorphism homotopic to the identity, a
diffeomorphism outside any neighbourhood of the cores and the link, carries both onto full
subcomplexes of one subdivision of a triangulation.

## Main definitions

* `Canon.Link.coresLinkTubes`

## Main results

* `Canon.Link.IsSurgeryGluing.exists_coresLinkTubes`
* `Canon.exists_subdivision_smoothShift`
* `Canon.Link.HasCharge.exists_adaptedSetup`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff NNReal
open Canon.Link Canon.SolidTorusCore

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] (T : SmoothTriangulation 3 M)

/-- The cores of disjoint periodic tubes are carried onto full subcomplexes of a smooth
subdivision, no face of their union meeting two of them, by a homeomorphism homotopic to the
identity which shifts along profiles of Lipschitz sections. It fixes the points off the open
tubes, is a local diffeomorphism off the cores, and outside each neighbourhood of them agrees
with a map isotopic to the identity inside the tubes. -/
theorem exists_subdivision_smoothShift (hT : T.IsCellStructure) {ι : Type*} [Fintype ι]
    {σ : ι → ℝ × ℂ → M}
    (hσd : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ i) p)
    (hσp : ∀ i t z, σ i (t + 1, z) = σ i (t, z))
    (hσ : ∀ i j p q, σ i p = σ j q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) :
    ∃ (T' : SmoothTriangulation 3 M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (h : M ≃ₜ M)
      (Q : ι → Finset (Fin T'.numVertices)) (f : ι → C(ℝ, ℂ)) (c : ι → ℝ × ℝ → ℂ),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ i, IsSectionProfile (f i) (c i) ∧ Periodic (f i) 1 ∧ LipschitzWith 1 (f i) ∧
        ∀ t, ‖f i t‖ ≤ 1 / 4) ∧
      (∀ i t z, h (σ i (t, z)) = σ i (t, z + c i (‖z‖, t))) ∧
      (∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → h x = x) ∧
      (∀ x, (∀ i t, σ i (t, 0) ≠ x) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x) ∧
      (∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
        ∃ H : M → M, IsIsotopicToIdIn (𝓡 3) (⋃ i, σ i '' {q | ‖q.2‖ ≤ 1}) H ∧
          EqOn H h Nᶜ ∧ H '' N = h '' N ∧ (∀ i q, ∃ z, H (σ i q) = σ i (q.1, z)) ∧
          ∀ x, (∀ i q, ‖q.2‖ < 1 → σ i q ≠ x) → H x = x) ∧
      (∀ i, h '' range (fun t => σ i (t, 0)) = T'.simplex (Q i)) ∧
      T'.simplex (Finset.univ.biUnion Q) = (⋃ i, T'.simplex (Q i)) ∧
      ∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q → ∃ i, t ⊆ Q i := by
  obtain ⟨η, hη0, hη, hprofile⟩ := exists_sectionProfile
  -- the sections are found in the tubes scaled by `η`
  let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 η hη0.ne'))
  have he : ∀ q : ℝ × ℂ, e q = (q.1, η • q.2) := fun _ => rfl
  obtain ⟨T', X', p, h₀, Q, f₀, hbar, hp, -, hshift, hper, hlt, hlip, -, himage, hunion, hface⟩ :=
    exists_subdivision_sections T hT (σ := fun i q => σ i (e q))
      (fun i q => (e.toDiffeomorph.isLocalDiffeomorph q).comp (hg := hσd i (e q)))
      (fun i t z => by simp only [he, hσp]) fun i j a b _ _ hab => by
        obtain ⟨hij, h2, hk⟩ := hσ i j _ _ hab
        simp only [he] at h2 hk
        exact ⟨hij, smul_right_injective ℂ hη0.ne' h2, hk⟩
  let f : ι → C(ℝ, ℂ) := fun i => η • f₀ i
  have hf : ∀ i t, f i t = η • f₀ i t := fun i t => rfl
  have hfb : ∀ i t, ‖f i t‖ ≤ η := fun i t => by
    rw [hf, norm_smul, Real.norm_of_nonneg hη0.le]
    exact mul_le_of_le_one_right hη0.le (hlt i t).le
  have hfp : ∀ i, Periodic (f i) 1 := fun i t => by simp only [hf, hper]
  choose c hc using fun i => hprofile (f i) (f i).continuous (hfp i) (hfb i)
  obtain ⟨h, hhom, hform, hcore, hfix, hloc, hnear⟩ := exists_smoothShift hσd hσp hσ hc
  refine ⟨T', X', p, h, Q, f, c, hbar, hp, hhom, fun i => ⟨hc i, hfp i, ?_,
    fun t => (hfb i t).trans hη⟩, hform, hfix, hloc, hnear, fun i => ?_, hunion, hface⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hf, hf, dist_smul₀, Real.norm_of_nonneg hη0.le]
    exact (mul_le_of_le_one_left dist_nonneg (hη.trans (by norm_num))).trans
      ((hlip i).dist_le_mul x y)
  · rw [← himage i, ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    have h' := hshift i t 0 (by simp)
    simp only [he, smul_zero, discPush, norm_zero, sub_zero, one_smul, zero_add] at h'
    simp only [comp_apply, hcore, he, smul_zero, h', hf]

namespace Link

variable {L U : Link}

/-- The thinned new solid tori of a surgery together with tubes of a link in its exterior. -/
def coresLinkTubes (δ : Fin L.numComponents → ℝ) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M)
    (τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) :
    Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℂ → M :=
  Sum.elim (fun i q => σ i (q.1, squeeze (δ i) q.2)) fun j q => ψ (toSphereThree (τU j q))

variable {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [CWComplex (univ : Set M)] [CompactSpace M] [T2Space M] in
/-- Thinned new solid tori and tubes in the exterior are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_coresLinkTubes {δ : Fin L.numComponents → ℝ}
    {τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (g : L.IsSurgeryGluing o τ' ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hτU : U.IsOpenTubeFamily τU) (hoff : ∀ j q, toSphereThree (τU j q) ∉ L.sphereImage)
    (a : Fin L.numComponents ⊕ Fin U.numComponents) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (coresLinkTubes δ ψ σ τU a) p := by
  rcases a with i | j
  · exact g.solid_localDiffeomorph i p
  · exact ((hτU.isLocalDiffeomorphAt j p).comp
      (hg := CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).comp
      (hg := g.exterior_localDiffeomorph _ (hoff j p))

omit [CWComplex (univ : Set M)] [CompactSpace M] [T2Space M] in
/-- Thinned new solid tori and tubes in the exterior are periodic. -/
theorem coresLinkTubes_periodic {δ : Fin L.numComponents → ℝ}
    {τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (g : L.IsSurgeryGluing o τ' ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    (hτU : U.IsOpenTubeFamily τU) (a : Fin L.numComponents ⊕ Fin U.numComponents) (t : ℝ)
    (z : ℂ) : coresLinkTubes δ ψ σ τU a (t + 1, z) = coresLinkTubes δ ψ σ τU a (t, z) := by
  rcases a with i | j
  exacts [g.solid_periodic i t z, congrArg (fun x => ψ (toSphereThree x)) (hτU.periodic j t z)]

omit [CWComplex (univ : Set M)] [CompactSpace M] in
/-- A link off the link of a surgery has tubes which, with thinned new solid tori of the surgery,
form disjoint periodic tubes. -/
theorem IsSurgeryGluing.exists_coresLinkTubes (g : L.IsSurgeryGluing o τ ψ σ) (U : Link)
    (hUL : Disjoint U.image L.image) :
    ∃ (δ : Fin L.numComponents → ℝ)
      (τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < δ i) ∧ (∀ i, δ i ≤ 1) ∧ U.IsOpenTubeFamily τU ∧
      (∀ j q, toSphereThree (τU j q) ∉ L.sphereImage) ∧
      (∀ a p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (coresLinkTubes δ ψ σ τU a) p) ∧
      (∀ a t z, coresLinkTubes δ ψ σ τU a (t + 1, z) = coresLinkTubes δ ψ σ τU a (t, z)) ∧
      ∀ a b p q, coresLinkTubes δ ψ σ τU a p = coresLinkTubes δ ψ σ τU b q →
        a = b ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  classical
  obtain ⟨τ₀, hτ₀, hτ₀L⟩ := U.exists_isOpenTubeFamily_notMem L.isCompact_image.isClosed hUL
  have hτU := hτ₀.shrink fun _ => one_pos
  set τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun j q => τ₀ j (q.1, squeeze 1 q.2)
  have hoff : ∀ j q, toSphereThree (τ₀ j q) ∉ L.sphereImage := by
    rintro j q ⟨x, hx, e⟩
    exact hτ₀L j q (toSphereThree_injective e ▸ hx)
  have hσd : ∀ j q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q => ψ (toSphereThree (τ₀ j q))) q := fun j q =>
    ((hτ₀.isLocalDiffeomorphAt j q).comp
      (hg := CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).comp
      (hg := g.exterior_localDiffeomorph _ (hoff j q))
  -- the union of the closed tubes of the link
  let K : Set M := ⋃ j, (fun q => ψ (toSphereThree (τ₀ j q))) '' {q : ℝ × ℂ | ‖q.2‖ ≤ 1}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j =>
    (isCompact_image_closedDisc (σ := fun q => ψ (toSphereThree (τ₀ j q)))
      (continuous_iff_continuousAt.2 fun q => (hσd j q).contMDiffAt.continuousAt)
      fun t z => by simp only [hτ₀.periodic]).isClosed
  choose δ hδ hδK using fun i => exists_radius_notMem (f := σ i)
    (continuous_iff_continuousAt.2 fun q =>
      (g.solid_localDiffeomorph i q).contMDiffAt.continuousAt) (g.solid_periodic i) hK
    fun t ht => by
      obtain ⟨j, q, -, e⟩ := mem_iUnion.1 ht
      exact g.core_notMem i t ⟨_, hoff j q, e⟩
  have hδ' : ∀ i, 0 < min (δ i) 1 := fun i => lt_min (hδ i) one_pos
  have hmiss : ∀ i j (p q : ℝ × ℂ),
      σ i (p.1, squeeze (min (δ i) 1) p.2) ≠ ψ (toSphereThree (τU j q)) := fun i j p q e =>
    hδK i _ _ ((norm_squeeze_lt (hδ' i) p.2).trans_le (min_le_left _ _))
      (mem_iUnion.2 ⟨j, _, (norm_squeeze_lt one_pos q.2).le, e.symm⟩)
  have g' := g.shrink hδ'
  refine ⟨fun i => min (δ i) 1, τU, hδ', fun i => min_le_right _ _, hτU, fun j q => hoff j _,
    isLocalDiffeomorphAt_coresLinkTubes g' hτU (fun j q => hoff j _),
    coresLinkTubes_periodic g' hτU, ?_⟩
  rintro (i | i) (j | j) p q e
  · obtain ⟨rfl, hpq⟩ := g'.solid_eq_imp e
    exact ⟨rfl, hpq⟩
  · exact (hmiss i j p q e).elim
  · exact (hmiss j i q p e.symm).elim
  · obtain ⟨rfl, hz, hk⟩ := hτU.eq_imp i j p q
      (toSphereThree_injective (g.exterior_injective (hoff i _) (hoff j _) e))
    exact ⟨rfl, hz.symm, hk⟩

/-- A charge holds for thinned new solid tori; their cores and a link off the surgery link are
carried onto full subcomplexes of one subdivision by a homeomorphism homotopic to the identity
that shifts along profiles and agrees outside each neighbourhood of both with a map isotopic to
the identity. The complement of the two links maps onto that of the subcomplexes. -/
theorem HasCharge.exists_adaptedSetup [ConnectedSpace M] {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} (hT : T.IsCellStructure) (hk : L.HasCharge o τ ψ σ u k)
    (U : Link) (hUL : Disjoint U.image L.image) :
    ∃ (δ : Fin L.numComponents → ℝ)
      (τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (T' : SmoothTriangulation 3 M) (X' : CellularSubdivision M)
      (p : Fin T'.numVertices → Fin T.numVertices → ℝ) (h : M ≃ₜ M)
      (Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T'.numVertices))
      (f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ))
      (c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ),
      (∀ i, 0 < δ i) ∧ (∀ i, δ i ≤ 1) ∧ U.IsOpenTubeFamily τU ∧
      (∀ j q, toSphereThree (τU j q) ∉ L.sphereImage) ∧
      L.HasCharge o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
        (fun i q => σ i (q.1, squeeze (δ i) q.2)) u k ∧
      (∀ a b x y, coresLinkTubes δ ψ σ τU a x = coresLinkTubes δ ψ σ τU b y →
        a = b ∧ y.2 = x.2 ∧ ∃ m : ℤ, y.1 = x.1 + m) ∧
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
          T'.homeo x = T.homeo y) ∧
      (h : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      (∀ a, IsSectionProfile (f a) (c a) ∧ Periodic (f a) 1 ∧ LipschitzWith 1 (f a) ∧
        ∀ t, ‖f a t‖ ≤ 1 / 4) ∧
      (∀ a t z, h (coresLinkTubes δ ψ σ τU a (t, z)) =
        coresLinkTubes δ ψ σ τU a (t, z + c a (‖z‖, t))) ∧
      (∀ x, (∀ a q, ‖q.2‖ < 1 → coresLinkTubes δ ψ σ τU a q ≠ x) → h x = x) ∧
      (∀ x, (∀ a t, coresLinkTubes δ ψ σ τU a (t, 0) ≠ x) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x) ∧
      (∀ N : Set M, IsOpen N → (∀ a t, coresLinkTubes δ ψ σ τU a (t, 0) ∈ N) →
        ∃ H : M → M,
          IsIsotopicToIdIn (𝓡 3) (⋃ a, coresLinkTubes δ ψ σ τU a '' {q | ‖q.2‖ ≤ 1}) H ∧
          EqOn H h Nᶜ ∧ H '' N = h '' N ∧
          (∀ a q, ∃ z, H (coresLinkTubes δ ψ σ τU a q) = coresLinkTubes δ ψ σ τU a (q.1, z)) ∧
          ∀ x, (∀ a q, ‖q.2‖ < 1 → coresLinkTubes δ ψ σ τU a q ≠ x) → H x = x) ∧
      (∀ i, h '' range (fun t => σ i (t, 0)) = T'.simplex (Q (Sum.inl i))) ∧
      (∀ j, h '' range (fun t => ψ (toSphereThree (U.curve j t))) =
        T'.simplex (Q (Sum.inr j))) ∧
      T'.simplex (Finset.univ.biUnion Q) = (⋃ a, T'.simplex (Q a)) ∧
      (∀ t ∈ T'.complex.faces, t ⊆ Finset.univ.biUnion Q → ∃ a, t ⊆ Q a) ∧
      ∃ e : ↥((L.sphereImage ∪ U.sphereImage)ᶜ : Set SphereThree) ≃ₜ
          ↥((T'.simplex (Finset.univ.biUnion Q))ᶜ : Set M),
        ∀ q, (e q : M) = h (ψ q) := by
  classical
  have g : L.IsSurgeryGluing o τ ψ σ := hk.1
  obtain ⟨δ, τU, hδ, hδ₁, hτU, hoff, hd, hper, hinj⟩ := g.exists_coresLinkTubes U hUL
  obtain ⟨T', X', p, h, Q, f, c, hbar, hp, hhom, hprof, hform, hfix, hloc, hnear, himage, hunion,
    hface⟩ := exists_subdivision_smoothShift T hT hd hper hinj
  have hcore : ∀ i, h '' range (fun t => σ i (t, 0)) = T'.simplex (Q (Sum.inl i)) := fun i => by
    rw [← himage (Sum.inl i)]
    simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero]
  have hlink : ∀ j, h '' range (fun t => ψ (toSphereThree (U.curve j t))) =
      T'.simplex (Q (Sum.inr j)) := fun j => by
    rw [← himage (Sum.inr j)]
    simp only [coresLinkTubes, Sum.elim_inr, hτU.core]
  refine ⟨δ, τU, T', X', p, h, Q, f, c, hδ, hδ₁, hτU, hoff, hk.shrink hδ hδ₁, hinj, hbar, hp,
    hhom, hprof, hform, hfix, hloc, hnear, hcore, hlink, hunion, hface, ?_⟩
  -- off the cores and the link is the image of the complement
  obtain ⟨-, -, -, hm, hE⟩ := g.exists_coresHomeomorph
  have hUL' : U.sphereImage ⊆ L.sphereImageᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact disjoint_left.1 hUL hx (toSphereThree_injective e ▸ hy)
  have himψ : ψ '' (L.sphereImage ∪ U.sphereImage)ᶜ =
      ((⋃ i, range fun t => σ i (t, 0)) ∪ ψ '' U.sphereImage)ᶜ := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩ (hc | ⟨q', hq', e⟩)
      · obtain ⟨i, t, e⟩ := mem_iUnion.1 hc
        exact g.core_notMem i t ⟨q, fun h => hq (Or.inl h), e.symm⟩
      · exact hq (Or.inr (g.exterior_injective (hUL' hq') (fun h => hq (Or.inl h)) e ▸ hq'))
    · intro hx
      obtain ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩ := g.cover x
      · exact ⟨q, fun h => h.elim hq fun hU => hx (Or.inr ⟨q, hU, rfl⟩), rfl⟩
      · exact (hx (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))).elim
  have himU : ψ '' U.sphereImage = ⋃ j, range fun t => ψ (toSphereThree (U.curve j t)) := by
    simp only [Link.sphereImage, Link.image, image_iUnion, ← range_comp, Function.comp_def]
  let E : ↥((L.sphereImage ∪ U.sphereImage)ᶜ : Set SphereThree) → M := fun q => h (ψ q)
  have hEe : IsEmbedding E :=
    h.isEmbedding.comp ((IsEmbedding.subtypeVal.comp hE.homeomorph.isEmbedding).comp
      (IsEmbedding.inclusion (compl_subset_compl.2 subset_union_left)))
  have hEr : range E = (T'.simplex (Finset.univ.biUnion Q))ᶜ := by
    rw [show E = h ∘ ψ ∘ Subtype.val from rfl, range_comp, range_comp, Subtype.range_coe, himψ,
      image_compl_eq h.bijective, hunion, himU, image_union, image_iUnion, image_iUnion,
      iUnion_sum]
    simp only [hcore, hlink]
  exact ⟨hEe.toHomeomorph.trans (Homeomorph.setCongr hEr), fun q => rfl⟩

end Link

end Canon

end
