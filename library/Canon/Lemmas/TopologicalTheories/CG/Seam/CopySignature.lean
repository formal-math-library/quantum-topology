/-
The weighted signatures over one copy in a manifold containing the cover openly.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.PieceSignature

/-!
# The weighted signatures over one copy in a branched cover

`Knot.CassonGordon.signatureOn_copy` needs a covering of a closed manifold.  The same holds when
the covering is of an open manifold, such as the complement of a branch set, and lies openly and
equivariantly in a closed manifold, as only the cover over the compact copy is used.

## Main results

* `FarTopology.CG.signatureOn_copy_of_isOpenEmbedding`.
-/

open scoped Manifold ContDiff unitInterval ComplexConjugate
open Set Function Topology QuadraticMap AlgebraicTopology SingularSimplex
open Knot.CassonGordon
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

variable {W N X E₀ V Y : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace E₀] [T2Space E₀] [TopologicalSpace V] [T2Space V] [CompactSpace V]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {r : ℕ}

/-- **The weighted signatures over one copy, the cover openly embedded.**  The cover `E` of the
open manifold `X` containing the copy sits openly in a closed manifold `Y`, and `X` in a closed
one, for example a branched cover over the manifold of which `X` is the complement of the branch
set. -/
theorem signatureOn_copy_of_isOpenEmbedding {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    {G : Type} [AddCommGroup G] [Fintype G] [MulAction (Multiplicative G) Y]
    [ContinuousConstSMul (Multiplicative G) Y] [MulAction (Multiplicative G) E₀]
    [ContinuousConstSMul (Multiplicative G) E₀] {aX : singularCochain X G 1} {q : C(E₀, X)}
    {b : E₀ → G} (hp : IsCocycleCover aX q b) (hc : IsCoveringMap q)
    (hqt : ∀ (g : Multiplicative G) (y : E₀), q (g • y) = q y)
    (hbt : ∀ (g : Multiplicative G) (y : E₀), b (g • y) = Multiplicative.toAdd g + b y)
    {kc : C(W, X)} (hk : IsEmbedding kc) (hcpt : IsCompact (q ⁻¹' range kc))
    (hopen : IsOpen (kc '' ((𝓡∂ 4).boundary W)ᶜ)) {a₁ : singularCochain W G 1} (κ : W → G)
    (ha : ∀ e, aX (singularSimplexMap 1 kc e) = a₁ e +
      (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0))))
    {OX : singularChain X 4 → X → Prop} (hOX : IsOrientation OX)
    {OV : singularChain V 4 → V → Prop} (hOV : IsOrientation OV) {v : C(X, V)}
    (hv : IsOpenEmbedding v) (hvO : MapsOrientation v OX OV)
    {OY : singularChain Y 4 → Y → Prop} (hOY : IsOrientation OY) {ι : C(E₀, Y)}
    (hι : IsOpenEmbedding ι) (hιO : MapsOrientation ι (pullbackOrientation q OX) OY)
    (hιs : ∀ (g : Multiplicative G) (y : E₀), ι (g • y) = g • ι y)
    (hloc : ∀ w ∉ (𝓡∂ 4).boundary W, OX (singularChainPush 4 kc z) (kc w))
    (χc : Multiplicative G →* Circle) {χ : AddChar G ℂ}
    (hχc : ∀ g, (χc g : ℂ) = χ (Multiplicative.toAdd g)) {g₀ : G} (hχ : χ (g₀ + g₀) ≠ 1)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    (φ : Fin k → singularCochain W ℂ 2)
    (hφ : ∀ i, φ i ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2)
    (hspan : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2,
      ∃ c : Fin k → ℂ, ψ - ∑ i, c i • φ i ∈
        relativeTwistedCoboundaries (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 1)
    (hAφ : ∀ c : Fin k → ℂ, twistedCupValue (charMultiplier χ a₁) z (∑ i, c i • φ i)
      (∑ i, c i • φ i) = ∑ i, ∑ j, c i * A i j * conj (c j))
    {q₀ q₁ : MonoidAlgebra ℚ (Multiplicative G)} (he₀ : q₀.mapDomain (·⁻¹) = q₀)
    (he₁ : q₁.mapDomain (·⁻¹) = q₁)
    (hq₀ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₀))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 0))
    (hq₁ : ∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative G) U), C.IsSymm →
      (∀ g x y, C (τ g x) (τ g y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative G) (Rat.castHom ℝ) q₁))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 1)) :
    let U := ι '' (q ⁻¹' (kc '' ((𝓡∂ 4).boundary W)ᶜ))
    let B := Oriented.selfPairing hOY (k := 2) rfl
    let ρ := cohomologyRep (Multiplicative G) Y 2
    (B.weighted ρ q₀).signatureOn (classesIn U 2) = B.signatureOn (classesIn U 2) - 2 * sW ∧
      (B.weighted ρ q₁).signatureOn (classesIn U 2) =
        B.signatureOn (classesIn U 2) - 4 * hermitianSignature A := by
  classical
  intro U B ρ
  set S := (𝓡∂ 4).boundary W with hSdef
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  have hS : IsClosed S := (𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero
  obtain ⟨D, hSD, H, -, hD, h0, h1, hfix, -, -⟩ := exists_boundary_deformation (m := 3) W
  -- the boundary and the copy
  have hb : Continuous fun x : Fin r × N => g x.1 x.2 :=
    (continuous_prod_of_discrete_left (f := fun q : Fin r × N => g q.1 q.2)).2 fun j =>
      (g j).continuous
  let eS : (Fin r × N) ≃ₜ S :=
    ((hb.isClosedEmbedding hginj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hgr)
  have hN : IsLocalHomeomorph (Prod.snd ∘ eS.symm : S → N) :=
    isLocalHomeomorph_snd_of_discreteTopology.comp eS.symm.isLocalHomeomorph
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨nW, hfW⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W
  obtain ⟨nS₀, hfS₀⟩ :=
    letI := hN.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) S
  obtain ⟨L, hfg, hL, hgen⟩ := exists_fg_relativeCycles (m := 1) hfW hfS₀
  have := finiteDimensional_relativeCohomology_real hfg hL hgen
  -- the form of the fundamental chain has the signature
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2)
    (X := W) (S := S) hz.2.1
  have hQs : (sigPos Q : ℤ) - sigNeg Q = sW := by
    obtain ⟨z₁, Q₁, hz₁, hQ₁, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hsW
    refine Oriented.sigPos_sub_sigNeg_eq_of_forall_orientation hOV hfW hfS₀ hS hD hSD H h0 h1
      (fun x hx => hfix 1 x hx) (v.comp kc) (hv.injective.comp hk.injective)
      (by rw [ContinuousMap.coe_comp, image_comp]; exact hv.isOpenMap _ hopen)
      hz.2.1 hz₁.2.1 ?_ ?_ hQ hQ₁
    · rintro _ ⟨w, hw, rfl⟩
      rw [singularChainPush_comp]
      exact hvO _ _ (hloc w hw)
    · rintro _ ⟨w, hw, rfl⟩
      rw [singularChainPush_comp]
      refine hvO _ _ ?_
      have hint : (𝓡∂ 4).IsInteriorPoint w :=
        (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
      have h := (Manifold.IsLocalCycleAt.homologousRel hz.1 hint (hz.2.2 w hint)
        (hz₁.2.2 w hint)).singularChainPush_compl (f := kc) hk.injective
      rw [image_singleton] at h
      exact hOX.of_homologousRel (hloc w hw) h
  -- the cover over the copy
  set E : Set E₀ := q ⁻¹' range kc
  have : CompactSpace E := isCompact_iff_compactSpace.1 hcpt
  let aE : MulAction (Multiplicative G) E :=
    { smul := fun γ e => ⟨γ • (e : E₀), by
        show q (γ • (e : E₀)) ∈ range kc
        rw [hqt]
        exact e.2⟩
      one_smul := fun e => Subtype.ext (one_smul _ (e : E₀))
      mul_smul := fun γ δ e => Subtype.ext (mul_smul γ δ (e : E₀)) }
  have : ContinuousConstSMul (Multiplicative G) E :=
    ⟨fun γ => ((continuous_const_smul γ).comp continuous_subtype_val).subtype_mk _⟩
  set p : C(E, W) := pullbackProj q hk
  have hcp : IsCoveringMap p := isCoveringMap_pullbackProj hc hk
  have hpt : ∀ (γ : Multiplicative G) (e : E), p (γ • e) = p e := fun γ e =>
    hk.injective
      (((apply_pullbackProj q hk _).trans (hqt γ e)).trans (apply_pullbackProj q hk e).symm)
  have hκ : ∀ e, a₁ e = aX (singularSimplexMap 1 kc e) +
      ((-κ) (toMap e (stdSimplex.vertex 1)) - (-κ) (toMap e (stdSimplex.vertex 0))) := fun e => by
    rw [ha, Pi.neg_apply, Pi.neg_apply]
    abel
  have hpE := (hp.comap hk).shift (a' := a₁) (-κ) hκ
  obtain ⟨nE, hfE⟩ :=
    letI := hcp.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanHalfSpace 4)
    exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) E
  have : CompactSpace ↥(p ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hS.preimage p.continuous).isCompact
  obtain ⟨nS, hfS⟩ :=
    letI := (hN.comp (hcp.restrictPreimage S).isLocalHomeomorph).pullbackChartedSpace
      (H := EuclideanSpace ℝ (Fin 3))
    exists_isHomologyFinite_of_compactSpace (𝓡 3) ↥(p ⁻¹' S)
  let j : C(E, Y) := ι.comp (subsetInclusion E)
  have himg : j '' (p ⁻¹' S)ᶜ = U := by
    ext y'
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, ⟨p e, he, apply_pullbackProj q hk e⟩, rfl⟩
    · rintro ⟨y, ⟨w, hw, hwy⟩, rfl⟩
      refine ⟨⟨y, w, hwy⟩, fun h => hw ?_, rfl⟩
      have hpw : p ⟨y, w, hwy⟩ = w :=
        hk.injective ((apply_pullbackProj q hk _).trans hwy.symm)
      exact hpw ▸ h
  have hzO : ∀ x ∈ j '' (p ⁻¹' S)ᶜ,
      OY (singularChainPush 4 j (hpE.liftChain 4 z)) x := by
    rw [himg]
    rintro _ ⟨x, ⟨w, hw, hwx⟩, rfl⟩
    rw [singularChainPush_comp]
    refine hιO _ _ ?_
    have hfc : IsOrientedFundamentalChain OX {kc w} (singularChainPush 4 kc z) := by
      refine ⟨?_, fun y hy => (mem_singleton_iff.1 hy) ▸ hloc w hw⟩
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 3 kc
        (T := {kc w}ᶜ) (fun s hs h => hw (hk.injective h ▸ hs)) hz.2.1
    have h := (hp.isOrientedFundamentalChain_liftChain hc hOX hfc).2 x hwx.symm
    rw [hp.liftChain_comap hk, ← (hp.comap hk).liftChain_shift (-κ) hκ] at h
    exact h
  have hm := hpE.signatureOn_piece hcp hpt
    (fun γ e => by
      show b (γ • (e : E₀)) + _ = _ + (b (e : E₀) + _)
      rw [hbt, hpt, add_assoc])
    χc hχc hχ hS hD hSD H h0 h1 hfix hfE hfS hz.2.1 hQ hA φ hφ hspan hAφ
    hOY j (hι.injective.comp Subtype.val_injective) (fun γ e => hιs γ e)
    (by rw [himg]; exact hι.isOpenMap _ (hopen.preimage q.continuous)) hzO he₀ he₁ hq₀ hq₁
  rw [himg, hQs] at hm
  exact hm

end FarTopology.CG
