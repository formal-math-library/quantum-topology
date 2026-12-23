/-
The signatures of a branched cover of a bounding manifold glued to copies of a silent piece.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.FreeSignature
import Canon.Lemmas.TopologicalTheories.CG.Seam.CopySignature
import Canon.Lemmas.TopologicalTheories.CG.Seam.GluedPieces
import Canon.Lemmas.TopologicalTheories.CG.Seam.QuotientWeight
import Canon.Lemmas.TopologicalTheories.CG.Seam.SeamShrink
import Canon.Lemmas.TopologicalTheories.CG.Seam.SilentCopy
import Canon.Lemmas.SingularCohomology.Torsion

/-!
# A branched cover of a gluing with copies of a silent piece

Let copies of a piece with a flat surface close a bounding manifold with a cocycle in `A × ℤ/L`,
and let two characters agree on the second factor, which is the isotropy of the branched cover.
If the piece is silent at both, twisting one character into the other shows that the manifold has
the same twisted signature at the two.

## Main results

* `FarTopology.CG.hermitianSignature_eq_of_branchedGluing`.
-/

open scoped Manifold ContDiff ComplexConjugate Pointwise
open Set Function Topology AlgebraicTopology SingularSimplex TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

attribute [local instance] BranchedCover.topY BranchedCover.t2Y BranchedCover.compactY
  BranchedCover.actY BranchedCover.contY BranchedCover.topE BranchedCover.t2E BranchedCover.actE
  BranchedCover.contE

/-- A homomorphism carries cocycles of degree one to cocycles. -/
theorem hom_comp_mem_singularCocycles {X : Type} [TopologicalSpace X] {G H : Type}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) {a : singularCochain X G 1}
    (ha : a ∈ singularCocyclesB ℤ X G 1) :
    (fun e => f (a e)) ∈ singularCocyclesB ℤ X H 1 := by
  refine mem_singularCocycles_iff.2 ?_
  rw [singularCoboundary_comp_addMonoidHom, mem_singularCocycles_iff.1 ha]
  exact funext fun _ => map_zero f

/-- An orientation pulls back along an inclusion to the chains that push to it. -/
theorem pullbackOrientation_of_push {X : Type} [TopologicalSpace X] {U : Set X}
    {O : singularChain X 4 → X → Prop} {c : singularChain U 4} {x : U}
    (h : O (singularChainPush 4 (subsetInclusion U) c) x) :
    pullbackOrientation (subsetInclusion U) O c x :=
  ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ _ e => Subtype.val_injective e, c,
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _,
    HomologousRel.refl _ c, h⟩

variable {W N P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace P]
  [CompactSpace P] {r : ℕ} {A : Type} [AddCommGroup A] [Fintype A] {L : ℕ} [NeZero L]

/-- **The twisted signatures at two characters which agree on the isotropy.** -/
theorem hermitianSignature_eq_of_branchedGluing {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z b : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4)
    {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    (hP : IsTopologicalManifold 4 P) {i : C(N, P)} (hi : IsEmbedding i)
    (hib : range i = boundary 4 P) {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 i zN + singularChainBoundary P 4 bP)
    {S : Set P} (hS : IsClosed S) (hSi : Disjoint S (range i))
    (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {aA : singularCochain P A 1} (haA : aA ∈ singularCocyclesB ℤ P A 1)
    {dP : singularCochain ↥Sᶜ (ZMod L) 1} (hdP : dP ∈ singularCocyclesB ℤ ↥Sᶜ (ZMod L) 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ dP (ofPath γ) = 1)
    {a₁ : singularCochain W (A × ZMod L) 1} (ha₁ : a₁ ∈ singularCocyclesB ℤ W (A × ZMod L) 1)
    (iS : C(N, ↥Sᶜ)) (hiS : ∀ x, (iS x : P) = i x)
    (hloop : ∀ j (x : N) (γ : Path x x), a₁ (singularSimplexMap 1 (g j) (ofPath γ)) =
      (aA (singularSimplexMap 1 i (ofPath γ)), dP (singularSimplexMap 1 iS (ofPath γ))))
    {χc χ₀c : Multiplicative (A × ZMod L) →* Circle}
    (hagree : ∀ l : ZMod L, χc (Multiplicative.ofAdd (0, l)) = χ₀c (Multiplicative.ofAdd (0, l)))
    {χ χ₀ : AddChar (A × ZMod L) ℂ}
    (hχc : ∀ γ, (χc γ : ℂ) = χ (Multiplicative.toAdd γ))
    (hχ₀c : ∀ γ, (χ₀c γ : ℂ) = χ₀ (Multiplicative.toAdd γ))
    {g₀ g₁ : A × ZMod L} (hχ : χ (g₀ + g₀) ≠ 1) (hχ₀ : χ₀ (g₁ + g₁) ≠ 1)
    {k k₀ : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.IsHermitian)
    (φ : Fin k → singularCochain W ℂ 2)
    (hφ : ∀ l, φ l ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2)
    (hspan : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 2,
      ∃ c : Fin k → ℂ, ψ - ∑ l, c l • φ l ∈
        relativeTwistedCoboundaries (charMultiplier χ a₁) ((𝓡∂ 4).boundary W) 1)
    (hMφ : ∀ c : Fin k → ℂ, twistedCupValue (charMultiplier χ a₁) z (∑ l, c l • φ l)
      (∑ l, c l • φ l) = ∑ l, ∑ j, c l * M l j * conj (c j))
    {M₀ : Matrix (Fin k₀) (Fin k₀) ℂ} (hM₀ : M₀.IsHermitian)
    (φ₀ : Fin k₀ → singularCochain W ℂ 2)
    (hφ₀ : ∀ l, φ₀ l ∈ relativeTwistedCocycles (charMultiplier χ₀ a₁) ((𝓡∂ 4).boundary W) 2)
    (hspan₀ : ∀ ψ ∈ relativeTwistedCocycles (charMultiplier χ₀ a₁) ((𝓡∂ 4).boundary W) 2,
      ∃ c : Fin k₀ → ℂ, ψ - ∑ l, c l • φ₀ l ∈
        relativeTwistedCoboundaries (charMultiplier χ₀ a₁) ((𝓡∂ 4).boundary W) 1)
    (hMφ₀ : ∀ c : Fin k₀ → ℂ, twistedCupValue (charMultiplier χ₀ a₁) z (∑ l, c l • φ₀ l)
      (∑ l, c l • φ₀ l) = ∑ l, ∑ j, c l * M₀ l j * conj (c j))
    {OP : singularChain ↥(range i ∪ S)ᶜ 4 → ↥(range i ∪ S)ᶜ → Prop}
    (hzPO : ∀ c w, OP c w → HomologousRel {(w : P)}ᶜ
      (singularChainPush 4 (subsetInclusion (range i ∪ S)ᶜ) c) (-zP))
    (hsilent : IsSilentPiece i S aA dP OP χc) (hsilent₀ : IsSilentPiece i S aA dP OP χ₀c) :
    hermitianSignature M = hermitianSignature M₀ := by
  classical
  have := hP.t2Space
  -- the gluing with the seam off the surfaces
  obtain ⟨X, _, _, _, _, S₀, zX, hzX, -, hOX, hzl⟩ :=
    exists_gluedCopies hginj hgr hz hb hzb hP hi hib hzP hbP heP
  set T' : Set (Fin r × P) := univ ×ˢ S
  have hT' : IsClosed T' := isClosed_univ.prod hS
  have hcl : IsClosed (S₀.eB '' T') := (hT'.isCompact.image S₀.eB.continuous).isClosed
  obtain ⟨S₁, hA₁, hB₁, -, -, hdis⟩ := exists_glued_disjoint_collar S₀ hcl fun v => by
    rw [← S₀.eB_comp]
    rintro ⟨p, hp, hpv⟩
    obtain rfl := S₀.isEmbedding_eB.injective hpv
    exact disjoint_left.1 hSi hp.2 (mem_range_self _)
  rw [← hA₁] at hzl hzX
  rw [← hB₁] at hzX hdis
  clear hcl hA₁ hB₁ S₀
  set T : Set X := S₁.eB '' T' with hTdef
  have hT : IsClosed T := (hT'.isCompact.image S₁.eB.continuous).isClosed
  obtain ⟨hm, S₂, hA₂, hB₂, -, -, -⟩ := exists_glued_removed S₁ hT' hdis
  set OX : singularChain X 4 → X → Prop := fun c x => HomologousRel {x}ᶜ c zX
  -- the cocycles
  obtain ⟨aX, haX, κ₁, κA, hleftA, hrightA⟩ := exists_gluedCopies_cocycle S₁
    (hom_comp_mem_singularCocycles (AddMonoidHom.fst A (ZMod L)) ha₁) haA
    fun j x γ => by rw [hloop]; rfl
  let pr : C(↥T'ᶜ, ↥Sᶜ) := ⟨fun p => ⟨p.1.2, fun h => p.2 ⟨trivial, h⟩⟩, by fun_prop⟩
  have hdR : (fun e => dP (singularSimplexMap 1 pr e)) ∈
      singularCocyclesB ℤ ↥T'ᶜ (ZMod L) 1 := (singularCocycleMap ℤ (ZMod L) 1 pr ⟨dP, hdP⟩).2
  obtain ⟨dX, hdX, κ₂, κd, hleftd, hrightd⟩ := exists_glued_cocycle S₂
    (hom_comp_mem_singularCocycles (AddMonoidHom.snd A (ZMod L)) ha₁) hdR fun x γ => by
    obtain ⟨j, v⟩ := x
    have hj : ∀ t, (γ t).1 = j := fun t => by
      have h := (isPreconnected_range
        (f := fun s => (γ s).1) (continuous_fst.comp γ.continuous)).subsingleton
        (mem_range_self t) (mem_range_self 0)
      rw [show (γ t).1 = (γ 0).1 from h, γ.source]
    let γ' : Path v v := γ.map (f := Prod.snd) continuous_snd
    show (a₁ (singularSimplexMap 1 (familyMap g) (ofPath γ))).2 = dP _
    rw [show singularSimplexMap 1 (familyMap g) (ofPath γ) =
        singularSimplexMap 1 (g j) (ofPath γ') from ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, toMap_ofPath, ContinuousMap.comp_apply]
      show g (γ _).1 (γ _).2 = g j (γ _).2
      rw [hj], hloop]
    refine congrArg dP (ext_toMap fun t => Subtype.ext ?_)
    simp only [toMap_singularSimplexMap, toMap_ofPath, ContinuousMap.comp_apply]
    exact hiS _
  -- the surfaces
  let cp : ∀ j : Fin r, C(↥Sᶜ, ↥T'ᶜ) :=
    fun j => ⟨fun s => ⟨(j, s), fun h => s.2 h.2⟩, by fun_prop⟩
  have hTmem : ∀ j (p : P), S₁.eB (j, p) ∈ T ↔ p ∈ S := fun j p =>
    (S₁.isEmbedding_eB.injective.mem_set_image).trans (and_iff_right trivial)
  have hTflat : ∀ x ∈ T, HasFlatChartAt 4 2 T x := by
    rintro _ ⟨⟨j, s⟩, ⟨-, hs⟩, rfl⟩
    have hsi : s ∉ range i := fun h => disjoint_left.1 hSi hs h
    refine HasFlatChartAt.of_isOpenEmbedding (isOpenEmbedding_openCopy S₁ j)
      (x := ⟨s, hsi⟩) ?_
    rw [show openCopy S₁ j ⁻¹' T = Subtype.val ⁻¹' S from ext fun w => hTmem j w]
    exact hasFlatChartAt_preimage ((isCompact_range i.continuous).isClosed.isOpen_compl
      |>.isOpenEmbedding_subtypeVal.isLocalHomeomorph) (hflat s hs)
  have hTmer : ∀ x ∈ T, ∀ U ∈ 𝓝 x, ∃ (y : ↥Tᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ dX (ofPath γ) = 1 := by
    rintro _ ⟨⟨j, s⟩, ⟨-, hs⟩, rfl⟩ U hU
    obtain ⟨y, γ, hγ, hd⟩ := hmer s hs _
      ((S₁.eB.comp (copyIncl r P j)).continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨S₂.eB (cp j y), γ.map (S₂.eB.comp (cp j)).continuous, fun t => ?_, ?_⟩
    · show (S₂.eB (cp j (γ t)) : X) ∈ U
      rw [hB₂]
      exact hγ t
    · rw [show ofPath (γ.map (S₂.eB.comp (cp j)).continuous) =
        singularSimplexMap 1 S₂.eB (singularSimplexMap 1 (cp j) (ofPath γ)) from
          ext_toMap fun t => by
            simp only [toMap_singularSimplexMap, toMap_ofPath, ContinuousMap.comp_apply]
            rfl, hrightd]
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath_vertex_zero,
        toMap_ofPath_vertex_one, sub_self, add_zero]
      exact (congrArg dP (ext_toMap fun t => rfl)).trans hd
  obtain ⟨Y⟩ := exists_branchedCover hOX hT hTflat haX hdX hTmer
  -- the bounding manifold
  set OT : singularChain ↥Tᶜ 4 → ↥Tᶜ → Prop := pullbackOrientation (subsetInclusion Tᶜ) OX
  have hopT : IsOpenEmbedding (subsetInclusion Tᶜ) := hT.isOpen_compl.isOpenEmbedding_subtypeVal
  have hbd : range (familyMap g) = (𝓡∂ 4).boundary W := hgr
  have hUW : Y.incl '' (Y.q ⁻¹' (S₂.eA '' ((𝓡∂ 4).boundary W)ᶜ)) =
      Y.proj ⁻¹' (S₁.eA '' ((𝓡∂ 4).boundary W)ᶜ) := by
    ext v
    constructor
    · rintro ⟨y, ⟨w, hw, hwy⟩, rfl⟩
      exact ⟨w, hw, by rw [Y.proj_incl, ← hwy, hA₂]⟩
    · rintro ⟨w, hw, hwv⟩
      obtain ⟨y, rfl⟩ := Y.range_incl.symm.subset
        (show v ∈ Y.proj ⁻¹' Tᶜ by rw [mem_preimage, ← hwv, ← hA₂]; exact (S₂.eA w).2)
      exact ⟨y, ⟨w, hw, Subtype.ext (by rw [hA₂, hwv, Y.proj_incl])⟩, rfl⟩
  have hcpt : IsCompact (Y.q ⁻¹' range S₂.eA) := by
    rw [Y.isOpenEmbedding_incl.isEmbedding.isCompact_iff]
    convert (((isCompact_range S₁.eA.continuous).isClosed.preimage Y.proj.continuous).isCompact)
      using 1
    ext v
    constructor
    · rintro ⟨y, ⟨w, hwy⟩, rfl⟩
      exact ⟨w, by rw [Y.proj_incl, ← hwy, hA₂]⟩
    · rintro ⟨w, hwv⟩
      obtain ⟨y, rfl⟩ := Y.range_incl.symm.subset
        (show v ∈ Y.proj ⁻¹' Tᶜ by rw [mem_preimage, ← hwv, ← hA₂]; exact (S₂.eA w).2)
      exact ⟨y, ⟨w, Subtype.ext (by rw [hA₂, hwv, Y.proj_incl])⟩, rfl⟩
  have hopen : IsOpen (S₂.eA '' ((𝓡∂ 4).boundary W)ᶜ) := by
    rw [← hbd, ← compl_seamB]
    exact S₂.seam.isClosed_B.isOpen_compl
  have hincl : (subsetInclusion Tᶜ).comp S₂.eA = S₁.eA := ContinuousMap.ext hA₂
  have hlocW : ∀ w ∉ (𝓡∂ 4).boundary W, OT (singularChainPush 4 S₂.eA z) (S₂.eA w) :=
    fun w hw => pullbackOrientation_of_push (O := OX) (by
      rw [← singularChainPush_comp, hincl, hA₂]
      exact hzl w hw)
  have haW : ∀ e, (fun e => (aX (singularSimplexMap 1 (subsetInclusion Tᶜ) e), dX e))
      (singularSimplexMap 1 S₂.eA e) = a₁ e +
        ((fun w => (κ₁ w, κ₂ w)) (toMap e (stdSimplex.vertex 1)) -
          (fun w => (κ₁ w, κ₂ w)) (toMap e (stdSimplex.vertex 0))) := fun e => by
    have h : singularSimplexMap 1 (subsetInclusion Tᶜ) (singularSimplexMap 1 S₂.eA e) =
        singularSimplexMap 1 S₁.eA e := ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      exact hA₂ _
    simp only [h, hleftA, hleftd]
    rfl
  set B := Oriented.selfPairing Y.isOrientation (k := 2) rfl
  set ρ := cohomologyRep (Multiplicative (A × ZMod L)) Y.Y 2
  -- the weights
  have key : ∀ (ψc : Multiplicative (A × ZMod L) →* Circle) (ψ : AddChar (A × ZMod L) ℂ),
      (∀ γ, (ψc γ : ℂ) = ψ (Multiplicative.toAdd γ)) → ∀ h₀, ψ (h₀ + h₀) ≠ 1 →
      ∀ {l : ℕ} (M' : Matrix (Fin l) (Fin l) ℂ), M'.IsHermitian →
      ∀ (φ' : Fin l → singularCochain W ℂ 2),
      (∀ c, φ' c ∈ relativeTwistedCocycles (charMultiplier ψ a₁) ((𝓡∂ 4).boundary W) 2) →
      (∀ f ∈ relativeTwistedCocycles (charMultiplier ψ a₁) ((𝓡∂ 4).boundary W) 2,
        ∃ c : Fin l → ℂ, f - ∑ n, c n • φ' n ∈
          relativeTwistedCoboundaries (charMultiplier ψ a₁) ((𝓡∂ 4).boundary W) 1) →
      (∀ c : Fin l → ℂ, twistedCupValue (charMultiplier ψ a₁) z (∑ n, c n • φ' n)
        (∑ n, c n • φ' n) = ∑ n, ∑ j, c n * M' n j * conj (c j)) →
      IsSilentPiece i S aA dP OP ψc →
      ∃ q : MonoidAlgebra ℚ (Multiplicative (A × ZMod L)), q.mapDomain (·⁻¹) = q ∧
        (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
          (C : LinearMap.BilinForm ℝ V) (τ : Representation ℝ (Multiplicative (A × ZMod L)) V),
          C.IsSymm → (∀ c x y, C (τ c x) (τ c y) = C x y) →
            LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
                (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) q))) ⊤ =
              C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart ψc τ 1)) ∧
        MonoidAlgebra.eigenMultiplicity ψc 1 = 2 ∧
        (B.weighted ρ q).signatureOn ⊤ - B.signatureOn ⊤ = -4 * hermitianSignature M' := by
    intro ψc ψ hψ h₀ hh₀ l M' hM' φ' hφ' hspan' hMφ' hsil
    have hm2 : MonoidAlgebra.eigenMultiplicity ψc 1 = 2 := if_neg fun h => hh₀ (by
      have h1 := h (Multiplicative.ofAdd h₀)
      rwa [hψ, mul_one, _root_.sq, ← AddChar.map_add_eq_mul] at h1)
    have : Finite ψc.range := Finite.of_surjective ψc.rangeRestrict ψc.rangeRestrict_surjective
    have hcard : 1 < Nat.card ψc.range := by
      refine Finite.one_lt_card_iff_nontrivial.2 ⟨ψc.rangeRestrict 1,
        ψc.rangeRestrict (Multiplicative.ofAdd h₀), fun h => hh₀ ?_⟩
      have h' : ψc (Multiplicative.ofAdd h₀) = 1 :=
        (congrArg Subtype.val h).symm.trans (map_one ψc)
      have h1 := hψ (Multiplicative.ofAdd h₀)
      rw [h', Circle.coe_one, toAdd_ofAdd] at h1
      rw [AddChar.map_add_eq_mul, ← h1, one_mul]
    obtain ⟨q₀, -, he₀, hq₀⟩ := exists_weight_eigenPart_of_range ψc (j := 0) Nat.card_pos
    obtain ⟨q₁, hu₁, he₁, hq₁⟩ := exists_weight_eigenPart_of_range ψc (j := 1) hcard
    refine ⟨q₁, he₁, hq₁, hm2, ?_⟩
    have hW := (signatureOn_copy_of_isOpenEmbedding hginj hgr hz hsW Y.isCocycleCover
      Y.isCoveringMap Y.q_smul Y.b_smul S₂.isEmbedding_eA hcpt hopen (fun w => (κ₁ w, κ₂ w)) haW
      (OX := OT) (hOX.pullback hopT.isLocalHomeomorph) hOX hopT
      (mapsOrientation_pullbackOrientation_self hOX Subtype.val_injective)
      Y.isOrientation Y.isOpenEmbedding_incl Y.mapsOrientation_incl Y.incl_smul hlocW ψc hψ hh₀ hM'
      φ' hφ' hspan' hMφ' he₀ he₁ hq₀ hq₁).2
    rw [hUW] at hW
    have hcopy : ∀ j,
        (B.weighted ρ q₁).signatureOn (classesIn (Y.proj ⁻¹' range (openCopy S₁ j)) 2) =
        B.signatureOn (classesIn (Y.proj ⁻¹' range (openCopy S₁ j)) 2) := fun j => by
      let inc : C(↥(range i ∪ S)ᶜ, ↥(range i)ᶜ) :=
        ⟨fun w => ⟨w, fun h => w.2 (Or.inl h)⟩, by fun_prop⟩
      let e' : C(↥(range i ∪ S)ᶜ, ↥Tᶜ) := (S₂.eB.comp (cp j)).comp (offInclusion i S)
      have hee' : ∀ w, (e' w : X) = openCopy S₁ j (inc w) := fun w => hB₂ _
      have hinc : IsOpenEmbedding inc := IsOpenEmbedding.of_comp _
        (isCompact_range i.continuous).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
        ((isCompact_range i.continuous).isClosed.union hS).isOpen_compl.isOpenEmbedding_subtypeVal
      have he' : IsOpenEmbedding e' := IsOpenEmbedding.of_comp _ hopT (by
        rw [show (subsetInclusion Tᶜ : ↥Tᶜ → X) ∘ e' = openCopy S₁ j ∘ inc from funext hee']
        exact (isOpenEmbedding_openCopy S₁ j).comp hinc)
      have hO' : MapsOrientation e' OP OT := fun c w hcw =>
        pullbackOrientation_of_push (O := OX) (by
        rw [← singularChainPush_comp, show (subsetInclusion Tᶜ).comp e' = (openCopy S₁ j).comp inc
          from ContinuousMap.ext hee', singularChainPush_comp, hee']
        refine mapsOrientation_openCopy S₁ j (OP := fun c' v => HomologousRel {(v : P)}ᶜ
          (singularChainPush 4 (subsetInclusion (range i)ᶜ) c') (-zP)) (hib.symm ▸ hbP) hzX
          (fun _ _ h => h) _ _ ?_
        show HomologousRel {((inc w : ↥(range i)ᶜ) : P)}ᶜ
          (singularChainPush 4 (subsetInclusion (range i)ᶜ) (singularChainPush 4 inc c)) (-zP)
        rw [← singularChainPush_comp]
        exact hzPO c w hcw)
      exact hsil.signatureOn_weighted_copy Y (isOpenEmbedding_openCopy S₁ j)
        (fun w => hTmem j w) he' hee' hO' (fun w => κA j w) (fun σ => by
          rw [openCopy, show singularSimplexMap 1 ((S₁.eB.comp (copyIncl r P j)).comp
            (subsetInclusion (range i)ᶜ)) σ = singularSimplexMap 1 (S₁.eB.comp (copyIncl r P j))
              (singularSimplexMap 1 (subsetInclusion (range i)ᶜ) σ) from ext_toMap fun _ => rfl,
            hrightA]
          rfl) (fun w => κd (cp j (offInclusion i S w))) (fun σ => by
          rw [show singularSimplexMap 1 e' σ = singularSimplexMap 1 S₂.eB (singularSimplexMap 1
            (cp j) (singularSimplexMap 1 (offInclusion i S) σ)) from ext_toMap fun _ => rfl,
            hrightd]
          rfl) he₁ hq₁
    have hqC : IsCoveringMapOn Y.proj (range S₁.seam.collar) := by
      refine (IsCoveringMapOn.of_isCoveringMap_restrictPreimage Tᶜ hT.isOpen_compl
        (hT.isOpen_compl.preimage Y.proj.continuous) ?_).mono fun x hx hxT =>
          disjoint_left.1 hdis hx hxT
      let θ : Y.E ≃ₜ ↥(Y.proj ⁻¹' Tᶜ) :=
        Y.isOpenEmbedding_incl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr Y.range_incl)
      have h : Tᶜ.restrictPreimage Y.proj = Y.q ∘ θ.symm := funext fun v => Subtype.ext <| by
        obtain ⟨y, rfl⟩ := θ.surjective v
        show Y.proj (θ y : Y.Y) = (Y.q (θ.symm (θ y)) : X)
        rw [θ.symm_apply_apply]
        exact Y.proj_incl y
      rw [h]
      exact Y.isCoveringMap.comp_homeomorph θ.symm
    have hcut := fun (w : MonoidAlgebra ℚ (Multiplicative (A × ZMod L))) (hu : IsUnit w)
        (hw : w.mapDomain (·⁻¹) = w) => signatureOn_weighted_gluedCopies S₁ Y.proj hqC Y.proj_smul
      Y.isOrientation Y.mapsOrientation_smul hu hw
    have h1 := hcut 1 isUnit_one (by simp [MonoidAlgebra.one_def])
    rw [LinearMap.BilinForm.weighted_one, hbd] at h1
    rw [hcut q₁ hu₁ he₁, h1, hbd, hW, Finset.sum_congr rfl fun j _ => hcopy j]
    ring
  obtain ⟨q, he, hq, hm₁, hs⟩ := key χc χ hχc g₀ hχ M hM φ hφ hspan hMφ hsilent
  obtain ⟨q', he', hq', hm₂, hs'⟩ :=
    key χ₀c χ₀ hχ₀c g₁ hχ₀ M₀ hM₀ φ₀ hφ₀ hspan₀ hMφ₀ hsilent₀
  set η : Multiplicative (A × ZMod L) →* Circle := χc⁻¹ * χ₀c
  have hprod : χc * η = χ₀c := mul_inv_cancel_left χc χ₀c
  have hη : ∀ (c : Multiplicative (A × ZMod L)) (y : Y.Y), c • y = y → η c = 1 := fun c y hy => by
    rcases (Y.smul_eq_self_iff c y).1 hy with rfl | ⟨-, h⟩
    · exact map_one η
    · have hc : c = Multiplicative.ofAdd ((0 : A), (Multiplicative.toAdd c).2) :=
        congrArg Multiplicative.ofAdd (show Multiplicative.toAdd c =
          ((0 : A), (Multiplicative.toAdd c).2) from Prod.ext h rfl)
      rw [hc]
      simp [η, hagree]
  have hT1 := mult_mul_signatureOn_weighted_sub_of_chart Y.isOrientation Y.mapsOrientation_smul η hη
    χc he he' hq (by rw [hprod]; exact hq')
  dsimp only at hT1
  rw [hprod, hm₁, hm₂, hs, hs'] at hT1
  push_cast at hT1
  linarith

end FarTopology.CG

end
