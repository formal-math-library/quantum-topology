/-
The map from a block model to a cone metric with the same holonomy.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelHolonomy
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceEnds
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceGlue
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceProper

/-!
# The map of the universal cover

If the holonomy of a complete cone metric with an end system is conjugate to that of a block
model, the placed pieces agree on their hexagons and triangles, as two neighbours have two ends in
common and so nearly the same centre.  They glue to a homeomorphism of the universal cover that
commutes with the deck transformations and turns one developing map into the other.

## Main result

* `FundamentalShadowLink.exists_homeomorph_dev_eq`: **the map**.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.Branched
open UpperHalfSpace.TruncatedTetrahedron
open Hyperbolic.Turnover (faceThird faceFourth)
open UniformSpace (Completion)

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
  {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → D.Complement}
  {h : IsLiftCover (smoothInclusion e ∘ p)}
  {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
    dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))
  {hp : IsCoveringMap p} (hsurj : Function.Surjective p)
  {κ : Type*} (P : D.Periphery hp κ) {K : κ → EndData (Completion (LiftedSpace h))} {t₁ : ℝ}
  {ρ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hR : P.IsRealisation a (deckHom h) ρ (LiftedSpace.extend dev) (Branched.singularSet h) K t₁)
  (hperm : ∀ φ i, ∃ j, (K j).carrier = deckHom h φ '' (K i).carrier ∧
    (K j).outer = (K i).outer ∧ (K j).inner = (K i).inner ∧
    (φ * P.mer i * φ⁻¹ = P.mer j ∨ φ * P.mer i * φ⁻¹ = (P.mer j)⁻¹))
  (B : D.BlockModel a) {dev₀ : E → Hyperbolic.UpperHalfSpace}
  (hdev₀ : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev₀ q₁) (dev₀ q₂) =
    B.metric.dist (toPunctured (p q₁)) (toPunctured (p q₂)))
  {ρ₀ : deckTransformations p →* Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hρ₀ : ∀ φ x, dev₀ (φ.1 x) = ρ₀ φ (dev₀ x))
  {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  (hγ : ∀ φ, SemiconjBy γ (ρ₀ φ) (ρ φ))

include hdev hsurj hR hperm B hdev₀ hρ₀ hγ in
/-- **The map**: a cone metric with the holonomy of a block model develops as the model. -/
theorem exists_homeomorph_dev_eq :
    ∃ F : E ≃ₜ E, (∀ (φ : deckTransformations p) x, F (φ.1 x) = φ.1 (F x)) ∧
      ∀ x, dev (F x) = γ (dev₀ x) := by
  have := hp.locallyPathConnectedSpace
  set c : E → Completion (LiftedSpace h) := fun z => ((↑) : LiftedSpace h → _) z
  have hcemb : IsEmbedding c := (Completion.coe_isometry (α := LiftedSpace h)).isEmbedding
  have : T2Space E := hcemb.t2Space
  have hlocdev : IsLocalHomeomorph dev := isLocalHomeomorph_dev hdev (h := h)
  have hloc₀ : IsLocalHomeomorph dev₀ := isLocalHomeomorph_dev (e := B.toSpace)
    (h := isLiftCover B.toSpace
      (hasSmoothChart_smoothInclusion B.toSpace B.isConeManifold_space) hp hsurj) hdev₀
  have hρ : ∀ φ x, dev (φ.1 x) = ρ φ (dev x) := fun φ x => by
    have h1 := hR.equivariant φ (c x)
    rw [show deckHom h φ (c x) = c (φ.1 x) from deckHom_coe h φ x,
      show LiftedSpace.extend dev (c x) = dev x from LiftedSpace.extend_coe hdev _] at h1
    exact (show LiftedSpace.extend dev (c (φ.1 x)) = dev (φ.1 x) from
      LiftedSpace.extend_coe hdev _).symm.trans h1
  -- the placed pieces
  choose C hC using BlockModel.exists_develop hp hdev₀
  have hΦ : ∀ (L : D.PieceLift p) a b, a ≠ b →
      (γ * C L)⁻¹ * ρ (PieceLift.meridian hp L (faceThird a b) (faceFourth a b)) *
        ((γ * C L)⁻¹)⁻¹ = Hyperbolic.moebius ((B.tet L.vertex).edgeRotation a b) := fun L a b _ => by
    set m := PieceLift.meridian hp L (faceThird a b) (faceFourth a b)
    have h0 := BlockModel.holonomy_meridian_moebius hp hdev₀ (hC L) a b (hρ₀ m)
    have h1 : ρ m = γ * ρ₀ m * γ⁻¹ := eq_mul_inv_of_mul_eq (hγ m).symm
    rw [h1, h0]
    group
  choose x₀ Ψ hP using fun L =>
    exists_isPlacedPiece (B := B) hdev hR L (hΦ L)
  have hdevΨ : ∀ L q, dev (Ψ L q) = γ (dev₀ (L.toMap q)) := fun L q => by
    rw [(hP L).develop, inv_inv, IsometryEquiv.mul_apply, hC L]
  have hnear : ∀ L q, dist (LiftedSpace.extend dev (x₀ L)) (dev (Ψ L q)) ≤ 1000 →
      dist (x₀ L) (c (Ψ L q)) ≤ 1000 := fun L q hd => (hP L).near q (by rwa [← (hP L).develop])
  -- neighbours agree
  have hhex : ∀ L j, ∃ q ∈ hexagon j, Ψ (PieceLift.hexFlip hp L j) q = Ψ L q := fun L j => by
    obtain ⟨i, k, l, hij, hkj, hlj, hkl⟩ : ∃ i k l : Fin 4, i ≠ j ∧ k ≠ j ∧ l ≠ j ∧ k ≠ l := by
      revert j; decide
    obtain ⟨i₁, hi₁, -⟩ := P.exists_isIndex L hkj.symm
    obtain ⟨i₂, hi₂, -⟩ := P.exists_isIndex L hlj.symm
    have hflip : ∀ {m i}, P.IsIndex L j m i → P.IsIndex (PieceLift.hexFlip hp L j) j m i :=
      fun {m i} hi => by
        unfold Periphery.IsIndex at hi ⊢
        rw [PieceLift.meridian_hexFlip, PieceLift.meridian_self, one_mul, ← PieceLift.meridian_inv]
        rcases hi with hi | hi <;> rw [hi] <;> simp
    obtain ⟨q, -, hq, hd⟩ := (hP L).side i j hij
    exact ⟨q, hq, (hP L).eq_of_near hdev hR (Periphery.IsIndex.ne_of_common hkj.symm hlj.symm hkl hi₁ hi₂)
      ((hP L).centre _ _ _ hkj.symm hi₁) ((hP L).centre _ _ _ hlj.symm hi₂)
      ((hP _).centre _ _ _ hkj.symm (hflip hi₁)) ((hP _).centre _ _ _ hlj.symm (hflip hi₂)) hd
      (by rw [hdevΨ, hdevΨ, PieceLift.hexFlip_toMap hp hq]) (hnear _ q)⟩
  have htri : ∀ L i, ∃ q ∈ triangle i,
      Ψ (PieceLift.cross hp L i) (permPiece (D.gluing (L.vertex, i)) q) = Ψ L q := fun L i => by
    obtain ⟨j, k, l, m, hij, hki, hli, hmi, hkl, hkm, hlm⟩ : ∃ j k l m : Fin 4,
        i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ k ≠ l ∧ k ≠ m ∧ l ≠ m := by
      revert i; decide
    obtain ⟨i₁, hi₁, -⟩ := P.exists_isIndex L hkl
    obtain ⟨i₂, hi₂, -⟩ := P.exists_isIndex L hkm
    set σ := D.gluing (L.vertex, i) with hσ
    have hcross : ∀ {s t n}, i ≠ s → i ≠ t → P.IsIndex L s t n →
        P.IsIndex (PieceLift.cross hp L i) (σ s) (σ t) n := fun {s t n} hs ht hn => by
      unfold Periphery.IsIndex
      rwa [hσ, PieceLift.meridian_cross hp hs ht]
    obtain ⟨q, hq, -, hd⟩ := (hP L).side i j hij
    exact ⟨q, hq, (hP L).eq_of_near hdev hR (Periphery.IsIndex.ne_of_common hkl hkm hlm hi₁ hi₂)
      ((hP L).centre _ _ _ hkl hi₁) ((hP L).centre _ _ _ hkm hi₂)
      ((hP _).centre _ _ _ (σ.injective.ne hkl) (hcross hki hli hi₁))
      ((hP _).centre _ _ _ (σ.injective.ne hkm) (hcross hki hmi hi₂)) hd
      (by rw [hdevΨ, hdevΨ, PieceLift.cross_toMap hp hq]) (hnear _ _)⟩
  obtain ⟨F, hFc, hFΨ, hFdev⟩ := PieceLift.exists_glue hp hlocdev (fun x => γ (dev₀ x)) Ψ hdevΨ
    hhex htri
  have hcomp : IsLocalHomeomorph (dev ∘ F) := by
    rw [show dev ∘ F = γ.toHomeomorph ∘ dev₀ from funext hFdev]
    exact γ.toHomeomorph.isLocalHomeomorph.comp hloc₀
  have hFl : IsLocalHomeomorph F := hcomp.of_comp hlocdev hFc
  -- equivariance from one point
  have hequiv : ∀ (φ : deckTransformations p) x, F (φ.1 x) = φ.1 (F x) := by
    intro φ
    obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
    obtain ⟨L, -⟩ := PieceLift.exists_toMap_eq hp e₀
    obtain ⟨i₁, hi₁, -⟩ := P.exists_isIndex L (k := 0) (l := 1) (by decide)
    obtain ⟨i₂, hi₂, -⟩ := P.exists_isIndex L (k := 0) (l := 2) (by decide)
    obtain ⟨q, -, -, hd⟩ := (hP L).side 0 1 (by decide)
    have hmoved : ∀ {k l i}, k ≠ l → P.IsIndex L k l i →
        infDist (deckHom h φ⁻¹ (x₀ (φ • L))) (K i).carrier ≤ (K i).radius (1 / 20) + 130 := by
      intro k l i hkl hi
      obtain ⟨j, hj, ho, hin, hconj⟩ := hperm φ i
      have hj' : P.IsIndex (φ • L) k l j := by
        unfold Periphery.IsIndex
        rw [PieceLift.meridian_smul_lift]
        rcases hi with hi | hi <;> rw [hi] <;> rcases hconj with hc | hc
        · exact Or.inl hc
        · exact Or.inr hc
        · exact Or.inr (by rw [← conj_inv, hc])
        · exact Or.inl (by rw [← conj_inv, hc, inv_inv])
      have h1 := (hP (φ • L)).centre k l j hkl hj'
      rw [hj, EndData.radius, ho, hin, ← EndData.radius] at h1
      rwa [← infDist_image (deckHom h φ).isometry, map_inv, IsometryEquiv.apply_inv_self]
    have hpt : φ⁻¹.1 (Ψ (φ • L) q) = Ψ L q := by
      refine (hP L).eq_of_near hdev hR (Periphery.IsIndex.ne_of_common (by decide) (by decide) (by decide)
        hi₁ hi₂) ((hP L).centre _ _ _ (by decide) hi₁) ((hP L).centre _ _ _ (by decide) hi₂)
        (hmoved (by decide) hi₁) (hmoved (by decide) hi₂) hd ?_ fun hd' => ?_
      · rw [hρ, hdevΨ, hdevΨ, PieceLift.smul_toMap, hρ₀, ← IsometryEquiv.mul_apply γ, hγ φ,
          IsometryEquiv.mul_apply, map_inv, IsometryEquiv.inv_apply_self]
      · rw [hρ, hR.equivariant, (ρ φ⁻¹).dist_eq] at hd'
        refine le_trans (le_of_eq ?_) (hnear _ q hd')
        rw [show ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (φ⁻¹.1 (Ψ (φ • L) q)) =
          deckHom h φ⁻¹ (c (Ψ (φ • L) q)) from (deckHom_coe h _ _).symm]
        exact (deckHom h φ⁻¹).dist_eq _ _
    have hsep : IsSeparatedMap dev := fun x y _ hne => t2_separation hne
    refine congrFun (hsep.eq_of_comp_eq hlocdev.isLocallyInjective
      (g₁ := F ∘ φ.1) (g₂ := φ.1 ∘ F) (hFc.comp φ.1.continuous) (φ.1.continuous.comp hFc)
      (funext fun x => ?_) (L.toMap q) ?_)
    · show dev (F (φ.1 x)) = dev (φ.1 (F x))
      rw [hFdev, hρ, hFdev, hρ₀, ← IsometryEquiv.mul_apply γ, hγ φ, IsometryEquiv.mul_apply]
    · show F (φ.1 (L.toMap q)) = φ.1 (F (L.toMap q))
      rw [← PieceLift.smul_toMap, hFΨ, hFΨ, ← hpt]
      exact (φ.1.apply_symm_apply _).symm
  -- properness
  let _ : MetricSpace D.Complement :=
    (isOpenEmbedding_smoothInclusion e).isEmbedding.comapMetricSpace _
  have hF : ∀ (L : D.PieceLift p) k l, k ≠ l → ∀ q,
      √(Hyperbolic.Turnover.pairLevel ((B.tet L.vertex).unitNormal k)
          ((B.tet L.vertex).unitNormal l)
          (UpperHalfSpace.sheetVector (B.chart L.vertex q))) < 1 / 20 →
      liftEDist (smoothInclusion e ∘ p) (F (L.toMap q))
          ((PieceLift.meridian hp L k l).1 (F (L.toMap q))) ≤
        ENNReal.ofReal (2 * √(Hyperbolic.Turnover.pairLevel ((B.tet L.vertex).unitNormal k)
          ((B.tet L.vertex).unitNormal l) (UpperHalfSpace.sheetVector (B.chart L.vertex q)))) :=
    fun L k l hkl q hq => by
      rw [hFΨ]
      exact (hP L).level q k l hkl hq
  have hhomeo : IsHomeomorph F :=
    exists_homeomorph_of_equivariant hp hsurj hFl (fun φ hφ x => hequiv ⟨φ, hφ⟩ x)
      fun u y hu => PieceLift.exists_subseq_tendsto hp h
        (isOpenEmbedding_smoothInclusion e).continuous hsurj B
        (fun L k l hkl => P.meridian_ne_one L hkl) hF hequiv hu
  exact ⟨hhomeo.homeomorph F, hequiv, hFdev⟩

end FundamentalShadowLink
