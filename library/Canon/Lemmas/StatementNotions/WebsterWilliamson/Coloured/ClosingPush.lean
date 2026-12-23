import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedImages

/-!
# Direct images and the classes of Koszul cycles

Direct images for the common zeros of coordinates respect the Koszul cycles with their classes in
the extension groups of the cube of zeros.

## Main definitions

* `WebsterWilliamson.QuotientStack.weightPush`: the direct image on the part of one weight.

## Main results

* `WebsterWilliamson.QuotientStack.push_mem_zeroClasses`
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} {N : ℕ} {θ : Fin N → Character S}
  (I : Finset (Fin N))

/-- The Thom isomorphism respects products with Euler classes. -/
theorem cubeThom_comp_euler {m : ℕ} (ξ : Fin m → Character S) {b b' b₁ b₁' : ℤ} {r r' r₁ r₁' : ℕ}
    (hb : b + I.card = b') (hr : r + 2 * I.card = r') (hb₁ : b + m = b₁) (hr₁ : r + 2 * m = r₁)
    (hb₁' : b₁ + I.card = b₁') (hr₁' : r₁ + 2 * I.card = r₁') (hb' : b' + m = b₁')
    (hr' : r' + 2 * m = r₁') (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
      (regularSheaf S F ℓ) (constantSheaf F ℓ ∅ b) r) :
    cubeThom c θ I hb₁' hr₁' (y.comp (c.euler ξ hb₁) hr₁) =
      (cubeThom c θ I hb hr y).comp
        (c.euler (fun i ↦ (ξ i).pullback (lineSum.projection θ)) hb') hr' := by
  induction m generalizing b₁ b₁' r₁ r₁' with
  | zero =>
    obtain rfl : b = b₁ := by simpa using hb₁
    obtain rfl : b' = b₁' := by simpa using hb'
    subst hr₁ hr'
    exact (congrArg (cubeThom c θ I hb hr) (Ext.comp_mk₀_id y)).trans (Ext.comp_mk₀_id _).symm
  | succ m ih =>
    have h₃ : b + m + I.card = b' + m := by omega
    have h₄ : r + 2 * m + 2 * I.card = r' + 2 * m := by omega
    have h₁ := ih (ξ ∘ Fin.castSucc) rfl rfl h₃ h₄ rfl rfl
    have hb₂ : b + m + 1 = b₁ := by rw [← hb₁]; push_cast; ring
    have hb₂' : b' + m + 1 = b₁' := by rw [← hb']; push_cast; ring
    rw [c.euler_succ ξ hb₁ rfl hb₂, c.euler_succ _ hb' rfl hb₂']
    rw [← Ext.comp_assoc y _ _ rfl _ (by omega),
      ← Ext.comp_assoc (cubeThom c θ I hb hr y) _ _ rfl _ (by omega)]
    refine (cubeThom_comp_chern c (ξ (Fin.last m)) h₃ h₄ hb₂ (by omega) hb₁' hr₁' hb₂'
      (by omega) _).trans ?_
    exact congrArg (Ext.comp · _ _) h₁

section Image

variable {b₀ b : ℤ} {ε l n p m : ℕ} (hl : 2 * b = 2 * b₀ + l + ε) {P : OpenPart S}
  (D : P.Coordinates m) {θ₀ : Fin N → Character (Weil.openSubstack P)}
  {hθ : ∀ s, (θ s).pullback P.inclusion = θ₀ s}
  (hΨ : (lineSum.map P.inclusion hθ).IsSmooth)

theorem thomSum_gysinSum_pullSum (hp : n + m = p) (hb : b + n + m = b + p)
    (hn : l + (2 * n + ε) + 2 * m = l + (2 * p + ε)) (z : ⨁ r, Piece F ℓ S b₀ 0 r) :
    thomSum c θ hl p I (c.gysinSum D b₀ 0 (pullSum F ℓ P.isSmooth_inclusion b₀ 0 z)) =
      (thomSum c θ hl n I z).comp
        (c.euler (fun i ↦ (D.inflate (D.weight i)).pullback (lineSum.projection θ)) hb) hn := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, Ext.zero_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, Ext.add_comp, hx, hy]
  | of r x =>
    change thomSum c θ hl p I (c.gysinSum D b₀ 0 (pullSum F ℓ P.isSmooth_inclusion b₀ 0
      (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) r x))) = (thomSum c θ hl n I
        (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b₀ 0) r x)).comp _ hn
    rw [pullSum_lof, c.gysinSum_lof D b₀ 0 rfl, c.gysinPiece_pullPiece]
    by_cases h : b₀ + r + I.card = b + n
    · rw [thomSum_lof c hl p (by push_cast; omega), thomSum_lof c hl n h]
      exact cubeThom_comp_euler c I _ _ _ (by push_cast; ring) (by ring) _ _ hb hn x
    · rw [thomSum_lof_of_ne c hl p (by push_cast; omega), thomSum_lof_of_ne c hl n h, Ext.zero_comp]

theorem image_thomSum_pullSum (hb : b + n + m = b + p)
    (hn : l + (2 * n + ε) + 2 * m = l + (2 * p + ε)) (z : ⨁ r, Piece F ℓ S b₀ 0 r) :
    (extLift ℤ_[ℓ] (inverseImage hΨ ℤ_[ℓ]) ((zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).app I).symm
      (constantIso F hΨ ℓ (b + n)) (constantRestriction F ℓ (Set.empty_subset _) _)
        (lineSum.bijective_mapExtAddHom_map hΨ
          (D.comp (lineSum.isAffineBundle_projection _).isSmooth).containsZeros _ _) _
            (thomSum c θ₀ hl n I (pullSum F ℓ P.isSmooth_inclusion b₀ 0 z))).comp
              (c.zerosClass (D.comp (lineSum.isAffineBundle_projection _).isSmooth) hb) hn =
      (thomSum c θ hl n I z).comp
        (c.euler (fun i ↦ (D.inflate (D.weight i)).pullback (lineSum.projection θ)) hb) hn := by
  have h₁ := extMap_eq_mk₀_comp ℤ_[ℓ] (P := inverseImage hΨ ℤ_[ℓ])
    ((zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).app I).symm (constantIso F hΨ ℓ (b + n))
      (thomSum c θ hl n I z)
  have h₂ : thomSum c θ₀ hl n I (pullSum F ℓ P.isSmooth_inclusion b₀ 0 z) = _ :=
    LinearMap.congr_fun (thomSum_comp_pullSum c hl P.isSmooth_inclusion hΨ I) z
  have h₃ := h₂.trans h₁.symm
  rw [h₃, extLift_extMap, Ext.comp_assoc_of_second_deg_zero, c.comp_zerosClass]
  rfl

/-- The Thom isomorphism respects direct images. -/
theorem thomSum_gysinSum (hs : Function.Surjective (pullSum F ℓ P.isSmooth_inclusion b₀ 0))
    (hp : n + m = p) (hb : b + n + m = b + p) (hn : l + (2 * n + ε) + 2 * m = l + (2 * p + ε))
    (y : ⨁ r, Piece F ℓ (Weil.openSubstack P) b₀ 0 r) :
    thomSum c θ hl p I (c.gysinSum D b₀ 0 y) = (extLift ℤ_[ℓ] (inverseImage hΨ ℤ_[ℓ])
      ((zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).app I).symm (constantIso F hΨ ℓ (b + n))
        (constantRestriction F ℓ (Set.empty_subset _) _) (lineSum.bijective_mapExtAddHom_map hΨ
          (D.comp (lineSum.isAffineBundle_projection _).isSmooth).containsZeros _ _) _
            (thomSum c θ₀ hl n I y)).comp
              (c.zerosClass (D.comp (lineSum.isAffineBundle_projection _).isSmooth) hb) hn := by
  obtain ⟨z, rfl⟩ := hs y
  exact (thomSum_gysinSum_pullSum c I hl D hp hb hn z).trans
    (image_thomSum_pullSum c I hl D hΨ hb hn z).symm

end Image

section Push

variable {b₀ b : ℤ} {ε l n p m : ℕ} (hl : 2 * b = 2 * b₀ + l + ε) (hε : ε ≤ 1) {P : OpenPart S}
  (D : P.Coordinates m) (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

variable (b) in
/-- The direct image for coordinates on the part of weight `v`. -/
def weightPush (v : ℤ) : (c.weightTheory b hε K v).H (Weil.openSubstack P) →ₗ[K]
    (c.weightTheory b hε K v).H S :=
  (((c.coordinateImage b hε).push D).baseChange K).restrict fun _ ↦ apply_mem_eigenvaluePart
    (φ := ((c.frobenius b hε).baseChange K).app _) (ψ := ((c.frobenius b hε).baseChange K).app _)
      (baseChange_apply_apply (c.push_frobenius hε D))

attribute [local instance] Abelian.hasFiniteBiproducts

variable {χ χ' : Fin N → Character S} {χ₀ χ₀' : Fin N → Character (Weil.openSubstack P)}
  {hθ : ∀ s, (χ s / χ' s).pullback P.inclusion = χ₀ s / χ₀' s}
  (hΨ : (lineSum.map P.inclusion hθ).IsSmooth)

/-- Direct images respect the classes of Koszul cycles. -/
theorem push_mem_zeroClasses (hs : Function.Surjective (pullSum F ℓ P.isSmooth_inclusion b₀ 0))
    (hp : n + m = p) (hb : b + n + m = b + p) (hn : 2 * n + ε + 2 * m = 2 * p + ε)
    {x : Finset (Fin N) → (c.unitTheory b₀ K).H (Weil.openSubstack P)} {z}
    (hxz : (x, z) ∈ zeroClasses c hl K χ₀ χ₀' n) :
    ((weightPush c b₀ (Nat.zero_le 1) D K (-2 * b₀)).compLeft _ x,
      extImage ℤ_[ℓ] K (inverseImage hΨ ℤ_[ℓ])
      (constantIso F hΨ ℓ (b + n)) (constantRestriction F ℓ (Set.empty_subset _) _)
        (fun X ↦ lineSum.bijective_mapExtAddHom_map hΨ
          (D.comp (lineSum.isAffineBundle_projection _).isSmooth).containsZeros X _)
            (c.zerosClass (D.comp (lineSum.isAffineBundle_projection _).isSmooth) hb)
              (asIso (functorCyclesMap (inverseImage hΨ ℤ_[ℓ]) (vertexMap _
                (zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ).hom) (0 : ℕ))).symm hn z) ∈
      zeroClasses c hl K χ χ' p := by
  refine compLeft_mem_chainClasses_of_extImage (R := ℤ_[ℓ]) (inverseImage hΨ ℤ_[ℓ]) (by omega) hn
    rfl (zeroCubeMapIso F ℓ P.isSmooth_inclusion hΨ) _ _ _ _ (zeroCubeEnd_zeroCubeHom _ hΨ)
      (fun B y ↦ ?_) hxz
  exact baseChange_apply_apply (thomSum_gysinSum c B hl D hΨ hs hp hb (by omega)) y.1

end Push

end WebsterWilliamson.QuotientStack
