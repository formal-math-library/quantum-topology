import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingPull

/-!
# Inverse images and products of the classes of Koszul cycles

Inverse images, and products with the Chern classes of characters, respect the Koszul cycles with
their classes in the extension groups of the cube of zeros.

## Main results

* `WebsterWilliamson.QuotientStack.pull_mem_zeroClasses`: inverse images.
* `WebsterWilliamson.QuotientStack.mul_mem_zeroClasses`: products.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S S' U U' : QuotientStack k} {N : ℕ} {b₀ b : ℤ}
  {ε l n : ℕ} (hl : 2 * b = 2 * b₀ + l + ε)

section Thom

variable {θ : Fin N → Character S} {θ' : Fin N → Character S'} {ψ : Map S S'} (hψ : ψ.IsSmooth)
  {hθ : ∀ i, (θ' i).pullback ψ = θ i} (hΨ : (lineSum.map ψ hθ).IsSmooth) (I : Finset (Fin N))

/-- The Thom isomorphism respects inverse images. -/
theorem cubeThom_pull {b b' : ℤ} {m m' : ℕ} (hb : b + I.card = b') (hm : m + 2 * I.card = m')
    (y : Ext (C := Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S' F ℓ)
      (constantSheaf F ℓ ∅ b) m) :
    cubeThom c θ I hb hm (extMap ℤ_[ℓ] (inverseImage hψ ℤ_[ℓ]) (regularIso F hψ ℓ)
      (constantIso F hψ ℓ b) m y) = (Ext.mk₀ ((zeroCubeHom F ℓ hψ hΨ).app I)).comp
        (extMap ℤ_[ℓ] (inverseImage hΨ ℤ_[ℓ]) (.refl _) (constantIso F hΨ ℓ b') m'
          (cubeThom c θ' I hb hm y)) (zero_add m') := by
  exact .trans (congrArg (cubeThom c θ I hb hm) (extMap_eq_mk₀_comp _ _ _ y))
    (lineSum.zerosHom_comp_thomAt c (lineSum.isAffineBundle_projection θ).isSmooth I
      (lineSum.smoothGerbe θ) (lineSum.isAffineBundle_projection θ').isSmooth @hψ @hΨ
        (regularIso F hψ ℓ).inv (lineSum.smoothGerbe θ') hb hm y).symm

variable (n) in
/-- The inverse image of the extensions of the parts of the cube. -/
def zeroPull : Ext (C := Sheaf (etaleTopology (lineSum θ') F) (ModuleCat.{0} ℤ_[ℓ]))
      ((zeroCube F ℓ θ').obj I) (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
    Ext (C := Sheaf (etaleTopology (lineSum θ) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((zeroCube F ℓ θ).obj I) (constantSheaf F ℓ ∅ b) n :=
  (Ext.mk₀ ((zeroCubeHom F ℓ hψ hΨ).app I)).precompOfLinear ℤ_[ℓ] _ (zero_add n) ∘ₗ
    extMap ℤ_[ℓ] (inverseImage hΨ ℤ_[ℓ]) (.refl _) (constantIso F hΨ ℓ b) n

theorem thomSum_comp_pullSum : thomSum c θ hl n I ∘ₗ pullSum F ℓ hψ b₀ 0 =
    zeroPull _ hψ hΨ I ∘ₗ thomSum c θ' hl n I := by
  refine DirectSum.linearMap_ext _ fun m ↦ LinearMap.ext fun x ↦ ?_
  change thomSum c θ hl n I (pullSum F ℓ hψ b₀ 0 (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S' b₀ 0) m x)) =
    zeroPull _ hψ hΨ I (thomSum c θ' hl n I (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S' b₀ 0) m x))
  rw [pullSum_lof]
  by_cases h : b₀ + m + I.card = b + n
  · rw [thomSum_lof c hl n h, thomSum_lof c hl n h]
    exact cubeThom_pull c hψ hΨ I _ _ x
  · rw [thomSum_lof_of_ne c hl n h, thomSum_lof_of_ne c hl n h, map_zero]

end Thom

section Pull

variable (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] {χ χ' : Fin N → Character S}
  {ξ ξ' : Fin N → Character S'} {ψ : Map S S'} (hψ : ψ.IsSmooth)
  {hξ : ∀ s, (ξ s / ξ' s).pullback ψ = χ s / χ' s} (hΨ : (lineSum.map ψ hξ).IsSmooth)

theorem pull_mem_zeroClasses {x : Finset (Fin N) → (c.unitTheory b₀ K).H S'} {z}
    (h : (x, z) ∈ zeroClasses c hl K ξ ξ' n) : (((c.unitTheory b₀ K).pull hψ).compLeft _ x,
      extPull (inverseImage hΨ ℤ_[ℓ]) ℤ_[ℓ] K (Ext.mk₀ (constantIso F hΨ ℓ (b + n)).hom)
        (functorCyclesMap _ (vertexMap _ (zeroCubeHom F ℓ hψ hΨ)) (0 : ℕ)) (add_zero _) z) ∈
          zeroClasses c hl K χ χ' n := by
  refine compLeft_mem_chainClasses_of_extPull (R := ℤ_[ℓ]) (inverseImage hΨ ℤ_[ℓ]) (add_zero _)
    (add_zero _) rfl (zeroCubeHom F ℓ hψ hΨ) (Ext.mk₀ (constantIso F hΨ ℓ (b + n)).hom)
    (zeroCubeEnd_zeroCubeHom hψ hΨ) (fun B y ↦ ?_) h
  rw [extPull_mk₀]
  have h₁ := congr(($(thomSum_comp_pullSum (n := n) c hl hψ hΨ B)).baseChange K y.1)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h₁
  exact h₁

end Pull

section Mul

variable {K : Type} [Field K] [CharZero K] [Algebra ℤ_[ℓ] K] {φ : Map U S}
  {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ')

omit [IsAlgClosed F] in
/-- The classes where the characters agree respect products with Chern classes. -/
theorem classMap_comp_chern {η : Character S} {η' : Character U} (hη : ∀ (A : Type) [CommRing A]
      [Algebra k A] (g : U.Group A), η.value A (φ.onGroup A g) = η'.value A g)
    (hb : b + n + 1 = b + (n + 1 : ℕ)) (hn : 2 * n + ε + 2 = 2 * (n + 1) + ε) (z : Ext
      (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
        (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)) :
    h.classMap F ℓ b ε (n + 1) (z.comp (c.chern (η.pullback (lineSum.projection _)) hb) hn) =
      c.mulPiece η' n (h.classMap F ℓ b ε n z) := by
  have key {X X'} {e : (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).obj X ≅ X'} {m m' : ℕ} {b b' : ℤ}
      (hb : b + 1 = b') (hm : m + 2 = m')
      (x : Ext (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
        X (constantSheaf F ℓ ∅ b) m) :
      extMap ℤ_[ℓ] (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]) e
        (constantIso F h.isSmooth_toLineSum ℓ b') m' (x.comp (c.chern (η.pullback
          (lineSum.projection fun s ↦ χ s / χ' s)) hb) hm) =
        (extMap ℤ_[ℓ] (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]) e
          (constantIso F h.isSmooth_toLineSum ℓ b) m x).comp (c.chern η' hb) hm := by
    subst hm
    exact extMap_comp_chern h.isSmooth_toLineSum e c hη hb x
  exact key _ hn z

variable (K) in
/-- Products with Chern classes respect the classes of Koszul cycles. -/
theorem mul_mem_zeroClasses (η : Character S) (hb : b + n + 1 = b + (n + 1 : ℕ))
    (hn : 2 * n + ε + 2 = 2 * (n + 1) + ε) {x : Finset (Fin N) → (c.unitTheory b₀ K).H S} {z}
    (hxz : (x, z) ∈ zeroClasses c hl K χ χ' n) : (((c.unitTheory b₀ K).mul η).compLeft _ x,
      extPost ℤ_[ℓ] K _ (c.chern (η.pullback (lineSum.projection _)) hb) hn z) ∈
        zeroClasses c hl K χ χ' (n + 1) := by
  refine compLeft_mem_chainClasses_of_extPost (R := ℤ_[ℓ]) _ hn (by ring) rfl (fun B y ↦ ?_) hxz
  exact baseChange_apply_apply (thomSum_mulSum c hl n η hb (by ring)) y.1

end Mul

end WebsterWilliamson.QuotientStack
