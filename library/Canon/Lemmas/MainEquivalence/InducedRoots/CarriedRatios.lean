import Canon.Lemmas.SatakeTheory.HeckeAssembly.RatioSquares
import Canon.MainEquivalence.InducedRoots

/-!
# Products of ratios of lines along squares of chains

## Main results

* `MainEquivalence.exists_carriedRatio`: the ratios of a line along a map of chains on the curve.
* `MainEquivalence.span_image2_tensorRatio`, `MainEquivalence.carries_tensorRatio`: products of the
  ratios of two lines span those of the product of the lines, and are carried by maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open scoped TensorProduct

namespace MainEquivalence

/-- Products of maps span the maps of products of finite projective modules. -/
theorem span_image2_tensorMap {R M N P Q : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]
    {S : Set (M →ₗ[R] P)} {T : Set (N →ₗ[R] Q)} (hS : Submodule.span R S = ⊤)
    (hT : Submodule.span R T = ⊤) :
    Submodule.span R (Set.image2 (fun c d => TensorProduct.map c d) S T) = ⊤ := by
  have h := congrArg (Submodule.map (homTensorHomEquiv R M N P Q).toLinearMap)
    (Submodule.map₂_span_span R (TensorProduct.mk R (M →ₗ[R] P) (N →ₗ[R] Q)) S T)
  rw [hS, hT, TensorProduct.map₂_mk_top_top_eq_top, Submodule.map_top, LinearEquiv.range,
    Submodule.map_span, Set.image_image2] at h
  rw [h]
  congr 1
  ext
  simp

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The ratios of a line along a map of chains on the curve. -/
theorem exists_carriedRatio (L : StackLine (bunStack X (hopfGroup k H))) (f : CrossChain A B)
    (f' : CrossChain A' B') (a : A ⟶ A') {n m : ChainNode B.chain.operation}
    {n' m' : ChainNode B'.chain.operation} {hn : n.punctured = ∅} {hm : m.punctured = ∅}
    {hn' : n'.punctured = ∅} {hm' : m'.punctured = ∅}
    (h₀ : (f.cut n hn).1 ≤ (f'.cut n' hn').1.lift (GlobalChain.Hom.operation a))
    (h₁ : (f.cut m hm).1 ≤ (f'.cut m' hm').1.lift (GlobalChain.Hom.operation a)) :
    ∃ t : f.LineRatio L n m hn hm →ₛₗ[(GlobalChain.Hom.map a).hom.toRingHom]
        f'.LineRatio L n' m' hn' hm', Submodule.span A'.algebra (Set.range t) = ⊤ ∧
      ∀ c : f.LineRatio L n m hn hm,
        L.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) c (t c) := by
  have : Module.Invertible A.algebra (f.cutLine L n hn) := L.invertible (f.cutPoint n hn)
  have : Module.Invertible A'.algebra (f'.cutLine L n' hn') := L.invertible (f'.cutPoint n' hn')
  let l₀ := HeckeAssembly.lineRatioMap L f f' a h₀
  let l₁ := HeckeAssembly.lineRatioMap L f f' a h₁
  have s₀ : Submodule.span A'.algebra (Set.range l₀) = ⊤ :=
    L.span_range_map (GlobalChain.cutMap a h₀)
  have s₁ : Submodule.span A'.algebra (Set.range l₁) = ⊤ :=
    L.span_range_map (GlobalChain.cutMap a h₁)
  exact ⟨transfer s₀ l₁, span_range_transfer s₀ s₁, fun c x => transfer_apply s₀ l₁ c x⟩

/-- Products of ratios span. -/
theorem span_image2_tensorRatio {L R : StackLine (bunStack X (hopfGroup k H))} (f : CrossChain A B)
    {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅} {hn' : n'.punctured = ∅}
    {S : Set (f.LineRatio L n n' hn hn')} {T : Set (f.LineRatio R n n' hn hn')}
    (hS : Submodule.span A.algebra S = ⊤) (hT : Submodule.span A.algebra T = ⊤) :
    Submodule.span A.algebra (Set.image2 (tensorRatio f) S T) = ⊤ := by
  have : Module.Invertible A.algebra (f.cutLine L n hn) := L.invertible (f.cutPoint n hn)
  have : Module.Invertible A.algebra (f.cutLine R n hn) := R.invertible (f.cutPoint n hn)
  exact span_image2_tensorMap hS hT

/-- Products of ratios are carried. -/
theorem carries_tensorRatio {L R : StackLine (bunStack X (hopfGroup k H))} {f : CrossChain A B}
    {f' : CrossChain A' B'} {a : A ⟶ A'} {n m : ChainNode B.chain.operation}
    {n' m' : ChainNode B'.chain.operation} {hn : n.punctured = ∅} {hm : m.punctured = ∅}
    {hn' : n'.punctured = ∅} {hm' : m'.punctured = ∅}
    {h₀ : (f.cut n hn).1 ≤ (f'.cut n' hn').1.lift (GlobalChain.Hom.operation a)}
    {h₁ : (f.cut m hm).1 ≤ (f'.cut m' hm').1.lift (GlobalChain.Hom.operation a)}
    {c : f.LineRatio L n m hn hm} {c' : f'.LineRatio L n' m' hn' hm'}
    (hc : L.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) c c')
    {r : f.LineRatio R n m hn hm} {r' : f'.LineRatio R n' m' hn' hm'}
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r') :
    (L.tensor R).Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁)
      (tensorRatio f c r) (tensorRatio f' c' r') := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
  | tmul x y => exact congrArg₂ (TensorProduct.tmul A'.algebra) (hc x) (hr y)
  | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

/-- Nodes under a square of chains. -/
theorem cut_le_of_square {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'}
    (e : f.postcomp h = f'.precomp a) {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : n'.support.Nonempty) (hp : n.punctured = ∅) (hp' : n'.punctured = ∅) :
    (f.cut n hp).1 ≤ (f'.cut n' hp').1.lift (GlobalChain.Hom.operation a) :=
  ((f.operation.lift_mono (B.node_mono hn) (B.node_support_nonempty (hs.image _))).trans
    ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node n')).trans
      (congrArg f.operation.lift (ColourChain.node_lift h n').symm)).ge).trans
    ((congrArg (fun g => CrossMap.lift g (B'.node n')) (congrArg CrossChain.operation e)).trans
      (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node n'))).le

end MainEquivalence
