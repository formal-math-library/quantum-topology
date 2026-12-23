import Canon.Lemmas.Supergeometry.Fock.Duality
import Canon.Lemmas.Supergeometry.Fock.Universal

/-!
# Chains of points in the algebra of an identity bordism

## Main definitions

* `Fock.Bordism.targetChain`, `Fock.Bordism.targetEnds`: the points of the target of a bordism as
  chains of its pieces and of its ends.
* `Fock.Bordism.sourceEnds`: the points of the source as chains of ends.

## Main results

* `Fock.Bordism.IsGluing.glue_targetChain`, `Fock.Bordism.IsGluing.glue_sourceChain`: the
  multiplications by a chain of points are the actions of these ends.
* `Fock.Bordism.IsGluing.glue_targetChain_add_swap`: the anticommutators of such chains.
-/

open Module Function
open ExteriorAlgebra (ι)

noncomputable section

universe u

namespace Fock

attribute [local instance] sumNeg

namespace Bordism

variable {P Q R : Points.{u}}

/-- The points of the target as chains of pieces. -/
def targetChain (B : Bordism P Q) : Chain Q.Point →ₗ[ℝ] Chain B.Piece :=
  Chain.map B.target fun q => B.isEnds.map_neg (.inr q)

/-- The points of the target as chains of ends. -/
def targetEnds (B : Bordism P Q) : Chain Q.Point →ₗ[ℝ] Chain B.pieces.End :=
  Chain.map (fun q : Q.Point => (.inr q : P.Point ⊕ Q.Point)) fun _ => rfl

theorem targetEnds_of (B : Bordism P Q) (q : Q.Point) :
    B.targetEnds (.of q) = .of (.inr q : P.Point ⊕ Q.Point) :=
  Chain.map_of _ _ q

/-- The points of the source as chains of ends. -/
def sourceEnds (B : Bordism P Q) : Chain P.Point →ₗ[ℝ] Chain B.pieces.End :=
  Chain.map (fun p : P.Point => (.inl p : P.Point ⊕ Q.Point)) fun _ => rfl

theorem sourceEnds_of (B : Bordism P Q) (p : P.Point) :
    B.sourceEnds (.of p) = .of (.inl p : P.Point ⊕ Q.Point) :=
  Chain.map_of _ _ p

theorem fst_pair_targetEnds (B : Bordism P Q) (c : Chain Q.Point) :
    (B.pieces.isEnds.pair (B.targetEnds c)).1 = B.targetChain c :=
  LinearMap.congr_fun (Chain.hom_ext fun q =>
    ((congrArg (fun u => (B.pieces.isEnds.pair u).1) (B.targetEnds_of q)).trans
      (congrArg Prod.fst (IsEnds.pair_of _ _))).trans (Chain.map_of _ _ q).symm :
        (.fst ℝ _ _ ∘ₗ B.pieces.isEnds.pair) ∘ₗ B.targetEnds = B.targetChain) c

namespace IsGluing

variable {B : Bordism P Q} {I : Bordism Q Q}

theorem glue_targetChain {l : I.Piece → B.Piece} {r : B.Piece → B.Piece} (h : IsGluing I B B l r)
    (hr : ∀ x, r x = x) (c : Chain Q.Point) (z : B.Space) :
    h.glue (I.pieces.toSpace (ι ℝ (I.targetChain c))) z =
      B.pieces.isEnds.act (B.targetEnds c) z := by
  refine LinearMap.congr_fun (Chain.hom_ext fun q => ?_ :
    h.glue.flip z ∘ₗ I.pieces.toSpace ∘ₗ ι ℝ ∘ₗ I.targetChain =
      LinearMap.applyₗ z ∘ₗ B.pieces.isEnds.action ∘ₗ B.targetEnds) c
  have h₁ : I.targetChain (.of q) = .of (I.target q) := Chain.map_of _ _ q
  refine (congrArg (fun c => h.glue (I.pieces.toSpace (ι ℝ c)) z) h₁).trans
    ((h.glue_target_left hr q z).trans ?_)
  exact (congrArg (B.pieces.isEnds.act · z) (B.targetEnds_of q)).symm

theorem glue_sourceChain {I : Bordism P P} {l : B.Piece → B.Piece} {r : I.Piece → B.Piece}
    (h : IsGluing B I B l r) (hl : ∀ x, l x = x) (c : Chain P.Point) (z : B.Space) :
    h.glue z (I.pieces.toSpace (ι ℝ (I.targetChain c))) =
      B.pieces.isEnds.act (B.sourceEnds c) (B.pieces.parity z) := by
  refine LinearMap.congr_fun (Chain.hom_ext fun p => ?_ :
    h.glue z ∘ₗ I.pieces.toSpace ∘ₗ ι ℝ ∘ₗ I.targetChain =
      LinearMap.applyₗ (B.pieces.parity z) ∘ₗ B.pieces.isEnds.action ∘ₗ B.sourceEnds) c
  have h₁ : I.targetChain (.of p) = .of (I.target p) := Chain.map_of _ _ p
  refine (congrArg (fun c => h.glue z (I.pieces.toSpace (ι ℝ c))) h₁).trans
    ((h.glue_target_right hl p z).trans ?_)
  exact (congrArg (B.pieces.isEnds.act · _) (B.sourceEnds_of p)).symm

/-- The anticommutators of the elements that belong to chains of points. -/
theorem glue_targetChain_add_swap {l r : I.Piece → I.Piece} (h : IsGluing I I I l r)
    (hr : ∀ x, r x = x) {c : Chain Q.Point} {f : Dual ℝ (Chain Q.Point)}
    (hf : ∀ q, f (.of q) = -2 * Q.sign q * Chain.coeff q c) (c' : Chain Q.Point) :
    h.glue (I.pieces.toSpace (ι ℝ (I.targetChain c))) (I.pieces.toSpace (ι ℝ (I.targetChain c'))) +
      h.glue (I.pieces.toSpace (ι ℝ (I.targetChain c'))) (I.pieces.toSpace (ι ℝ (I.targetChain c)))
        = f c' • I.pieces.toSpace 1 := by
  have key (c : Chain Q.Point) : I.pieces.toSpace (ι ℝ (I.targetChain c)) =
      I.pieces.isEnds.act (I.targetEnds c) (I.pieces.toSpace 1) := by
    refine LinearMap.congr_fun (Chain.hom_ext fun q => ?_ :
      I.pieces.toSpace ∘ₗ ι ℝ ∘ₗ I.targetChain =
        LinearMap.applyₗ (I.pieces.toSpace 1) ∘ₗ I.pieces.isEnds.action ∘ₗ I.targetEnds) c
    have h₁ : I.targetChain (.of q) = .of (I.target q) := Chain.map_of _ _ q
    exact (congrArg (fun c => I.pieces.toSpace (ι ℝ c)) h₁).trans ((I.actTarget_one q).symm.trans
      (congrArg (fun u => I.pieces.isEnds.act u (I.pieces.toSpace 1)) (I.targetEnds_of q)).symm)
  rw [h.glue_targetChain hr, h.glue_targetChain hr, key, key]
  let a := I.pieces.isEnds.action ∘ₗ I.targetEnds
  let z := I.pieces.toSpace 1
  refine LinearMap.congr_fun (Chain.hom_ext fun q => ?_ :
    a c ∘ₗ LinearMap.applyₗ z ∘ₗ a + LinearMap.applyₗ (a c z) ∘ₗ a = f.smulRight z) c'
  have h₁ := I.pieces.isEnds.act_act (I.targetEnds c) (.inr q : Q.Point ⊕ Q.Point) z
  have h₂ : Chain.coeff (.inr q : Q.Point ⊕ Q.Point) (I.targetEnds c) = Chain.coeff q c :=
    Chain.coeff_map _ Sum.inr_injective q c
  have h₃ : a (.of q) = _ := congrArg I.pieces.isEnds.act (I.targetEnds_of q)
  change a c (a (.of q) z) + a (.of q) (a c z) = f (.of q) • z
  rw [h₃, hf]
  refine (congrArg (· + _) h₁).trans ((sub_add_cancel _ _).trans (congrArg (· • z) ?_))
  exact (congrArg (fun x => -(2 * Q.sign q * x)) h₂).trans (by ring)

end IsGluing

end Bordism

end Fock

end
