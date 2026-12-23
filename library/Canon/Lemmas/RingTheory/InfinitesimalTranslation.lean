/-
Infinitesimal translations of a commutative bialgebra with a Poisson bracket.
-/
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.RingTheory.Poisson.DeformationQuantization

/-!
# Infinitesimal translations

Let `S` be a commutative algebra with a point `ε`, a map `π : S → V` that is a derivation at `ε`
and a comultiplication `Δ` with counit `ε`. A functional `v` of `V` gives the derivation
`(1 ⊗ v π) Δ` of `S`.

## Main definitions

* `InfinitesimalTranslation.translation`: this derivation.
* `InfinitesimalTranslation.cobracketOf`: the skew part of the quadratic part of `Δ`.

## Main results

* `InfinitesimalTranslation.translation_translation_sub`: the commutator of two translations is
  the translation by their pairing with the cobracket.
* `InfinitesimalTranslation.translation_bracket`: a translation of a bracket, when `Δ` is a
  Poisson map.
* `InfinitesimalTranslation.cobracketOf_bracket`: the cobracket is a cocycle for the bracket.
-/

noncomputable section

open TensorProduct

namespace InfinitesimalTranslation

variable {K S V : Type*} [Field K] [CommRing S] [Algebra K S] [AddCommGroup V] [Module K V]

/-- The contraction `a ⊗ b ↦ χ b • a`. -/
def contractRight (χ : S →ₗ[K] K) : S ⊗[K] S →ₗ[K] S :=
  (TensorProduct.rid K S).toLinearMap ∘ₗ χ.lTensor S

/-- The contraction `a ⊗ b ↦ χ a • b`. -/
def contractLeft (χ : S →ₗ[K] K) : S ⊗[K] S →ₗ[K] S :=
  (TensorProduct.lid K S).toLinearMap ∘ₗ χ.rTensor S

@[simp]
theorem contractRight_tmul (χ : S →ₗ[K] K) (a b : S) : contractRight χ (a ⊗ₜ b) = χ b • a := by
  simp [contractRight]

@[simp]
theorem contractLeft_tmul (χ : S →ₗ[K] K) (a b : S) : contractLeft χ (a ⊗ₜ b) = χ a • b := by
  simp [contractLeft]

variable {ε : S →ₐ[K] K} {π : S →ₗ[K] V}
  (hπ : ∀ f g, π (f * g) = ε f • π g + ε g • π f)

include hπ in
/-- A tangent functional contracts a product by the product rule. -/
theorem contractRight_comp_mul (v : V →ₗ[K] K) (X Y : S ⊗[K] S) :
    contractRight (v ∘ₗ π) (X * Y) =
      contractRight ε.toLinearMap X * contractRight (v ∘ₗ π) Y +
        contractRight ε.toLinearMap Y * contractRight (v ∘ₗ π) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' h h' => rw [add_mul, map_add, h, h', map_add, map_add]; ring
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' => rw [mul_add, map_add, h, h', map_add, map_add]; ring
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contractRight_tmul, LinearMap.comp_apply,
        hπ, map_add, map_smul, smul_eq_mul, AlgHom.toLinearMap_apply, smul_mul_smul_comm]
      rw [add_smul, mul_comm a c]

variable (Δ : S →ₐ[K] S ⊗[K] S) (hε : ∀ f, contractRight ε.toLinearMap (Δ f) = f)

/-- The infinitesimal translation by a functional of the cotangent space. -/
def translation (hπ : ∀ f g, π (f * g) = ε f • π g + ε g • π f)
    (hε : ∀ f, contractRight ε.toLinearMap (Δ f) = f) (v : V →ₗ[K] K) : Derivation K S S :=
  Derivation.mk' (contractRight (v ∘ₗ π) ∘ₗ Δ.toLinearMap) fun f g => by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, contractRight_comp_mul hπ,
      hε, hε]
    simp

theorem translation_apply (v : V →ₗ[K] K) (f : S) :
    translation Δ hπ hε v f = contractRight (v ∘ₗ π) (Δ f) :=
  rfl

variable (hε' : ∀ f, contractLeft ε.toLinearMap (Δ f) = f)

include hε' in
/-- The value of a translation at the point is the functional. -/
theorem apply_translation (v : V →ₗ[K] K) (f : S) :
    ε (translation Δ hπ hε v f) = v (π f) := by
  have h : ∀ X : S ⊗[K] S, ε (contractRight (v ∘ₗ π) X) =
      v (π (contractLeft ε.toLinearMap X)) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' h h' => simp only [map_add, h, h']
    | tmul a b => simp [mul_comm]
  rw [translation_apply, h, hε']

/-- Translations are linear in the functional. -/
theorem translation_add (v v' : V →ₗ[K] K) :
    translation Δ hπ hε (v + v') = translation Δ hπ hε v + translation Δ hπ hε v' := by
  ext f
  simp [translation_apply, contractRight, LinearMap.add_comp, LinearMap.lTensor_add]

/-- Translations are linear in the functional. -/
theorem translation_smul (c : K) (v : V →ₗ[K] K) :
    translation Δ hπ hε (c • v) = c • translation Δ hπ hε v := by
  ext f
  simp [translation_apply, contractRight, LinearMap.smul_comp, LinearMap.lTensor_smul]

variable (π) in
/-- The quadratic part of `Δ`. -/
def quadraticPart : S →ₗ[K] V ⊗[K] V :=
  TensorProduct.map π π ∘ₗ Δ.toLinearMap

variable (π) in
/-- The skew part of the quadratic part of `Δ`. -/
def cobracketOf : S →ₗ[K] V ⊗[K] V :=
  quadraticPart π Δ - (TensorProduct.comm K V V).toLinearMap ∘ₗ quadraticPart π Δ

theorem cobracketOf_apply (f : S) :
    cobracketOf π Δ f =
      quadraticPart π Δ f - TensorProduct.comm K V V (quadraticPart π Δ f) :=
  rfl

include hπ hε hε' in
/-- The cobracket is a derivation at the point. -/
theorem cobracketOf_mul (f g : S) :
    cobracketOf π Δ (f * g) = ε f • cobracketOf π Δ g + ε g • cobracketOf π Δ f := by
  have h : ∀ X Y : S ⊗[K] S, TensorProduct.map π π (X * Y) =
      ε (contractRight ε.toLinearMap X) • TensorProduct.map π π Y +
        ε (contractRight ε.toLinearMap Y) • TensorProduct.map π π X +
        π (contractRight ε.toLinearMap X) ⊗ₜ π (contractLeft ε.toLinearMap Y) +
        π (contractRight ε.toLinearMap Y) ⊗ₜ π (contractLeft ε.toLinearMap X) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' h h' =>
      rw [add_mul, map_add, h, h', map_add, map_add, map_add, map_add, map_add, map_add, add_smul,
        smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' h h' =>
        rw [mul_add, map_add, h, h', map_add, map_add, map_add, map_add, map_add, map_add,
          add_smul, smul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        abel
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          contractRight_tmul, contractLeft_tmul, AlgHom.toLinearMap_apply, hπ, map_smul,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul_smul,
          smul_eq_mul]
        module
  have e : quadraticPart π Δ (f * g) = ε f • quadraticPart π Δ g + ε g • quadraticPart π Δ f +
      π f ⊗ₜ π g + π g ⊗ₜ π f := by
    simp only [quadraticPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h, hε,
      hε']
  simp only [cobracketOf_apply, e, map_add, map_smul, TensorProduct.comm_tmul]
  module

variable (hΔ : ∀ f, TensorProduct.assoc K S S S (Δ.toLinearMap.rTensor S (Δ f)) =
  Δ.toLinearMap.lTensor S (Δ f))

include hΔ in
/-- **The commutator of two translations is the translation by their pairing with the
cobracket.** -/
theorem translation_translation_sub (u v w : V →ₗ[K] K)
    (hw : ∀ f, w (π f) =
      LinearMap.mul' K K (TensorProduct.map u v (cobracketOf π Δ f))) (f : S) :
    translation Δ hπ hε u (translation Δ hπ hε v f) -
        translation Δ hπ hε v (translation Δ hπ hε u f) = translation Δ hπ hε w f := by
  have key : ∀ u v : V →ₗ[K] K, translation Δ hπ hε u (translation Δ hπ hε v f) =
      contractRight (LinearMap.mul' K K ∘ₗ TensorProduct.map u v ∘ₗ quadraticPart π Δ)
        (Δ f) := fun u v => by
    let G : S ⊗[K] (S ⊗[K] S) →ₗ[K] S := (TensorProduct.rid K S).toLinearMap ∘ₗ
      (LinearMap.mul' K K ∘ₗ TensorProduct.map u v ∘ₗ TensorProduct.map π π).lTensor S
    have h1 : ∀ X : S ⊗[K] S, translation Δ hπ hε u (contractRight (v ∘ₗ π) X) =
        G (TensorProduct.assoc K S S S (Δ.toLinearMap.rTensor S X)) := fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' h h' => simp only [map_add, h, h']
      | tmul a b =>
        simp only [contractRight_tmul, Derivation.map_smul, translation_apply,
          LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
        induction Δ a using TensorProduct.induction_on with
        | zero => simp
        | add Y Y' h h' => simp only [map_add, smul_add, TensorProduct.add_tmul, h, h']
        | tmul c d => simp [G, smul_smul, mul_comm]
    have h2 : ∀ X : S ⊗[K] S, G (Δ.toLinearMap.lTensor S X) =
        contractRight (LinearMap.mul' K K ∘ₗ TensorProduct.map u v ∘ₗ quadraticPart π Δ) X :=
      fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X X' h h' => simp only [map_add, h, h']
      | tmul a b => simp [G, quadraticPart]
    rw [translation_apply hπ Δ hε v, h1, hΔ, h2]
  have hswap : ∀ Y : V ⊗[K] V, TensorProduct.map u v (TensorProduct.comm K V V Y) =
      TensorProduct.comm K K K (TensorProduct.map v u Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' => simp only [map_add, h, h']
    | tmul a b => simp
  have hmul : ∀ Z : K ⊗[K] K, LinearMap.mul' K K (TensorProduct.comm K K K Z) =
      LinearMap.mul' K K Z := fun Z => by
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' => simp only [map_add, h, h']
    | tmul a b => simp [mul_comm]
  have e : w ∘ₗ π = LinearMap.mul' K K ∘ₗ TensorProduct.map u v ∘ₗ quadraticPart π Δ -
      LinearMap.mul' K K ∘ₗ TensorProduct.map v u ∘ₗ quadraticPart π Δ := by
    ext g
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    rw [hw, cobracketOf_apply, map_sub, map_sub, hswap, hmul]
  rw [key, key, translation_apply hπ Δ hε w, e]
  simp [contractRight, LinearMap.lTensor_sub]

section Bracket

variable (P : PoissonAlgebra K S)
  (hP : ∀ f g, Δ (P.bracket f g) = P.tensorBracket (Δ f) (Δ g))
  {L : V →ₗ[K] V →ₗ[K] V} (hL : ∀ f g, π (P.bracket f g) = L (π f) (π g))

theorem tensorBracket_tmul (a b c d : S) :
    P.tensorBracket (a ⊗ₜ b) (c ⊗ₜ d) =
      (a * c) ⊗ₜ P.bracket b d + P.bracket a c ⊗ₜ (b * d) := by
  simp [PoissonAlgebra.tensorBracket]

include hP hL in
/-- **The translation of a bracket.** -/
theorem translation_bracket {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) (v : V →ₗ[K] K)
    (f g : S) :
    translation Δ hπ hε v (P.bracket f g) =
      P.bracket (translation Δ hπ hε v f) g + P.bracket f (translation Δ hπ hε v g) +
        ∑ i, ∑ j, v (L (b i) (b j)) •
          (translation Δ hπ hε (b.coord i) f * translation Δ hπ hε (b.coord j) g) := by
  have h : ∀ X Y : S ⊗[K] S, contractRight (v ∘ₗ π) (P.tensorBracket X Y) =
      P.bracket (contractRight (v ∘ₗ π) X) (contractRight ε.toLinearMap Y) +
        P.bracket (contractRight ε.toLinearMap X) (contractRight (v ∘ₗ π) Y) +
        ∑ i, ∑ j, v (L (b i) (b j)) •
          (contractRight (b.coord i ∘ₗ π) X * contractRight (b.coord j ∘ₗ π) Y) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' h h' =>
      simp only [map_add, LinearMap.add_apply, h, h', add_mul, smul_add, Finset.sum_add_distrib]
      abel
    | tmul a a' =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' h h' =>
        simp only [map_add, h, h', mul_add, smul_add, Finset.sum_add_distrib]
        abel
      | tmul c c' =>
        have e : v (L (π a') (π c')) =
            ∑ i, ∑ j, b.coord i (π a') * b.coord j (π c') * v (L (b i) (b j)) := by
          conv_lhs => rw [← b.sum_repr (π a'), ← b.sum_repr (π c')]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Module.Basis.coord_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp only [tensorBracket_tmul, map_add, contractRight_tmul, LinearMap.comp_apply, hπ,
          hL, e, map_smul, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
          smul_mul_smul_comm, smul_smul, Finset.sum_smul]
        rw [add_smul, add_comm]
        refine congrArg₂ (· + ·) (add_comm _ _ |>.trans ?_)
          (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [mul_comm (v _)])
        rw [mul_comm (ε c'), mul_comm (ε a')]
  rw [translation_apply, hP, h, hε, hε]
  rfl

include hπ hε hε' hP hL in
/-- **The cobracket is a cocycle.** -/
theorem cobracketOf_bracket (hLswap : ∀ x y, L y x = -L x y) (f g : S) :
    cobracketOf π Δ (P.bracket f g) =
      (TensorProduct.map (L (π f)) LinearMap.id (cobracketOf π Δ g) +
          TensorProduct.map LinearMap.id (L (π f)) (cobracketOf π Δ g)) -
        (TensorProduct.map (L (π g)) LinearMap.id (cobracketOf π Δ f) +
          TensorProduct.map LinearMap.id (L (π g)) (cobracketOf π Δ f)) := by
  have h : ∀ X Y : S ⊗[K] S, TensorProduct.map π π (P.tensorBracket X Y) =
      TensorProduct.map (L (π (contractRight ε.toLinearMap X))) LinearMap.id
          (TensorProduct.map π π Y) +
        TensorProduct.map LinearMap.id (L (π (contractLeft ε.toLinearMap X)))
          (TensorProduct.map π π Y) -
        (TensorProduct.map (L (π (contractRight ε.toLinearMap Y))) LinearMap.id
            (TensorProduct.map π π X) +
          TensorProduct.map LinearMap.id (L (π (contractLeft ε.toLinearMap Y)))
            (TensorProduct.map π π X)) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' h h' =>
      simp only [map_add, LinearMap.add_apply, h, h', TensorProduct.map_add_left,
        TensorProduct.map_add_right]
      abel
    | tmul a a' =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' h h' =>
        simp only [map_add, LinearMap.add_apply, h, h', TensorProduct.map_add_left,
          TensorProduct.map_add_right]
        abel
      | tmul c c' =>
        simp only [tensorBracket_tmul, map_add, TensorProduct.map_tmul, contractRight_tmul,
          contractLeft_tmul, AlgHom.toLinearMap_apply, hπ, hL, map_smul, LinearMap.id_apply,
          LinearMap.smul_apply, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
          TensorProduct.tmul_smul]
        rw [hLswap (π a) (π c), hLswap (π a') (π c')]
        simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
        module
  have e : quadraticPart π Δ (P.bracket f g) =
      (TensorProduct.map (L (π f)) LinearMap.id (quadraticPart π Δ g) +
          TensorProduct.map LinearMap.id (L (π f)) (quadraticPart π Δ g)) -
        (TensorProduct.map (L (π g)) LinearMap.id (quadraticPart π Δ f) +
          TensorProduct.map LinearMap.id (L (π g)) (quadraticPart π Δ f)) := by
    simp only [quadraticPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hP, h, hε, hε']
  have hcomm : ∀ (A : V →ₗ[K] V) (Y : V ⊗[K] V),
      TensorProduct.comm K V V (TensorProduct.map A LinearMap.id Y) =
          TensorProduct.map LinearMap.id A (TensorProduct.comm K V V Y) ∧
        TensorProduct.comm K V V (TensorProduct.map LinearMap.id A Y) =
          TensorProduct.map A LinearMap.id (TensorProduct.comm K V V Y) := fun A Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' => simp only [map_add, h.1, h.2, h'.1, h'.2, and_self]
    | tmul a b => simp
  simp only [cobracketOf_apply, e, map_add, map_sub, (hcomm _ _).1, (hcomm _ _).2]
  abel

end Bracket

end InfinitesimalTranslation

end
