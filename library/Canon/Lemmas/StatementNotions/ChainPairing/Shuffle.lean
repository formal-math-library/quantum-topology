/-
Pairings of simplicial chains by shuffles.
-/
import Canon.Lemmas.ChainFactorization.EilenbergZilber.ShuffleMap
import Canon.Lemmas.ChainFactorization.ShuffleComposition
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing

/-!
# Pairings of simplicial chains by shuffles

A pairing `K × L → M` of simplicial sets induces a pairing of chains by the shuffle map.  It is
associative and unital when the pairings of simplices are, and natural.

## Main results

* `StatementNotions.ChainPairing.ezHom_assoc`: associativity.
* `StatementNotions.ChainPairing.ezHom_vertex_left`,
  `StatementNotions.ChainPairing.ezHom_vertex_right`: pairing with a vertex.
* `StatementNotions.ChainPairing.ezHom_natural`: naturality.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open ChainFactorization ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction
open scoped TensorProduct

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable (R : Type u) [CommRing R] {K L M N P Q : SSet.{u}}

section Associativity

variable (f : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → P _⦋n⦌) (f' : ∀ n : ℕ, P _⦋n⦌ → M _⦋n⦌ → N _⦋n⦌)
  (g : ∀ n : ℕ, L _⦋n⦌ → M _⦋n⦌ → Q _⦋n⦌) (g' : ∀ n : ℕ, K _⦋n⦌ → Q _⦋n⦌ → N _⦋n⦌)

variable (hf : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    P.map θ.op (f n a b) = f m (K.map θ.op a) (L.map θ.op b))
  (hf' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : P _⦋n⦌) (b : M _⦋n⦌),
    N.map θ.op (f' n a b) = f' m (P.map θ.op a) (M.map θ.op b))
  (hg : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : L _⦋n⦌) (b : M _⦋n⦌),
    Q.map θ.op (g n a b) = g m (L.map θ.op a) (M.map θ.op b))
  (hg' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : Q _⦋n⦌),
    N.map θ.op (g' n a b) = g' m (K.map θ.op a) (Q.map θ.op b))
  (H : ∀ (n : ℕ) (a : K _⦋n⦌) (b : L _⦋n⦌) (c : M _⦋n⦌), f' n (f n a b) c = g' n a (g n b c))

include H in
/-- Pairings of chains are associative when those of simplices are. -/
theorem ezHom_assoc :
    ezHom R f hf ▷ _ ≫ ezHom R f' hf' = (α_ _ _ _).hom ≫ _ ◁ ezHom R g hg ≫ ezHom R g' hg' := by
  refine (assoc_iff _ _ _ _).2 fun {p q r n} h h' x y z => ?_
  let A : _ →ₗ[R] _ →ₗ[R] _ →ₗ[R] _ :=
    (pairing (ezHom R f hf) (rfl : p + q = p + q)).compr₂ (pairing (ezHom R f' hf') h)
  let B : _ →ₗ[R] _ →ₗ[R] _ →ₗ[R] _ :=
    (LinearMap.llcomp R _ _ _).flip (pairing (ezHom R g hg) (rfl : q + r = q + r)) ∘ₗ
      (LinearMap.llcomp R _ _ _) ∘ₗ pairing (ezHom R g' hg') h'
  have e : A = B := chain_ext R fun a => chain_ext R fun b => chain_ext R fun c =>
    ezHom_assoc_apply R f f' g g' hf hf' hg hg' H h h' a b c
  exact congr($e x y z)

end Associativity

section Units

variable (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
  (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
    M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b))

/-- Pairing with a vertex on the left is the map that pairing with its degeneracies induces. -/
theorem ezHom_vertex_left (e : K _⦋0⦌) (φ : L ⟶ M)
    (H : ∀ (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋0⦌) (b : L _⦋n⦌), pr n (K.map θ.op e) b = φ.app _ b) :
    unitHom (simplexChain R e) ▷ _ ≫ ezHom R pr hpr =
      (λ_ _).hom ≫ SSet.chainComplexMap φ (ModuleCat.of R R) := by
  refine (unit_left_iff _ _ _).2 fun {n} y => ?_
  suffices h : pairing (ezHom R pr hpr) (zero_add n) (simplexChain R e) =
      ((SSet.chainComplexMap φ (ModuleCat.of R R)).f n).hom from congr($h y)
  refine chain_ext R fun τ => ?_
  rw [pairing_ezHom, chainComplexMap_simplexChain, Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul,
    shuffleTerm, H]
  rw [gop_ext (EZ.bmono ∅) monotone_id (fun x _ => by simp [EZ.lv]), show
    gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]

/-- Pairing with a vertex on the right is the map that pairing with its degeneracies induces. -/
theorem ezHom_vertex_right (e : L _⦋0⦌) (φ : K ⟶ M)
    (H : ∀ (n : ℕ) (θ : ⦋n⦌ ⟶ ⦋0⦌) (a : K _⦋n⦌), pr n a (L.map θ.op e) = φ.app _ a) :
    _ ◁ unitHom (simplexChain R e) ≫ ezHom R pr hpr =
      (ρ_ _).hom ≫ SSet.chainComplexMap φ (ModuleCat.of R R) := by
  refine (unit_right_iff _ _ _).2 fun {n} x => ?_
  suffices h : (pairing (ezHom R pr hpr) (add_zero n)).flip (simplexChain R e) =
      ((SSet.chainComplexMap φ (ModuleCat.of R R)).f n).hom from congr($h x)
  refine chain_ext R fun τ => ?_
  rw [LinearMap.flip_apply, pairing_ezHom, chainComplexMap_simplexChain,
    show (Finset.range n).powersetCard n = {Finset.range n} by
      simpa using Finset.powersetCard_self (Finset.range n), Finset.sum_singleton]
  have hs : EZ.sgn n (Finset.range n) = 1 := by
    rw [EZ.sgn, ← two_mul, pow_mul]; simp
  simp only [hs, one_smul, shuffleTerm, H]
  rw [gop_ext (EZ.lv_mono _) monotone_id (fun x hx => by
      have := EZ.lv_compl (∅ : Finset ℕ) (n := n) x hx
      simp [EZ.lv] at this ⊢
      omega), show gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]

/-- Maps of simplicial sets that respect pairings respect the pairings of chains. -/
theorem ezHom_natural {K' L' M' : SSet.{u}} (pr' : ∀ n : ℕ, K' _⦋n⦌ → L' _⦋n⦌ → M' _⦋n⦌)
    (hpr' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K' _⦋n⦌) (b : L' _⦋n⦌),
      M'.map θ.op (pr' n a b) = pr' m (K'.map θ.op a) (L'.map θ.op b))
    (κ : K ⟶ K') (ℓ : L ⟶ L') (μ : M ⟶ M')
    (H : ∀ (n : ℕ) (a : K _⦋n⦌) (b : L _⦋n⦌),
      μ.app _ (pr n a b) = pr' n (κ.app _ a) (ℓ.app _ b)) :
    ezHom R pr hpr ≫ SSet.chainComplexMap μ (ModuleCat.of R R) =
      (SSet.chainComplexMap κ (ModuleCat.of R R) ⊗ₘ SSet.chainComplexMap ℓ (ModuleCat.of R R)) ≫
        ezHom R pr' hpr' := by
  refine pairing_ext fun {p q n} h x y => ?_
  rw [pairing_comp, pairing_tensorHom]
  have e : (pairing (ezHom R pr hpr) h).compr₂
        ((SSet.chainComplexMap μ (ModuleCat.of R R)).f n).hom =
      (pairing (ezHom R pr' hpr') h).compl₁₂
        ((SSet.chainComplexMap κ (ModuleCat.of R R)).f p).hom
        ((SSet.chainComplexMap ℓ (ModuleCat.of R R)).f q).hom := by
    refine chain_ext R fun a => chain_ext R fun b => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, chainComplexMap_simplexChain,
      pairing_ezHom, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun S _ => congrArg _ ?_
    rw [shuffleTerm, chainComplexMap_simplexChain, H, shuffleTerm]
    exact congrArg (simplexChain R) (congrArg₂ (pr' n) congr($(κ.naturality _) a)
      congr($(ℓ.naturality _) b))
  exact congr($e x y)

end Units

end StatementNotions.ChainPairing

end
