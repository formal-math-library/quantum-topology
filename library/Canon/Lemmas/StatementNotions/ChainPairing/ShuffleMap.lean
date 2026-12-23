/-
The chain map of the shuffle product.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle
import Canon.StatementNotions.SimplicialMonoidChains.Shuffle

/-!
# The chain map of the shuffle product

The shuffle products of simplices obey the Leibniz rule, so that they give a chain map from the
tensor product of the chains on two simplicial sets to the chains on their product.

## Main definitions

* `StatementNotions.ChainPairing.shuffleMap R K L`: the chain map.

## Main results

* `StatementNotions.ChainPairing.pairing_shuffleMap`: its value on two simplices.
* `StatementNotions.ChainPairing.shuffleMap_comp`: followed by a pairing of simplices, it is the
  pairing of chains.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open ChainFactorization ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.ChainPairing

/-- The number of steps in `S` before a vertex. -/
theorem lv_map_val {n : ℕ} (S : Finset (Fin n)) (k : Fin (n + 1)) :
    EZ.lv (S.map Fin.valEmbedding) k = (S.filter fun i => i.castSucc < k).card := by
  rw [EZ.lv, Finset.filter_map, Finset.card_map]
  rfl

/-- The operator that climbs in the steps in `S`, as the operator of a function. -/
theorem climb_eq_gop {n p : ℕ} (S : Finset (Fin n)) (hS : S.card = p) :
    climb S hS = gop n p (EZ.lv (S.map Fin.valEmbedding)) (EZ.lv_mono _) := by
  ext k
  rw [gop_apply, lv_map_val, min_eq_left (hS ▸ S.card_filter_le _)]
  rfl

/-- The steps outside a set. -/
theorem map_val_compl {n : ℕ} (S : Finset (Fin n)) :
    Sᶜ.map Fin.valEmbedding = Finset.range n \ S.map Fin.valEmbedding := by
  ext x
  simp only [Finset.mem_map, Finset.mem_compl, Fin.valEmbedding_apply, Finset.mem_sdiff,
    Finset.mem_range, not_exists, not_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun z hz h => hy (Fin.ext h ▸ hz)⟩
  · exact fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, fun hy => h _ hy rfl, rfl⟩

/-- The operator that climbs in the steps outside `S`. -/
theorem climb_compl_eq_gop {n q : ℕ} (S : Finset (Fin n)) (hS : Sᶜ.card = q) :
    climb Sᶜ hS = gop n q (fun x => x - EZ.lv (S.map Fin.valEmbedding) x) (EZ.bmono _) := by
  rw [climb_eq_gop, map_val_compl]
  exact gop_ext _ _ fun x hx => by
    have := EZ.lv_compl (S.map Fin.valEmbedding) x hx
    omega

/-- The sign of a shuffle from the sum of the steps in `S`: a step is the number of steps in `S`
and of steps outside `S` before it. -/
theorem shuffleSign_eq {n p : ℕ} (S : Finset (Fin n)) (hS : S.card = p) :
    shuffleSign S = EZ.sgn p (S.map Fin.valEmbedding) := by
  have h : ((Sᶜ ×ˢ S).filter fun x => x.1 < x.2).card + ∑ m ∈ Finset.range p, m =
      ∑ x ∈ S.map Fin.valEmbedding, x := by
    have e := EZ.sum_lv (S.map Fin.valEmbedding) fun m => m
    rw [Finset.card_map, hS] at e
    rw [← e, Finset.card_filter, Finset.sum_product_right, Finset.sum_map, Finset.sum_map,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h := EZ.lv_compl (S.map Fin.valEmbedding) (y : ℕ) y.2.le
    rw [← map_val_compl, EZ.lv, Finset.filter_map, Finset.card_map] at h
    rw [← Finset.card_filter]
    exact h
  rw [shuffleSign, EZ.sgn, ← h]
  exact EZ.negpow (by omega)

variable (R : Type u) [CommRing R] {K L M : SSet.{u}}

/-- Simplicial operators act on both components. -/
theorem map_prodSimplex {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) (τ : L _⦋n⦌) :
    (K ⊗ L).map θ.op (prodSimplex σ τ) = prodSimplex (K.map θ.op σ) (L.map θ.op τ) := rfl

/-- The pairing of chains with values in the chains on the product is the shuffle product. -/
theorem pairing_ezHom_prod {n p q : ℕ} (h : p + q = n) (σ : K _⦋p⦌) (τ : L _⦋q⦌) :
    pairing (ezHom R (fun _ => prodSimplex (K := K) (L := L)) map_prodSimplex) h
      (simplexChain R σ) (simplexChain R τ) = shuffleChain R h σ τ := by
  rw [pairing_ezHom, shuffleChain]
  refine (Finset.sum_bij (fun S _ => S.1.map Fin.valEmbedding) (fun S _ => ?_)
    (fun S _ T _ h => Subtype.ext (Finset.map_injective _ h)) (fun S hS => ?_) fun S _ => ?_).symm
  · rw [Finset.mem_powersetCard, Finset.card_map]
    exact ⟨fun x hx => by obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx; exact Finset.mem_range.2 y.2,
      S.2⟩
  · obtain ⟨hn, hp⟩ := Finset.mem_powersetCard.1 hS
    exact ⟨⟨_, (Finset.card_attachFin S fun x hx => Finset.mem_range.1 (hn hx)).trans hp⟩,
      Finset.mem_univ _, Finset.map_valEmbedding_attachFin _⟩
  · rw [shuffleSign_eq _ S.2, climb_eq_gop, climb_compl_eq_gop]
    rfl

/-- The shuffle product as a bilinear map of chains. -/
theorem chainLift_shuffleChain {n p q : ℕ} (h : p + q = n) :
    (chainLift R fun σ : K _⦋p⦌ => chainLift R fun τ : L _⦋q⦌ => shuffleChain R h σ τ) =
      pairing (ezHom R (fun _ => prodSimplex (K := K) (L := L)) map_prodSimplex) h :=
  chain_ext R fun σ => chain_ext R fun τ => by
    rw [chainLift_simplexChain, chainLift_simplexChain, pairing_ezHom_prod]

/-- The linear extension `σ ⊗ τ ↦ shuffleChain R h σ τ` of the shuffle product, a chain map. -/
def shuffleMap (K L : SSet.{u}) :
    K.chainComplex (ModuleCat.of R R) ⊗ L.chainComplex (ModuleCat.of R R) ⟶
      (K ⊗ L).chainComplex (ModuleCat.of R R) :=
  pairingHom (fun h => chainLift R fun σ => chainLift R fun τ => shuffleChain R h σ τ)
    fun h hm x y => by
      simp only [chainLift_shuffleChain]
      exact pairing_leibniz _ h hm x y

/-- The chain map of the shuffle product on two simplices. -/
theorem pairing_shuffleMap {n p q : ℕ} (h : p + q = n) (σ : K _⦋p⦌) (τ : L _⦋q⦌) :
    pairing (shuffleMap R K L) h (simplexChain R σ) (simplexChain R τ) = shuffleChain R h σ τ := by
  rw [shuffleMap, pairing_pairingHom, chainLift_simplexChain, chainLift_simplexChain]

/-- The chain map of the shuffle product, followed by a pairing of simplices, is the pairing of
chains. -/
theorem shuffleMap_comp (μ : K ⊗ L ⟶ M) (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)
    (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
      M.map θ.op (pr n a b) = pr m (K.map θ.op a) (L.map θ.op b))
    (H : ∀ (n : ℕ) (a : K _⦋n⦌) (b : L _⦋n⦌), μ.app _ (prodSimplex a b) = pr n a b) :
    shuffleMap R K L ≫ SSet.chainComplexMap μ (ModuleCat.of R R) = ezHom R pr hpr := by
  have e : shuffleMap R K L = ezHom R (fun _ => prodSimplex) map_prodSimplex :=
    pairing_ext fun h x y => by
      rw [shuffleMap, pairing_pairingHom, chainLift_shuffleChain R h]
  have hK : SSet.chainComplexMap (𝟙 K) (ModuleCat.of R R) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have hL : SSet.chainComplexMap (𝟙 L) (ModuleCat.of R R) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [e, ezHom_natural R _ map_prodSimplex pr hpr (𝟙 K) (𝟙 L) μ H, hK, hL,
    MonoidalCategory.id_tensorHom_id, Category.id_comp]

end StatementNotions.ChainPairing

end
