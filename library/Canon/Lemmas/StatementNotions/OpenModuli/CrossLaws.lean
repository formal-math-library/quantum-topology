/-
The laws of the shuffle product of chains on oriented simplices.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedPairing

/-!
# Laws of shuffle products of oriented chains

## Main results

* `StatementNotions.OpenModuli.OrientedPairing.boundary_cross`: the Leibniz rule.
* `StatementNotions.OpenModuli.OrientedPairing.cross_assoc`: associativity.
* `StatementNotions.OpenModuli.OrientedPairing.cross_comm`: graded commutativity.
-/

open CategoryTheory Simplicial StatementNotions.ChainPairing
open ChainFactorization.EilenbergZilber FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

namespace OrientedSimplicialSet

variable (K : Type u) [CommRing K] (X : OrientedSimplicialSet.{u})

/-- The chains of dimension `n` on the simplices with line of degree `e`. -/
def lineChains (n : ℕ) (e : ℤ) : Submodule K ((X.simplices.chainComplex (ModuleCat.of K K)).X n) :=
  Submodule.span K {x | ∃ σ : X.simplices _⦋n⦌, X.degree σ = e ∧ x = simplexChain K σ}

variable {K X}

theorem simplexChain_mem {n : ℕ} (σ : X.simplices _⦋n⦌) :
    simplexChain K σ ∈ X.lineChains K n (X.degree σ) :=
  Submodule.subset_span ⟨σ, rfl, rfl⟩

theorem d_simplexChain_mem {n : ℕ} (σ : X.simplices _⦋n + 1⦌) :
    ((X.simplices.chainComplex (ModuleCat.of K K)).d (n + 1) n).hom (simplexChain K σ) ∈
      X.lineChains K n (X.degree σ) := by
  rw [d_simplexChain]
  exact sum_mem fun i _ => zsmul_mem
    ((show X.degree (X.simplices.δ i σ) = X.degree σ from
      X.degree_map (SimplexCategory.δ i) σ) ▸ simplexChain_mem _) _

end OrientedSimplicialSet

namespace OrientedPairing

variable {K : Type u} [CommRing K] {d : ℤ} {X Y Z : OrientedSimplicialSet.{u}}
  (P : OrientedPairing X Y Z)

variable (K) in
/-- The pairing of simplicial chains beneath a pairing of oriented simplices. -/
def ez {p q n : ℕ} (h : p + q = n) :
    (X.simplices.chainComplex (ModuleCat.of K K)).X p →ₗ[K]
      (Y.simplices.chainComplex (ModuleCat.of K K)).X q →ₗ[K]
        (Z.simplices.chainComplex (ModuleCat.of K K)).X n :=
  pairing (ezHom K P.toFun P.map_toFun) h

theorem ez_simplexChain {p q n : ℕ} (h : p + q = n) (a : X.simplices _⦋p⦌)
    (b : Y.simplices _⦋q⦌) : P.ez K h (simplexChain K a) (simplexChain K b) =
      ∑ S ∈ (Finset.range n).powersetCard p, EZ.sgn p S • simplexChain K (P.term n a b S) :=
  pairing_ezHom K P.toFun P.map_toFun h a b

theorem degree_term {p q n : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) (S : Finset ℕ) :
    Z.degree (P.term n a b S) = X.degree a + Y.degree b := by
  rw [term, P.degree_toFun, X.degree_map, Y.degree_map]

theorem ez_mem {p q n : ℕ} (h : p + q = n) (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    P.ez K h (simplexChain K a) (simplexChain K b) ∈
      Z.lineChains K n (X.degree a + Y.degree b) := by
  rw [ez_simplexChain]
  exact sum_mem fun S _ => zsmul_mem (P.degree_term a b S ▸ simplexChain_mem _) _

theorem shuffle_eq {p q n : ℕ} (h : p + q = n) (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    P.shuffle K d a b = (((d * X.degree a * q).negOnePow : ℤ) : K) •
      ofSimplicial K d Z n (P.ez K h (simplexChain K a) (simplexChain K b)) := by
  subst h
  rw [shuffle, ez_simplexChain, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  rw [map_zsmul, ofSimplicial_simplexChain, Int.cast_smul_eq_zsmul]

/-- The product of chains in terms of the pairing of simplicial chains. -/
theorem cross_ofSimplicial {p q n : ℕ} (h : p + q = n) {e : ℤ}
    {x : (X.simplices.chainComplex (ModuleCat.of K K)).X p} (hx : x ∈ X.lineChains K p e)
    (y : (Y.simplices.chainComplex (ModuleCat.of K K)).X q) :
    P.cross K d (ofSimplicial K d X p x) (ofSimplicial K d Y q y) =
      (((d * e * q).negOnePow : ℤ) : K) • ofSimplicial K d Z n (P.ez K h x y) := by
  refine LinearMap.congr_fun
    (f := P.cross K d (ofSimplicial K d X p x) ∘ₗ ofSimplicial K d Y q)
    (g := (((d * e * q).negOnePow : ℤ) : K) • (ofSimplicial K d Z n ∘ₗ P.ez K h x))
    (chain_ext K fun b => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, ofSimplicial_simplexChain]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl, rfl⟩ := hx
    rw [ofSimplicial_simplexChain, cross_chain, P.shuffle_eq h]
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_comm c]

/-- The product of a chain and a simplex with the boundary of the second. -/
theorem cross_mem {m n : ℤ} {x : X.Chains K d} {y : Y.Chains K d} (hx : x ∈ X.ofDegree K d m)
    (hy : y ∈ Y.ofDegree K d n) : P.cross K d x y ∈ Z.ofDegree K d (m + n) := by
  refine mem_of_mem_ofDegree ((P.cross K d).flip y) _ (fun p a ha => ?_) hx
  refine mem_of_mem_ofDegree (P.cross K d (chain K d a)) _ (fun q b hb => ?_) hy
  rw [cross_chain, shuffle]
  refine Submodule.smul_mem _ _ (sum_mem fun S _ => Submodule.smul_mem _ _ ?_)
  convert chain_mem (K := K) (d := d) (P.term (p + q) a b S) using 2
  rw [degree_term, ← ha, ← hb]
  push_cast
  ring

theorem cross_boundary_left {p q n : ℕ} (h : p + q = n) (a : X.simplices _⦋p + 1⦌)
    (b : Y.simplices _⦋q⦌) : P.cross K d (boundary K d X (chain K d a)) (chain K d b) =
      (((d * X.degree a * q).negOnePow : ℤ) : K) • ofSimplicial K d Z n (P.ez K h
        (((X.simplices.chainComplex (ModuleCat.of K K)).d (p + 1) p).hom (simplexChain K a))
        (simplexChain K b)) := by
  rw [← ofSimplicial_simplexChain a, boundary_ofSimplicial, ← ofSimplicial_simplexChain b,
    P.cross_ofSimplicial h (d_simplexChain_mem a)]

theorem cross_boundary_right {p q n : ℕ} (h : p + q = n) (a : X.simplices _⦋p⦌)
    (b : Y.simplices _⦋q + 1⦌) : P.cross K d (chain K d a) (boundary K d Y (chain K d b)) =
      (((d * X.degree a * q).negOnePow : ℤ) : K) • ofSimplicial K d Z n (P.ez K h
        (simplexChain K a)
        (((Y.simplices.chainComplex (ModuleCat.of K K)).d (q + 1) q).hom (simplexChain K b))) := by
  rw [← ofSimplicial_simplexChain b, boundary_ofSimplicial, ← ofSimplicial_simplexChain a,
    P.cross_ofSimplicial h (simplexChain_mem a)]

theorem boundary_chain_zero (a : X.simplices _⦋0⦌) : boundary K d X (chain K d a) = 0 :=
  boundary_chain a

/-- The Leibniz rule for two simplices. -/
theorem boundary_cross_chain {p q : ℕ} (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) :
    boundary K d Z (P.cross K d (chain K d a) (chain K d b)) =
      P.cross K d (boundary K d X (chain K d a)) (chain K d b) +
        (((p + d * X.degree a).negOnePow : ℤ) : K) •
          P.cross K d (chain K d a) (boundary K d Y (chain K d b)) := by
  obtain h0 | ⟨n, hn⟩ : p + q = 0 ∨ ∃ n, p + q = n + 1 :=
    (Nat.eq_zero_or_pos _).imp_right fun h => ⟨p + q - 1, by omega⟩
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [cross_chain, P.shuffle_eq (n := 0) rfl, map_smul, boundary_ofSimplicial_zero,
      boundary_chain_zero, boundary_chain_zero]
    simp
  · rw [cross_chain, P.shuffle_eq hn, map_smul, boundary_ofSimplicial]
    refine (congrArg _ (congrArg _ (pairing_leibniz (ezHom K P.toFun P.map_toFun) hn rfl
      (simplexChain K a) (simplexChain K b)))).trans ?_
    rw [map_add, smul_add, map_smul]
    congr 1
    · obtain _ | p := p
      · rw [dif_neg (by omega), map_zero, smul_zero, boundary_chain_zero, map_zero,
          LinearMap.zero_apply]
      · have h : p + q = n := by omega
        rw [dif_pos (show p + 1 - 1 + q = n from h), P.cross_boundary_left h]
        rfl
    · obtain _ | q := q
      · rw [dif_neg (by omega), map_zero, smul_zero, smul_zero, boundary_chain_zero, map_zero,
          smul_zero]
      · have h : p + q = n := by omega
        rw [dif_pos (show p + (q + 1 - 1) = n from h), P.cross_boundary_right h, smul_smul,
          smul_smul]
        refine congrArg₂ (· • ·) ?_ rfl
        have e : (-1 : K) ^ p = (((p : ℤ).negOnePow : ℤ) : K) := by
          rw [Int.negOnePow_def]
          simp
        rw [e, ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        congr 3
        push_cast
        ring

/-- The Leibniz rule. -/
theorem boundary_cross {m : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) (y : Y.Chains K d) :
    boundary K d Z (P.cross K d x y) = P.cross K d (boundary K d X x) y +
      ((m.negOnePow : ℤ) : K) • P.cross K d x (boundary K d Y y) := by
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_ofDegree
    (boundary K d Z ∘ₗ (P.cross K d).flip y - ((P.cross K d).flip y ∘ₗ boundary K d X +
      ((m.negOnePow : ℤ) : K) • (P.cross K d).flip (boundary K d Y y))) ⊥ (fun p a ha => ?_) hx))
  refine (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)
  refine LinearMap.congr_fun (f := boundary K d Z ∘ₗ P.cross K d (chain K d a))
    (g := P.cross K d (boundary K d X (chain K d a)) +
      ((m.negOnePow : ℤ) : K) • (P.cross K d (chain K d a) ∘ₗ boundary K d Y))
    (chains_ext fun b => ?_) y
  exact ha ▸ P.boundary_cross_chain a b

section Associativity

variable {U V W : OrientedSimplicialSet.{u}}

/-- Products of chains are associative when the pairings of simplices are. -/
theorem cross_assoc (P' : OrientedPairing U Z W) (Q : OrientedPairing Y Z V)
    (Q' : OrientedPairing X V W) (P : OrientedPairing X Y U)
    (h : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌) (c : Z.simplices _⦋n⦌),
      P'.toFun n (P.toFun n a b) c = Q'.toFun n a (Q.toFun n b c))
    (x : X.Chains K d) (y : Y.Chains K d) (z : Z.Chains K d) :
    P'.cross K d (P.cross K d x y) z = Q'.cross K d x (Q.cross K d y z) := by
  refine LinearMap.congr_fun (f := P'.cross K d (P.cross K d x y))
    (g := Q'.cross K d x ∘ₗ Q.cross K d y) (chains_ext fun {r} c => ?_) z
  refine LinearMap.congr_fun (f := (P'.cross K d).flip (chain K d c) ∘ₗ P.cross K d x)
    (g := Q'.cross K d x ∘ₗ (Q.cross K d).flip (chain K d c)) (chains_ext fun {q} b => ?_) y
  refine LinearMap.congr_fun
    (f := (P'.cross K d).flip (chain K d c) ∘ₗ (P.cross K d).flip (chain K d b))
    (g := (Q'.cross K d).flip (Q.cross K d (chain K d b) (chain K d c)))
    (chains_ext fun {p} a => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [cross_chain, cross_chain, P.shuffle_eq rfl, Q.shuffle_eq rfl, map_smul, map_smul,
    LinearMap.smul_apply, ← ofSimplicial_simplexChain c, ← ofSimplicial_simplexChain a,
    P'.cross_ofSimplicial rfl (P.ez_mem rfl a b),
    Q'.cross_ofSimplicial (add_assoc p q r).symm (simplexChain_mem a), smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg _ ?_)
  · rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 3
    push_cast
    ring
  · exact ezHom_assoc_apply K P.toFun P'.toFun Q.toFun Q'.toFun _ _ _ _ h rfl
      (add_assoc p q r).symm a b c

end Associativity

section Commutativity

/-- The signs of complementary shuffles differ by `(-1)^(pq)`. -/
theorem sgn_compl {p q n : ℕ} (h : p + q = n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    EZ.sgn q S = (-1) ^ (p * q) * EZ.sgn p (Finset.range n \ S) := by
  rw [EZ.sgn, EZ.sgn, ← pow_add]
  refine EZ.negpow ?_
  have h1 : ∑ x ∈ Finset.range n \ S, x + ∑ x ∈ S, x = ∑ x ∈ Finset.range n, x :=
    Finset.sum_sdiff hS
  have h2 : ∑ x ∈ Finset.range n, x =
      ∑ x ∈ Finset.range p, x + (∑ x ∈ Finset.range q, x + p * q) := by
    rw [← h, Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, add_comm (q * p), mul_comm q]
  omega

/-- A shuffle of two simplices in the other order. -/
theorem chain_term_swap (Q : OrientedPairing Y X Z)
    (h : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
      Q.toFun n b a = Z.turn (X.degree a * Y.degree b) (P.toFun n a b)) {p q n : ℕ}
    (hn : q + p = n) (a : X.simplices _⦋p⦌) (b : Y.simplices _⦋q⦌) (S : Finset ℕ) :
    chain K d (Q.term (q + p) b a S) =
      (((d * (X.degree a * Y.degree b)).negOnePow : ℤ) : K) •
        chain K d (P.term n a b (Finset.range n \ S)) := by
  subst hn
  rw [term, h, chain_turn, X.degree_map, Y.degree_map]
  refine congrArg _ (congrArg _ ?_)
  rw [term]
  refine congrArg₂ _ ?_ ?_
  · refine congrArg (fun f => X.simplices.map (Quiver.Hom.op f) a) (gop_ext _ _ fun i hi => ?_)
    have := EZ.lv_compl S i hi
    congr 1
    omega
  · refine congrArg (fun f => Y.simplices.map (Quiver.Hom.op f) b) (gop_ext _ _ fun i hi => ?_)
    have := EZ.lv_compl S i hi
    congr 1
    omega

variable {P} in
/-- Products of chains are graded commutative when the pairings of simplices are commutative up to
the sign of exchanging the lines. -/
theorem cross_comm (Q : OrientedPairing Y X Z)
    (h : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌),
      Q.toFun n b a = Z.turn (X.degree a * Y.degree b) (P.toFun n a b))
    {m n : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) {y : Y.Chains K d}
    (hy : y ∈ Y.ofDegree K d n) :
    Q.cross K d y x = (((m * n).negOnePow : ℤ) : K) • P.cross K d x y := by
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_ofDegree
    (Q.cross K d y - (((m * n).negOnePow : ℤ) : K) • (P.cross K d).flip y) ⊥ (fun p a ha => ?_) hx))
  refine mem_of_mem_ofDegree
    ((Q.cross K d).flip (chain K d a) - (((m * n).negOnePow : ℤ) : K) • P.cross K d (chain K d a))
    ⊥ (fun q b hb => ?_) hy
  refine (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)
  simp only [LinearMap.flip_apply, LinearMap.smul_apply]
  rw [cross_chain, cross_chain, shuffle, shuffle, smul_smul, Finset.smul_sum, Finset.smul_sum,
    ← ha, ← hb]
  refine Finset.sum_bij' (fun S _ => Finset.range (p + q) \ S)
    (fun S _ => Finset.range (p + q) \ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hq⟩ := Finset.mem_powersetCard.1 hS
    rw [add_comm] at hS
    exact Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset hS, hq, Finset.card_range]
      omega⟩
  · intro S hS
    obtain ⟨hS, hp⟩ := Finset.mem_powersetCard.1 hS
    rw [add_comm q p]
    exact Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset hS, hp, Finset.card_range]
      omega⟩
  · intro S hS
    obtain ⟨hS, -⟩ := Finset.mem_powersetCard.1 hS
    rw [add_comm] at hS
    exact Finset.sdiff_sdiff_eq_self hS
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hS).1
  · intro S hS
    obtain ⟨hS, hq⟩ := Finset.mem_powersetCard.1 hS
    rw [add_comm] at hS
    rw [P.chain_term_swap Q h (add_comm q p) a b S, sgn_compl rfl hS, smul_smul, smul_smul,
      smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [Int.cast_mul, show ((-1 : ℤ) ^ (p * q)) = (((p * q : ℕ) : ℤ).negOnePow : ℤ) from
      (Int.cast_negOnePow_natCast ℤ (p * q)).symm, ← mul_assoc, mul_right_comm]
    refine congrArg₂ (· * ·) ?_ rfl
    simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg (fun u : ℤˣ => ((u : ℤ) : K)) ((Int.negOnePow_eq_iff _ _).2 ?_)
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self d
    refine ⟨-(d * X.degree a * q) - k * (X.degree a * Y.degree b), ?_⟩
    push_cast
    linear_combination (-(X.degree a * Y.degree b)) * hk

end Commutativity

section Vertices

theorem lv_range {p k : ℕ} (h : k ≤ p) : EZ.lv (Finset.range p) k = k := by
  have := EZ.lv_compl (Finset.range p) k h
  rw [sdiff_self] at this
  simpa [EZ.lv] using this

/-- The product of a simplex with a vertex. -/
theorem cross_vertex_right {p : ℕ} (a : X.simplices _⦋p⦌) (v : Y.simplices _⦋0⦌)
    (θ : ⦋p⦌ ⟶ ⦋0⦌) : P.cross K d (chain K d a) (chain K d v) =
      chain K d (P.toFun p a (Y.simplices.map θ.op v)) := by
  rw [cross_chain, shuffle, Nat.cast_zero, mul_zero, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul, Nat.add_zero]
  have hS : (Finset.range p).powersetCard p = {Finset.range p} := by
    have := Finset.powersetCard_self (Finset.range p)
    rwa [Finset.card_range] at this
  have h1 : EZ.sgn p (Finset.range p) = 1 := by
    rw [EZ.sgn, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hS, Finset.sum_singleton, h1, Int.cast_one, one_smul, term,
    gop_ext (EZ.lv_mono _) monotone_id (g := fun x => x) fun i hi => by rw [lv_range hi], gop_id,
    Subsingleton.elim (gop p 0 _ _) θ]
  simp

/-- The product of a vertex of degree `0` with a simplex. -/
theorem cross_vertex_left {q : ℕ} (v : X.simplices _⦋0⦌) (hv : X.degree v = 0)
    (b : Y.simplices _⦋q⦌) (θ : ⦋q⦌ ⟶ ⦋0⦌) : P.cross K d (chain K d v) (chain K d b) =
      chain K d (P.toFun q (X.simplices.map θ.op v) b) := by
  rw [cross_chain, shuffle, hv, mul_zero, zero_mul, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul, Nat.zero_add, Finset.powersetCard_zero, Finset.sum_singleton,
    show EZ.sgn 0 ∅ = 1 from rfl, Int.cast_one, one_smul, term,
    gop_ext (EZ.bmono _) monotone_id (g := fun x => x) fun i hi => rfl, gop_id,
    Subsingleton.elim (gop q 0 _ _) θ]
  simp

end Vertices

section Naturality

variable {X' Y' Z' : OrientedSimplicialSet.{u}}

/-- A pairing after maps in both variables and before a map of its values. -/
def compHom (φ : X'.Hom X) (ψ : Y'.Hom Y) (χ : Z.Hom Z') : OrientedPairing X' Y' Z' where
  toFun n a b := χ.toFun n (P.toFun n (φ.toFun n a) (ψ.toFun n b))
  map_toFun θ a b := by rw [χ.map_toFun, P.map_toFun, φ.map_toFun, ψ.map_toFun]
  reverse_left n a b := by rw [← φ.reverse_toFun, P.reverse_left, χ.reverse_toFun]
  reverse_right n a b := by rw [← ψ.reverse_toFun, P.reverse_right, χ.reverse_toFun]
  degree_toFun n a b := by
    rw [χ.degree_toFun, P.degree_toFun, φ.degree_toFun, ψ.degree_toFun]

/-- Products of chains are natural. -/
theorem cross_compHom (φ : X'.Hom X) (ψ : Y'.Hom Y) (χ : Z.Hom Z') (x : X'.Chains K d)
    (y : Y'.Chains K d) : (P.compHom φ ψ χ).cross K d x y =
      χ.mapChains K d (P.cross K d (φ.mapChains K d x) (ψ.mapChains K d y)) := by
  refine LinearMap.congr_fun (f := (P.compHom φ ψ χ).cross K d x)
    (g := χ.mapChains K d ∘ₗ P.cross K d (φ.mapChains K d x) ∘ₗ ψ.mapChains K d)
    (chains_ext fun {q} b => ?_) y
  refine LinearMap.congr_fun (f := ((P.compHom φ ψ χ).cross K d).flip (chain K d b))
    (g := χ.mapChains K d ∘ₗ (P.cross K d).flip (ψ.mapChains K d (chain K d b)) ∘ₗ
      φ.mapChains K d) (chains_ext fun {p} a => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [φ.mapChains_chain, ψ.mapChains_chain, cross_chain, cross_chain, shuffle, shuffle, map_smul,
    map_sum, φ.degree_toFun]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  rw [map_smul, χ.mapChains_chain, term, term, φ.map_toFun, ψ.map_toFun]
  rfl

variable {P} in
/-- Products of chains depend only on the pairing of simplices. -/
theorem cross_congr {Q : OrientedPairing X Y Z}
    (h : ∀ (n : ℕ) (a : X.simplices _⦋n⦌) (b : Y.simplices _⦋n⦌), P.toFun n a b = Q.toFun n a b)
    (x : X.Chains K d) (y : Y.Chains K d) : P.cross K d x y = Q.cross K d x y := by
  obtain ⟨f, _, _, _, _⟩ := P
  obtain ⟨g, _, _, _, _⟩ := Q
  obtain rfl : f = g := funext fun n => funext fun a => funext fun b => h n a b
  rfl

end Naturality

end OrientedPairing

end StatementNotions.OpenModuli

end
