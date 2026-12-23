import Canon.Lemmas.Soergel.KoszulChain
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reindexing the variables of a Koszul complex

The Koszul complex that computes the Hochschild homology of a complex of graded bimodules is
built from the operators `θ i = x_i · - · x_i` and from the order of the variables.  This file
shows that the triply graded homology does not change when the variables are renamed by a
permutation `π`, the coefficients are transported by a linear isomorphism `e` that intertwines
`θ (π i)` with `± θ i`, commutes with the differentials up to a unit and shifts the degrees.
The chain map is `(Φ f)(S) = ε(S) c^|S| e (f (π S))`, where the signs `ε` make up for the change
of the order of the variables.

## Main results

* `Soergel.koszulDiff_reindexChains`: the map `Φ` commutes with the Koszul differentials.
* `Soergel.BimoduleComplex.tripleHomology_equiv_of_reindex`: the isomorphism on triply graded
  homology.
* `Soergel.BimoduleComplex.tripleHomology_equiv_of_blockSwap`: exchanging two blocks of `n`
  variables, with the sign `Soergel.blockSign`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

section Reindex

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The map on Koszul chains that renames the variables by a permutation `π`, applies a linear
map `e` to the coefficients and multiplies the coefficient of the set `S` by the integer `s S`:
`(Φ f)(S) = s(S) • e (f (π S))`. -/
def reindexChains (e : V →ₗ[k] W) (π : Equiv.Perm (Fin n)) (s : Finset (Fin n) → ℤ) :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → W) :=
  LinearMap.pi fun S => s S • (e ∘ₗ LinearMap.proj (S.map π.toEmbedding))

/-- The value of `reindexChains` at a set of variables. -/
theorem reindexChains_apply (e : V →ₗ[k] W) (π : Equiv.Perm (Fin n)) (s : Finset (Fin n) → ℤ)
    (f : Finset (Fin n) → V) (S : Finset (Fin n)) :
    reindexChains e π s f S = s S • e (f (S.map π.toEmbedding)) :=
  rfl

/-- The value of the Koszul differential at a set of variables. -/
theorem koszulDiff_apply (θ : Fin n → V →ₗ[k] V) (f : Finset (Fin n) → V)
    (J : Finset (Fin n)) :
    koszulDiff θ f J =
      ∑ i ∈ Jᶜ, ((-1 : ℤ) ^ ((insert i J).filter (fun j => j < i)).card) • θ i (f (insert i J)) :=
  rfl

/-- Let `e` intertwine `θ (π i)` with `c θ' i` for a sign `c`, and let the signs `ε` satisfy
`ε (J ∪ {i}) (-1)^#{j ∈ J, j < i} = ε J (-1)^#{j ∈ π J, j < π i}` for `i ∉ J`.  Then the map
`(Φ f)(S) = ε(S) c^|S| e (f (π S))` commutes with the Koszul differentials of `θ` and `θ'`. -/
theorem koszulDiff_reindexChains (θ : Fin n → V →ₗ[k] V) (θ' : Fin n → W →ₗ[k] W)
    (e : V →ₗ[k] W) (π : Equiv.Perm (Fin n)) (c : ℤˣ) (ε : Finset (Fin n) → ℤˣ)
    (hθ : ∀ i x, e (θ (π i) x) = (c : ℤ) • θ' i (e x))
    (hε : ∀ (J : Finset (Fin n)) (i : Fin n), i ∉ J →
      ε (insert i J) * (-1) ^ (J.filter (· < i)).card =
        ε J * (-1) ^ ((J.map π.toEmbedding).filter (· < π i)).card)
    (f : Finset (Fin n) → V) :
    koszulDiff θ' (reindexChains e π (fun S => ((ε S * c ^ S.card : ℤˣ) : ℤ)) f) =
      reindexChains e π (fun S => ((ε S * c ^ S.card : ℤˣ) : ℤ)) (koszulDiff θ f) := by
  funext J
  rw [reindexChains_apply, koszulDiff_apply, koszulDiff_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_equiv π (fun i => ?_) (fun i hi => ?_)
  · rw [Finset.mem_compl, Finset.mem_compl]
    exact not_congr (Finset.mem_map' π.toEmbedding).symm
  · rw [Finset.mem_compl] at hi
    have hins : (insert i J).map π.toEmbedding = insert (π i) (J.map π.toEmbedding) :=
      Finset.map_insert _ _ _
    rw [reindexChains_apply, hins, map_zsmul, map_zsmul, hθ, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [Finset.filter_insert, if_neg (lt_irrefl i), Finset.filter_insert, if_neg (lt_irrefl _),
      Finset.card_insert_of_notMem hi]
    have h := congrArg Units.val (hε J i hi)
    push_cast at h ⊢
    rw [pow_succ]
    linear_combination ((c : ℤ) ^ J.card * (c : ℤ)) * h

/-- Renaming a set of variables by a permutation and then by its inverse gives the set back. -/
theorem map_symm_map_toEmbedding (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (S.map π.toEmbedding).map π.symm.toEmbedding = S := by
  have h := (Equiv.finsetCongr π).symm_apply_apply S
  rwa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply] at h

/-- Renaming a set of variables by the inverse of a permutation and then by the permutation
gives the set back. -/
theorem map_map_symm_toEmbedding (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (S.map π.symm.toEmbedding).map π.toEmbedding = S := by
  have h := (Equiv.finsetCongr π).apply_symm_apply S
  rwa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply] at h

/-- Renaming the variables back, with the inverse isomorphism and the inverse signs, undoes
`reindexChains`. -/
theorem reindexChains_symm_reindexChains (e : V ≃ₗ[k] W) (π : Equiv.Perm (Fin n))
    (s : Finset (Fin n) → ℤˣ) (f : Finset (Fin n) → V) :
    reindexChains e.symm.toLinearMap π.symm
        (fun T => (((s (T.map π.symm.toEmbedding))⁻¹ : ℤˣ) : ℤ))
        (reindexChains e.toLinearMap π (fun S => ((s S : ℤˣ) : ℤ)) f) = f := by
  funext T
  rw [reindexChains_apply, reindexChains_apply, map_map_symm_toEmbedding, map_zsmul, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  exact e.symm_apply_apply (f T)

/-- `reindexChains` undoes the renaming back with the inverse isomorphism and the inverse
signs. -/
theorem reindexChains_reindexChains_symm (e : V ≃ₗ[k] W) (π : Equiv.Perm (Fin n))
    (s : Finset (Fin n) → ℤˣ) (g : Finset (Fin n) → W) :
    reindexChains e.toLinearMap π (fun S => ((s S : ℤˣ) : ℤ))
        (reindexChains e.symm.toLinearMap π.symm
          (fun T => (((s (T.map π.symm.toEmbedding))⁻¹ : ℤˣ) : ℤ)) g) = g := by
  funext S
  rw [reindexChains_apply, reindexChains_apply, map_symm_map_toEmbedding, map_zsmul, smul_smul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  exact e.apply_symm_apply (g S)

end Reindex

/-- The sign of the exchange of two blocks of `n` variables on a set `J` of variables: minus one
to the product of the numbers of elements of `J` in the first and in the second block. -/
def blockSign (J : Finset (Fin (n + n))) : ℤˣ :=
  (-1) ^ ((J.filter (fun j : Fin (n + n) => j.val < n)).card *
    (J.filter (fun j : Fin (n + n) => n ≤ j.val)).card)

/-- The exchange of two blocks of `n` variables adds `n` to the indices of the first block and
subtracts `n` from those of the second block. -/
theorem finAddFlip_val (j : Fin (n + n)) :
    ((finAddFlip j : Fin (n + n)) : ℕ) = if j.val < n then j.val + n else j.val - n := by
  induction j using Fin.addCases with
  | left q =>
    rw [finAddFlip_apply_castAdd, Fin.val_natAdd, Fin.val_castAdd, if_pos q.isLt, add_comm]
  | right q =>
    rw [finAddFlip_apply_natAdd, Fin.val_natAdd, Fin.val_castAdd, if_neg (by omega)]
    omega

/-- The order of two variables after the exchange of the two blocks: the image of `j` precedes
the image of `i` if `i` is in the first block and `j` precedes `i` or is in the second block, or
if both are in the second block and `j` precedes `i`. -/
theorem finAddFlip_lt_iff (i j : Fin (n + n)) :
    (finAddFlip j : Fin (n + n)) < finAddFlip i ↔
      if i.val < n then (j < i ∨ n ≤ j.val) else (n ≤ j.val ∧ j < i) := by
  rw [Fin.lt_def, finAddFlip_val, finAddFlip_val, Fin.lt_def]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> omega

/-- The signs `blockSign` make up for the change of the order of the variables under the
exchange of the two blocks. -/
theorem blockSign_insert (J : Finset (Fin (n + n))) (i : Fin (n + n)) (hi : i ∉ J) :
    blockSign (insert i J) * (-1) ^ (J.filter (· < i)).card =
      blockSign J * (-1) ^ ((J.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).filter
        (· < (finAddFlip : Equiv.Perm (Fin (n + n))) i)).card := by
  have h1 : ((J.map (finAddFlip : Equiv.Perm (Fin (n + n))).toEmbedding).filter
      (· < (finAddFlip : Equiv.Perm (Fin (n + n))) i)).card =
      (J.filter (fun j => (finAddFlip j : Fin (n + n)) < finAddFlip i)).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  rw [h1]
  by_cases hin : i.val < n
  · have h2 : J.filter (fun j => (finAddFlip j : Fin (n + n)) < finAddFlip i) =
        J.filter (· < i) ∪ J.filter (fun j : Fin (n + n) => n ≤ j.val) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun j _ => ?_
      rw [finAddFlip_lt_iff, if_pos hin]
    have h3 : Disjoint (J.filter (· < i)) (J.filter (fun j : Fin (n + n) => n ≤ j.val)) := by
      rw [Finset.disjoint_filter]
      intro j _ hji hnj
      rw [Fin.lt_def] at hji
      omega
    have h4 : (insert i J).filter (fun j : Fin (n + n) => j.val < n) =
        insert i (J.filter (fun j : Fin (n + n) => j.val < n)) := by
      rw [Finset.filter_insert, if_pos hin]
    have h5 : (insert i J).filter (fun j : Fin (n + n) => n ≤ j.val) =
        J.filter (fun j : Fin (n + n) => n ≤ j.val) := by
      rw [Finset.filter_insert, if_neg (by omega)]
    have h6 : i ∉ J.filter (fun j : Fin (n + n) => j.val < n) := fun h =>
      hi (Finset.mem_filter.1 h).1
    rw [h2, Finset.card_union_of_disjoint h3, blockSign, blockSign, h4, h5,
      Finset.card_insert_of_notMem h6, ← pow_add, ← pow_add]
    congr 1
    ring
  · have h2 : J.filter (fun j => (finAddFlip j : Fin (n + n)) < finAddFlip i) =
        J.filter (fun j => n ≤ j.val ∧ j < i) := by
      refine Finset.filter_congr fun j _ => ?_
      rw [finAddFlip_lt_iff, if_neg hin]
    have h3 : J.filter (· < i) =
        J.filter (fun j : Fin (n + n) => j.val < n) ∪ J.filter (fun j => n ≤ j.val ∧ j < i) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr fun j _ => ?_
      rw [Fin.lt_def]
      omega
    have h3' : Disjoint (J.filter (fun j : Fin (n + n) => j.val < n))
        (J.filter (fun j => n ≤ j.val ∧ j < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ hjn hnj
      omega
    have h4 : (insert i J).filter (fun j : Fin (n + n) => j.val < n) =
        J.filter (fun j : Fin (n + n) => j.val < n) := by
      rw [Finset.filter_insert, if_neg hin]
    have h5 : (insert i J).filter (fun j : Fin (n + n) => n ≤ j.val) =
        insert i (J.filter (fun j : Fin (n + n) => n ≤ j.val)) := by
      rw [Finset.filter_insert, if_pos (by omega)]
    have h6 : i ∉ J.filter (fun j : Fin (n + n) => n ≤ j.val) := fun h =>
      hi (Finset.mem_filter.1 h).1
    rw [h2, h3, Finset.card_union_of_disjoint h3', blockSign, blockSign, h4, h5,
      Finset.card_insert_of_notMem h6, ← pow_add, ← pow_add]
    have h7 : ∀ a b m : ℕ, a * (b + 1) + (a + m) = a * b + m + 2 * a := fun a b m => by ring
    rw [h7, pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

namespace BimoduleComplex

/-- If `e` carries the piece of degree `(p, b)` of `P` into the piece of degree `(p', b')` of
`Q`, then `reindexChains` carries the Koszul chains of degree `(i, p, b)` of `P` to Koszul
chains of degree `(i, p', b')` of `Q`. -/
theorem reindexChains_mem_koszulChains {P Q : BimoduleComplex k n}
    (e : P.carrier →ₗ[k] Q.carrier) (π : Equiv.Perm (Fin n)) (s : Finset (Fin n) → ℤ)
    {p b p' b' : ℤ} (he : ∀ x ∈ P.piece p b, e x ∈ Q.piece p' b') (i : ℤ)
    {f : Finset (Fin n) → P.carrier} (hf : f ∈ P.koszulChains i p b) :
    reindexChains e π s f ∈ Q.koszulChains i p' b' := by
  rw [mem_koszulChains] at hf ⊢
  intro S
  rw [reindexChains_apply]
  have hS : ((S.map π.toEmbedding).card : ℤ) = S.card := by rw [Finset.card_map]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact zsmul_mem (he _ ((hf _).1 (hS.trans h))) _
  · rw [(hf _).2 (fun h' => h (hS.symm.trans h')), map_zero, smul_zero]

/-- Renaming the variables of the Koszul complex.  Let `e` be a linear isomorphism between two
complexes of graded bimodules that intertwines `θ (π i)` with `c θ i` for a permutation `π` of
the variables and a sign `c`, commutes with the differentials up to a unit `u`, and shifts the
degrees by `(p₀, b₀)`; let `ε` be signs that make up for the change of the order of the
variables.  Then the two complexes have the same triply graded homology, up to the shift. -/
theorem tripleHomology_equiv_of_reindex {P Q : BimoduleComplex k n}
    (e : P.carrier ≃ₗ[k] Q.carrier) (π : Equiv.Perm (Fin n)) (c : ℤˣ) (u : kˣ)
    (ε : Finset (Fin n) → ℤˣ) (p₀ b₀ : ℤ)
    (hθ : ∀ i x, e (P.theta (π i) x) = (c : ℤ) • Q.theta i (e x))
    (hε : ∀ (J : Finset (Fin n)) (i : Fin n), i ∉ J →
      ε (insert i J) * (-1) ^ (J.filter (· < i)).card =
        ε J * (-1) ^ ((J.map π.toEmbedding).filter (· < π i)).card)
    (hd : ∀ x, e (P.d x) = (u : k) • Q.d (e x))
    (hpiece : ∀ a b, (P.piece a b).map e.toLinearMap = Q.piece (a + p₀) (b + b₀))
    (i p b : ℤ) :
    Nonempty (tripleHomology P i p b ≃ₗ[k] tripleHomology Q i (p + p₀) (b + b₀)) := by
  have he : ∀ a b, ∀ x ∈ P.piece a b, e.toLinearMap x ∈ Q.piece (a + p₀) (b + b₀) :=
    fun a b x hx => by
      rw [← hpiece]
      exact Submodule.mem_map_of_mem hx
  have he' : ∀ a b, ∀ y ∈ Q.piece a b, e.symm.toLinearMap y ∈ P.piece (a + -p₀) (b + -b₀) :=
    fun a b y hy => by
      have h := hpiece (a + -p₀) (b + -b₀)
      rw [neg_add_cancel_right, neg_add_cancel_right] at h
      rw [← h] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' : e.symm.toLinearMap (e.toLinearMap x) = x := e.symm_apply_apply x
      rw [hx']
      exact hx
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = reindexChains (n := n) e.toLinearMap π
      (fun S => ((ε S * c ^ S.card : ℤˣ) : ℤ)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = reindexChains (n := n) e.symm.toLinearMap π.symm
      (fun T => (((ε (T.map π.symm.toEmbedding) *
        c ^ (T.map π.symm.toEmbedding).card)⁻¹ : ℤˣ) : ℤ)) := ⟨_, rfl⟩
  have hψφ : ∀ f, ψ (φ f) = f := fun f => by
    rw [hφdef, hψdef]
    exact reindexChains_symm_reindexChains e π (fun S => ε S * c ^ S.card) f
  have hφψ : ∀ g, φ (ψ g) = g := fun g => by
    rw [hφdef, hψdef]
    exact reindexChains_reindexChains_symm e π (fun S => ε S * c ^ S.card) g
  have hφ : ∀ f, Q.hochschildDiff (φ f) = φ (P.hochschildDiff f) := fun f => by
    rw [hφdef]
    exact koszulDiff_reindexChains P.theta Q.theta e.toLinearMap π c ε hθ hε f
  have hφmem : ∀ (i p b : ℤ) (f : Finset (Fin n) → P.carrier), f ∈ P.koszulChains i p b →
      φ f ∈ Q.koszulChains (i + 0) (p + p₀) (b + b₀) := fun i p b f hf => by
    rw [add_zero, hφdef]
    exact reindexChains_mem_koszulChains _ π _ (he p b) i hf
  have hψmem : ∀ (i p b : ℤ) (g : Finset (Fin n) → Q.carrier), g ∈ Q.koszulChains i p b →
      ψ g ∈ P.koszulChains (i + 0) (p + -p₀) (b + -b₀) := fun i p b g hg => by
    rw [add_zero, hψdef]
    exact reindexChains_mem_koszulChains _ π.symm _ (he' p b) i hg
  have hvert : ∀ f, φ (P.vert f) = (u : k) • Q.vert (φ f) := fun f => by
    funext S
    rw [hφdef, Pi.smul_apply, vert_apply, reindexChains_apply, reindexChains_apply, vert_apply,
      map_zsmul, smul_comm]
    congr 1
    exact hd _
  have h0 : ∀ (X : BimoduleComplex k n) (i p b : ℤ) (x : Finset (Fin n) → X.carrier),
      x ∈ X.koszulChains i p b →
        (0 : (Finset (Fin n) → X.carrier) →ₗ[k] _) x ∈ X.koszulChains (i + 1) (p - 2) b :=
    fun X i p b x _ => by
      rw [LinearMap.zero_apply]
      exact zero_mem _
  let Φ : ChainHom P Q 0 p₀ b₀ := ⟨φ, hφmem, hφ⟩
  let Ψ : ChainHom Q P 0 (-p₀) (-b₀) := ⟨ψ, hψmem, fun g => by
    have h := hφ (ψ g)
    rw [hφψ] at h
    rw [h, hψφ]⟩
  refine tripleHomology_equiv_of_bijective Φ u hvert (fun i p b i' p' b' hi hp hb => ?_) i p b
    (add_zero i) rfl rfl
  have hi' : i' + 0 = i := by omega
  have hp' : p' + -p₀ = p := by omega
  have hb' : b' + -b₀ = b := by omega
  refine ⟨Function.LeftInverse.injective (g := Ψ.hom i' p' b' hi' hp' hb') fun z =>
      Φ.hom_hom_eq Ψ 0 (h0 P) (fun f => ?_) i p b hi hp hb hi' hp' hb' z,
    Function.RightInverse.surjective (g := Ψ.hom i' p' b' hi' hp' hb') fun y =>
      Ψ.hom_hom_eq Φ 0 (h0 Q) (fun g => ?_) i' p' b' hi' hp' hb' hi hp hb y⟩
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
    exact sub_eq_zero.2 (hψφ f)
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
    exact sub_eq_zero.2 (hφψ g)

/-- Exchanging two blocks of `n` variables.  A linear isomorphism between two complexes of
graded bimodules over the polynomial ring in `n + n` variables that intertwines the operator
`θ` of each variable with minus the operator `θ` of the corresponding variable of the other
block, commutes with the differentials and preserves the degrees, induces isomorphisms on
triply graded homology. -/
theorem tripleHomology_equiv_of_blockSwap {P Q : BimoduleComplex k (n + n)}
    (e : P.carrier ≃ₗ[k] Q.carrier)
    (hθ₁ : ∀ (q : Fin n) x, e (P.theta (Fin.natAdd n q) x) = -Q.theta (Fin.castAdd n q) (e x))
    (hθ₂ : ∀ (q : Fin n) x, e (P.theta (Fin.castAdd n q) x) = -Q.theta (Fin.natAdd n q) (e x))
    (hd : ∀ x, e (P.d x) = Q.d (e x))
    (hpiece : ∀ a b, (P.piece a b).map e.toLinearMap = Q.piece a b) (i p b : ℤ) :
    Nonempty (tripleHomology P i p b ≃ₗ[k] tripleHomology Q i p b) := by
  have hθ : ∀ j x, e (P.theta ((finAddFlip : Equiv.Perm (Fin (n + n))) j) x) =
      (((-1 : ℤˣ) : ℤ)) • Q.theta j (e x) := by
    intro j x
    rw [Units.val_neg, Units.val_one, neg_smul, one_smul]
    induction j using Fin.addCases with
    | left q =>
      rw [finAddFlip_apply_castAdd]
      exact hθ₁ q x
    | right q =>
      rw [finAddFlip_apply_natAdd]
      exact hθ₂ q x
  have h := tripleHomology_equiv_of_reindex e (finAddFlip : Equiv.Perm (Fin (n + n))) (-1) 1
    blockSign 0 0 hθ blockSign_insert
    (fun x => by rw [Units.val_one, one_smul]; exact hd x)
    (fun a b => by rw [add_zero, add_zero]; exact hpiece a b) i p b
  rwa [add_zero, add_zero] at h

end BimoduleComplex

end Soergel
