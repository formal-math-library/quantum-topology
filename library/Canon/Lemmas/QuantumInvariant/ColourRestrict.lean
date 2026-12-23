/-
Restriction of a sum of highest weight modules to a set of colours.
-/
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.ColourLinear

/-!
# Restriction of a sum of highest weight modules to a set of colours

The basis vectors of a sum of highest weight modules whose colours lie in a set `S` span a
module of its own, the sum of the modules `V_μ` with `μ` in `S` that occur.  Its braiding is the
restriction of the braiding, and the state sum `QuantumInvariant.IsLinkValue.braidValue` of a
braid word whose components carry colours that are combinations of the `V_μ` with `μ` in `S`
only sees the states all of whose colours are in `S`, because the braiding exchanges the colours
of the two factors.

The sub-sum is described by an injective map `e` from an index type onto the basis vectors with
colours in `S`; restriction is `Matrix.submatrix` along `e`.

## Main results

* `QuantumInvariant.isHighestWeightSum_restrict_of_range`,
  `QuantumInvariant.braiding_restrict_of_range`: the sub-sum is a sum of highest weight modules,
  and its braiding is the restriction of the braiding.
* `QuantumInvariant.exists_restrictRep`: the state sum with colours supported in `S` is the
  state sum of the sub-sum.
-/

namespace QuantumInvariant

open IsLinkValue

open QuantumGroup

open scoped Kronecker

section Coarse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {W W' : Type*}

/-- A matrix that is block diagonal for a colouring is block diagonal for a coarser one. -/
theorem mem_blockSubring_of_forall {col : ι → W} {col' : ι → W'}
    (h : ∀ a b, col a = col b → col' a = col' b) {M : Matrix ι ι K}
    (hM : M ∈ blockSubring col) : M ∈ blockSubring col' :=
  fun a b hab => hM a b fun hcol => hab (h a b hcol)

variable {β : Type*} [Fintype β] [DecidableEq β] {col : ι → W} {w : W} {e : β → ι}

/-- The inverse of an invertible matrix that exchanges the colours restricts, on the pairs of
indices of a block, to the inverse of the restriction. -/
theorem inv_submatrix_prodMap_of_exchange (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) (hdet : IsUnit c.det) :
    (c.submatrix (Prod.map e e) (Prod.map e e))⁻¹ =
      c⁻¹.submatrix (Prod.map e e) (Prod.map e e) := by
  have he₂ : Function.Injective (Prod.map e e) := he.prodMap he
  refine Matrix.inv_eq_right_inv ?_
  rw [← submatrix_mul_of_forall_eq_zero he₂ c c⁻¹, Matrix.mul_nonsing_inv _ hdet,
    Matrix.submatrix_one _ he₂]
  intro p q k hk
  by_cases h : c (Prod.map e e p) k = 0
  · rw [h, zero_mul]
  · obtain ⟨h1, h2⟩ := hc _ _ h
    refine absurd ((mem_range_prodMap_iff hrange k).2 ?_) hk
    rw [← h1, ← h2]
    exact Prod.ext ((hrange _).1 ⟨p.2, rfl⟩) ((hrange _).1 ⟨p.1, rfl⟩)

end Coarse

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix β β K)
variable {e : β → ι} {col : ι → I → ℤ} {S : Set (I → ℤ)}

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
/-- The indices of the sub-sum are those whose colour lies in the set, said with the colouring
by the truth value of the membership. -/
theorem mem_range_iff_mem_eq_true (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S) (a : ι) :
    a ∈ Set.range e ↔ (col a ∈ S) = True :=
  (hrange a).trans ⟨fun h => eq_true h, fun h => of_eq_true h⟩

omit [Fintype I] [DecidableEq I] in
/-- A matrix that is block diagonal for the colours is block diagonal for the membership of the
colours in a set. -/
theorem mem_blockSubring_mem {M : Matrix ι ι K} (hM : M ∈ blockSubring col) :
    M ∈ blockSubring fun a => col a ∈ S :=
  mem_blockSubring_of_forall (fun a b h => by rw [h]) hM

/-- A vector of the sub-sum is a weight vector of the restricted module exactly when its
extension by zero is a weight vector of the module. -/
theorem isWeightVector_extend_iff_of_range (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) (μ : I → ℤ) (x : β → K) :
    IsWeightVector C s ρ μ (Function.extend e x 0) ↔ IsWeightVector C s ρ' μ x := by
  unfold IsWeightVector
  refine forall_congr' fun i => ?_
  rw [mulVec_extend he (mem_range_iff_mem_eq_true hrange) (mem_blockSubring_mem (hblock _)),
    ← hρ', smul_extend_zero, (extend_zero_injective he).eq_iff]

/-- A vector of the sub-sum is singular in the restricted module exactly when its extension by
zero is singular in the module. -/
theorem isSingular_extend_iff_of_range (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) (x : β → K) :
    IsSingular C s ρ (Function.extend e x 0) ↔ IsSingular C s ρ' x := by
  unfold IsSingular
  refine forall_congr' fun i => ?_
  rw [mulVec_extend he (mem_range_iff_mem_eq_true hrange) (mem_blockSubring_mem (hblock _)),
    ← hρ']
  exact (extend_zero_injective he).eq_iff' (extend_zero_zero e)

/-- The basis vectors of a sum of highest weight modules whose colours lie in a set span a sum
of highest weight modules, with the same colours. -/
theorem isHighestWeightSum_restrict_of_range (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) :
    IsLinkValue.IsHighestWeightSum C s ρ' (col ∘ e) := by
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  refine ⟨fun u a b hab => ?_, fun b₀ => ?_⟩
  · rw [hρ']
    exact hρ.1 u (e a) (e b) hab
  have hS : col (e b₀) ∈ S := (hrange _).1 ⟨b₀, rfl⟩
  obtain ⟨⟨z, hz0, hzsupp, hzwt, hzsing⟩, hcyc⟩ := hρ.2 (e b₀)
  have hsupp : ∀ x : β → K, (∀ b, col (e b) ≠ col (e b₀) → x b = 0) →
      ∀ a, col a ≠ col (e b₀) → Function.extend e x 0 a = 0 := by
    intro x hx a ha
    by_cases har : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := har
      rw [he.extend_apply]
      exact hx b ha
    · rw [Function.extend_apply' _ _ _ har, Pi.zero_apply]
  have hz : z = Function.extend e (z ∘ e) 0 := by
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [he.extend_apply, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply]
      exact hzsupp a fun h => ha ((hrange a).2 (h ▸ hS))
  refine ⟨⟨z ∘ e, fun h0 => hz0 ?_, fun b hb => hzsupp (e b) hb, ?_, ?_⟩,
    fun y hy0 hy t ht => ?_⟩
  · rw [hz, h0, extend_zero_zero]
  · rw [← isWeightVector_extend_iff_of_range C s ρ ρ' he hrange hblock hρ', ← hz]
    exact hzwt
  · rw [← isSingular_extend_iff_of_range C s ρ ρ' he hrange hblock hρ', ← hz]
    exact hzsing
  · obtain ⟨u, hu⟩ := hcyc (Function.extend e y 0)
      (fun h0 => hy0 (extend_zero_injective he (h0.trans (extend_zero_zero e).symm)))
      (hsupp y hy) (Function.extend e t 0) (hsupp t ht)
    refine ⟨u, extend_zero_injective he ?_⟩
    show Function.extend e ((ρ' u).mulVec y) 0 = Function.extend e t 0
    rw [hρ', ← mulVec_extend he (mem_range_iff_mem_eq_true hrange)
      (mem_blockSubring_mem (hblock _))]
    exact hu

/-- A matrix with the two properties of the braiding of a sum of highest weight modules
restricts, on the tensor square of the sub-sum of the colours in a set, to a matrix with the two
properties of the braiding of the sub-sum. -/
theorem isBraiding_restrict_of_range (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) :
    IsBraiding C s ρ' (c.submatrix (Prod.map e e) (Prod.map e e)) := by
  have he₂ : Function.Injective (Prod.map e e) := he.prodMap he
  have hr₂ := mem_range_prodMap_iff (mem_range_iff_mem_eq_true hrange)
  have hcoarse : ∀ {M : Matrix (ι × ι) (ι × ι) K},
      M ∈ blockSubring (fun p : ι × ι => (col p.1, col p.2)) →
      M ∈ blockSubring fun p : ι × ι => (col p.1 ∈ S, col p.2 ∈ S) := fun hM =>
    mem_blockSubring_of_forall (fun p q h => by
      rw [Prod.mk.injEq] at h
      rw [h.1, h.2]) hM
  have hE : ∀ i, tensorE C s ρ' i =
      (tensorE C s ρ i).submatrix (Prod.map e e) (Prod.map e e) := fun i => by
    show _ = (ρ _ ⊗ₖ (1 : Matrix ι ι K)).submatrix (Prod.map e e) (Prod.map e e) +
      (ρ _ ⊗ₖ ρ _).submatrix (Prod.map e e) (Prod.map e e)
    rw [kronecker_submatrix_prodMap, kronecker_submatrix_prodMap, Matrix.submatrix_one _ he,
      ← hρ', ← hρ']
    rfl
  have hF : ∀ i, tensorF C s ρ' i =
      (tensorF C s ρ i).submatrix (Prod.map e e) (Prod.map e e) := fun i => by
    show _ = (ρ _ ⊗ₖ ρ _).submatrix (Prod.map e e) (Prod.map e e) +
      ((1 : Matrix ι ι K) ⊗ₖ ρ _).submatrix (Prod.map e e) (Prod.map e e)
    rw [kronecker_submatrix_prodMap, kronecker_submatrix_prodMap, Matrix.submatrix_one _ he,
      ← hρ', ← hρ']
    rfl
  have hK : ∀ γ, tensorK C s ρ' γ =
      (tensorK C s ρ γ).submatrix (Prod.map e e) (Prod.map e e) := fun γ => by
    unfold tensorK
    rw [kronecker_submatrix_prodMap, ← hρ']
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_, fun κ ν z y hz hy hys => ?_⟩
  · rw [hE, ← submatrix_mul_of_mem_blockSubring_right he₂ hr₂ c
        (hcoarse (tensorE_mem_blockSubring C s ρ hblock i)), hc.1 i,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂
        (hcoarse (tensorE_mem_blockSubring C s ρ hblock i)) c]
  · rw [hF, ← submatrix_mul_of_mem_blockSubring_right he₂ hr₂ c
        (hcoarse (tensorF_mem_blockSubring C s ρ hblock i)), hc.2.1 i,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂
        (hcoarse (tensorF_mem_blockSubring C s ρ hblock i)) c]
  · rw [hK, ← submatrix_mul_of_mem_blockSubring_right he₂ hr₂ c
        (hcoarse (tensorK_mem_blockSubring C s ρ hblock γ)), hc.2.2.1 γ,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂
        (hcoarse (tensorK_mem_blockSubring C s ρ hblock γ)) c]
  · have h4 := hc.2.2.2 κ ν _ _
      ((isWeightVector_extend_iff_of_range C s ρ ρ' he hrange hblock hρ' κ z).2 hz)
      ((isWeightVector_extend_iff_of_range C s ρ ρ' he hrange hblock hρ' ν y).2 hy)
      ((isSingular_extend_iff_of_range C s ρ ρ' he hrange hblock hρ' y).2 hys)
    rw [extend_mul_extend he z y, extend_mul_extend he y z] at h4
    funext p
    have h5 := congrFun h4 (Prod.map e e p)
    rw [mulVec_extend_apply he₂, Pi.smul_apply, he₂.extend_apply] at h5
    exact h5

/-- **The braiding of a sub-sum.** The braiding of a sum of highest weight modules restricts,
on the tensor square of the sub-sum of the colours in a set, to the braiding of the sub-sum. -/
theorem braiding_restrict_of_range (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (he : Function.Injective e) (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e)
    (w₀ : List I) (hw₀ : C.IsLongestWord w₀) :
    braiding C s ρ' ρ' w₀ = (braiding C s ρ ρ w₀).submatrix (Prod.map e e) (Prod.map e e) :=
  IsBraiding.unique C s ρ' hq (col ∘ e)
    (isHighestWeightSum_restrict_of_range C s ρ ρ' he hrange hρ hρ')
    (isBraiding_braiding C s hq ρ' (col ∘ e)
      (isHighestWeightSum_restrict_of_range C s ρ ρ' he hrange hρ hρ') w₀ hw₀)
    (isBraiding_restrict_of_range C s ρ ρ' he hrange (fun u a b hab => hρ.1 u a b hab) hρ'
      (isBraiding_braiding C s hq ρ col hρ w₀ hw₀))

end Module

section StateSum

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {K : Type*} [Field K] {W : Type*} {col : ι → W} {S : Set W} {e : β → ι}

omit [DecidableEq β] in
/-- **The state sum only sees the colours of its weights.** When the colour of every
component is a combination of colours of a set `S`, the state sum of a braid word, for matrices
that preserve and exchange the colours, is the sum over the states all of whose colours are in
`S`: a state with a colour outside `S` has the same colour at the first slot of that component,
where its weight vanishes. -/
theorem sum_weight_mul_eq_sum_submatrix (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a ∈ S) {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → W → K) (hω : ∀ k μ, μ ∉ S → ω k μ = 0) :
    ∑ f : Fin n → ι,
      (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f =
      ∑ g : Fin n → β,
        (∏ j : Fin n,
            if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
                ReshetikhinTuraev.Component.mk w j then
              ω (ReshetikhinTuraev.Component.mk w j) (col (e (g j)))
            else 1) *
          ((powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K).submatrix
            (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g)) g g := by
  symm
  refine Finset.sum_of_injOn (fun g : Fin n → β => e ∘ g) he.comp_left.injOn
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun f _ hf => ?_) fun g _ => rfl
  have hf' : ¬ ∀ j, col (f j) ∈ S := fun h =>
    hf (by
      choose g hg using fun j => (hrange (f j)).2 (h j)
      exact ⟨g, Finset.mem_coe.2 (Finset.mem_univ _), funext hg⟩)
  obtain ⟨j₀, hj₀⟩ := not_forall.1 hf'
  by_cases hM : (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f = 0
  · rw [hM, mul_zero]
  · obtain ⟨j₁, hj₁, hfirst, -⟩ := exists_first_slot w (ReshetikhinTuraev.Component.mk w j₀)
    have h0 : col (f j₁) = col (f j₀) :=
      col_eq_of_powOp_mul_wordOp_ne_zero col hG hc w f hM _ _ hj₁
    rw [Finset.prod_eq_zero (Finset.mem_univ j₁), zero_mul]
    rw [if_pos hfirst, hω]
    rw [h0]
    exact hj₀

end StateSum

section Main

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **Restriction to a set of colours.** The basis vectors of a sum of highest weight modules
whose colours lie in a set `S` span a sum of highest weight modules, and the state sum of a
braid word whose components carry combinations of colours of `S` is the state sum of this
sub-sum. -/
theorem exists_restrictRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (S : Set (I → ℤ))
    [DecidablePred (· ∈ S)] :
    ∃ ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix {a : ι // col a ∈ S} {a : ι // col a ∈ S} K,
      (∀ u a b, ρ' u a b = ρ u a.1 b.1) ∧
      IsLinkValue.IsHighestWeightSum C s ρ' (fun a => col a.1) ∧
      ∀ w₀ : List I, C.IsLongestWord w₀ → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K), (∀ k μ, μ ∉ S → ω k μ = 0) →
          braidValue C s ρ col (braiding C s ρ ρ w₀) w ω =
            braidValue C s ρ' (fun a => col a.1) (braiding C s ρ' ρ' w₀) w ω := by
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  have he : Function.Injective (Subtype.val : {a : ι // col a ∈ S} → ι) :=
    Subtype.val_injective
  have hrange : ∀ a, a ∈ Set.range (Subtype.val : {a : ι // col a ∈ S} → ι) ↔ col a ∈ S :=
    fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hrange' := mem_range_iff_mem_eq_true hrange
  let ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
      Matrix {a : ι // col a ∈ S} {a : ι // col a ∈ S} K :=
    { toFun := fun u => (ρ u).submatrix Subtype.val Subtype.val
      map_one' := by
        rw [map_one]
        exact Matrix.submatrix_one _ he
      map_mul' := fun u v => by
        rw [map_mul]
        exact submatrix_mul_of_mem_blockSubring_right he hrange' _
          (mem_blockSubring_mem (hblock v))
      map_zero' := by
        rw [map_zero]
        rfl
      map_add' := fun u v => by
        rw [map_add]
        rfl
      commutes' := fun r => by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          ← Matrix.submatrix_one (α := K) _ he]
        rfl }
  have hρ' : ∀ u, ρ' u = (ρ u).submatrix Subtype.val Subtype.val := fun _ => rfl
  refine ⟨ρ', fun _ _ _ => rfl, isHighestWeightSum_restrict_of_range C s ρ ρ' he hrange hρ hρ',
    ?_⟩
  intro w₀ hw₀ n w ω hω
  obtain ⟨hc, hdet⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  have hc' := braiding_restrict_of_range C s ρ ρ' hq he hrange hρ hρ' w₀ hw₀
  have hcS : ∀ p q, braiding C s ρ ρ w₀ p q ≠ 0 →
      (col p.1 ∈ S) = (col q.2 ∈ S) ∧ (col p.2 ∈ S) = (col q.1 ∈ S) := fun p q h => by
    obtain ⟨h1, h2⟩ := hc p q h
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  have hinv : (braiding C s ρ' ρ' w₀)⁻¹ =
      (braiding C s ρ ρ w₀)⁻¹.submatrix (Prod.map Subtype.val Subtype.val)
        (Prod.map Subtype.val Subtype.val) := by
    rw [hc']
    exact inv_submatrix_prodMap_of_exchange he hrange' hcS hdet
  have hG : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b := fun a b h => by_contra fun hab => h (hblock _ a b hab)
  unfold braidValue
  rw [sum_weight_mul_eq_sum_submatrix he hrange hG hc w ω hω,
    powOp_mul_submatrix he hrange' (fun a b h => by rw [hG a b h]),
    wordOp_submatrix he hrange' hcS hc' hinv]
  rfl

end Main

end QuantumInvariant
