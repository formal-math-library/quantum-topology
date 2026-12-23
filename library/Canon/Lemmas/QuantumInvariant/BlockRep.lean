/-
The block of one colour of a sum of highest weight modules.
-/
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.TensorGeneration
import Canon.Lemmas.QuantumInvariant.SlotWeight
import Canon.Lemmas.Braid.Geometric

/-!
# Restriction of a sum of highest weight modules to a block

The block of colour `wt` of a sum of highest weight modules is a module of its own, the
irreducible module of highest weight `wt`.  On a braid word the state sum
`QuantumInvariant.IsLinkValue.braidValue` in which all the components of the closure are coloured
by `wt` only sees the states all of whose colours are `wt`, because the braiding exchanges the
colours of the two factors; so it is the framed state sum `QuantumInvariant.wordTrace` of the
block.

The block is described by an injective map `e` from an index type onto the basis vectors of
colour `wt`; restriction to the block is `Matrix.submatrix` along `e`, and a vector of the block
is extended by zero with `Function.extend`.

## Main results

* `QuantumInvariant.blockSubring`: the subring of the matrices that are block diagonal for a
  colouring.
* `QuantumInvariant.braiding_exchange_and_isUnit`: the braiding of a sum of highest weight
  modules exchanges the colours, and it is invertible.
* `QuantumInvariant.isHighestWeightSum_restrict`, `QuantumInvariant.braiding_restrict`: the block
  is a highest weight module, and its braiding is the restriction of the braiding.
* `QuantumInvariant.exists_blockRep`: the state sum of a braid word with all components
  coloured by `wt` is the framed state sum of the block of colour `wt`.
-/

namespace QuantumInvariant

open IsLinkValue

open QuantumGroup

open scoped Kronecker TensorProduct

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {W : Type*}

/-- The matrices that are block diagonal for a colouring of the basis: the entries between
basis vectors of different colours vanish. -/
def blockSubring (col : ι → W) : Subring (Matrix ι ι K) where
  carrier := {M | ∀ a b, col a ≠ col b → M a b = 0}
  mul_mem' := fun {M N} hM hN a b hab => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hac : col a = col c
    · rw [hN c b (hac ▸ hab), mul_zero]
    · rw [hM a c hac, zero_mul]
  one_mem' := fun a b hab => Matrix.one_apply_ne fun h => hab (congrArg col h)
  add_mem' := fun {M N} hM hN a b hab => by
    rw [Matrix.add_apply, hM a b hab, hN a b hab, add_zero]
  zero_mem' := fun _ _ _ => rfl
  neg_mem' := fun {M} hM a b hab => by rw [Matrix.neg_apply, hM a b hab, neg_zero]

/-- A scalar multiple of a block diagonal matrix is block diagonal. -/
theorem smul_mem_blockSubring {col : ι → W} (a : K) {M : Matrix ι ι K}
    (hM : M ∈ blockSubring col) : a • M ∈ blockSubring col := fun x y hxy => by
  rw [Matrix.smul_apply, hM x y hxy, smul_zero]

/-- The Kronecker product of two block diagonal matrices is block diagonal for the pairs of
colours. -/
theorem kronecker_mem_blockSubring {col : ι → W} {M N : Matrix ι ι K}
    (hM : M ∈ blockSubring col) (hN : N ∈ blockSubring col) :
    M ⊗ₖ N ∈ blockSubring fun p : ι × ι => (col p.1, col p.2) := fun p q hpq => by
  rw [Matrix.kroneckerMap_apply]
  by_cases h1 : col p.1 = col q.1
  · have h2 : col p.2 ≠ col q.2 := fun h2 => hpq (Prod.ext h1 h2)
    rw [hN _ _ h2, mul_zero]
  · rw [hM _ _ h1, zero_mul]

/-- A block diagonal matrix commutes with the diagonal matrices that are constant on the
blocks. -/
theorem mul_diagonal_comp_of_mem_blockSubring {col : ι → W} {M : Matrix ι ι K}
    (hM : M ∈ blockSubring col) (φ : W → K) :
    M * Matrix.diagonal (fun a => φ (col a)) = Matrix.diagonal (fun a => φ (col a)) * M := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : col a = col b
  · rw [hab, mul_comm]
  · rw [hM a b hab, zero_mul, mul_zero]

end Block

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The weight projections of a block diagonal module are block diagonal. -/
theorem weightProj_mem_blockSubring (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {W : Type*} {col : ι → W}
    (hblock : ∀ u, ρ u ∈ blockSubring col) (μ : I → ℤ) :
    weightProj C s ρ μ ∈ blockSubring col := by
  classical
  intro a b hab
  set D : Matrix ι ι K := Matrix.diagonal fun c => if col c = col b then (1 : K) else 0 with hD
  have hDwt : ∀ ν, ∀ x ∈ weightVectors C s ρ ν, D.mulVec x ∈ weightVectors C s ρ ν := by
    intro ν x hx i
    rw [Matrix.mulVec_mulVec, hD,
      mul_diagonal_comp_of_mem_blockSubring (hblock _) fun c => if c = col b then (1 : K) else 0,
      ← Matrix.mulVec_mulVec, hx i, Matrix.mulVec_smul]
  have hcomm : weightProj C s ρ μ * D = D * weightProj C s ρ μ := by
    refine matrix_ext_of_weightVectors hW fun ν x hx => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases hν : ν = μ
    · subst hν
      rw [weightProj_mulVec_of_mem hq hW (hDwt ν x hx), weightProj_mulVec_of_mem hq hW hx]
    · rw [weightProj_mulVec_of_mem_of_ne hq hW (hDwt ν x hx) hν,
        weightProj_mulVec_of_mem_of_ne hq hW hx hν, Matrix.mulVec_zero]
  have h := congrFun (congrFun hcomm a) b
  rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos rfl, if_neg hab, mul_one,
    zero_mul] at h
  exact h

/-- The braiding of a sum of highest weight modules, along a reduced word of the longest
element of the Weyl group, exchanges the colours of the two factors, and it is invertible. -/
theorem braiding_exchange_and_isUnit (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {col : ι → I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (w : List I)
    (hw : C.IsLongestWord w) :
    (∀ p q, braiding C s ρ ρ w p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) ∧
      IsUnit (braiding C s ρ ρ w).det := by
  have hW := hρ.iSup_weightVectors_eq_top hq
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  obtain ⟨hR, R', hR', h1, -⟩ := rMatrix_mem_and_exists_inverse (k := K) (B := Matrix ι ι K)
    ⊤ (blockSubring col)
    ((blockSubring fun p : ι × ι => (col p.1, col p.2)).comap
      ((Matrix.kroneckerAlgEquiv ι ι K : _ ≃ₐ[K] _) : _ →+* Matrix (ι × ι) (ι × ι) K))
    (fun a _ T hT => smul_mem_blockSubring a hT)
    (fun a _ z hz => by
      rw [Subring.mem_comap] at hz ⊢
      have e : ((Matrix.kroneckerAlgEquiv ι ι K : _ ≃ₐ[K] _) :
          _ →+* Matrix (ι × ι) (ι × ι) K) (a • z) = a • Matrix.kroneckerAlgEquiv ι ι K z :=
        map_smul (Matrix.kroneckerAlgEquiv ι ι K) a z
      rw [e]
      exact smul_mem_blockSubring a hz)
    (fun T hT T' hT' => by
      rw [Subring.mem_comap]
      exact kronecker_mem_blockSubring hT hT')
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
    (fun μ ν => ((s ^ C.scaledWeightForm (-μ) ν : Kˣ) : K))
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _)
    (fun μ ν => by
      rw [CartanDatum.scaledWeightForm_neg_left, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one])
    (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun i t => hblock _) (fun i t => hblock _)
    (fun μ => weightProj_mem_blockSubring C s ρ hq hW hblock μ) (weightProj_mul_self hq hW)
    (fun μ ν h => weightProj_mul_of_ne hq hW h) (finite_setOf_weightProj_ne_zero hq hW)
    (finsum_weightProj hq hW)
    (fun i => by rw [eDiv, dividedPower_zero, map_one])
    (fun i => by rw [fDiv, dividedPower_zero, map_one])
    (fun i t u => by
      rw [eDiv, eDiv, eDiv, ← map_mul, dividedPower_mul_dividedPower _ _
        (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul])
    ⟨N, fun i t ht => (hN i t ht).1⟩
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) w
  rw [Subring.mem_comap] at hR hR'
  have hb : braiding C s ρ ρ w = (Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w)).submatrix id Prod.swap :=
    braiding_of_isLongestWord hw
  refine ⟨fun p q hpq => ?_, ?_⟩
  · rw [hb, Matrix.submatrix_apply, id] at hpq
    by_contra hne
    refine hpq (hR p q.swap fun heq => hne ?_)
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · refine Matrix.isUnit_det_of_right_inverse
      (B := (Matrix.kroneckerAlgEquiv ι ι K R').submatrix Prod.swap id) ?_
    rw [hb]
    have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w))
      (Matrix.kroneckerAlgEquiv ι ι K R') id (Equiv.prodComm ι ι) id
    rw [Equiv.coe_prodComm] at h2
    rw [h2, ← map_mul, h1, map_one, Matrix.submatrix_id_id]

end Braiding


section Restrict

variable {K : Type*} [Field K] {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The restriction of a product of matrices to a set of indices is the product of the
restrictions, when the terms of the product through the other indices vanish. -/
theorem submatrix_mul_of_forall_eq_zero {e : κ' → κ} (he : Function.Injective e)
    (X Y : Matrix κ κ K) (h : ∀ p q k, k ∉ Set.range e → X (e p) k * Y k (e q) = 0) :
    (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e := by
  ext p q
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun k _ hk => h p q k fun ⟨k', hk'⟩ => hk ⟨k', Finset.mem_coe.2 (Finset.mem_univ _), hk'⟩)
    fun _ _ => rfl

variable {ι β : Type*} [Fintype ι] [Fintype β]

/-- The action of a matrix on a vector extended by zero, read on the set of indices of the
vector, is the action of the restricted matrix. -/
theorem mulVec_extend_apply {e : β → ι} (he : Function.Injective e) (M : Matrix ι ι K)
    (x : β → K) (b : β) :
    M.mulVec (Function.extend e x 0) (e b) = (M.submatrix e e).mulVec x b := by
  symm
  refine Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun k _ hk => ?_) fun b' _ => ?_
  · rw [Function.extend_apply' _ _ _ fun ⟨k', hk'⟩ =>
      hk ⟨k', Finset.mem_coe.2 (Finset.mem_univ _), hk'⟩, Pi.zero_apply, mul_zero]
  · rw [he.extend_apply]
    rfl

/-- A block diagonal matrix carries the extension by zero of a vector on a block to the
extension by zero of its image under the restricted matrix. -/
theorem mulVec_extend [DecidableEq ι] {W : Type*} {col : ι → W} {w : W} {e : β → ι}
    (he : Function.Injective e) (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) {M : Matrix ι ι K}
    (hM : M ∈ blockSubring col) (x : β → K) :
    M.mulVec (Function.extend e x 0) = Function.extend e ((M.submatrix e e).mulVec x) 0 := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    rw [mulVec_extend_apply he, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    show M a c * Function.extend e x 0 c = 0
    by_cases hc : c ∈ Set.range e
    · rw [hM a c fun h => ha ((hrange a).2 (h.trans ((hrange c).1 hc))), zero_mul]
    · rw [Function.extend_apply' _ _ _ hc, Pi.zero_apply, mul_zero]

omit [Fintype ι] [Fintype β] in
/-- Extension by zero along an injective map is injective. -/
theorem extend_zero_injective {e : β → ι} (he : Function.Injective e) :
    Function.Injective fun x : β → K => Function.extend e x 0 := fun x y h => by
  funext b
  have h1 := congrFun h (e b)
  simpa only [he.extend_apply] using h1


omit [Fintype ι] [Fintype β] in
/-- The extension by zero of the zero vector is zero. -/
theorem extend_zero_zero (e : β → ι) : Function.extend e (0 : β → K) 0 = 0 := by
  classical
  funext a
  rw [Function.extend_def]
  split_ifs <;> rfl

omit [Fintype ι] [Fintype β] in
/-- Extension by zero commutes with scalar multiplication. -/
theorem smul_extend_zero (e : β → ι) (r : K) (x : β → K) :
    r • Function.extend e x 0 = Function.extend e (r • x) 0 := by
  classical
  funext a
  rw [Pi.smul_apply, Function.extend_def, Function.extend_def]
  split_ifs
  · rfl
  · rw [Pi.zero_apply, smul_zero]

omit [Fintype ι] [Fintype β] in
/-- The tensor product of two vectors extended by zero is the extension by zero of their tensor
product. -/
theorem extend_mul_extend {e : β → ι} (he : Function.Injective e) (x y : β → K) :
    (fun p : ι × ι => Function.extend e x 0 p.1 * Function.extend e y 0 p.2) =
      Function.extend (Prod.map e e) (fun p : β × β => x p.1 * y p.2) 0 := by
  funext p
  by_cases hp : p ∈ Set.range (Prod.map e e)
  · obtain ⟨q, rfl⟩ := hp
    rw [(he.prodMap he).extend_apply]
    show Function.extend e x 0 (e q.1) * Function.extend e y 0 (e q.2) = _
    rw [he.extend_apply, he.extend_apply]
  · rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply]
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at hp
    rcases hp with h | h
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_mul]
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]

variable [DecidableEq κ] {W : Type*} {col : κ → W} {w : W} {e : κ' → κ}

/-- Restriction to a block is multiplicative when the right factor is block diagonal. -/
theorem submatrix_mul_of_mem_blockSubring_right (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) (X : Matrix κ κ K) {Y : Matrix κ κ K}
    (hY : Y ∈ blockSubring col) :
    (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
  submatrix_mul_of_forall_eq_zero he X Y fun p q k hk => by
    rw [hY k (e q) fun h => hk ((hrange k).2 (h.trans ((hrange _).1 ⟨q, rfl⟩))), mul_zero]

/-- Restriction to a block is multiplicative when the left factor is block diagonal. -/
theorem submatrix_mul_of_mem_blockSubring_left (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) {X : Matrix κ κ K}
    (hX : X ∈ blockSubring col) (Y : Matrix κ κ K) :
    (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
  submatrix_mul_of_forall_eq_zero he X Y fun p q k hk => by
    rw [hX (e p) k fun h => hk ((hrange k).2 (h.symm.trans ((hrange _).1 ⟨p, rfl⟩))), zero_mul]

omit [Fintype κ] [Fintype κ'] [DecidableEq κ] in
/-- The pairs of indices of a block are the pairs whose two colours are the colour of the
block. -/
theorem mem_range_prodMap_iff (hrange : ∀ a, a ∈ Set.range e ↔ col a = w) (p : κ × κ) :
    p ∈ Set.range (Prod.map e e) ↔ (col p.1, col p.2) = (w, w) := by
  rw [Set.range_prodMap, Set.mem_prod, hrange, hrange, Prod.mk.injEq]

end Restrict



section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix β β K)
variable {e : β → ι} {col : ι → I → ℤ} {wt : I → ℤ}

/-- A vector of the block is a weight vector of the restricted module exactly when its extension
by zero is a weight vector of the module. -/
theorem isWeightVector_extend_iff (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) (μ : I → ℤ) (x : β → K) :
    IsWeightVector C s ρ μ (Function.extend e x 0) ↔ IsWeightVector C s ρ' μ x := by
  unfold IsWeightVector
  refine forall_congr' fun i => ?_
  rw [mulVec_extend he hrange (hblock _), ← hρ', smul_extend_zero,
    (extend_zero_injective he).eq_iff]

/-- A vector of the block is singular in the restricted module exactly when its extension by
zero is singular in the module. -/
theorem isSingular_extend_iff (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) (x : β → K) :
    IsSingular C s ρ (Function.extend e x 0) ↔ IsSingular C s ρ' x := by
  unfold IsSingular
  refine forall_congr' fun i => ?_
  rw [mulVec_extend he hrange (hblock _), ← hρ']
  exact (extend_zero_injective he).eq_iff' (extend_zero_zero e)

/-- The block of one colour of a sum of highest weight modules is a sum of highest weight
modules with that single colour. -/
theorem isHighestWeightSum_restrict (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) :
    IsLinkValue.IsHighestWeightSum C s ρ' fun _ => wt := by
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  refine ⟨fun u a b hab => absurd rfl hab, fun b₀ => ?_⟩
  have hcol : col (e b₀) = wt := (hrange _).1 ⟨b₀, rfl⟩
  obtain ⟨⟨z, hz0, hzsupp, hzwt, hzsing⟩, hcyc⟩ := hρ.2 (e b₀)
  rw [hcol] at hzsupp hzwt hcyc
  have hsupp : ∀ x : β → K, ∀ a, col a ≠ wt → Function.extend e x 0 a = 0 := fun x a ha =>
    Function.extend_apply' _ _ _ fun h => ha ((hrange a).1 h)
  have hz : z = Function.extend e (z ∘ e) 0 := by
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [he.extend_apply, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply,
        hzsupp a fun h => ha ((hrange a).2 h)]
  refine ⟨⟨z ∘ e, fun h0 => hz0 ?_, fun b hb => absurd rfl hb, ?_, ?_⟩, fun y hy0 _ t _ => ?_⟩
  · rw [hz, h0, extend_zero_zero]
  · rw [← isWeightVector_extend_iff C s ρ ρ' he hrange hblock hρ', ← hz]
    exact hzwt
  · rw [← isSingular_extend_iff C s ρ ρ' he hrange hblock hρ', ← hz]
    exact hzsing
  · obtain ⟨u, hu⟩ := hcyc (Function.extend e y 0)
      (fun h0 => hy0 (extend_zero_injective he (h0.trans (extend_zero_zero e).symm)))
      (hsupp y) (Function.extend e t 0) (hsupp t)
    refine ⟨u, extend_zero_injective he ?_⟩
    show Function.extend e ((ρ' u).mulVec y) 0 = Function.extend e t 0
    rw [hρ', ← mulVec_extend he hrange (hblock u), hu]


omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
/-- The restriction of a Kronecker product to the pairs of indices of a block is the Kronecker
product of the restrictions. -/
theorem kronecker_submatrix_prodMap (e : β → ι) (A B : Matrix ι ι K) :
    (A ⊗ₖ B).submatrix (Prod.map e e) (Prod.map e e) = A.submatrix e e ⊗ₖ B.submatrix e e := by
  ext p q
  rfl

/-- The matrix of `E_i` on the tensor square of a block diagonal module is block diagonal for
the pairs of colours. -/
theorem tensorE_mem_blockSubring (hblock : ∀ u, ρ u ∈ blockSubring col) (i : I) :
    tensorE C s ρ i ∈ blockSubring fun p : ι × ι => (col p.1, col p.2) :=
  Subring.add_mem _ (kronecker_mem_blockSubring (hblock _) (Subring.one_mem _))
    (kronecker_mem_blockSubring (hblock _) (hblock _))

/-- The matrix of `F_i` on the tensor square of a block diagonal module is block diagonal for
the pairs of colours. -/
theorem tensorF_mem_blockSubring (hblock : ∀ u, ρ u ∈ blockSubring col) (i : I) :
    tensorF C s ρ i ∈ blockSubring fun p : ι × ι => (col p.1, col p.2) :=
  Subring.add_mem _ (kronecker_mem_blockSubring (hblock _) (hblock _))
    (kronecker_mem_blockSubring (Subring.one_mem _) (hblock _))

/-- The matrix of `K_γ` on the tensor square of a block diagonal module is block diagonal for
the pairs of colours. -/
theorem tensorK_mem_blockSubring (hblock : ∀ u, ρ u ∈ blockSubring col) (γ : I →₀ ℤ) :
    tensorK C s ρ γ ∈ blockSubring fun p : ι × ι => (col p.1, col p.2) :=
  kronecker_mem_blockSubring (hblock _) (hblock _)

/-- A matrix with the two properties of the braiding of a block diagonal module restricts, on
the tensor square of a block, to a matrix with the two properties of the braiding of the
restricted module. -/
theorem isBraiding_restrict (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) (hblock : ∀ u, ρ u ∈ blockSubring col)
    (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : IsBraiding C s ρ c) :
    IsBraiding C s ρ' (c.submatrix (Prod.map e e) (Prod.map e e)) := by
  have he₂ : Function.Injective (Prod.map e e) := he.prodMap he
  have hr₂ := mem_range_prodMap_iff hrange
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
        (tensorE_mem_blockSubring C s ρ hblock i), hc.1 i,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂ (tensorE_mem_blockSubring C s ρ hblock i) c]
  · rw [hF, ← submatrix_mul_of_mem_blockSubring_right he₂ hr₂ c
        (tensorF_mem_blockSubring C s ρ hblock i), hc.2.1 i,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂ (tensorF_mem_blockSubring C s ρ hblock i) c]
  · rw [hK, ← submatrix_mul_of_mem_blockSubring_right he₂ hr₂ c
        (tensorK_mem_blockSubring C s ρ hblock γ), hc.2.2.1 γ,
      submatrix_mul_of_mem_blockSubring_left he₂ hr₂ (tensorK_mem_blockSubring C s ρ hblock γ) c]
  · have h4 := hc.2.2.2 κ ν _ _
      ((isWeightVector_extend_iff C s ρ ρ' he hrange hblock hρ' κ z).2 hz)
      ((isWeightVector_extend_iff C s ρ ρ' he hrange hblock hρ' ν y).2 hy)
      ((isSingular_extend_iff C s ρ ρ' he hrange hblock hρ' y).2 hys)
    rw [extend_mul_extend he z y, extend_mul_extend he y z] at h4
    funext p
    have h5 := congrFun h4 (Prod.map e e p)
    rw [mulVec_extend_apply he₂, Pi.smul_apply, he₂.extend_apply] at h5
    exact h5

/-- **The braiding of a block.** The braiding of a sum of highest weight modules restricts, on
the tensor square of the block of one colour, to the braiding of the block. -/
theorem braiding_restrict (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (he : Function.Injective e) (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (hρ' : ∀ u, ρ' u = (ρ u).submatrix e e)
    (w₀ : List I) (hw₀ : C.IsLongestWord w₀) :
    braiding C s ρ' ρ' w₀ = (braiding C s ρ ρ w₀).submatrix (Prod.map e e) (Prod.map e e) :=
  IsBraiding.unique C s ρ' hq (fun _ => wt) (isHighestWeightSum_restrict C s ρ ρ' he hrange hρ hρ')
    (isBraiding_braiding C s hq ρ' (fun _ => wt)
      (isHighestWeightSum_restrict C s ρ ρ' he hrange hρ hρ') w₀ hw₀)
    (isBraiding_restrict C s ρ ρ' he hrange (fun u a b hab => hρ.1 u a b hab) hρ'
      (isBraiding_braiding C s hq ρ col hρ w₀ hw₀))

omit [Fintype I] [DecidableEq I] in
/-- The inverse of an invertible matrix that exchanges the colours restricts, on the tensor
square of a block, to the inverse of the restriction. -/
theorem inv_submatrix_of_exchange (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) {c : Matrix (ι × ι) (ι × ι) K}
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

end Module



section StateSum

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β] [DecidableEq β]
  {K : Type*} [Field K] {W : Type*} {col : ι → W} {wt : W} {e : β → ι}

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
/-- The states of the block are the states all of whose colours are the colour of the block. -/
theorem mem_range_comp_iff (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) (f : Fin n → ι) :
    f ∈ Set.range (fun g : Fin n → β => e ∘ g) ↔ ∀ j, col (f j) = wt := by
  constructor
  · rintro ⟨g, rfl⟩ j
    exact (hrange _).1 ⟨g j, rfl⟩
  · intro h
    choose g hg using fun j => (hrange (f j)).2 (h j)
    exact ⟨g, funext hg⟩

omit [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] in
/-- The tensor power of a matrix restricts to the tensor power of its restriction. -/
theorem powOp_submatrix (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin n → ι) (Fin n → ι) K).submatrix (fun g : Fin n → β => e ∘ g)
      (fun g : Fin n → β => e ∘ g) = powOp (G.submatrix e e) := by
  ext f g
  rfl

omit [Fintype ι] [Fintype β] in
/-- A matrix applied in two adjacent slots restricts to the restricted matrix applied in these
slots. -/
theorem siteOp_submatrix (he : Function.Injective e) (i : Fin (n - 1))
    (X : Matrix (ι × ι) (ι × ι) K) :
    (siteOp i X).submatrix (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g) =
      siteOp i (X.submatrix (Prod.map e e) (Prod.map e e)) := by
  ext f g
  show (if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → e (f j) = e (g j) then _ else 0) =
    if ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j then _ else 0
  refine if_congr (forall_congr' fun j => ?_) rfl rfl
  rw [he.eq_iff]

/-- The operator of a braid word, for a matrix that exchanges the colours, restricts on the
states of a block to the operator of the word for the restricted matrix. -/
theorem wordOp_submatrix (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) {c : Matrix (ι × ι) (ι × ι) K}
    {c' : Matrix (β × β) (β × β) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (hc' : c' = c.submatrix (Prod.map e e) (Prod.map e e))
    (hinv : c'⁻¹ = c⁻¹.submatrix (Prod.map e e) (Prod.map e e))
    (w : List (Fin (n - 1) × Bool)) :
    (wordOp c w).submatrix (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g) =
      wordOp c' w := by
  have heₙ : Function.Injective fun g : Fin n → β => e ∘ g := he.comp_left
  induction w with
  | nil => exact Matrix.submatrix_one _ heₙ
  | cons l w ih =>
    have h1 : wordOp c (l :: w) = wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹) := rfl
    have h1' : wordOp c' (l :: w) = wordOp c' w * siteOp l.1 (if l.2 then c' else c'⁻¹) := rfl
    have hX : ∀ p q, (if l.2 then c else c⁻¹ : Matrix (ι × ι) (ι × ι) K) p q ≠ 0 →
        col p.1 = col q.2 ∧ col p.2 = col q.1 := by
      split_ifs
      · exact hc
      · exact col_eq_of_inv_ne_zero col hc
    have hX' : (if l.2 then c' else c'⁻¹ : Matrix (β × β) (β × β) K) =
        (if l.2 then c else c⁻¹ : Matrix (ι × ι) (ι × ι) K).submatrix (Prod.map e e)
          (Prod.map e e) := by
      split_ifs
      · exact hc'
      · exact hinv
    rw [h1, h1', hX', ← siteOp_submatrix he, ← ih]
    refine submatrix_mul_of_forall_eq_zero heₙ _ _ fun p q k hk => ?_
    by_cases h : siteOp l.1 (if l.2 then c else c⁻¹) k (e ∘ q) = 0
    · rw [h, mul_zero]
    · refine absurd ((mem_range_comp_iff hrange k).2 fun j => ?_) hk
      have h3 := congrFun (col_comp_eq_of_siteOp_ne_zero col hX l.1 k (e ∘ q) h)
        ((Braid.BraidGroup.adjSwap n l.1).symm j)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h3
      rw [← h3]
      exact (hrange _).1 ⟨_, rfl⟩

omit [DecidableEq ι] [DecidableEq β] in
/-- The product of a tensor power of a matrix that preserves the colours with any matrix
restricts on the states of a block to the product of the restrictions. -/
theorem powOp_mul_submatrix (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) (X : Matrix (Fin n → ι) (Fin n → ι) K) :
    (powOp G * X).submatrix (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g) =
      powOp (G.submatrix e e) *
        X.submatrix (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g) := by
  rw [← powOp_submatrix]
  refine submatrix_mul_of_forall_eq_zero he.comp_left _ _ fun p q k hk => ?_
  by_cases h : powOp G (e ∘ p) k = 0
  · rw [h, zero_mul]
  · refine absurd ((mem_range_comp_iff hrange k).2 fun j => ?_) hk
    have h3 : ∏ y, G (e (p y)) (k y) ≠ 0 := h
    rw [← hG _ _ (Finset.prod_ne_zero_iff.1 h3 j (Finset.mem_univ j))]
    exact (hrange _).1 ⟨_, rfl⟩

omit [DecidableEq β] in
/-- **The state sum in one colour only sees one block.** When every component of the closure
of a braid word is weighted by the indicator of one colour, the state sum is the trace of the
restriction of the operator to the states of the block of that colour: in a state with a
diagonal entry that is not zero the slots of a component have the same colour. -/
theorem sum_first_slot_mul_eq_trace_submatrix [DecidableEq W] (he : Function.Injective e)
    (hrange : ∀ a, a ∈ Set.range e ↔ col a = wt) {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) {c : Matrix (ι × ι) (ι × ι) K}
    (hc : ∀ p q, c p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1)
    (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → W → K)
    (hω : ∀ k μ, ω k μ = if μ = wt then 1 else 0) :
    ∑ f : Fin n → ι,
      (∏ j : Fin n,
          if ∀ i : Fin j.val, ReshetikhinTuraev.Component.mk w (Fin.castLE j.isLt.le i) ≠
              ReshetikhinTuraev.Component.mk w j then
            ω (ReshetikhinTuraev.Component.mk w j) (col (f j))
          else 1) *
        (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f =
      ((powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K).submatrix
        (fun g : Fin n → β => e ∘ g) (fun g : Fin n → β => e ∘ g)).trace := by
  rw [sum_first_slot_mul_eq_sum_section col hG hc w ω Quotient.out Quotient.out_eq]
  symm
  refine Finset.sum_of_injOn (fun g : Fin n → β => e ∘ g) he.comp_left.injOn
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun f _ hf => ?_) fun g _ => ?_
  · have hf' : ¬ ∀ j, col (f j) = wt := fun h =>
      hf (by
        obtain ⟨g, hg⟩ := (mem_range_comp_iff hrange f).2 h
        exact ⟨g, Finset.mem_coe.2 (Finset.mem_univ _), hg⟩)
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hf'
    by_cases hM : (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) f f = 0
    · rw [hM, mul_zero]
    · have h0 : col (f (Quotient.out (ReshetikhinTuraev.Component.mk w j₀))) = col (f j₀) :=
        col_eq_of_powOp_mul_wordOp_ne_zero col hG hc w f hM _ _ (Quotient.out_eq _)
      rw [Finset.prod_eq_zero (Finset.mem_univ (ReshetikhinTuraev.Component.mk w j₀)), zero_mul]
      rw [hω, if_neg]
      rw [h0]
      exact hj₀
  · show _ = _ * _
    rw [Finset.prod_eq_one, one_mul]
    · rfl
    · intro k _
      exact (hω _ _).trans (if_pos ((hrange _).1 ⟨g _, rfl⟩))

end StateSum

section Main

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **Restriction to a block.** The block of colour `wt` of a sum of highest weight modules
is an irreducible module, and on every braid word the state sum in which all the components of
the closure are coloured by `wt` is the framed state sum of the block. -/
theorem exists_blockRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (wt : I → ℤ) :
    ∃ ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix {a : ι // col a = wt} {a : ι // col a = wt} K,
      (∀ u a b, ρ' u a b = ρ u a.1 b.1) ∧
      IsLinkValue.IsHighestWeightSum C s ρ' (fun _ => wt) ∧
      ∀ w₀ : List I, C.IsLongestWord w₀ → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool))
        (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K),
          (∀ k μ, ω k μ = if μ = wt then 1 else 0) →
          braidValue C s ρ col (braiding C s ρ ρ w₀) w ω = wordTrace C s ρ' w₀ w := by
  have hblock : ∀ u, ρ u ∈ blockSubring col := fun u a b hab => hρ.1 u a b hab
  have he : Function.Injective (Subtype.val : {a : ι // col a = wt} → ι) :=
    Subtype.val_injective
  have hrange : ∀ a, a ∈ Set.range (Subtype.val : {a : ι // col a = wt} → ι) ↔ col a = wt :=
    fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  let ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
      Matrix {a : ι // col a = wt} {a : ι // col a = wt} K :=
    { toFun := fun u => (ρ u).submatrix Subtype.val Subtype.val
      map_one' := by
        rw [map_one]
        exact Matrix.submatrix_one _ he
      map_mul' := fun u v => by
        rw [map_mul]
        exact submatrix_mul_of_mem_blockSubring_right he hrange _ (hblock v)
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
  refine ⟨ρ', fun _ _ _ => rfl, isHighestWeightSum_restrict C s ρ ρ' he hrange hρ hρ', ?_⟩
  intro w₀ hw₀ n w ω hω
  obtain ⟨hc, hdet⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  have hc' := braiding_restrict C s ρ ρ' hq he hrange hρ hρ' w₀ hw₀
  have hinv : (braiding C s ρ' ρ' w₀)⁻¹ =
      (braiding C s ρ ρ w₀)⁻¹.submatrix (Prod.map Subtype.val Subtype.val)
        (Prod.map Subtype.val Subtype.val) := by
    rw [hc']
    exact inv_submatrix_of_exchange he hrange hc hdet
  have hG : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b := fun a b h => by_contra fun hab => h (hblock _ a b hab)
  unfold braidValue wordTrace
  rw [sum_first_slot_mul_eq_trace_submatrix he hrange hG hc w ω hω,
    powOp_mul_submatrix he hrange hG, wordOp_submatrix he hrange hc hc' hinv]
  rfl

end Main

end QuantumInvariant
