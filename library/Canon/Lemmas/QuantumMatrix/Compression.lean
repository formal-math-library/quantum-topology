/-
The compression of the commutant of the Hecke algebra on words is onto.
-/
import Canon.Lemmas.QuantumMatrix.SignFunctional
import Canon.Lemmas.QuantumMatrix.DetRegular
import Canon.Lemmas.Hecke.Seminormal.ShiftWords
import Canon.Lemmas.Hecke.Seminormal.SkewCorner
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.Algebra.BlockUnitFamily

/-!
# The compression of the commutant of the Hecke algebra on words, and the quantum determinant

Let `k` be a field, `q` a unit of `k` with `q ^ 2` admissible, and `W_m` the free `k`-module on
the words of length `m` in `n` letters, on which the Hecke algebra with parameter `q ^ 2` acts by
the exchange operators at neighbouring positions. Write `B_m` for the endomorphisms of `W_m` that
commute with these operators.

* `HeckeAlgebraB.TensorRep.contr σ`: the contraction of the last `l` letters of the words of
  length `k + l` with a functional `σ` on `W_l`.
* `IsBlockUnitFamily.exists_commute_map_mul_eq`: extension from a corner, for a homomorphism from
  an algebra spanned by block matrix units.
* `QuantumGroup.FRT.rep_eq_signFn_div_smul_signVec`: a non-zero sign idempotent of the Hecke
  algebra on `n` strands acts on `W_n` by `x ↦ (signFn x / N) • signVec`, where the value `N` of
  the sign functional on the sign vector is not zero.
* `QuantumGroup.FRT.exists_compression`: the compression `B_(m+n) → B_m`, which contracts the last
  `n` letters of `Ψ (J id)` with the sign functional, is onto. The sign idempotent `e` of the last
  `n` strands acts on `W_(m+n) = W_m ⊗ W_n` by the identity on the first factor and a projection
  of rank one on the second, so its image is a copy of `W_m`; for `ψ` in `B_m` the operator
  `ψ ⊗ id` commutes on this image with the corner `e H e` of the Hecke algebra `H` on `m + n`
  strands, because every `e x e` acts as some `y e` with `y` in the Hecke algebra on the first `m`
  strands; and an operator commuting with the corner extends to one commuting with `H`.
* `QuantumGroup.OqM.eq_zero_of_det_mul_eq_zero_of_admissible`: hence the quantum determinant is
  not a zero divisor in the quantum matrix algebra `O_q(M_n)`.
-/

namespace HeckeAlgebraB

namespace TensorRep

section Contract

variable {R : Type*} [CommRing R] {I : Type*} {k l : ℕ}

/-- Every basis vector of the free module on the words of length `k + l` is the concatenation of
the basis vectors of its first `k` and its last `l` letters. -/
theorem bas_eq_cat (w : Fin (k + l) → I) :
    (bas w : (Fin (k + l) → I) →₀ R) =
      cat k l (bas fun i => w (Fin.castAdd l i)) (bas fun j => w (Fin.natAdd k j)) := by
  rw [cat_bas, Fin.append_castAdd_natAdd]

/-- Two linear maps on the free module on the words of length `k + l` agree when they agree on
concatenations. -/
theorem hom_ext_cat {M : Type*} [AddCommMonoid M] [Module R M]
    {A B : ((Fin (k + l) → I) →₀ R) →ₗ[R] M}
    (h : ∀ x y, A (cat k l x y) = B (cat k l x y)) : A = B :=
  hom_ext_bas fun w => by
    rw [bas_eq_cat]
    exact h _ _

/-- Contraction of the last `l` letters of the words of length `k + l` with a linear functional
`σ` on the free module on the words of length `l`: the concatenation of `x` and `y` goes to
`σ y • x`. -/
noncomputable def contr (σ : ((Fin l → I) →₀ R) →ₗ[R] R) :
    ((Fin (k + l) → I) →₀ R) →ₗ[R] ((Fin k → I) →₀ R) :=
  Finsupp.linearCombination R fun w : Fin (k + l) → I =>
    σ (bas fun j => w (Fin.natAdd k j)) •
      (bas fun i => w (Fin.castAdd l i) : (Fin k → I) →₀ R)

/-- The contraction of a basis vector. -/
theorem contr_bas (σ : ((Fin l → I) →₀ R) →ₗ[R] R) (w : Fin (k + l) → I) :
    contr σ (bas w) =
      σ (bas fun j => w (Fin.natAdd k j)) • (bas fun i => w (Fin.castAdd l i) :
        (Fin k → I) →₀ R) := by
  simp [contr, bas]

/-- The contraction of a concatenation. -/
theorem contr_cat (σ : ((Fin l → I) →₀ R) →ₗ[R] R) (x : (Fin k → I) →₀ R)
    (y : (Fin l → I) →₀ R) : contr σ (cat k l x y) = σ y • x := by
  have h : (cat k l).compr₂ (contr σ) =
      ((LinearMap.lsmul R ((Fin k → I) →₀ R)) ∘ₗ σ).flip := by
    apply hom_ext_bas₂
    intro f g
    rw [LinearMap.compr₂_apply, cat_bas, contr_bas, LinearMap.flip_apply, LinearMap.comp_apply,
      LinearMap.lsmul_apply]
    simp only [Fin.append_left, Fin.append_right]
  exact congrArg (fun A => A x y) h

/-- The coefficients of a contraction. -/
theorem contr_apply [Fintype I] (σ : ((Fin l → I) →₀ R) →ₗ[R] R)
    (x : (Fin (k + l) → I) →₀ R) (f : Fin k → I) :
    contr σ x f = ∑ g : Fin l → I, σ (bas g) * x (Fin.append f g) := by
  classical
  have h : (Finsupp.lapply f) ∘ₗ contr σ =
      ∑ g : Fin l → I, σ (bas g) • Finsupp.lapply (Fin.append f g : Fin (k + l) → I) := by
    apply hom_ext_bas
    intro w
    rw [LinearMap.comp_apply, contr_bas, Finsupp.lapply_apply, Finsupp.smul_apply,
      LinearMap.sum_apply, Finset.sum_eq_single fun j => w (Fin.natAdd k j)]
    · rw [LinearMap.smul_apply, Finsupp.lapply_apply, bas_apply, bas_apply]
      congr 1
      by_cases hf : (fun i => w (Fin.castAdd l i)) = f
      · rw [if_pos hf, if_pos]
        rw [← hf, Fin.append_castAdd_natAdd]
      · rw [if_neg hf, if_neg]
        intro hw
        exact hf (by funext i; rw [hw, Fin.append_left])
    · intro g _ hg
      rw [LinearMap.smul_apply, Finsupp.lapply_apply, bas_apply, if_neg, smul_zero]
      rintro rfl
      exact hg (by funext j; simp)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h' := congrArg (fun A : ((Fin (k + l) → I) →₀ R) →ₗ[R] R => A x) h
  simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h'

end Contract

end TensorRep

end HeckeAlgebraB

namespace HeckeAlgebraB

namespace ContentRep

/-- Over a non-trivial ring, the sign idempotent of the Hecke algebra with an admissible parameter
is not zero. -/
theorem signIdem_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {t : Rˣ} (ht : Admissible t)
    (n : ℕ) : signIdem ht n ≠ 0 := by
  intro h0
  have h := congrFun (congrFun (seminormalRep_signIdem ht n) (YoungDiagram.Std.column n))
    (YoungDiagram.Std.column n)
  rw [h0, map_zero, Matrix.zero_apply, Matrix.single_apply_same] at h
  exact zero_ne_one h

end ContentRep

end HeckeAlgebraB

namespace IsBlockUnitFamily

variable {k A A' B σ : Type*} [Field k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [Fintype B] [DecidableEq B] {sh : B → σ} {E : B → B → A}

/-- **Extension from a corner, for a representation.** Let `A` be an algebra over a field spanned
by a family of block matrix units, `τ` a homomorphism from `A` to an algebra `A'`, and `e` an
idempotent of `A`. If `g` in `A'` satisfies `g * τ (e * a * e) = τ (e * a * e) * g * τ e` for all
`a`, then some `φ` commuting with the image of `τ` satisfies `φ * τ e = g * τ e`. -/
theorem exists_commute_map_mul_eq (h : IsBlockUnitFamily sh E) (htop : h.span k = ⊤)
    (τ : A →ₐ[k] A') {e : A} (hee : e * e = e) (g : A')
    (hg : ∀ a : A, g * τ (e * a * e) = τ (e * a * e) * g * τ e) :
    ∃ φ : A', (∀ a : A, Commute φ (τ a)) ∧ φ * τ e = g * τ e := by
  have hF := h.map (τ : A →+* A')
  have hs : hF.span k = (h.span k).map τ := h.span_map τ
  have hmem : ∀ a : A, τ a ∈ hF.span k := fun a => by
    rw [hs, htop, Algebra.map_top]
    exact AlgHom.mem_range_self τ a
  obtain ⟨φ, hφ, hφe⟩ := hF.exists_commute_mul_eq (hmem e) (by rw [← map_mul, hee]) g (by
    intro a ha
    rw [hs, htop, Algebra.map_top] at ha
    obtain ⟨x, rfl⟩ := ha
    have hx := hg x
    rw [map_mul, map_mul] at hx
    exact hx)
  exact ⟨φ, fun a => hF.commute_of_mem_span hφ (hmem a), hφe⟩

end IsBlockUnitFamily

namespace QuantumGroup

namespace FRT

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {k : Type*} [Field k] {n : ℕ}

/-- **A sign idempotent acts with rank one.** Let `ε` be a non-zero idempotent of the Hecke
algebra on `n` strands with `T j * ε = -ε = ε * T j` for every generator. Then the value `N` of
the sign functional on the sign vector is not zero, and `ε` acts on the words of length `n` in
`n` letters by `x ↦ (signFn x / N) • signVec`. -/
theorem rep_eq_signFn_div_smul_signVec {q : kˣ} (hq1 : 1 + (q : k) ^ 2 ≠ 0)
    {ε : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n} (hε : IsIdempotentElem ε)
    (hε0 : ε ≠ 0) (h1 : ∀ j : Fin (n - 1), T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * T _ _ j = -ε) :
    signFn q n (signVec q n) ≠ 0 ∧ ∀ x : (Fin n → Fin n) →₀ k,
      rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
          (fun _ => Or.inl rfl) n ε x =
        (signFn q n x / signFn q n (signVec q n)) • signVec q n := by
  have hrep := rep_eq_smul_signVec_of_sign hq1 ε h1 h2
  have hne : rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
      (fun _ => Or.inl rfl) n ε (bas id) ≠ 0 := by
    intro h0
    apply hε0
    apply orbit_injective ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
      (fun _ => Or.inl rfl) q.ne_zero (id : Fin n → Fin n) Function.injective_id
    rw [orbit_apply, map_zero]
    exact h0
  have hidem : ∀ x : (Fin n → Fin n) →₀ k,
      rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
        (fun _ => Or.inl rfl) n ε (rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
          (sq (q : k)).symm (fun _ => Or.inl rfl) n ε x) =
        rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
          (fun _ => Or.inl rfl) n ε x := by
    intro x
    rw [← Module.End.mul_apply, ← map_mul, hε.eq]
  generalize rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
    (fun _ => Or.inl rfl) n ε = P at hrep hne hidem
  have hc0 : P (bas id) id ≠ 0 := by
    intro h0
    apply hne
    rw [hrep, h0, zero_mul, zero_smul]
  have hN : P (bas id) id * signFn q n (signVec q n) = 1 := by
    have h := hidem (bas id)
    rw [hrep (bas id), signFn_bas_id, mul_one, map_smul, hrep (signVec q n)] at h
    have h' := congrArg (fun y : (Fin n → Fin n) →₀ k => y id) h
    simp only [Finsupp.smul_apply, signVec_apply, signCoeff_id, smul_eq_mul, mul_one] at h'
    exact mul_left_cancel₀ hc0 (by rw [h', mul_one])
  have hN0 : signFn q n (signVec q n) ≠ 0 := right_ne_zero_of_mul_eq_one hN
  refine ⟨hN0, fun x => ?_⟩
  rw [hrep, eq_div_of_mul_eq hN0 hN, one_div, div_eq_mul_inv, mul_comm]

/-- A non-zero idempotent `ε` of the Hecke algebra on `n` strands with `T j * ε = -ε = ε * T j`
for every generator acts on the words of length `n` in `n` letters by `x ↦ signFn x • ν`, for a
vector `ν` on which the sign functional is `1`. -/
theorem exists_rep_eq_signFn_smul {q : kˣ} (hq1 : 1 + (q : k) ^ 2 ≠ 0)
    {ε : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n} (hε : IsIdempotentElem ε)
    (hε0 : ε ≠ 0) (h1 : ∀ j : Fin (n - 1), T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * T _ _ j = -ε) :
    ∃ ν : (Fin n → Fin n) →₀ k, signFn q n ν = 1 ∧
      ∀ x : (Fin n → Fin n) →₀ k,
        rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
          (fun _ => Or.inl rfl) n ε x = signFn q n x • ν := by
  obtain ⟨hN0, hrep⟩ := rep_eq_signFn_div_smul_signVec hq1 hε hε0 h1 h2
  refine ⟨(signFn q n (signVec q n))⁻¹ • signVec q n, ?_, fun x => ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hN0]
  · rw [hrep, smul_smul, div_eq_mul_inv]

/-- **Compression is onto, given the corner.** Let `ε` be a non-zero sign idempotent of the Hecke
algebra on `n` strands, `e` its image in the Hecke algebra on `m + n` strands under the shift
map, and suppose that the Hecke algebra on `m + n` strands is spanned by a family of block
matrix units and that every `e * x * e` acts on the words of length `m + n` in `n` letters as
some `incl y * e`, with `y` in the Hecke algebra on `m` strands. Then every endomorphism `ψ` of
the free module on the words of length `m` that commutes with the exchange operators at
neighbouring positions is the compression of an endomorphism `Ψ` of the free module on the words
of length `m + n` commuting with the exchange operators at neighbouring positions: the matrix
coefficient of `ψ` at `(I, J)` is the sum over the words `w` of length `n` of the value of the
sign functional at `w` times the matrix coefficient of `Ψ` at `(I w, J id)`. -/
theorem exists_compression_of_corner {q : kˣ} (hq1 : 1 + (q : k) ^ 2 ≠ 0) {m : ℕ}
    {B σ : Type*} [Fintype B] [DecidableEq B] {sh : B → σ}
    {E : B → B → HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + n)}
    (hE : IsBlockUnitFamily sh E) (hEtop : hE.span k = ⊤)
    {ε : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n} (hε : IsIdempotentElem ε)
    (hε0 : ε ≠ 0) (h1 : ∀ j : Fin (n - 1), T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * T _ _ j = -ε)
    (hcorner : ∀ x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + n),
      ∃ y : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m,
        rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
            (fun _ => Or.inl rfl) (m + n) (shift _ _ m ε * x * shift _ _ m ε) =
          rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
            (fun _ => Or.inl rfl) (m + n) (incl _ _ (Nat.le_add_right m n) y * shift _ _ m ε))
    (ψ : Module.End k ((Fin m → Fin n) →₀ k))
    (hψ : ∀ i : Fin (m - 1),
      Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) :
    ∃ Ψ : Module.End k ((Fin (m + n) → Fin n) →₀ k),
      (∀ i : Fin (m + n - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) Ψ) ∧
      ∀ I J : Fin m → Fin n, ψ (bas J) I = ∑ w : Fin n → Fin n,
        signFn q n (bas w) * Ψ (bas (Fin.append J id)) (Fin.append I w) := by
  classical
  obtain ⟨ν, hν, hrep⟩ := exists_rep_eq_signFn_smul hq1 hε hε0 h1 h2
  -- the representation on the words of length `m + n`, on concatenations
  have hshift := fun a : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n =>
    rep_shift_cat ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
      (fun _ => Or.inl rfl) (k := m) a
  have hincl := fun a : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m =>
    rep_incl_cat ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
      (fun _ => Or.inl rfl) (l := n) a
  have hT := fun i : Fin (m + n - 1) =>
    rep_T ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
      (fun _ => Or.inl rfl) i
  -- `ψ` commutes with the Hecke algebra on `m` strands
  have hψρ : ∀ (y : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m)
      (x : (Fin m → Fin n) →₀ k),
      ψ (rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
        (fun _ => Or.inl rfl) m y x) =
      rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
        (fun _ => Or.inl rfl) m y (ψ x) := by
    intro y x
    have hmem := (mem_centralizer_heckeRange_iff q ψ).2 hψ
    exact congrArg (fun A : Module.End k ((Fin m → Fin n) →₀ k) => A x)
      ((Subalgebra.mem_centralizer_iff k).1 hmem _ (AlgHom.mem_range_self _ y)).symm
  generalize rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
    (fun _ => Or.inl rfl) (m + n) = ρ at hcorner hshift hincl hT
  set e : Module.End k ((Fin (m + n) → Fin n) →₀ k) := ρ (shift _ _ m ε) with he
  -- the idempotent `e` on concatenations
  have he_cat : ∀ (x : (Fin m → Fin n) →₀ k) (y : (Fin n → Fin n) →₀ k),
      e (cat m n x y) = signFn q n y • cat m n x ν := by
    intro x y
    rw [he, hshift, hrep, map_smul]
  -- the endomorphism `ψ ⊗ id`
  set g : Module.End k ((Fin (m + n) → Fin n) →₀ k) :=
    (catEquiv k (Fin n) m n).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id ∘ₗ
      (catEquiv k (Fin n) m n).symm.toLinearMap with hg
  have hg_cat : ∀ (x : (Fin m → Fin n) →₀ k) (y : (Fin n → Fin n) →₀ k),
      g (cat m n x y) = cat m n (ψ x) y := by
    intro x y
    rw [← catEquiv_tmul, ← catEquiv_tmul, hg]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
  have hg_incl : ∀ y : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m,
      g * ρ (incl _ _ (Nat.le_add_right m n) y) = ρ (incl _ _ (Nat.le_add_right m n) y) * g := by
    intro y
    apply hom_ext_cat
    intro x w
    rw [Module.End.mul_apply, Module.End.mul_apply, hincl, hg_cat, hg_cat, hincl, hψρ]
  have hg_e : g * e = e * g := by
    apply hom_ext_cat
    intro x w
    rw [Module.End.mul_apply, Module.End.mul_apply, he_cat, hg_cat, he_cat, map_smul, hg_cat]
  have hee : e * e = e := by
    rw [he, ← map_mul, ← map_mul, hε.eq]
  -- `g` commutes with the corner
  have hcond : ∀ a : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (m + n),
      g * ρ (shift _ _ m ε * a * shift _ _ m ε) =
        ρ (shift _ _ m ε * a * shift _ _ m ε) * g * e := by
    intro a
    obtain ⟨y, hy⟩ := hcorner a
    rw [hy, map_mul, ← he, ← mul_assoc, hg_incl, mul_assoc, mul_assoc, mul_assoc,
      ← mul_assoc e g e, ← hg_e, mul_assoc g e e, hee]
  obtain ⟨φ, hφcomm, hφe⟩ := hE.exists_commute_map_mul_eq hEtop ρ
    (hε.map (shift _ _ m)).eq g hcond
  refine ⟨φ, fun i => ?_, fun I J => ?_⟩
  · have h := hφcomm (T _ _ i)
    rw [hT] at h
    exact h.symm
  · have hcontr : ∀ z : (Fin (m + n) → Fin n) →₀ k,
        contr (signFn q n) (e z) = contr (signFn q n) z := by
      intro z
      have h : contr (signFn q n) ∘ₗ e = contr (k := m) (signFn q n) := by
        apply hom_ext_cat
        intro x y
        rw [LinearMap.comp_apply, he_cat, map_smul, contr_cat, contr_cat, hν, one_smul]
      exact congrArg
        (fun A : ((Fin (m + n) → Fin n) →₀ k) →ₗ[k] ((Fin m → Fin n) →₀ k) => A z) h
    have hφe' : e * φ = g * e := by
      rw [← hφe]
      exact (hφcomm _).eq.symm
    have key : contr (signFn q n) (φ (cat m n (bas J) (bas id))) = ψ (bas J) := by
      rw [← hcontr, ← Module.End.mul_apply, hφe', Module.End.mul_apply, he_cat, signFn_bas_id,
        one_smul, hg_cat, contr_cat, hν, one_smul]
    have h := congrArg (fun y : (Fin m → Fin n) →₀ k => y I) key
    rw [contr_apply, cat_bas] at h
    exact h.symm

section SignIdem

open HeckeAlgebraB.ContentRep

/-- For an admissible parameter `q ^ 2`, the sign functional does not vanish on the sign vector,
and the sign idempotent of the Hecke algebra on `n` strands acts on the words of length `n` in
`n` letters by `x ↦ (signFn x / N) • signVec`, `N` the value of the sign functional on the sign
vector. -/
theorem rep_signIdem (q : kˣ) (ht : Admissible (q ^ 2)) :
    signFn q n (signVec q n) ≠ 0 ∧ ∀ x : (Fin n → Fin n) →₀ k,
      rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm
          (fun _ => Or.inl rfl) n (signIdem ht n) x =
        (signFn q n x / signFn q n (signVec q n)) • signVec q n :=
  rep_eq_signFn_div_smul_signVec ht.one_add_ne_zero (isIdempotentElem_signIdem ht n)
    (signIdem_ne_zero ht n) (T_mul_signIdem ht) (signIdem_mul_T ht)

/-- **Compression is onto.** Let `q ^ 2` be admissible. Every endomorphism `ψ` of the free module
on the words of length `m` in `n` letters that commutes with the exchange operators at
neighbouring positions is the compression of an endomorphism `Ψ` of the free module on the words
of length `m + n` commuting with the exchange operators at neighbouring positions: the matrix
coefficient of `ψ` at `(I, J)` is the sum over the words `w` of length `n` of the value of the
sign functional at `w` times the matrix coefficient of `Ψ` at `(I w, J id)`. -/
theorem exists_compression (q : kˣ) (ht : Admissible (q ^ 2)) (m : ℕ)
    (ψ : Module.End k ((Fin m → Fin n) →₀ k))
    (hψ : ∀ i : Fin (m - 1),
      Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) :
    ∃ Ψ : Module.End k ((Fin (m + n) → Fin n) →₀ k),
      (∀ i : Fin (m + n - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) Ψ) ∧
      ∀ I J : Fin m → Fin n, ψ (bas J) I = ∑ w : Fin n → Fin n,
        signFn q n (bas w) * Ψ (bas (Fin.append J id)) (Fin.append I w) := by
  obtain ⟨E, hE, -, -, hEtop⟩ := IsBlockUnitFamily.exists_of_matrixRep
    (sh := YoungDiagram.Std.shape) (seminormalRep ht (m + n)) (seminormalRep_injective ht (m + n))
    (mem_range_seminormalRep ht)
  refine exists_compression_of_corner ht.one_add_ne_zero hE hEtop (isIdempotentElem_signIdem ht n)
    (signIdem_ne_zero ht n) (T_mul_signIdem ht) (signIdem_mul_T ht) (fun x => ?_) ψ hψ
  obtain ⟨y, hy⟩ := exists_incl_mul_shift_signIdem ht x
  have hz := rep_eq_zero_of_seminormalRep (I := Fin n) ht (q : k) (sq (q : k)).symm
    (Fintype.card_fin n).le _ fun U V hU =>
      (congrFun (congrFun (map_sub (seminormalRep ht (m + n)) _ _) U) V).trans
        (sub_eq_zero.2 (hy U V hU))
  exact ⟨y, sub_eq_zero.1 ((map_sub _ _ _).symm.trans hz)⟩

end SignIdem

end FRT

namespace OqM

open HeckeAlgebraB.TensorRep (bas)

variable {k : Type*} [Field k] {n : ℕ}

/-- **The quantum determinant is not a zero divisor.** If `q ^ 2` is admissible, multiplication by
the quantum determinant is injective on the quantum matrix algebra `O_q(M_n)`. -/
theorem eq_zero_of_det_mul_eq_zero_of_admissible (q : kˣ)
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (a : OqM k q n)
    (h : det k q n * a = 0) : a = 0 :=
  eq_zero_of_det_mul_eq_zero (fun w => FRT.signFn q n (bas w))
    (FRT.qdet_eq_sum_signFn_words q x) (fun m ψ hψ => FRT.exists_compression q ht m ψ hψ) a h

end OqM

end QuantumGroup
