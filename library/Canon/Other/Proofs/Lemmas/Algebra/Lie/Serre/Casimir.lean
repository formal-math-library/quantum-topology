import Canon.Other.Proofs.FiniteType.CasimirTensor
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Casimir tensor of Serre's Lie algebra

For an invariant symmetric form on Serre's Lie algebra of finite type that is non-zero on the
pairs `(e i, f i)` there is a symmetric invariant Casimir tensor, and the product of its factors
acts on a vector killed by every `e i` by the Casimir value of the weight.
-/

noncomputable section

namespace Canon.SerreAlgebra

open Finsupp LinearMap
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]

/-- A root space stays non-zero under a simple reflection. -/
theorem piece_reflection_ne_bot (i : I) {γ : I →₀ ℤ} (h : piece D k γ ≠ ⊥) :
    piece D k (D.simpleReflection i γ) ≠ ⊥ := by
  have key : ∀ {δ : I →₀ ℤ}, 0 ≤ D.rootLattice.coroot i δ → piece D k δ ≠ ⊥ →
      piece D k (D.simpleReflection i δ) ≠ ⊥ := fun {δ} hδ hne => by
    obtain ⟨φ, hφ, hinj⟩ := exists_injective_reflection (k := k) i hδ
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact (Submodule.ne_bot_iff _).2 ⟨φ x, hφ x hx, fun e => hx0 (hinj x hx e)⟩
  have flip : ∀ {δ : I →₀ ℤ}, piece D k δ ≠ ⊥ → piece D k (-δ) ≠ ⊥ := fun {δ} hne => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact (Submodule.ne_bot_iff _).2
      ⟨_, chevalley_mem hx, fun e => hx0 (by simpa [e] using (chevalley_chevalley x).symm)⟩
  rcases le_total 0 (D.rootLattice.coroot i γ) with h0 | h0
  · exact key h0 h
  · have := flip (key (δ := -γ) (by rw [map_neg]; omega) (flip h))
    rwa [map_neg, neg_neg] at this

/-- Every positive root has a non-zero root space. -/
theorem piece_ne_bot_of_mem_positiveRoots {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    piece D k β ≠ ⊥ := by
  obtain ⟨⟨g, hg, i, rfl⟩, -⟩ := hβ
  obtain ⟨w, rfl⟩ := D.exists_wordProd_eq hg
  clear hg
  induction w with
  | nil =>
    exact (Submodule.ne_bot_iff _).2
      ⟨_, genE_mem (D := D) (k := k) i, genE_ne_zero D k i⟩
  | cons j w ih => exact piece_reflection_ne_bot j ih

/-- The sum of the root vectors of a family spans with the `h i` the Lie algebra. -/
theorem linearMap_ext_of_roots (hD : D.IsFiniteType) {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : D.lieAlgebra k →ₗ[k] M}
    (h0 : ∀ i, φ (genH k (Matrix.of D.a) i) = ψ (genH k (Matrix.of D.a) i))
    (hp : ∀ β ∈ D.positiveRoots, ∀ x ∈ piece D k β, φ x = ψ x)
    (hn : ∀ β ∈ D.positiveRoots, ∀ x ∈ piece D k (-β), φ x = ψ x) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ γ, piece D k γ := (iSup_piece (D := D) (k := k)).symm ▸ Submodule.mem_top
  refine (iSup_le fun γ y hy => ?_ : (⨆ γ, piece D k γ) ≤ LinearMap.eqLocus φ ψ) hx
  by_cases hy0 : y = 0
  · simp [hy0]
  rcases eq_or_ne γ 0 with rfl | hγ
  · refine (Submodule.span_le.2 ?_ : Submodule.span k _ ≤ LinearMap.eqLocus φ ψ) (piece_zero_le hy)
    rintro - ⟨i, rfl⟩
    exact h0 i
  · rcases (root_of_piece_ne_bot hD hγ ((Submodule.ne_bot_iff _).2 ⟨y, hy, hy0⟩)).1 with h | h
    · exact hp γ h y hy
    · exact hn _ h y (by rwa [neg_neg])

/-- The contraction of a tensor by a form, as an operator. -/
def contract (B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k) :
    D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] D.lieAlgebra k :=
  TensorProduct.lift ((LinearMap.smulRightₗ).flip.compl₂ B)

omit [CharZero k] in
/-- The contraction of a simple tensor. -/
theorem contract_tmul (B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k) (a b y : D.lieAlgebra k) :
    contract B (a ⊗ₜ b) y = B b y • a := by
  simp [contract]

omit [CharZero k] in
/-- A Casimir tensor is one whose contraction is the identity. -/
theorem isCasimirTensor_iff_contract (B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k)
    (t : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    FiniteType.IsCasimirTensor B t ↔ contract B t = LinearMap.id := by
  have : ∀ y, TensorProduct.rid k _ (LinearMap.lTensor _ (B.flip y) t) = contract B t y := by
    intro y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [contract_tmul]
    | add a b ha hb => simp [ha, hb]
  exact ⟨fun h => LinearMap.ext fun y => by rw [← this]; exact h y,
    fun h y => by rw [this, h]; rfl⟩

omit [CharZero k] in
/-- A tensor is recovered from its contraction by a Casimir tensor of a symmetric form. -/
theorem map_contract_eq_self {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k}
    (hs : ∀ x y, B x y = B y x) {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
    (h : contract B (TensorProduct.comm k _ _ t) = LinearMap.id)
    (u : D.lieAlgebra k ⊗[k] D.lieAlgebra k) :
    TensorProduct.map (contract B u) LinearMap.id t = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, TensorProduct.map_add_left, ha, hb]
  | tmul p q =>
    have key : ∀ t', TensorProduct.map (contract B (p ⊗ₜ q)) LinearMap.id t' =
        p ⊗ₜ contract B (TensorProduct.comm k _ _ t') q := fun t' => by
      induction t' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, TensorProduct.tmul_add, ha, hb]
      | tmul a b => simp [contract_tmul, TensorProduct.smul_tmul, hs q a]
    rw [key, h]
    rfl

/-- The product of the factors of a tensor in a representation. -/
def actProduct {M : Type*} [AddCommGroup M] [Module k M]
    (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) :
    D.lieAlgebra k ⊗[k] D.lieAlgebra k →ₗ[k] Module.End k M :=
  LinearMap.mul' k (Module.End k M) ∘ₗ TensorProduct.map π.toLinearMap π.toLinearMap

omit [CharZero k] in
/-- The product of the factors of a simple tensor. -/
theorem actProduct_tmul {M : Type*} [AddCommGroup M] [Module k M]
    (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) (a b : D.lieAlgebra k) :
    actProduct π (a ⊗ₜ b) = π a * π b := by
  simp [actProduct]

omit [CharZero k] in
/-- A vector killed by every `e i` is killed by the positive root spaces. -/
theorem apply_eq_zero_of_pos {M : Type*} [AddCommGroup M] [Module k M]
    (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M) {v : M}
    (hv : ∀ i, π (genE k (Matrix.of D.a) i) v = 0) {γ : I →₀ ℤ} (hγ : 0 ≤ γ) (h0 : γ ≠ 0)
    {x : D.lieAlgebra k} (hx : x ∈ piece D k γ) : π x v = 0 := by
  have hw : ∀ l, π (wordBracket (genE k (Matrix.of D.a)) l) v = 0 := fun l => by
    induction l with
    | nil => simp [wordBracket]
    | cons i l ih =>
      rcases l with _ | ⟨j, l⟩
      · exact hv i
      · simp [wordBracket, LieHom.map_lie, LieRing.of_associative_ring_bracket, ih, hv]
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]
  | mem y hy =>
    rcases hy with ⟨l, -, rfl⟩ | ⟨l, hl, -⟩ | ⟨h, -⟩
    · exact hw l
    · refine absurd (le_antisymm ?_ hγ) h0
      rw [← hl]
      exact neg_nonpos.2 (content_nonneg l)
    · exact absurd h h0

open Classical in
/-- The Casimir tensor of an invariant symmetric form, and its action on highest weight vectors:
with `B (e i, f i) = w i` and `A c = μ` the product of its factors is the scalar
`∑ c i μ i / w i + ∑_β ∑ β i μ i / w i` on a vector of weight `μ` killed by every `e i`. -/
theorem exists_casimirTensor [Fintype I] (hD : D.IsFiniteType)
    {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k} (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) {w : I → k}
    (hw : ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = w i)
    (hw0 : ∀ i, w i ≠ 0) :
    ∃ t : D.lieAlgebra k ⊗[k] D.lieAlgebra k, FiniteType.IsCasimirTensor B t ∧
      TensorProduct.comm k _ _ t = t ∧
      (∀ x, TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) x) LinearMap.id t +
        TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) x) t = 0) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module k M] (π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k M)
        (v : M) (μ c : I → k), (∀ i, π (genH k (Matrix.of D.a) i) v = μ i • v) →
          (∀ i, π (genE k (Matrix.of D.a) i) v = 0) → (∀ i, ∑ j, (D.a i j : k) * c j = μ i) →
          actProduct π t v = ((∑ i, c i * μ i / w i) +
            ∑ β ∈ hD.finite_positiveRoots.toFinset, ∑ i, (β i : k) * μ i / w i) • v := by
  have := finiteDimensional (k := k) hD
  have hb : ∀ i, B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) ≠ 0 := fun i => by
    rw [hw]; exact hw0 i
  have hgram : ∀ i j, B (genH k (Matrix.of D.a) i) (genH k (Matrix.of D.a) j) =
      (D.a j i : k) * w i := fun i j => by rw [form_genH hinv, hw]
  -- the dual family of the `h i`
  have hsolve : ∀ b : I → k, ∃ x : I → k, ∀ j, ∑ i, x i * ((D.a j i : k) * w i) = b j := by
    intro b
    let T : (I → k) →ₗ[k] (I → k) := LinearMap.pi fun j =>
      ∑ i, ((D.a j i : k) * w i) • LinearMap.proj i
    have hT : ∀ x j, T x j = ∑ i, x i * ((D.a j i : k) * w i) := fun x j => by
      simp [T, mul_comm]
    have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx => funext fun l =>
      (mul_eq_zero.1 (congrFun (eq_zero_of_cartan_mulVec hD (c := fun i => x i * w i) fun j => by
        rw [← Pi.zero_apply (M := fun _ : I => k) j, ← hx, hT]
        exact Finset.sum_congr rfl fun i _ => by ring) l)).resolve_right (hw0 l)
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj b
    exact ⟨x, fun j => by rw [← hT, hx]⟩
  choose x hx using fun l => hsolve (Pi.single l 1)
  set hd : I → D.lieAlgebra k := fun l => ∑ i, x l i • genH k (Matrix.of D.a) i with hd_def
  have hdual : ∀ l j, B (hd l) (genH k (Matrix.of D.a) j) = if l = j then 1 else 0 := fun l j => by
    simp only [hd_def, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hgram,
      smul_eq_mul, hx, Pi.single_apply, eq_comm]
  have hmem0 : ∀ (c : I → k), (∑ i, c i • genH k (Matrix.of D.a) i) ∈ piece D k 0 := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (genH_mem i)
  have heq0 : ∀ y z, y ∈ piece D k 0 → z ∈ piece D k 0 →
      (∀ j, B y (genH k (Matrix.of D.a) j) = B z (genH k (Matrix.of D.a) j)) → y = z := by
    intro y z hy hz h
    refine sub_eq_zero.1 (eq_zero_of_orth_nonneg hD hinv hb le_rfl (sub_mem hy hz) fun u hu => ?_)
    rw [neg_zero] at hu
    refine (Submodule.span_le.2 ?_ : Submodule.span k (Set.range (genH k (Matrix.of D.a))) ≤
      LinearMap.ker (B (y - z))) (piece_zero_le hu)
    rintro - ⟨j, rfl⟩
    simp [h j]
  -- root vectors in dual pairs
  have hroot : ∀ β : D.positiveRoots, ∃ e f, e ∈ piece D k β.1 ∧ f ∈ piece D k (-β.1) ∧
      B e f = 1 ∧ (∀ y ∈ piece D k β.1, y ∈ Submodule.span k {e}) ∧
        ∀ y ∈ piece D k (-β.1), y ∈ Submodule.span k {f} := by
    intro β
    obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1
      (piece_ne_bot_of_mem_positiveRoots (k := k) β.2)
    have hβ0 : β.1 ≠ 0 := by
      obtain ⟨⟨g, -, i, hg⟩, -⟩ := β.2
      rw [← hg]
      simp
    obtain ⟨f, hf, hef⟩ : ∃ f ∈ piece D k (-β.1), B e f ≠ 0 := by
      by_contra hc
      exact he0 (eq_zero_of_orth_nonneg hD hinv hb β.2.2 he fun y hy =>
        not_not.1 fun h => hc ⟨y, hy, h⟩)
    have hline : ∀ {γ : I →₀ ℤ} {a : D.lieAlgebra k}, γ ≠ 0 → a ∈ piece D k γ → a ≠ 0 →
        ∀ y ∈ piece D k γ, y ∈ Submodule.span k {a} := by
      intro γ a hγ ha ha0 y hy
      obtain ⟨u, hu⟩ := (root_of_piece_ne_bot hD hγ
        ((Submodule.ne_bot_iff _).2 ⟨a, ha, ha0⟩)).2
      obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1 (hu ha)
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hu hy)
      refine Submodule.mem_span_singleton.2 ⟨q / p, ?_⟩
      rw [← hp, ← hq, smul_smul, div_mul_cancel₀]
      exact fun h => ha0 (by rw [← hp, h, zero_smul])
    refine ⟨e, (B e f)⁻¹ • f, he, Submodule.smul_mem _ _ hf, by simp [hef], hline hβ0 he he0,
      hline (neg_ne_zero.2 hβ0) (Submodule.smul_mem _ _ hf) (smul_ne_zero (inv_ne_zero hef) ?_)⟩
    exact fun h => hef (by simp [h])
  choose e f he hf hef hle hlf using hroot
  have := hD.finite_positiveRoots.to_subtype
  have := Fintype.ofFinite D.positiveRoots
  set t : D.lieAlgebra k ⊗[k] D.lieAlgebra k :=
    (∑ l, hd l ⊗ₜ genH k (Matrix.of D.a) l) + ∑ β, (e β ⊗ₜ f β + f β ⊗ₜ e β) with ht
  have hne : ∀ β : D.positiveRoots, β.1 ≠ 0 := fun β => by
    obtain ⟨⟨g, -, i, hg⟩, -⟩ := β.2
    rw [← hg]
    simp
  have hz : ∀ {γ δ : I →₀ ℤ} {a b}, a ∈ piece D k γ → b ∈ piece D k δ → γ + δ ≠ 0 → B a b = 0 :=
    fun ha hb' h => form_eq_zero_of_add_ne_zero hD hinv ha hb' h
  have hpp : ∀ β γ : D.positiveRoots, β.1 + γ.1 ≠ 0 := fun β γ h => by
    have h1 : γ.1 = -β.1 := eq_neg_of_add_eq_zero_right h
    have h2 : (0 : I →₀ ℤ) ≤ -β.1 := h1 ▸ γ.2.2
    exact hne β (le_antisymm (neg_nonneg.1 h2) β.2.2)
  -- both contractions are the identity
  have hboth : contract B t = LinearMap.id ∧
      contract B (TensorProduct.comm k _ _ t) = LinearMap.id := by
    have hroots : ∀ y, (∑ β, (B (f β) y • e β + B (e β) y • f β)) =
        (∑ β, (B (e β) y • f β + B (f β) y • e β)) := fun y =>
      Finset.sum_congr rfl fun β _ => add_comm _ _
    have hc1 : ∀ y, contract B t y = (∑ l, B (genH k (Matrix.of D.a) l) y • hd l) +
        ∑ β, (B (f β) y • e β + B (e β) y • f β) := fun y => by
      simp [ht, contract_tmul]
    have hc2 : ∀ y, contract B (TensorProduct.comm k _ _ t) y =
        (∑ l, B (hd l) y • genH k (Matrix.of D.a) l) +
          ∑ β, (B (f β) y • e β + B (e β) y • f β) := fun y => by
      simp [ht, contract_tmul, hroots]
    have hroot0 : ∀ γ ∈ piece D k 0, ∑ β, (B (f β) γ • e β + B (e β) γ • f β) = 0 := fun y hy =>
      Finset.sum_eq_zero fun β _ => by
        rw [hz (hf β) hy (by simpa using hne β), hz (he β) hy (by simpa using hne β)]
        simp
    have hpos : ∀ β : D.positiveRoots, ∀ y ∈ piece D k β.1,
        ∑ γ, (B (f γ) y • e γ + B (e γ) y • f γ) = y := fun β y hy => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hle β y hy)
      rw [Finset.sum_eq_single β]
      · rw [hz (he β) hy (hpp β β), zero_smul, add_zero, map_smul, hsymm, hef, smul_eq_mul,
          mul_one]
      · intro γ _ hγ
        rw [hz (he γ) hy (hpp γ β), hz (hf γ) hy ?_]
        · simp
        · rw [neg_add_eq_sub, sub_ne_zero]
          exact fun h => hγ (Subtype.ext h.symm)
      · simp
    have hneg : ∀ β : D.positiveRoots, ∀ y ∈ piece D k (-β.1),
        ∑ γ, (B (f γ) y • e γ + B (e γ) y • f γ) = y := fun β y hy => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hlf β y hy)
      rw [Finset.sum_eq_single β]
      · rw [hz (hf β) hy (by rw [← neg_add, neg_ne_zero]; exact hpp β β), zero_smul, zero_add,
          map_smul, hef, smul_eq_mul, mul_one]
      · intro γ _ hγ
        rw [hz (hf γ) hy (by rw [← neg_add, neg_ne_zero]; exact hpp γ β), hz (he γ) hy ?_]
        · simp
        · rw [← sub_eq_add_neg, sub_ne_zero]
          exact fun h => hγ (Subtype.ext h)
      · simp
    refine ⟨linearMap_ext_of_roots hD (fun j => ?_) (fun β hβ y hy => ?_) fun β hβ y hy => ?_,
      linearMap_ext_of_roots hD (fun j => ?_) (fun β hβ y hy => ?_) fun β hβ y hy => ?_⟩
    · rw [hc1, hroot0 _ (genH_mem j), add_zero, LinearMap.id_apply]
      refine heq0 _ _ ?_ (genH_mem j) fun l => ?_
      · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hmem0 _)
      · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hdual,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact hsymm _ _
    · rw [hc1, hpos ⟨β, hβ⟩ y hy, Finset.sum_eq_zero fun l _ => ?_, zero_add]
      · rfl
      · rw [hz (genH_mem l) hy (by simpa using hne ⟨β, hβ⟩), zero_smul]
    · rw [hc1, hneg ⟨β, hβ⟩ y hy, Finset.sum_eq_zero fun l _ => ?_, zero_add]
      · rfl
      · rw [hz (genH_mem l) hy (by simpa using hne ⟨β, hβ⟩), zero_smul]
    · rw [hc2, hroot0 _ (genH_mem j), add_zero, LinearMap.id_apply]
      simp [hdual]
    · rw [hc2, hpos ⟨β, hβ⟩ y hy, Finset.sum_eq_zero fun l _ => ?_, zero_add]
      · rfl
      · rw [hz (hmem0 _) hy (by simpa using hne ⟨β, hβ⟩), zero_smul]
    · rw [hc2, hneg ⟨β, hβ⟩ y hy, Finset.sum_eq_zero fun l _ => ?_, zero_add]
      · rfl
      · rw [hz (hmem0 _) hy (by simpa using hne ⟨β, hβ⟩), zero_smul]
  refine ⟨t, (isCasimirTensor_iff_contract B t).2 hboth.1, ?_, fun z => ?_, ?_⟩
  · rw [← map_contract_eq_self hsymm hboth.2 (TensorProduct.comm k _ _ t), hboth.2,
      TensorProduct.map_id, LinearMap.id_apply]
  · set u := TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) z) LinearMap.id t +
      TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) z) t with hu
    have key : ∀ t', contract B
        (TensorProduct.map (LieAlgebra.ad k (D.lieAlgebra k) z) LinearMap.id t' +
        TensorProduct.map LinearMap.id (LieAlgebra.ad k (D.lieAlgebra k) z) t') =
          (LieAlgebra.ad k (D.lieAlgebra k) z) ∘ₗ contract B t' -
            contract B t' ∘ₗ (LieAlgebra.ad k (D.lieAlgebra k) z) := fun t' => by
      induction t' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, LinearMap.comp_add, LinearMap.add_comp] at ha hb ⊢
        rw [add_add_add_comm, ha, hb]
        abel
      | tmul a b =>
        refine LinearMap.ext fun y => ?_
        have : B ⁅z, b⁆ y = -B b ⁅z, y⁆ := by
          rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv]
        simp [contract_tmul, this, sub_eq_add_neg]
    rw [← map_contract_eq_self hsymm hboth.2 u, hu, key, hboth.1]
    simp
  · intro M _ _ π v μ c hμ hE hc
    have hact : ∀ a : I → k, π (∑ i, a i • genH k (Matrix.of D.a) i) v = (∑ i, a i * μ i) • v :=
      fun a => by simp [LinearMap.sum_apply, hμ, smul_smul, Finset.sum_smul]
    have hcartan : (∑ l, μ l • hd l) = ∑ i, (c i / w i) • genH k (Matrix.of D.a) i := by
      refine heq0 _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hmem0 _)) (hmem0 _)
        fun j => ?_
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hdual, hgram,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← hc j]
      exact Finset.sum_congr rfl fun i _ => by field_simp [hw0 i]
    have hbr : ∀ β : D.positiveRoots, ⁅e β, f β⁆ =
        ∑ i, ((β.1 i : k) / w i) • genH k (Matrix.of D.a) i := fun β => by
      refine heq0 _ _ ?_ (hmem0 _) fun j => ?_
      · simpa using lie_mem_piece hD (he β) (hf β)
      · rw [hinv, ← lie_skew, lie_genH_of_mem (hf β), map_neg, map_zsmul, hef]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hgram, map_neg,
          neg_smul, neg_neg, smul_eq_mul, zsmul_eq_mul, mul_one]
        simp [CartanDatum.rootLattice, linearCombination_apply, Finsupp.sum_fintype]
        exact Finset.sum_congr rfl fun i _ => by field_simp [hw0 i]
    rw [ht, map_add, map_sum, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.sum_apply, add_smul]
    congr 1
    · have : ∀ l, actProduct π (hd l ⊗ₜ genH k (Matrix.of D.a) l) v = π (μ l • hd l) v := by
        intro l
        rw [actProduct_tmul, Module.End.mul_apply, hμ, map_smul, map_smul, LinearMap.smul_apply]
      rw [Finset.sum_congr rfl fun l _ => this l, ← LinearMap.sum_apply, ← map_sum, hcartan, hact]
      exact congrArg (· • v) (Finset.sum_congr rfl fun i _ => by ring)
    · rw [Finset.sum_subtype hD.finite_positiveRoots.toFinset
        (fun β => hD.finite_positiveRoots.mem_toFinset) (fun β => ∑ i, (β i : k) * μ i / w i),
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hev : π (e β) v = 0 := apply_eq_zero_of_pos π hE β.2.2 (hne β) (he β)
      have h1 := LinearMap.congr_fun (π.map_lie (e β) (f β)) v
      rw [hbr, hact] at h1
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
        hev, map_zero, sub_zero] at h1
      rw [map_add, LinearMap.add_apply, actProduct_tmul, actProduct_tmul, Module.End.mul_apply,
        Module.End.mul_apply, hev, map_zero, add_zero, ← h1]
      exact congrArg (· • v) (Finset.sum_congr rfl fun i _ => by ring)

end Canon.SerreAlgebra
