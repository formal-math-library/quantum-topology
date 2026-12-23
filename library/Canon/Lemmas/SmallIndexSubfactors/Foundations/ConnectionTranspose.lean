/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.AutProduct
import Canon.Lemmas.Subfactor.Connection.Count
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Transposed flat fields and conjugate connections

The transpose of a flat field from `γ` to `γ'` is a flat field from the conjugate of `γ'` to the
conjugate of `γ`, and the adjoint is one from `γ'` to `γ`. So the category of connections of a
connected graph has spaces of morphisms of the same dimensions after conjugation or after
exchanging source and target. The conjugate of a product is the product of the conjugates in the
opposite order, and a non-zero flat field between two connections with one-dimensional spaces
of flat endomorphisms gives an isomorphism.

## Main definitions

* `SmallIndexSubfactors.flatTransposeEquiv`: the transposition of flat fields.
* `SmallIndexSubfactors.homEquivFlat`: morphisms of connections as flat fields.
* `SmallIndexSubfactors.connDual`: the conjugate connection, as an object.

## Main statements

* `SmallIndexSubfactors.finrank_hom_connDual`, `SmallIndexSubfactors.finrank_hom_comm`
* `SmallIndexSubfactors.nonempty_connDual_tensor_iso`,
  `SmallIndexSubfactors.nonempty_connDual_comp_dual_iso`
* `SmallIndexSubfactors.nonempty_iso_of_mem_flat`
-/

open Matrix CategoryTheory MonoidalCategory
open scoped ComplexOrder

open Subfactor Subfactor.Connection

namespace SmallIndexSubfactors

variable {K L M : StringGraph}

/-- The transpose of a flat field is a flat field between the conjugates, in the other
direction. -/
theorem flat_transpose_mem {γ γ' : Connection K L} {c : Matrix γ'.E γ.E ℂ}
    (hc : c ∈ Flat γ γ') : cᵀ ∈ Flat γ'.dual γ.dual := by
  refine ⟨fun e f h => hc.1 f e fun h' => h ⟨h'.2.symm, h'.1.symm⟩, ?_⟩
  have h := congrArg Matrix.transpose hc.2
  rw [transpose_mul, transpose_mul] at h
  exact h.symm

/-- The transposition of flat fields. -/
def flatTransposeEquiv (γ γ' : Connection K L) : Flat γ γ' ≃ₗ[ℂ] Flat γ'.dual γ.dual where
  toFun c := ⟨c.1ᵀ, flat_transpose_mem c.2⟩
  invFun c := ⟨c.1ᵀ, flat_transpose_mem c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The unit field is flat. -/
theorem flat_one_mem (γ : Connection K L) : (1 : Matrix γ.E γ.E ℂ) ∈ Flat γ γ :=
  ⟨fun _ _ h => one_apply_ne fun e => h ⟨by rw [e], by rw [e]⟩,
    by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- A product of flat fields is flat. -/
theorem flat_mul_mem {γ γ' γ'' : Connection K L} {c : Matrix γ'.E γ.E ℂ}
    {c' : Matrix γ''.E γ'.E ℂ} (hc : c ∈ Flat γ γ') (hc' : c' ∈ Flat γ' γ'') :
    c' * c ∈ Flat γ γ'' := by
  refine ⟨fun g e h => Finset.sum_eq_zero fun f _ => ?_, ?_⟩
  · by_cases hp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e
    · exact (congrArg (· * c f e) (hc'.1 g f fun hh =>
        h ⟨hh.1.trans hp.1, hh.2.trans hp.2⟩)).trans (zero_mul _)
    · exact (congrArg (c' g f * ·) (hc.1 f e hp)).trans (mul_zero _)
  · rw [Matrix.mul_assoc, hc.2, ← Matrix.mul_assoc, hc'.2, Matrix.mul_assoc]

/-- A bijection of the vertical edges that keeps both ends and the cells is a flat field. -/
theorem submatrix_one_mem_flat {γ γ' : Connection K L} (e : γ.E ≃ γ'.E)
    (hs : ∀ x, γ'.s (e x) = γ.s x) (ht : ∀ x, γ'.t (e x) = γ.t x)
    (hW : ∀ x y, γ'.W (e x) (e y) = γ.W x y) :
    (1 : Matrix γ'.E γ'.E ℂ).submatrix (Equiv.refl _) e ∈ Flat γ γ' := by
  refine ⟨fun f x h => one_apply_ne fun hf : f = e x => h ⟨hf ▸ hs x, hf ▸ ht x⟩, ?_⟩
  have hWe : Matrix.of γ.W = (Matrix.of γ'.W).submatrix e e :=
    Matrix.ext fun x y => (hW x y).symm
  rw [hWe, submatrix_mul_equiv, Matrix.one_mul, mul_submatrix_one]
  rfl

/-- The vertical edges of the conjugate of a product are those of the product of the conjugates
in the opposite order. -/
def dualCompEquiv (γ : Connection K L) (δ : Connection L M) :
    (γ.comp δ).dual.E ≃ (δ.dual.comp γ.dual).E where
  toFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
  invFun q := ⟨(q.1.2, q.1.1), q.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchanging source and target does not change the dimension of the space of flat fields. -/
theorem finrank_flat_comm (γ γ' : Connection K L) :
    Module.finrank ℂ (Flat γ γ') = Module.finrank ℂ (Flat γ' γ) := by
  let j : Flat γ γ' ≃+ Flat γ' γ :=
    { toFun := fun c => ⟨c.1ᴴ, Flat.conjTranspose_mem c.2⟩
      invFun := fun c => ⟨c.1ᴴ, Flat.conjTranspose_mem c.2⟩
      left_inv := fun c => Subtype.ext (conjTranspose_conjTranspose c.1)
      right_inv := fun c => Subtype.ext (conjTranspose_conjTranspose c.1)
      map_add' := fun c c' => Subtype.ext (conjTranspose_add c.1 c'.1) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) j
    (starRingAut (R := ℂ)).bijective fun r c => Subtype.ext (conjTranspose_smul r c.1))

/-- The morphisms of the category of connections are the flat fields. -/
noncomputable def homEquivFlat (hK : K.IsConnected) (γ γ' : ConnCat K) :
    (γ ⟶ γ') ≃ₗ[ℂ] Flat (K := K) (L := K) γ γ' :=
  (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect K) (X := γ) (Y := γ'))
    ⟨(ConnCat.toSect K).map_injective, (ConnCat.toSect K).map_surjective⟩).trans
    (flatEquivHom hK γ γ').symm

/-- The conjugate of a connection of a graph to itself. -/
noncomputable def connDual (γ : ConnCat K) : ConnCat K :=
  Connection.dual (K := K) (L := K) γ

/-- A bijection of the vertical edges that keeps both ends and the cells is an isomorphism of
connections. -/
theorem nonempty_iso_of_edgeEquiv {γ γ' : Connection K K} (e : γ.E ≃ γ'.E)
    (hs : ∀ x, γ'.s (e x) = γ.s x) (ht : ∀ x, γ'.t (e x) = γ.t x)
    (hW : ∀ x y, γ'.W (e x) (e y) = γ.W x y) :
    Nonempty (Iso (C := ConnCat K) γ γ') := by
  have h' : (1 : Matrix γ.E γ.E ℂ).submatrix (Equiv.refl _) e.symm ∈ Connection.Flat γ' γ :=
    submatrix_one_mem_flat e.symm (fun x => by rw [← hs, e.apply_symm_apply])
      (fun x => by rw [← ht, e.apply_symm_apply])
      (fun x y => by rw [← hW, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨InducedCategory.isoMk (Connection.toSectIsoOfFlat
    (submatrix_one_mem_flat e hs ht hW) h' ?_ ?_)⟩
  · rw [mul_submatrix_one, submatrix_submatrix]
    ext x y
    simp [one_apply]
  · rw [mul_submatrix_one, submatrix_submatrix]
    ext x y
    simp [one_apply]

/-- The conjugate of a product is the product of the conjugates in the opposite order. -/
theorem nonempty_connDual_tensor_iso (γ δ : ConnCat K) :
    Nonempty (connDual (γ ⊗ δ) ≅ connDual δ ⊗ connDual γ) :=
  nonempty_iso_of_edgeEquiv (dualCompEquiv (K := K) (L := K) γ δ) (fun _ => rfl)
    (fun _ => rfl) fun _ _ => mul_comm _ _

/-- The product of a connection with its conjugate is isomorphic to its own conjugate. -/
theorem nonempty_connDual_comp_dual_iso (α : Connection K L) :
    Nonempty (Iso (C := ConnCat K) (connDual (α.comp α.dual)) (α.comp α.dual)) :=
  nonempty_iso_of_edgeEquiv (dualCompEquiv α α.dual) (fun _ => rfl) (fun _ => rfl)
    fun _ _ => mul_comm _ _

/-- Conjugation reverses the morphisms and keeps the dimension of their spaces. -/
theorem finrank_hom_connDual (hK : K.IsConnected) (γ γ' : ConnCat K) :
    Module.finrank ℂ (connDual γ' ⟶ connDual γ) = Module.finrank ℂ (γ ⟶ γ') :=
  ((homEquivFlat hK γ γ').trans
    ((flatTransposeEquiv (K := K) (L := K) γ γ').trans
      (homEquivFlat hK (connDual γ') (connDual γ)).symm)).finrank_eq.symm

/-- Exchanging source and target keeps the dimension of a space of morphisms. -/
theorem finrank_hom_comm (hK : K.IsConnected) (γ γ' : ConnCat K) :
    Module.finrank ℂ (γ ⟶ γ') = Module.finrank ℂ (γ' ⟶ γ) :=
  (homEquivFlat hK γ γ').finrank_eq.trans
    ((finrank_flat_comm (K := K) (L := K) γ γ').trans (homEquivFlat hK γ' γ).finrank_eq.symm)

/-- A flat endomorphism of a connection with one pair of parallel edges out of a vertex is a
scalar. -/
theorem exists_smul_one_eq_of_mem_flat (hK : K.IsConnected) {δ : Connection K L} (o : K.V)
    (hδ : ∑ b, δ.count o b * δ.count o b ≤ 1) {x : Matrix δ.E δ.E ℂ} (hx : x ∈ Flat δ δ) :
    ∃ r : ℂ, r • (1 : Matrix δ.E δ.E ℂ) = x := by
  rcases isEmpty_or_nonempty δ.E with h | h
  · exact ⟨0, Subsingleton.elim _ _⟩
  have h1 : (⟨1, flat_one_mem δ⟩ : Flat δ δ) ≠ 0 :=
    fun h => one_ne_zero (congrArg Subtype.val h)
  have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).2 ⟨_, h1⟩
  have hle := Connection.finrank_flat_le_sum_count hK δ δ o
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one (K := ℂ)
    (show Module.finrank ℂ (Flat δ δ) = 1 by omega) h1 ⟨x, hx⟩
  exact ⟨r, congrArg Subtype.val hr⟩

/-- The adjoint of a non-zero flat field out of a connection with one pair of parallel edges out
of a vertex is a left inverse up to a scalar. -/
theorem exists_conjTranspose_mul_self_eq (hK : K.IsConnected) {γ γ' : Connection K L} (o : K.V)
    (hγ : ∑ b, γ.count o b * γ.count o b ≤ 1) {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ')
    (hc0 : c ≠ 0) : ∃ r : ℂ, r ≠ 0 ∧ cᴴ * c = r • (1 : Matrix γ.E γ.E ℂ) := by
  obtain ⟨r, hr⟩ := exists_smul_one_eq_of_mem_flat hK o hγ
    (flat_mul_mem hc (Flat.conjTranspose_mem hc))
  exact ⟨r, fun h => hc0 <| conjTranspose_mul_self_eq_zero.1 <| by rw [← hr, h, zero_smul],
    hr.symm⟩

/-- A non-zero flat field between two connections, each with at most one pair of parallel edges
out of a vertex, is a multiple of an isomorphism. -/
theorem nonempty_iso_of_mem_flat (hK : K.IsConnected) {γ γ' : Connection K K} (o : K.V)
    (hγ : ∑ b, γ.count o b * γ.count o b ≤ 1) (hγ' : ∑ b, γ'.count o b * γ'.count o b ≤ 1)
    {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Connection.Flat γ γ') (hc0 : c ≠ 0) :
    Nonempty (Iso (C := ConnCat K) γ γ') := by
  have hc' := Connection.Flat.conjTranspose_mem hc
  obtain ⟨r, hr0, hr⟩ := exists_conjTranspose_mul_self_eq hK o hγ hc hc0
  obtain ⟨r', hr'⟩ := exists_smul_one_eq_of_mem_flat hK o hγ' (flat_mul_mem hc' hc)
  have heq : r' = r := by
    have h : r' • c = r • c := by
      rw [← Matrix.one_mul (r' • c), Matrix.mul_smul, ← Matrix.smul_mul, hr', Matrix.mul_assoc,
        hr, Matrix.mul_smul, Matrix.mul_one]
    exact smul_left_injective ℂ hc0 h
  refine ⟨InducedCategory.isoMk (Connection.toSectIsoOfFlat hc
    (Submodule.smul_mem _ r⁻¹ hc') ?_ ?_)⟩
  · rw [Matrix.smul_mul, hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  · rw [Matrix.mul_smul, ← hr', heq, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- The unit is its own conjugate. -/
theorem nonempty_connDual_unit_iso (K : StringGraph) :
    Nonempty (connDual (𝟙_ (ConnCat K)) ≅ 𝟙_ (ConnCat K)) :=
  nonempty_iso_of_edgeEquiv (Equiv.refl K.V) (fun _ => rfl) (fun _ => rfl)
    fun (a b : K.V) => show (if K.adj a b then (1 : ℂ) else 0) = if K.adj b a then 1 else 0 from
      if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl

/-- A non-zero flat field gives a positive number of morphisms. -/
theorem finrank_hom_pos_of_mem_flat (hK : K.IsConnected) {γ γ' : ConnCat K}
    {c : Matrix (Connection.E (K := K) (L := K) γ') (Connection.E (K := K) (L := K) γ) ℂ}
    (hc : c ∈ Flat γ γ') (hc0 : c ≠ 0) : 0 < Module.finrank ℂ (γ ⟶ γ') := by
  have := Connection.finite_hom hK γ γ'
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨(homEquivFlat hK γ γ').symm ⟨c, hc⟩, fun h => ?_⟩
  exact hc0 (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h))

/-- A connection with a vertical edge has a non-zero endomorphism. -/
theorem finrank_end_pos (hK : K.IsConnected) (γ : ConnCat K) {a b : K.V}
    (h : Connection.count (K := K) (L := K) γ a b ≠ 0) : 0 < Module.finrank ℂ (γ ⟶ γ) := by
  let δ : Connection K K := γ
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 (show 0 < δ.count a b from Nat.pos_of_ne_zero h)
  exact finrank_hom_pos_of_mem_flat (γ := γ) (γ' := γ) hK (flat_one_mem δ) fun h0 =>
    one_ne_zero ((Matrix.one_apply_eq e.1).symm.trans (congrFun (congrFun h0 e.1) e.1))

end SmallIndexSubfactors
