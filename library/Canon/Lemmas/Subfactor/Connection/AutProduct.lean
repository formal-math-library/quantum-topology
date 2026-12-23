/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Category
import Canon.Lemmas.Subfactor.Connection.FlatSector

/-!
# Connections of automorphisms: the square of an involution

Two connections of a graph `K` to itself that carry mutually inverse flat fields have isomorphic
sectors (`Subfactor.Connection.toSectIsoOfFlat`): the matrix over the string algebra of a flat
field is a morphism of the sectors, and the matrix of a product of fields is the product of the
matrices.

The connection of an automorphism `θ` has one vertical edge `a → θ a` for every vertex.  When
`θ` is an involution, the vertical edges of its product with itself are the pairs
`(a → θ a, θ a → a)`, one for every vertex `a`, and the field that is `1` between the vertex `a`
and the pair over `a` is flat in both directions, the cells of the product being the cells of the
identity connection.  Hence the product is isomorphic to the identity connection, the unit of
the category of connections (`Subfactor.Connection.nonempty_ofAut_tensor_self_iso`).
-/

open Matrix CategoryTheory MonoidalCategory

namespace Subfactor

namespace Connection

variable {K L : StringGraph}

/-- The matrix over the string algebra of the unit field of a connection is the idempotent of
its sector. -/
theorem flatMat_one (γ : Connection K L) : flatMat γ γ 1 = γ.sector 1 := by
  rw [sector_one]
  ext f e
  rw [flatMat_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : f = e
  · rw [if_pos h, if_pos h, one_smul, h]
  · rw [if_neg h, if_neg h, zero_smul]

/-- Mutually inverse flat fields between two connections of a graph to itself give an
isomorphism of their sectors. -/
noncomputable def toSectIsoOfFlat {γ γ' : Connection K K} {c : Matrix γ'.E γ.E ℂ}
    {c' : Matrix γ.E γ'.E ℂ} (hc : c ∈ Flat γ γ') (hc' : c' ∈ Flat γ' γ) (h : c' * c = 1)
    (h' : c * c' = 1) : γ.toSect ≅ γ'.toSect where
  hom := ⟨flatMat γ γ' c, flatMat_mul_sector hc, sector_one_mul_flatMat hc⟩
  inv := ⟨flatMat γ' γ c', flatMat_mul_sector hc', sector_one_mul_flatMat hc'⟩
  hom_inv_id := by
    refine Sect.hom_ext ?_
    rw [Sect.comp_mat, Sect.id_mat]
    show flatMat γ' γ c' * flatMat γ γ' c = γ.sector 1
    rw [← flatMat_mul hc, h, flatMat_one]
  inv_hom_id := by
    refine Sect.hom_ext ?_
    rw [Sect.comp_mat, Sect.id_mat]
    show flatMat γ γ' c * flatMat γ' γ c' = γ'.sector 1
    rw [← flatMat_mul hc', h', flatMat_one]

section Involution

variable (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
  (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a)

/-- The field from the product of the connection of `θ` with itself to the identity connection:
`1` between a vertex and the pairs of vertical edges that start at it. -/
def autCap : Matrix (one K).E ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E ℂ :=
  Matrix.of fun (v : K.V) p => if p.1.1 = v then 1 else 0

/-- The field from the identity connection to the product of the connection of `θ` with itself:
the transpose of `Subfactor.Connection.autCap`. -/
def autCup : Matrix ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E (one K).E ℂ :=
  Matrix.of fun p (v : K.V) => if p.1.1 = v then 1 else 0

variable {θ hadj hstart hμ}

/-- A vertical edge of the product of the connection of `θ` with itself is determined by the
vertex at which it starts. -/
theorem ofAut_comp_ext {p q : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E}
    (h : p.1.1 = q.1.1) : p = q := by
  refine Subtype.ext (Prod.ext h ?_)
  have hp : θ p.1.1 = p.1.2 := p.2
  have hq : θ q.1.1 = q.1.2 := q.2
  rw [← hp, ← hq, h]

/-- A sum over the vertical edges of the product of the connection of `θ` with itself that start
at the vertex `v` has one term. -/
theorem sum_ofAut_comp (v : K.V)
    (F : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E → ℂ) :
    (∑ p, if p.1.1 = v then F p else 0) = F ⟨(v, θ v), rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(v, θ v), rfl⟩]
  · rw [if_pos rfl]
  · intro p _ hp
    rw [if_neg fun h => hp (ofAut_comp_ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The cells of the product of the connection of `θ` with itself are those of the identity
connection. -/
theorem ofAut_comp_W (p q : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E) :
    ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).W p q =
      if K.adj p.1.1 q.1.1 then 1 else 0 := by
  have hp : θ p.1.1 = p.1.2 := p.2
  have hq : θ q.1.1 = q.1.2 := q.2
  show ((if K.adj p.1.1 q.1.1 then (1 : ℂ) else 0) * if K.adj p.1.2 q.1.2 then 1 else 0) = _
  rw [← hp, ← hq]
  by_cases h : K.adj p.1.1 q.1.1
  · rw [if_pos h, if_pos ((hadj _ _).2 h), mul_one]
  · rw [if_neg h, zero_mul]

/-- For an involution `θ` the field `Subfactor.Connection.autCap` is flat. -/
theorem autCap_mem (hθ : ∀ a, θ (θ a) = a) :
    autCap θ hadj hstart hμ ∈
      Flat ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)) (one K) := by
  refine ⟨fun (v : K.V) p h => ?_, Matrix.ext fun (v : K.V) q => ?_⟩
  · have hp : θ p.1.1 = p.1.2 := p.2
    refine if_neg fun hv : p.1.1 = v => h ⟨hv.symm, ?_⟩
    show v = θ p.1.2
    rw [← hp, hθ]
    exact hv.symm
  · have e1 : (autCap θ hadj hstart hμ * Matrix.of
        ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).W) v q =
        ∑ p : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E,
          if p.1.1 = v then (if K.adj p.1.1 q.1.1 then (1 : ℂ) else 0) else 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.of_apply, ofAut_comp_W]
      exact (ite_mul _ _ _ _).trans (by rw [one_mul, zero_mul])
    have e2 : (Matrix.of (one K).W * autCap θ hadj hstart hμ) v q =
        ∑ w : K.V, if q.1.1 = w then (if K.adj v w then (1 : ℂ) else 0) else 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun w _ => (mul_ite _ _ _ _).trans (by rw [mul_one, mul_zero]; rfl)
    rw [e1, e2]
    refine (sum_ofAut_comp v _).trans ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- For an involution `θ` the field `Subfactor.Connection.autCup` is flat. -/
theorem autCup_mem (hθ : ∀ a, θ (θ a) = a) :
    autCup θ hadj hstart hμ ∈
      Flat (one K) ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)) := by
  refine ⟨fun p (v : K.V) h => ?_, Matrix.ext fun p (w : K.V) => ?_⟩
  · have hp : θ p.1.1 = p.1.2 := p.2
    refine if_neg fun hv : p.1.1 = v => h ⟨hv, ?_⟩
    show θ p.1.2 = v
    rw [← hp, hθ]
    exact hv
  · have e1 : (autCup θ hadj hstart hμ * Matrix.of (one K).W) p w =
        ∑ v : K.V, if p.1.1 = v then (if K.adj v w then (1 : ℂ) else 0) else 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun v _ => (ite_mul _ _ _ _).trans (by rw [one_mul, zero_mul]; rfl)
    have e2 : (Matrix.of ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).W *
        autCup θ hadj hstart hμ) p w =
        ∑ q : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E,
          if q.1.1 = w then (if K.adj p.1.1 q.1.1 then (1 : ℂ) else 0) else 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.of_apply, ofAut_comp_W]
      exact (mul_ite _ _ _ _).trans (by rw [mul_one, mul_zero])
    rw [e1, e2]
    refine Eq.trans ?_ (sum_ofAut_comp w _).symm
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The field `Subfactor.Connection.autCup` followed by `Subfactor.Connection.autCap` is the
unit field of the identity connection. -/
theorem autCap_mul_autCup : autCap θ hadj hstart hμ * autCup θ hadj hstart hμ = 1 := by
  refine Matrix.ext fun (v w : K.V) => ?_
  have e : (autCap θ hadj hstart hμ * autCup θ hadj hstart hμ) v w =
      ∑ p : ((ofAut θ hadj hstart hμ).comp (ofAut θ hadj hstart hμ)).E,
        if p.1.1 = v then (if p.1.1 = w then (1 : ℂ) else 0) else 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ => (ite_mul _ _ _ _).trans (by rw [one_mul, zero_mul]; rfl)
  rw [e]
  exact (sum_ofAut_comp v _).trans (Matrix.one_apply (i := v) (j := w)).symm

/-- The field `Subfactor.Connection.autCap` followed by `Subfactor.Connection.autCup` is the
unit field of the product of the connection of `θ` with itself. -/
theorem autCup_mul_autCap : autCup θ hadj hstart hμ * autCap θ hadj hstart hμ = 1 := by
  refine Matrix.ext fun p q => ?_
  have e : (autCup θ hadj hstart hμ * autCap θ hadj hstart hμ) p q =
      ∑ v : K.V, if p.1.1 = v then (if q.1.1 = v then (1 : ℂ) else 0) else 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun v _ => (ite_mul _ _ _ _).trans (by rw [one_mul, zero_mul]; rfl)
  rw [e, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Matrix.one_apply]
  by_cases h : p = q
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun h' => h (ofAut_comp_ext h'.symm)]

end Involution

/-- The product of the connection of an involution with itself is isomorphic to the identity
connection. -/
theorem nonempty_ofAut_tensor_self_iso (θ : K.V ≃ K.V)
    (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b) (hstart : ∀ a, K.start (θ a) ↔ K.start a)
    (hμ : ∀ a, K.μ (θ a) = K.μ a) (hθ : ∀ a, θ (θ a) = a) :
    Nonempty (MonoidalCategoryStruct.tensorObj (C := ConnCat K)
      (Connection.ofAut θ hadj hstart hμ) (Connection.ofAut θ hadj hstart hμ) ≅ 𝟙_ (ConnCat K)) :=
  ⟨InducedCategory.isoMk (toSectIsoOfFlat (autCap_mem hθ) (autCup_mem hθ) autCup_mul_autCap
    autCap_mul_autCup)⟩

end Connection

end Subfactor
