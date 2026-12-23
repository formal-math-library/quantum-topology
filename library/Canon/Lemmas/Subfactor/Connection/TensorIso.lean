/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Monoidal
import Canon.Lemmas.Subfactor.Connection.SectorComp

/-!
# The sectors of connections: tensor products and the unit

In the monoidal category of sectors of the string algebra of a graph `K`, the tensor product of
the sectors of two connections of `K` to itself is isomorphic to the sector of the product of the
connections, and the unit sector is isomorphic to the sector of the identity connection. The
matrices of the isomorphisms are written out: the first pair selects the composable pairs of
vertical edges, cut down by the vertex projections of their lower ends; the second pair is the
column and the row of the vertex projections.

## Main definitions

* `Subfactor.Connection.tensorIso γ δ : γ.toSect ⊗ δ.toSect ≅ (γ.comp δ).toSect`.
* `Subfactor.Connection.unitIso K : 𝟙_ (Sect ℂ K.Alg) ≅ (one K).toSect`.
-/

open Matrix CategoryTheory MonoidalCategory

namespace Subfactor

namespace Connection

variable {K : StringGraph}

/-! ### The tensor product of the sectors of two connections -/

section Tensor

variable (γ δ : Connection K K)

/-- The composite of the sectors of two connections, as a matrix over the pairs of vertical
edges: the homomorphism of the tensor product of the two sectors. -/
noncomputable def sectorPair (x : K.Alg) : Matrix (γ.E × δ.E) (γ.E × δ.E) K.Alg :=
  Matrix.of fun ef ef' => δ.sector (γ.sector x ef.1 ef'.1) ef.2 ef'.2

/-- The matrix of the isomorphism from the tensor product of the sectors of two connections to
the sector of their product: the composable pairs of vertical edges, cut down by the vertex
projections. -/
noncomputable def tensorMatHom : Matrix (γ.comp δ).E (γ.E × δ.E) K.Alg :=
  Matrix.of fun p ef => if p.1 = ef then K.vertexProj (δ.t ef.2) else 0

/-- The matrix of the inverse isomorphism. -/
noncomputable def tensorMatInv : Matrix (γ.E × δ.E) (γ.comp δ).E K.Alg :=
  Matrix.of fun ef p => if p.1 = ef then K.vertexProj (δ.t ef.2) else 0

/-- The matrix `tensorMatHom γ δ` intertwines `sectorPair γ δ` with the sector of the composite
connection. -/
theorem tensorMatHom_mul_sectorPair (x : K.Alg) :
    tensorMatHom γ δ * sectorPair γ δ x = (γ.comp δ).sector x * tensorMatHom γ δ := by
  ext p ef
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single p.1]
  · have h1 : tensorMatHom γ δ p p.1 = K.vertexProj (δ.t p.1.2) := if_pos rfl
    rw [h1]
    change K.vertexProj (δ.t p.1.2) * δ.sector (γ.sector x p.1.1 ef.1) p.1.2 ef.2 = _
    rw [vertexProj_mul_sector]
    by_cases h : γ.t ef.1 = δ.s ef.2
    · rw [Finset.sum_eq_single (⟨ef, h⟩ : (γ.comp δ).E)]
      · have h2 : tensorMatHom γ δ (⟨ef, h⟩ : (γ.comp δ).E) ef = K.vertexProj (δ.t ef.2) :=
          if_pos rfl
        rw [h2, sector_comp, sector_mul_vertexProj]
      · intro q _ hq
        have h2 : tensorMatHom γ δ q ef = 0 := if_neg fun hh => hq (Subtype.ext hh)
        rw [h2, mul_zero]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [sector_sector_eq_zero γ δ x _ _ _ _ fun hh => h hh.2]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      have h2 : tensorMatHom γ δ q ef = 0 := if_neg fun hh : q.1 = ef => h (hh ▸ q.2)
      rw [h2, mul_zero]
  · intro ef' _ hef'
    have h1 : tensorMatHom γ δ p ef' = 0 := if_neg fun hh => hef' hh.symm
    rw [h1, zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The matrix `tensorMatHom γ δ` is fixed by left multiplication with the sector of the unit. -/
theorem sector_one_mul_tensorMatHom :
    (γ.comp δ).sector 1 * tensorMatHom γ δ = tensorMatHom γ δ := by
  ext p ef
  rw [sector_one, Matrix.diagonal_mul]
  change K.vertexProj (δ.t p.1.2) * (if p.1 = ef then K.vertexProj (δ.t ef.2) else 0) =
    if p.1 = ef then K.vertexProj (δ.t ef.2) else 0
  by_cases h : p.1 = ef
  · rw [if_pos h, ← h, K.vertexProj_mul_vertexProj, if_pos rfl]
  · rw [if_neg h, mul_zero]

/-- The matrix `tensorMatInv γ δ` intertwines the sector of the composite connection with
`sectorPair γ δ`. -/
theorem tensorMatInv_mul_sector (x : K.Alg) :
    tensorMatInv γ δ * (γ.comp δ).sector x = sectorPair γ δ x * tensorMatInv γ δ := by
  ext ef q
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single q.1]
  · have h1 : tensorMatInv γ δ q.1 q = K.vertexProj (δ.t q.1.2) := if_pos rfl
    rw [h1]
    change _ = δ.sector (γ.sector x ef.1 q.1.1) ef.2 q.1.2 * K.vertexProj (δ.t q.1.2)
    rw [sector_mul_vertexProj]
    by_cases h : γ.t ef.1 = δ.s ef.2
    · rw [Finset.sum_eq_single (⟨ef, h⟩ : (γ.comp δ).E)]
      · have h2 : tensorMatInv γ δ ef (⟨ef, h⟩ : (γ.comp δ).E) = K.vertexProj (δ.t ef.2) :=
          if_pos rfl
        rw [h2, sector_comp]
        exact vertexProj_mul_sector δ _ _ _
      · intro p _ hp
        have h2 : tensorMatInv γ δ ef p = 0 := if_neg fun hh => hp (Subtype.ext hh)
        rw [h2, zero_mul]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [sector_sector_eq_zero γ δ x _ _ _ _ fun hh => h hh.1]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h2 : tensorMatInv γ δ ef p = 0 := if_neg fun hh : p.1 = ef => h (hh ▸ p.2)
      rw [h2, zero_mul]
  · intro ef' _ hef'
    have h1 : tensorMatInv γ δ ef' q = 0 := if_neg fun hh => hef' hh.symm
    rw [h1, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The entries of `sectorPair γ δ 1`: vertex projections on the diagonal at composable pairs of
edges, and zero elsewhere. -/
theorem sectorPair_one_apply (ef ef' : γ.E × δ.E) :
    sectorPair γ δ 1 ef ef' =
      if ef = ef' ∧ γ.t ef.1 = δ.s ef.2 then K.vertexProj (δ.t ef.2) else 0 := by
  change δ.sector (γ.sector 1 ef.1 ef'.1) ef.2 ef'.2 = _
  rw [sector_sector_one]
  refine if_congr ⟨fun h => ⟨Prod.ext h.1 h.2.1, h.2.2⟩, fun h => ?_⟩ rfl rfl
  obtain ⟨rfl, h2⟩ := h
  exact ⟨rfl, rfl, h2⟩

/-- The matrix `tensorMatInv γ δ` is fixed by left multiplication with `sectorPair γ δ 1`. -/
theorem sectorPair_one_mul_tensorMatInv :
    sectorPair γ δ 1 * tensorMatInv γ δ = tensorMatInv γ δ := by
  ext ef q
  rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
  · rw [sectorPair_one_apply]
    change _ * (if q.1 = q.1 then K.vertexProj (δ.t q.1.2) else 0) =
      if q.1 = ef then K.vertexProj (δ.t ef.2) else 0
    rw [if_pos rfl]
    by_cases h : q.1 = ef
    · have h2 : ef = q.1 ∧ γ.t ef.1 = δ.s ef.2 := ⟨h.symm, h ▸ q.2⟩
      rw [if_pos h2, if_pos h, ← h, K.vertexProj_mul_vertexProj, if_pos rfl]
    · have h2 : ¬ (ef = q.1 ∧ γ.t ef.1 = δ.s ef.2) := fun hh => h hh.1.symm
      rw [if_neg h2, if_neg h, zero_mul]
  · intro ef' _ hef'
    have h1 : tensorMatInv γ δ ef' q = 0 := if_neg fun hh => hef' hh.symm
    rw [h1, mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The product `tensorMatInv γ δ * tensorMatHom γ δ` is `sectorPair γ δ 1`. -/
theorem tensorMatInv_mul_tensorMatHom :
    tensorMatInv γ δ * tensorMatHom γ δ = sectorPair γ δ 1 := by
  ext ef ef'
  rw [Matrix.mul_apply, sectorPair_one_apply]
  by_cases h : γ.t ef.1 = δ.s ef.2
  · rw [Finset.sum_eq_single (⟨ef, h⟩ : (γ.comp δ).E)]
    · change (if ef = ef then K.vertexProj (δ.t ef.2) else 0) *
        (if ef = ef' then K.vertexProj (δ.t ef'.2) else 0) = _
      rw [if_pos rfl]
      by_cases h' : ef = ef'
      · have h2 : ef = ef' ∧ γ.t ef.1 = δ.s ef.2 := ⟨h', h⟩
        rw [if_pos h', if_pos h2, ← h', K.vertexProj_mul_vertexProj, if_pos rfl]
      · have h2 : ¬ (ef = ef' ∧ γ.t ef.1 = δ.s ef.2) := fun hh => h' hh.1
        rw [if_neg h', if_neg h2, mul_zero]
    · intro p _ hp
      have h2 : tensorMatInv γ δ ef p = 0 := if_neg fun hh => hp (Subtype.ext hh)
      rw [h2, zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · have h2 : ¬ (ef = ef' ∧ γ.t ef.1 = δ.s ef.2) := fun hh => h hh.2
    rw [if_neg h2]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h3 : tensorMatInv γ δ ef p = 0 := if_neg fun hh : p.1 = ef => h (hh ▸ p.2)
    rw [h3, zero_mul]

/-- The product `tensorMatHom γ δ * tensorMatInv γ δ` is the sector of the unit for the composite
connection. -/
theorem tensorMatHom_mul_tensorMatInv :
    tensorMatHom γ δ * tensorMatInv γ δ = (γ.comp δ).sector 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single p.1, sector_one, Matrix.diagonal_apply]
  · change (if p.1 = p.1 then K.vertexProj (δ.t p.1.2) else 0) *
      (if q.1 = p.1 then K.vertexProj (δ.t p.1.2) else 0) =
        if p = q then K.vertexProj (δ.t p.1.2) else 0
    rw [if_pos rfl]
    by_cases h : p = q
    · rw [if_pos h, if_pos (congrArg Subtype.val h.symm), K.vertexProj_mul_vertexProj, if_pos rfl]
    · rw [if_neg h, if_neg fun hh : q.1 = p.1 => h (Subtype.ext hh.symm), mul_zero]
  · intro ef _ hef
    have h1 : tensorMatHom γ δ p ef = 0 := if_neg fun hh => hef hh.symm
    rw [h1, zero_mul]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The tensor product of the sectors of two connections is the sector of their product. -/
noncomputable def tensorIso : γ.toSect ⊗ δ.toSect ≅ (γ.comp δ).toSect where
  hom := ⟨tensorMatHom γ δ, tensorMatHom_mul_sectorPair γ δ, sector_one_mul_tensorMatHom γ δ⟩
  inv := ⟨tensorMatInv γ δ, tensorMatInv_mul_sector γ δ, sectorPair_one_mul_tensorMatInv γ δ⟩
  hom_inv_id := Sect.hom_ext (tensorMatInv_mul_tensorMatHom γ δ)
  inv_hom_id := Sect.hom_ext (tensorMatHom_mul_tensorMatInv γ δ)

end Tensor

/-! ### The unit sector -/

section Unit

variable (K : StringGraph)

/-- The matrix of the isomorphism from the unit sector to the sector of the identity connection:
the column of the vertex projections. -/
noncomputable def unitMatHom : Matrix K.V Unit K.Alg :=
  Matrix.of fun v _ => K.vertexProj v

/-- The matrix of the inverse isomorphism: the row of the vertex projections. -/
noncomputable def unitMatInv : Matrix Unit K.V K.Alg :=
  Matrix.of fun _ v => K.vertexProj v

/-- The matrix `unitMatHom K` intertwines the identity of `K.Alg` with the sector of the unit
connection. -/
theorem unitMatHom_mul_of (x : K.Alg) :
    unitMatHom K * (Matrix.of fun _ _ => x : Matrix Unit Unit K.Alg) =
      (one K).sector x * unitMatHom K := by
  ext v u
  simp only [Matrix.mul_apply, Fintype.sum_unique]
  change K.vertexProj v * x = ∑ w, (one K).sector x v w * K.vertexProj w
  have h : ∀ w, (one K).sector x v w * K.vertexProj w = K.vertexProj v * x * K.vertexProj w :=
    fun w => by
      rw [sector_one_apply, mul_assoc, K.vertexProj_mul_vertexProj, if_pos rfl]
  rw [Finset.sum_congr rfl fun w _ => h w, ← Finset.mul_sum, K.sum_vertexProj, mul_one]

/-- The matrix `unitMatHom K` is fixed by left multiplication with the sector of the unit. -/
theorem sector_one_mul_unitMatHom : (one K).sector 1 * unitMatHom K = unitMatHom K := by
  ext v u
  rw [sector_one, Matrix.diagonal_mul]
  change K.vertexProj v * K.vertexProj v = K.vertexProj v
  rw [K.vertexProj_mul_vertexProj, if_pos rfl]

/-- The matrix `unitMatInv K` intertwines the sector of the unit connection with the identity of
`K.Alg`. -/
theorem unitMatInv_mul_sector (x : K.Alg) :
    unitMatInv K * (one K).sector x =
      (Matrix.of fun _ _ => x : Matrix Unit Unit K.Alg) * unitMatInv K := by
  ext u w
  simp only [Matrix.mul_apply, Fintype.sum_unique]
  change ∑ v, K.vertexProj v * (one K).sector x v w = x * K.vertexProj w
  have h : ∀ v, K.vertexProj v * (one K).sector x v w = K.vertexProj v * (x * K.vertexProj w) :=
    fun v => by
      rw [sector_one_apply, ← mul_assoc, ← mul_assoc, K.vertexProj_mul_vertexProj, if_pos rfl,
        mul_assoc]
  rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.sum_mul, K.sum_vertexProj, one_mul]

/-- The matrix `unitMatInv K` is fixed by left multiplication with the one-by-one matrix with entry
`1`. -/
theorem of_one_mul_unitMatInv :
    (Matrix.of fun _ _ => 1 : Matrix Unit Unit K.Alg) * unitMatInv K = unitMatInv K := by
  ext u w
  simp only [Matrix.mul_apply, Fintype.sum_unique]
  exact one_mul _

/-- The product `unitMatInv K * unitMatHom K` is the one-by-one matrix with entry `1`. -/
theorem unitMatInv_mul_unitMatHom :
    unitMatInv K * unitMatHom K = (Matrix.of fun _ _ => 1 : Matrix Unit Unit K.Alg) := by
  ext u u'
  rw [Matrix.mul_apply]
  change ∑ v, K.vertexProj v * K.vertexProj v = 1
  have h : ∀ v, K.vertexProj v * K.vertexProj v = K.vertexProj v := fun v => by
    rw [K.vertexProj_mul_vertexProj, if_pos rfl]
  rw [Finset.sum_congr rfl fun v _ => h v, K.sum_vertexProj]

/-- The product `unitMatHom K * unitMatInv K` is the sector of the unit for the unit connection. -/
theorem unitMatHom_mul_unitMatInv : unitMatHom K * unitMatInv K = (one K).sector 1 := by
  ext v w
  simp only [Matrix.mul_apply, Fintype.sum_unique]
  rw [sector_one, Matrix.diagonal_apply]
  change K.vertexProj v * K.vertexProj w = if v = w then K.vertexProj v else 0
  exact K.vertexProj_mul_vertexProj v w

/-- The unit sector is the sector of the identity connection. -/
noncomputable def unitIso : 𝟙_ (Sect ℂ K.Alg) ≅ (one K).toSect where
  hom := ⟨unitMatHom K, unitMatHom_mul_of K, sector_one_mul_unitMatHom K⟩
  inv := ⟨unitMatInv K, unitMatInv_mul_sector K, of_one_mul_unitMatInv K⟩
  hom_inv_id := Sect.hom_ext (unitMatInv_mul_unitMatHom K)
  inv_hom_id := Sect.hom_ext (unitMatHom_mul_unitMatInv K)

end Unit

end Connection

end Subfactor
