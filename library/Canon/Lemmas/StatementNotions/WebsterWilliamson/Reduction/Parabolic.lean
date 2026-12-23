import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Matrices

/-!
# Upper triangular block matrices

An invertible upper triangular block matrix has an invertible block diagonal part, and free entries
above the blocks. The block diagonal part of a product is the product of the block diagonal parts.
So the matrix is uniquely the product of a unipotent and a block diagonal one.

## Main definitions

* `WebsterWilliamson.parabolicSubgroup`: the invertible upper triangular block matrices.
* `WebsterWilliamson.parabolicSubgroup.blockPart`: the block diagonal part.

## Main results

* `WebsterWilliamson.parabolicSubgroup.existsUnique_ofBlocks`: the matrices with a given block
  diagonal part.
* `WebsterWilliamson.parabolicSubgroup.existsUnique_ofBlocks_one_mul`: the factorisation.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ}

/-- The invertible upper triangular block matrices, for a partition `b` of the indices. -/
def parabolicSubgroup (b : Fin n → Fin n) (A : Type*) [CommRing A] : Subgroup (GL (Fin n) A) where
  carrier := {g | BlockTriangular g.1 b}
  mul_mem' hg hh := hg.mul hh
  one_mem' := blockTriangular_one
  inv_mem' {g} hg := by
    have := g.invertible
    change BlockTriangular (g⁻¹).1 b
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

namespace parabolicSubgroup

variable {b : Fin n → Fin n} {A B : Type*} [CommRing A] [CommRing B]

theorem le_of_monotone (hb : Monotone b) : parabolicSubgroup id A ≤ parabolicSubgroup b A :=
  fun _ hg _ _ h ↦ hg (hb.reflect_lt h)

theorem blockSubgroup_le : blockSubgroup b A ≤ parabolicSubgroup b A :=
  fun _ hg p q h ↦ hg p q h.ne'

variable (b) in
/-- The map of upper triangular block matrices that a map of rings induces. -/
def map (f : A →+* B) : parabolicSubgroup b A →* parabolicSubgroup b B :=
  ((GeneralLinearGroup.map f).comp (parabolicSubgroup b A).subtype).codRestrict _ fun g ↦
    BlockTriangular.map f g.2

/-- The determinant of an upper triangular block matrix depends only on the blocks. -/
theorem det_eq_of_blocks {M N : Matrix (Fin n) (Fin n) A} (hM : BlockTriangular M b)
    (hN : BlockTriangular N b) (h : ∀ p q, b p = b q → M p q = N p q) : M.det = N.det := by
  rw [hM.det_fintype, hN.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ congrArg det (Matrix.ext fun p q ↦ ?_)
  exact h p.1 q.1 (p.2.trans q.2.symm)

/-- The matrix with the entries of `M` in the blocks. -/
def blockEntries (b : Fin n → Fin n) (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  .of fun p q ↦ if b p = b q then M p q else 0

theorem blockEntries_of_eq (M : Matrix (Fin n) (Fin n) A) {p q : Fin n} (h : b p = b q) :
    blockEntries b M p q = M p q :=
  if_pos h

theorem blockEntries_of_ne (M : Matrix (Fin n) (Fin n) A) {p q : Fin n} (h : b p ≠ b q) :
    blockEntries b M p q = 0 :=
  if_neg h

theorem blockEntries_mul {M N : Matrix (Fin n) (Fin n) A} (hM : BlockTriangular M b)
    (hN : BlockTriangular N b) :
    blockEntries b (M * N) = blockEntries b M * blockEntries b N := by
  ext p q
  rw [mul_apply]
  by_cases h : b p = b q
  · refine (if_pos h).trans ((mul_apply ..).trans (Finset.sum_congr rfl fun r _ ↦ ?_))
    obtain hr | hr | hr := lt_trichotomy (b p) (b r)
    · rw [blockEntries_of_ne M hr.ne, zero_mul, hN (h ▸ hr), mul_zero]
    · rw [blockEntries_of_eq M hr, blockEntries_of_eq N (hr.symm.trans h)]
    · rw [blockEntries_of_ne M hr.ne', zero_mul, hM hr, zero_mul]
  · rw [blockEntries_of_ne _ h]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    by_cases hr : b p = b r
    · rw [blockEntries_of_ne N fun h' ↦ h (hr.trans h'), mul_zero]
    · rw [blockEntries_of_ne M hr, zero_mul]

/-- The block diagonal part of an upper triangular block matrix. -/
def blockPart : parabolicSubgroup b A →* blockSubgroup b A :=
  .mk' (fun g ↦ ⟨GeneralLinearGroup.mk'' (blockEntries b g.1.1) (by
    rw [det_eq_of_blocks (fun _ _ h ↦ blockEntries_of_ne _ h.ne') g.2 fun _ _ h ↦ if_pos h]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g.1.isUnit), fun _ _ ↦ blockEntries_of_ne _⟩)
    fun g h ↦ Subtype.ext (Units.ext (blockEntries_mul g.2 h.2))

theorem map_blockPart (f : A →+* B) (g : parabolicSubgroup b A) :
    blockPart (map b f g) = blockSubgroup.map b f (blockPart g) :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q ↦ by
    refine Eq.trans ?_ (apply_ite f (b p = b q) (g.1.1 p q) 0).symm
    rw [map_zero]
    rfl

theorem blockPart_inclusion (y : blockSubgroup b A) :
    blockPart (Subgroup.inclusion blockSubgroup_le y) = y :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q ↦ by
    by_cases h : b p = b q
    · exact if_pos h
    · exact (if_neg h).trans (y.2 p q h).symm

variable (b) in
/-- The places above the blocks. -/
abbrev AboveBlocks : Type := {p : Fin n × Fin n // b p.1 < b p.2}

section

variable (y : blockSubgroup b A) (s : AboveBlocks b → A)

/-- The upper triangular block matrix with the given block diagonal part and the given entries above
the blocks. -/
def ofBlocks : parabolicSubgroup b A :=
  have h : BlockTriangular (.of fun p q ↦ if h : b p < b q then s ⟨(p, q), h⟩ else y.1.1 p q) b :=
    fun p q h ↦ (dif_neg h.not_gt).trans (y.2 p q h.ne')
  ⟨GeneralLinearGroup.mk'' _ (by
    rw [det_eq_of_blocks h (blockSubgroup_le y.2) fun p q h ↦ dif_neg h.not_lt]
    exact (Matrix.isUnit_iff_isUnit_det _).1 y.1.isUnit), h⟩

theorem ofBlocks_of_lt {p q : Fin n} (h : b p < b q) : (ofBlocks y s).1.1 p q = s ⟨(p, q), h⟩ :=
  dif_pos h

theorem ofBlocks_of_not_lt {p q : Fin n} (h : ¬ b p < b q) :
    (ofBlocks y s).1.1 p q = y.1.1 p q :=
  dif_neg h

theorem blockPart_ofBlocks : blockPart (ofBlocks y s) = y :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q ↦ by
    by_cases h : b p = b q
    · exact (if_pos h).trans (ofBlocks_of_not_lt y s h.not_lt)
    · exact (if_neg h).trans (y.2 p q h).symm

theorem map_ofBlocks (f : A →+* B) :
    map b f (ofBlocks y s) = ofBlocks (blockSubgroup.map b f y) (f ∘ s) :=
  Subtype.ext <| Units.ext <| Matrix.ext fun p q ↦ by
    by_cases h : b p < b q
    · exact (congrArg f (ofBlocks_of_lt y s h)).trans (ofBlocks_of_lt _ (f ∘ s) h).symm
    · exact (congrArg f (ofBlocks_of_not_lt y s h)).trans
        (ofBlocks_of_not_lt (blockSubgroup.map b f y) (f ∘ s) h).symm

end

/-- The matrices with a given block diagonal part have free entries above the blocks. -/
theorem existsUnique_ofBlocks {g : parabolicSubgroup b A} {y : blockSubgroup b A}
    (h : blockPart g = y) : ∃! s, ofBlocks y s = g := by
  subst h
  refine ⟨fun p ↦ g.1.1 p.1.1 p.1.2, Subtype.ext (Units.ext (Matrix.ext fun p q ↦ ?_)),
    fun s hs ↦ funext fun p ↦ ?_⟩
  · obtain h | h | h := lt_trichotomy (b p) (b q)
    · exact ofBlocks_of_lt _ _ h
    · exact (ofBlocks_of_not_lt _ _ h.not_lt).trans (if_pos h)
    · exact ((ofBlocks (blockPart g) _).2 h).trans (g.2 h).symm
  · exact (ofBlocks_of_lt _ s p.2).symm.trans congr(($hs).1.1 p.1.1 p.1.2)

/-- A matrix is uniquely the product of a unipotent and a block diagonal one. -/
theorem existsUnique_ofBlocks_one_mul (g : parabolicSubgroup b A) :
    ∃! σ : (AboveBlocks b → A) × blockSubgroup b A,
      ofBlocks 1 σ.1 * Subgroup.inclusion blockSubgroup_le σ.2 = g := by
  have h : blockPart (g * (Subgroup.inclusion blockSubgroup_le (blockPart g))⁻¹) = 1 := by
    rw [map_mul, map_inv, blockPart_inclusion, mul_inv_cancel]
  obtain ⟨s, hs, huniq⟩ := existsUnique_ofBlocks h
  refine ⟨(s, blockPart g), mul_eq_of_eq_mul_inv hs, ?_⟩
  rintro ⟨s', y⟩ h'
  have hy : y = blockPart g := by
    rw [← h', map_mul, blockPart_ofBlocks, blockPart_inclusion, one_mul]
  subst hy
  exact Prod.ext (huniq s' (eq_mul_inv_of_mul_eq h')) rfl

end parabolicSubgroup

end WebsterWilliamson
