/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Basic
import Canon.Lemmas.Subfactor.Connection.Transport

/-!
# The sector of a connection

A biunitary connection `γ` from a graph `K` to a graph `L` transports the string algebra of `K`
into the matrices, indexed by the vertical edges of `γ`, over the string algebra of `L`: on the
`n`-th level it is `x ↦ T (x ⊗ 1) T⋆` for the transfer matrix `T` of `n` cells, and unitarity of
the cells makes this compatible with the inclusions of the levels.  The resulting map
`γ.sector : K.Alg →ₙₐ[ℂ] Matrix γ.E γ.E L.Alg` is multiplicative and commutes with the star, but
it is not unital: it sends `1` to the diagonal matrix of the vertex projections of the lower ends
of the vertical edges.

## Main definitions

* `Subfactor.Connection.transport`: the blocks of the transport of a matrix.
* `Subfactor.Connection.sector`: the sector of a connection.

## Main results

* `Subfactor.Connection.transportMat_inclSucc`: one more cell.
* `Subfactor.Connection.sector_ofLevel`, `sector_star`, `sector_one`, `sector_vertexProj`,
  `sector_mem_level`, `sum_tr_sector`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ : Connection K L) (n : ℕ)

/-- The transport vanishes between paths with different end points. -/
theorem transportMat_eq_zero_of_last_ne (x : Matrix (K.Path n) (K.Path n) ℂ)
    {q q' : γ.E × L.Path n} (h : q.2.last ≠ q'.2.last) : γ.transportMat n x q q' = 0 := by
  rw [transportMat_apply]
  refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
    Finset.sum_eq_zero fun ê _ => ?_
  by_cases h1 : γ.t ê = q.2.last
  · rw [γ.amp_eq_zero_of_t_ne (fun h2 => h (h1.symm.trans h2)) ξ' q'.1, map_zero, mul_zero]
  · rw [γ.amp_eq_zero_of_t_ne h1 ξ q.1, zero_mul, zero_mul]

/-- The sum over the last cells of two rows of cells that end at the same vertical edge. -/
theorem sum_last_cell (a : K.V) (d : L.V) (A A' : γ.E → ℂ) (c : ℂ)
    (hA : ∀ f, A f ≠ 0 → γ.s f = a ∧ L.adj (γ.t f) d)
    (hA' : ∀ f, A' f ≠ 0 → γ.s f = a ∧ L.adj (γ.t f) d) :
    (∑ w, ∑ w', if K.adj a w ∧ K.adj a w' then
        ∑ ê, (if γ.s ê = w ∧ γ.t ê = d then ∑ f, A f * γ.W f ê else 0) *
          (if w = w' then c else 0) *
          conj (if γ.s ê = w' ∧ γ.t ê = d then ∑ f, A' f * γ.W f ê else 0) else 0) =
      ∑ f, A f * c * conj (A' f) := by
  have step1 : ∀ w, (∑ w', if K.adj a w ∧ K.adj a w' then
        ∑ ê, (if γ.s ê = w ∧ γ.t ê = d then ∑ f, A f * γ.W f ê else 0) *
          (if w = w' then c else 0) *
          conj (if γ.s ê = w' ∧ γ.t ê = d then ∑ f, A' f * γ.W f ê else 0) else 0) =
      ∑ ê, if K.adj a w then (if γ.s ê = w ∧ γ.t ê = d then
        (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0) else 0 := by
    intro w
    rw [Finset.sum_eq_single w]
    · by_cases hw : K.adj a w
      · rw [if_pos ⟨hw, hw⟩]
        refine Finset.sum_congr rfl fun ê _ => ?_
        rw [if_pos hw, if_pos rfl]
        by_cases hc : γ.s ê = w ∧ γ.t ê = d
        · simp only [if_pos hc]
        · simp only [if_neg hc, zero_mul]
      · rw [if_neg fun hh => hw hh.1]
        exact (Finset.sum_eq_zero fun ê _ => if_neg hw).symm
    · intro w' _ hw'
      by_cases hc : K.adj a w ∧ K.adj a w'
      · rw [if_pos hc]
        exact Finset.sum_eq_zero fun ê _ => by rw [if_neg (Ne.symm hw'), mul_zero, zero_mul]
      · rw [if_neg hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have step2 : ∀ ê, (∑ w, if K.adj a w then (if γ.s ê = w ∧ γ.t ê = d then
        (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0) else 0) =
      if γ.t ê = d then (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0 := by
    intro ê
    rw [Finset.sum_eq_single (γ.s ê)]
    · by_cases hadj : K.adj a (γ.s ê)
      · rw [if_pos hadj]
        by_cases ht : γ.t ê = d
        · rw [if_pos ⟨rfl, ht⟩, if_pos ht]
        · rw [if_neg fun hh => ht hh.2, if_neg ht]
      · rw [if_neg hadj]
        have h0 : ∑ f, A f * γ.W f ê = 0 := Finset.sum_eq_zero fun f _ => by
          by_cases hf : A f = 0
          · rw [hf, zero_mul]
          · rw [γ.W_eq_zero f ê fun hh => hadj ((hA f hf).1 ▸ hh.1), mul_zero]
        rw [h0, zero_mul, zero_mul, ite_self]
    · intro w _ hw
      have hneg : ¬ (γ.s ê = w ∧ γ.t ê = d) := fun hh => hw hh.1.symm
      rw [if_neg hneg, ite_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have step3 : ∀ ê, (if γ.t ê = d then
        (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0) =
      ∑ f, ∑ f', A f * c * conj (A' f') *
        (if γ.t ê = d then γ.W f ê * conj (γ.W f' ê) else 0) := by
    intro ê
    by_cases ht : γ.t ê = d
    · simp only [if_pos ht]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f' _ => ?_
      rw [map_mul]
      ring
    · simp only [if_neg ht, mul_zero, Finset.sum_const_zero]
  have step4 : ∀ f f', A f * c * conj (A' f') *
        (∑ ê, if γ.t ê = d then γ.W f ê * conj (γ.W f' ê) else 0) =
      if f = f' then A f * c * conj (A' f) else 0 := by
    intro f f'
    by_cases hf : A f = 0
    · rw [hf, zero_mul, zero_mul, zero_mul, zero_mul, ite_self]
    by_cases hf' : A' f' = 0
    · rw [hf', map_zero, mul_zero, zero_mul]
      by_cases hff : f = f'
      · rw [if_pos hff, hff, hf', map_zero, mul_zero]
      · rw [if_neg hff]
    obtain ⟨hs, ht⟩ := hA f hf
    obtain ⟨hs', ht'⟩ := hA' f' hf'
    rw [γ.unitary_left f f' d (hs.trans hs'.symm) ht ht']
    by_cases hff : f = f'
    · rw [if_pos hff, if_pos hff, mul_one, hff]
    · rw [if_neg hff, if_neg hff, mul_zero]
  calc (∑ w, ∑ w', if K.adj a w ∧ K.adj a w' then
        ∑ ê, (if γ.s ê = w ∧ γ.t ê = d then ∑ f, A f * γ.W f ê else 0) *
          (if w = w' then c else 0) *
          conj (if γ.s ê = w' ∧ γ.t ê = d then ∑ f, A' f * γ.W f ê else 0) else 0)
      = ∑ w, ∑ ê, if K.adj a w then (if γ.s ê = w ∧ γ.t ê = d then
          (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0) else 0 :=
        Finset.sum_congr rfl fun w _ => step1 w
    _ = ∑ ê, if γ.t ê = d then (∑ f, A f * γ.W f ê) * c * conj (∑ f, A' f * γ.W f ê) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ê _ => step2 ê
    _ = ∑ ê, ∑ f, ∑ f', A f * c * conj (A' f') *
          (if γ.t ê = d then γ.W f ê * conj (γ.W f' ê) else 0) :=
        Finset.sum_congr rfl fun ê _ => step3 ê
    _ = ∑ f, ∑ f', A f * c * conj (A' f') *
          (∑ ê, if γ.t ê = d then γ.W f ê * conj (γ.W f' ê) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f' _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ f, ∑ f', if f = f' then A f * c * conj (A' f) else 0 :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => step4 f f'
    _ = ∑ f, A f * c * conj (A' f) :=
        Finset.sum_congr rfl fun f _ => by
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- One more cell: the transport commutes with the inclusions of the levels. -/
theorem transportMat_inclSucc (x : K.Level n) (e e' : γ.E) (η η' : L.Path (n + 1))
    (hd : η.last = η'.last) :
    γ.transportMat (n + 1) (K.inclSucc n x).1 (e, η) (e', η') =
      γ.transportMat n x.1 (e, η.init) (e', η'.init) := by
  rw [transportMat_apply, transportMat_apply]
  have key : ∀ ξ₀ ξ₀' : K.Path n,
      (∑ w, ∑ w', if K.adj ξ₀.last w ∧ K.adj ξ₀'.last w' then
        ∑ ê, (if γ.s ê = w ∧ γ.t ê = η.last then ∑ f, γ.amp ξ₀ η.init e f * γ.W f ê else 0) *
          (if w = w' then x.1 ξ₀ ξ₀' else 0) *
          conj (if γ.s ê = w' ∧ γ.t ê = η'.last then ∑ f, γ.amp ξ₀' η'.init e' f * γ.W f ê
            else 0) else 0) =
      ∑ f, γ.amp ξ₀ η.init e f * x.1 ξ₀ ξ₀' * conj (γ.amp ξ₀' η'.init e' f) := by
    intro ξ₀ ξ₀'
    by_cases hl : ξ₀.last = ξ₀'.last
    · rw [← hl, ← hd]
      refine γ.sum_last_cell ξ₀.last η.last _ _ _ (fun f hf => ?_) (fun f hf => ?_)
      · refine ⟨?_, ?_⟩
        · by_contra hs
          exact hf (γ.amp_eq_zero_of_s_ne hs _ _)
        · have ht : γ.t f = η.init.last := by
            by_contra ht
            exact hf (γ.amp_eq_zero_of_t_ne ht _ _)
          rw [ht]
          exact η.adj_init_last
      · refine ⟨?_, ?_⟩
        · by_contra hs
          exact hf (γ.amp_eq_zero_of_s_ne (fun h => hs (h.trans hl.symm)) _ _)
        · have ht : γ.t f = η'.init.last := by
            by_contra ht
            exact hf (γ.amp_eq_zero_of_t_ne ht _ _)
          rw [ht, hd]
          exact η'.adj_init_last
    · rw [x.2 ξ₀ ξ₀' hl]
      simp only [ite_self, mul_zero, zero_mul, Finset.sum_const_zero]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun ξ₀ _ => Finset.sum_congr rfl fun ξ₀' _ =>
    key ξ₀ ξ₀')
  exact StringGraph.Path.sum_sum_init_last fun ξ₀ w ξ₀' w' =>
    ∑ ê, (if γ.s ê = w ∧ γ.t ê = η.last then ∑ f, γ.amp ξ₀ η.init e f * γ.W f ê else 0) *
      (if w = w' then x.1 ξ₀ ξ₀' else 0) *
      conj (if γ.s ê = w' ∧ γ.t ê = η'.last then ∑ f, γ.amp ξ₀' η'.init e' f * γ.W f ê else 0)

/-! ### The blocks of the transport -/

/-- The blocks of the transport of a matrix on the paths of `K`: matrices on the paths of `L`,
indexed by two vertical edges. -/
def transport (x : Matrix (K.Path n) (K.Path n) ℂ) (e e' : γ.E) :
    Matrix (L.Path n) (L.Path n) ℂ :=
  Matrix.of fun η η' => γ.transportMat n x (e, η) (e', η')

/-- The entries of the transport of a matrix `x` on paths of `K`: the sum over paths and edges of an
amplitude, an entry of `x` and a conjugate amplitude. -/
theorem transport_apply (x : Matrix (K.Path n) (K.Path n) ℂ) (e e' : γ.E) (η η' : L.Path n) :
    γ.transport n x e e' η η' =
      ∑ ξ, ∑ ξ', ∑ ê, γ.amp ξ η e ê * x ξ ξ' * conj (γ.amp ξ' η' e' ê) :=
  γ.transportMat_apply n x (e, η) (e', η')

/-- The transport of a matrix on paths of length `n` lies in the `n`-th level for `L`. -/
theorem transport_mem (x : Matrix (K.Path n) (K.Path n) ℂ) (e e' : γ.E) :
    γ.transport n x e e' ∈ L.Level n :=
  StringGraph.mem_Level.mpr fun η η' h =>
    γ.transportMat_eq_zero_of_last_ne n x (q := (e, η)) (q' := (e', η')) h

/-- The sector on the `n`-th level. -/
noncomputable def sectorLevel : K.Level n →ₗ[ℂ] Matrix γ.E γ.E L.Alg where
  toFun x := Matrix.of fun e e' =>
    L.ofLevel n ⟨γ.transport n x.1 e e', γ.transport_mem n x.1 e e'⟩
  map_add' x y := by
    ext e e'
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, ← map_add]
    congr 1
    refine Subtype.ext (Matrix.ext fun η η' => ?_)
    change γ.transportMat n (x.1 + y.1) (e, η) (e', η') =
      γ.transportMat n x.1 (e, η) (e', η') + γ.transportMat n y.1 (e, η) (e', η')
    rw [transportMat_add, Matrix.add_apply]
  map_smul' c x := by
    ext e e'
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, RingHom.id_apply, ← map_smul]
    congr 1
    refine Subtype.ext (Matrix.ext fun η η' => ?_)
    change γ.transportMat n (c • x.1) (e, η) (e', η') = c • γ.transportMat n x.1 (e, η) (e', η')
    rw [transportMat_smul, Matrix.smul_apply]

/-- The entries of the sector map on the `n`-th level are the transported matrices, as elements of
the string algebra of `L`. -/
theorem sectorLevel_apply (x : K.Level n) (e e' : γ.E) :
    γ.sectorLevel n x e e' =
      L.ofLevel n ⟨γ.transport n x.1 e e', γ.transport_mem n x.1 e e'⟩ :=
  rfl

/-- The sector maps on the levels are compatible with the inclusion of a level in the next. -/
theorem sectorLevel_inclSucc (x : K.Level n) :
    γ.sectorLevel (n + 1) (K.inclSucc n x) = γ.sectorLevel n x := by
  ext e e'
  rw [sectorLevel_apply, sectorLevel_apply,
    ← L.ofLevel_inclSucc n ⟨γ.transport n x.1 e e', γ.transport_mem n x.1 e e'⟩]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  rw [StringGraph.inclSucc_apply]
  change γ.transportMat (n + 1) (K.inclSucc n x).1 (e, η) (e', η') =
    if η.last = η'.last then γ.transportMat n x.1 (e, η.init) (e', η'.init) else 0
  by_cases hd : η.last = η'.last
  · rw [if_pos hd, γ.transportMat_inclSucc n x e e' η η' hd]
  · rw [if_neg hd]
    exact γ.transportMat_eq_zero_of_last_ne (n + 1) _ (q := (e, η)) (q' := (e', η')) hd

/-- The sector map on a level is multiplicative. -/
theorem sectorLevel_mul (x y : K.Level n) :
    γ.sectorLevel n (x * y) = γ.sectorLevel n x * γ.sectorLevel n y := by
  ext e e''
  have h : (⟨γ.transport n (x * y).1 e e'', γ.transport_mem n (x * y).1 e e''⟩ : L.Level n) =
      ∑ e', (⟨γ.transport n x.1 e e', γ.transport_mem n x.1 e e'⟩ : L.Level n) *
        ⟨γ.transport n y.1 e' e'', γ.transport_mem n y.1 e' e''⟩ := by
    refine Subtype.ext (Matrix.ext fun η η'' => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    change γ.transportMat n (x.1 * y.1) (e, η) (e'', η'') =
      ∑ e', (γ.transport n x.1 e e' * γ.transport n y.1 e' e'') η η''
    rw [transportMat_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  rw [sectorLevel_apply, h, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun e' _ => map_mul _ _ _

/-! ### The sector -/

/-- The sector of a connection as a linear map. -/
noncomputable def sectorLin : K.Alg →ₗ[ℂ] Matrix γ.E γ.E L.Alg :=
  StarTower.liftLinear (A := fun n => K.Level n) (f := K.inclSucc) (fun n => γ.sectorLevel n)
    fun n x => γ.sectorLevel_inclSucc n x

/-- The sector of a connection: a non-unital homomorphism of the string algebra of `K` into the
matrices, indexed by the vertical edges, over the string algebra of `L`. -/
noncomputable def sector : K.Alg →ₙₐ[ℂ] Matrix γ.E γ.E L.Alg where
  toFun := γ.sectorLin
  map_smul' c x := map_smul γ.sectorLin c x
  map_zero' := map_zero γ.sectorLin
  map_add' := map_add γ.sectorLin
  map_mul' x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := K.exists_ofLevel₂ x y
    rw [← map_mul]
    exact γ.sectorLevel_mul n a b

variable {n}

/-- On an element of the `n`-th level, the entries of the sector are the transported matrices. -/
theorem sector_ofLevel (x : K.Level n) (e e' : γ.E) :
    γ.sector (K.ofLevel n x) e e' =
      L.ofLevel n ⟨γ.transport n x.1 e e', γ.transport_mem n x.1 e e'⟩ :=
  rfl

/-- The sector map commutes with adjoints. -/
theorem sector_star (x : K.Alg) : γ.sector (star x) = star (γ.sector x) := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  rw [← map_star]
  ext e e'
  rw [Matrix.star_apply, sector_ofLevel, sector_ofLevel, ← map_star]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change γ.transportMat n a.1ᴴ (e, η) (e', η') = star (γ.transportMat n a.1 (e', η') (e, η))
  rw [transportMat_conjTranspose, Matrix.conjTranspose_apply]

/-- The sector of the unit is the diagonal matrix of the vertex projections at the targets of the
edges. -/
theorem sector_one : γ.sector 1 = Matrix.diagonal fun e => L.vertexProj (γ.t e) := by
  rw [← map_one (K.ofLevel 0)]
  ext e e'
  rw [sector_ofLevel, Matrix.diagonal_apply, ← L.ofLevel_startProj 0, ← map_zero (L.ofLevel 0),
    ← apply_ite (L.ofLevel 0)]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change γ.transportMat 0 (1 : Matrix (K.Path 0) (K.Path 0) ℂ) (e, η) (e', η') =
    (if e = e' then L.startProj 0 (γ.t e) else 0).1 η η'
  rw [transportMat_one, startSupp, Matrix.diagonal_apply]
  by_cases he : e = e'
  · subst he
    rw [if_pos rfl, StringGraph.startProj_apply]
    by_cases hη : η = η'
    · subst hη
      rw [if_pos rfl]
      by_cases ht : γ.t e = η.1 0
      · rw [if_pos ht, if_pos ⟨rfl, ht.symm⟩]
      · rw [if_neg ht, if_neg fun hh => ht hh.2.symm]
    · rw [if_neg fun hh => hη (Prod.ext_iff.mp hh).2, if_neg fun hh => hη hh.1]
  · rw [if_neg he, if_neg fun hh => he (Prod.ext_iff.mp hh).1]
    rfl

/-- The sector of a vertex projection is the diagonal matrix supported on the edges whose source is
that vertex. -/
theorem sector_vertexProj (v : K.V) :
    γ.sector (K.vertexProj v) =
      Matrix.diagonal fun e => if γ.s e = v then L.vertexProj (γ.t e) else 0 := by
  rw [← K.ofLevel_startProj 0 v]
  ext e e'
  rw [sector_ofLevel, Matrix.diagonal_apply]
  have key : (⟨γ.transport 0 (K.startProj 0 v).1 e e', γ.transport_mem 0 _ e e'⟩ : L.Level 0) =
      if e = e' then (if γ.s e = v then L.startProj 0 (γ.t e) else 0) else 0 := by
    refine Subtype.ext (Matrix.ext fun η η' => ?_)
    refine (γ.transport_apply 0 _ e e' η η').trans ?_
    by_cases he : e = e'
    swap
    · rw [if_neg he]
      refine (Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
        Finset.sum_eq_zero fun ê _ => ?_).trans rfl
      rw [amp_zero, amp_zero]
      by_cases h1 : e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last
      · have h2 : ¬ (e' = ê ∧ γ.s e' = ξ'.last ∧ γ.t e' = η'.last) := fun hh =>
          he (h1.1.trans hh.1.symm)
        rw [if_neg h2, map_zero, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
    subst he
    rw [if_pos rfl]
    by_cases hv : γ.s e = v
    swap
    · rw [if_neg hv]
      refine (Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
        Finset.sum_eq_zero fun ê _ => ?_).trans rfl
      rw [amp_zero, StringGraph.startProj_apply]
      by_cases h1 : e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last
      · have h2 : ¬ (ξ = ξ' ∧ ξ.1 0 = v) := fun hh => hv (h1.2.1.trans hh.2)
        rw [if_neg h2, mul_zero, zero_mul]
      · rw [if_neg h1, zero_mul, zero_mul]
    rw [if_pos hv, StringGraph.startProj_apply]
    by_cases hη : η = η' ∧ η.1 0 = γ.t e
    · obtain ⟨rfl, hη0⟩ := hη
      rw [if_pos ⟨rfl, hη0⟩]
      have hst : K.start (γ.s e) := (γ.start_iff e).mpr (hη0 ▸ η.2.1)
      have hc : e = e ∧ γ.s e = (StringGraph.Path.ofVertex (γ.s e) hst).last ∧ γ.t e = η.last :=
        ⟨rfl, rfl, hη0.symm⟩
      have hc' : StringGraph.Path.ofVertex (γ.s e) hst = StringGraph.Path.ofVertex (γ.s e) hst ∧
          (StringGraph.Path.ofVertex (γ.s e) hst).1 0 = v := ⟨rfl, hv⟩
      rw [Finset.sum_eq_single (StringGraph.Path.ofVertex (γ.s e) hst)]
      · rw [Finset.sum_eq_single (StringGraph.Path.ofVertex (γ.s e) hst)]
        · rw [Finset.sum_eq_single e]
          · rw [amp_zero, if_pos hc, StringGraph.startProj_apply, if_pos hc', map_one, mul_one,
              mul_one]
          · intro ê _ hê
            rw [amp_zero, if_neg fun hh => hê hh.1.symm, zero_mul, zero_mul]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro ξ' _ hξ'
          refine Finset.sum_eq_zero fun ê _ => ?_
          rw [StringGraph.startProj_apply, if_neg fun hh => hξ' hh.1.symm, mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro ξ _ hξ
        refine Finset.sum_eq_zero fun ξ' _ => Finset.sum_eq_zero fun ê _ => ?_
        have h1 : ¬ (e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last) := fun hh =>
          hξ (StringGraph.Path.eq_of_last_eq hh.2.1.symm)
        rw [amp_zero, if_neg h1, zero_mul, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hη]
      refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
        Finset.sum_eq_zero fun ê _ => ?_
      rw [amp_zero, amp_zero]
      by_cases h1 : e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last
      · by_cases h2 : e = ê ∧ γ.s e = ξ'.last ∧ γ.t e = η'.last
        · exact absurd ⟨StringGraph.Path.eq_of_last_eq (h1.2.2.symm.trans h2.2.2),
            h1.2.2.symm⟩ hη
        · rw [if_neg h2, map_zero, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
  rw [key]
  by_cases he : e = e'
  · rw [if_pos he, if_pos he]
    by_cases hv : γ.s e = v
    · rw [if_pos hv, if_pos hv, L.ofLevel_startProj]
    · rw [if_neg hv, if_neg hv, map_zero]
  · rw [if_neg he, if_neg he, map_zero]

/-- The entries of the sector of an element of the `n`-th level lie in the `n`-th level. -/
theorem sector_mem_level {x : K.Alg} (hx : x ∈ K.level n) (e e' : γ.E) :
    γ.sector x e e' ∈ L.level n := by
  obtain ⟨y, rfl⟩ := hx
  exact L.ofLevel_mem_level n _

variable (n) in
/-- The transport scales the weighted trace by the dimension of the connection. -/
theorem sum_μ_mul_transportMat (x : Matrix (K.Path n) (K.Path n) ℂ) :
    ∑ q : γ.E × L.Path n, (L.μ q.2.last : ℂ) * γ.transportMat n x q q =
      (γ.dim : ℂ) * ∑ ξ, (K.μ ξ.last : ℂ) * x ξ ξ := by
  have h1 : ∀ q : γ.E × L.Path n, (L.μ q.2.last : ℂ) * γ.transportMat n x q q =
      ∑ ξ, ∑ ξ', ∑ ê, (L.μ (γ.t ê) : ℂ) * x ξ ξ' *
        (conj (γ.amp ξ' q.2 q.1 ê) * γ.amp ξ q.2 q.1 ê) := by
    intro q
    rw [transportMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ê _ => ?_
    by_cases ht : γ.t ê = q.2.last
    · rw [ht]
      ring
    · rw [γ.amp_eq_zero_of_t_ne ht ξ q.1]
      ring
  have h2 : ∀ ξ ξ' : K.Path n, (∑ q : γ.E × L.Path n, ∑ ê, (L.μ (γ.t ê) : ℂ) * x ξ ξ' *
        (conj (γ.amp ξ' q.2 q.1 ê) * γ.amp ξ q.2 q.1 ê)) =
      if ξ' = ξ then x ξ ξ * ∑ ê, (if γ.s ê = ξ.last then (L.μ (γ.t ê) : ℂ) else 0) else 0 := by
    intro ξ ξ'
    have h3 : ∀ ê, (∑ q : γ.E × L.Path n, (L.μ (γ.t ê) : ℂ) * x ξ ξ' *
          (conj (γ.amp ξ' q.2 q.1 ê) * γ.amp ξ q.2 q.1 ê)) =
        (L.μ (γ.t ê) : ℂ) * x ξ ξ' * (if ξ' = ξ ∧ ê = ê ∧ γ.s ê = ξ'.last then 1 else 0) := by
      intro ê
      rw [← Finset.mul_sum, Fintype.sum_prod_type, γ.sum_conj_amp_mul_amp ξ' ξ ê ê]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun ê _ => h3 ê]
    by_cases hξ : ξ' = ξ
    · subst hξ
      rw [if_pos rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ê _ => ?_
      by_cases hs : γ.s ê = ξ'.last
      · rw [if_pos ⟨rfl, rfl, hs⟩, if_pos hs]
        ring
      · rw [if_neg fun hh => hs hh.2.2, if_neg hs]
        ring
    · rw [if_neg hξ]
      exact Finset.sum_eq_zero fun ê _ => by rw [if_neg fun hh => hξ hh.1, mul_zero]
  have h4 : ∀ ξ : K.Path n, (∑ ê, if γ.s ê = ξ.last then (L.μ (γ.t ê) : ℂ) else 0) =
      ((γ.dim * K.μ ξ.last : ℝ) : ℂ) := by
    intro ξ
    rw [← γ.sum_μ_t ξ.last, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ê _ => ?_
    by_cases hs : γ.s ê = ξ.last
    · rw [if_pos hs, if_pos hs]
    · rw [if_neg hs, if_neg hs, Complex.ofReal_zero]
  calc ∑ q : γ.E × L.Path n, (L.μ q.2.last : ℂ) * γ.transportMat n x q q
      = ∑ q : γ.E × L.Path n, ∑ ξ, ∑ ξ', ∑ ê, (L.μ (γ.t ê) : ℂ) * x ξ ξ' *
          (conj (γ.amp ξ' q.2 q.1 ê) * γ.amp ξ q.2 q.1 ê) :=
        Finset.sum_congr rfl fun q _ => h1 q
    _ = ∑ ξ, ∑ ξ', ∑ q : γ.E × L.Path n, ∑ ê, (L.μ (γ.t ê) : ℂ) * x ξ ξ' *
          (conj (γ.amp ξ' q.2 q.1 ê) * γ.amp ξ q.2 q.1 ê) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
    _ = ∑ ξ, x ξ ξ * ((γ.dim * K.μ ξ.last : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun ξ _ => by
          rw [Finset.sum_congr rfl fun ξ' _ => h2 ξ ξ', Finset.sum_ite_eq',
            if_pos (Finset.mem_univ _), h4]
    _ = (γ.dim : ℂ) * ∑ ξ, (K.μ ξ.last : ℂ) * x ξ ξ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ => by
          push_cast
          ring

/-- The sector scales the trace by the dimension of the connection. -/
theorem sum_tr_sector (x : K.Alg) :
    ∑ e, L.tr (γ.sector x e e) = ((γ.dim * K.mass / L.mass : ℝ) : ℂ) * K.tr x := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  simp only [sector_ofLevel, StringGraph.tr_ofLevel]
  have h1 : ∑ e, ∑ η : L.Path n, (L.μ η.last : ℂ) * γ.transport n a.1 e e η η =
      (γ.dim : ℂ) * ∑ ξ, (K.μ ξ.last : ℂ) * a.1 ξ ξ := by
    rw [← γ.sum_μ_mul_transportMat n a.1, Fintype.sum_prod_type]
    rfl
  rw [← Finset.mul_sum, h1, γ.β_eq]
  by_cases hK : K.mass = 0
  · have h0 : ∑ ξ : K.Path n, (K.μ ξ.last : ℂ) * a.1 ξ ξ = 0 :=
      Finset.sum_eq_zero fun ξ _ => absurd hK (K.mass_pos_of_start ξ.2.1).ne'
    rw [h0, mul_zero, mul_zero, mul_zero, mul_zero]
  by_cases hL : L.mass = 0
  · rw [hL, mul_zero, div_zero, Complex.ofReal_zero, inv_zero, zero_mul, zero_mul]
  have hβ : (L.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.β_pos.ne'
  have hK' : (K.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK
  have hL' : (L.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  push_cast
  field_simp

/-- The sector of a connection of `K` to itself, as a sector of the string algebra. -/
noncomputable def toSect (γ : Connection K K) : Sect ℂ K.Alg where
  J := γ.E
  toFun := γ.sector

end Connection

end Subfactor
