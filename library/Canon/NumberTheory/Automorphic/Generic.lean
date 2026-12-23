import Canon.Lemmas.ComplementaryLemmas.Hecke.LocalLevel
import Canon.NumberTheory.Automorphic.LocallySymmetric
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.Algebra.Lie.Rank
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.Frobenius
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.GroupTheory.Commutator.Basic

open Polynomial IsDedekindDomain NumberField Module

universe u v w

/-- A Whittaker datum for `G` over `Ω`: a maximal unipotent subgroup `N` (the unipotent radical of
a Borel subgroup), its simple root subgroups `U_α ≤ N`, which lie in the derived group `[G, G]`,
and a smooth character `ψ : N → Ωˣ` that is generic, i.e. nontrivial on every `U_α`.
The structure does not tie `N` and the `U_α` to a Borel pair of `G` (Mathlib has none for
`p`-adic reductive groups): that the datum is the Whittaker datum of a Borel pair of `G` is the
CALLER'S HYPOTHESIS. In particular `∃ W, ρ.IsGeneric W` is NOT genericity of `ρ`: the datum with
no simple roots, `N = 1` and `ψ = 1` makes every character generic, and is a Whittaker datum of a
Borel pair only when `G` is a torus. `WhittakerDatum.gl` is the standard datum of `GL_{n+1}`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, footnote 3, p. 4.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
structure WhittakerDatum (G : Type u) [Group G] [TopologicalSpace G] (Ω : Type v) [Field Ω] where
  /-- The maximal unipotent subgroup `N`. -/
  N : Subgroup G
  /-- The character `ψ : N → Ωˣ`. -/
  ψ : N →* Ωˣ
  /-- The simple roots. -/
  ι : Type
  /-- The root subgroup `U_α` of a simple root `α`. -/
  rootSubgroup : ι → Subgroup G
  /-- `U_α ≤ N`. -/
  rootSubgroup_le : ∀ α, rootSubgroup α ≤ N
  /-- `U_α ≤ [G, G]` (for reductive `G`: `t u_α(x) t⁻¹ u_α(x)⁻¹ = u_α((α(t) − 1)x)`). -/
  rootSubgroup_le_commutator : ∀ α, rootSubgroup α ≤ commutator G
  /-- Genericity: `ψ` is nontrivial on every simple root subgroup. -/
  nondegenerate : ∀ α, ∃ u : N, (u : G) ∈ rootSubgroup α ∧ ψ u ≠ 1
  /-- Smoothness: `ψ` is trivial on `N ∩ K` for an open subgroup `K`. -/
  smooth : ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ u : N, (u : G) ∈ K → ψ u = 1

/-- `ρ` is generic with respect to the Whittaker datum `(N, ψ)`: it has a Whittaker model, an
injective linear map `Φ : V → (G → Ω)` into the functions with `W(ug) = ψ(u) W(g)`, intertwining
`ρ` with right translation `(g · W)(x) = W(xg)`. For `ρ` irreducible this is `Hom_N(ρ, ψ) ≠ 0`.
Taken literally, so the zero representation is generic for every datum (the source's `ρ` is
irreducible, hence nonzero); genericity of `ρ` means `ρ.IsGeneric W` for the Whittaker datum `W`
of a Borel pair of `G`, e.g. `WhittakerDatum.gl` for `GL_{n+1}`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, footnote 3, p. 4.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
def Representation.IsGeneric {G : Type u} [Group G] [TopologicalSpace G] {Ω : Type v} [Field Ω]
    {V : Type w} [AddCommGroup V] [Module Ω V] (W : WhittakerDatum G Ω)
    (ρ : Representation Ω G V) : Prop :=
  ∃ Φ : V →ₗ[Ω] G → Ω, Function.Injective Φ ∧ (∀ g v x, Φ (ρ g v) x = Φ v (x * g)) ∧
    ∀ (u : W.N) v x, Φ v (u * x) = (W.ψ u : Ω) * Φ v x

namespace Matrix.GeneralLinearGroup

open Matrix

/-- The upper unitriangular subgroup `N` of `GL_m(F)`: the subgroup of upper triangular
matrices whose diagonal entries are all `1`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
def upperUnitriangular (m : ℕ) (F : Type u) [Field F] : Subgroup (GL (Fin m) F) where
  carrier := {g | (g : Matrix (Fin m) (Fin m) F).BlockTriangular id ∧
    ∀ i, (g : Matrix (Fin m) (Fin m) F) i i = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨ha.1.mul hb.1, fun i => ?_⟩
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single i]
    · rw [ha.2 i, hb.2 i, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ha.1 h, zero_mul]
      · rw [hb.1 h, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
  one_mem' := ⟨blockTriangular_one, fun i => one_apply_eq i⟩
  inv_mem' {g} hg := by
    let _ := g.invertible
    have ht : ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).BlockTriangular id := by
      rw [coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular hg.1
    refine ⟨ht, fun i => ?_⟩
    have h : ((g⁻¹ * g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i i =
        (1 : Matrix (Fin m) (Fin m) F) i i := by rw [inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single i, hg.2 i, mul_one, one_apply_eq] at h
    · exact h
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ht h, zero_mul]
      · rw [hg.1 h, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, coe_units_inv, mul_eq_zero,
        IsEmpty.forall_iff]

/-- The simple root subgroup `t ↦ 1 + tE_{i,i+1}` of `GL_{n+1}(F)` (a transvection), `i < n`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
def rootHom {n : ℕ} {F : Type u} [Field F] (i : Fin n) :
    Multiplicative F →* GL (Fin (n + 1)) F where
  toFun t := ⟨transvection i.castSucc i.succ t.toAdd, transvection i.castSucc i.succ (-t.toAdd),
    by rw [transvection_mul_transvection_same _ _ (Fin.castSucc_lt_succ (i := i)).ne,
      add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ (Fin.castSucc_lt_succ (i := i)).ne,
      neg_add_cancel, transvection_zero]⟩
  map_one' := Units.ext (by simp only [toAdd_one, transvection_zero, Units.val_one])
  map_mul' s t := Units.ext (by
    simp only [toAdd_mul, Units.val_mul,
      transvection_mul_transvection_same _ _ (Fin.castSucc_lt_succ (i := i)).ne])

/-- The sum `Σ_{i<n} g_{i,i+1}` of the superdiagonal entries of `g ∈ GL_{n+1}(F)`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
def superdiagSum {n : ℕ} {F : Type u} [Field F] (g : GL (Fin (n + 1)) F) : F :=
  ∑ i : Fin n, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i.castSucc i.succ

/-- `1 + tE_{i,i+1}` is upper unitriangular. Serves `WhittakerDatum.glStandard` (`U_i ≤ N`).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
private theorem rootHom_mem_upperUnitriangular {n : ℕ} {F : Type u} [Field F] (i : Fin n)
    (t : Multiplicative F) : rootHom i t ∈ upperUnitriangular (n + 1) F := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hab' : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    simp only [rootHom, MonoidHom.coe_mk, OneHom.coe_mk, transvection, Matrix.add_apply]
    rw [one_apply_ne hab', single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact absurd (Fin.castSucc_lt_succ (i := i)) (not_lt.mpr hab.le)
  · simp only [rootHom, MonoidHom.coe_mk, OneHom.coe_mk, transvection, Matrix.add_apply,
      one_apply_eq]
    rw [single_apply_of_ne, add_zero]
    rintro ⟨rfl, h⟩
    exact (Fin.castSucc_lt_succ (i := i)).ne' h

/-- On upper unitriangular matrices the superdiagonal sum is additive: `(uv)_{i,i+1} =
u_{i,i+1} + v_{i,i+1}`. Serves `whittakerChar` (multiplicativity).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
private theorem superdiagSum_mul {n : ℕ} {F : Type u} [Field F] {u v : GL (Fin (n + 1)) F}
    (hu : u ∈ upperUnitriangular (n + 1) F) (hv : v ∈ upperUnitriangular (n + 1) F) :
    superdiagSum (u * v) = superdiagSum u + superdiagSum v := by
  rw [superdiagSum, superdiagSum, superdiagSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, mul_apply,
    Finset.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne, hu.2, hv.2, one_mul,
    mul_one, add_comm]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk.1 with h | h
    · exact mul_eq_zero_of_left (hu.1 h) _
    · have : i.succ < k := by
        rw [Fin.lt_def] at h ⊢
        have := hk.2
        rw [Ne, Fin.ext_iff] at this
        simp only [Fin.val_castSucc, Fin.val_succ] at h this ⊢
        omega
      exact mul_eq_zero_of_right _ (hv.1 this)
  · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
  · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]

/-- The superdiagonal sum of `1 + tE_{i,i+1}` is `t`. Serves `WhittakerDatum.glStandard`
(nondegeneracy of `ψ` on `U_i`).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
theorem superdiagSum_rootHom {n : ℕ} {F : Type u} [Field F] (i : Fin n) (t : Multiplicative F) :
    superdiagSum (rootHom i t) = t.toAdd := by
  have h1 : ∀ k : Fin n, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ = 0 :=
    fun k => one_apply_ne (Fin.castSucc_lt_succ (i := k)).ne
  simp only [superdiagSum, rootHom, MonoidHom.coe_mk, OneHom.coe_mk, transvection,
    Matrix.add_apply, h1, zero_add, single_apply]
  rw [Finset.sum_eq_single i]
  · simp only [and_self, ↓reduceIte]
  · intro k _ hk
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hk (Fin.castSucc_injective _ h).symm
  · simp only [Finset.mem_univ, not_true_eq_false, and_self, ↓reduceIte, toAdd_eq_zero,
      IsEmpty.forall_iff]

section Commutator

attribute [local instance] commutatorElement

/-- If `F` has an element `a ∉ {0, 1}`, the root subgroups of `GL_{n+1}(F)` lie in the derived
group: `[diag(a at i), 1 + bE_{i,i+1}] = 1 + (a − 1)bE_{i,i+1}`. Serves
`WhittakerDatum.glStandard` (`U_i ≤ [G, G]`).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
private theorem rootHom_mem_commutator {n : ℕ} {F : Type u} [Field F] (i : Fin n) {a : F}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (t : Multiplicative F) :
    rootHom i t ∈ commutator (GL (Fin (n + 1)) F) := by
  set d : Fin (n + 1) → F := Function.update 1 i.castSucc a
  set d' : Fin (n + 1) → F := Function.update 1 i.castSucc a⁻¹
  have hdd : ∀ k, d k * d' k = 1 := by
    intro k
    simp only [d, d', Function.update_apply, Pi.one_apply]
    split_ifs <;> simp only [ne_eq, ha0, not_false_eq_true, mul_inv_cancel₀, mul_one]
  let D : GL (Fin (n + 1)) F := ⟨diagonal d, diagonal d', by
    rw [diagonal_mul_diagonal]; simp only [hdd]; exact diagonal_one,
    by rw [diagonal_mul_diagonal]; simp only [mul_comm (d' _), hdd]; exact diagonal_one⟩
  set b : F := t.toAdd / (a - 1)
  have hconj : D * rootHom i (Multiplicative.ofAdd b) * D⁻¹ =
      rootHom i (Multiplicative.ofAdd (a * b)) := by
    apply Units.ext
    have hDinv : ((D⁻¹ : GL (Fin (n + 1)) F) : Matrix _ _ F) = diagonal d' := rfl
    rw [Units.val_mul, Units.val_mul, hDinv]
    ext x y
    simp only [D, diagonal_mul, mul_diagonal, rootHom, MonoidHom.coe_mk, OneHom.coe_mk,
      transvection, Matrix.add_apply, single_apply, one_apply, toAdd_ofAdd, d, d',
      Function.update_apply, Pi.one_apply]
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    rcases eq_or_ne x y with rfl | hxy
    · have h0 : ¬ (i.castSucc = x ∧ i.succ = x) := fun h => hne (h.1.trans h.2.symm)
      by_cases hx : x = i.castSucc <;>
        simp only [hx, h0, ↓reduceIte, hne.symm, and_false, add_zero, mul_one, ne_eq, ha0,
          not_false_eq_true, mul_inv_cancel₀]
    · by_cases h : i.castSucc = x ∧ i.succ = y
      · obtain ⟨rfl, rfl⟩ := h
        simp only [↓reduceIte, hne, and_self, zero_add, hne.symm, mul_one]
      · simp only [hxy, ↓reduceIte, h, add_zero, mul_zero, mul_ite, zero_mul, mul_one, ite_self]
  have hc : ⁅D, rootHom i (Multiplicative.ofAdd b)⁆ = rootHom i t := by
    rw [commutatorElement_def, hconj, ← map_inv, ← map_mul]
    congr 1
    apply Multiplicative.toAdd.injective
    have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, b]
    field_simp
    ring
  rw [← hc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Commutator

/-- For a smooth additive character `ψ₀` of a non-archimedean field `F` (trivial on a ball
`‖x‖ < r`), `u ↦ ψ₀(Σ u_{i,i+1})` is trivial on `N ∩ K` for an open subgroup `K` of `GL_{n+1}(F)`
(`K = {g | ‖g − 1‖, ‖g⁻¹ − 1‖ < min r 1}` entrywise). Serves `WhittakerDatum.gl` (smoothness).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
private theorem exists_isOpen_superdiagSum_eq_one {n : ℕ} {F : Type u} [NontriviallyNormedField F]
    [IsUltrametricDist F] {Ω : Type v} [Field Ω] (ψ₀ : AddChar F Ω)
    (hsm : ∃ r > 0, ∀ x : F, ‖x‖ < r → ψ₀ x = 1) :
    ∃ K : Subgroup (GL (Fin (n + 1)) F), IsOpen (K : Set (GL (Fin (n + 1)) F)) ∧
      ∀ g ∈ K, g ∈ upperUnitriangular (n + 1) F → ψ₀ (superdiagSum g) = 1 := by
  obtain ⟨r, hr, hψ⟩ := hsm
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  set U := {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F | ∀ a b, ‖(A - 1) a b‖ < r'}
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_lt ((continuous_id.sub continuous_const).matrix_elem a b).norm continuous_const
  have hadd : ∀ x y : F, ‖x‖ < r' → ‖y‖ < r' → ‖x + y‖ < r' := fun x y hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  have hmul : ∀ x y : F, ‖x‖ < r' → ‖y‖ < r' → ‖x * y‖ < r' := fun x y hx hy => by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 :=
          mul_le_mul_of_nonneg_left (hy.le.trans (min_le_right _ _)) (norm_nonneg _)
      _ < r' := by rw [mul_one]; exact hx
  have hsum : ∀ {ι : Type} [Fintype ι] (f : ι → F), (∀ k, ‖f k‖ < r') → ‖∑ k, f k‖ < r' := by
    intro ι _ f hf
    rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty, norm_zero]; exact hr'
    · obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h f
      exact hk.trans_lt (hf k)
  have hUmul : ∀ A ∈ U, ∀ B ∈ U, A * B ∈ U := by
    intro A hA B hB a b
    have key : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
    rw [key, Matrix.add_apply, Matrix.add_apply, mul_apply]
    exact hadd _ _ (hadd _ _ (hsum _ fun k => hmul _ _ (hA a k) (hB k b)) (hA a b)) (hB a b)
  have hU1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ U := fun a b => by
    rw [sub_self, Matrix.zero_apply, norm_zero]; exact hr'
  let K : Subgroup (GL (Fin (n + 1)) F) :=
    { carrier := {g | (g : Matrix _ _ F) ∈ U ∧ ((g⁻¹ : GL (Fin (n + 1)) F) : Matrix _ _ F) ∈ U}
      mul_mem' := fun {g h} hg hh => ⟨by rw [Units.val_mul]; exact hUmul _ hg.1 _ hh.1,
        by rw [_root_.mul_inv_rev, Units.val_mul]; exact hUmul _ hh.2 _ hg.2⟩
      one_mem' := ⟨by rw [Units.val_one]; exact hU1, by rw [inv_one, Units.val_one]; exact hU1⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  refine ⟨K, (hUo.preimage Units.continuous_val).inter (hUo.preimage Units.continuous_coe_inv),
    fun g hg _ => hψ _ ((hsum _ fun k => ?_).trans_le (min_le_left _ _))⟩
  have h := hg.1 k.castSucc k.succ
  rwa [Matrix.sub_apply, one_apply_ne (Fin.castSucc_lt_succ (i := k)).ne, sub_zero] at h

/-- The standard character `ψ(u) = ψ₀(Σ u_{i,i+1})` of the upper unitriangular group.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
def whittakerChar {n : ℕ} {F : Type u} [Field F] {Ω : Type v} [Field Ω] (ψ₀ : AddChar F Ω) :
    upperUnitriangular (n + 1) F →* Ωˣ where
  toFun u := ⟨ψ₀ (superdiagSum (u : GL (Fin (n + 1)) F)),
    ψ₀ (-superdiagSum (u : GL (Fin (n + 1)) F)),
    by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩
  map_one' := Units.ext (by
    have h1 : ∀ k : Fin n, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) k.castSucc k.succ = 0 :=
      fun k => one_apply_ne (Fin.castSucc_lt_succ (i := k)).ne
    simp only [superdiagSum, OneMemClass.coe_one, Units.val_one, h1, Finset.sum_const_zero,
      AddChar.map_zero_eq_one])
  map_mul' u v := Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [superdiagSum_mul u.2 v.2, AddChar.map_add_eq_mul])

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup in
/-- The standard Whittaker datum of `GL_{n+1}(F)` over a topological field `F`: `N` the upper
unitriangular matrices, the simple root subgroups `U_i = {1 + tE_{i,i+1}}` (`i < n`) and
`ψ(u) = ψ₀(Σ u_{i,i+1})` for a nontrivial additive character `ψ₀`; `F` has an element `∉ {0, 1}`
(so `U_i ≤ [G, G]`), and `ψ` is trivial on `N ∩ K` for an open subgroup `K` (smoothness, derived
from that of `ψ₀` in `WhittakerDatum.gl`). This is the Whittaker datum of the Borel pair
(upper triangular, diagonal) of `GL_{n+1}`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
noncomputable def WhittakerDatum.glStandard (F : Type u) [Field F] [TopologicalSpace F] (n : ℕ)
    {Ω : Type v} [Field Ω] (ψ₀ : AddChar F Ω) (hψ₀ : ψ₀ ≠ 1) (ha : ∃ a : F, a ≠ 0 ∧ a ≠ 1)
    (hsmooth : ∃ K : Subgroup (GL (Fin (n + 1)) F), IsOpen (K : Set (GL (Fin (n + 1)) F)) ∧
      ∀ g ∈ K, g ∈ upperUnitriangular (n + 1) F → ψ₀ (superdiagSum g) = 1) :
    WhittakerDatum (GL (Fin (n + 1)) F) Ω where
  N := upperUnitriangular (n + 1) F
  ψ := whittakerChar ψ₀
  ι := Fin n
  rootSubgroup i := (rootHom i).range
  rootSubgroup_le i := by
    rintro _ ⟨t, rfl⟩
    exact rootHom_mem_upperUnitriangular i t
  rootSubgroup_le_commutator i := by
    obtain ⟨a, ha0, ha1⟩ := ha
    rintro _ ⟨t, rfl⟩
    exact rootHom_mem_commutator i ha0 ha1 t
  nondegenerate i := by
    obtain ⟨x, hx⟩ : ∃ x, ψ₀ x ≠ 1 := by
      by_contra h
      exact hψ₀ (DFunLike.ext _ _ fun y => by
        rw [AddChar.one_apply]
        exact not_not.mp fun hy => h ⟨y, hy⟩)
    refine ⟨⟨rootHom i (Multiplicative.ofAdd x), rootHom_mem_upperUnitriangular i _⟩, ⟨_, rfl⟩,
      fun h => hx ?_⟩
    have h' := congrArg Units.val h
    simpa only [whittakerChar, MonoidHom.coe_mk, OneHom.coe_mk, superdiagSum_rootHom, toAdd_ofAdd,
      Units.val_one] using h'
  smooth := by
    obtain ⟨K, hK, h⟩ := hsmooth
    exact ⟨K, hK, fun u hu => Units.ext (by
      simp only [whittakerChar, MonoidHom.coe_mk, OneHom.coe_mk, h u hu u.2, Units.val_one])⟩

/-- The standard Whittaker datum of `GL_{n+1}(F)`, `F` a non-archimedean (nontrivially normed,
ultrametric) field such as a finite extension of `ℚ_p`, for a nontrivial smooth additive
character `ψ₀ : F → Ω` (trivial on a ball `‖x‖ < r`): `N` upper unitriangular,
`U_i = {1 + tE_{i,i+1}}`, `ψ(u) = ψ₀(Σ u_{i,i+1})`. With this datum `Representation.IsGeneric` is
the source's genericity for `GL_{n+1}(F)`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, footnote 3, p. 4.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 664,
prose.
Catalogue: nt-def-generic-representation. -/
noncomputable def WhittakerDatum.gl (F : Type u) [NontriviallyNormedField F] [IsUltrametricDist F]
    (n : ℕ) {Ω : Type v} [Field Ω] (ψ₀ : AddChar F Ω) (hψ₀ : ψ₀ ≠ 1)
    (hsmooth : ∃ r > 0, ∀ x : F, ‖x‖ < r → ψ₀ x = 1) : WhittakerDatum (GL (Fin (n + 1)) F) Ω :=
  WhittakerDatum.glStandard F n ψ₀ hψ₀
    (by
      obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
      refine ⟨a, fun h => ?_, fun h => ?_⟩
      · rw [h, norm_zero] at ha
        linarith
      · rw [h, norm_one] at ha
        exact lt_irrefl _ ha)
    (Matrix.GeneralLinearGroup.exists_isOpen_superdiagSum_eq_one ψ₀ hsmooth)

namespace NumberField

/-- The Hecke polynomial of `GL_n` at a place of norm `q` with eigenvalues `T i` of `T_{v,i}`:
`X^n − T₁X^{n−1} + ⋯ + (−1)^i q^{i(i−1)/2} T_i X^{n−i} + ⋯ + (−1)^n q^{n(n−1)/2} T_n`.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, p. 2, prose.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
noncomputable def heckePolynomial {K : Type*} [CommRing K] (n q : ℕ) (T : ℕ → K) : K[X] :=
  X ^ n + ∑ i ∈ Finset.range n,
    C ((-1) ^ (i + 1) * (q : K) ^ (i + 1).choose 2 * T (i + 1)) * X ^ (n - (i + 1))

/-- `GL_n(F_v)` has a Hecke algebra with respect to `GL_n(𝒪_v)`, a compact open subgroup. Serves
`ComplementaryLemmas.HeckeEigensystem`. -/
instance _root_.ComplementaryLemmas.isHeckeTriple_glIntegral {F : Type} [Field F] [NumberField F] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) : IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (v.adicCompletion F)))
      (glIntegral F n v) (glIntegral F n v) :=
  ComplementaryLemmas.Hecke.isHeckeTriple_glIntegral n v

/-- A system `m` of Hecke eigenvalues of `GL_n` over `F` at the places `v ∈ P`, with values in `k`:
an action of the Hecke algebra `T_v` of `GL_n(𝒪_v) ⊆ GL_n(F_v)` on the line `k`, for each `v ∈ P`.
This is the same as a homomorphism `T → k`, where `T` is the tensor product of the `T_v`. If `k` is
the field `𝔽̄_ℓ`, it is the same as a maximal ideal `m ⊂ T` with an embedding `T/m ↪ 𝔽̄_ℓ`. -/
def _root_.ComplementaryLemmas.HeckeEigensystem (F : Type) [Field F] [NumberField F] (n : ℕ)
    (P : Set (HeightOneSpectrum (𝓞 F))) (k : Type*) [CommRing k] : Type _ :=
  ∀ v : P, HeckeAction (glIntegral F n v.1) k k

/-- The matrix `diag(ϖ, …, ϖ, 1, …, 1)` of size `n` with `i` entries `ϖ`. -/
def _root_.ComplementaryLemmas.heckeDiagonal {R : Type*} [CommRing R] (n i : ℕ) (ϖ : Rˣ) :
    GL (Fin n) R where
  val := .diagonal fun j => if j.1 < i then ϖ.1 else 1
  inv := .diagonal fun j => if j.1 < i then ϖ⁻¹.1 else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun j => by split_ifs <;> simp)
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun j => by split_ifs <;> simp)

/-- The eigenvalue of the Hecke operator `T_{i,v}`, the double coset of `diag(ϖ, …, ϖ, 1, …, 1)` with
`i` entries `ϖ`, in the system `m`. Here `ϖ` is a uniformiser at `v`. -/
noncomputable def _root_.ComplementaryLemmas.HeckeEigensystem.eigenvalue {F : Type} [Field F]
    [NumberField F] {n : ℕ} {P : Set (HeightOneSpectrum (𝓞 F))} {k : Type*} [CommRing k]
    (m : ComplementaryLemmas.HeckeEigensystem F n P k) (v : P) (ϖ : (v.1.adicCompletion F)ˣ) (i : ℕ) : k :=
  (m v).op (ComplementaryLemmas.heckeDiagonal n i ϖ) 1

/-- The Galois representation `ρ_m : G_F → GL_n(𝔽̄_ℓ)` attached to a system `m` of Hecke eigenvalues
of `GL_n` over `F` at the places of `P`. It is continuous, semisimple and unramified outside the
finite set `S`. At a place `v ∈ P` outside `S` an arithmetic Frobenius element has the characteristic
polynomial
`X^n − T_{1,v} X^{n−1} ± ⋯ + (−1)^i q_v^{i(i−1)/2} T_{i,v} X^{n−i} ± ⋯ + (−1)^n q_v^{n(n−1)/2} T_{n,v}`,
where `T_{i,v}` stands for its eigenvalue in `m`.

In the source `F` is a CM field that contains an imaginary quadratic field `K`. The places of `S` are
those above a finite set `S₀` of primes and above `ℓ`, and the places of `P` are those above the other
primes that split in `K`. Then `ρ_m` is unique up to conjugation.
See more: caraiani-scholze-generic-part p.90
See more: caraiani-scholze-generic-part p.2
Convention: a maximal ideal `m ⊂ T` with `T/m ↪ 𝔽̄_ℓ` is given as the action of the Hecke algebras `T_v` on `𝔽̄_ℓ`. The sets `P` and `S` are free. That `m` occurs in cohomology gives the existence of `ρ_m`, which is a theorem, and is no part of the definition.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
structure HeckeGaloisRep {F : Type} [Field F] [NumberField F] {n ℓ : ℕ} [Fact ℓ.Prime]
    {P : Set (HeightOneSpectrum (𝓞 F))}
    (m : ComplementaryLemmas.HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ)))
    (S : Finset (HeightOneSpectrum (𝓞 F))) where
  /-- The homomorphism `ρ_m`. -/
  toMonoidHom : Field.absoluteGaloisGroup F →* GL (Fin n) (AlgebraicClosure (ZMod ℓ))
  /-- Continuity for the discrete topology on `GL_n(𝔽̄_ℓ)`. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set (Field.absoluteGaloisGroup F))
  /-- `ρ_m` is semisimple: every subspace of `𝔽̄_ℓⁿ` that is stable under `G_F` has a complement
  that is stable too. -/
  isSemisimple : Representation.IsSemisimpleRepresentation
    ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := AlgebraicClosure (ZMod ℓ)))).comp
      ((Units.coeHom (Matrix (Fin n) (Fin n) (AlgebraicClosure (ZMod ℓ)))).comp toMonoidHom))
  /-- Unramified outside `S`: the inertia group of a prime `Q` above `v ∉ S` acts trivially. -/
  unramified : ∀ v ∉ S, ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.IsPrime → Q.LiesOver v.asIdeal →
    ∀ σ ∈ Q.inertia Gal(AlgebraicClosure F/F), toMonoidHom σ = 1
  /-- The characteristic polynomial of a Frobenius element at a prime `Q` above `v ∈ P`, `v ∉ S`. -/
  charpoly_frobenius : ∀ v : P, v.1 ∉ S → ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.IsPrime →
    Q.LiesOver v.1.asIdeal → ∀ σ : Gal(AlgebraicClosure F/F),
      (RingOfIntegers.mapAlgHom σ : 𝓞 (AlgebraicClosure F) →ₐ[𝓞 F] _).IsArithFrobAt Q →
        ∀ ϖ : (v.1.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
          (toMonoidHom σ).1.charpoly =
            heckePolynomial n (Nat.card (𝓞 F ⧸ v.1.asIdeal)) (m.eigenvalue v ϖ)

end NumberField

/-- A maximal compact subgroup `K_∞` of the topological group `G` (`G = G(ℝ)`): a compact
subgroup contained in no strictly larger compact subgroup.
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §1, unnumbered, p. 2.
Catalogue: nt-con-symmetric-domain. -/
structure MaximalCompactSubgroup (G : Type u) [Group G] [TopologicalSpace G]
    extends Subgroup G where
  /-- `K_∞` is compact. -/
  isCompact : IsCompact (toSubgroup : Set G)
  /-- `K_∞` is maximal among compact subgroups. -/
  maximal : ∀ K' : Subgroup G, IsCompact (K' : Set G) → toSubgroup ≤ K' → K' ≤ toSubgroup

/-- The symmetric space `X = G(ℝ)/K_∞` of left cosets, with the quotient topology and the left
action of `G(ℝ)` (Mathlib's `G ⧸ K`).
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §1, unnumbered, p. 2.
Catalogue: nt-con-symmetric-domain. -/
abbrev MaximalCompactSubgroup.SymmetricSpace {G : Type u} [Group G] [TopologicalSpace G]
    (K : MaximalCompactSubgroup G) : Type u :=
  G ⧸ K.toSubgroup

namespace LieSubalgebra

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- The defect `l₀ = rk G − rk K_∞` of the pair `𝔨 ⊆ 𝔤` of real Lie algebras of `K_∞ ⊆ G(ℝ)`,
with `rk` the rank of a Lie algebra (dimension of a Cartan subalgebra; Mathlib's
`LieAlgebra.rank`).
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §1, unnumbered, p. 2.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
noncomputable def defect (𝔨 : LieSubalgebra ℝ 𝔤) : ℤ :=
  (LieAlgebra.rank ℝ 𝔤 : ℤ) - LieAlgebra.rank ℝ 𝔨

/-- The middle degree `q₀ = (dim X − l₀)/2`, `dim X = dim 𝔤 − dim 𝔨` the dimension of
`X = G(ℝ)/K_∞`; a rational number (an integer when `K_∞` is maximal compact in reductive `G`).
See more: Caraiani–Scholze, On the generic part of the cohomology of compact unitary Shimura
varieties, §1, unnumbered, p. 2.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
noncomputable def middleDegree (𝔨 : LieSubalgebra ℝ 𝔤) : ℚ :=
  ((finrank ℝ 𝔤 : ℚ) - finrank ℝ 𝔨 - 𝔨.defect) / 2

end LieSubalgebra
