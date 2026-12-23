/-
A homogeneous basis of the finite-dimensional small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.LargeCyclic
import Canon.Lemmas.StatementNotions.SmallHopf.Monomials
import Canon.Lemmas.StatementNotions.SmallHopf.TriangularIdempotent

/-!
# A homogeneous basis of the small quantum group

Let `ℓ` be the order of `q`, let `N` be the number of positive roots and `n` the rank of the lattice
of weights.  The products of a monomial in the `F_i`, a monomial in the `E_i` and a weight
idempotent are a basis of the small quantum group, so its dimension is `ℓ ^ (2 * N + n)`.

* `StatementNotions.SmallHopf.exists_basis`: the basis, with the degrees.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

/-- A spanning family of a triangular algebra: the middle part acts by scalars on the products
`y b * p r`, and the elements `p r` have the sum `1`. -/
private theorem span_eq_top {k A ι κ ν : Type*} [Field k] [Ring A] [Algebra k A] [Fintype ν]
    {s t u : Set A} (h : ∀ P : A → Prop,
      (∀ a b, P a → P b → P (a + b)) → (∀ f ∈ Algebra.adjoin k s, ∀ h ∈ Algebra.adjoin k t,
        ∀ g ∈ Algebra.adjoin k u, P (f * h * g)) → ∀ a, P a) {x : ι → A} {y : κ → A} {p : ν → A}
    (hs : Subalgebra.toSubmodule (Algebra.adjoin k s) ≤ Submodule.span k (Set.range x))
    (hu : Subalgebra.toSubmodule (Algebra.adjoin k u) ≤ Submodule.span k (Set.range y))
    (ht : ∀ b r, ∀ h ∈ t, ∃ c : k, h * (y b * p r) = c • (y b * p r)) (hp : ∑ r, p r = 1) :
    Submodule.span k (Set.range fun i : ι × κ × ν ↦ x i.1 * (y i.2.1 * p i.2.2)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 (h _ (fun _ _ ↦ add_mem) fun f hf h hh g hg ↦ ?_)
  replace hf := hs hf
  replace hg := hu hg
  rw [← mul_one (f * h * g), ← hp, Finset.mul_sum]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [mul_assoc, mul_assoc]
  induction hg using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨c, hc⟩ := exists_mul_eq_smul (ht b r) hh
    rw [hc, mul_smul_comm]
    refine Submodule.smul_mem _ c ?_
    induction hf using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨a, rfl⟩ := ha
      exact Submodule.subset_span ⟨(a, b, r), rfl⟩
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [add_mul, mul_add, mul_add]; exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    exact Submodule.smul_mem _ c h

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The weights modulo the order of `q`. -/
private theorem exists_class (hq : 0 < orderOf q) :
    ∃ x : (Fin (Module.finrank ℤ Λ) → Fin (orderOf q)) → Λ, ∀ y, ∃! r, ∀ μ : Λ →+ ℤ,
      q ^ μ y = q ^ μ (x r) := by
  let b := Module.finBasis ℤ Λ
  let x (r : Fin (Module.finrank ℤ Λ) → Fin (orderOf q)) : Λ := ∑ j, (r j : ℤ) • b j
  have hx (r) (j) : b.repr (x r) j = r j := by
    simp [x, map_sum, Finsupp.single_apply]
  have hℓ : (orderOf q : ℤ) ≠ 0 := by omega
  have h0 (y : Λ) (j) : 0 ≤ b.repr y j % orderOf q := Int.emod_nonneg _ hℓ
  refine ⟨x, fun y ↦ ⟨fun j ↦ ⟨(b.repr y j % orderOf q).toNat, ?_⟩, fun μ ↦ ?_, fun r hr ↦ ?_⟩⟩
  · have := Int.emod_lt_of_pos (b.repr y j) (Int.natCast_pos.2 hq)
    have := h0 y j
    omega
  · rw [zpow_eq_zpow_iff_modEq]
    nth_rw 1 [← b.sum_repr y]
    simp only [x, Int.toNat_of_nonneg (h0 y _), map_sum, map_zsmul, smul_eq_mul]
    exact Int.ModEq.sum fun j _ ↦ (Int.mod_modEq _ _).symm.mul_right _
  · funext j
    have h : b.repr y j ≡ b.repr (x r) j [ZMOD orderOf q] :=
      zpow_eq_zpow_iff_modEq.1 (hr (b.coord j).toAddMonoidHom)
    rw [hx, Int.ModEq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (r j).2)] at h
    exact Fin.ext ((Int.toNat_natCast _).symm.trans (congrArg Int.toNat h.symm))

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- The weight idempotents of the weights modulo the order of `q`. -/
private theorem exists_idempotents :
    ∃ (z : (Fin (Module.finrank ℤ Λ) → Fin (orderOf q)) → Λ)
      (p : (Fin (Module.finrank ℤ Λ) → Fin (orderOf q)) → SmallHopf G q),
      (∀ y, ∃ r, ∀ μ : Λ →+ ℤ, q ^ μ y = q ^ μ (z r)) ∧
      ∀ r (V : FreeLusztigRep G ℂ q) (y : Λ), ∀ v ∈ V.obj.weight y,
        (∀ μ : Λ →+ ℤ, q ^ μ y = q ^ μ (z r)) →
          rep V (p r) v = v ∧ ∀ s, s ≠ r → rep V (p s) v = 0 := by
  obtain ⟨z, hz⟩ := exists_class (Λ := Λ) (q := q) (Nat.zero_lt_one.trans hq.1.one_lt)
  choose p hp using fun r ↦ exists_weightIdempotent (G := G) (q := q) (z r)
  exact ⟨z, p, fun y ↦ (hz y).exists, fun r V y v hv hr ↦ ⟨(hp r V y v hv).1 hr, fun s hs ↦
    (hp s V y v hv).2 (not_forall.1 fun h ↦ hs ((hz y).unique h hr))⟩⟩

/-- A bound for the dimension of the small quantum group. -/
private theorem le_finrank {w : List I} (hw : G.cartan.IsLongestWord w) :
    orderOf q ^ (2 * w.length) * orderOf q ^ Module.finrank ℤ Λ ≤
      Module.finrank ℂ (SmallHopf G q) := by
  obtain ⟨z, p, -, hp⟩ := exists_idempotents (G := G) (q := q)
  choose T x t hx ht hT using fun r ↦ exists_large (q := q) hw (z r)
  have : ∀ r, Module.Finite ℂ (T r).obj.V := fun r ↦ (T r).property.1
  let f : SmallHopf G q →ₗ[ℂ] (∀ r, cyclic (T r) (t r)) :=
    LinearMap.pi fun r ↦ ((LinearMap.applyₗ (t r)).comp (rep (T r)).toLinearMap).rangeRestrict
  have hf : Function.Surjective f := fun u ↦ by
    choose g hg using fun r ↦ (u r).2
    refine ⟨∑ r, g r * p r, funext fun s ↦ Subtype.ext ?_⟩
    change rep (T s) (∑ r, g r * p r) (t s) = u s
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single s, map_mul, Module.End.mul_apply,
      (hp s (T s) (x s) (t s) (ht s) (hx s)).1]
    · exact hg s
    · intro r _ hr
      rw [map_mul, Module.End.mul_apply, (hp s (T s) (x s) (t s) (ht s) (hx s)).2 r hr, map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ s) h
  have h1 := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_pi_fintype] at h1
  refine le_trans ?_ h1
  refine le_trans ?_ (Finset.sum_le_sum fun r _ ↦ hT r)
  simp [mul_comm]

/-- **A homogeneous basis** of the small quantum group. -/
theorem exists_basis {w : List I} (hw : G.cartan.IsLongestWord w) :
    ∃ B : Module.Basis ((Fin w.length → Fin (orderOf q)) × (Fin w.length → Fin (orderOf q)) ×
        (Fin (Module.finrank ℤ Λ) → Fin (orderOf q))) ℂ (SmallHopf G q),
      ∀ a b r (V : FreeLusztigRep G ℂ q) (z : Λ), ∀ v ∈ V.obj.weight z,
        rep V (B (a, b, r)) v ∈ V.obj.weight (z +
          Finsupp.linearCombination ℤ G.root (∑ r, (b r : ℕ) • G.cartan.wordRoot w r) -
          Finsupp.linearCombination ℤ G.root (∑ r, (a r : ℕ) • G.cartan.wordRoot w r)) := by
  obtain ⟨x, y, hx, hy, hxF, hyE⟩ := exists_monomials (q := q) hw
  obtain ⟨z, p, hz, hp⟩ := exists_idempotents (G := G) (q := q)
  have hsum : ∑ r, p r = 1 := ext_weight fun V s v hv ↦ by
    obtain ⟨r, hr⟩ := hz s
    obtain ⟨h1, h2⟩ := hp r V s v hv hr
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single r (fun t _ ht ↦ h2 t ht)
      fun h ↦ absurd (Finset.mem_univ r) h, h1, map_one, Module.End.one_apply]
  have hK (b r) (μ : Λ →+ ℤ) : ∃ c : ℂ, K G q μ * (y b * p r) = c • (y b * p r) := by
    refine ⟨((q ^ μ (z r + Finsupp.linearCombination ℤ G.root
      (∑ r, (b r : ℕ) • G.cartan.wordRoot w r)) : ℂˣ) : ℂ), ext_weight fun V s v hv ↦ ?_⟩
    obtain ⟨r', hr'⟩ := hz s
    obtain ⟨h1, h2⟩ := hp r' V s v hv hr'
    rw [map_mul, map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    by_cases h : r = r'
    · rw [h, h1, rep_K_apply V μ (hy b V s v hv), map_add, map_add, zpow_add, zpow_add, hr']
    · rw [h2 r h, map_zero, map_zero, smul_zero]
  have he := span_eq_top (k := ℂ) (fun P ↦ triangular_induction (G := G) (q := q)) hxF hyE
    (by rintro b r _ ⟨μ, rfl⟩; exact hK b r μ) hsum
  have hcard : Fintype.card ((Fin w.length → Fin (orderOf q)) × (Fin w.length → Fin (orderOf q)) ×
      (Fin (Module.finrank ℤ Λ) → Fin (orderOf q))) = Module.finrank ℂ (SmallHopf G q) := by
    refine le_antisymm (le_trans ?_ (le_finrank (q := q) hw)) ?_
    · simp [two_mul, pow_add, mul_assoc]
    · rw [← finrank_top, ← he]
      exact finrank_range_le_card _
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ he.ge hcard, fun a b r V s v hv ↦ ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  change rep V (x a * (y b * p r)) v ∈ _
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  refine hx a V _ _ (hy b V _ _ ?_)
  obtain ⟨r', hr'⟩ := hz s
  obtain ⟨h1, h2⟩ := hp r' V s v hv hr'
  by_cases h : r = r'
  · rwa [h, h1]
  · rw [h2 r h]
    exact Submodule.zero_mem _

end StatementNotions.SmallHopf

end
