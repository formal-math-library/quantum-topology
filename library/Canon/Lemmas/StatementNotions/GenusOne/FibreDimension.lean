/-
The dimensions of the fibres of the family of flags through a point.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedClosure
import Canon.Lemmas.StatementNotions.GenusOne.RigidFlags
import Canon.Lemmas.StatementNotions.GenusOne.TwoFlagsPoints
import Canon.Lemmas.StatementNotions.GenusOne.TwoPoints

/-!
# The dimensions of the fibres of the family of flags

Lemmas only.  The general point of a split reductive group lies in a conjugate of the Borel
subgroup, and the coordinates of the highest line of this conjugate generate the functions on a
chart of the family of flags.  Let a point of the chart have the dimension `c` below and `c + e`
above.  Two general points of the fibre are two flags that one point keeps, and the number of its
parameters shows that `e = 0`, or that `2 e + 1` is at most the codimension of the point below.

## Main results

* `StatementNotions.GenusOne.exists_weightRep_of_comatrix`: a faithful representation with a weight
  basis that contains a given representation.
* `StatementNotions.GenusOne.ringKrullDim_le_or`: the dimensions.
-/

noncomputable section

open HopfAlgebra Module
open Multiplicative (ofAdd)
open scoped TensorProduct

universe u

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X]

omit [CharZero k] [Finite ι] in
/-- A relation between the characters costs one parameter. -/
theorem finrank_range_torusDerivative_lt {E : Type*} [Field E] [CharZero E] [Algebra k E]
    [Module.IsReflexive ℤ X] {t : Multiplicative X →* E} {γ δ : X} (hγ : γ ≠ δ)
    (h : t (ofAdd γ) = t (ofAdd δ)) :
    finrank E (LinearMap.range (torusDerivative (AddMonoidAlgebra.lift k E X t))) <
      finrank ℤ X := by
  have : Module.Free ℤ X := Module.free_of_finite_type_torsion_free'
  let s := AddMonoidAlgebra.lift k E X t
  let ev : (X →ₗ[ℤ] E) →ₗ[E] E :=
    { toFun := fun ν => ν (γ - δ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : LinearMap.range (torusDerivative s) ≤ LinearMap.ker ev := by
    rintro _ ⟨d, rfl⟩
    have hs : s (AddMonoidAlgebra.single γ 1) = s (AddMonoidAlgebra.single δ 1) := by
      simpa [s] using h
    have hs' : s (AddMonoidAlgebra.single (-γ) 1) = s (AddMonoidAlgebra.single (-δ) 1) :=
      mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (torus_point_neg s γ))
        ((torus_point_neg s γ).trans (hs ▸ (torus_point_neg s δ).symm))
    have h2 : torusDerivative s d γ = torusDerivative s d δ := by
      change s _ * d (s _) = s _ * d (s _)
      rw [hs, hs']
    exact (map_sub _ _ _).trans (sub_eq_zero.2 h2)
  have h3 : ev ≠ 0 := by
    let e := Module.finBasis ℤ X
    obtain ⟨i, hi⟩ : ∃ i, e.repr (γ - δ) i ≠ 0 := by
      by_contra! h0
      exact sub_ne_zero.2 hγ (e.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
    intro h0
    exact hi (Int.cast_injective (α := E) ((LinearMap.congr_fun h0
      ((Int.castAddHom E).toIntLinearMap ∘ₗ e.coord i)).trans Int.cast_zero.symm))
  have h4 := ((Module.finBasis ℤ X).constr E (M' := E)).finrank_eq
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  have : FiniteDimensional E (X →ₗ[ℤ] E) := ((Module.finBasis ℤ X).constr E).finiteDimensional
  rw [h4]
  exact (Submodule.finrank_mono h1).trans_lt
    (Submodule.finrank_lt fun h => h3 (LinearMap.ker_eq_top.1 h))

omit [CharZero k] [Module.Finite ℤ X] in
/-- **A faithful representation with a weight basis that contains a given representation.** -/
theorem exists_weightRep_of_comatrix [Algebra.FiniteType k H] {T : H →ₐc[k] AddMonoidAlgebra k X}
    {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
    (hχ : ∀ i j, T (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) :
    ∃ (n : ℕ) (V : WeightRep T n) (σ : Fin N → Fin n),
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ ∧
      Function.Injective σ ∧ (∀ i j, V.c (σ i) (σ j) = c i j) ∧ (∀ i, V.χ (σ i) = χ i) ∧
      ∀ i ∉ Set.range σ, ∀ j ∈ Set.range σ, V.c i j = 0 := by
  obtain ⟨m, -, V, hV⟩ := exists_weightRep (k := k) T
  let e : Fin m ⊕ Fin N ≃ Fin (m + N) := finSumFinEquiv
  let M : Matrix (Fin m ⊕ Fin N) (Fin m ⊕ Fin N) H := .fromBlocks (.of V.c) 0 0 (.of c)
  have hcomul : ∀ a b, Coalgebra.comul (R := k) (M a b) = ∑ l, M a l ⊗ₜ[k] M l b := by
    rintro (i | i) (j | j) <;> simp [M, Fintype.sum_sum_type, hc.1, V.isComatrix.1]
  have hcounit : ∀ a b, Coalgebra.counit (R := k) (M a b) = if a = b then 1 else 0 := by
    rintro (i | i) (j | j) <;> simp [M, hc.2, V.isComatrix.2]
  have hT : ∀ a b, T (M a b) =
      if a = b then AddMonoidAlgebra.single (Sum.elim V.χ χ a) 1 else 0 := by
    rintro (i | i) (j | j) <;> simp [M, hχ, V.torus_c]
  have hgen : Algebra.adjoin k (Set.range fun p : Fin (m + N) × Fin (m + N) =>
      M (e.symm p.1) (e.symm p.2)) = ⊤ := by
    refine top_le_iff.1 (hV.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e (.inl i), e (.inl j)), by simp [M]⟩
  refine ⟨m + N, ⟨fun a b => M (e.symm a) (e.symm b), fun a => Sum.elim V.χ χ (e.symm a),
    ⟨fun a b => (hcomul _ _).trans (e.symm.sum_comp fun l => M _ l ⊗ₜ[k] M l _).symm,
      fun a b => (hcounit _ _).trans (by simp)⟩,
    top_le_iff.1 (hgen.ge.trans (Algebra.adjoin_mono Set.subset_union_left)),
    fun a b => (hT _ _).trans (by simp)⟩, fun i => e (.inr i), hgen,
    e.injective.comp Sum.inr_injective, fun i j => by simp [M], fun i => by simp, ?_⟩
  rintro i hi _ ⟨j, rfl⟩
  obtain ⟨i | i, rfl⟩ := e.surjective i
  exacts [by simp [M], (hi ⟨i, rfl⟩).elim]

section Faithful

variable {D : CellDatum k H ι X Y} [D.P.IsReduced] (hD : Function.Surjective D.torus) {n : ℕ}
  (V : WeightRep D.torus n)
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) (b : D.P.Base)
  {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {i₀ : Fin n} {J : Set (Fin n)}
  (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
  (hi₀ : ∀ i ∈ J, i ≠ i₀ → V.exps r i < V.exps r i₀)

include hD hV hr hJ h₀ hi₀

/-- **The dimensions of the fibres** of the family of flagged points, on the chart `x i ≠ 0`. -/
theorem ringKrullDim_le_or [IsDomain H] [Algebra.FiniteType k H] {K : Type u} [Field K]
    [Algebra k K] [Algebra H K] [IsScalarTower k H K] {g y : HopfAlgebra.Points k H K}
    (hy : y ∈ D.borel b K) (hg : ∀ f, (g * y * g⁻¹).toAlgHom f = algebraMap H K f) {κ : Type*}
    [Finite κ] {σ : κ → Fin n} (hσ : ∀ j ∈ J, ∃ a, σ a = j) {x : κ → K} {s : K}
    (hx : ∀ a, x a = s * V.mat g (σ a) i₀) {i : κ} (hi : x i ≠ 0)
    (q : Ideal (Algebra.adjoin H (Set.range fun j => x j / x i))) [q.IsPrime] :
    ringKrullDim (_ ⧸ q) ≤ ringKrullDim (H ⧸ q.comap (algebraMap H _)) ∨
      2 * ringKrullDim (_ ⧸ q) + 1 ≤
        ringKrullDim H + ringKrullDim (H ⧸ q.comap (algebraMap H _)) := by
  let A := Algebra.adjoin H (Set.range fun j => x j / x i)
  have hs : s ≠ 0 := fun h => hi (by rw [hx, h, zero_mul])
  have hgi : V.mat g (σ i) i₀ ≠ 0 := fun h => hi (by rw [hx, h, mul_zero])
  have hxx (a : κ) : x a / x i = V.mat g (σ a) i₀ / V.mat g (σ i) i₀ := by
    rw [hx, hx, mul_div_mul_left _ _ hs]
  have hJ' {R : Type u} [CommRing R] [Algebra k R] (p : HopfAlgebra.Points k H R) {j : Fin n}
      (hj : j ∉ J) : V.mat p j i₀ = 0 := by
    rw [V.mat_apply, hJ j hj i₀ h₀, map_zero]
  let r' (a : κ) : A := ⟨x a / x i, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  let p := q.comap (algebraMap H A)
  have : p.IsPrime := inferInstanceAs (q.comap (algebraMap H A)).IsPrime
  let j : H ⧸ p →ₐ[k] A ⧸ q := Ideal.quotientMapₐ q (IsScalarTower.toAlgHom k H A) le_rfl
  have hj : Function.Injective j := Ideal.quotientMap_injective
  have : Algebra.FiniteType H A := .adjoin_of_finite (Set.finite_range _)
  have : Algebra.FiniteType k A := .trans ‹Algebra.FiniteType k H› this
  obtain ⟨E, _, _, _, φ, φ', hφ, hdim, hkill, hrigid⟩ := exists_two_points j hj
  let v (g' : HopfAlgebra.Points k H E) (a : κ) : E := V.mat g' (σ a) i₀
  -- the flags over the points of the chart
  have hclose (ψ : A ⧸ q →ₐ[k] E) : ∃ (x' g' : HopfAlgebra.Points k H E)
      (t' : Multiplicative X →* E), (∀ f, x'.toAlgHom f = ψ (j (Ideal.Quotient.mk p f))) ∧
      V.IsFlagged r (g'⁻¹ * x' * g') t' ∧ v g' i ≠ 0 ∧
      ∀ a, v g' a = ψ (Ideal.Quotient.mk q (r' a)) * v g' i := by
    have hv (l : Fin n) : V.mat g l i₀ / V.mat g (σ i) i₀ ∈ A.restrictScalars k := by
      by_cases hl : l ∈ J
      · obtain ⟨a, rfl⟩ := hσ l hl
        exact hxx a ▸ (r' a).2
      · rw [hJ' g hl, zero_div]
        exact zero_mem _
    obtain ⟨x', g', t', h1, h2, h3, h4, -⟩ := exists_isFlagged_of_algHom hD V hV b hr hJ h₀ hi₀ hy
      (A := A.restrictScalars k) (fun f => hg f ▸ A.algebraMap_mem f) hgi hv
      (ψ.comp (Ideal.Quotient.mkₐ k q))
    exact ⟨x', g', t', fun f => (h1 f).trans (congrArg (fun a => ψ (Ideal.Quotient.mk q a))
      (Subtype.ext (hg f))), h2, h3, fun a => (h4 _).trans (congrArg
        (fun b => ψ (Ideal.Quotient.mk q b) * v g' i) (Subtype.ext (hxx a).symm))⟩
  -- a derivation that kills the point and keeps the line kills the chart
  have hchart {ψ : A ⧸ q →ₐ[k] E} {x' g' : HopfAlgebra.Points k H E}
      (h1 : ∀ f, x'.toAlgHom f = ψ (j (Ideal.Quotient.mk p f))) (h3 : v g' i ≠ 0)
      (h4 : ∀ a, v g' a = ψ (Ideal.Quotient.mk q (r' a)) * v g' i) {d : Derivation k E E}
      (hd : ∀ f, d (x'.toAlgHom f) = 0)
      (hd' : ∀ a, v g' i * d (v g' a) = v g' a * d (v g' i)) (a : A ⧸ q) : d (ψ a) = 0 := by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨a, rfl⟩ := ha
      have h := hd' a
      rw [h4 a, d.leibniz, smul_eq_mul, smul_eq_mul] at h
      have h5 : v g' i * v g' i * d (ψ (Ideal.Quotient.mk q (r' a))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero h3 h3)
    | algebraMap f => exact h1 f ▸ hd f
    | add a b ha hb h h' =>
      change d (ψ (Ideal.Quotient.mk q (⟨a, ha⟩ + ⟨b, hb⟩))) = 0
      rw [map_add, map_add, map_add, h, h', add_zero]
    | mul a b ha hb h h' =>
      change d (ψ (Ideal.Quotient.mk q (⟨a, ha⟩ * ⟨b, hb⟩))) = 0
      rw [map_mul, map_mul, d.leibniz, h, h', smul_zero, smul_zero, add_zero]
  obtain ⟨x₁, g₁, t₁, h1, h2, h3, h4⟩ := hclose φ
  obtain ⟨x₂, g₂, t₂, h1', h2', h3', h4'⟩ := hclose φ'
  obtain rfl : x₁ = x₂ := Points.toAlgHom_injective (AlgHom.ext fun f => by
    rw [h1, h1', hφ])
  have hcount := finrank_derivation_add_finrank_le V hV hr hJ h₀ hi₀ h2 h2'
    fun d hd hd₁ hd₂ => hkill d (hchart h1 h3 h4 hd fun a => hd₁ _ _)
      (hchart h1' h3' h4' hd fun a => hd₂ _ _)
  -- a relation between the eigenvalues costs one parameter
  by_cases ht : ∀ l ∈ J, l ≠ i₀ → t₁ (ofAdd (V.χ l)) ≠ t₁ (ofAdd (V.χ i₀))
  · exact Or.inl (hrigid fun d hd a => hchart h1 h3 h4 (fun f => (h1 f).symm ▸ hd _)
      (fun a => mul_derivation_eq V hJ h₀ hi₀ h2 ht (fun f => (h1 f).symm ▸ hd _) _ _) a)
  · right
    push Not at ht
    obtain ⟨l, hl, hl₀, ht⟩ := ht
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
    have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
    have hrank := finrank_range_torusDerivative_lt (k := k) (t := t₁) (γ := V.χ l) (δ := V.χ i₀)
      (fun h => (hi₀ l hl hl₀).ne (by rw [WeightRep.exps, WeightRep.exps, h])) ht
    obtain ⟨c, hc⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := H ⧸ p)
    obtain ⟨e, he⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := A ⧸ q)
    rw [hc, he] at hdim
    change 2 * ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim H + ringKrullDim (H ⧸ p)
    rw [SurfaceRelations.ringKrullDim_eq_finrank_lieAlgebra k H, hc, he]
    norm_cast at hdim ⊢
    omega

end Faithful

end StatementNotions.GenusOne

end
