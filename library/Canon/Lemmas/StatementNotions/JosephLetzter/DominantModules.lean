/-
Simple modules of the quantum group of the weight lattice with their extreme vectors.
-/
import Canon.Lemmas.FurtherTheory.RibbonCompletion.SlNSeparation
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.TypeOneGeneration

/-!
# Dominant modules with their extreme vectors

For a Cartan datum of finite type and `t` not a root of unity, every dominant weight `x` is the
highest weight of a simple module of type one of the quantum group of the weight lattice. Its
highest weight vector `v` generates the module under the `F_i`, and the linear form `φ` dual to `v`
is a lowest weight vector of the dual module, which it generates under the `E_i`
(`StatementNotions.exists_isExtremePair`).
-/

universe u

open QuantumGroup
open QuantumGroup.RootDatum (rootLattice)
open QuantumGroup.LatticeDatum (weightLattice)

noncomputable section

namespace StatementNotions

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {t : kˣ}

/-- A highest weight vector `v` of weight `x` that generates the module and a linear form `φ` with
`φ(v) = 1` that is a lowest weight vector of weight `-x` of the dual module and generates it. -/
structure IsExtremePair (χ : (I → ℤ) → (I → ℤ) → kˣ) {V : Type u} [AddCommGroup V] [Module k V]
    (π : Uq k t (weightLattice C) →ₐ[k] Module.End k V) (x : I → ℤ) (v : V)
    (φ : Module.Dual k V) : Prop where
  /-- `v` has weight `x`. -/
  mem_highest : v ∈ Uq.torusWeightSpace χ π x
  /-- The `E_i` kill `v`. -/
  E_apply : ∀ i, π (Uq.E k t _ i) v = 0
  /-- `v` generates the module. -/
  wordSpan_F : Uq.wordSpan π (Uq.F k t _) {v} = ⊤
  /-- `φ` has weight `-x`. -/
  mem_lowest : φ ∈ Uq.torusWeightSpace χ (Hopf.dualRep π) (-x)
  /-- The `F_i` kill `φ`. -/
  F_apply : ∀ i, Hopf.dualRep π (Uq.F k t _ i) φ = 0
  /-- `φ` generates the dual module. -/
  wordSpan_E : Uq.wordSpan (Hopf.dualRep π) (Uq.E k t _) {φ} = ⊤
  /-- `φ` is dual to `v`. -/
  apply_eq_one : φ v = 1

omit [Fintype I] [DecidableEq I] in
/-- The square of the antipode is conjugation by `K_{2ρ}`. -/
theorem antipode_antipode_eq (a : Uq k t (weightLattice C)) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k a) =
      Uq.K k t _ (fun _ => 2) * a * Uq.K k t _ (-fun _ => 2) :=
  Uq.antipode_antipode_eq_conj _ (fun i => by rw [LatticeDatum.weightLattice_pairing, mul_comm]) a

omit [Fintype I] [DecidableEq I] in
/-- The antipode is surjective. -/
theorem antipode_surjective :
    Function.Surjective (HopfAlgebra.antipode k : Uq k t (weightLattice C) →ₗ[k] _) := fun a =>
  ⟨HopfAlgebra.antipode k (Uq.K k t _ (-fun _ => 2) * a * Uq.K k t _ (fun _ => 2)), by
    rw [antipode_antipode_eq, mul_assoc, mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, mul_one,
      ← mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, one_mul]⟩

variable {χ : (I → ℤ) → (I → ℤ) → kˣ} (hχ : Uq.IsTorusForm t (weightLattice C) χ)
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → t ^ n ≠ 1)
include hχ hC hq

/-- Every dominant weight is the highest weight of a simple module of type one. -/
theorem exists_simple_of_dominant (x : I → ℕ) :
    ∃ (W : Hopf.FDRep k (Uq k t (weightLattice C))) (v : W.V), Uq.IsTypeOne χ W.ρ ∧
      (∀ p : Submodule k W.V, (∀ u, ∀ w ∈ p, W.ρ u w ∈ p) → p = ⊥ ∨ p = ⊤) ∧ v ≠ 0 ∧
      v ∈ Uq.torusWeightSpace χ W.ρ (fun i => (x i : ℤ)) ∧ ∀ i, W.ρ (Uq.E k t _ i) v = 0 := by
  obtain ⟨d, b, y, hb⟩ := Uq.exists_basis_weight_simpleModule (k := k) (q := t) hC hq x
  have := b.finiteDimensional_of_finite
  obtain ⟨π, hπ, hπK, hπι⟩ :=
    FurtherTheory.RibbonCompletion.exists_isTypeOne_extension hχ hq b y hb
  have hs : IsSimpleModule (Uq k t (rootLattice C)) (SimpleModule t (rootLattice C) _) :=
    isSimpleModule_simpleModule (wt := C.weight fun i => (x i : ℤ))
      (Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC))
  refine ⟨⟨_, π⟩, simpleVac t (rootLattice C) _, hπ, fun p hp => ?_, simpleVac_ne_zero _ _ _,
    Uq.mem_torusWeightSpace.mpr fun μ => ?_, fun i => ?_⟩
  · let N : Submodule (Uq k t (rootLattice C)) (SimpleModule t (rootLattice C) _) :=
      { p.toAddSubmonoid with smul_mem' := fun z v hv => hπι z v ▸ hp _ v hv }
    rcases eq_bot_or_eq_top N with h | h
    · exact Or.inl (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot _).mpr
        ((Submodule.mem_bot _).mp (h ▸ (show v ∈ N from hv))))
    · exact Or.inr (eq_top_iff.mpr fun v _ => (h.symm ▸ trivial : v ∈ N))
  · have hv (a : Fin d) (ha : y a ≠ fun i => (x i : ℤ)) :
        b.repr (simpleVac t (rootLattice C) (C.weight fun i => (x i : ℤ))) a = 0 :=
      UhB.repr_eq_zero_of_mem_weightSpace b (fun a => C.weight (y a)) hq hb
        (K_smul_simpleVac t (rootLattice C) _) fun h => ha (CartanDatum.weight_injective C h)
    conv_lhs => rw [← b.sum_repr (simpleVac t (rootLattice C) _)]
    conv_rhs => rw [← b.sum_repr (simpleVac t (rootLattice C) _)]
    simp only [map_sum, map_smul, hπK, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : y a = fun i => (x i : ℤ)
    · rw [ha, smul_comm]
    · rw [hv a ha, zero_smul, zero_smul, smul_zero]
  · have h := hπι (Uq.E k t _ i) (simpleVac t (rootLattice C) (C.weight fun i => (x i : ℤ)))
    rwa [Uq.mapLattice_E, E_smul_simpleVac] at h

/-- **Dominant modules.** Every dominant weight is the highest weight of a module of type one with
an extreme pair. -/
theorem exists_isExtremePair (x : I → ℕ) :
    ∃ (W : Hopf.FDRep k (Uq k t (weightLattice C))) (v : W.V) (φ : Module.Dual k W.V),
      Uq.IsTypeOne χ W.ρ ∧ IsExtremePair χ W.ρ (fun i => (x i : ℤ)) v φ := by
  obtain ⟨W, v, hW, hs, hv0, hv, hE⟩ := exists_simple_of_dominant hχ hC hq x
  have hF : Uq.wordSpan W.ρ (Uq.F k t _) {v} = ⊤ :=
    (hs _ (Uq.mapsTo_wordSpan_F (χ := χ) (by rintro _ rfl; exact ⟨_, hv, hE⟩))).resolve_left
      fun h => hv0 ((Submodule.mem_bot k).mp (h ▸ Uq.subset_wordSpan _ _ rfl))
  have := nontrivial_of_ne v 0 hv0
  obtain ⟨y, φ, -, hφ, hφ0, hFφ⟩ := Uq.exists_lowest hχ (hW.dual hχ) hC hq (p := ⊤)
    (fun _ _ _ => trivial) top_ne_bot
  have hK (μ : I → ℤ) (w : W.V) : φ (W.ρ (Uq.K k t _ (-μ)) w) = χ μ y * φ w := by
    have h := LinearMap.congr_fun (Uq.K_apply_of_mem hφ μ) w
    rwa [Hopf.dualRep_apply_apply, Uq.hopfAntipode_K] at h
  have hφF (i : I) (w : W.V) : φ (W.ρ (Uq.F k t _ i) w) = 0 := by
    have h := LinearMap.congr_fun (hFφ i) w
    rw [Hopf.dualRep_apply_apply, Uq.hopfAntipode_F, map_neg, map_mul, LinearMap.neg_apply, map_neg,
      LinearMap.zero_apply, neg_eq_zero, Module.End.mul_apply, ← neg_neg ((weightLattice C).root i),
      hK] at h
    exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)
  have hφv : φ v ≠ 0 := fun h => hφ0 <| LinearMap.ker_eq_top.mp <| eq_top_iff.mpr <| hF ▸
    Submodule.span_le.mpr (by
      rintro _ ⟨l, _, rfl, rfl⟩
      cases l with
      | nil => simpa using h
      | cons i l => simpa using hφF i _)
  have hy : y = -fun i => (x i : ℤ) := hχ.separating _ _ fun μ => Units.ext <|
    mul_right_cancel₀ hφv <| by
      rw [← hK, Uq.K_apply_of_mem hv, map_smul, hχ.neg_left, hχ.neg_right, smul_eq_mul]
  subst hy
  have hφ' := Submodule.smul_mem _ (φ v)⁻¹ hφ
  have hFφ' (i : I) : Hopf.dualRep W.ρ (Uq.F k t _ i) ((φ v)⁻¹ • φ) = 0 := by
    rw [map_smul, hFφ, smul_zero]
  refine ⟨W, v, (φ v)⁻¹ • φ, hW, hv, hE, hF, hφ', hFφ', ?_, inv_mul_cancel₀ hφv⟩
  have hst := Uq.mapsTo_wordSpan_E (χ := χ) (s := {(φ v)⁻¹ • φ})
    (by rintro _ rfl; exact ⟨_, hφ', hFφ'⟩)
  have hmem := Uq.subset_wordSpan (π := Hopf.dualRep W.ρ) (Uq.E k t _) {(φ v)⁻¹ • φ} rfl
  generalize Uq.wordSpan (Hopf.dualRep W.ρ) (Uq.E k t _) {(φ v)⁻¹ • φ} = P at hst hmem ⊢
  rcases hs P.dualCoannihilator fun u w hw => by
      obtain ⟨a, rfl⟩ := antipode_surjective u
      rw [Submodule.mem_dualCoannihilator] at hw ⊢
      exact fun ψ hψ => hw _ (hst a ψ hψ) with h | h
  · rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := P), h,
      Submodule.dualAnnihilator_bot]
  · have h1 := (Submodule.mem_dualCoannihilator _).mp (h.symm ▸ trivial : v ∈ P.dualCoannihilator)
      _ hmem
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφv] at h1
    exact absurd h1 one_ne_zero

end StatementNotions
