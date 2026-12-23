/-
Existence of the simple modules of the quantum group of `gl_N` in matrix form.
-/
import Canon.Lemmas.QuantumInvariant.GeneralLinear.Restriction

/-!
# Existence of the simple modules of `U_q(gl_N)`

For `q` not a root of unity and integers `l_1 ≥ … ≥ l_N` there is a simple module of `U_q(gl_N)` of
finite dimension with the highest weight `l`.

## Main results

* `QuantumInvariant.exists_isGlHighestWeightModule`.
-/

namespace QuantumInvariant

open QuantumGroup QuantumSchurWeyl Checks.GlRestriction

variable {K : Type*} [Field K] {q : Kˣ} {N : ℕ}

/-- The simple module of `U_q(gl_N)` of a dominant highest weight has finite dimension. -/
theorem finiteDimensional_simpleModule_glWeight (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {l : Fin N → ℤ}
    (hl : ∀ i, 0 ≤ diff l i) :
    FiniteDimensional K (SimpleModule q (glLattice N) (glWeight l)) := by
  set V := SimpleModule q (glLattice N) (glWeight l)
  have hC : (glCartan N).IsFiniteType := CartanDatum.isFiniteType_typeA _
  have hd : ∀ i, ((glCartan N).d i : ℤ) = 1 := fun i => by
    simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm]
  let τ : Uq K q (RootDatum.rootLattice (glCartan N)) →ₐ[K] Module.End K V :=
    (Algebra.lsmul K K V).comp (slHom q N)
  have hτ : ∀ a (x : V), a • RepModule.of τ x = RepModule.of τ (slHom q N a • x) := fun _ _ => rfl
  have hF : Submodule.span K (Set.range fun w : List (Fin (N - 1)) =>
      (w.map (Uq.F K q (glLattice N))).prod • simpleVac q (glLattice N) (glWeight l)) = ⊤ :=
    Uq.span_prod_F_eq_top (K_smul_simpleVac q (glLattice N) (glWeight l))
      (E_smul_simpleVac q (glLattice N) (glWeight l)) (span_simpleVac q (glLattice N) (glWeight l))
  have hsl : (glWeight l).comp
      (Finsupp.liftAddHom fun i => zmultiplesHom _ ((glLattice N).root i)) =
        (glCartan N).weight (diff l) := by
    ext i
    simp [glWeight_root, diff, CartanDatum.weight, hd]
  have : FiniteDimensional K (RepModule τ) := by
    refine Uq.finiteDimensional_of_nilF hC (fun m hm => hq m (Nat.pos_of_ne_zero hm)) hl
      (v := RepModule.of τ (simpleVac q (glLattice N) (glWeight l))) (fun μ => ?_) (fun i => ?_) ?_
      fun i => ?_
    · rw [hτ, slHom, Uq.mapLattice_K, K_smul_simpleVac, ← hsl]
      rfl
    · rw [hτ, slHom, Uq.mapLattice_E, E_smul_simpleVac, map_zero]
    · refine top_le_iff.1 fun x _ => ?_
      obtain ⟨y, rfl⟩ := (RepModule.of τ).surjective x
      have hy : y ∈ Submodule.span K (Set.range fun w : List (Fin (N - 1)) =>
          (w.map (Uq.F K q (glLattice N))).prod • simpleVac q (glLattice N) (glWeight l)) :=
        hF ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        refine Submodule.mem_span_singleton.2
          ⟨(w.map (Uq.F K q (RootDatum.rootLattice (glCartan N)))).prod, ?_⟩
        rw [hτ, map_list_prod, List.map_map]
        congr 4
        exact funext fun i => Uq.mapLattice_F ..
      | zero => simp
      | add y y' _ _ hy hy' =>
        rw [map_add]
        exact Submodule.add_mem _ (hy trivial) (hy' trivial)
      | smul c y _ hy =>
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ c (hy trivial)
    · refine top_le_iff.1 fun x _ => ?_
      have hnil : (RepModule.of τ).symm x ∈ Uq.nilF q (glLattice N) V i := by
        rw [nilF_simpleModule_eq_top fun i => ⟨(diff l i).toNat, by
          rw [glWeight_root, hd, one_mul, Int.toNat_of_nonneg (hl i)]
          rfl⟩]
        exact Submodule.mem_top
      obtain ⟨m, hm⟩ := hnil
      refine ⟨m, (hτ _ ((RepModule.of τ).symm x)).trans ?_⟩
      rw [map_pow, slHom, Uq.mapLattice_F, hm, map_zero]
  exact this

/-- **Existence of the simple modules of `U_q(gl_N)`** in matrix form. -/
theorem exists_isGlHighestWeightModule (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {l : Fin N → ℤ}
    (hl : ∀ i, 0 ≤ diff l i) :
    ∃ (d : ℕ) (ρ : Uq K q (glLattice N) →ₐ[K] Matrix (Fin d) (Fin d) K),
      IsGlHighestWeightModule q l (glModule ρ) := by
  set V := SimpleModule q (glLattice N) (glWeight l)
  have hfin : FiniteDimensional K V := finiteDimensional_simpleModule_glWeight hq hl
  have hsimple : IsSimpleModule (Uq K q (glLattice N)) V := isSimpleModule_simpleModule
    (Uq.serreDatum_wt_ne_one (fun m hm => hq m (Nat.pos_of_ne_zero hm)) (glLattice_separates N))
  let b := Module.finBasis K V
  let ρ : Uq K q (glLattice N) →ₐ[K] Matrix _ _ K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul K K V)
  have hρ : ∀ u x, (ρ u).mulVec (b.equivFun x) = b.equivFun (u • x) := fun u x =>
    LinearMap.toMatrix_mulVec_repr b b _ x
  have hvac : b.equivFun (simpleVac q (glLattice N) (glWeight l)) ≠ 0 := fun h0 =>
    simpleVac_ne_zero q (glLattice N) (glWeight l) ((map_eq_zero_iff _ b.equivFun.injective).1 h0)
  refine ⟨_, ρ, ⟨⟨_, 0, hvac⟩, fun W hW => ?_⟩, b.equivFun (simpleVac q (glLattice N) (glWeight l)),
    hvac, fun i => ?_, fun j => ?_⟩
  · let W' : Submodule (Uq K q (glLattice N)) V :=
      { (W.comap b.equivFun.toLinearMap).toAddSubmonoid with
        smul_mem' := fun a x hx => by
          have := hW a _ hx
          rwa [show (glModule ρ).ρ a (b.equivFun.toLinearMap x) = b.equivFun (a • x) from
            (columnRep_apply ρ a _).trans (hρ a x)] at this }
    have hW' : ∀ x, b.equivFun.symm x ∈ W' ↔ x ∈ W := fun x => by
      change b.equivFun (b.equivFun.symm x) ∈ W ↔ x ∈ W
      rw [LinearEquiv.apply_symm_apply]
    refine (eq_bot_or_eq_top W').imp (fun h0 => ?_) fun h1 => ?_
    · refine (Submodule.eq_bot_iff W).2 fun x hx => ?_
      have := (hW' x).2 hx
      rw [h0, Submodule.mem_bot] at this
      exact (map_eq_zero_iff _ b.equivFun.symm.injective).1 this
    · exact top_le_iff.1 fun x _ => (hW' x).1 (h1 ▸ Submodule.mem_top)
  · refine (columnRep_apply ρ _ _).trans ((hρ _ _).trans ?_)
    rw [E_smul_simpleVac, map_zero]
    rfl
  · refine (columnRep_apply ρ _ _).trans ((hρ _ _).trans ?_)
    rw [K_smul_simpleVac, glWeight_single, map_smul, Units.val_zpow_eq_zpow_val]
    rfl

end QuantumInvariant
