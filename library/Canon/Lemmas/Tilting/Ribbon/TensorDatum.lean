/-
The global datum of a tensor product of integrable highest weight modules.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Tilting.Ribbon.IsTensorBar
import Canon.Lemmas.Crystal.Loop.Step
import Canon.Lemmas.Crystal.Loop.TensorStep

/-!
# The global datum of `V(n) ⊗ V(m)`

Let `TensorMinus C n m` be the tensor product `V(n) ⊗ V(m)` of two integrable highest weight
modules of the generic quantum group, with the action through Kashiwara's coproduct.

* `Tilting.tensorWeight C n m ξ`: the weight `λ + μ - ξ` of the torus of the root lattice datum;
  the vectors of total weight `λ + μ - ξ` are weight vectors of the quantum group for this weight
  (`Tilting.TensorMinus.mk_mem_weightSpace`).
* `Tilting.tensorKashiwaraF_mem_tensorLattice_of_mem`,
  `Tilting.tensorKashiwaraF_mem_smul_tensorLattice_of_mem`: Kashiwara's operators `f̃_i` map the
  lattice `L(n) ⊗ L(m)` and `q (L(n) ⊗ L(m))` into themselves.
* `Tilting.IsTensorBar.exists_globalDatum`: a bar map `Ψ`, a basis `G` of `Ψ`-fixed weight
  vectors that is congruent to the tensors `g b ⊗ g' b'` of two families modulo
  `q (L(n) ⊗ L(m))`, spans `L(n) ⊗ L(m)` over the functions regular at `0` and spans over
  `ℚ[q, q⁻¹]` a lattice stable under Lusztig's form, and the tensor product rule for the tensors
  `g b ⊗ g' b'` make up a global datum on `V(n) ⊗ V(m)` whose lattice is the span of `G`.
-/

namespace Tilting

open QuantumGroup IntegrableModule.RootForm
open scoped TensorProduct Pointwise

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The weight `λ + μ - ξ` of the torus of the root lattice datum, as an additive map on the
root lattice. -/
noncomputable def tensorWeight (ξ : I →₀ ℕ) : (I →₀ ℤ) →+ ℤ :=
  (rootWeight C n + rootWeight C m) -
    ξ.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j

/-- The weight `λ + μ - ξ` is integral: its value at the simple root `α_i` is a multiple of
`d_i`. -/
theorem dvd_tensorWeight_root (ξ : I →₀ ℕ) (i : I) :
    (C.d i : ℤ) ∣ tensorWeight C n m ξ ((RootDatum.rootLattice C).root i) := by
  have h : tensorWeight C n m ξ = (rootWeight C n -
      ξ.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j) + rootWeight C m := by
    rw [tensorWeight]; abel
  rw [h, AddMonoidHom.add_apply, rootWeight_root C m]
  exact dvd_add (dvd_rootWeight_sub_root C n ξ i) (dvd_mul_right _ _)

variable {C n m}

/-- The vectors of `V(n) ⊗ V(m)` of total weight `λ + μ - ξ` are weight vectors for the quantum
group, of the weight `tensorWeight C n m ξ`. -/
theorem TensorMinus.mk_mem_weightSpace {ξ : I →₀ ℕ}
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorTotalWeightSpace C n m ξ) :
    TensorMinus.mk C n m z ∈ QuantumGroup.weightSpace (genericParameter ℚ)
      (RootDatum.rootLattice C) (TensorMinus C n m) (tensorWeight C n m ξ) := by
  have hle : tensorTotalWeightSpace C n m ξ ≤ (QuantumGroup.weightSpace (genericParameter ℚ)
      (RootDatum.rootLattice C) (TensorMinus C n m) (tensorWeight C n m ξ)).comap
        (TensorMinus.mk C n m).toLinearMap := by
    refine tensorTotalWeightSpace_le fun ξ' ξ'' hξ x hx y hy => ?_
    rw [Submodule.mem_comap]
    intro μ
    have hx' := IntegrableModule.weightSpace_le_uq_weightSpace C n (RootDatum.rootLattice C)
      (rootWeight_root C n) ξ' hx μ
    have hy' := IntegrableModule.weightSpace_le_uq_weightSpace C m (RootDatum.rootLattice C)
      (rootWeight_root C m) ξ'' hy μ
    have hw : tensorWeight C n m ξ μ =
        (rootWeight C n - ξ'.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j) μ +
        (rootWeight C m - ξ''.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j) μ := by
      rw [tensorWeight, ← hξ, Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_smul])
        (fun _ _ _ => by rw [Nat.cast_add, add_smul])]
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply]
      ring
    change Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ •
      TensorMinus.mk C n m (x ⊗ₜ y) = _ • TensorMinus.mk C n m (x ⊗ₜ y)
    rw [TensorMinus.K_smul_mk_tmul]
    erw [hx', hy']
    rw [TensorProduct.smul_tmul_smul, map_smul, hw, zpow_add, Units.val_mul]
  exact hle hz

/-- Kashiwara's operator `f̃_i` maps the lattice `L(n) ⊗ L(m)` into itself. -/
theorem tensorKashiwaraF_mem_tensorLattice_of_mem (i : I)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLattice C n m) : tensorKashiwaraF C n m i z ∈ tensorLattice C n m := by
  rw [tensorLattice_eq_iSup] at hz
  induction hz using Submodule.iSup_induction' with
  | mem ξ' z hz =>
    induction hz using Submodule.iSup_induction' with
    | mem ξ'' z hz =>
      exact tensorKashiwaraF_mem_tensorLattice C n m i
        (fun ξ hξ x hx hxW => (loopInv C (ξ' + ξ'').degree).stable n ξ hξ i x hx hxW)
        (fun ξ hξ x hx hxW => (loopInv C (ξ' + ξ'').degree).stable m ξ hξ i x hx hxW) le_rfl
        (tensorLatticeAt_le_tensorLattice C n m ξ' ξ'' hz)
        (tensorWeightSpace_le_tensorTotalWeightSpace rfl
          (tensorLatticeAt_le_tensorWeightSpace C n m ξ' ξ'' hz))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Kashiwara's operator `f̃_i` maps `q (L(n) ⊗ L(m))` into itself. -/
theorem tensorKashiwaraF_mem_smul_tensorLattice_of_mem (i : I)
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    tensorKashiwaraF C n m i z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m :=
  Crystal.map_mem_X_smul (tensorKashiwaraF C n m i)
    (fun _ hy => tensorKashiwaraF_mem_tensorLattice_of_mem i hy) hz

/-- The identification of `V(n) ⊗ V(m)` with `TensorMinus` maps `q (L(n) ⊗ L(m))` into `q`
times the image of `L(n) ⊗ L(m)`. -/
theorem TensorMinus.mk_mem_smul_map
    {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    TensorMinus.mk C n m z ∈ (RatFunc.X : RatFunc ℚ) • (tensorLattice C n m).map
      ((TensorMinus.mk C n m).toLinearMap.restrictScalars Crystal.regularAtZero) :=
  Crystal.map_mem_X_smul (TensorMinus.mk C n m).toLinearMap
    (fun _ hy => Submodule.mem_map_of_mem (f := (TensorMinus.mk C n m).toLinearMap.restrictScalars
      Crystal.regularAtZero) hy) hz

/-- **Assembly of the global datum of `V(n) ⊗ V(m)`.**  Let `Ψ` be a bar map of `V(n) ⊗ V(m)`
and `G` a family of `Ψ`-fixed vectors, indexed by the pairs of indices of two families `g` of
`V(n)` and `g'` of `V(m)`, such that `G (b, b')` is congruent to `g b ⊗ g' b'` modulo
`q (L(n) ⊗ L(m))` and is a vector of some total weight, `G` is a basis of `V(n) ⊗ V(m)`, spans
`L(n) ⊗ L(m)` over the functions regular at `0`, and its span over `ℚ[q, q⁻¹]` is stable under
Lusztig's form.  If Kashiwara's operators `f̃_i` send every `g b ⊗ g' b'` to a tensor of the
same kind or to `0` modulo `q (L(n) ⊗ L(m))`, then `G` and `Ψ` make up a global datum, whose
lattice is the span of `G` over `ℚ[q, q⁻¹]`. -/
theorem IsTensorBar.exists_globalDatum {Ψ : TensorMinus C n m →+ TensorMinus C n m}
    (hΨ : IsTensorBar C n m Ψ) {β β' : Type} [Fintype β] [Fintype β']
    {g : β → IntegrableModule.RootForm C n} {g' : β' → IntegrableModule.RootForm C m}
    {G : β × β' → TensorMinus C n m} (hΨG : ∀ p, Ψ (G p) = G p)
    (hG : ∀ p, G p - TensorMinus.mk C n m (g p.1 ⊗ₜ g' p.2) ∈
      ((RatFunc.X : RatFunc ℚ) • tensorLattice C n m).map
        ((TensorMinus.mk C n m).toLinearMap.restrictScalars Crystal.regularAtZero))
    (hli : LinearIndependent (RatFunc ℚ) G)
    (htop : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤)
    (hL : Submodule.span Crystal.regularAtZero (Set.range G) = (tensorLattice C n m).map
      ((TensorMinus.mk C n m).toLinearMap.restrictScalars Crystal.regularAtZero))
    (hwt : ∀ p, ∃ ξ, G p ∈
      (tensorTotalWeightSpace C n m ξ).map (TensorMinus.mk C n m).toLinearMap)
    (hsmul : ∀ u ∈ Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C), ∀ p,
      u • G p ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G))
    (hF : ∀ (i : I) (p : β × β'),
      (∃ p' : β × β', tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2) - g p'.1 ⊗ₜ g' p'.2 ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) ∨
      tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2) ∈
        (RatFunc.X : RatFunc ℚ) • tensorLattice C n m) :
    ∃ D : GlobalDatum C (TensorMinus C n m),
      ∀ t, t ∈ D.lattice ↔ t ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) := by
  classical
  -- the remainders `G p - g ⊗ g'` lie in `q (L(n) ⊗ L(m))`
  have hrem : ∀ p, ∃ r ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m,
      G p = TensorMinus.mk C n m (g p.1 ⊗ₜ g' p.2) + TensorMinus.mk C n m r := by
    intro p
    obtain ⟨r, hr, hr'⟩ := hG p
    have hr'' : TensorMinus.mk C n m r = G p - TensorMinus.mk C n m (g p.1 ⊗ₜ g' p.2) := hr'
    exact ⟨r, hr, by rw [hr'']; abel⟩
  -- Kashiwara's operator on `G p`
  have hkF : ∀ i p, ∃ r ∈ (RatFunc.X : RatFunc ℚ) • tensorLattice C n m,
      Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C) (TensorMinus C n m) i (G p) =
        TensorMinus.mk C n m (tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2)) +
          TensorMinus.mk C n m r := by
    intro i p
    obtain ⟨r, hr, hp⟩ := hrem p
    refine ⟨tensorKashiwaraF C n m i r, tensorKashiwaraF_mem_smul_tensorLattice_of_mem i hr, ?_⟩
    rw [hp, map_add, TensorMinus.kashiwaraF_mk, TensorMinus.kashiwaraF_mk]
  exact ⟨{
    ι := β × β'
    fintype := inferInstance
    G := G
    wt := fun p => tensorWeight C n m (hwt p).choose
    linearIndependent := hli
    span_eq_top := htop
    mem_weightSpace := fun p => by
      obtain ⟨z, hz, hz'⟩ := (hwt p).choose_spec
      have h := TensorMinus.mk_mem_weightSpace hz
      rwa [show TensorMinus.mk C n m z = G p from hz'] at h
    dvd_wt := fun p i => dvd_tensorWeight_root C n m _ i
    smul_mem := hsmul
    kashiwaraF_G := fun i p => by
      rw [hL]
      obtain ⟨r, hr, hp⟩ := hkF i p
      rcases hF i p with ⟨p', hp'⟩ | h0
      · left
        refine ⟨p', ?_⟩
        obtain ⟨r', hr', hp''⟩ := hrem p'
        have e : Uq.kashiwaraF (genericParameter ℚ) (RootDatum.rootLattice C)
            (TensorMinus C n m) i (G p) - G p' =
            TensorMinus.mk C n m (tensorKashiwaraF C n m i (g p.1 ⊗ₜ g' p.2) -
              g p'.1 ⊗ₜ g' p'.2) + TensorMinus.mk C n m r - TensorMinus.mk C n m r' := by
          rw [hp, hp'', map_sub]; abel
        rw [e]
        exact sub_mem (add_mem (TensorMinus.mk_mem_smul_map hp') (TensorMinus.mk_mem_smul_map hr))
          (TensorMinus.mk_mem_smul_map hr')
      · right
        rw [hp]
        exact add_mem (TensorMinus.mk_mem_smul_map h0) (TensorMinus.mk_mem_smul_map hr)
    Ψ := Ψ
    Ψ_smul := hΨ.map_smul
    Ψ_E := hΨ.map_E
    Ψ_F := hΨ.map_F
    Ψ_K := hΨ.map_K
    Ψ_G := hΨG }, fun _ => Iff.rfl⟩

end Tilting
