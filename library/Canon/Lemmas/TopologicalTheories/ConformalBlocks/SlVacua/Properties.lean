/-
Finiteness, propagation, coordinates and the values in genus zero of the vacua of sl(N).
-/
import Canon.Lemmas.ConformalBlock.GenusZero.TwoPoint
import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.ConformalBlock.Propagation.SpecialLinear

/-!
# The vacua of `sl(N)` at level `K`

The theorems on conformal blocks of integrable modules, read for the modules chosen at the weights
of `P_K`.  The hypothesis that the surface has genus zero is that it has no holomorphic form.

## Main results

* `FarTopology.ConformalBlocks.finiteDimensional_slVacua`: vacua are finite-dimensional.
* `FarTopology.ConformalBlocks.exists_slVacua_equiv_forgetNone`: propagation of vacua.
* `FarTopology.ConformalBlocks.nonempty_slVacua_equiv_of_point_eq`: coordinates do not matter.
* `FarTopology.ConformalBlocks.slVacua_eq_bot_of_unique`,
  `FarTopology.ConformalBlocks.exists_slVacua_equiv_of_unique`: one point in genus zero.
* `FarTopology.ConformalBlocks.slVacua_eq_bot_of_two`,
  `FarTopology.ConformalBlocks.nonempty_slVacua_equiv_of_two`: two points in genus zero.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.AffineLaurent QuantumGroup

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- A highest vector of weight zero in an integrable module is killed by all the loops without
poles: a lowering matrix is nilpotent on a string of weight zero, so it kills the vector. -/
theorem op_eq_zero_of_vanishesBelow_of_weight_zero {n : ℕ}
    {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) {v : M}
    (hpos : ∀ (c : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, c.coeff k = 0) →
      op ρ c x v = 0)
    (hupper : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b → op ρ 1 (single a b h (1 : ℂ)) v = 0)
    (hweight : ∀ a : Fin (n + 1), op ρ 1 (singleSubSingle a.castSucc a.succ (1 : ℂ)) v = 0)
    (hnil : ∀ (a b : Fin (n + 2)) (h : a ≠ b) (m : ℤ) (w : M),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs a b h m) ^ k) w = 0)
    (f : LaurentSeries ℂ) (hf : VanishesBelow 0 f) (x : sl (Fin (n + 2)) ℂ) : op ρ f x v = 0 := by
  let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] M := (LinearMap.applyₗ v).comp
    ((ρ.toLieHom.toLinearMap.comp (loop hκ hκs)).comp
      (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin (n + 2)) ℂ) 1))
  have hdiag : diagonalPart (n + 2) ≤ LinearMap.ker T :=
    diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 hweight))
  have hlow : ∀ (a b : Fin (n + 2)) (h : a ≠ b), b < a → op ρ 1 (single a b h (1 : ℂ)) v = 0 := by
    intro a b h hlt
    have he : ρ.toLieHom (rootLoop hκ hκs b a h.symm 0) v = 0 := by
      rw [rootLoop_zero]; exact hupper b a h.symm hlt
    have hco : ⁅rootLoop hκ hκs b a h.symm 0, rootLoop hκ hκs a b h 0⁆ =
        corootLoop hκ hκs b a 0 := by
      refine (rootLoop_lie_rootLoop_symm htr h.symm 0 0).trans ?_
      rw [show (0 : ℤ) + 0 = 0 from add_zero 0, if_pos rfl, Int.cast_zero]
      exact (congrArg _ (zero_smul ℂ (center (g := sl (Fin (n + 2)) ℂ) (κ := κ) hκ hκs))).trans
        (add_zero _)
    have hef : ρ.toLieHom ⁅rootLoop hκ hκs b a h.symm 0, rootLoop hκ hκs a b h 0⁆ v =
        (0 : ℂ) • v := by
      rw [hco, zero_smul ℂ v, corootLoop, HahnSeries.single_zero_one]
      exact LinearMap.mem_ker.1 (hdiag (singleSubSingle_mem_diagonalPart b a))
    have hh : ⁅⁅rootLoop hκ hκs b a h.symm 0, rootLoop hκ hκs a b h 0⁆,
        rootLoop hκ hκs a b h 0⁆ = -((2 : ℂ) • rootLoop hκ hκs a b h 0) := by
      rw [hco]
      exact corootLoop_lie_rootLoop_symm htr h.symm 0 0
    obtain ⟨k, hk⟩ := hnil a b h 0 v
    have hstep : ∀ j : ℕ, (ρ.toLieHom (rootLoop hκ hκs a b h 0) ^ (j + 1)) v = 0 →
        ρ.toLieHom (rootLoop hκ hκs a b h 0) v = 0 := by
      intro j
      induction j with
      | zero => exact fun hj => by rwa [pow_one] at hj
      | succ j ih =>
        intro hj
        have hl := lower_apply_pow_succ ρ.toLieHom hh he hef (j + 1)
        rw [hj, map_zero, eq_comm, smul_eq_zero] at hl
        refine ih (hl.resolve_left (mul_ne_zero ?_ (sub_ne_zero.2 ?_)))
        · exact_mod_cast Nat.succ_ne_zero (j + 1)
        · exact (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)).symm
    have hfv : ρ.toLieHom (rootLoop hκ hκs a b h 0) v = 0 := by
      cases k with
      | zero => rw [pow_zero, Module.End.one_apply] at hk; rw [hk, map_zero]
      | succ j => exact hstep j hk
    rwa [rootLoop_zero] at hfv
  have hker : LinearMap.ker T = ⊤ :=
    eq_top_iff.2 (diagonalPart_sup_span_single_eq_top.ge.trans (sup_le hdiag
      (Submodule.span_le.2 (by
        rintro _ ⟨⟨⟨a, b⟩, h⟩, rfl⟩
        exact (lt_or_gt_of_ne h).elim (hupper a b h) (hlow a b h)))))
  have h0 : op ρ (HahnSeries.single 0 (f.coeff 0)) x v = 0 := by
    rw [show HahnSeries.single (0 : ℤ) (f.coeff 0) = f.coeff 0 • (1 : LaurentSeries ℂ) by
      ext k; rcases eq_or_ne k 0 with rfl | hk <;> simp [HahnSeries.coeff_one, *]]
    simp only [op, ← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply]
    exact (congrArg _ (LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top : x ∈ LinearMap.ker T))).trans
      (smul_zero _)
  have h1 : op ρ (f - HahnSeries.single 0 (f.coeff 0)) x v = 0 :=
    hpos _ x fun k hk => hf.sub_const k (by omega)
  rw [op, ← sub_add_cancel f (HahnSeries.single 0 (f.coeff 0)), TensorProduct.add_tmul, map_add,
    map_add, LinearMap.add_apply, h0, add_zero]
  exact h1

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- The highest vector of the chosen module generates it. -/
theorem slRep_eq_top_of_mem (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (S : Submodule ℂ (slModule hN w)) (hS : slHighestVector hN w ∈ S)
    (hst : ∀ u, ∀ x ∈ S, (slRep hN w).toLieHom u x ∈ S) : S = ⊤ :=
  ((isIntegrableHighestWeight_slRep hN w).2.2.2.2.2 S hst).resolve_left fun h =>
    (isIntegrableHighestWeight_slRep hN w).2.1 (by simpa [h] using hS)

/-- The highest vector of the chosen module of weight zero is killed by the loops without
poles. -/
theorem slRep_apply_eq_zero_of_weight_zero
    (w : {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) (hw : w.1 = 0)
    (f : LaurentSeries ℂ) (hf : VanishesBelow 0 f) (x : sl (Fin N) ℂ) :
    op (slRep hN w) f x (slHighestVector hN w) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨-, hv, hpos, hup, hH, hS⟩ := isIntegrableHighestWeight_slRep hN w
  refine op_eq_zero_of_vanishesBelow_of_weight_zero _ (fun A B => rfl)
    (fun c y hc => hpos c hc y) (fun a b _ h => hup a b h)
    (fun a => ?_) (slRep_rootLoop_pow_apply_eq_zero hN w) f hf x
  exact (hH a).trans (by simp [hw])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Vacua are finite-dimensional** (Tsuchiya, Ueno and Yamada). -/
theorem finiteDimensional_slVacua [Nonempty ι] (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    FiniteDimensional ℂ (slVacua hN P lab) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hV : ∀ i, ∃ V : Submodule ℂ (slModule hN (lab i)), V.FG ∧ slHighestVector hN (lab i) ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ u ∈ V,
        (slRep hN (lab i)).toLieHom (loop (slTraceForm_lieInvariant _) (slTraceForm_isSymm _)
          (c ⊗ₜ x)) u ∈ V := fun i => by
    obtain ⟨-, -, hpos, hup, hH, -⟩ := isIntegrableHighestWeight_slRep hN (lab i)
    exact exists_fg_stable_sl _ (fun f x hf => hpos f hf x) (fun a b _ h => hup a b h)
      (fun a => ⟨_, hH a⟩) (slRep_rootLoop_pow_apply_eq_zero hN _)
  choose V hfg hvV hstab using hV
  refine finiteDimensional_conformalBlocks (fun i => slRep hN (lab i)) P hfg hstab
    (fun i S hVS hS => eq_top_of_op_mem _ (slRep_eq_top_of_mem hN _) S (hVS (hvV i)) hS)
    span_single_union_mixedMatrix_eq_top fun i x hx k u => ?_
  rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
  · exact slRep_rootLoop_pow_apply_eq_zero hN _ a c h _ u
  · exact exists_pow_mixedMatrix_apply_eq_zero (slRep hN (lab i)) (fun A B => rfl)
      (slRep_rootLoop_pow_apply_eq_zero hN _) a c h _ u

/-- **Propagation of vacua.**  A point of weight zero may be forgotten: inserting its highest
vector identifies the vacua with those at the other points. -/
theorem exists_slVacua_equiv_forgetNone [Nonempty ι] (P : InsertionData X (Option ι))
    (lab : Option ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (h0 : (lab none).1 = 0) :
    ∃ e : slVacua hN P lab ≃ₗ[ℂ] slVacua hN P.forgetNone fun i => lab (some i),
      ∀ ψ t, (e ψ).1 t = ψ.1 (insertNone (H := fun j => slModule hN (lab j))
        (slHighestVector hN (lab none)) t) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := fun j => isIntegrableHighestWeight_slRep hN (lab j)
  exact exists_conformalBlocks_equiv_forgetNone_sl P (fun j => slRep hN (lab j)) (fun _ _ => rfl)
    (fun j => slHighestVector hN (lab j)) (fun j f x hf => (h j).2.2.1 f hf x)
    (fun j a b _ hab => (h j).2.2.2.1 a b hab) (fun j a => ⟨_, (h j).2.2.2.2.1 a⟩)
    (fun j => slRep_eq_top_of_mem hN _) (fun j => slRep_rootLoop_pow_apply_eq_zero hN _)
    (h none).2.1 (slRep_apply_eq_zero_of_weight_zero hN _ h0)

/-- **The local coordinates do not matter.**  Two systems of coordinates at the same points give
isomorphic vacua. -/
theorem nonempty_slVacua_equiv_of_point_eq [Nonempty ι] (P P' : InsertionData X ι)
    (hpt : ∀ i, P'.point i = P.point i)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    Nonempty (slVacua hN P' lab ≃ₗ[ℂ] slVacua hN P lab) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := fun i => isIntegrableHighestWeight_slRep hN (lab i)
  exact nonempty_equiv_conformalBlocks_of_point_eq_sl P P' hpt (fun i => slRep hN (lab i))
    (fun _ _ => rfl) (level_add_ne_zero K n) (fun i => isSmoothModule_slRep hN _)
    (fun i => slHighestVector hN (lab i)) (fun i => (h i).2.1)
    (fun i f x hf => (h i).2.2.1 f hf x) (fun i a b _ hab => (h i).2.2.2.1 a b hab)
    (fun i a => ⟨_, (h i).2.2.2.2.1 a⟩) (fun i => (h i).2.2.2.2.2)

/-- **Relabelling.**  The vacua at relabelled points are those at the points. -/
theorem exists_slVacua_equiv_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty ι]
    [Nonempty κ] (e : κ ≃ ι) (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K}) :
    ∃ E : slVacua hN (P.reindex e) (fun k => lab (e k)) ≃ₗ[ℂ] slVacua hN P lab,
      ∀ φ t, (E φ).1 t = φ.1 (PiTensorProduct.reindex ℂ (fun i => slModule hN (lab i)) e.symm t) :=
  exists_conformalBlocks_equiv_reindex (fun i => slRep hN (lab i)) e P

variable (hX : RiemannSurface.holomorphicOneForms X = ⊥)

include hX in
/-- **One point in genus zero, weight not zero**: there are no vacua. -/
theorem slVacua_eq_bot_of_unique [Unique ι] (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (hne : (lab default).1 ≠ 0) : slVacua hN P lab = ⊥ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  obtain ⟨-, -, hpos, -, hH, -⟩ := isIntegrableHighestWeight_slRep hN (lab default)
  exact conformalBlocks_eq_bot_of_unique_sl (κ := slTraceForm (n + 2)) hX P
    (v := slHighestVector hN (lab default)) (fun i => slRep hN (lab i))
    (fun f x hf => hpos f hf x) (a := a) (Int.cast_ne_zero.mpr ha) (hH a)
    (slRep_eq_top_of_mem hN _)

include hX in
/-- **One point in genus zero, weight zero**: the value at the highest vector identifies the vacua
with `ℂ`. -/
theorem exists_slVacua_equiv_of_unique [Unique ι] (P : InsertionData X ι)
    (lab : ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (h0 : (lab default).1 = 0) :
    ∃ e : slVacua hN P lab ≃ₗ[ℂ] ℂ, ∀ ψ,
      e ψ = ψ.1 (PiTensorProduct.tprod ℂ fun i => slHighestVector hN (lab i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨e, he⟩ := exists_conformalBlocks_equiv_of_unique_sl hX P
    (v := slHighestVector hN (lab default)) (fun i => slRep hN (lab i)) (fun _ _ => rfl)
    (isIntegrableHighestWeight_slRep hN _).2.1 (slRep_apply_eq_zero_of_weight_zero hN _ h0)
    (slRep_eq_top_of_mem hN _) (slRep_rootLoop_pow_apply_eq_zero hN _)
  refine ⟨e, fun ψ => (he ψ).trans (congrArg (fun v => ψ.1 (PiTensorProduct.tprod ℂ v)) ?_)⟩
  funext i
  obtain rfl : i = default := Unique.eq_default i
  exact uniqueElim_default _

include hX in
/-- **Two points in genus zero, weights which are not dual**: there are no vacua. -/
theorem slVacua_eq_bot_of_two [Unique ι] (P : InsertionData X (Option ι))
    (lab : Option ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (hne : (lab none).1 ≠ dualWeight (lab (some default)).1) : slVacua hN P lab = ⊥ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := fun j => isIntegrableHighestWeight_slRep hN (lab j)
  have hnn : ∀ j (b : Fin (n + 1)), ((((lab j).1 b).toNat : ℕ) : ℤ) = (lab j).1 b := fun j b =>
    Int.toNat_of_nonneg (((CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp (lab j).2).1 b)
  refine conformalBlocks_eq_bot_of_two_sl hX P (fun j => slRep hN (lab j)) (fun _ _ => rfl)
    (fun j => slHighestVector hN (lab j)) (fun j b => ((lab j).1 b).toNat) (fun j => (h j).2.1)
    (fun j f x hf => (h j).2.2.1 f hf x) (fun j b c _ hbc => (h j).2.2.2.1 b c hbc)
    (fun j b => ?_) (fun j => (h j).2.2.2.2.2) (slRep_rootLoop_pow_apply_eq_zero hN _) fun heq => ?_
  · refine ((h j).2.2.2.2.1 b).trans ?_
    rw [← Int.cast_natCast (R := ℂ), hnn]
  · exact hne (funext fun b => (hnn none b).symm.trans
      ((congrArg (Nat.cast : ℕ → ℤ) (congrFun heq b)).trans (hnn _ _)))

include hX in
/-- **Two points in genus zero, dual weights**: the vacua form a line. -/
theorem nonempty_slVacua_equiv_of_two [Unique ι] (P : InsertionData X (Option ι))
    (lab : Option ι → {w // w ∈ (CartanDatum.typeA (N - 1)).levelWeights K})
    (heq : (lab none).1 = dualWeight (lab (some default)).1) :
    Nonempty (slVacua hN P lab ≃ₗ[ℂ] ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := fun j => isIntegrableHighestWeight_slRep hN (lab j)
  have hnn : ∀ j (b : Fin (n + 1)), ((((lab j).1 b).toNat : ℕ) : ℤ) = (lab j).1 b := fun j b =>
    Int.toNat_of_nonneg (((CartanDatum.mem_levelWeights_typeA_iff (by omega)).mp (lab j).2).1 b)
  refine nonempty_conformalBlocks_equiv_of_two_sl hX P (fun j => slRep hN (lab j)) (fun _ _ => rfl)
    (fun j => slHighestVector hN (lab j)) (fun j b => ((lab j).1 b).toNat) (fun j => (h j).2.1)
    (fun j f x hf => (h j).2.2.1 f hf x) (fun j b c _ hbc => (h j).2.2.2.1 b c hbc)
    (fun j b => ?_) (fun j => (h j).2.2.2.2.2) (slRep_rootLoop_pow_apply_eq_zero hN _) ?_
  · refine ((h j).2.2.2.2.1 b).trans ?_
    rw [← Int.cast_natCast (R := ℂ), hnn]
  · exact funext fun b => congrArg Int.toNat (congrFun heq b)

end FarTopology.ConformalBlocks

end
