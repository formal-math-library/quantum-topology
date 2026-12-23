/-
The top levels of integrable modules and their dual pairs.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Decomposition
import Canon.Lemmas.ConformalBlock.Factorisation.TensorHighestVectors
import Canon.Lemmas.ConformalBlock.Integrable.HighestVectors
import Canon.Lemmas.ConformalBlock.Sewing.SpecialLinearDual

/-!
# The top levels of integrable modules

The vectors of an integrable module killed by the positive loops form a finite-dimensional
representation of `sl_N`, in which the highest vector is the only one up to scale.  So the tensor
product of the top levels of a weight and of its dual has one invariant up to scale, and it is the
element which the sewing puts at the two branches of a node.

## Main definitions

* `FarTopology.ConformalBlocks.topSpace`: the vectors killed by the positive loops.
* `FarTopology.ConformalBlocks.topAction`: the constant loops on them.
* `FarTopology.ConformalBlocks.topPairAction`: two copies of `sl_N` on a product of top levels.

## Main results

* `FarTopology.ConformalBlocks.mem_span_of_raised_pair`: one raised weight vector up to scale.
* `FarTopology.ConformalBlocks.exists_invariant_topPair`: the invariant of a dual pair.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

section Top

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule hκ hκs ℓ M)

/-- The vectors killed by the loops that vanish at zero. -/
def topSpace : Submodule ℂ M :=
  ⨅ (f : LaurentSeries ℂ) (_ : VanishesBelow 1 f) (x : g), LinearMap.ker (op ρ f x)

variable {ρ}

/-- The top level, spelled out. -/
theorem mem_topSpace {w : M} :
    w ∈ topSpace ρ ↔ ∀ f, VanishesBelow 1 f → ∀ x, op ρ f x w = 0 := by
  simp [topSpace, Submodule.mem_iInf]

/-- The constant loops keep the top level. -/
theorem op_one_mem_topSpace (x : g) {w : M} (hw : w ∈ topSpace ρ) :
    op ρ 1 x w ∈ topSpace ρ := by
  rw [mem_topSpace] at hw ⊢
  intro f hf y
  rw [op, op, loop_loop_apply, hw f hf, map_zero, mul_one, hw f hf,
    hf.residue_eq_zero (b := 0) (h := 1)
      (fun k hk => HahnSeries.coeff_one.trans (if_neg hk.ne)) (by omega)]
  simp

variable (ρ)

/-- The constant loops on the top level. -/
def topAction : g →ₗ⁅ℂ⁆ Module.End ℂ (topSpace ρ) where
  toFun x := (op ρ 1 x).restrict fun _ => op_one_mem_topSpace x
  map_add' x y := LinearMap.ext fun w => Subtype.ext (by simp [op, TensorProduct.tmul_add])
  map_smul' c x := LinearMap.ext fun w => Subtype.ext (by simp [op, TensorProduct.tmul_smul])
  map_lie' {x y} := LinearMap.ext fun w => Subtype.ext (by
    have h := loop_loop_apply ρ 1 1 x y (w : M)
    rw [mul_one, VanishesBelow.residue_nonneg
      (fun k hk => HahnSeries.coeff_one.trans (if_neg hk.ne))
      (fun k hk => HahnSeries.coeff_one.trans (if_neg hk.ne))] at h
    simp [op, LieRing.of_associative_ring_bracket, h])

/-- The action of a constant loop, written out. -/
@[simp]
theorem topAction_coe (x : g) (w : topSpace ρ) : (topAction ρ x w : M) = op ρ 1 x w := rfl

end Top

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs (K : ℂ) M}
  {a : Fin (n + 1) → ℕ} {v : M}
  (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
  (h : IsIntegrableModule ρ a v)

include h

/-- The highest vector is in the top level. -/
theorem highest_mem_topSpace : v ∈ topSpace ρ :=
  mem_topSpace.2 fun f hf x => h.pos f x fun k hk => hf k (by omega)

include htr

/-- An integrable module is irreducible. -/
theorem irreducible_of_isIntegrableModule (S : Submodule ℂ M)
    (hS : ∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) : S = ⊥ ∨ S = ⊤ :=
  eq_bot_or_top_of_integrable htr h.pos h.upper (fun i => ⟨_, h.weight i⟩) h.gen h.nil hS

/-- The top level is finite-dimensional. -/
theorem finite_topSpace : Module.Finite ℂ (topSpace ρ) := by
  obtain ⟨hρ, G, -, hfg, h0, -⟩ := exists_grading_sl ρ htr (level_add_ne_zero K n) h.ne_zero
    h.pos h.upper (irreducible_of_isIntegrableModule htr h) h.nil fun i => ⟨_, h.weight i⟩
  have := Module.Finite.iff_fg.2 (hfg 0)
  refine Submodule.finiteDimensional_of_le (S₂ := G.level 0) (h0 ▸ fun w hw => ?_)
  exact Currents.mem_singularVectors.2 fun m hm x =>
    mem_topSpace.1 hw _ (fun k hk => HahnSeries.coeff_single_of_ne (by omega)) x

/-- The highest vectors of the top level lie on the line of the highest vector of the module. -/
theorem mem_span_of_mem_highestSpace_top {c : Fin (n + 1) → ℕ} {w : topSpace ρ}
    (hw : w ∈ highestSpace (topAction ρ) c) :
    w ∈ Submodule.span ℂ {(⟨v, highest_mem_topSpace h⟩ : topSpace ρ)} := by
  obtain ⟨hup, hwt⟩ := mem_highestSpace.1 hw
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (mem_span_singleton_of_highest (ρ := ρ) htr
    (irreducible_of_isIntegrableModule htr h) h.ne_zero h.pos h.upper (fun i => ⟨_, h.weight i⟩)
    (fun f x hf => mem_topSpace.1 w.2 f (fun k hk => hf k (by omega)) x)
    (fun i j hij hlt => congrArg Subtype.val (hup i j hij hlt))
    fun i => ⟨_, congrArg Subtype.val (hwt i)⟩)
  exact Submodule.mem_span_singleton.2 ⟨r, Subtype.ext hr⟩

omit htr in
/-- The highest vector of the module is one of the top level. -/
theorem highest_mem_highestSpace_top :
    (⟨v, highest_mem_topSpace h⟩ : topSpace ρ) ∈ highestSpace (topAction ρ) a :=
  mem_highestSpace.2 ⟨fun i j hij hlt => Subtype.ext (h.upper i j hij hlt),
    fun i => Subtype.ext (h.weight i)⟩

section Pair

variable {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {ρ' : LevelModule hκ hκs (K : ℂ) M'}
  {a' : Fin (n + 1) → ℕ} {v' : M'}

omit htr h in
variable (ρ ρ') in
/-- Two copies of `sl_N` on the tensor product of two top levels. -/
def topPairAction : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆
    Module.End ℂ (topSpace ρ ⊗[ℂ] topSpace ρ') :=
  factorsAction (topAction ρ) (topAction ρ')

variable (h' : IsIntegrableModule ρ' a' v')

include h'

/-- **One raised weight vector.**  A raised vector with a weight in a product of top levels is a
multiple of the product of the highest vectors. -/
theorem mem_span_of_raised_pair {c d : Fin (n + 1) → ℕ} {w : topSpace ρ ⊗[ℂ] topSpace ρ'}
    (hr : w ∈ raised (topPairAction ρ ρ'))
    (hw : IsPairWeight (topPairAction ρ ρ') (fun i => (c i : ℂ)) (fun i => (d i : ℂ)) w) :
    w ∈ Submodule.span ℂ {(⟨v, highest_mem_topSpace h⟩ : topSpace ρ) ⊗ₜ[ℂ]
      (⟨v', highest_mem_topSpace h'⟩ : topSpace ρ')} := by
  have hmem : w ∈ (⨅ p, LinearMap.ker ((highestConditions (topAction ρ) c p).rTensor _)) ⊓
      ⨅ p, LinearMap.ker ((highestConditions (topAction ρ') d p).lTensor _) := by
    have hf : ∀ x, topPairAction ρ ρ' (x, 0) = (topAction ρ x).rTensor _ := fun x =>
      TensorProduct.ext' fun s t => by simp [topPairAction, factorsAction_tmul]
    have hg : ∀ x, topPairAction ρ ρ' (0, x) = (topAction ρ' x).lTensor _ := fun x =>
      TensorProduct.ext' fun s t => by simp [topPairAction, factorsAction_tmul]
    simp only [IsPairWeight, hf, hg] at hw
    simp only [mem_raised, hf, hg] at hr
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Sum.forall, LinearMap.mem_ker,
      highestConditions, Sum.elim_inl, Sum.elim_inr, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
      LinearMap.rTensor_smul, LinearMap.lTensor_smul, Module.End.one_eq_id, LinearMap.rTensor_id,
      LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact ⟨⟨fun p => (hr _ _ _ p.2).1, fun i => (hw i).1⟩,
      fun p => (hr _ _ _ p.2).2, fun i => (hw i).2⟩
  rw [TensorProduct.iInf_ker_rTensor_inf_iInf_ker_lTensor] at hmem
  obtain ⟨z, rfl⟩ := hmem
  clear hr hw
  induction z with
  | zero => simp
  | tmul s t =>
    obtain ⟨r, hr'⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_highestSpace_top htr h s.2)
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_highestSpace_top htr h' t.2)
    exact Submodule.mem_span_singleton.2 ⟨r * q, by
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply, ← hr', ← hq,
        TensorProduct.smul_tmul_smul]⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

omit htr in
/-- The product of the highest vectors is raised, of the two weights. -/
theorem highest_tmul_mem_raised :
    ((⟨v, highest_mem_topSpace h⟩ : topSpace ρ) ⊗ₜ[ℂ] (⟨v', highest_mem_topSpace h'⟩ :
        topSpace ρ')) ∈ raised (topPairAction ρ ρ') ∧
      IsPairWeight (topPairAction ρ ρ') (fun i => (a i : ℂ)) (fun i => (a' i : ℂ))
        ((⟨v, highest_mem_topSpace h⟩ : topSpace ρ) ⊗ₜ[ℂ]
          (⟨v', highest_mem_topSpace h'⟩ : topSpace ρ')) := by
  obtain ⟨hup, hwt⟩ := mem_highestSpace.1 (highest_mem_highestSpace_top h)
  obtain ⟨hup', hwt'⟩ := mem_highestSpace.1 (highest_mem_highestSpace_top h')
  refine ⟨mem_raised.2 fun i j hij hlt => ?_, fun i => ?_⟩
  · simp [topPairAction, factorsAction_tmul, hup i j hij hlt, hup' i j hij hlt]
  · simp only [topPairAction, factorsAction_tmul, map_zero, LinearMap.zero_apply, hwt i, hwt' i,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul, and_self]

omit htr in
/-- The product of the highest vectors is not zero. -/
theorem highest_tmul_ne_zero :
    ((⟨v, highest_mem_topSpace h⟩ : topSpace ρ) ⊗ₜ[ℂ] (⟨v', highest_mem_topSpace h'⟩ :
      topSpace ρ')) ≠ 0 :=
  fun h0 => by
    obtain ⟨p, hp⟩ := Module.Projective.exists_dual_ne_zero ℂ h.ne_zero
    obtain ⟨q, hq⟩ := Module.Projective.exists_dual_ne_zero ℂ h'.ne_zero
    have := congrArg (TensorProduct.lid ℂ ℂ ∘
      TensorProduct.map (p ∘ₗ (topSpace ρ).subtype) (q ∘ₗ (topSpace ρ').subtype)) h0
    simp [hp, hq] at this

/-- **The invariant of a dual pair.**  The tensor product of the top levels of a weight and of its
dual has a non-zero vector killed by the diagonal, and every such vector is a multiple of it. -/
theorem exists_invariant_topPair (hrev : a' = fun i => a i.rev) :
    ∃ z : topSpace ρ ⊗[ℂ] topSpace ρ', z ≠ 0 ∧ z ∈ diagInvariants (topPairAction ρ ρ') ∧
      ∀ w ∈ diagInvariants (topPairAction ρ ρ'), ∃ r : ℂ, r • z = w := by
  subst hrev
  have := finite_topSpace htr h
  have := finite_topSpace htr h'
  set W := topSpace ρ ⊗[ℂ] topSpace ρ'
  set A := topPairAction ρ ρ'
  set u₀ : W := ⟨v, highest_mem_topSpace h⟩ ⊗ₜ ⟨v', highest_mem_topSpace h'⟩
  obtain ⟨hu₁, hu₂⟩ := highest_tmul_mem_raised h h'
  have hu0 : u₀ ≠ 0 := highest_tmul_ne_zero h h'
  have hmem : u₀ ∈ dualPairSpace A a := mem_dualPairSpace.2 ⟨hu₁, hu₂⟩
  have hline : dualPairSpace A a = Submodule.span ℂ {u₀} :=
    le_antisymm (fun w hw => mem_span_of_raised_pair htr h h' (mem_dualPairSpace.1 hw).1
      (mem_dualPairSpace.1 hw).2) ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_diagInvariants_equiv_pi (A := A)
  have hsub : s = {a} := by
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨(hs a).2 fun h0 => hu0 ((Submodule.mem_bot ℂ).1 (h0 ▸ hmem)), fun b hb => ?_⟩
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((hs b).1 hb)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_raised_pair htr h h'
      (mem_dualPairSpace.1 hw).1 (mem_dualPairSpace.1 hw).2)
    exact (IsPairWeight.unique (A := A) hu0 hu₂ (mem_dualPairSpace.1
      ((Submodule.smul_mem_iff _ (left_ne_zero_of_smul hw0)).1 hw)).2).1.symm
  have hrank : Module.finrank ℂ (diagInvariants A) = 1 := by
    rw [e.finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_coe_sort s fun b => Module.finrank ℂ (dualPairSpace A b), hsub,
      Finset.sum_singleton, hline, finrank_span_singleton hu0]
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := diagInvariants A)
    fun h0 => by rw [h0, finrank_bot] at hrank; exact zero_ne_one hrank
  refine ⟨z, hz0, hz, fun w hw => Submodule.mem_span_singleton.1 ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem z _).2 hz)
    (by rw [hrank, finrank_span_singleton hz0])]

end Pair

end FarTopology.ConformalBlocks
