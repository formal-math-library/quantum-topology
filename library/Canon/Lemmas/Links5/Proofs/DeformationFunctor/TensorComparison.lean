/-
Two comparisons of the tensor product of deformed representations.
-/
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Links5.Proofs.DeformationFunctor.ExchangedCoproduct

/-!
# The tensor product of deformed representations, in two presentations

`Published5.deformationTensorIso` compares the tensor product of the deformations of two
topologically free representations with the deformation of their tensor product, by the action of a
twist.  `EnvelopingTrivialisation.tensorComparison` does the same for weight representations over
`k⟦X⟧`.  A weight representation at parameter one is a topologically free representation, its
deformation is the same module of the quantum group, and the two comparisons are the same map, the
twist being the inverse of the exchanged series.

## Main definitions

* `Links5.DeformationFunctor.IsLieMap V Y f`: a map from a weight representation to a topologically
  free representation that commutes with the Lie algebra.
* `Links5.DeformationFunctor.pairSeries f g`: the tensor product of two such maps, an isomorphism
  when they are.

## Main results

* `Links5.DeformationFunctor.exists_isLieMap`: every weight representation at one is topologically
  free.
* `Links5.DeformationFunctor.deform_apply`: the deformations are the same module.
* `Links5.DeformationFunctor.pairSeries_tensorComparison`: the comparisons are the same map.
-/

noncomputable section

open scoped TensorProduct PowerSeries
open Canon Canon.FiniteType Canon.FormalQuantumGroup Canon.FormalQuantumGroup.Classical
open FormalHom TopologicallyFreeLieModule WeightRepresentation
open PowerSeries (X C)

set_option maxSynthPendingDepth 3

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] endAlgebra endAlgebra_isScalarTower

namespace Links5.DeformationFunctor

universe u v

section Series

variable {k : Type u} [Field k] {M N : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [AddCommGroup N]
  [Module k⟦X⟧ N] {Y Z : Type*} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

/-- A linear map that intertwines two actions of an algebra, the second by series of
endomorphisms, intertwines the actions of the series over it. -/
theorem apply_adicEval [Module.Free k⟦X⟧ M] [Module.Finite k⟦X⟧ M] {A : Type*} [Ring A]
    [Algebra k A] {ρ : A →ₐ[k] Module.End k⟦X⟧ M} {θ : A →+* PowerSeries (Module.End k Z)}
    {f : M →ₗ[k⟦X⟧] Series Z} (h : ∀ a x, f (ρ a x) = Series.endEquiv (θ a) (f x))
    (u : PowerSeries A) (x : M) :
    f (adicEval ρ u x) = Series.endEquiv (PowerSeries.extend θ u) (f x) := by
  have hstep : ∀ N (u : PowerSeries A), ∃ y : Series Z, f (adicEval ρ u x) -
      Series.endEquiv (PowerSeries.extend θ u) (f x) = (X : k⟦X⟧) ^ N • y := fun N => by
    induction N with
    | zero => exact fun u => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ N ih =>
      intro u
      obtain ⟨y, hy⟩ := ih (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) u)
      refine ⟨y, ?_⟩
      have hX : Series.endEquiv (X : PowerSeries (Module.End k Z)) =
          algebraMap k⟦X⟧ (Module.End k⟦X⟧ (Series Z)) X := by
        rw [← Series.endEquiv_map_algebraMap, PowerSeries.map_X]
      conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const u]
      simp only [map_add, map_mul, adicEval_X, adicEval_C, PowerSeries.extend_X,
        PowerSeries.extend_C, hX, LinearMap.add_apply, Module.End.mul_apply, map_add, h]
      rw [pow_succ', mul_smul, ← hy, smul_sub, LinearMap.smul_apply, map_smul, Module.End.one_apply,
        Module.algebraMap_end_apply]
      abel
  refine sub_eq_zero.1 (Series.ext (funext fun n => ?_))
  exact (Series.exists_eq_X_pow_smul_iff (k := k) _ (n + 1)).1 (hstep (n + 1) u) n n.lt_succ_self

/-- The pairs of an endomorphism and a series of endomorphisms that a linear map intertwines. -/
def intertwined (f : M →ₗ[k⟦X⟧] Series Z) :
    Subalgebra k (Module.End k⟦X⟧ M × PowerSeries (Module.End k Z)) where
  carrier := {p | ∀ x, f (p.1 x) = Series.endEquiv p.2 (f x)}
  mul_mem' ha hb x := by
    rw [Prod.fst_mul, Prod.snd_mul, Module.End.mul_apply, ha, hb, map_mul, Module.End.mul_apply]
  add_mem' ha hb x := by
    rw [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, ha, hb, map_add,
      LinearMap.add_apply]
  algebraMap_mem' r x := by
    rw [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
      Series.endEquiv_smul, endAlgebra_smul, map_one, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, Module.End.one_apply, Module.End.one_apply]

/-- The tensor product of two maps to formal vectors. -/
def pairSeries (f : M →ₗ[k⟦X⟧] Series Y) (g : N →ₗ[k⟦X⟧] Series Z) :
    M ⊗[k⟦X⟧] N →ₗ[k⟦X⟧] Series (Y ⊗[k] Z) :=
  TensorProduct.lift ((Series.tmulBilin k Y Z).compl₁₂ f g)

/-- For modules of finite rank the tensor product of two isomorphisms is an isomorphism. -/
theorem pairSeries_bijective [Module.Free k⟦X⟧ M] [Module.Finite k⟦X⟧ M] [Module.Free k⟦X⟧ N]
    [Module.Finite k⟦X⟧ N] (f : M ≃ₗ[k⟦X⟧] Series Y) (g : N ≃ₗ[k⟦X⟧] Series Z) :
    Function.Bijective (pairSeries f.toLinearMap g.toLinearMap) := by
  let T := TensorProduct.lift (Series.tmulBilin k Y Z)
  have hT : pairSeries f.toLinearMap g.toLinearMap = T ∘ₗ (TensorProduct.congr f g).toLinearMap :=
    TensorProduct.ext' fun m n => rfl
  have : Module.Free k⟦X⟧ (Series Y ⊗[k⟦X⟧] Series Z) := .of_equiv (TensorProduct.congr f g)
  have : Module.Finite k⟦X⟧ (Series Y ⊗[k⟦X⟧] Series Z) := .equiv (TensorProduct.congr f g)
  rw [hT, LinearMap.coe_comp]
  refine Function.Bijective.comp ⟨(injective_iff_map_eq_zero T).2 fun t ht => ?_, fun s => ?_⟩
    (TensorProduct.congr f g).bijective
  · have h (n : ℕ) (t) (ht : T t = 0) : ∃ r, t = (X : k⟦X⟧) ^ n • r := by
      induction n generalizing t with
      | zero => exact ⟨t, by rw [pow_zero, one_smul]⟩
      | succ n ih =>
        obtain ⟨t', ht'⟩ := Series.exists_eq_constTensor_add_X_smul k t
        rw [ht, Series.coeff_zero, Pi.zero_apply, map_zero, zero_add] at ht'
        rw [ht', map_smul] at ht
        obtain ⟨r, hr⟩ := ih t' (Series.eq_zero_of_X_smul_eq_zero k ht)
        exact ⟨r, by rw [ht', hr, smul_smul, pow_succ']⟩
    exact eq_zero_of_X_pow_smul (k := k) fun n => h n t ht
  · let _ : Module k (Series Y ⊗[k⟦X⟧] Series Z) := Module.compHom _ (C : k →+* k⟦X⟧)
    have : IsScalarTower k k⟦X⟧ (Series Y ⊗[k⟦X⟧] Series Z) := ⟨fun c r v => by
      change (c • r) • v = (C c : k⟦X⟧) • r • v
      rw [PowerSeries.smul_eq_C_mul, mul_smul]⟩
    let u : ℕ → Series Y ⊗[k⟦X⟧] Series Z := fun m => Series.constTensor k Y Z (s.coeff m)
    refine ⟨adicSum k _ u, Series.ext (funext fun n => ?_)⟩
    obtain ⟨r, hr⟩ := adicSum_spec (k := k) u (n + 1)
    rw [sub_eq_iff_eq_add.1 hr, map_add, map_smul, map_sum, Series.coeff_add, Pi.add_apply,
      Series.coeff_X_pow_smul, if_neg n.not_succ_le_self, zero_add, Series.coeff_sum,
      Finset.sum_eq_single n]
    · rw [map_smul, Series.lift_tmulBilin_constTensor, Series.coeff_X_pow_smul, if_pos le_rfl,
        tsub_self, Series.coeff_mk, Pi.single_eq_same]
    · intro m hm hmn
      have := Finset.mem_range.1 hm
      rw [map_smul, Series.lift_tmulBilin_constTensor, Series.coeff_X_pow_smul, if_pos (by omega),
        Series.coeff_mk, Pi.single_eq_of_ne (by omega)]
    · exact fun h => absurd (Finset.self_mem_range_succ n) h

end Series

variable {k : Type u} [Field k] {I : Type} [DecidableEq I] {D : CartanDatum I} {Λ : Type v}
  [AddCommGroup Λ] {R : RootDatum D Λ}

/-- The linear map `f` from a weight representation at parameter one to a topologically free
representation commutes with the actions of the Lie algebra. -/
def IsLieMap (V : WeightRepresentation R (1 : k⟦X⟧ˣ))
    (Y : TopologicallyFreeLieModule k (D.lieAlgebra k)) (f : V.space →ₗ[k⟦X⟧] Series Y.V) : Prop :=
  ∀ x v, f (lieAction V x v) = Y.toEnd x (f v)

/-- Every weight representation at parameter one is topologically free. -/
theorem exists_isLieMap (V : WeightRepresentation R (1 : k⟦X⟧ˣ)) :
    ∃ (Y : TopologicallyFreeLieModule k (D.lieAlgebra k)) (e : V.space ≃ₗ[k⟦X⟧] Series Y.V),
      IsLieMap V Y e := by
  have hbij : Function.Bijective
      (Series.ofFinsupp k (Module.Free.ChooseBasisIndex k⟦X⟧ V.space)) := by
    refine ⟨fun m m' h => Finsupp.ext fun i => PowerSeries.ext fun n => ?_, fun s =>
      ⟨Finsupp.equivFunOnFinite.symm fun i => PowerSeries.mk fun n => s.coeff n i,
        Series.ext (funext fun n => Finsupp.ext fun i => ?_)⟩⟩
    · rw [← Series.coeff_ofFinsupp, h, Series.coeff_ofFinsupp]
    · rw [Series.coeff_ofFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply, PowerSeries.coeff_mk]
  let e := (Module.Free.chooseBasis k⟦X⟧ V.space).repr.trans (LinearEquiv.ofBijective _ hbij)
  refine ⟨{ V := Module.Free.ChooseBasisIndex k⟦X⟧ V.space →₀ k
            toEnd := e.conjRingEquiv.toRingHom.toAddMonoidHom.comp
              (lieAction V).toLinearMap.toAddMonoidHom
            toEnd_smul := fun c x => ?_
            toEnd_lie := fun x y => ?_ }, e, fun x v => ?_⟩
  · change e.conjRingEquiv (lieAction V (c • x)) = C c • e.conjRingEquiv (lieAction V x)
    rw [map_smul, endAlgebra_smul]
    exact LinearMap.ext fun v => map_smul e _ _
  · change e.conjRingEquiv (lieAction V ⁅x, y⁆) =
      e.conjRingEquiv (lieAction V x) * e.conjRingEquiv (lieAction V y) -
        e.conjRingEquiv (lieAction V y) * e.conjRingEquiv (lieAction V x)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
  · exact congrArg (fun w => e (lieAction V x w)) (e.symm_apply_apply v).symm

variable {V W : WeightRepresentation R (1 : k⟦X⟧ˣ)}
  {Y Z : TopologicallyFreeLieModule k (D.lieAlgebra k)} {f : V.space →ₗ[k⟦X⟧] Series Y.V}
  {g : W.space →ₗ[k⟦X⟧] Series Z.V}

/-- A map that commutes with the Lie algebra commutes with its enveloping algebra. -/
theorem IsLieMap.apply_envelopingAction (hf : IsLieMap V Y f)
    (a : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) (v : V.space) :
    f (V.envelopingAction a v) = Series.endEquiv (Y.act a) (f v) :=
  UniversalEnvelopingAlgebra.algHom_mem_of_forall_ι (V.envelopingAction.prod Y.act) (intertwined f)
    (fun x v => by
      rw [AlgHom.prod_apply, envelopingAction, UniversalEnvelopingAlgebra.lift_ι_apply, act_ι,
        ρ_apply, RingEquiv.apply_symm_apply]
      exact hf x v) a v

/-- Series in two legs act alike on the tensor products of weight representations and of
topologically free ones. -/
theorem pairSeries_adicEval (hf : IsLieMap V Y f) (hg : IsLieMap W Z g)
    (u : PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2)) (t : V.space ⊗[k⟦X⟧] W.space) :
    pairSeries f g (adicEval (pairEnvAction V W) u t) =
      Series.endEquiv (actSeries₂ Y Z u) (pairSeries f g t) := by
  refine apply_adicEval (fun a => UniversalEnvelopingAlgebra.tensorPower_algHom_mem
    ((pairEnvAction V W).prod (act₂ Y Z)) (intertwined (pairSeries f g)) (fun i x t => ?_) a) u t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul v w =>
    rw [AlgHom.prod_apply]
    fin_cases i
    · refine (congrArg (pairSeries f g)
        (LinearMap.congr_fun (pairEnvAction_leg V W x).1 (v ⊗ₜ w))).trans ?_
      change Series.tmul k (f (lieAction V x v)) (g w) =
        Series.endEquiv (act₂ Y Z _) (Series.tmul k (f v) (g w))
      rw [Fin.zero_eta, act₂_legι_zero, Series.endEquiv_rTensor_tmul, ρ_apply,
        RingEquiv.apply_symm_apply, hf]
    · refine (congrArg (pairSeries f g)
        (LinearMap.congr_fun (pairEnvAction_leg V W x).2 (v ⊗ₜ w))).trans ?_
      change Series.tmul k (f v) (g (lieAction W x w)) =
        Series.endEquiv (act₂ Y Z _) (Series.tmul k (f v) (g w))
      rw [Fin.mk_one, act₂_legι_one, Series.endEquiv_lTensor_tmul, ρ_apply,
        RingEquiv.apply_symm_apply, hg]

variable [CharZero k] {d : I → kˣ} {τ : EnvelopingTrivialisation D d} (hD : D.IsFiniteType)
  {q : k⟦X⟧ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)

/-- **The deformations of a weight representation and of the topologically free representation are
the same module of the quantum group**: the generators `E` and `F` act alike on both. -/
theorem deform_apply (hf : IsLieMap V Y f) (i : I) (v : V.space) :
    f ((τ.deform V hD hq).E i v) = Series.endEquiv (Hadic.FormalSeries.toPowerSeries
        (((Published5.deformation (trivialisation τ)).obj Y).ρ (E D.a d i))) (f v) ∧
      f ((τ.deform V hD hq).F i v) = Series.endEquiv (Hadic.FormalSeries.toPowerSeries
        (((Published5.deformation (trivialisation τ)).obj Y).ρ (F D.a d i))) (f v) := by
  have h (x : Free I k) : f (τ.symbols V x v) = Series.endEquiv (Hadic.FormalSeries.toPowerSeries
      (((Published5.deformation (trivialisation τ)).obj Y).ρ (mk D.a d (C x)))) (f v) :=
    (apply_adicEval hf.apply_envelopingAction (τ.series x) v).trans
      (congrArg (fun a => Series.endEquiv (PowerSeries.extend Y.act.toRingHom a) (f v))
        ((toPowerSeries_trivialisation τ (C x)).trans (HAdic.extend_apply_C _ _)).symm)
  exact ⟨h (freeE i), h (freeF i)⟩

/-- **The two comparisons of the tensor product of the deformations with the deformation of the
tensor product are the same map.** -/
theorem pairSeries_tensorComparison {F : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}
    (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F))
    (hF : ∀ (i : I) n, Commute (leg (0 : Fin 2) (serreGen D k (.H i)) + leg 1 (serreGen D k (.H i)))
      (PowerSeries.coeff n F.val))
    {Δ : FormalQuantumGroup D.a d →ₐ[k⟦X⟧]
      Hadic.completedTensor k (FormalQuantumGroup D.a d) (FormalQuantumGroup D.a d)}
    (h : IsExchangedComul Δ) (hf : IsLieMap V Y f) (hg : IsLieMap W Z g)
    (t : V.space ⊗[k⟦X⟧] W.space) :
    pairSeries f g ((τ.tensorComparison hD hq hs V W hF).hom.toLinearMap t) =
      Series.ofHom (Published5.deformationTensorIso (isTwistedBy_trivialisation hs h) Y Z).hom.1
        (pairSeries f g t) :=
  pairSeries_adicEval hf hg _ t

end Links5.DeformationFunctor

end
