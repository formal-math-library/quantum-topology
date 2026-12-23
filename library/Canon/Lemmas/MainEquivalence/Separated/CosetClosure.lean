/-
The closure of a coset of a subgroup in a torsor over a Dedekind domain.
-/
import Canon.Lemmas.MainEquivalence.Separated.CosetMap
import Canon.Lemmas.MainEquivalence.Separated.ReducedExtension
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# The closure of a coset

Let `T` be a torsor over `S` and `x` a point of `T` over a field that contains `S`.  Suppose that
every point of `T` over this field at which the functions vanish that vanish on the coset of `x` is
a point of the coset.  Then the closure of the coset in `T` is a reduction of `T` to the subgroup
wherever it is flat: two of its points over one point of the base differ by a point of the subgroup.

## Main results

* `MainEquivalence.flat_quotient_cosetMap`: over a Dedekind domain the closure is flat.
* `MainEquivalence.apply_eq_zero_of_act_eq`: translations of the closure lie in the subgroup.
-/

noncomputable section

open HopfAlgebra LanglandsSpectral TensorProduct WithConv

universe u

namespace MainEquivalence

section Double

variable {k : Type u} [Field k] {S : Type u} [CommRing S] [Algebra k S] {H' : Type u} [CommRing H']
  [Algebra k H'] {L : Type u} [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
  {N : Type u} [CommRing N] [Algebra S N]

/-- Two points of a family over a subgroup. -/
private def doublePoint (f : N →ₐ[S] L ⊗[k] H') : N ⊗[S] N →ₐ[S] (L ⊗[k] H') ⊗[k] H' :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : L ⊗[k] H' →ₐ[S] (L ⊗[k] H') ⊗[k] H').comp f)
    ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : L →ₐ[S] L ⊗[k] H')
      (AlgHom.id k H') : L ⊗[k] H' →ₐ[S] (L ⊗[k] H') ⊗[k] H').comp f) fun _ _ => Commute.all _ _

/-- The first point. -/
private theorem doublePoint_tmul_one (f : N →ₐ[S] L ⊗[k] H') (n : N) :
    doublePoint f (n ⊗ₜ 1) = f n ⊗ₜ 1 := by
  simp [doublePoint]

/-- The second point. -/
private theorem doublePoint_one_tmul (f : N →ₐ[S] L ⊗[k] H') (n : N) :
    doublePoint f (1 ⊗ₜ n) = Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : L →ₐ[S] L ⊗[k] H') (AlgHom.id k H') (f n) := by
  rw [doublePoint, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem injective_doublePoint [Algebra k N] [IsScalarTower k S N] [Module.Flat S N]
    {f : N →ₐ[S] L ⊗[k] H'} (hf : Function.Injective f)
    (hinj : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId L (L ⊗[k] H')) f
      fun _ _ => Commute.all _ _ : L ⊗[S] N →ₐ[L] L ⊗[k] H')) :
    Function.Injective (doublePoint f) := by
  let F₁ : N ⊗[S] N →ₗ[S] N ⊗[S] (L ⊗[k] H') := f.toLinearMap.lTensor N
  have h₁ : Function.Injective F₁ := Module.Flat.lTensor_preserves_injective_linearMap _ hf
  let F₂ := (TensorProduct.AlgebraTensorModule.assoc k S S N L H').symm
  let g : L ⊗[S] N →ₐ[L] L ⊗[k] H' := Algebra.TensorProduct.lift (Algebra.ofId L (L ⊗[k] H')) f
    fun _ _ => Commute.all _ _
  let ψ : N ⊗[S] L →ₗ[k] L ⊗[k] H' := (g.toLinearMap.restrictScalars k) ∘ₗ
    ((TensorProduct.comm S N L).toLinearMap.restrictScalars k)
  have hψ : Function.Injective ψ := hinj.comp (TensorProduct.comm S N L).injective
  have h₃ : Function.Injective (ψ.rTensor H') :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hψ
  have key : ∀ z, doublePoint f z = ψ.rTensor H' (F₂ (F₁ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul n n' =>
      show doublePoint f (n ⊗ₜ n') = ψ.rTensor H' (F₂ (n ⊗ₜ f n'))
      rw [doublePoint, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply]
      induction f n' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, mul_add, tmul_add, ha, hb]
      | tmul l h =>
        have e : F₂ (n ⊗ₜ[S] (l ⊗ₜ[k] h)) = (n ⊗ₜ[S] l) ⊗ₜ[k] h := rfl
        rw [e]
        simp [ψ, g, Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  intro a b hab
  rw [key, key] at hab
  exact h₁ (F₂.injective (h₃ hab))

end Double

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u} [CommRing S]
  [Algebra k S] {T : AffineTorsor k H S} {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'}

/-- Translations between points that are translates of one point by a subgroup lie in the
subgroup. -/
private theorem apply_eq_zero_of_comp_eq {Q M : Type*} [CommRing Q] [Algebra k Q] [CommRing M]
    [Algebra k M] {Θ : Q →ₐ[k] M} (hΘ : Function.Injective Θ) {P₁ P₂ : T.A →ₐ[k] Q}
    {l : T.A →ₐ[k] M} {i₁ i₂ : H' →ₐ[k] M}
    (e₁ : Θ.comp P₁ = T.isAlgebraCoaction.act l (toConv (i₁.comp (π : H →ₐ[k] H'))))
    (e₂ : Θ.comp P₂ = T.isAlgebraCoaction.act l (toConv (i₂.comp (π : H →ₐ[k] H'))))
    {u : WithConv (H →ₐ[k] Q)} (hu : T.isAlgebraCoaction.act P₁ u = P₂) {a : H} (ha : π a = 0) :
    u.ofConv a = 0 := by
  have hr : ∀ f : WithConv (H' →ₐ[k] M), ∃ f', f * f' = 1 := fun f => by
    have h := comp_antipode_mul f
    have h' := comp_antipode_mul (toConv (f.ofConv.comp (antipodeAlgHom k H')))
    rw [left_inv_eq_right_inv h' h] at h'
    exact ⟨_, h'⟩
  obtain ⟨i₁', hi⟩ := hr (toConv i₁)
  have hw : toConv (Θ.comp u.ofConv) =
      toConv ((i₁' * toConv i₂).ofConv.comp (π : H →ₐ[k] H')) := by
    refine (T.isTorsor.existsUnique_act_eq (Θ.comp P₁) (Θ.comp P₂) fun s => ?_).unique ?_ ?_
    · rw [e₁, e₂]
      exact (T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver _ _ s).trans
        (T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver _ _ s).symm
    · rw [← T.isAlgebraCoaction.comp_act, hu]
    · rw [e₁, e₂, T.isAlgebraCoaction.act_act]
      refine congrArg _ (WithConv.ofConv_injective ?_)
      refine (AlgHom.convMul_comp_bialgHom_distrib (toConv i₁) (i₁' * toConv i₂) π).symm.trans ?_
      rw [← mul_assoc, hi, one_mul]
  refine hΘ ((DFunLike.congr_fun (congrArg WithConv.ofConv hw) a).trans ?_)
  show (i₁' * toConv i₂).ofConv (π a) = Θ 0
  rw [ha, map_zero, map_zero]

variable {L : Type u} [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L] {x : T.A →ₐ[S] L}

variable (π x) in
/-- The functions on the closure of a coset over a field that contains the base. -/
private def cosetBaseChange :
    L ⊗[S] (T.A ⧸ RingHom.ker (cosetMap π x)) →ₐ[L] L ⊗[k] H' :=
  Algebra.TensorProduct.lift (Algebra.ofId L (L ⊗[k] H')) (Ideal.kerLiftAlg (cosetMap π x))
    fun _ _ => Commute.all _ _

section Closure

variable [IsAlgClosed L] [IsReduced (L ⊗[k] H')] [Algebra.FiniteType S T.A] [CharZero S]
  (hL : Function.Injective (algebraMap S L))
  (h : ∀ g : WithConv (H →ₐ[k] L), (∀ a, cosetMap π x a = 0 →
    T.isAlgebraCoaction.act (x.restrictScalars k) g a = 0) →
      ∃ v : H' →ₐ[k] L, g = toConv (v.comp (π : H →ₐ[k] H')))

include hL h in
/-- Over a field that contains the base the closure of a coset is the coset. -/
private theorem injective_cosetBaseChange : Function.Injective (cosetBaseChange π x) := by
  have : IsReduced (T.A ⧸ RingHom.ker (cosetMap π x)) :=
    isReduced_of_injective (Ideal.kerLiftAlg (cosetMap π x)) (Ideal.kerLiftAlg_injective _)
  have := isReduced_tensorProduct_of_injective (N := T.A ⧸ RingHom.ker (cosetMap π x)) hL
  refine (injective_iff_map_eq_zero _).2 fun f hf => IsNilpotent.eq_zero
    (isNilpotent_of_forall_algHom (S := L) L Function.injective_id fun y => ?_)
  let z : T.A →ₐ[S] L := ((y.restrictScalars S).comp Algebra.TensorProduct.includeRight).comp
    (Ideal.Quotient.mkₐ S (RingHom.ker (cosetMap π x)))
  obtain ⟨g, hg, -⟩ := T.isTorsor.existsUnique_act_eq (x.restrictScalars k) (z.restrictScalars k)
    fun s => (x.commutes s).trans (z.commutes s).symm
  obtain ⟨v, rfl⟩ := h g fun b hb => by
    rw [hg]
    show y (1 ⊗ₜ Ideal.Quotient.mk _ b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 hb), tmul_zero, map_zero]
  let ev : L ⊗[k] H' →ₐ[L] L := Algebra.TensorProduct.lift (AlgHom.id L L) v
    fun _ _ => Commute.all _ _
  have key : ev.comp (cosetBaseChange π x) = y := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun l =>
      (AlgHom.commutes _ l).trans (AlgHom.commutes _ l).symm) (AlgHom.ext fun n => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective n
    have e := DFunLike.congr_fun (comp_cosetMap π x (ev.restrictScalars k)) a
    have e₁ : (ev.restrictScalars k).comp Algebra.TensorProduct.includeLeft = AlgHom.id k L :=
      AlgHom.ext fun l => by simp [ev]
    have e₂ : (ev.restrictScalars k).comp Algebra.TensorProduct.includeRight = v :=
      AlgHom.ext fun l => by simp [ev]
    rw [e₁, e₂, AlgHom.id_comp, hg] at e
    refine Eq.trans ?_ e
    simp [cosetBaseChange, ← Algebra.TensorProduct.one_def]
  rw [← key, AlgHom.comp_apply, hf, map_zero]

variable [Module.Flat S (T.A ⧸ RingHom.ker (cosetMap π x))]

include hL h in
/-- **Translations between points of the closure of a coset lie in the subgroup.** -/
theorem apply_eq_zero_of_act_eq {B : Type*} [CommRing B] [Algebra k B] {X₁ X₂ : T.A →ₐ[k] B}
    (h₁ : ∀ a, cosetMap π x a = 0 → X₁ a = 0) (h₂ : ∀ a, cosetMap π x a = 0 → X₂ a = 0)
    (h₁₂ : ∀ s, X₁ (algebraMap S T.A s) = X₂ (algebraMap S T.A s)) {g : WithConv (H →ₐ[k] B)}
    (hg : T.isAlgebraCoaction.act X₁ g = X₂) {a : H} (ha : π a = 0) : g.ofConv a = 0 := by
  let N := T.A ⧸ RingHom.ker (cosetMap π x)
  let P₁ : T.A →ₐ[k] N ⊗[S] N := ((Algebra.TensorProduct.includeLeft : N →ₐ[S] N ⊗[S] N).comp
    (Ideal.Quotient.mkₐ S (RingHom.ker (cosetMap π x)))).restrictScalars k
  let P₂ : T.A →ₐ[k] N ⊗[S] N := ((Algebra.TensorProduct.includeRight : N →ₐ[S] N ⊗[S] N).comp
    (Ideal.Quotient.mkₐ S (RingHom.ker (cosetMap π x)))).restrictScalars k
  obtain ⟨u, hu, -⟩ := T.isTorsor.existsUnique_act_eq P₁ P₂ fun s =>
    (AlgHom.commutes ((Algebra.TensorProduct.includeLeft : N →ₐ[S] N ⊗[S] N).comp
      (Ideal.Quotient.mkₐ S (RingHom.ker (cosetMap π x)))) s).trans
      (AlgHom.commutes ((Algebra.TensorProduct.includeRight : N →ₐ[S] N ⊗[S] N).comp
        (Ideal.Quotient.mkₐ S (RingHom.ker (cosetMap π x)))) s).symm
  let f₁ : L ⊗[k] H' →ₐ[k] (L ⊗[k] H') ⊗[k] H' := Algebra.TensorProduct.includeLeft
  let f₂ : L ⊗[k] H' →ₐ[k] (L ⊗[k] H') ⊗[k] H' := Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] H') (AlgHom.id k H')
  have hf : f₂.comp Algebra.TensorProduct.includeLeft =
      f₁.comp Algebra.TensorProduct.includeLeft := AlgHom.ext fun l => by simp [f₁, f₂]
  have e₁ := comp_cosetMap π x f₁
  have e₂ := comp_cosetMap π x f₂
  rw [hf] at e₂
  have hu0 : u.ofConv a = 0 := by
    refine apply_eq_zero_of_comp_eq
      (Θ := (doublePoint (Ideal.kerLiftAlg (cosetMap π x))).restrictScalars k)
      (injective_doublePoint (Ideal.kerLiftAlg_injective _) (injective_cosetBaseChange hL h))
      (Eq.trans ?_ e₁) (Eq.trans ?_ e₂) hu ha
    · exact AlgHom.ext fun b => doublePoint_tmul_one _ _
    · exact AlgHom.ext fun b => doublePoint_one_tmul _ _
  let _ : Algebra S B := (X₁.toRingHom.comp (algebraMap S T.A)).toAlgebra
  have : IsScalarTower k S B := .of_algebraMap_eq fun c => by
    show algebraMap k B c = X₁ (algebraMap S T.A (algebraMap k S c))
    rw [← IsScalarTower.algebraMap_apply, X₁.commutes]
  let Y₁ : T.A →ₐ[S] B := { X₁.toRingHom with commutes' := fun _ => rfl }
  let Y₂ : T.A →ₐ[S] B := { X₂.toRingHom with commutes' := fun s => (h₁₂ s).symm }
  let θ : N ⊗[S] N →ₐ[k] B := (Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ (RingHom.ker (cosetMap π x)) Y₁ fun a ha => h₁ a ha)
    (Ideal.Quotient.liftₐ (RingHom.ker (cosetMap π x)) Y₂ fun a ha => h₂ a ha)
    fun _ _ => Commute.all _ _).restrictScalars k
  have hθ₁ : θ.comp P₁ = X₁ := AlgHom.ext fun b => by
    show θ (Ideal.Quotient.mk _ b ⊗ₜ 1) = X₁ b
    simp [θ, Y₁]
  have hθ₂ : θ.comp P₂ = X₂ := AlgHom.ext fun b => by
    show θ (1 ⊗ₜ Ideal.Quotient.mk _ b) = X₂ b
    simp [θ, Y₂]
  have hgu : g = toConv (θ.comp u.ofConv) := by
    refine (T.isTorsor.existsUnique_act_eq X₁ X₂ h₁₂).unique hg ?_
    rw [← hθ₁, ← T.isAlgebraCoaction.comp_act, hu, hθ₂]
  rw [hgu]
  exact (congrArg θ hu0).trans (map_zero θ)

end Closure

variable (π x) in
/-- **The closure of a coset over a Dedekind domain is flat.** -/
theorem flat_quotient_cosetMap [IsDedekindDomain S] (hL : Function.Injective (algebraMap S L)) :
    Module.Flat S (T.A ⧸ RingHom.ker (cosetMap π x)) := by
  refine IsDedekindDomain.flat_iff_torsion_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun n hn => ?_)
  obtain ⟨s, hs⟩ := hn
  refine Ideal.kerLiftAlg_injective (cosetMap π x) ?_
  have hu : IsUnit (algebraMap S L s) := isUnit_iff_ne_zero.2 fun h =>
    nonZeroDivisors.coe_ne_zero s (hL (h.trans (map_zero _).symm))
  have h0 := congrArg (Ideal.kerLiftAlg (cosetMap π x)) hs
  rw [Submonoid.smul_def, map_smul, map_zero, ← algebraMap_smul L] at h0
  rw [map_zero]
  exact hu.smul_eq_zero.1 h0

end MainEquivalence
