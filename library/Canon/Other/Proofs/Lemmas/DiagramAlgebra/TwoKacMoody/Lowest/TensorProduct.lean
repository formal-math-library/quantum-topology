import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairUnit
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Representation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Factor

/-!
# The tensor product of two lowest representations

Let the weights of the strands determine their colours. The linear presheaves on the families with
a weight over the quotients by polynomials `a₂` with `a₂ i 0 ≠ 0`, with values in the families of
finite dimension over the quotients by powers `a₁ i` of `X`, carry a representation, the sum of
the actions on values and on arguments.

## Main definitions

* `Canon.KLR.Cyclotomic.valueAction`, `Canon.KLR.Cyclotomic.argumentAction`: the two factors.

## Main statements

* `Canon.KLR.Cyclotomic.lowestTensor_isRepresentation`: the sum is a representation.
-/

noncomputable section

open CategoryTheory Limits Polynomial
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a : I → Polynomial k}

namespace Cyclotomic

section category

/-- The families of finite dimension contain a zero object. -/
instance : HasZeroObject (finiteModules P a).FullSubcategory := by
  let Z : (finiteModules P a).FullSubcategory :=
    ⟨fun n => ModuleCat.of (CyclotomicAlgebra P n a) PUnit.{max u v + 1},
      ⟨0, fun _ _ => inferInstance⟩, fun _ => inferInstance⟩
  refine ⟨⟨Z, fun M => ⟨⟨⟨0⟩, fun f => InducedCategory.hom_ext (funext fun n => ?_)⟩⟩,
    fun M => ⟨⟨⟨0⟩, fun f => InducedCategory.hom_ext (funext fun n => ?_)⟩⟩⟩⟩ <;>
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  · rw [show x = 0 from Subsingleton.elim (α := PUnit.{max u v + 1}) x 0, map_zero, map_zero]
  · exact Subsingleton.elim (α := PUnit.{max u v + 1}) _ _

/-- The componentwise product of two families. -/
def prodFamily (M M' : Modules P a) : Modules P a :=
  fun n => ModuleCat.of (CyclotomicAlgebra P n a) (M n × M' n)

lemma boundedModules_prod {M M' : Modules P a} (h : boundedModules P a M)
    (h' : boundedModules P a M') : boundedModules P a (prodFamily M M') := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨max N N', fun n hn => ?_⟩
  have := hN n (le_of_max_le_left hn)
  have := hN' n (le_of_max_le_right hn)
  exact inferInstanceAs (Subsingleton (M n × M' n))

lemma moduleFinite_prod {M M' : Modules P a} {n : ℕ} (h : Module.Finite k (M n))
    (h' : Module.Finite k (M' n)) : Module.Finite k (prodFamily M M' n) := by
  let incl : prodFamily M M' n →ₗ[k] M n × M' n :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective incl fun _ _ h => h

/-- The biproduct of two families of finite dimension. -/
def finiteBicone (M M' : (finiteModules P a).FullSubcategory) : BinaryBicone M M' where
  pt := ⟨prodFamily M.obj M'.obj, boundedModules_prod M.property.1 M'.property.1,
    fun n => moduleFinite_prod (M.property.2 n) (M'.property.2 n)⟩
  fst := ObjectProperty.homMk fun _ => ModuleCat.ofHom (LinearMap.fst _ _ _)
  snd := ObjectProperty.homMk fun _ => ModuleCat.ofHom (LinearMap.snd _ _ _)
  inl := ObjectProperty.homMk fun _ => ModuleCat.ofHom (LinearMap.inl _ _ _)
  inr := ObjectProperty.homMk fun _ => ModuleCat.ofHom (LinearMap.inr _ _ _)

lemma finiteBicone_total (M M' : (finiteModules P a).FullSubcategory) :
    (finiteBicone M M').fst ≫ (finiteBicone M M').inl +
      (finiteBicone M M').snd ≫ (finiteBicone M M').inr = 𝟙 _ :=
  InducedCategory.hom_ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Prod.ext (add_zero x.1) (zero_add x.2)))

instance : HasBinaryBiproducts (finiteModules P a).FullSubcategory where
  has_binary_biproduct M M' :=
    hasBinaryBiproduct_of_total (finiteBicone M M') (finiteBicone_total M M')

/-- Morphism spaces between families of finite dimension have finite dimension. -/
instance (M M' : (finiteModules P a).FullSubcategory) : FiniteDimensional k (M ⟶ M') := by
  obtain ⟨N, hN⟩ := M.property.1
  have := fun n => M.property.2 n
  have := fun n => M'.property.2 n
  let f : (M ⟶ M') →ₗ[k] (∀ n : Fin N, M.obj n →ₗ[k] M'.obj n) :=
    { toFun := fun φ n => (φ.hom n).hom.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun φ ψ h => InducedCategory.hom_ext (funext fun n => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rcases Nat.lt_or_ge n N with hn | hn
  · exact LinearMap.congr_fun (congrFun h ⟨n, hn⟩) x
  · have := hN n hn
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end category

section weights

variable {X : Type*} [AddCommGroup X] {R : GeneralizedRootDatum D.toGeneralizedCartanMatrix X}
  {lam : X}

/-- The weight of a family is that of an isomorphic one. -/
lemma HasWeight.of_iso {M M' : Modules P a} (e : M ≅ M') {x : X} (h : HasWeight R lam M x) :
    HasWeight R lam M' x where
  weight n := by
    let f := (Pi.isoApp e n).toLinearEquiv
    rcases h.weight n with hs | ⟨μ, hx, hμ⟩
    · exact .inl f.symm.injective.subsingleton
    · refine .inr ⟨μ, hx, fun m => f.symm.injective ?_⟩
      rw [f.symm.map_smul, hμ]
  finite n := by
    have := h.finite n
    exact Module.Finite.equiv ((Pi.isoApp e n).toLinearEquiv.restrictScalars k)
  bounded := by
    obtain ⟨N, hN⟩ := h.bounded
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    exact (Pi.isoApp e n).toLinearEquiv.symm.injective.subsingleton

/-- If weights determine colours, a sum of families of one weight has that weight. -/
lemma HasWeight.prod (hinj : Function.Injective (shiftedWeight R lam)) {M M' : Modules P a}
    {x : X}
    (h : HasWeight R lam M x) (h' : HasWeight R lam M' x) :
    HasWeight R lam (prodFamily M M') x where
  weight n := by
    rcases h.weight n with hs | ⟨μ, hx, hμ⟩ <;> rcases h'.weight n with hs' | ⟨μ', hx', hμ'⟩
    · exact .inl (inferInstanceAs (Subsingleton (M n × M' n)))
    · exact .inr ⟨μ', hx', fun m => Prod.ext (Subsingleton.elim (α := M n) _ _) (hμ' m.2)⟩
    · exact .inr ⟨μ, hx, fun m => Prod.ext (hμ m.1) (Subsingleton.elim (α := M' n) _ _)⟩
    · obtain rfl : μ = μ' := Subtype.ext (hinj (hx.trans hx'.symm))
      exact .inr ⟨μ, hx, fun m => Prod.ext (hμ m.1) (hμ' m.2)⟩
  finite n := moduleFinite_prod (h.finite n) (h'.finite n)
  bounded := boundedModules_prod h.bounded h'.bounded

end weights

section tensor

variable {X : Type*} [AddCommGroup X] (R : GeneralizedRootDatum D.toGeneralizedCartanMatrix X)
  (P : KLRParameters D k) (a₁ a₂ : I → Polynomial k) (lam₂ : X)

/-- The families with a weight. -/
def weightModules : ObjectProperty (Modules P a₂) := fun M => ∃ x, HasWeight R lam₂ M x

variable [∀ n, Module.Finite k (CyclotomicAlgebra P n a₁)]
  [∀ n, Module.Finite k (CyclotomicAlgebra P n a₂)]

/-- The action on the values. -/
abbrev valueAction : TwoKacMoody.Action k (finiteModules P a₁).FullSubcategory I :=
  (lowestAction P a₁).onSubcategory _ finiteModules_lowestAction

/-- The action on the arguments. -/
abbrev argumentAction : TwoKacMoody.Action k (weightModules R P a₂ lam₂).FullSubcategory I :=
  (lowestAction P a₂).onSubcategory _ fun s _ h =>
    match s with
    | pos i => h.elim fun _ h => ⟨_, map_weight_induce i h⟩
    | neg i => h.elim fun _ h => ⟨_, map_weight_restrict i h⟩

variable (lam₁ : X)

/-- The dots of the values are nilpotent. -/
lemma isNilpotent_valueAction_dot (ha₁ : ∀ i, ∃ N, a₁ i = Polynomial.X ^ N) (i : I)
    (M : (finiteModules P a₁).FullSubcategory) :
    IsNilpotent (End.of (((valueAction P a₁).dot i).app M)) := by
  obtain ⟨m, hm⟩ := isNilpotent_dot_app i ha₁ M.property.1
  refine ⟨m, ?_⟩
  rw [← aeval_X (R := k) (End.of _), ← map_pow]
  refine TwoKacMoody.Action.aeval_eq_zero_of_hom _ ?_
  rw [map_pow, aeval_X]
  exact hm

/-- The dots of the arguments are killed by monic polynomials that do not vanish at `0`. -/
lemma exists_aeval_argumentAction_dot (ha₂ : ∀ i, (a₂ i).Monic ∧ (a₂ i).eval 0 ≠ 0) (i : I)
    (N : (weightModules R P a₂ lam₂).FullSubcategory) :
    ∃ ψ : k[X], ψ.Monic ∧ ψ.coeff 0 ≠ 0 ∧
      aeval (End.of (((argumentAction R P a₂ lam₂).dot i).app N)) ψ = 0 := by
  obtain ⟨ψ, h₁, h₂, h₃⟩ :=
    exists_aeval_dot_app_eq_zero i ha₂ (N.property.elim fun _ h => h.bounded)
  exact ⟨ψ, h₁, h₂, TwoKacMoody.Action.aeval_eq_zero_of_hom _ h₃⟩

open TwoKacMoody Action in
/-- The differences of the dots of the two factors are invertible. -/
theorem isIso_dotSub_lowest (ha₁ : ∀ i, ∃ N, a₁ i = Polynomial.X ^ N)
    (ha₂ : ∀ i, (a₂ i).Monic ∧ (a₂ i).eval 0 ≠ 0) (i : I)
    (M : LinearPresheaf k (weightModules R P a₂ lam₂).FullSubcategory
      (finiteModules P a₁).FullSubcategory) :
    IsIso (MixedCrossings.dotSub
      (postAction (weightModules R P a₂ lam₂).FullSubcategory (valueAction P a₁))
      (preAction (finiteModules P a₁).FullSubcategory (argumentAction R P a₂ lam₂)) i M) :=
  isIso_dotSub (isNilpotent_valueAction_dot P a₁ ha₁) (fun i N =>
    isIso_of_aeval_eq_zero (exists_aeval_argumentAction_dot R P a₂ lam₂ ha₂ i N).choose_spec.2.1
      (exists_aeval_argumentAction_dot R P a₂ lam₂ ha₂ i N).choose_spec.2.2) i M

open TwoKacMoody Action in
/-- The sum of the two actions is a representation. -/
theorem lowestTensor_isRepresentation (ha₁ : ∀ i, ∃ N, a₁ i = Polynomial.X ^ N)
    (ha₂ : ∀ i, (a₂ i).Monic ∧ (a₂ i).eval 0 ≠ 0)
    (hlam₁ : ∀ i, R.coroot i lam₁ = -((a₁ i).natDegree : ℤ))
    (hlam₂ : ∀ i, R.coroot i lam₂ = -((a₂ i).natDegree : ℤ))
    (hinj : Function.Injective (shiftedWeight R lam₁)) :
    (sum ((Action.interchange (valueAction P a₁) (argumentAction R P a₂ lam₂)).crossings P.Q
      (isIso_dotSub_lowest R P a₁ a₂ lam₂ ha₁ ha₂))).IsRepresentation R P.Q
      (tensorWeight (fun M => HasWeight R lam₁ M.obj) (fun N => HasWeight R lam₂ N.obj)) := by
  refine ((lowest_isRepresentation P a₁ hlam₁
      (fun i => by obtain ⟨N, h⟩ := ha₁ i; rw [h]; exact monic_X_pow N)).onSubcategory _ _
    ).tensor_crossings ((lowest_isRepresentation P a₂ hlam₂ fun i => (ha₂ i).1).onSubcategory _ _)
    ((lowest_isQuiverHecke P a₁).onSubcategory _ _)
    ((lowest_isQuiverHecke P a₂).onSubcategory _ _)
    P.Q_swap P.Q_self (fun _ _ h => exists_isUnit_coeff_pure P h) (fun N => N.property)
    (fun e h => h.of_iso ((finiteModules P a₁).ι.mapIso e)) (fun {M M' _} h h' => ?_)
    (fun i M => ⟨InducedCategory.hom_ext (lowest_zigzag_pos i M.obj),
      InducedCategory.hom_ext (lowest_zigzag_neg i M.obj)⟩)
    (isNilpotent_valueAction_dot P a₁ ha₁) (exists_aeval_argumentAction_dot R P a₂ lam₂ ha₂) _
  exact (h.prod hinj h').of_iso ((finiteModules P a₁).ι.mapIso
    (biprod.uniqueUpToIso M M'
      (isBinaryBilimitOfTotal (finiteBicone M M') (finiteBicone_total M M'))))

end tensor

end Cyclotomic

end Canon.KLR

end
