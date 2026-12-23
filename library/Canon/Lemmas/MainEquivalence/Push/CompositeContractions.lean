import Canon.Lemmas.MainEquivalence.Push.Composites
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Push.TypeDegree

/-!
# Sums of dominant cocharacters

Contractions of an affine group are known from their cocharacters. So the composite of two of them
is the one for the product of the cocharacters, if these commute. For instance the contractions of a
Borel subgroup for dominant cocharacters `l` and `l'` of a torus compose to that for `l + l'`.

## Main results

* `MainEquivalence.Contraction.isComposite`: composites of contractions of affine groups.
* `MainEquivalence.Contraction.isComposite_of_add`: sums of cocharacters of a torus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands WithConv
open scoped TensorProduct MonObj

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Maps from the product of the affine line and an affine scheme to an affine scheme agree if they
do so on invertible parameters. -/
theorem hom_ext_lineUnits {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {f f' : lineMonoid k ⊗ (Spec (.of A)).asOver (Spec (.of k)) ⟶ (Spec (.of B)).asOver _}
    (h : ∀ {V : Over (Spec (CommRingCat.of k))} (u : V ⟶ lineUnits k) (p),
      lift (u ≫ lineUnitsInclusion k) p ≫ f = lift (u ≫ lineUnitsInclusion k) p ≫ f') : f = f' := by
  let e := specTensorIso (k := k) (AddMonoidAlgebra k ℕ) A
  let j : AddMonoidAlgebra k ℕ →ₐ[k] AddMonoidAlgebra k ℤ :=
    AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ)
  let i : AddMonoidAlgebra k ℕ ⊗[k] A →ₐ[k] AddMonoidAlgebra k ℤ ⊗[k] A :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp j)
      Algebra.TensorProduct.includeRight fun _ _ => Commute.all _ _
  have hi : Function.Injective i := by
    have h : i.toLinearMap = j.toLinearMap.rTensor A := by
      ext
      simp [i]
    have hj : Function.Injective j := AddMonoidAlgebra.mapDomain_injective Nat.cast_injective
    exact fun x y hxy => Module.Flat.rTensor_preserves_injective_linearMap (M := A) j.toLinearMap hj
      ((LinearMap.congr_fun h x).symm.trans (Eq.trans hxy (LinearMap.congr_fun h y)))
  have key : algHomEquivSpec i ≫ e.hom = lift (algHomEquivSpec
      (Algebra.TensorProduct.includeLeft : AddMonoidAlgebra k ℤ →ₐ[k] _ ⊗[k] A) ≫
        lineUnitsInclusion k) (algHomEquivSpec Algebra.TensorProduct.includeRight) :=
    (algHomEquivSpec_lift_comp_specTensorIso _ _).trans
      (congrArg (lift · _) (algHomEquivSpec_comp _ _))
  obtain ⟨g, hg⟩ := algHomEquivSpec.surjective (e.hom ≫ f)
  obtain ⟨g', hg'⟩ := algHomEquivSpec.surjective (e.hom ≫ f')
  rw [← cancel_epi e.hom, ← hg, ← hg']
  refine congrArg algHomEquivSpec (AlgHom.ext fun a => hi ?_)
  refine DFunLike.congr_fun (f := i.comp g) (g := i.comp g') (algHomEquivSpec.injective ?_) a
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp, hg, hg', reassoc_of% key, reassoc_of% key, h]

/-- **Composites of contractions** of an affine group whose cocharacters commute. -/
theorem Contraction.isComposite {H : Type u} [CommRing H] [HopfAlgebra k H]
    {c₁ c c₀ : Contraction ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : c₁.cocharacter = c.cocharacter * c₀.cocharacter)
    (h' : ∀ {V : Over (Spec (CommRingCat.of k))} (u v : V ⟶ lineUnits k),
      Commute (u ≫ c.cocharacter) (v ≫ c₀.cocharacter)) : c₁.IsComposite c c₀ where
  cocharacter_eq := h
  act_eq a p := by
    have e : c₁.act = lift (fst _ _) c.act ≫ c₀.act := hom_ext_lineUnits fun u p => by
      have e₁ := (h' u u).eq
      rw [comp_lift_assoc, lift_fst, c₁.units_act, c.units_act, c₀.units_act, h, MonObj.comp_mul,
        e₁]
      simp [mul_assoc]
    rw [e, comp_lift_assoc, lift_fst]
  act_cocharacter a u := by
    have e : lift (fst (lineMonoid k) (lineUnits k)) (snd _ _ ≫ c.cocharacter) ≫ c₀.act =
        snd _ _ ≫ c.cocharacter := hom_ext_lineUnits fun v u => by
      rw [comp_lift_assoc, lift_fst, lift_snd_assoc, c₀.units_act, ← (h' u v).eq,
        mul_inv_cancel_right]
    have e' := lift a u ≫= e
    rwa [comp_lift_assoc, lift_fst, lift_snd_assoc] at e'

/-- Homomorphisms to a group that are products on functions. -/
theorem groupMap_eq_mul {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
    {f f₁ f₂ : A →ₐc[k] B} (h : (f : A →ₐ[k] B) = (toConv (f₁ : A →ₐ[k] B) * toConv
      (f₂ : A →ₐ[k] B)).ofConv) : groupMap f = groupMap f₁ * groupMap f₂ :=
  (congrArg algHomEquivSpec h).trans (algHomEquivSpec_mul _ _)

/-- Sums of cocharacters of a torus. -/
theorem groupMap_add {Λ : Type u} [AddCommGroup Λ] (l l₀ : Λ →+ ℤ) :
    groupMap (AddMonoidAlgebra.mapDomainBialgHom k (l + l₀)) =
      groupMap (AddMonoidAlgebra.mapDomainBialgHom k l) *
        groupMap (AddMonoidAlgebra.mapDomainBialgHom k l₀) := by
  refine groupMap_eq_mul (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))
  have h (l : Λ →+ ℤ) := AddMonoidAlgebra.mapDomainBialgHom_single (R := k) l x 1
  have e : AddMonoidAlgebra.single (l x + l₀ x) (1 : k) =
      AddMonoidAlgebra.single (l x) 1 * AddMonoidAlgebra.single (l₀ x) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
    TensorProduct.map_tmul]
  refine (h (l + l₀)).trans (e.trans ?_)
  rw [← h l, ← h l₀]
  rfl

/-- **Sums of cocharacters of a torus** contract by composites. -/
theorem Contraction.isComposite_of_add {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
    [AddCommGroup Λ] {r : H →ₐc[k] AddMonoidAlgebra k Λ} {l l₀ : Λ →+ ℤ}
    {c₁ c c₀ : Contraction ((Spec (.of H)).asOver (Spec (.of k)))}
    (hc : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp r))
    (hc₀ : c₀.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l₀).comp r))
    (hc₁ : c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k (l + l₀)).comp r)) :
    c₁.IsComposite c c₀ := by
  refine isComposite ?_ fun u v => ?_
  · rw [hc, hc₀, hc₁, ← groupMap_comp, ← groupMap_comp, ← groupMap_comp, groupMap_add,
      MonObj.mul_comp]
  · rw [hc, hc₀, ← groupMap_comp, ← groupMap_comp, ← Category.assoc, ← Category.assoc,
      commute_iff_eq, ← MonObj.mul_comp, mul_comm, MonObj.mul_comp]

end MainEquivalence

end
