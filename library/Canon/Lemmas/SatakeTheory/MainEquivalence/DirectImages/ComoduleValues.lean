import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.EquivariantObject
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Values of equivariant objects are comodules

A linear functor that keeps coproducts takes an equivariant object to a comodule of the group, and
the rows of the object that transform by a comatrix to the rows of values.

## Main definitions and results

* `SatakeTheory.MainEquivalence.rightComoduleOfOperators`: comodules from the action of functionals.
* `SatakeTheory.MainEquivalence.EquivariantObject.exists_rightComodule`: the comodule.
* `SatakeTheory.MainEquivalence.EquivariantObject.bijOn_rowObject`: the rows.
-/

noncomputable section

universe u w

open CategoryTheory Limits TensorProduct Coalgebra HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]

section Functionals

variable {A M : Type*} [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]

/-- Functionals separate the elements of a product. -/
private theorem ext_rid {y z : M ⊗[k] A} (h : ∀ ξ : A →ₗ[k] k,
    TensorProduct.rid k M (ξ.lTensor M y) = TensorProduct.rid k M (ξ.lTensor M z)) : y = z :=
  sub_eq_zero.1 (FDComod.eq_zero_of_forall_rid_lTensor_eq_zero _ fun ξ => by
    rw [map_sub, sub_eq_zero]
    exact (TensorProduct.rid k M).injective (h ξ))

variable [Coalgebra k A]

/-- **Comodules from operators**: a map to the functions on a monoid is a coaction if the
functionals on the functions act. -/
def rightComoduleOfOperators (σ : M →ₗ[k] M ⊗[k] A)
    (h : ∀ x, TensorProduct.rid k M (counit.lTensor M (σ x)) = x)
    (h' : ∀ (ξ η : A →ₗ[k] k) (x : M),
      TensorProduct.rid k M (ξ.lTensor M (σ (TensorProduct.rid k M (η.lTensor M (σ x))))) =
        TensorProduct.rid k M ((LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η ∘ₗ comul).lTensor M
          (σ x))) : RightComodule k A M where
  coact := σ
  coassoc := by
    refine LinearMap.ext fun x => (TensorProduct.assoc k M A A).symm.injective
      (ext_rid fun η => ext_rid fun ξ => ?_)
    have h₁ : LinearMap.mul' k k ∘ₗ TensorProduct.map ξ η =
        ξ ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ η.lTensor A :=
      TensorProduct.ext' fun x y => by simp [mul_comm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [RightComodule.rid_lTensor_rTensor, h', RightComodule.rid_lTensor_tensor,
      LinearEquiv.apply_symm_apply, ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc,
      LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply]
  coact_counit := LinearMap.ext h

end Functionals

section Multiples

variable {Y Y' : C} (f : Y ⟶ Y') (s : H →ₐ[k] End Y') (G : C ⥤ ModuleCat.{w} k) [G.Additive]
  [G.Linear k]

/-- The multiples of the values of a map under a functor. -/
def valueMultiples : G.obj Y ⊗[k] H →ₗ[k] G.obj Y' :=
  TensorProduct.lift ((ModuleCat.homLinearEquiv (S := k)).toLinearMap ∘ₗ G.mapLinearMap k ∘ₗ
    Linear.leftComp k Y' f ∘ₗ s.toLinearMap).flip

variable {f s} in
/-- **Values of free extensions** are free extensions. -/
theorem IsFreeExtension.bijective_valueMultiples (h : IsFreeExtension f s)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] :
    Function.Bijective (valueMultiples f s G) := by
  classical
  let b := Module.Free.chooseBasis k H
  obtain ⟨hb⟩ := h _ b
  let hG := isColimitCofanMkObjOfIsColimit G _ _ hb
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz =>
      (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun j => ?_)
    let p := Cofan.IsColimit.desc hG fun i => if i = j then 𝟙 (G.obj Y) else 0
    have hp : p.hom ∘ₗ valueMultiples f s G =
        Finsupp.lapply j ∘ₗ (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap := by
      refine TensorProduct.ext (LinearMap.ext fun x => b.ext fun i => ?_)
      refine (congrArg (fun g => g.hom x) (Cofan.IsColimit.fac hG
        (fun i => if i = j then 𝟙 (G.obj Y) else 0) i)).trans ?_
      obtain rfl | hij := eq_or_ne i j <;> simp [*]
    exact (LinearMap.congr_fun hp z).symm.trans ((congrArg p.hom hz).trans (map_zero _))
  · have h : ModuleCat.ofHom (LinearMap.range (valueMultiples f s G)).mkQ = 0 :=
      Cofan.IsColimit.hom_ext hG _ _ fun j => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (Submodule.Quotient.mk_eq_zero _).2 ⟨x ⊗ₜ b j, rfl⟩)
    rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
    exact congrArg ModuleCat.Hom.hom h

end Multiples

namespace EquivariantObject

variable {ρ : B →ₐ[k] B ⊗[k] H} (X : EquivariantObject ρ C) (G : C ⥤ ModuleCat.{w} k) [G.Additive]

/-- **Values of equivariant objects are comodules**: a linear functor that keeps coproducts takes an
equivariant object to a comodule with a compatible action of `B`. -/
theorem exists_rightComodule [G.Linear k]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] :
    ∃ σ : RightComodule k H (G.obj X.obj),
      (∀ b x, σ.coact (X.action G b x) = TensorProduct.map₂ (X.action G).toLinearMap
        (LinearMap.mul k H) (ρ b) (σ.coact x)) ∧
      ∀ {ξ : H →ₗ[k] k} {κ : X.functions ⟶ X.obj},
        (∀ h, X.const ≫ (X.scalar₁ (1 ⊗ₜ h)).asHom ≫ κ = ξ h • 𝟙 _) →
          ∀ x, G.map (X.act ≫ κ) x = TensorProduct.rid k _ (ξ.lTensor _ (σ.coact x)) := by
  let s : H →ₐ[k] End X.functions := X.scalar₁.comp Algebra.TensorProduct.includeRight
  let m := LinearEquiv.ofBijective (valueMultiples X.const s G)
    (X.isFreeExtension.bijective_valueMultiples G)
  let σ : G.obj X.obj →ₗ[k] G.obj X.obj ⊗[k] H := m.symm.toLinearMap ∘ₗ (G.map X.act).hom
  have hσ (x : G.obj X.obj) : m (σ x) = G.map X.act x := m.apply_symm_apply _
  have hκ {ξ : H →ₗ[k] k} {κ : X.functions ⟶ X.obj}
      (hκ : ∀ h, X.const ≫ (X.scalar₁ (1 ⊗ₜ h)).asHom ≫ κ = ξ h • 𝟙 _) (x : G.obj X.obj) :
      G.map (X.act ≫ κ) x = TensorProduct.rid k _ (ξ.lTensor _ (σ x)) := by
    have h (y : G.obj X.obj ⊗[k] H) : G.map κ (m y) = TensorProduct.rid k _ (ξ.lTensor _ y) := by
      induction y with
      | zero => simp
      | tmul x h =>
        change (G.map (X.const ≫ (s h).asHom) ≫ G.map κ) x = _
        rw [← G.map_comp, Category.assoc,
          show X.const ≫ (s h).asHom ≫ κ = ξ h • 𝟙 _ from hκ h, G.map_smul, G.map_id]
        rfl
      | add y z hy hz => simp only [map_add, hy, hz]
    rw [G.map_comp, ModuleCat.comp_apply, ← hσ, h]
  obtain ⟨T, hT, hT₁, hT₂⟩ := X.exists_operators
  have hT' (ξ : H →ₗ[k] k) (x : G.obj X.obj) :
      G.map (T ξ) x = TensorProduct.rid k _ (ξ.lTensor _ (σ x)) := by
    obtain ⟨κ, h, h'⟩ := hT ξ
    rw [h', hκ h]
  refine ⟨rightComoduleOfOperators σ (fun x => ?_) fun ξ η x => ?_, fun b x => ?_, hκ⟩
  · rw [← hT', hT₁, G.map_id]
    rfl
  · rw [← hT', ← hT', ← hT', ← hT₂, G.map_comp]
    rfl
  · have h (w : B ⊗[k] H) (y : G.obj X.obj ⊗[k] H) :
        m (TensorProduct.map₂ (X.action G).toLinearMap (LinearMap.mul k H) w y) =
          G.map (X.scalar₁ w).asHom (m y) := by
      induction w with
      | zero => simp
      | add w w' hw hw' =>
        have h₁ : G.map (X.scalar₁ (w + w')).asHom =
            G.map (X.scalar₁ w).asHom + G.map (X.scalar₁ w').asHom := by
          rw [map_add]
          exact G.map_add
        rw [h₁, map_add, LinearMap.add_apply, map_add, hw, hw']
        rfl
      | tmul b h =>
        induction y with
        | zero => simp
        | add y z hy hz => simp only [map_add, hy, hz]
        | tmul x g =>
          have h₂ : (X.scalar b).asHom ≫ X.const ≫ (s (h * g)).asHom =
              (X.const ≫ (s g).asHom) ≫ (X.scalar₁ (b ⊗ₜ h)).asHom := by
            rw [reassoc_of% (X.const_semilinear b), Category.assoc]
            refine congrArg (X.const ≫ ·) ?_
            refine (map_mul X.scalar₁ (1 ⊗ₜ (h * g)) (b ⊗ₜ 1)).symm.trans
              (Eq.trans ?_ (map_mul X.scalar₁ (b ⊗ₜ h) (1 ⊗ₜ g)))
            simp
          change G.map (X.const ≫ (s (h * g)).asHom) (G.map (X.scalar b).asHom x) =
            G.map _ (G.map _ x)
          rw [← ModuleCat.comp_apply, ← G.map_comp, h₂, G.map_comp]
          rfl
    refine m.injective ((hσ _).trans ?_)
    change _ = m (TensorProduct.map₂ (X.action G).toLinearMap (LinearMap.mul k H) (ρ b) (σ x))
    rw [h, hσ, ← ModuleCat.comp_apply, ← G.map_comp, ← X.act_semilinear, G.map_comp]
    rfl

/-- **Values of the rows for a comatrix** are the rows of values. -/
theorem bijOn_rowObject {σ : RightComodule k H (G.obj X.obj)}
    {T : (H →ₗ[k] k) →ₗ[k] (X.obj ⟶ X.obj)}
    (hT : ∀ ξ x, G.map (T ξ) x = TensorProduct.rid k _ (ξ.lTensor _ (σ.coact x)))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) [HasFiniteBiproducts C] {E : C}
    {ι : E ⟶ ⨁ fun _ : Fin n => X.obj} {π : (⨁ fun _ : Fin n => X.obj) ⟶ E} (h : ι ≫ π = 𝟙 E)
    (h' : ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ c i j)) :
    Set.BijOn (fun (z : G.obj E) j => G.map (ι ≫ biproduct.π _ j) z) Set.univ
      {z : Fin n → G.obj X.obj | ∀ j, σ.coact (z j) = ∑ i, z i ⊗ₜ c i j} := by
  obtain ⟨p, hp, hp₁, hp₂⟩ := exists_rowProjection hμ hc σ
  let Φ (z : G.obj E) (j : Fin n) : G.obj X.obj := G.map (ι ≫ biproduct.π _ j) z
  let Ψ (y : Fin n → G.obj X.obj) : G.obj E := ∑ i, G.map (biproduct.ι _ i ≫ π) (y i)
  have h₁ (z : G.obj E) : Ψ (Φ z) = z := by
    have e : ∑ i, (ι ≫ biproduct.π _ i) ≫ biproduct.ι (fun _ : Fin n => X.obj) i ≫ π = 𝟙 E := by
      refine Eq.trans ?_ ((congrArg (ι ≫ · ≫ π) biproduct.total).trans (by simp [h]))
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have := congrArg (fun f => G.map f z) e
    simpa [Φ, Ψ, G.map_sum] using this
  have h₂ (y : Fin n → G.obj X.obj) : Φ (Ψ y) = p y := by
    refine funext fun j => (map_sum (G.map (ι ≫ biproduct.π _ j)).hom _ _).trans ((hp y j).trans
      (Finset.sum_congr rfl fun i _ => ?_)).symm
    rw [← hT, ← h']
    simp
  refine ⟨fun z _ j => ?_, fun z _ z' _ hz => ?_, fun y hy => ⟨Ψ y, trivial, ?_⟩⟩
  · change σ.coact (Φ z j) = ∑ i, Φ z i ⊗ₜ c i j
    rw [← h₁ z, h₂, hp₁]
  · rw [← h₁ z, ← h₁ z']
    exact congrArg Ψ hz
  · exact (h₂ y).trans (hp₂ y hy)

end EquivariantObject

end SatakeTheory.MainEquivalence

end
