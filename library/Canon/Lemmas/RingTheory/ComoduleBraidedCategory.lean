import Canon.Lemmas.RingTheory.CoquasitriangularBraiding
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Canon.RingTheory.Coalgebra.Comodule.Braiding
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings of the category of comodules and coquasitriangular forms

A coquasitriangular form gives a braiding on the category of left comodules, and over a field
every braiding comes from exactly one such form, read off from the component at the regular
comodule.

## Main results

* `ComodCat.exists_braidedCategory`: the braiding of a form.
* `ComodCat.exists_form_of_braidedCategory`: the form of a braiding.
* `HopfAlgebra.isCoquasitriangular_iff_exists_braidedCategory`: the forms that give a braiding.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Coalgebra ComoduleBraiding

universe u

namespace ComodCat

variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]

/-- The map of two comodules given by a form is the composite of the coactions and the
contraction. -/
theorem braiding_eq_braidMap (r : H →ₗ[k] H →ₗ[k] k) {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρV : LeftComodule k H V) (ρW : LeftComodule k H W) :
    LeftComodule.braiding r ρV ρW = braidMap (lift r) ρV.coact ρW.coact := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LeftComodule.braiding, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, map_tmul, braidMap_tmul]
  induction ρV.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
  | tmul a x =>
    induction ρW.coact y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
    | tmul b y => simp

/-- Counitality of a comodule in the form used for maps of forms. -/
theorem counit_rTensor_coact {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : LeftComodule k H V) :
    counit.rTensor V ∘ₗ ρ.coact = TensorProduct.mk k k V 1 := by
  refine LinearMap.ext fun x => (TensorProduct.lid k V).injective ?_
  simpa using LinearMap.congr_fun ρ.counit_coact x

/-- A morphism into a tensor product is determined by its linear map. -/
theorem hom_ext_val {P Q : ComodCat.{u} k H} {f g : P ⟶ Q} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- A coquasitriangular form gives a braiding of the category of left comodules. -/
theorem exists_braidedCategory (r : H →ₗ[k] H →ₗ[k] k) (hr : HopfAlgebra.IsCoquasitriangular r) :
    ∃ c : BraidedCategory (ComodCat.{u} k H), ∀ X Y : ComodCat.{u} k H,
      (c.braiding X Y).hom.1 = LeftComodule.braiding r X.comodule Y.comodule := by
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : H ⊗[k] H →ₗ[k] k,
      WithConv.toConv (lift r) * WithConv.toConv t = 1 ∧
      WithConv.toConv t * WithConv.toConv (lift r) = 1 :=
    ⟨(hr.isUnit.unit⁻¹ : (WithConv (H ⊗[k] H →ₗ[k] k))ˣ).val.ofConv,
      hr.isUnit.unit.mul_inv, hr.isUnit.unit.inv_mul⟩
  have hs₁ := (convMul_eq_one_iff _ _).1 ht₁
  have hs₂ := (convMul_eq_one_iff _ _).1 ht₂
  have inv₁ : ∀ X Y : ComodCat.{u} k H,
      braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact ∘ₗ
        braidMap (lift r) X.comodule.coact Y.comodule.coact = LinearMap.id := fun X Y =>
    braidMap_comp_braidMap _ _ X.comodule.coassoc Y.comodule.coassoc
      (counit_rTensor_coact _) (counit_rTensor_coact _) fun a b => by
        rw [Finset.sum_comm, mul_comm (counit a), ← hs₁ b a]
        simp
  have inv₂ : ∀ X Y : ComodCat.{u} k H,
      braidMap (lift r) X.comodule.coact Y.comodule.coact ∘ₗ
        braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact =
        LinearMap.id := fun X Y =>
    braidMap_comp_braidMap _ _ Y.comodule.coassoc X.comodule.coassoc
      (counit_rTensor_coact _) (counit_rTensor_coact _) fun a b => by
        rw [← hs₂ a b]
        simp
  have hcomm : ∀ h g : H,
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        lift r ((ℛ k h).left i ⊗ₜ (ℛ k g).left j) • ((ℛ k h).right i * (ℛ k g).right j) =
      ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k g).index,
        lift r ((ℛ k h).right i ⊗ₜ (ℛ k g).right j) • ((ℛ k g).left j * (ℛ k h).left i) :=
    fun h g => by
      simpa [← (ℛ k h).eq, ← (ℛ k g).eq, sum_tmul, tmul_sum,
        Finset.sum_comm (s := (ℛ k g).index)] using hr.comm h g
  have hleft : ∀ g h l : H, lift r ((g * h) ⊗ₜ l) =
      ∑ i ∈ (ℛ k l).index,
        lift r (g ⊗ₜ (ℛ k l).left i) * lift r (h ⊗ₜ (ℛ k l).right i) := fun g h l => by
    simpa [← (ℛ k l).eq] using hr.apply_mul_left g h l
  have hright : ∀ h l g : H, lift r (h ⊗ₜ (l * g)) =
      ∑ i ∈ (ℛ k h).index,
        lift r ((ℛ k h).left i ⊗ₜ g) * lift r ((ℛ k h).right i ⊗ₜ l) := fun h l g => by
    simpa [← (ℛ k h).eq] using hr.apply_mul_right h g l
  refine ⟨{
    braiding := fun X Y => isoOfLinearEquiv
      (LinearEquiv.ofLinearMap (braidMap (lift r) X.comodule.coact Y.comodule.coact)
        (braidMap (t ∘ₗ (TensorProduct.comm k H H).toLinearMap) Y.comodule.coact X.comodule.coact)
        (inv₂ X Y) (inv₁ X Y))
      (tensorCoaction_comp_braidMap _ X.comodule.coassoc Y.comodule.coassoc hcomm)
    braiding_naturality_right := fun X {Y Z} f => hom_ext_val
      (braidMap_natural (lift r) (𝟙 X : X ⟶ X).2 f.2)
    braiding_naturality_left := fun {X Y} f Z => hom_ext_val
      (braidMap_natural (lift r) f.2 (𝟙 Z : Z ⟶ Z).2)
    hexagon_forward := fun X Y Z => hom_ext_val <| TensorProduct.ext_threefold fun x y z =>
      braidMap_tensorCoaction_right (lift r) X.comodule.coassoc hleft x y z
    hexagon_reverse := fun X Y Z => hom_ext_val <| TensorProduct.ext' fun x t => ?_ },
    fun X Y => (braiding_eq_braidMap r X.comodule Y.comodule).symm⟩
  induction t using TensorProduct.induction_on with
  | zero => erw [tmul_zero, map_zero]
  | add t₁ t₂ h₁ h₂ => erw [tmul_add, map_add, map_add, h₁, h₂]
  | tmul y z => exact braidMap_tensorCoaction_left (lift r) Z.comodule.coassoc hright x y z

/-- The component at the regular comodule, read by the counit. -/
theorem counit_counit_braiding (r : H →ₗ[k] H →ₗ[k] k) (a b : H) :
    LinearMap.mul' k k (map counit counit
      (LeftComodule.braiding r (LeftComodule.self k H) (LeftComodule.self k H) (b ⊗ₜ a))) =
      r a b := by
  rw [braiding_eq_braidMap, show (LeftComodule.self k H).coact = comul from rfl,
    functional_braidMap, matCoeff_comul_counit, matCoeff_comul_counit, lift.tmul]

section Field

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

/-- A natural family of colinear maps `X ⊗ Y ⟶ Y ⊗ X` is the family of one form. -/
theorem eq_braidMap_of_family (T : ∀ X Y : ComodCat.{u} k H, X ⊗ Y ⟶ Y ⊗ X)
    (hT : ∀ {X X' Y Y' : ComodCat.{u} k H} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ T X' Y' = T X Y ≫ (g ⊗ₘ f))
    (X Y : ComodCat.{u} k H) :
    let HH : ComodCat.{u} k H := ⟨ModuleCat.of k H, LeftComodule.self k H⟩
    (T X Y).1 = braidMap (LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
      ((T HH HH).1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ (TensorProduct.comm k H H).toLinearMap)
        X.comodule.coact Y.comodule.coact := by
  intro HH
  refine eq_braidMap_of_natural (counit_rTensor_coact _) (counit_rTensor_coact _) _ _ fun f g => ?_
  let F : X ⟶ HH := ⟨matCoeff X.comodule.coact f, comul_comp_matCoeff f X.comodule.coassoc⟩
  let G : Y ⟶ HH := ⟨matCoeff Y.comodule.coact g, comul_comp_matCoeff g Y.comodule.coassoc⟩
  exact (congrArg Subtype.val (hT F G)).symm

/-- Over a field every braiding of the category of comodules is that of a coquasitriangular
form. -/
theorem exists_form_of_braidedCategory (c : BraidedCategory (ComodCat.{u} k H)) :
    ∃ r : H →ₗ[k] H →ₗ[k] k, HopfAlgebra.IsCoquasitriangular r ∧
      ∀ X Y : ComodCat.{u} k H,
        (c.braiding X Y).hom.1 = LeftComodule.braiding r X.comodule Y.comodule := by
  let HH : ComodCat.{u} k H := ⟨ModuleCat.of k H, LeftComodule.self k H⟩
  let R : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
    ((c.braiding HH HH).hom.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  let S : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ map counit counit ∘ₗ
    ((c.braiding HH HH).inv.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  have nat : ∀ {X X' Y Y' : ComodCat.{u} k H} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ (c.braiding X' Y').hom = (c.braiding X Y).hom ≫ (g ⊗ₘ f) := by
    intro X X' Y Y' f g
    exact @BraidedCategory.braiding_naturality _ _ _ c _ _ _ _ f g
  have hR : ∀ X Y : ComodCat.{u} k H,
      (c.braiding X Y).hom.1 = braidMap R X.comodule.coact Y.comodule.coact := fun X Y =>
    eq_braidMap_of_family (fun X Y => (c.braiding X Y).hom) nat X Y
  have hS : ∀ X Y : ComodCat.{u} k H,
      (c.braiding Y X).inv.1 = braidMap S X.comodule.coact Y.comodule.coact := fun X Y =>
    eq_braidMap_of_family (fun X Y => (c.braiding Y X).inv)
      (fun {X X' Y Y'} f g => by rw [Iso.comp_inv_eq, Category.assoc, nat, Iso.inv_hom_id_assoc])
      X Y
  have hRS : braidMap S comul comul ∘ₗ braidMap R (comul (R := k) (A := H)) comul =
      LinearMap.id := by
    have h : ((c.braiding HH HH).hom ≫ (c.braiding HH HH).inv).1 = LinearMap.id :=
      congrArg Subtype.val (c.braiding HH HH).hom_inv_id
    exact (congr_arg₂ LinearMap.comp (hS HH HH).symm (hR HH HH).symm).trans h
  have hSR : braidMap R comul comul ∘ₗ braidMap S (comul (R := k) (A := H)) comul =
      LinearMap.id := by
    have h : ((c.braiding HH HH).inv ≫ (c.braiding HH HH).hom).1 = LinearMap.id :=
      congrArg Subtype.val (c.braiding HH HH).inv_hom_id
    exact (congr_arg₂ LinearMap.comp (hR HH HH).symm (hS HH HH).symm).trans h
  have hlift : lift (TensorProduct.curry R) = R := TensorProduct.ext' fun a b => rfl
  refine ⟨TensorProduct.curry R, ⟨?_, fun h g l => ?_, fun g h l => ?_, fun h g => ?_⟩,
    fun X Y => ?_⟩
  · rw [hlift]
    have e₁ : WithConv.toConv R *
        WithConv.toConv (S ∘ₗ (TensorProduct.comm k H H).toLinearMap) = 1 :=
      (convMul_eq_one_iff _ _).2 fun a b => by
        rw [Finset.sum_comm, mul_comm (counit a), ← sum_eq_of_braidMap_comp_braidMap R S hRS b a]
        simp
    have e₂ : WithConv.toConv (S ∘ₗ (TensorProduct.comm k H H).toLinearMap) *
        WithConv.toConv R = 1 :=
      (convMul_eq_one_iff _ _).2 fun a b => by
        rw [← sum_eq_of_braidMap_comp_braidMap S R hSR a b]
        simp
    exact ⟨⟨_, _, e₁, e₂⟩, rfl⟩
  · have hex := LinearMap.congr_fun (congrArg Subtype.val (c.hexagon_reverse HH HH HH))
      (l ⊗ₜ[k] (g ⊗ₜ[k] h))
    change (TensorProduct.assoc k H H H).symm
      ((c.braiding (HH ⊗ HH) HH).hom.1 ((l ⊗ₜ g) ⊗ₜ h)) =
      ((c.braiding HH HH).hom.1.rTensor H) ((TensorProduct.assoc k H H H).symm
        (l ⊗ₜ (c.braiding HH HH).hom.1 (g ⊗ₜ h))) at hex
    rw [hR, hR] at hex
    exact (mulRight_of_hexagon R l g h hex).trans (by simp [← (ℛ k h).eq])
  · have hex := LinearMap.congr_fun (congrArg Subtype.val (c.hexagon_forward HH HH HH))
      ((l ⊗ₜ[k] g) ⊗ₜ[k] h)
    change TensorProduct.assoc k H H H ((c.braiding HH (HH ⊗ HH)).hom.1 (l ⊗ₜ (g ⊗ₜ h))) =
      ((c.braiding HH HH).hom.1.lTensor H)
        (TensorProduct.assoc k H H H ((c.braiding HH HH).hom.1 (l ⊗ₜ g) ⊗ₜ h)) at hex
    rw [hR, hR] at hex
    exact (mulLeft_of_hexagon R l g h hex).trans (by simp [← (ℛ k l).eq])
  · have hcol : tensorCoaction comul comul ∘ₗ (c.braiding HH HH).hom.1 =
        ((c.braiding HH HH).hom.1 : H ⊗[k] H →ₗ[k] H ⊗[k] H).lTensor H ∘ₗ
          tensorCoaction comul comul := (c.braiding HH HH).hom.2
    rw [hR] at hcol
    simpa [← (ℛ k h).eq, ← (ℛ k g).eq, sum_tmul, tmul_sum,
      Finset.sum_comm (s := (ℛ k g).index)] using intertwine_of_colinear R hcol g h
  · rw [braiding_eq_braidMap, hlift, hR]

/-- **Coquasitriangular forms** on a bialgebra over a field are exactly the bilinear forms whose
maps `X ⊗ Y ⟶ Y ⊗ X` are a braiding of the category of left comodules. -/
theorem _root_.HopfAlgebra.isCoquasitriangular_iff_exists_braidedCategory
    (r : H →ₗ[k] H →ₗ[k] k) :
    HopfAlgebra.IsCoquasitriangular r ↔
      ∃ c : BraidedCategory (ComodCat.{u} k H), ∀ X Y : ComodCat.{u} k H,
        (c.braiding X Y).hom.1 = LeftComodule.braiding r X.comodule Y.comodule := by
  refine ⟨exists_braidedCategory r, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨s, hs, hsc⟩ := exists_form_of_braidedCategory c
  let HH : ComodCat.{u} k H := ⟨ModuleCat.of k H, LeftComodule.self k H⟩
  have h := (hc HH HH).symm.trans (hsc HH HH)
  obtain rfl : r = s := LinearMap.ext₂ fun a b =>
    (counit_counit_braiding r a b).symm.trans <|
      (congrArg (fun f => LinearMap.mul' k k (map counit counit (f (b ⊗ₜ[k] a)))) h).trans
        (counit_counit_braiding s a b)
  exact hs

end Field

end ComodCat
