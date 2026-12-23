/-
The action of a central element as an automorphism of the identity functor of representations.
-/
import Canon.Lemmas.TensorCat.Gauging.RepVectFunctor

/-!
# Central elements acting on finite-dimensional representations

* `TensorCat.BraidedFusionContainingRep.centralIso`: the action of a central element, a monoidal
  automorphism of the identity functor of the representations.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TensorCat.BraidedFusionContainingRep

variable {k : Type u} [Field k] {G : Type u} [Group G] (z : G) (hz : ∀ g : G, g * z = z * g)

/-- A central element as a natural automorphism of the identity functor. -/
def centralIso : 𝟭 (Rep.FinDim k G) ≅ 𝟭 (Rep.FinDim k G) :=
  NatIso.ofComponents
    (fun V =>
      { hom := ObjectProperty.homMk (Rep.ofHom ⟨V.obj.ρ z, fun g => LinearMap.ext fun x =>
          (LinearMap.congr_fun (V.obj.ρ.map_mul z g) x).symm.trans
            ((congrArg (fun a => V.obj.ρ a x) (hz g).symm).trans
              (LinearMap.congr_fun (V.obj.ρ.map_mul g z) x))⟩)
        inv := ObjectProperty.homMk (Rep.ofHom ⟨V.obj.ρ z⁻¹, fun g => LinearMap.ext fun x =>
          (LinearMap.congr_fun (V.obj.ρ.map_mul z⁻¹ g) x).symm.trans
            ((congrArg (fun a => V.obj.ρ a x) (Commute.inv_right (hz g)).symm.eq).trans
              (LinearMap.congr_fun (V.obj.ρ.map_mul g z⁻¹) x))⟩)
        hom_inv_id := ObjectProperty.hom_ext _ (Rep.hom_ext (by
          ext x
          change V.obj.ρ z⁻¹ (V.obj.ρ z x) = x
          simp))
        inv_hom_id := ObjectProperty.hom_ext _ (Rep.hom_ext (by
          ext x
          change V.obj.ρ z (V.obj.ρ z⁻¹ x) = x
          simp)) })
    (fun {V W} f => ObjectProperty.hom_ext _ (Rep.hom_ext (by
      ext x
      exact LinearMap.congr_fun (f.hom.hom.isIntertwining' z).symm x)))

/-- The automorphism by a central element is monoidal. -/
theorem centralIso_isMonoidal : NatTrans.IsMonoidal (centralIso (k := k) z hz).hom where
  unit := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun _ => rfl))
  tensor V W := ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add a b ha hb => simp only [map_add, ha, hb]))

end TensorCat.BraidedFusionContainingRep

end
