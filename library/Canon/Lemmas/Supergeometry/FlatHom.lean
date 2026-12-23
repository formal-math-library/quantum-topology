import Canon.Lemmas.Supergeometry.FlatTensor
import Canon.Lemmas.Supergeometry.GradedHom

/-!
# Linear maps between locally constant families

The linear maps between the fibres of two locally constant families of super vector spaces form such
a family.

## Main definitions

* `Supermanifold.LocalSystem.hom F G`: the family of the linear maps from `F` to `G`.
* `Supermanifold.LocalSystem.Map.conj`: the maps of these families given by those of `F` and `G`.
* `Supermanifold.LocalSystem.composition`, `Supermanifold.LocalSystem.evaluation`: composition and
  evaluation, as products.
* `Supermanifold.LocalSystem.Product.homTensor`: the tensor product of linear maps.
-/

open TopologicalSpace Set Filter Topology Function SuperCommAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace Supermanifold.LocalSystem

section Hom

variable {X : Type u} [TopologicalSpace X] (F G : LocalSystem X)

open Classical in
/-- The transport of linear maps. -/
def homTransport (x y : X) : (F.fibre x →ₗ[ℝ] G.fibre x) →ₗ[ℝ] F.fibre y →ₗ[ℝ] G.fibre y :=
  if h : Bijective (F.transport x y) ∧ Bijective (G.transport x y) then
    (homMap h.1 h.2).toLinearMap else 0

variable {F G} in
theorem homTransport_eq {x y : X} (h : Bijective (F.transport x y))
    (h' : Bijective (G.transport x y)) :
    homTransport F G x y = (homMap h h').toLinearMap :=
  dif_pos ⟨h, h'⟩

/-- The family of the linear maps from one locally constant family to another one. -/
def hom : LocalSystem X where
  fibre x := F.fibre x →ₗ[ℝ] G.fibre x
  parity x := homParity (F.parity x) (G.parity x)
  parity_parity x := homParity_homParity (F.parity_parity x) (G.parity_parity x)
  transport := homTransport F G
  bijective_transport x := by
    filter_upwards [F.bijective_transport x, G.bijective_transport x] with y h h'
    rw [homTransport_eq h h']
    exact LinearEquiv.bijective _
  transport_parity x := by
    filter_upwards [F.eventually_isRegular x, G.eventually_isRegular x] with y h h' f
    rw [homTransport_eq h.bijective h'.bijective]
    refine homMap_eq _ _ fun v => ?_
    rw [homParity_apply, homParity_apply, ← h.parity]
    exact (congrArg _ (homMap_apply _ _ _ _)).trans (h'.parity _).symm
  transport_transport x := by
    filter_upwards [F.eventually_isRegular x, G.eventually_isRegular x] with y h h'
    filter_upwards [F.bijective_transport y, G.bijective_transport y, h.transport, h'.transport]
      with z k k' l l' f
    have m : F.transport y z ∘ₗ F.transport x y = F.transport x z := LinearMap.ext l
    have m' : G.transport y z ∘ₗ G.transport x y = G.transport x z := LinearMap.ext l'
    rw [homTransport_eq h.bijective h'.bijective, homTransport_eq k k',
      homTransport_eq (m ▸ k.comp h.bijective) (m' ▸ k'.comp h'.bijective)]
    refine (homMap_eq _ _ fun v => ?_).symm
    rw [← l, ← l']
    exact (homMap_apply k k' _ _).trans (congrArg _ (homMap_apply _ _ f v))

end Hom

variable {S T : Supermanifold.{u}} {f : Supermanifold.Hom T S} (F G H : LocalSystem S.space)

/-- The composition of linear maps. -/
def composition : Product (hom G H) (hom F G) (hom F H) where
  app s := LinearMap.llcomp ℝ _ _ _
  app_parity s (k : G.fibre s →ₗ[ℝ] H.fibre s) l := LinearMap.ext fun v =>
    (congrArg (fun w => H.parity s (k w)) (G.parity_parity s _)).symm
  isFlat_app s := by
    filter_upwards [F.bijective_transport s, G.bijective_transport s, H.bijective_transport s]
      with t h h' h'' k l
    change homTransport G H s t k ∘ₗ homTransport F G s t l = homTransport F H s t (k ∘ₗ l)
    rw [homTransport_eq h h', homTransport_eq h' h'', homTransport_eq h h'']
    exact (homMap_eq _ _ fun v =>
      (congrArg _ (homMap_apply h h' l v)).trans (homMap_apply h' h'' k _)).symm

/-- The evaluation of linear maps. -/
def evaluation : Product (hom F G) F G where
  app s := .id
  app_parity s (k : F.fibre s →ₗ[ℝ] G.fibre s) v :=
    (congrArg (fun w => G.parity s (k w)) (F.parity_parity s v)).symm
  isFlat_app s := by
    filter_upwards [F.bijective_transport s, G.bijective_transport s] with t h h' k v
    change homTransport F G s t k (F.transport s t v) = _
    rw [homTransport_eq h h']
    exact homMap_apply h h' k v

variable {F G H}

/-- The map of linear maps that belongs to invertible maps of the two families. -/
def Map.conj {F' G' : LocalSystem T.space} {φ : Map f F F'} {ψ : Map f G G'}
    (hφ : ∀ t, Bijective (φ.app t)) (hψ : ∀ t, Bijective (ψ.app t)) :
    Map f (hom F G) (hom F' G') where
  app t := (homMap (hφ t) (hψ t)).toLinearMap
  app_parity t (k : F.fibre (f t) →ₗ[ℝ] G.fibre (f t)) := by
    refine homMap_eq _ _ fun v => ?_
    change G'.parity t (homMap (hφ t) (hψ t) k (F'.parity t (φ.app t v))) = _
    rw [← φ.app_parity, homMap_apply]
    exact (ψ.app_parity t _).symm
  isFlat_app t := by
    have hf := f.toContinuousMap.continuous.continuousAt (x := t)
    filter_upwards [φ.isFlat_app t, ψ.isFlat_app t, F'.bijective_transport t,
      G'.bijective_transport t, hf.eventually (F.bijective_transport (f t)),
      hf.eventually (G.bijective_transport (f t))] with t' h h' i i' j j' k
    change homMap (hφ t') (hψ t') (homTransport F G (f t) (f t') k) =
      homTransport F' G' t t' (homMap (hφ t) (hψ t) k)
    rw [homTransport_eq i i', homTransport_eq j j']
    refine homMap_eq _ _ fun u => ?_
    obtain ⟨v, rfl⟩ := j.2 u
    rw [h]
    exact (homMap_apply i i' _ _).trans ((congrArg _ (homMap_apply _ _ k v)).trans
      ((h' _).symm.trans (congrArg _ (homMap_apply j j' k v).symm)))

/-- The tensor product of linear maps between two tensor products. -/
def Product.homTensor {F' G' H' : LocalSystem S.space} (β : Product F G H)
    (hβ : ∀ s, Bijective (TensorProduct.lift (β.app s))) (β' : Product F' G' H') :
    Product (hom F F') (hom G G') (hom H H') where
  app s := SuperCommAlgebra.homTensor (F.parity s) (G.parity s) (G'.parity s) (β'.app s) (hβ s)
  app_parity s := homParity_homTensor (F.parity_parity s) (G.parity_parity s) (H.parity_parity s)
    (G'.parity_parity s) (hβ s) (β.app_parity s) (β'.app_parity s)
  isFlat_app s := by
    filter_upwards [β.eventually_isRegular s, β'.eventually_isRegular s] with t h h' k l
    change SuperCommAlgebra.homTensor _ _ _ (β'.app t) (hβ t) (homTransport F F' s t k)
      (homTransport G G' s t l) = homTransport H H' s t _
    rw [homTransport_eq h.left.bijective h'.left.bijective,
      homTransport_eq h.right.bijective h'.right.bijective,
      homTransport_eq h.target.bijective h'.target.bijective]
    exact (homMap_eq _ _ (homTensor_square (F.parity_parity s) (G.parity_parity s)
      (G'.parity_parity s) (G.parity_parity t) (G'.parity_parity t) (hβ s) (hβ t) h.left.parity
      h.right.parity h'.right.parity (fun v w => (h.app v w).symm) (fun v w => (h'.app v w).symm)
      (homMap_apply _ _ k) (homMap_apply _ _ l))).symm

/-- The composite of two tensor products of linear maps. -/
theorem Product.homTensor_comp {F G H F' G' H' F'' G'' H'' : LocalSystem S.space}
    {α α₀ : Product F G H} {β β₀ : Product F' G' H'} {γ γ₀ : Product F'' G'' H''} (e : α₀ = α)
    (e' : β = β₀) (e'' : γ₀ = γ) (h : ∀ s, Bijective (TensorProduct.lift (α.app s)))
    (h₀ : ∀ s, Bijective (TensorProduct.lift (α₀.app s)))
    (h' : ∀ s, Bijective (TensorProduct.lift (β.app s))) {s : S.space} {p q : ℕ}
    {k : F.fibre s →ₗ[ℝ] F'.fibre s} {l' : G'.fibre s →ₗ[ℝ] G''.fibre s}
    (hk : homParity (F.parity s) (F'.parity s) k = (-1 : ℤ) ^ p • k)
    (hl : homParity (G'.parity s) (G''.parity s) l' = (-1 : ℤ) ^ q • l')
    (k' : F'.fibre s →ₗ[ℝ] F''.fibre s) (l : G.fibre s →ₗ[ℝ] G'.fibre s) :
    (composition _ _ _).app s ((β.homTensor h' γ).app s k' l') ((α.homTensor h β₀).app s k l) =
      (-1 : ℤ) ^ (p * q) • (α₀.homTensor h₀ γ₀).app s (k' ∘ₗ k) (l' ∘ₗ l) := by
  subst e e' e''
  exact SuperCommAlgebra.homTensor_comp (F.parity_parity s) (G.parity_parity s)
    (G'.parity_parity s) (G''.parity_parity s) (h s) (h' s) hk hl k' l

end Supermanifold.LocalSystem

end
