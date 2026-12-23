/-
The braiding of the h-adic quantum group after a rescaling of `ħ`.
-/
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.Lemmas.QuantumGroup.HadicRescale

/-!
# The braiding and the rescaling of the parameter

The replacement of `ħ` by `c ħ` sends a morphism `M ⊗ N ⟶ N ⊗ M` of weight representations for the
form `B` to a morphism for the form `c B`.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup.HadicWeightRep

section Module

variable (c : ℂˣ) {V W : Type} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W] [Module ℂ⟦X⟧ W]

variable (V W) in
/-- The tensor product of `V` and `W` as that of `Rescaled c V` and `Rescaled c W`. -/
abbrev tensorToRescaled :
    V ⊗[ℂ⟦X⟧] W →ₛₗ[rescale (c : ℂ)] Rescaled c V ⊗[ℂ⟦X⟧] Rescaled c W :=
  TensorProduct.map (toRescaled c V) (toRescaled c W)

variable (V W) in
/-- The tensor product of `Rescaled c V` and `Rescaled c W` as that of `V` and `W`. -/
abbrev tensorOfRescaled :
    Rescaled c V ⊗[ℂ⟦X⟧] Rescaled c W →ₛₗ[rescale ((c⁻¹ : ℂˣ) : ℂ)] V ⊗[ℂ⟦X⟧] W :=
  TensorProduct.map (ofRescaled c V) (ofRescaled c W)

theorem tensorOfRescaled_tensorToRescaled (t : V ⊗[ℂ⟦X⟧] W) :
    tensorOfRescaled c V W (tensorToRescaled c V W t) = t := by
  induction t with
  | zero => rw [map_zero, map_zero]
  | tmul v w => rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem tensorToRescaled_tensorOfRescaled (t : Rescaled c V ⊗[ℂ⟦X⟧] Rescaled c W) :
    tensorToRescaled c V W (tensorOfRescaled c V W t) = t := by
  induction t with
  | zero => rw [map_zero, map_zero]
  | tmul v w => rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem map_rescaledEnd_tensorToRescaled (S : Module.End ℂ⟦X⟧ V) (T : Module.End ℂ⟦X⟧ W)
    (t : V ⊗[ℂ⟦X⟧] W) :
    TensorProduct.map (rescaledEnd c S) (rescaledEnd c T) (tensorToRescaled c V W t) =
      tensorToRescaled c V W (TensorProduct.map S T t) := by
  induction t with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul v w => rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

variable {c} in
/-- The linear map `f : V ⊗ W → W ⊗ V` as a map of the rescaled modules. -/
def rescaledFlip (f : V ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] V) :
    Rescaled c V ⊗[ℂ⟦X⟧] Rescaled c W →ₗ[ℂ⟦X⟧] Rescaled c W ⊗[ℂ⟦X⟧] Rescaled c V where
  toFun t := tensorToRescaled c W V (f (tensorOfRescaled c V W t))
  map_add' s t := by rw [map_add, map_add, map_add]
  map_smul' s t := by
    rw [map_smulₛₗ, map_smul, map_smulₛₗ, rescale_rescale_inv, RingHom.id_apply]

theorem rescaledFlip_tensorToRescaled (f : V ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] V) (t : V ⊗[ℂ⟦X⟧] W) :
    rescaledFlip f (tensorToRescaled c V W t) = tensorToRescaled c W V (f t) :=
  congrArg (fun s => tensorToRescaled c W V (f s)) (tensorOfRescaled_tensorToRescaled c t)

/-- The values of a multiple of the exchange of the factors, after the rescaling. -/
theorem rescaledFlip_tmul_eq_iff (f : V ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] V) (v : V) (w : W) (a : ℂ) :
    rescaledFlip f (toRescaled c V v ⊗ₜ[ℂ⟦X⟧] toRescaled c W w) =
        (hadicPow (c * a) : ℂ⟦X⟧) • (toRescaled c W w ⊗ₜ[ℂ⟦X⟧] toRescaled c V v) ↔
      f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow a : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  have h : Function.Injective (tensorToRescaled c W V) :=
    Function.LeftInverse.injective (tensorOfRescaled_tensorToRescaled c)
  rw [← h.eq_iff, ← rescaledFlip_tensorToRescaled, map_smulₛₗ, rescale_hadicPow]
  rfl

variable {c} in
/-- A map that commutes with two operators commutes with the rescaled operators. -/
theorem rescaledFlip_comp {f : V ⊗[ℂ⟦X⟧] W →ₗ[ℂ⟦X⟧] W ⊗[ℂ⟦X⟧] V}
    {S : Module.End ℂ⟦X⟧ (V ⊗[ℂ⟦X⟧] W)} {T : Module.End ℂ⟦X⟧ (W ⊗[ℂ⟦X⟧] V)}
    {S' : Module.End ℂ⟦X⟧ (Rescaled c V ⊗[ℂ⟦X⟧] Rescaled c W)}
    {T' : Module.End ℂ⟦X⟧ (Rescaled c W ⊗[ℂ⟦X⟧] Rescaled c V)}
    (hS : ∀ t, S' (tensorToRescaled c V W t) = tensorToRescaled c V W (S t))
    (hT : ∀ t, T' (tensorToRescaled c W V t) = tensorToRescaled c W V (T t))
    (hf : f ∘ₗ S = T ∘ₗ f) :
    rescaledFlip f ∘ₗ S' = T' ∘ₗ rescaledFlip f := by
  refine LinearMap.ext fun t => ?_
  rw [← tensorToRescaled_tensorOfRescaled c t, LinearMap.comp_apply, LinearMap.comp_apply, hS,
    rescaledFlip_tensorToRescaled, rescaledFlip_tensorToRescaled, hT]
  exact congrArg _ (LinearMap.congr_fun hf _)

end Module

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [Fact (∀ i, α i ∈ Λ)] [IsCartanForm B α] [IsCartanForm B' α]
  {c : ℂˣ} (h : ∀ l m, B' l m = c * B l m)

section

variable (M N : HadicWeightRep Λ B α) (t : M.M ⊗[ℂ⟦X⟧] N.M)

theorem tensorObj_rescaled_H (x : 𝔥) :
    (tensorObj (rescaled c h M) (rescaled c h N)).H x (tensorToRescaled c M.M N.M t) =
      tensorToRescaled c M.M N.M ((tensorObj M N).H x t) :=
  (congrArg₂ (· + ·) (map_rescaledEnd_tensorToRescaled c (M.H x) 1 t)
    (map_rescaledEnd_tensorToRescaled c 1 (N.H x) t)).trans (map_add _ _ _).symm

theorem tensorObj_rescaled_E (i : ι) :
    (tensorObj (rescaled c h M) (rescaled c h N)).E i (tensorToRescaled c M.M N.M t) =
      tensorToRescaled c M.M N.M ((tensorObj M N).E i t) :=
  (congrArg₂ (· + ·) (map_rescaledEnd_tensorToRescaled c (M.E i) (N.K (α i)) t)
    (map_rescaledEnd_tensorToRescaled c 1 (N.E i) t)).trans (map_add _ _ _).symm

theorem tensorObj_rescaled_F (i : ι) :
    (tensorObj (rescaled c h M) (rescaled c h N)).F i (tensorToRescaled c M.M N.M t) =
      tensorToRescaled c M.M N.M ((tensorObj M N).F i t) :=
  (congrArg₂ (· + ·) (map_rescaledEnd_tensorToRescaled c (M.F i) 1 t)
    (map_rescaledEnd_tensorToRescaled c (M.K (-α i)) (N.F i) t)).trans (map_add _ _ _).symm

end

/-- The morphism `M ⊗ N ⟶ N ⊗ M` with `ħ` replaced by `c ħ`. -/
def rescaledFlipHom {M N : HadicWeightRep Λ B α} (f : M ⊗ N ⟶ N ⊗ M) :
    rescaled c h M ⊗ rescaled c h N ⟶ rescaled c h N ⊗ rescaled c h M :=
  Hom.mk (M := tensorObj (rescaled c h M) (rescaled c h N))
    (N := tensorObj (rescaled c h N) (rescaled c h M)) (rescaledFlip (V := M.M) (W := N.M) f.hom)
    (fun x => rescaledFlip_comp (tensorObj_rescaled_H h M N · x) (tensorObj_rescaled_H h N M · x)
      (f.comm_H x))
    (fun i => rescaledFlip_comp (tensorObj_rescaled_E h M N · i) (tensorObj_rescaled_E h N M · i)
      (f.comm_E i))
    fun i => rescaledFlip_comp (tensorObj_rescaled_F h M N · i) (tensorObj_rescaled_F h N M · i)
      (f.comm_F i)

/-- The morphism `f` multiplies `w ⊗ v` by `q ^ (l, m)` for the form `B` exactly when the morphism
with `ħ` replaced by `c ħ` does so for the form `c B`. -/
theorem rescaledFlipHom_tmul_eq_iff {M N : HadicWeightRep Λ B α} (f : M ⊗ N ⟶ N ⊗ M)
    (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M) :
    (rescaledFlipHom h f).hom (toRescaled c M.M v ⊗ₜ[ℂ⟦X⟧] toRescaled c N.M w) =
        (hadicPow (pairing B' l m) : ℂ⟦X⟧) •
          (toRescaled c N.M w ⊗ₜ[ℂ⟦X⟧] toRescaled c M.M v) ↔
      f.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  have hp : pairing B' l m = c * pairing B l m := by
    rw [pairing, pairing, h, h]
    ring
  rw [hp]
  exact rescaledFlip_tmul_eq_iff c (V := M.M) (W := N.M) f.hom v w (pairing B l m)

end QuantumGroup.HadicWeightRep
