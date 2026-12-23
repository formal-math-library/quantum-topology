import Canon.Lemmas.RingTheory.Filtered.ExtTop

/-!
# The long exact sequence of extensions by the ring

The connecting maps of the extensions by the ring along a short exact sequence of modules commute
with right multiplications, so the long exact sequence is one of modules over the opposite ring.
In degree `0` it is the sequence of the duals, and it takes finite sums to products.

## Main results

* `FilteredAlgebra.dualExtDelta` and the three exactness statements.
* `FilteredAlgebra.dualExtZeroEquiv`: extensions of degree `0` are the dual.
* `FilteredAlgebra.dualExtMap_pi_eq_zero`: an extension of a finite sum is given by its parts.
-/

open CategoryTheory Limits Abelian Function

universe w v

noncomputable section

namespace FilteredAlgebra

variable {D : Type v} [Ring D] [HasExt.{w} (ModuleCat.{v} D)] {L M N : ModuleCat.{v} D} {i : ℕ}

theorem dualExtMap_comp (f : L ⟶ M) (g : M ⟶ N) (x : DualExt.{w} N i) :
    dualExtMap (f ≫ g) i x = dualExtMap f i (dualExtMap g i x) :=
  (Ext.mk₀_comp_mk₀_assoc f g x).symm

theorem dualExtMap_id (x : DualExt.{w} M i) : dualExtMap (𝟙 M) i x = x :=
  Ext.mk₀_id_comp x

theorem dualExtMap_add (f g : M ⟶ N) (x : DualExt.{w} N i) :
    dualExtMap (f + g) i x = dualExtMap f i x + dualExtMap g i x :=
  (congrArg (fun e => Ext.comp e x (zero_add i)) (Ext.mk₀_add f g)).trans (Ext.add_comp _ _ _ _)

theorem dualExtMap_zero (x : DualExt.{w} N i) : dualExtMap (0 : M ⟶ N) i x = 0 :=
  (congrArg (fun e => Ext.comp e x (zero_add i)) (Ext.mk₀_zero M N)).trans (Ext.zero_comp _ _ _ _ _)

theorem dualExtMap_sum {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (x : DualExt.{w} N i) :
    dualExtMap (∑ k ∈ s, f k) i x = ∑ k ∈ s, dualExtMap (f k) i x :=
  map_sum (AddMonoidHom.mk' (fun g : M ⟶ N => dualExtMap g i x) fun f g => dualExtMap_add f g x)
    f s

/-- An isomorphism of modules gives one of the extensions by the ring. -/
def dualExtCongr (e : M ≅ N) (i : ℕ) : DualExt.{w} N i ≃ₗ[Dᵐᵒᵖ] DualExt.{w} M i :=
  LinearEquiv.ofLinearMap (dualExtMap e.hom i) (dualExtMap e.inv i)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← dualExtMap_comp, e.hom_inv_id, dualExtMap_id, LinearMap.id_apply])
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, ← dualExtMap_comp, e.inv_hom_id, dualExtMap_id, LinearMap.id_apply])

/-- An extension of a finite sum is given by its restrictions to the summands. -/
theorem dualExtMap_pi_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type v} [AddCommGroup W]
    [Module D W] (x : DualExt.{w} (ModuleCat.of D (ι → W)) i)
    (h : ∀ k, dualExtMap (ModuleCat.ofHom (LinearMap.single D (fun _ : ι => W) k)) i x = 0) :
    x = 0 := by
  have hid : 𝟙 (ModuleCat.of D (ι → W)) = ∑ k : ι,
      (ModuleCat.ofHom (LinearMap.proj k : (ι → W) →ₗ[D] W) ≫
        ModuleCat.ofHom (LinearMap.single D (fun _ : ι => W) k)) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Finset.univ_sum_single m).symm
  rw [← dualExtMap_id x, hid, dualExtMap_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dualExtMap_comp, h k, map_zero]

section Sequence

variable {S : ShortComplex (ModuleCat.{v} D)} (hS : S.ShortExact)

/-- The connecting map of the extensions by the ring. -/
def dualExtDelta {p q : ℕ} (h : 1 + p = q) :
    DualExt.{w} S.X₁ p →ₗ[Dᵐᵒᵖ] DualExt.{w} S.X₃ q where
  toFun x := Ext.comp hS.extClass x h
  map_add' _ _ := Ext.comp_add _ _ _ _
  map_smul' _ x := (Ext.comp_assoc_of_third_deg_zero _ x _ h).symm

include hS

theorem dualExtMap_exact (q : ℕ) :
    Exact (dualExtMap.{w} S.g q) (dualExtMap.{w} S.f q) := fun x => by
  refine ⟨fun hx => Ext.contravariant_sequence_exact₂ hS _ x hx, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← dualExtMap_comp, S.zero, dualExtMap_zero]

theorem dualExtMap_delta_exact {p q : ℕ} (h : 1 + p = q) :
    Exact (dualExtMap.{w} S.f p) (dualExtDelta.{w} hS h) := fun x => by
  refine ⟨fun hx => Ext.contravariant_sequence_exact₁ hS _ x h hx, ?_⟩
  rintro ⟨y, rfl⟩
  exact hS.extClass_comp_assoc y (h := h)

theorem dualExtDelta_map_exact {p q : ℕ} (h : 1 + p = q) :
    Exact (dualExtDelta.{w} hS h) (dualExtMap.{w} S.g q) := fun x => by
  refine ⟨fun hx => Ext.contravariant_sequence_exact₃ hS _ x hx h, ?_⟩
  rintro ⟨y, rfl⟩
  refine (Ext.comp_assoc (Ext.mk₀ S.g) hS.extClass y (zero_add 1) h (by omega)).symm.trans ?_
  exact (congrArg (fun e => Ext.comp e y h) hS.comp_extClass).trans (Ext.zero_comp _ _ _ _ _)

theorem dualExtDelta_surjective {p q : ℕ} (h : 1 + p = q)
    (h₂ : Subsingleton (DualExt.{w} S.X₂ q)) : Surjective (dualExtDelta.{w} hS h) := fun x =>
  (dualExtDelta_map_exact hS h x).1 (Subsingleton.elim _ _)

omit hS in
theorem dualExtMap_injective_zero {f : M ⟶ N} [Epi f] : Injective (dualExtMap.{w} f 0) :=
  Ext.precomp_mk₀_injective_of_epi _ f

end Sequence

/-- Extensions of degree `0` are the dual module. -/
def dualExtZeroEquiv (M : ModuleCat.{v} D) : (M →ₗ[D] D) ≃ₗ[Dᵐᵒᵖ] DualExt.{w} M 0 :=
  LinearEquiv.ofBijective
    { toFun := fun φ => show DualExt.{w} M 0 from Ext.mk₀ (ModuleCat.ofHom φ)
      map_add' := fun φ ψ => Ext.mk₀_add (ModuleCat.ofHom φ) (ModuleCat.ofHom ψ)
      map_smul' := fun a φ => by
        refine Eq.trans ?_ (Ext.mk₀_comp_mk₀ (ModuleCat.ofHom φ) (rightScalar a)).symm
        exact congrArg Ext.mk₀ (ModuleCat.hom_ext (LinearMap.ext fun x => rfl)) }
    ⟨fun φ ψ h => congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 h), fun x => by
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      exact ⟨f.hom, rfl⟩⟩

/-- The identification of degree `0` with the dual is natural. -/
theorem dualExtMap_dualExtZeroEquiv (f : M ⟶ N) (φ : N →ₗ[D] D) :
    dualExtMap.{w} f 0 (dualExtZeroEquiv N φ) = dualExtZeroEquiv M (φ ∘ₗ f.hom) :=
  Ext.mk₀_comp_mk₀ f (ModuleCat.ofHom φ)

end FilteredAlgebra
