/-
The parallel transport of a local system as a functor on the fundamental groupoid.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Topology.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# Local systems as functors on the fundamental groupoid

An `H`-local system on a space `X` is a principal `H`-bundle for the discrete group `H`.  When a
point is chosen in every fibre, its parallel transport is a functor from the fundamental groupoid
of `X` to `H`, a groupoid with one object.  On a locally path-connected and semilocally simply
connected space every functor arises so, and the isomorphisms of local systems are the natural
transformations of the functors.

## Main results

* `Topology.LocalSystem.IsTransport`: a functor is the parallel transport of a local system, read
  in points of the fibres.
* `Topology.LocalSystem.existsUnique_isTransport`: the functor of a local system.
* `Topology.LocalSystem.exists_isTransport`: the local system of a functor.
* `Topology.LocalSystem.IsTransport.exists_homeomorph_iff`: isomorphisms are natural
  transformations.
-/

open CategoryTheory MulOpposite unitInterval

universe u v

namespace Topology.LocalSystem

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- The functor `ρ` is the **parallel transport** of the local system `L`, read in a point `S x` of
every fibre: a lift of a path `γ` from `x` to `y` that starts at `S x` ends at `S y · ρ(γ)`. -/
def IsTransport (L : LocalSystem H X) (S : ∀ x, L.proj ⁻¹' {x})
    (ρ : FundamentalGroupoid X ⥤ SingleObj H) : Prop :=
  ∀ ⦃x y : X⦄ (γ : Path x y) (Γ : C(I, L.TotalSpace)), (∀ t, L.proj (Γ t) = γ t) →
    Γ 0 = S x →
      Γ 1 = op (ρ.map (FundamentalGroupoid.fromPath (.mk γ)) : H) • (S y : L.TotalSpace)

variable {L : LocalSystem H X} {S : ∀ x, L.proj ⁻¹' {x}}
  {ρ : FundamentalGroupoid X ⥤ SingleObj H}

/-- The parallel transport in terms of the monodromy of the covering. -/
theorem isTransport_iff : L.IsTransport S ρ ↔ ∀ ⦃x y : X⦄ (γ : Path x y),
    (L.isQuotientCoveringMap_proj.isCoveringMap.monodromy (.mk γ) (S x) : L.TotalSpace) =
      op (ρ.map (FundamentalGroupoid.fromPath (.mk γ)) : H) • (S y : L.TotalSpace) := by
  have cov := L.isQuotientCoveringMap_proj.isCoveringMap
  refine ⟨fun h x y γ => ?_, fun h x y γ Γ hΓ h0 => ?_⟩
  · have h0 : (γ : C(I, X)) 0 = L.proj (S x) := by simpa using (S x).2.symm
    have hl : ∀ t, L.proj (cov.liftPath γ (S x) h0 t) = γ t := fun t =>
      congr_fun (cov.liftPath_lifts γ (S x) h0) t
    exact (cov.monodromy_mk_eq_of_lift γ (S x) (cov.liftPath γ (S x) h0).continuous hl
      (cov.liftPath_zero γ (S x) h0)).trans (h γ _ hl (cov.liftPath_zero γ (S x) h0))
  · exact (cov.monodromy_mk_eq_of_lift γ (S x) Γ.continuous hΓ h0).symm.trans (h γ)

/-- A local system with a point in every fibre has one parallel transport. -/
theorem existsUnique_isTransport (L : LocalSystem H X) (S : ∀ x, L.proj ⁻¹' {x}) :
    ∃! ρ : FundamentalGroupoid X ⥤ SingleObj H, L.IsTransport S ρ := by
  have hp := L.isQuotientCoveringMap_proj
  have := hp.isCancelSMul
  let ρ₀ : FundamentalGroupoid X ⥤ SingleObj H :=
    { obj := fun _ => SingleObj.star H
      map := fun {x y} p => Quotient.lift (fun γ => unop ((hp.pathTransport S).toFun γ))
        (fun γ γ' h => congrArg unop ((hp.pathTransport S).map_homotopic h)) p
      map_id := fun x => congrArg unop ((hp.pathTransport S).map_refl x.as)
      map_comp := by
        rintro x y z ⟨γ⟩ ⟨γ'⟩
        exact congrArg unop ((hp.pathTransport S).map_trans γ γ') }
  have h₀ : L.IsTransport S ρ₀ := isTransport_iff.2 fun x y γ => (hp.pathTransport_smul S γ).symm
  refine ⟨ρ₀, h₀, fun ρ hρ => CategoryTheory.Functor.ext (fun _ => rfl) ?_⟩
  rintro x y ⟨γ⟩
  have h := op_injective (IsCancelSMul.right_cancel _ _ (S y.as : L.TotalSpace)
    ((isTransport_iff.1 hρ γ).symm.trans (isTransport_iff.1 h₀ γ)))
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

/-- Over a locally path-connected and semilocally simply connected space every functor on the
fundamental groupoid is the parallel transport of a local system. -/
theorem exists_isTransport [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    (ρ : FundamentalGroupoid X ⥤ SingleObj H) :
    ∃ (L : LocalSystem H X) (S : ∀ x, L.proj ⁻¹' {x}), L.IsTransport S ρ := by
  let τ : PathTransport X Hᵐᵒᵖ :=
    { toFun := fun γ => op (ρ.map (FundamentalGroupoid.fromPath (.mk γ)) : H)
      map_trans := fun γ γ' => congrArg op (ρ.map_comp
        (FundamentalGroupoid.fromPath (.mk γ)) (FundamentalGroupoid.fromPath (.mk γ')))
      map_homotopic := fun h => congrArg (fun p => op (ρ.map p : H))
        ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 h) }
  let L : LocalSystem H X := ofPrincipalBundleB
    { TotalSpace := τ.Cover
      proj := PathTransport.Cover.base
      isQuotientCoveringMap := PathTransport.Cover.isQuotientCoveringMap_base hX }
  refine ⟨L, fun x => ⟨⟨x, 1⟩, rfl⟩, isTransport_iff.2 fun x y γ => ?_⟩
  refine (PathTransport.Cover.monodromy_mk hX γ ⟨⟨x, 1⟩, rfl⟩).trans ?_
  exact PathTransport.Cover.ext rfl ((one_mul _).trans (mul_one _).symm)

/-- The parallel transport read in other points of the fibres: when the points are moved by the
elements `k x` of the group, the transport is conjugated by them. -/
theorem IsTransport.isTransport_iff_of_smul {S' : ∀ x, L.proj ⁻¹' {x}}
    {ρ' : FundamentalGroupoid X ⥤ SingleObj H} (h : L.IsTransport S ρ) (k : X → H)
    (hS : ∀ x, (S' x : L.TotalSpace) = op (k x) • (S x : L.TotalSpace)) :
    L.IsTransport S' ρ' ↔ ∀ ⦃x y : X⦄ (γ : Path x y),
      (ρ.map (FundamentalGroupoid.fromPath (.mk γ)) : H) =
        k y * (ρ'.map (FundamentalGroupoid.fromPath (.mk γ)) : H) * (k x)⁻¹ := by
  have hp := L.isQuotientCoveringMap_proj
  have := hp.isCancelSMul
  refine isTransport_iff.trans (forall₂_congr fun x y => forall_congr' fun γ => ?_)
  have e : S' x = ⟨op (k x) • (S x : L.TotalSpace), (hp.map_smul _).trans (S x).2⟩ :=
    Subtype.ext (hS x)
  rw [e, hp.monodromy_smul (.mk γ) (S x) (op (k x)), isTransport_iff.1 h γ, hS y, ← mul_smul,
    ← mul_smul, ← op_mul, ← op_mul, eq_mul_inv_iff_mul_eq]
  exact ⟨fun h => op_injective (IsCancelSMul.right_cancel _ _ (S y : L.TotalSpace) h),
    fun h => by rw [h]⟩

/-- Isomorphisms of local systems are natural transformations of their parallel transports: for
elements `k x` of the group there is an isomorphism over the base that carries the chosen point
`S x` to `S' x · k x` exactly when the `k x` carry the one transport to the other. -/
theorem IsTransport.exists_homeomorph_iff [LocallyPathConnectedSpace X] {L' : LocalSystem H X}
    {S' : ∀ x, L'.proj ⁻¹' {x}} {ρ' : FundamentalGroupoid X ⥤ SingleObj H}
    (h : L.IsTransport S ρ) (h' : L'.IsTransport S' ρ') (k : X → H) :
    (∃ φ : L.TotalSpace ≃ₜ L'.TotalSpace, (∀ e, L'.proj (φ e) = L.proj e) ∧
      (∀ (g : Hᵐᵒᵖ) e, φ (g • e) = g • φ e) ∧
        ∀ x, φ (S x) = op (k x) • (S' x : L'.TotalSpace)) ↔
      ∀ ⦃x y : X⦄ (γ : Path x y), (ρ'.map (FundamentalGroupoid.fromPath (.mk γ)) : H) =
        k y * (ρ.map (FundamentalGroupoid.fromPath (.mk γ)) : H) * (k x)⁻¹ := by
  have hp := L.isQuotientCoveringMap_proj
  have hp' := L'.isQuotientCoveringMap_proj
  have := hp'.isCancelSMul
  let S₁ : ∀ x, L'.proj ⁻¹' {x} := fun x =>
    ⟨op (k x) • (S' x : L'.TotalSpace), (hp'.map_smul _).trans (S' x).2⟩
  rw [← h'.isTransport_iff_of_smul (S' := S₁) k fun x => rfl]
  refine ⟨fun ⟨φ, hφp, hφG, hφS⟩ => isTransport_iff.2 fun x y γ => ?_, fun h₁ => ?_⟩
  · have e : S₁ x = ⟨φ (S x), (hφp _).trans (S x).2⟩ := Subtype.ext (hφS x).symm
    have e' : (S₁ y : L'.TotalSpace) = φ (S y) := (hφS y).symm
    rw [e, e', ← hφG, ← isTransport_iff.1 h γ]
    exact (hp.isCoveringMap.map_monodromy hp'.isCoveringMap φ.continuous hφp (.mk γ) (S x)).symm
  · have hS : ∀ ⦃x y : X⦄ (γ : Path x y),
        (hp.pathTransport S).toFun γ = (hp'.pathTransport S₁).toFun γ := fun x y γ => by
      have := hp.isCancelSMul
      rw [IsCancelSMul.right_cancel _ _ (S y : L.TotalSpace)
          ((hp.pathTransport_smul S γ).trans (isTransport_iff.1 h γ)),
        IsCancelSMul.right_cancel _ _ (S₁ y : L'.TotalSpace)
          ((hp'.pathTransport_smul S₁ γ).trans (isTransport_iff.1 h₁ γ))]
    obtain ⟨φ, hφ, hφp, hφG, hφS⟩ := hp.exists_isHomeomorph_of_pathTransport_eq hp' S S₁ hS
    exact ⟨hφ.homeomorph φ, hφp, hφG, hφS⟩

end Topology.LocalSystem
