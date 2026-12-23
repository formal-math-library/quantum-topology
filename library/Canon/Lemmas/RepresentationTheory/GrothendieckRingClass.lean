import Canon.RepresentationTheory.RepresentationRing
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.RepresentationTheory.Intertwining

/-!
# Classes of representations in the Grothendieck ring

Isomorphic representations have the same class in `FDRep.GrothendieckRing`, and the class of a
product is the sum of the classes. Conversely the point of a biproduct is the product of the two
summands.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FDRep.GrothendieckRing

variable {G : Type*} [Monoid G]

section

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
  [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
  {ρ : Representation ℝ G V} {σ : Representation ℝ G W}

/-- The morphism of representations given by an intertwining linear map. -/
def fdRepHom (f : V →ₗ[ℝ] W) (hf : ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f) :
    FDRep.of ρ ⟶ FDRep.of σ where
  hom := FGModuleCat.ofHom f
  comm g := by
    ext v
    exact LinearMap.congr_fun (hf g) v

/-- The isomorphism of objects given by an isomorphism of representations. -/
def fdRepIso (e : ρ.Equiv σ) : FDRep.of ρ ≅ FDRep.of σ :=
  Action.mkIso e.toLinearEquiv.toFGModuleCatIso fun g => by
    ext v
    exact LinearMap.congr_fun (e.isIntertwining' g) v

/-- Isomorphic representations have the same class. -/
theorem of_eq_of_equiv (e : ρ.Equiv σ) :
    FDRep.GrothendieckRing.of (FDRep.of ρ) = FDRep.GrothendieckRing.of (FDRep.of σ) := by
  simp only [FDRep.GrothendieckRing.of, congr_toSkeleton_of_iso (fdRepIso e)]

variable (ρ σ) in
/-- The product of two representations, with its projections and inclusions. -/
def prodBicone : Limits.BinaryBicone (FDRep.of ρ) (FDRep.of σ) where
  pt := FDRep.of (ρ.prod σ)
  fst := fdRepHom (LinearMap.fst ℝ V W) fun _ => rfl
  snd := fdRepHom (LinearMap.snd ℝ V W) fun _ => rfl
  inl := fdRepHom (LinearMap.inl ℝ V W) fun _ => LinearMap.ext fun v => by simp
  inr := fdRepHom (LinearMap.inr ℝ V W) fun _ => LinearMap.ext fun v => by simp
  inl_fst := by ext v; rfl
  inl_snd := by ext v; rfl
  inr_fst := by ext v; rfl
  inr_snd := by ext v; rfl

variable (ρ σ) in
/-- The product of two representations is their biproduct. -/
def prodBiconeIsBilimit : (prodBicone ρ σ).IsBilimit :=
  Limits.isBinaryBilimitOfTotal _ <| by
    ext v
    change ((v.1, (0 : W)) + ((0 : V), v.2) : V × W) = v
    exact Prod.ext (add_zero v.1) (zero_add v.2)

/-- The class of the point of a biproduct is the sum of the classes of the summands. -/
theorem of_bicone_pt {V₁ V₂ : FDRep ℝ G} (b : Limits.BinaryBicone V₁ V₂)
    (hb : b.IsBilimit) :
    FDRep.GrothendieckRing.of b.pt =
      FDRep.GrothendieckRing.of V₁ + FDRep.GrothendieckRing.of V₂ := by
  have h : Ideal.Quotient.mk _ (FreeAbelianGroup.of (toSkeleton b.pt) -
      FreeAbelianGroup.of (toSkeleton V₁) - FreeAbelianGroup.of (toSkeleton V₂)) =
      (0 : FDRep.GrothendieckRing G) :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨V₁, V₂, b, ⟨hb⟩, rfl⟩)
  rw [map_sub, map_sub] at h
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h)

variable (ρ σ) in
/-- The class of a product of two representations is the sum of their classes. -/
theorem of_prod :
    FDRep.GrothendieckRing.of (FDRep.of (ρ.prod σ)) =
      FDRep.GrothendieckRing.of (FDRep.of ρ) + FDRep.GrothendieckRing.of (FDRep.of σ) :=
  of_bicone_pt _ (prodBiconeIsBilimit ρ σ)

end

/-- The point of a biproduct of two representations is isomorphic to their product, by the two
projections. -/
def equivProdOfBilimit {V₁ V₂ : FDRep ℝ G} (b : BinaryBicone V₁ V₂) (hb : b.IsBilimit) :
    Representation.Equiv b.pt.ρ (Representation.prod V₁.ρ V₂.ρ) :=
  have hT : b.inl.hom.hom.hom ∘ₗ b.fst.hom.hom.hom + b.inr.hom.hom.hom ∘ₗ b.snd.hom.hom.hom =
      LinearMap.id :=
    congrArg (fun f : b.pt ⟶ b.pt => f.hom.hom.hom) (IsBilimit.binary_total hb)
  have h11 : b.fst.hom.hom.hom ∘ₗ b.inl.hom.hom.hom = LinearMap.id :=
    congrArg (fun f : V₁ ⟶ V₁ => f.hom.hom.hom) b.inl_fst
  have h22 : b.snd.hom.hom.hom ∘ₗ b.inr.hom.hom.hom = LinearMap.id :=
    congrArg (fun f : V₂ ⟶ V₂ => f.hom.hom.hom) b.inr_snd
  have h12 : b.snd.hom.hom.hom ∘ₗ b.inl.hom.hom.hom = 0 :=
    congrArg (fun f : V₁ ⟶ V₂ => f.hom.hom.hom) b.inl_snd
  have h21 : b.fst.hom.hom.hom ∘ₗ b.inr.hom.hom.hom = 0 :=
    congrArg (fun f : V₂ ⟶ V₁ => f.hom.hom.hom) b.inr_fst
  .mk (LinearEquiv.ofLinearMap (b.fst.hom.hom.hom.prod b.snd.hom.hom.hom)
      (b.inl.hom.hom.hom.coprod b.inr.hom.hom.hom)
      (LinearMap.ext fun p => by
        have e11 := LinearMap.congr_fun h11 p.1
        have e21 := LinearMap.congr_fun h21 p.2
        have e12 := LinearMap.congr_fun h12 p.1
        have e22 := LinearMap.congr_fun h22 p.2
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply]
          at e11 e21 e12 e22
        refine Prod.ext ?_ ?_
        · show b.fst.hom.hom.hom (b.inl.hom.hom.hom p.1 + b.inr.hom.hom.hom p.2) = p.1
          rw [map_add, e11, e21, add_zero]
        · show b.snd.hom.hom.hom (b.inl.hom.hom.hom p.1 + b.inr.hom.hom.hom p.2) = p.2
          rw [map_add, e12, e22, zero_add])
      (by rw [LinearMap.coprod_comp_prod, hT]))
    fun g => LinearMap.ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg (fun f : b.pt.V ⟶ V₁.V => f.hom.hom) (b.fst.comm g)) x)
      (LinearMap.congr_fun (congrArg (fun f : b.pt.V ⟶ V₂.V => f.hom.hom) (b.snd.comm g)) x)

end FDRep.GrothendieckRing
