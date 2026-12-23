/-
When the map of twisted chains induced by a change of groups is an isomorphism.
-/
import Canon.Lemmas.Links3.TwistedHomology.Shapiro

/-!
# Isomorphisms of twisted chains

A surjective homomorphism of groups, with bijective maps of the simplicial sets on which they act
and of their representations, induces an isomorphism of the twisted chains
(`isIso_twistedChainsMap`, `twistedChainsMapIso`).  A map of simplicial sets with actions of two
groups is also a map for the actions of a subgroup of the first and of its image in the second
(`subgroupSimplicialMap`). -/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Published3.TwistedHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {e : G →* H} {A : Rep.{u} k G}
  {B : Rep.{u} k H} {L : SimplicialObject (Action (Type u) G)}
  {M : SimplicialObject (Action (Type u) H)} {θ : L ⟶ M ⋙ Action.res (Type u) e}
  {φ : A ⟶ Rep.res e B}

/-- The map of twisted chains induced by `(e, θ, φ)` is an isomorphism if `e` is surjective and `θ`
and `φ` are bijective. -/
theorem isIso_twistedChainsMap (he : Function.Surjective e)
    (hθ : ∀ n, Function.Bijective (θ.app n).hom) (hφ : Function.Bijective φ.hom) :
    IsIso (twistedChainsMap e θ φ) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  let θ' : (L.obj (op ⦋n⦌)).V ≃ (M.obj (op ⦋n⦌)).V := Equiv.ofBijective _ (hθ (op ⦋n⦌))
  let φ' : A.V ≃ₗ[k] B.V := LinearEquiv.ofBijective φ.hom.toLinearMap hφ
  have hθ' : ∀ (g : G) y, θ'.symm ((M.obj (op ⦋n⦌)).ρ (e g) y) =
      (L.obj (op ⦋n⦌)).ρ g (θ'.symm y) := by
    intro g y
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((θ.app (op ⦋n⦌)).comm g) (θ'.symm y)).symm
    exact congrArg ((M.obj (op ⦋n⦌)).ρ (e g)) (θ'.apply_symm_apply y).symm
  have hφ' : ∀ (g : G) b, φ'.symm (B.ρ (e g) b) = A.ρ g (φ'.symm b) := by
    intro g b
    rw [LinearEquiv.symm_apply_eq]
    refine Eq.trans ?_ (Rep.hom_comm_apply φ g (φ'.symm b)).symm
    exact congrArg (B.ρ (e g)) (φ'.apply_symm_apply b).symm
  refine isIso_of_twistedChain_inverse _
    (twistedChainsLift (fun y => twistedChain A L n (θ'.symm y) ∘ₗ φ'.symm.toLinearMap) ?_)
    (fun x a => ?_) (fun y b => ?_)
  · intro h y b
    obtain ⟨g, rfl⟩ := he h
    exact (congrArg₂ (fun x a => twistedChain A L n x a) (hθ' g y) (hφ' g b)).trans
      (twistedChain_smul g _ _)
  · refine (congrArg _ (twistedChainsMap_f_twistedChain _ _ _ n x a)).trans ?_
    refine (twistedChainsLift_twistedChain _ _ _ _).trans ?_
    exact congrArg₂ (fun x a => twistedChain A L n x a) (θ'.symm_apply_apply x)
      (φ'.symm_apply_apply a)
  · rw [twistedChainsLift_twistedChain]
    refine (twistedChainsMap_f_twistedChain _ _ _ n _ _).trans ?_
    exact congrArg₂ (fun x a => twistedChain B M n x a) (θ'.apply_symm_apply y)
      (φ'.apply_symm_apply b)

variable (e θ φ) in
/-- The isomorphism of twisted chains induced by `(e, θ, φ)`, for a surjective `e` and bijective `θ`
and `φ`. -/
def twistedChainsMapIso (he : Function.Surjective e) (hθ : ∀ n, Function.Bijective (θ.app n).hom)
    (hφ : Function.Bijective φ.hom) : twistedChains A L ≅ twistedChains B M :=
  haveI := isIso_twistedChainsMap he hθ hφ
  asIso (twistedChainsMap e θ φ)

/-- A map of simplicial sets with actions of `G` and `H`, as a map for the actions of a subgroup of
`G` and of its image. -/
def subgroupSimplicialMap (e : G →* H) (S : Subgroup G) (θ : L ⟶ M ⋙ Action.res (Type u) e) :
    L ⋙ Action.res (Type u) S.subtype ⟶
      (M ⋙ Action.res (Type u) (S.map e).subtype) ⋙ Action.res (Type u) (e.subgroupMap S) where
  app n := ⟨(θ.app n).hom, fun s => (θ.app n).comm (s : G)⟩
  naturality _ _ α := Action.Hom.ext (by
    have h := congrArg Action.Hom.hom (θ.naturality α)
    exact h)

end Published3.TwistedHomology

end
