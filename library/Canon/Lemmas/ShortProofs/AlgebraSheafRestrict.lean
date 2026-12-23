/-
Restriction of sheaves of algebras along open immersions.
-/
import Canon.Lemmas.ShortProofs.AlgebraSheafCoherent

/-!
# Coherent algebras restrict to coherent algebras on open subschemes

## Main definitions

* `ShortProofs.AlgebraSheafRestrict.restrict f A`: the pullback of a sheaf of rings along an open
  immersion, receiving the structure sheaf by `restrictMap f ι`.

## Main results

* `ShortProofs.AlgebraSheafRestrict.isCoherent_restrict`: the pullback of a coherent algebra along
  an open immersion is coherent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite CoherentRing

namespace ShortProofs.AlgebraSheafRestrict

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {A : TopCat.Sheaf RingCat.{u} X}

/-- The pullback of a sheaf of rings along an open immersion: its sections over `V` are those over
the image of `V`. -/
def restrict (A : TopCat.Sheaf RingCat.{u} X) : TopCat.Sheaf RingCat.{u} Y :=
  ⟨f.opensFunctor.op ⋙ A.presheaf, TopCat.Presheaf.isSheaf_of_isOpenEmbedding f.isOpenEmbedding
    A.property⟩

/-- The map from the structure sheaf to the pullback. -/
def restrictMap (ι : X.ringCatSheaf ⟶ A) : Y.ringCatSheaf ⟶ restrict f A :=
  ⟨{ app := fun V => (forget₂ CommRingCat RingCat).map (f.appIso V.unop).inv ≫
      ι.hom.app (op (f ''ᵁ V.unop))
     naturality := fun V W h => by
      have h1 := congrArg (forget₂ CommRingCat RingCat).map
        (f.appIso_inv_naturality (U := V.unop) (V := W.unop) h)
      have h2 := ι.hom.naturality (f.opensFunctor.op.map h)
      rw [Functor.map_comp, Functor.map_comp] at h1
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm))) }⟩

/-- Modules that are coherent over one of two isomorphic rings are so over the other. -/
theorem coherent_of_ringEquiv {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [Module S M] (e : R ≃+* S) (he : ∀ (r : R) (m : M), e r • m = r • m)
    (h : Module.Finite R M ∧ ∀ (n : ℕ) (φ : (Fin n → R) →ₗ[R] M), (LinearMap.ker φ).FG) :
    Module.Finite S M ∧ ∀ (n : ℕ) (φ : (Fin n → S) →ₗ[S] M), (LinearMap.ker φ).FG := by
  let := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) S := isLocalization_bot_of_ringEquiv e
  have : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul he
  have : IsLocalizedModule (⊥ : Submonoid R) (LinearMap.id : M →ₗ[R] M) := ⟨fun x => by
    rw [Submonoid.mem_bot.1 x.2, map_one]
    exact isUnit_one, fun y => ⟨(y, 1), one_smul _ y⟩, fun h => ⟨1, congrArg _ h⟩⟩
  have := h.1
  exact ⟨Module.Finite.of_isLocalizedModule ⊥ (LinearMap.id : M →ₗ[R] M),
    ker_fg_of_isLocalizedModule ⊥ (LinearMap.id : M →ₗ[R] M) h.2⟩

/-- What `InvertsOn` says of a basic open it says of every open equal to that one. -/
theorem inverts_of_eq {ι : X.ringCatSheaf ⟶ A} {U W : X.Opens} {g : Γ(X, U)}
    (hW : W = X.basicOpen g) (i : W ⟶ U) (h : AlgebraSheaf.InvertsOn A ι U g) :
    let c : A.presheaf.obj (op U) := ι.hom.app (op U) g
    let res : A.presheaf.obj (op U) →+* A.presheaf.obj (op W) := (A.presheaf.map i.op).hom
    IsUnit (res c) ∧ (∀ y, ∃ (a : A.presheaf.obj (op U)) (n : ℕ), res a = res (c ^ n) * y) ∧
      ∀ a, res a = 0 → ∃ n : ℕ, c ^ n * a = 0 := by
  subst hW
  exact h

/-- The pullback of a coherent algebra along an open immersion is coherent. -/
theorem isCoherent_restrict {ι : X.ringCatSheaf ⟶ A} (h : AlgebraSheaf.IsCoherent A ι) :
    AlgebraSheaf.IsCoherent (restrict f A) (restrictMap f ι) := by
  obtain ⟨hc, hq, hf⟩ := h
  have hc' : AlgebraSheaf.IsCentral (restrict f A) (restrictMap f ι) := fun V c a =>
    hc (f ''ᵁ V) ((f.appIso V).inv c) a
  refine ⟨hc', fun V g => ?_, fun V => ?_⟩
  · exact inverts_of_eq (Scheme.image_basicOpen f g)
      (f.opensFunctor.map (homOfLE (Y.basicOpen_le g)))
      (hq ⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩ ((f.appIso V).inv g))
  · let := AlgebraSheaf.sectionsAlgebra A ι hc (f ''ᵁ V)
    let := AlgebraSheaf.sectionsAlgebra (restrict f A) (restrictMap f ι) hc' V
    let e : Γ(X, f ''ᵁ V) ≃+* Γ(Y, V) := (f.appIso V).commRingCatIsoToRingEquiv
    let : Module Γ(Y, V) (A.presheaf.obj (op (f ''ᵁ V))) :=
      inferInstanceAs (Module Γ(Y, V) ((restrict f A).presheaf.obj (op V)))
    refine coherent_of_ringEquiv (M := A.presheaf.obj (op (f ''ᵁ V))) e (fun r m => ?_)
      (hf ⟨f ''ᵁ V, V.2.image_of_isOpenImmersion f⟩)
    exact congrArg (fun c => ι.hom.app (op (f ''ᵁ V)) c * m) (e.symm_apply_apply r)

end ShortProofs.AlgebraSheafRestrict

end
