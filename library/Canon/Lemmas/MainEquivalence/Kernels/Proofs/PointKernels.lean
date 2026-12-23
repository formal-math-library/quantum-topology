import Canon.Lemmas.MainEquivalence.DegreeParts.AveragedIsos
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantDirectImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Products with a kernel that is trivial at a point

A finite group acts on a sheaf `C` on `A × (L × W)`.  If its product with a kernel on `L × V` comes
from `A × W`, and the kernel is trivial at a point of `L`, then the product is the inverse image of
`C` at this point, with its action.  The isomorphism is an average over the group.

## Main definitions

* `SatakeTheory.MainEquivalence.middleSection`: the inclusion of `A × W` at a point of `L`.

## Main results

* `ActedSheaf.exists_pullback_iso`: averages of isomorphisms of sheaves.
* `ActedSheaf.exists_iso_ofKernel`: products with a kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence

section Sections

variable {k : Type u} [Field k] {A L V W W' : Prestack k} (τ : point k ⟶ L)

/-- The constant section changes base. -/
theorem comp_lift_toPoint (g : W ⟶ W') : g ≫ prod.lift (toPoint W' ≫ τ) (𝟙 W') =
    prod.lift (toPoint W ≫ τ) (𝟙 W) ≫ prod.map (𝟙 L) g := by
  have h : g ≫ toPoint W' = toPoint W := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w _))
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.lift_fst, Category.assoc, prodMap_fst, prod.lift_fst, ← Category.assoc,
      h]
  · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.map_snd, ← Category.assoc,
      prod.lift_snd, Category.comp_id, Category.id_comp]

variable (A W) in
/-- The section of a product at a point of the middle factor. -/
def middleSection : prod A W ⟶ prod A (prod L W) :=
  prod.map (𝟙 A) (prod.lift (toPoint W ≫ τ) (𝟙 W))

theorem middleSection_snd : middleSection A W τ ≫ prod.map (𝟙 A) (prod.snd L W) = 𝟙 _ :=
  (prodMap_of_comp A (prod.lift_snd _ _)).trans (prodMap_id A W)

theorem map_middleSection (g : W ⟶ W) : prod.map (𝟙 A) g ≫ middleSection A W τ =
    middleSection A W τ ≫ prod.map (𝟙 A) (prod.map (𝟙 L) g) :=
  (prodMap_of_comp A (comp_lift_toPoint τ g)).trans (prodMap_of_comp A rfl).symm

theorem middleSection_kernel (f : W ⟶ V) :
    middleSection A W τ ≫ prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫ prod.snd A (prod L V) =
      (prod.snd A W ≫ f) ≫ prod.lift (toPoint V ≫ τ) (𝟙 V) := by
  rw [prod.map_snd, middleSection, ← Category.assoc, prod.map_snd, Category.assoc, Category.assoc,
    comp_lift_toPoint]

end Sections

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along a map with a section. -/
theorem colourPullback_comp_section {P Q : Prestack k} {p : Q ⟶ P} {v : P ⟶ Q} (h : v ≫ p = 𝟙 P) :
    colourPullback p ⋙ colourPullback v = 𝟭 (sheafColours P) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_id h
  exact Functor.ext_of_iso e _ he

namespace ActedSheaf

variable {H : Type*} [Group H] {P Q : Prestack k} {t : H → (P ⟶ P)}
  {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)} {s : H → (Q ⟶ Q)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {v : P ⟶ Q} (hv : ∀ σ, t σ ≫ v = v ≫ s σ)

/-- The inverse image of a product with a sheaf from a base that becomes trivial. -/
theorem exists_iso_pullback_tensor (C : ActedSheaf hs) {Q' B : Prestack k} {b' : Q ⟶ Q'}
    (hb' : ∀ σ, s σ ≫ b' = b') {b : P ⟶ B} (hb : ∀ σ, t σ ≫ b = b) {G : sheafColours Q'}
    {G' : sheafColours B} (e : (colourPullback v).obj ((colourPullback b').obj G) =
      (colourPullback b).obj G') (i : G' ≅ 𝟙_ (sheafColours B)) :
    ∃ ρ : (C.pullback ht v hv).obj ≅ ((C.tensor (ofBase hb' G)).pullback ht v hv).obj,
      (C.pullback ht v hv).IsEquivariant ((C.tensor (ofBase hb' G)).pullback ht v hv) ρ.hom := by
  let r := C.pullback ht v hv
  let K := ofBase (ht := hs) hb' G
  have h₁ := isEquivariant_unit hb r
  have h₂ : (ofBase (ht := ht) hb (𝟙_ _)).IsEquivariant (ofBase (ht := ht) hb G')
      ((colourPullback b).map i.inv) := ActedObject.isEquivariant_ofFixed _ _
  have h₃ : (ofBase (ht := ht) hb G').IsEquivariant (K.pullback ht v hv) (eqToIso e).inv :=
    ActedObject.IsEquivariant.inv (c := K.pullback ht v hv) (c' := ofBase (ht := ht) hb G')
      (θ := eqToIso e) (isEquivariant_eqToHom_ofBase hb' hb e)
  have h₄ := isEquivariant_tensorHom (ActedObject.isEquivariant_id r) (h₂.comp h₃)
  have h₅ := isEquivariant_μ ht v hv C K
  exact ⟨(((ρ_ r.obj).symm ≪≫ whiskerLeftIso r.obj (Functor.Monoidal.εIso (colourPullback b))) ≪≫
    (Iso.refl r.obj ⊗ᵢ ((colourPullback b).mapIso i.symm ≪≫ (eqToIso e).symm))) ≪≫
      Functor.Monoidal.μIso (colourPullback v) C.obj K.obj, (h₁.comp h₄).comp h₅⟩

attribute [local instance] additiveColours

variable [Finite H] {p : Q ⟶ P} (hp : ∀ σ, s σ ≫ p = p ≫ t σ) (h : v ≫ p = 𝟙 P)

include h in
/-- **Averages of isomorphisms of sheaves** over a finite group, with their inverse images along
maps that make the actions trivial. -/
theorem exists_pullback_iso (R : ActedSheaf ht) (X : ActedSheaf hs)
    {ρ : R.obj ≅ (X.pullback ht v hv).obj} (hρ : R.IsEquivariant (X.pullback ht v hv) ρ.hom)
    (φ₀ : (R.pullback hs p hp).obj ≅ X.obj)
    (hi : ∀ g : (R.pullback hs p hp).obj ⟶ (R.pullback hs p hp).obj,
      IsIso ((colourPullback v).map g) → IsIso g) :
    ∃ φ : (R.pullback hs p hp).obj ≅ X.obj, (R.pullback hs p hp).IsEquivariant X φ.hom ∧
      ∃ ρ' : R.obj ≅ R.obj, ∀ {Y : Prestack k} (y : Y ⟶ Q), (∀ σ, y ≫ s σ = y) →
        (∀ σ, ∃ h, (colourPullback y).map ((R.pullback hs p hp).move σ).hom = eqToHom h) →
          (∀ σ, ∃ h, (colourPullback y).map (X.move σ).hom = eqToHom h) →
            (colourPullback y).map φ.hom =
              (colourPullback y).map ((colourPullback p).map ρ'.hom ≫ φ₀.hom) := by
  have (σ : H) : (colourPullback (t σ)).Additive := additive_colourPullback _
  have (σ : H) : (colourPullback (s σ)).Additive := additive_colourPullback _
  have : (colourPullback v).Additive := additive_colourPullback _
  have : (colourPullback p).Additive := additive_colourPullback _
  have hi' (g : (R.pullback hs p hp).obj ⟶ X.obj) (_ : IsIso ((colourPullback v).map g)) :
      IsIso g := by
    have := hi (g ≫ φ₀.inv) (by rw [Functor.map_comp]; infer_instance)
    exact IsIso.of_isIso_comp_right g φ₀.inv
  obtain ⟨φ, hφ, -, ρ', h'⟩ := ActedObject.exists_equivariant_iso R X _ _
    (colourPullback_comp_section h) hρ φ₀ hi' fun _ hn => isIso_nsmul_id_sheafColours hn _
  refine ⟨φ, hφ, ρ', fun y hy => ?_⟩
  have : (colourPullback y).Additive := additive_colourPullback _
  exact h' _ fun σ => colourPullback_of_comp (hy σ)

end ActedSheaf

variable {A L V W : Prestack k} (τ : point k ⟶ L) {H : Type*} [Group H] [Finite H]
  {s : H → (W ⟶ W)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)) {f : W ⟶ V} (hf : ∀ σ, s σ ≫ f = f)

/-- The inverse image of a sheaf with an action at a point of the middle factor. -/
abbrev ActedSheaf.atPoint
    (C : ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ))) :
    ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ) :=
  C.pullback (fun σ τ => prodMap_of_comp A (hs σ τ)) (middleSection A W τ) fun σ =>
    map_middleSection τ (s σ)

/-- **The product with a kernel that is trivial at a point** comes from the first and last
factors. -/
theorem ActedSheaf.exists_iso_ofKernel (K : sheafColours (prod L V))
    (i : (colourPullback (prod.lift (toPoint V ≫ τ) (𝟙 V))).obj K ≅ 𝟙_ (sheafColours V))
    (C : ActedSheaf fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))
    (hC : toSkeleton (overProduct hs L (atPoint τ hs C)).obj =
      toSkeleton (C.tensor (ofKernel hs hf A K)).obj)
    (hi : ∀ {M N : sheafColours (prod A W)}
      (g : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj M ⟶
        (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj N),
      IsIso ((colourPullback (middleSection A W τ)).map g) → IsIso g) :
    ∃ φ : (overProduct hs L (atPoint τ hs C)).obj ≅ (C.tensor (ofKernel hs hf A K)).obj,
      (overProduct hs L (atPoint τ hs C)).IsEquivariant (C.tensor (ofKernel hs hf A K)) φ.hom := by
  obtain ⟨ρ, hρ⟩ := C.exists_iso_pullback_tensor (ht := fun σ τ => prodMap_of_comp A (hs σ τ))
    (fun σ => map_middleSection τ (s σ)) (fun σ => prodMap_of_comp A (prodMap_of_comp L (hf σ)))
    (b := prod.snd A W ≫ f) (fun σ => by
      rw [← Category.assoc, prod.map_snd, Category.assoc, hf])
    (G := (colourPullback (prod.snd A (prod L V))).obj K)
    ((congrArg (colourPullback (middleSection A W τ)).obj
      (Functor.congr_obj (colourPullback_of_comp rfl) K)).trans
        (colourPullback_obj_eq (middleSection_kernel τ f) K)) i
  obtain ⟨φ₀⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hC
  obtain ⟨φ, hφ, -⟩ := (atPoint τ hs C).exists_pullback_iso _ _ (middleSection_snd τ) _ hρ φ₀ hi
  exact ⟨φ, hφ⟩

end SatakeTheory.MainEquivalence

end
