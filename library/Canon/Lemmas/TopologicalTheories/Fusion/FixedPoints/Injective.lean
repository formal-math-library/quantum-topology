/-
A separating point of the unit is separating at every object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SeparatingPoint
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.TransportSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Transparent
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Biadjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RegularBiadjoint
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory

/-!
# Transports of a separating point

Let `r : K A ⟶ K 1` separate the 2-morphisms into an endomorphism `A` of the unit.  When an object
`y` has a dual and 1-morphisms have adjoints, the transport of `r` to `y` separates the
2-morphisms between endomorphisms of `I ⊗ y`: tensored with the dual and bent down to the unit
they are seen by `r`, and bending loses nothing.

## Main results

* `FarTopology.Fusion.injective_bend`: bending with a dual pair is injective on 2-morphisms.
* `FarTopology.Fusion.injective_of_transported`: the transports of a separating point.
* `FarTopology.Fusion.exists_map₂_eq_of_central_of_bijective`: central 2-morphisms at the unit.
-/

universe x w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}

/-- Mapping and composing with a 1-morphism into the image is injective on 2-morphisms when the
image of the 1-morphism followed by a counit is an equivalence. -/
theorem injective_precomp_of_counit {A : Type*} [Bicategory A] {B : Type*} [Bicategory B]
    {F : A ⥤ᵖ B} {G : B ⥤ᵖ A} (ε : Pseudofunctor.StrongTrans (G.comp F) (Pseudofunctor.id B))
    {a : A} {y : B} (u : a ⟶ G.obj y) (c : F.obj (G.obj y) ⟶ y) (hc : c = ε.app y)
    (hE : Bicategory.IsEquivalence (F.map u ≫ c)) {b : B} (h h' : y ⟶ b) :
    Function.Injective fun θ : h ⟶ h' => u ◁ G.map₂ θ := by
  subst hc
  intro θ θ' e
  let c (b : B) : F.obj (G.obj b) ⟶ b := ε.app b
  let m (h : y ⟶ b) : F.map (G.map h) ≫ c b ≅ c y ≫ h := ε.naturality h
  have hm : ∀ t : h ⟶ h', F.map₂ (G.map₂ t) ▷ c b = (m h).hom ≫ c y ◁ t ≫ (m h').inv := by
    intro t
    have n : F.map₂ (G.map₂ t) ▷ c b ≫ (m h').hom = (m h).hom ≫ c y ◁ t :=
      ε.naturality_naturality t
    rw [← cancel_mono (m h').hom, n]
    simp
  have e' := congrArg (fun X => F.map₂ X ▷ c b) e
  simp only [F.map₂_whisker_left, comp_whiskerRight, cancel_epi, cancel_mono, whisker_assoc,
    hm, whiskerLeft_comp, Category.assoc] at e'
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hE θ θ' ?_
  change (F.map u ≫ c y) ◁ θ = (F.map u ≫ c y) ◁ θ'
  rw [comp_whiskerLeft, comp_whiskerLeft, e']

/-- Tensoring with the left object of a dual pair and composing with its coevaluation is injective
on 2-morphisms out of the right object. -/
theorem injective_bend (P : MZ.DualPair) {b : Z}
    (g g' : MZ.tensorObj MZ.tensorUnit.unit P.right ⟶ b) :
    Function.Injective fun ψ : g ⟶ g' =>
      (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) P.coev ≫
          MZ.assocInvApp MZ.tensorUnit.unit P.right P.left) ◁
        MZ.tensor.map₂ (f := g ×ₘ 𝟙 P.left) (g := g' ×ₘ 𝟙 P.left) (ψ ×ₘ 𝟙 (𝟙 P.left)) := by
  let I := MZ.tensorUnit.unit
  let L := P.left
  let R := P.right
  let F := (ModuleTwoCategory.regular MZ).freeFunctor R
  let G := (ModuleTwoCategory.regular MZ).freeFunctor L
  let u : I ⟶ MZ.tensorObj (MZ.tensorObj I R) L :=
    P.coev ≫ MZ.tensorHom (MZ.lInv R) (𝟙 L)
  obtain ⟨η, ⟨iη⟩⟩ := ModuleTwoFunctor.exists_app_unit_iso
    (F := ModuleTwoFunctor.id (ModuleTwoCategory.regular MZ)) (G := F.comp G) u
  obtain ⟨ε, ⟨iε⟩⟩ := ModuleTwoFunctor.exists_app_unit_iso
    (F := G.comp F) (G := ModuleTwoFunctor.id (ModuleTwoCategory.regular MZ))
    (MZ.tensorHom (MZ.tensorUnit.lApp L) (𝟙 R) ≫ P.ev)
  obtain ⟨jη⟩ := ModuleTwoFunctor.nonempty_unitApp η iη I
  obtain ⟨jε⟩ := ModuleTwoFunctor.nonempty_counitApp ε iε R
  let εR : MZ.tensorObj (MZ.tensorObj R L) R ⟶ R := ε.trans.app R
  let εIR : MZ.tensorObj (MZ.tensorObj (MZ.tensorObj I R) L) R ⟶ MZ.tensorObj I R :=
    ε.trans.app (MZ.tensorObj I R)
  let nε : MZ.tensorHom (MZ.tensorHom (MZ.lInv R) (𝟙 L)) (𝟙 R) ≫ εIR ≅ εR ≫ MZ.lInv R :=
    ε.trans.naturality (MZ.lInv R)
  let ν : 𝟙 (MZ.tensorObj I R) ≅ MZ.tensorUnit.lApp R ≫ MZ.lInv R :=
    MonoidalBicategory.modIso MZ.tensorUnit.leftUnitor.unit R
  have hl : Bicategory.IsEquivalence (MZ.lInv R) :=
    ⟨MZ.tensorUnit.lApp R, ⟨(MZ.lInvHomId R).symm⟩, ⟨ν.symm⟩⟩
  let X := MZ.tensorHom P.coev (𝟙 R) ≫ εR
  -- the cusp identifies the zigzag with the left unitor
  let cusp : MZ.lInv R ≫ X ≅ 𝟙 R :=
    whiskerLeftIso _ (whiskerLeftIso _ jε) ≪≫ P.cuspRight
  have hX : Bicategory.IsEquivalence X :=
    Bicategory.IsEquivalence.of_iso
      ((λ_ X).symm ≪≫ whiskerRightIso ν X ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ cusp ≪≫ ρ_ _).symm
      ⟨MZ.lInv R, ⟨ν⟩, ⟨MZ.lInvHomId R⟩⟩
  have hE : Bicategory.IsEquivalence (MZ.tensorHom u (𝟙 R) ≫ εIR) :=
    Bicategory.IsEquivalence.of_iso
      (whiskerRightIso (MZ.compRightId P.coev (MZ.tensorHom (MZ.lInv R) (𝟙 L)) R).symm εIR ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ nε ≪≫ (α_ _ _ _).symm).symm
      (hX.comp hl)
  intro ψ ψ' h
  refine injective_precomp_of_counit ε.trans u εIR rfl hE g g' ?_
  change u ◁ MZ.tensor.map₂ (f := g ×ₘ 𝟙 L) (g := g' ×ₘ 𝟙 L) (ψ ×ₘ 𝟙 (𝟙 L)) =
    u ◁ MZ.tensor.map₂ (f := g ×ₘ 𝟙 L) (g := g' ×ₘ 𝟙 L) (ψ' ×ₘ 𝟙 (𝟙 L))
  let i : u ≅ MZ.rInv I ≫ MZ.tensorHom (𝟙 I) P.coev ≫ MZ.assocInvApp I R L := iη.symm ≪≫ jη
  rw [← cancel_mono (i.hom ▷ MZ.tensorHom g' (𝟙 L)), whisker_exchange, whisker_exchange,
    cancel_epi, comp_whiskerLeft (MZ.rInv I), comp_whiskerLeft (MZ.rInv I), cancel_epi,
    cancel_mono]
  exact congrArg (fun t => MZ.rInv I ◁ t) h

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br C}

/-- Identities are their own transports. -/
theorem Transported.id {b d b' d' : Z} (f : b ⟶ d) (g : b' ⟶ d') :
    Transported K (𝟙 (K.map f)) (𝟙 (K.map g)) (𝟙 (K.map (MZ.tensorHom f g))) := by
  have h := Transported.image (K := K) (𝟙 f) (𝟙 g)
  rw [K.map₂_id, K.map₂_id, show ((𝟙 f) ×ₘ (𝟙 g)) = 𝟙 (f ×ₘ g) from rfl, MZ.tensor.map₂_id,
    K.map₂_id] at h
  exact h

/-- Separation is inherited from a whiskering on the right by an equivalence. -/
theorem Separates.of_imageRight {A : Type*} [Bicategory A] {D : Type*} [Bicategory D]
    {F : A ⥤ᵖ D} {a b c : A} {P Q : a ⟶ b} {p : F.map P ⟶ F.map Q} {x : b ⟶ c}
    (hx : Bicategory.IsEquivalence x) (h : Separates F
        (Fusion.imageRight F p x)) : Separates F p := by
  intro g φ φ' hφ
  obtain ⟨x', ⟨i⟩, ⟨j⟩⟩ := hx
  refine (postcompEquivalenceOfIso i j a).functor.map_injective (h _ ?_)
  change F.map₂ (φ ▷ x) ≫ Fusion.imageRight F p x = F.map₂ (φ' ▷ x) ≫ Fusion.imageRight F p x
  rw [map₂_comp_imageRight, map₂_comp_imageRight]
  exact congrArg (fun t => Fusion.imageRight F t x) hφ

/-- A square whose image carries `p` to `p'` carries separation from the left to the right. -/
theorem Separates.imageRight_of_square {A : Type*} [Bicategory A] {D : Type*} [Bicategory D]
    {F : A ⥤ᵖ D} {a b c d : A} {P Q : a ⟶ b} {P' Q' : c ⟶ d} {x : b ⟶ d} {z : a ⟶ c}
    {p : F.map P ⟶ F.map Q} {p' : F.map P' ⟶ F.map Q'} {n : P ≫ x ≅ z ≫ P'}
    {m : Q ≫ x ≅ z ≫ Q'} (hs : LegsComm (F.mapSquare n) (F.mapSquare m) p p')
    (h : Separates F (Fusion.imageLeft F z p')) : Separates F (Fusion.imageRight F p x) := by
  refine h.of_iso n m.symm ?_
  rw [← cancel_mono (F.map₂ m.hom), imageRight_mapSquare hs]
  simp [← PrelaxFunctor.map₂_comp]

/-- A square whose image carries `p` to `p'` carries separation from the right to the left. -/
theorem Separates.imageLeft_of_square {A : Type*} [Bicategory A] {D : Type*} [Bicategory D]
    {F : A ⥤ᵖ D} {a b c d : A} {P Q : a ⟶ b} {P' Q' : c ⟶ d} {x : b ⟶ d} {z : a ⟶ c}
    {p : F.map P ⟶ F.map Q} {p' : F.map P' ⟶ F.map Q'} {n : P ≫ x ≅ z ≫ P'}
    {m : Q ≫ x ≅ z ≫ Q'} (hs : LegsComm (F.mapSquare n) (F.mapSquare m) p p')
    (h : Separates F (Fusion.imageRight F p x)) : Separates F (Fusion.imageLeft F z p') := by
  refine h.of_iso n.symm m ?_
  rw [imageRight_mapSquare hs, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
  simp

/-- Whiskerings on either side commute. -/
theorem imageRight_imageLeft {A : Type*} [Bicategory A] {D : Type*} [Bicategory D] {F : A ⥤ᵖ D}
    {a b c d : A} {P Q : a ⟶ b} {p : F.map P ⟶ F.map Q} (x : c ⟶ a) (y : b ⟶ d) :
    imageRight F (imageLeft F x p) y =
      F.map₂ (α_ x P y).hom ≫ imageLeft F x (imageRight F p y) ≫ F.map₂ (α_ x Q y).inv := by
  simp [imageLeft, imageRight, Pseudofunctor.map₂_associator,
    Pseudofunctor.Whitehead.map₂_associator_inv']

/-- A whiskering on the left respects composites with images. -/
theorem imageLeft_map₂_comp {A : Type*} [Bicategory A] {D : Type*} [Bicategory D] {F : A ⥤ᵖ D}
    {a b c : A} {P P' Q Q' : a ⟶ b} (x : c ⟶ a) (φ : P' ⟶ P) (p : F.map P ⟶ F.map Q)
    (φ' : Q ⟶ Q') :
    imageLeft F x (F.map₂ φ ≫ p ≫ F.map₂ φ') =
      F.map₂ (x ◁ φ) ≫ imageLeft F x p ≫ F.map₂ (x ◁ φ') := by
  simp [imageLeft, Pseudofunctor.map₂_whisker_left]

/-- **The transports of a separating point separate.** -/
theorem injective_of_transported (hadj : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f)
    (P : MZ.DualPair) {A : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    {r : K.map A ⟶ K.map (𝟙 MZ.tensorUnit.unit)} (h₁ : Separates K.toPseudofunctor r)
    (g : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
    {ζ : K.map (MZ.tensorHom A (𝟙 P.right)) ⟶
      K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) (𝟙 P.right))}
    (hζ : Transported K r (𝟙 (K.map (𝟙 P.right))) ζ) :
    Function.Injective fun ψ : MZ.tensorHom g (𝟙 P.right) ⟶ MZ.tensorHom A (𝟙 P.right) =>
      K.map₂ ψ ≫ ζ := by
  let F := K.toPseudofunctor
  let I := MZ.tensorUnit.unit
  -- the point tensored with the unit
  obtain ⟨ζI, hI⟩ := exists_transported r (𝟙 (K.map (𝟙 I)))
  obtain ⟨_, ⟨adj⟩⟩ := (hadj (MZ.tensorUnit.rApp I)).1
  have hI' := Separates.imageRight_of_square hI.rNat (h₁.imageLeft adj)
  have hsI : Separates F ζI := hI'.of_imageRight (ModuleTwoFunctor.isEquivalence_rApp I)
  -- across the coevaluation
  obtain ⟨ζ₃, h₃⟩ := exists_transported r (𝟙 (K.map (MZ.tensorHom (𝟙 P.right) (𝟙 P.left))))
  let τ : 𝟙 I ≫ P.coev ≅ P.coev ≫ MZ.tensorHom (𝟙 P.right) (𝟙 P.left) :=
    λ_ P.coev ≪≫ (ρ_ P.coev).symm ≪≫
      whiskerLeftIso P.coev (MZ.tensorIdIso P.right P.left).symm
  let c' := MZ.tensorHom (𝟙 I) P.coev
  let n := MZ.tensorNat (Bicategory.idNat A) τ
  let m := MZ.tensorNat (Bicategory.idNat (𝟙 I)) τ
  have hsq := Transported.tensorNat (legsComm_mapSquare_idNat r)
    (LegsComm.refl (K.mapSquare τ)) hI h₃
  obtain ⟨_, ⟨adj'⟩⟩ := (hadj c').2
  have hc := Separates.imageLeft_of_square hsq (hsI.imageRight adj')
  -- back across the associator
  obtain ⟨ζ₂, h₂⟩ := exists_transported ζ (𝟙 (K.map (𝟙 P.left)))
  have hassoc := Transported.assocNat hζ h₂ (Transported.id (𝟙 P.right) (𝟙 P.left)) h₃
  let a₀ := MZ.assocApp I P.right P.left
  let q₀ := c' ≫ MZ.assocInvApp I P.right P.left
  let e : q₀ ≫ a₀ ≅ c' :=
    α_ _ _ _ ≪≫ whiskerLeftIso c' (MZ.assocInvHomId I P.right P.left) ≪≫ ρ_ c'
  have hqa : Separates F (imageLeft F (q₀ ≫ a₀) ζ₃) :=
    hc.of_iso (whiskerRightIso e _) (whiskerRightIso e _).symm (by
      rw [← Category.assoc, whiskerRightIso_hom, map₂_whiskerRight_imageLeft, Category.assoc,
        ← PrelaxFunctor.map₂_comp, Iso.symm_hom, whiskerRightIso_inv, ← comp_whiskerRight,
        Iso.hom_inv_id, id_whiskerRight, PrelaxFunctor.map₂_id, Category.comp_id])
  have hq₃ : Separates F (imageLeft F q₀ (imageLeft F a₀ ζ₃)) :=
    hqa.of_iso (α_ _ _ _).symm (α_ _ _ _) (imageLeft_imageLeft q₀ a₀)
  let n₂ := MZ.assocNat A (𝟙 P.right) (𝟙 P.left)
  let m₂ := MZ.assocNat (𝟙 I) (𝟙 P.right) (𝟙 P.left)
  have hq₂ : Separates F (imageLeft F q₀ (imageRight F ζ₂ a₀)) :=
    hq₃.of_iso (whiskerLeftIso q₀ n₂) (whiskerLeftIso q₀ m₂.symm) (by
      rw [whiskerLeftIso_hom, whiskerLeftIso_hom, ← imageLeft_map₂_comp]
      refine congrArg (imageLeft F q₀) ((cancel_mono (F.map₂ m₂.hom)).1 ?_)
      rw [imageRight_mapSquare hassoc, Category.assoc, Category.assoc, Iso.symm_hom,
        ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.comp_id])
  have hs : Separates F (imageLeft F q₀ ζ₂) :=
    (hq₂.of_iso (α_ _ _ _) (α_ _ _ _).symm (imageRight_imageLeft q₀ a₀)).of_imageRight
      ⟨MZ.assocInvApp I P.right P.left, ⟨(MZ.assocHomInvId I P.right P.left).symm⟩,
        ⟨MZ.assocInvHomId I P.right P.left⟩⟩
  intro ψ ψ' hψ
  refine injective_bend P _ _ (hs _ ?_)
  have key : ∀ φ : MZ.tensorHom g (𝟙 P.right) ⟶ MZ.tensorHom A (𝟙 P.right),
      Transported K (K.map₂ φ ≫ ζ) (𝟙 (K.map (𝟙 P.left)))
        (K.map₂ (MZ.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 P.left))) ≫ ζ₂) := fun φ => by
    have h := (Transported.image (K := K) φ (𝟙 (𝟙 P.left))).comp h₂
    rwa [K.map₂_id, Category.id_comp] at h
  have h := key ψ
  rw [show K.map₂ ψ ≫ ζ = K.map₂ ψ' ≫ ζ from hψ] at h
  change F.map₂ (q₀ ◁ _) ≫ _ = F.map₂ (q₀ ◁ _) ≫ _
  rw [map₂_comp_imageLeft, map₂_comp_imageLeft]
  exact congrArg (imageLeft F q₀) (h.unique (key ψ'))

/-- **Central 2-morphisms at the unit come from the source** when every object has a left dual and
the point sees all 2-morphisms. -/
theorem exists_map₂_eq_of_central_of_bijective {k : Type x} [Field k] [IsAlgClosed k]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
    (hnd : IsNondegenerate k Br)
    [IsPresemisimple (MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)]
    [Simple (𝟙 MZ.tensorUnit.unit)]
    [HasKernels (MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)]
    (hadj : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f)
    (hdual : ∀ y : Z, ∃ P : MZ.DualPair, P.right = y)
    {A : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {η : 𝟙 _ ⟶ A}
    (hη : ∀ ψ : 𝟙 MZ.tensorUnit.unit ⟶ A, ∃ c : k, ψ = c • η)
    {r : K.map A ⟶ K.map (𝟙 MZ.tensorUnit.unit)} (η_r : K.map₂ η ≫ r = 𝟙 _)
    (h₁ : ∀ f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
      Function.Bijective fun φ : f ⟶ A => K.map₂ φ ≫ r)
    (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) (θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit))
    (hθ : CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ) : ∃ π, K.map₂ π = θ := by
  refine exists_map₂_eq_of_central hnd hη η_r (h₁ f).2 (fun g y ζ hζ => ?_) hθ
  obtain ⟨P, rfl⟩ := hdual y
  exact injective_of_transported hadj P (fun f => (h₁ f).1) g hζ

end FarTopology.Fusion

end
