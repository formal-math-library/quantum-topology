/-
The braided autoequivalence of a product of module categories.
-/
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.Picard.PicardTransportData
import Canon.Lemmas.TensorCat.Picard.ProductTransportAssociator
import Canon.Lemmas.TensorCat.Picard.ProductTransportInduced

/-!
# The braided autoequivalence of a product

A presentation of `Q` as `M ⊠_C N` gives an isomorphism `∂M ⊗ ∂N ⟶ ∂Q`, natural in module
equivalences and compatible with the associativity equivalences.

* `TensorCat.SemisimpleModuleCat.TransportData.Tensors`: the isomorphism of a presentation.
* `TensorCat.SemisimpleModuleCat.TransportData.tensors_naturality`,
  `TensorCat.SemisimpleModuleCat.TransportData.tensors_associativity`: its two properties.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w

namespace SemisimpleModuleCat

namespace TransportData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M N Q M' N' Q' K R X Y : SemisimpleModuleCat k C} {dM : TransportData M} {dN : TransportData N}
  {dQ : TransportData Q} {dM' : TransportData M'} {dN' : TransportData N'}
  {dQ' : TransportData Q'}

/-- A morphism out of a tensor product of twisted functors, without the outer twist. -/
def tensorUntwist (f : dM.aut ⊗ dN.aut ⟶ dQ.aut) :
    productFunctor dM.functor dN.functor ⟶ dQ.functor where
  app := (natTrans f).app
  naturality {_ _} g := (natTrans f).naturality g

/-- The isomorphism `∂M ⊗ ∂N ⟶ ∂Q` of a presentation of `Q` as a product: the identity carries
it from the transport of the product. -/
def Tensors (dM : TransportData M) (dN : TransportData N) (dQ : TransportData Q)
    (c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod)
    (f : dM.aut ⊗ dN.aut ⟶ dQ.aut) : Prop :=
  ∃ eP : Q.TransportIso (productFunctor dM.functor dN.functor),
    TransportIso.IsProduct c dM.transport dN.transport eP ∧
      TransportIso.Carries (underlying (𝟙 Q.toBimod)) eP dQ.transport (tensorUntwist f)

/-- The identity of a bimodule category is an equivalence. -/
theorem isEquivalence_id (M : SemisimpleModuleCat k C) :
    (underlying (𝟙 M.toBimod)).IsEquivalence :=
  inferInstanceAs (𝟭 M.carrier).IsEquivalence

variable (dM dN dQ) in
/-- Every presentation has its isomorphism. -/
theorem exists_tensors (c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod) :
    ∃ f, Tensors dM dN dQ c f := by
  have := dQ.isEquivalence_alphaMinus
  have := isEquivalence_id Q
  obtain ⟨eP, hP⟩ := TransportIso.exists_isProduct c dM.transport dN.transport
  obtain ⟨τ, hτ, h⟩ := TransportIso.exists_carries (underlying (𝟙 Q.toBimod)) eP dQ.transport
  let g : dM.aut ⊗ dN.functorAut ⟶ dQ.functorAut :=
    homMk (F := dM.aut ⊗ dN.functorAut) (G := dQ.functorAut) τ.hom hτ τ.isIso_hom
  let f : dM.aut ⊗ dN.aut ⟶ dQ.aut := (α_ dM.aut dN.functorAut (twistAut C)).inv ≫ g ▷ twistAut C
  have hf : tensorUntwist f = τ.hom := by
    ext x
    exact Category.id_comp (τ.hom.app x)
  exact ⟨f, eP, hP, hf ▸ h⟩

/-- A presentation has only one. -/
theorem Tensors.unique {c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod}
    {f g : dM.aut ⊗ dN.aut ⟶ dQ.aut} (h : Tensors dM dN dQ c f) (h' : Tensors dM dN dQ c g) :
    f = g := by
  have := dQ.isEquivalence_alphaMinus
  have := isEquivalence_id Q
  obtain ⟨e, he, hc⟩ := h
  obtain ⟨e', he', hc'⟩ := h'
  have hc'' : TransportIso.Carries (underlying (𝟙 Q.toBimod)) e dQ.transport (tensorUntwist g) := by
    intro x q
    rw [TransportIso.IsProduct.θ_eq c he he']
    exact hc' x q
  exact BraidedEquivalenceGroupoid.hom_ext fun x =>
    congrArg (fun τ => NatTrans.app τ x) (hc.unique hc'')

/-- Two ways round a triangle of module functors carry the same. -/
theorem carries_eq {L L₁ : C.carrier ⥤ C.carrier} [L.Monoidal] [L₁.Monoidal]
    [Q'.alphaMinus.Faithful] {e : Q.TransportIso L} {e' : Q'.TransportIso L₁}
    {F G : Q.toBimod ⟶ Q'.toBimod} (hF : F.toFunctor.IsEquivalence) (i : G ≅ F) {σ σ' : L ⟶ L₁}
    (h : TransportIso.Carries (underlying F) e e' σ)
    (h' : TransportIso.Carries (underlying G) e e' σ') : σ = σ' :=
  have : (underlying F).IsEquivalence := hF
  h.unique (TransportIso.carries_of_bimoduleIso i h')

/-- **The isomorphisms of presentations are natural** in module equivalences. -/
theorem tensors_naturality {c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod}
    {c' : FinBimodCat.Composite M'.toBimod N'.toBimod Q'.toBimod} {F : M.toBimod ⟶ M'.toBimod}
    {G : N.toBimod ⟶ N'.toBimod} {H : Q.toBimod ⟶ Q'.toBimod} (hF : IsModuleFunctor F)
    (hH : H.toFunctor.IsEquivalence) (hI : c.IsInduced c' F G H)
    {f : dM.aut ⟶ dM'.aut} {g : dN.aut ⟶ dN'.aut} {h : dQ.aut ⟶ dQ'.aut}
    (hf : Names dM dM' F f) (hg : Names dN dN' G g) (hh : Names dQ dQ' H h)
    {ν : dM.aut ⊗ dN.aut ⟶ dQ.aut} {ν' : dM'.aut ⊗ dN'.aut ⟶ dQ'.aut}
    (hν : Tensors dM dN dQ c ν) (hν' : Tensors dM' dN' dQ' c' ν') :
    ν ≫ h = (f ⊗ₘ g) ≫ ν' := by
  have := dQ'.isEquivalence_alphaMinus
  obtain ⟨eP, hP, hc⟩ := hν
  obtain ⟨eP', hP', hc'⟩ := hν'
  let σ : productFunctor dM.functor dN.functor ⟶ productFunctor dM'.functor dN'.functor :=
    Functor.whiskerRight (untwist g) (monodromyTwist C.carrier ⋙ dM.functor) ≫
      Functor.whiskerLeft dN'.functor (Functor.whiskerLeft (monodromyTwist C.carrier) (untwist f))
  have hσ : TransportIso.Carries (underlying H) eP eP' σ :=
    TransportIso.carries_of_isInduced hF hI hP hP' (fun _ => rfl) hf hg
  have h₁ : TransportIso.Carries (underlying (𝟙 Q.toBimod ≫ H)) eP dQ'.transport
      (tensorUntwist ν ≫ untwist h) := fun x q => TransportIso.Carries.comp hc hh x q
  have h₂ : TransportIso.Carries (underlying (H ≫ 𝟙 Q'.toBimod)) eP dQ'.transport
      (σ ≫ tensorUntwist ν') := fun x q => TransportIso.Carries.comp hσ hc' x q
  have := carries_eq hH (Bicategory.rightUnitor H)
    (TransportIso.carries_of_bimoduleIso (Bicategory.leftUnitor H) h₁) h₂
  rw [MonoidalCategory.tensorHom_def']
  exact BraidedEquivalenceGroupoid.hom_ext fun x => congrArg (fun τ => NatTrans.app τ x) this

variable {dK : TransportData K} {dR : TransportData R} {dX : TransportData X}
  {dY : TransportData Y}

/-- **The isomorphisms of presentations are associative.** -/
theorem tensors_associativity {cP : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod}
    {cX : FinBimodCat.Composite Q.toBimod K.toBimod X.toBimod}
    {cQ : FinBimodCat.Composite N.toBimod K.toBimod R.toBimod}
    {cY : FinBimodCat.Composite M.toBimod R.toBimod Y.toBimod} {a : X.toBimod ⟶ Y.toBimod}
    (hcP : IsModuleComposite cP) (ha : FinBimodCat.Composite.IsAssociator cP cX cQ cY a)
    (ha' : a.toFunctor.IsEquivalence) {h : dX.aut ⟶ dY.aut} (hh : Names dX dY a h)
    {νP : dM.aut ⊗ dN.aut ⟶ dQ.aut} {νX : dQ.aut ⊗ dK.aut ⟶ dX.aut}
    {νQ : dN.aut ⊗ dK.aut ⟶ dR.aut} {νY : dM.aut ⊗ dR.aut ⟶ dY.aut}
    (hνP : Tensors dM dN dQ cP νP) (hνX : Tensors dQ dK dX cX νX)
    (hνQ : Tensors dN dK dR cQ νQ) (hνY : Tensors dM dR dY cY νY) :
    νP ▷ dK.aut ≫ νX ≫ h =
      (α_ dM.aut dN.aut dK.aut).hom ≫ dM.aut ◁ νQ ≫ νY := by
  have := dY.isEquivalence_alphaMinus
  obtain ⟨eP, hP, hcP'⟩ := hνP
  obtain ⟨eX, hX, hcX⟩ := hνX
  obtain ⟨eQ, hQ, hcQ⟩ := hνQ
  obtain ⟨eY, hY, hcY⟩ := hνY
  obtain ⟨eX', hX'⟩ := TransportIso.exists_isProduct cX eP dK.transport
  obtain ⟨eY', hY'⟩ := TransportIso.exists_isProduct cY dM.transport eQ
  let σX : productFunctor (productFunctor dM.functor dN.functor) dK.functor ⟶
      productFunctor dQ.functor dK.functor :=
    Functor.whiskerLeft dK.functor
      (Functor.whiskerLeft (monodromyTwist C.carrier) (tensorUntwist νP))
  let σY : productFunctor dM.functor (productFunctor dN.functor dK.functor) ⟶
      productFunctor dM.functor dR.functor :=
    Functor.whiskerRight (tensorUntwist νQ) (monodromyTwist C.carrier ⋙ dM.functor)
  let σ : productFunctor (productFunctor dM.functor dN.functor) dK.functor ⟶
      productFunctor dM.functor (productFunctor dN.functor dK.functor) :=
    { app := fun x => 𝟙 _
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  have hσ : TransportIso.Carries (underlying a) eX' eY' σ :=
    TransportIso.carries_of_isAssociator hcP ha hP hQ hX' hY' fun _ => rfl
  have hσX : TransportIso.Carries (underlying (𝟙 X.toBimod)) eX' eX σX :=
    TransportIso.carries_of_isInduced (F := 𝟙 Q.toBimod) (isModuleFunctor_id Q)
      (isInducedFunctor_id cX.functor) hX' hX
      (τ' := 𝟙 dK.functor) (fun x => by
        change (tensorUntwist νP).app (dK.functor.obj x) =
          (productFunctor dM.functor dN.functor).map (𝟙 (dK.functor.obj x)) ≫
            (tensorUntwist νP).app (dK.functor.obj x)
        rw [CategoryTheory.Functor.map_id, Category.id_comp])
      hcP' (TransportIso.Carries.id dK.transport)
  have hσY : TransportIso.Carries (underlying (𝟙 Y.toBimod)) eY' eY σY :=
    TransportIso.carries_of_isInduced (F := 𝟙 M.toBimod) (isModuleFunctor_id M)
      (isInducedFunctor_id cY.functor) hY' hY
      (τ := 𝟙 dM.functor) (fun x => (Category.comp_id _).symm)
      (TransportIso.Carries.id dM.transport) hcQ
  have h₁ : TransportIso.Carries (underlying (a ≫ 𝟙 Y.toBimod ≫ 𝟙 Y.toBimod)) eX' dY.transport
      (σ ≫ σY ≫ tensorUntwist νY) := fun x q =>
    TransportIso.Carries.comp hσ (fun x q => TransportIso.Carries.comp hσY hcY x q) x q
  have h₂ : TransportIso.Carries (underlying (𝟙 X.toBimod ≫ 𝟙 X.toBimod ≫ a)) eX' dY.transport
      (σX ≫ tensorUntwist νX ≫ untwist h) := fun x q =>
    TransportIso.Carries.comp hσX (fun x q => TransportIso.Carries.comp hcX hh x q) x q
  have := carries_eq ha' (Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor a)
    (TransportIso.carries_of_bimoduleIso
      (Bicategory.whiskerLeftIso a (Bicategory.leftUnitor _) ≪≫ Bicategory.rightUnitor a) h₁) h₂
  exact BraidedEquivalenceGroupoid.hom_ext fun x => congrArg (fun τ => NatTrans.app τ x) this.symm

end TransportData

end SemisimpleModuleCat

end TensorCat

end
