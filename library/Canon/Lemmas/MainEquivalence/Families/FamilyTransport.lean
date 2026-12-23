import Canon.Lemmas.MainEquivalence.Families.FamilyStart
import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps
import Canon.Lemmas.MainEquivalence.Kernels.PairsAlong

/-!
# Transport of chains with parameters

A functor from the points of a prestack with parameters to chains over operations gives a map to the
chains over the operation of every parameter.  Along a map of parameters these maps are related by
transport of chains.  So a fibre product over the chains at one parameter is one over those that map
to them, whenever all chains over the first operation come with their images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toOperationFibreMap`: the transport of the chains at one parameter.
* `SatakeTheory.MainEquivalence.isPointEquivalence_pairLift_of_start`
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral InfinityCat
open CategoryTheory.Functor (BaseChange)
open MainEquivalence (transportObj_hom_ext exists_transportHom_comp_eq)
open SatakeTheory.HeckeKernel (pairLift)
open SatakeTheory.CoarseFunctor (invTransformation isIso_transformation_app)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {I O : Type (u + 1)} [Category.{0} I] [Category.{0} O]
  {C : Type (u + 1)} [Category.{u} C] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {P : ClassicalPrestack k} {Γ : I ⥤ Operation π} {Φ : I × P.obj ⥤ C} (hΦ : Φ ⋙ p = Γ.prod P.p)
  {i j : I} (f : i ⟶ j)

/-- The maps of parameters factor through transport. -/
theorem exists_toOperationFibreMap (z : P.obj) :
    ∃ m : (operationTransport p hlift hfac (Γ.map f)).obj
        ((toOperationFibre hlift hfac hΦ i).obj z) ⟶ (toOperationFibre hlift hfac hΦ j).obj z,
      transportHom p hlift (Γ.map f) ((toOperationFibre hlift hfac hΦ i).obj z) ≫ m.1 =
        Φ.map (Prod.mkHom f (𝟙 z)) := by
  refine exists_transportHom_comp_eq hlift hfac (b := (toOperationFibre hlift hfac hΦ j).obj z) _ ?_
  refine (congrArg Prod.fst (CategoryTheory.Functor.congr_hom hΦ (Prod.mkHom f (𝟙 z)))).trans ?_
  simp
  rfl

/-- **The transport of the chains at one parameter** to those at another one. -/
def toOperationFibreMap : (toOperationFibre hlift hfac hΦ i).comp
    (operationTransport p hlift hfac (Γ.map f)) ⟶ toOperationFibre hlift hfac hΦ j where
  app z := (exists_toOperationFibreMap hlift hfac hΦ f z).choose
  naturality z z' m := by
    refine MainEquivalence.operationTransport_map_comp_eq
      (exists_toOperationFibreMap hlift hfac hΦ f z).choose_spec
      (exists_toOperationFibreMap hlift hfac hΦ f z').choose_spec ?_
    refine (Φ.map_comp _ _).symm.trans (Eq.trans ?_ (Φ.map_comp _ _))
    exact congrArg Φ.map (Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
      ((Category.comp_id m).trans (Category.id_comp m).symm))
  isHomLift' z := by
    obtain ⟨m, hm⟩ : ∃ m, m = (exists_toOperationFibreMap hlift hfac hΦ f z).choose := ⟨_, rfl⟩
    have h₀ := (exists_toOperationFibreMap hlift hfac hΦ f z).choose_spec
    rw [← hm] at h₀ ⊢
    have h₁ := (congrArg Prod.snd (p.map_comp _ m.1)).symm.trans
      (congrArg (fun m => (p.map m).2) h₀)
    have h₂ := (congrArg (· ≫ _)
      (congrArg Prod.snd (map_transportHom p hlift (Γ.map f) _))).symm.trans h₁
    have h₃ := congrArg Prod.snd (CategoryTheory.Functor.congr_hom hΦ (Prod.mkHom f (𝟙 z)))
    refine IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj _ z) (BasedFunctor.w_obj _ z)
      ((cancel_epi (eqToHom (transportObj_snd p hlift (Γ.map f) _))).1 (h₂.trans (h₃.trans ?_)))
    simp
    exact (eqToHom_trans _ _).symm

/-- Its composites with the maps to the images. -/
theorem transportHom_comp_toOperationFibreMap (z : P.obj) :
    transportHom p hlift (Γ.map f) ((toOperationFibre hlift hfac hΦ i).obj z) ≫
        Subtype.val ((toOperationFibreMap hlift hfac hΦ f).toNatTrans.app z) =
      Φ.map (Prod.mkHom f (𝟙 z)) :=
  (exists_toOperationFibreMap hlift hfac hΦ f z).choose_spec

/-- The chains at one parameter are natural. -/
theorem comp_toOperationFibre {P' : ClassicalPrestack k}
    (s : P'.toBasedCategory ⥤ᵇ P.toBasedCategory) {Φ' : I × P'.obj ⥤ C}
    (hΦ' : Φ' ⋙ p = Γ.prod P'.p) (h : (𝟭 I).prod s.toFunctor ⋙ Φ = Φ') (i : I) :
    s.comp (toOperationFibre hlift hfac hΦ i) = toOperationFibre hlift hfac hΦ' i := by
  subst h
  rfl

/-- **A fibre product with the chains over the first operation** is one with any prestack of chains
that are equivalent to them and have images. -/
theorem isPointEquivalence_pairLift_of_start {J Q : ClassicalPrestack k} {Ξ : I × J.obj ⥤ C}
    (hΞ : Ξ ⋙ p = Γ.prod J.p) (hU : IsPointEquivalence (toOperationFibre hlift hfac hΞ i))
    (c : P.toBasedCategory ⥤ᵇ J.toBasedCategory) (hc : (𝟭 I).prod c.toFunctor ⋙ Ξ = Φ)
    {q : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {h : Q.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac (Γ.obj j)).toBasedCategory}
    (w : toOperationFibre hlift hfac hΦ j = q.comp h)
    (hE : IsPointEquivalence (pairLift (toOperationFibre hlift hfac hΦ i) q
      (p := operationTransport p hlift hfac (Γ.map f)) (q := h)
        (toOperationFibreMap hlift hfac hΦ f ≫ eqToHom w)))
    (w' : c.comp (toOperationFibre hlift hfac hΞ j) = q.comp h) :
    IsPointEquivalence (pairLift c q (p := toOperationFibre hlift hfac hΞ j) (q := h)
      (eqToHom w')) := by
  subst hc
  let U := toOperationFibre hlift hfac hΞ i
  let t := operationTransport p hlift hfac (Γ.map f)
  have h₁ : IsPointEquivalence (pairLift c q (p := U.comp t) (q := h)
      (toOperationFibreMap hlift hfac hΦ f ≫ eqToHom w)) :=
    (hU.fiberProductMapFst t h).of_comp_hom hE (𝟙 _)
  have h₂ := isPointEquivalence_pairLift_congr h₁
    (invTransformation (toOperationFibreMap hlift hfac hΞ f))
  have e : BasedCategory.whiskerLeft c (invTransformation (toOperationFibreMap hlift hfac hΞ f)) ≫
      toOperationFibreMap hlift hfac hΦ f = 𝟙 (c.comp (toOperationFibre hlift hfac hΞ j)) := by
    refine BasedNatTrans.ext _ _ (NatTrans.ext (funext fun z => ?_))
    have h₃ : Ξ.map (Prod.mkHom f (c.map (𝟙 z))) = Ξ.map (Prod.mkHom f (𝟙 (c.obj z))) :=
      congrArg (fun m => Ξ.map (Prod.mkHom f m)) (c.map_id z)
    have h₄ : (toOperationFibreMap hlift hfac hΦ f).toNatTrans.app z =
        (toOperationFibreMap hlift hfac hΞ f).toNatTrans.app (c.obj z) :=
      transportObj_hom_ext hlift hfac ((transportHom_comp_toOperationFibreMap hlift hfac hΦ f
        z).trans (h₃.trans (transportHom_comp_toOperationFibreMap hlift hfac hΞ f _).symm))
    have := isIso_transformation_app (toOperationFibreMap hlift hfac hΞ f) (c.obj z)
    exact (congrArg (_ ≫ ·) h₄).trans (@IsIso.inv_hom_id _ _ _ _ _ this)
  refine (congrArg (fun θ => IsPointEquivalence (pairLift c q θ)) ?_).mp h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom w) e).trans (Category.id_comp _))

end SatakeTheory.MainEquivalence

end
