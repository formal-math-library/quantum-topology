import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionTensor
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPair

/-!
# Isomorphisms over an open commuting with the second action

Let `E` receive a tensor pair `S ⟶ E ⟵ P`, let `D` be open and `M`, `N` modules over `E`. An
isomorphism over `D` of the underlying `S`-modules which commutes with the action of `P` is linear
over `E`, so it gives an isomorphism of the sections supported in `D`.

## Main results

* `ClassicalLanglands.IsTensorPair.nonempty_sectionsSupportedIn_iso_of_restrictModules`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite LanglandsStatement

namespace SatakePackage.ClassicalLanglands.IsTensorPair

open _root_.ClassicalLanglands

open SatakePackage

variable {X : TopCat.{u}} {S P E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {K : Type u} [CommRing K]
  {cS : ∀ U : Opens X, K →+* S.obj.obj (op U)} {cP : ∀ U : Opens X, K →+* P.obj.obj (op U)}
  {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q} (h : IsTensorPair cS cP φ₀ π₀) {toE : Q ⟶ E.obj}
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE]
  {φ : S ⟶ E} {π : P ⟶ E} (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

include h hφ hπ in
/-- **An isomorphism over `D` of `S`-modules commuting with `P`** gives one of the sections
supported in `D`. -/
theorem nonempty_sectionsSupportedIn_iso_of_restrictModules (D : Opens X)
    {M N : SheafOfModules.{u} E}
    (χ : (restrictModules D S).obj ((SheafOfModules.restrictScalars φ).obj M) ≅
      (restrictModules D S).obj ((SheafOfModules.restrictScalars φ).obj N))
    (hχ : ∀ (W : Opens ((Opens.toTopCat X).obj D)) (s : P.obj.obj (op ((openImage D).obj W)))
      (x : M.val.obj (op ((openImage D).obj W))),
      (χ.hom.val.app (op W) (π.hom.app _ s • x) : N.val.obj (op ((openImage D).obj W))) =
        π.hom.app (op ((openImage D).obj W)) s •
          (show N.val.obj (op ((openImage D).obj W)) from χ.hom.val.app (op W) x)) :
    Nonempty (sectionsSupportedIn M D ≅ sectionsSupportedIn N D) := by
  let tr : Opens X → Opens ((Opens.toTopCat X).obj D) := fun W => (Opens.map D.inclusion').obj W
  have hle : ∀ W, D ⊓ W ≤ (openImage D).obj (tr W) := fun W x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hge : ∀ W, (openImage D).obj (tr W) ≤ W := openImage_obj_map_le D
  let χ' : ∀ W : Opens ((Opens.toTopCat X).obj D),
      M.val.obj (op ((openImage D).obj W)) →+ N.val.obj (op ((openImage D).obj W)) := fun W =>
    (χ.hom.val.app (op W)).hom.toAddMonoidHom
  let f : ∀ W : Opens X, M.val.obj (op W) →+ N.val.obj (op (D ⊓ W)) := fun W =>
    (resHom N (hle W)).comp ((χ' (tr W)).comp (resHom M (hge W)))
  have hnat : ∀ {W W' : Opens ((Opens.toTopCat X).obj D)} (i : W' ≤ W)
      (x : M.val.obj (op ((openImage D).obj W))),
      χ' W' (resHom M ((openImage D).map (homOfLE i)).le x) =
        resHom N ((openImage D).map (homOfLE i)).le (χ' W x) := fun {_ _} i x =>
    PresheafOfModules.naturality_apply χ.hom.val (homOfLE i).op x
  let c : M ⟶ (openDirectImage D).obj N := h.homMk hφ hπ f (fun {U V} i x => by
      refine Eq.trans ?_ (resHom_resHom N (inf_le_inf_left D i) (hle U) _).symm
      refine Eq.trans ?_ (resHom_resHom N (hle V)
        ((openImage D).map (homOfLE (show tr V ≤ tr U from fun _ hy => i hy))).le _)
      refine congrArg (resHom N (hle V)) ?_
      refine Eq.trans ?_ (hnat (show tr V ≤ tr U from fun _ hy => i hy) _)
      exact congrArg (χ' (tr V))
        ((resHom_resHom M (hge V) i x).trans (resHom_resHom M _ (hge U) x).symm))
    (fun W s x => by
      refine (congrArg (fun y => resHom N (hle W) (χ' (tr W) y)) (resHom_smul M _ _ x)).trans ?_
      rw [← NatTrans.naturality_apply φ.hom (homOfLE (hge W)).op s]
      refine (congrArg (resHom N (hle W)) ((χ.hom.val.app (op (tr W))).hom.map_smul
        (S.obj.map (homOfLE (hge W)).op s) (resHom M (hge W) x))).trans ?_
      refine (resHom_smul N (hle W) _ _).trans ?_
      refine congrArg (fun r : E.obj.obj (op (D ⊓ W)) => r • (f W x)) ?_
      refine (congrArg (E.obj.map (homOfLE (hle W)).op)
        (NatTrans.naturality_apply φ.hom (homOfLE (hge W)).op s)).trans ?_
      exact ConcreteCategory.congr_hom ((E.obj.map_comp _ _).symm.trans
        (congrArg E.obj.map (Subsingleton.elim _ _))) _)
    fun W s x => by
      refine (congrArg (fun y => resHom N (hle W) (χ' (tr W) y)) (resHom_smul M _ _ x)).trans ?_
      rw [← NatTrans.naturality_apply π.hom (homOfLE (hge W)).op s]
      refine (congrArg (resHom N (hle W)) (hχ (tr W) _ (resHom M (hge W) x))).trans ?_
      refine (resHom_smul N (hle W) _ _).trans ?_
      refine congrArg (fun r : E.obj.obj (op (D ⊓ W)) => r • (f W x)) ?_
      refine (congrArg (E.obj.map (homOfLE (hle W)).op)
        (NatTrans.naturality_apply π.hom (homOfLE (hge W)).op s)).trans ?_
      exact ConcreteCategory.congr_hom ((E.obj.map_comp _ _).symm.trans
        (congrArg E.obj.map (Subsingleton.elim _ _))) _
  let r : N ⟶ (openDirectImage D).obj N := toDirectImage (sectionsSupportedInι N D)
  have hres : ∀ (L : SheafOfModules.{u} E) {V V' : Opens X} (a : V' ≤ V) (b : V ≤ V'),
      Function.Bijective (resHom L a) := fun L V V' a b =>
    Function.bijective_iff_has_inverse.2 ⟨resHom L b,
      fun x => (resHom_resHom L b a x).trans (restrictSection_self L x),
      fun x => (resHom_resHom L a b x).trans (restrictSection_self L x)⟩
  have hc : IsIso (sectionsSupportedInMap c D) := isIso_sectionsSupportedInMap D c fun V hV => by
    have hV' : V ≤ D ⊓ V := le_inf hV le_rfl
    have hb : Function.Bijective (χ' (tr V)) := ConcreteCategory.bijective_of_isIso
      ((PresheafOfModules.evaluation _ (op (tr V))).map ((SheafOfModules.forget _).map χ.hom))
    exact ((hres N (hle V) ((hge V).trans hV')).comp hb).comp
      (hres M (hge V) (hV'.trans (hle V)))
  have hr : IsIso (sectionsSupportedInMap r D) := isIso_sectionsSupportedInMap D r fun V hV =>
    hres N (inf_le_right : D ⊓ V ≤ V) (le_inf hV le_rfl)
  exact ⟨asIso (sectionsSupportedInMap c D) ≪≫ (asIso (sectionsSupportedInMap r D)).symm⟩

end SatakePackage.ClassicalLanglands.IsTensorPair

end
