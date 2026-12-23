import Canon.Lemmas.ClassicalLanglands.DModule.SupportedHom
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.SatakeTheory.ExtensionByZero.OpenAdjunction

/-!
# Extension by zero in two steps

The extension by zero from the intersection of an open `U` and a closed `C` is that from `C` of the
one from `U`, and the one from `U` is the restriction to `U` followed by its left adjoint. The map
to the whole space is the counit.

## Main results

* `LanglandsStatement.nonempty_extendByZero_inter_iso`
* `LanglandsStatement.exists_comp_leftAdjoint_iso_extendByZero`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A map to a sheaf with support in `Z` factors through an epimorphism that is an isomorphism on
the stalks at the points of `Z`. -/
theorem exists_epi_comp_eq {P A B : SheafOfModules.{u} R} (p : P ⟶ A) [Epi p] (q : P ⟶ B)
    {Z : Set X} (hp : ∀ x ∈ Z, IsIso ((stalkAb R x).map p))
    (hB : ∀ x, x ∉ Z → IsZero ((stalkAb R x).obj B)) : ∃ f : A ⟶ B, p ≫ f = q := by
  have h0 : kernel.ι p ≫ q = 0 := hom_ext_stalkAb fun x => by
    by_cases hx : x ∈ Z
    · have := hp x hx
      have h := (stalkAb R x).map_comp (kernel.ι p) p
      rw [kernel.condition, Functor.map_zero] at h
      have h' : (stalkAb R x).map (kernel.ι p) = 0 := by
        rw [← cancel_mono ((stalkAb R x).map p), ← h, zero_comp]
      rw [Functor.map_comp, h', zero_comp, Functor.map_zero]
    · exact (hB x hx).eq_of_tgt _ _
  exact ⟨Abelian.epiDesc p q h0, Abelian.comp_epiDesc p q h0⟩

/-- Two epimorphisms to sheaves with support in `Z` that are isomorphisms on the stalks at the
points of `Z` are isomorphic. -/
theorem exists_iso_of_epi {P A B : SheafOfModules.{u} R} (p : P ⟶ A) [Epi p] (q : P ⟶ B)
    {Z : Set X} (hp : ∀ x ∈ Z, IsIso ((stalkAb R x).map p))
    (hq : ∀ x ∈ Z, IsIso ((stalkAb R x).map q))
    (hA : ∀ x, x ∉ Z → IsZero ((stalkAb R x).obj A))
    (hB : ∀ x, x ∉ Z → IsZero ((stalkAb R x).obj B)) : ∃ e : A ≅ B, p ≫ e.hom = q := by
  obtain ⟨f, hf⟩ := exists_epi_comp_eq p q hp hB
  have : IsIso f := isIso_of_stalkAb f fun x => by
    by_cases hx : x ∈ Z
    · have := hp x hx
      have := hq x hx
      exact IsIso.of_isIso_fac_left (((stalkAb R x).map_comp p f).symm.trans
        (congrArg (stalkAb R x).map hf))
    · exact isIso_of_source_target_iso_zero _ (hA x hx).isoZero (hB x hx).isoZero
  exact ⟨asIso f, hf⟩

/-- A map that is an epimorphism on all stalks is one. -/
theorem epi_of_stalkAb {A B : SheafOfModules.{u} R} (p : A ⟶ B)
    (h : ∀ x, Epi ((stalkAb R x).map p)) : Epi p :=
  Preadditive.epi_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => by
    have := h x
    rw [Functor.map_zero, ← cancel_epi ((stalkAb R x).map p), comp_zero, ← Functor.map_comp, hg,
      Functor.map_zero]

variable {C : Set X} (U : Opens X) (hC : IsClosed C) (hZ : IsLocallyClosed ((U : Set X) ∩ C))

/-- The sections supported in a part of the coborder project to the extension by zero. -/
def toExtendByZero (M : SheafOfModules.{u} R) :
    sectionsSupportedIn M (U ⊓ coborderOpens hZ) ⟶ (extendByZero hZ).obj M :=
  sectionsSupportedInOfLE M inf_le_right ≫ extendByZeroπ hZ M

/-- The sections supported in a part of the coborder restrict to the closed subset. -/
def toExtendByZeroSupported (M : SheafOfModules.{u} R) :
    sectionsSupportedIn M (U ⊓ coborderOpens hZ) ⟶
      (extendByZero hC.isLocallyClosed).obj (sectionsSupportedIn M U) :=
  sectionsSupportedInOfLE M inf_le_left ≫ restrictToClosed (sectionsSupportedIn M U) hC

theorem isIso_stalkAb_sectionsSupportedInOfLE (M : SheafOfModules.{u} R) {V W : Opens X}
    (h : V ≤ W) {x : X} (hx : x ∈ V) :
    IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M h)) :=
  have := isIso_stalkAb_sectionsSupportedInι M hx
  have := isIso_stalkAb_sectionsSupportedInι M (h hx)
  IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
    (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M h)))

theorem isIso_stalkAb_toExtendByZero (M : SheafOfModules.{u} R) {x : X}
    (hx : x ∈ (U : Set X) ∩ C) : IsIso ((stalkAb R x).map (toExtendByZero U hZ M)) := by
  have := isIso_stalkAb_sectionsSupportedInOfLE M
    (inf_le_right : U ⊓ coborderOpens hZ ≤ coborderOpens hZ) (x := x) ⟨hx.1, subset_coborder hx⟩
  have := isIso_stalkAb_extendByZeroπ hZ M hx
  rw [toExtendByZero, Functor.map_comp]
  infer_instance

theorem isIso_stalkAb_toExtendByZeroSupported (M : SheafOfModules.{u} R) {x : X}
    (hx : x ∈ (U : Set X) ∩ C) : IsIso ((stalkAb R x).map (toExtendByZeroSupported U hC hZ M)) := by
  have := isIso_stalkAb_sectionsSupportedInOfLE M
    (inf_le_left : U ⊓ coborderOpens hZ ≤ U) (x := x) ⟨hx.1, subset_coborder hx⟩
  have : IsIso ((stalkAb R x).map (restrictToClosed (sectionsSupportedIn M U) hC)) :=
    IsIso.of_isIso_fac_right (restrictToClosed_stalk hC hx.2)
  rw [toExtendByZeroSupported, Functor.map_comp]
  infer_instance

instance (M : SheafOfModules.{u} R) : Epi (toExtendByZero U hZ M) :=
  epi_of_stalkAb _ fun x => by
    by_cases hx : x ∈ (U : Set X) ∩ C
    · have := isIso_stalkAb_toExtendByZero U hZ M hx
      infer_instance
    · exact ⟨fun _ _ _ => (isZero_stalkAb_extendByZero hZ M hx).eq_of_src _ _⟩

theorem isZero_stalkAb_extendByZero_supported (M : SheafOfModules.{u} R) {x : X}
    (hx : x ∉ (U : Set X) ∩ C) :
    IsZero ((stalkAb R x).obj
      ((extendByZero hC.isLocallyClosed).obj (sectionsSupportedIn M U))) := by
  by_cases hxC : x ∈ C
  · exact (isZero_stalkAb_sectionsSupportedIn M fun h => hx ⟨h, hxC⟩).of_iso
      (stalkExtendByZeroIso hC.isLocallyClosed _ hxC)
  · exact isZero_stalkAb_extendByZero _ _ hxC

/-- The extension by zero from `U ∩ C` is that from the closed `C` of the one from the open `U`. -/
theorem nonempty_extendByZero_inter_iso :
    Nonempty (extendByZero (R := R) hZ ≅
      sectionsSupportedInFunctor U ⋙ extendByZero hC.isLocallyClosed) := by
  have h (M : SheafOfModules.{u} R) := exists_iso_of_epi (toExtendByZero U hZ M)
    (toExtendByZeroSupported U hC hZ M) (fun x hx => isIso_stalkAb_toExtendByZero U hZ M hx)
    (fun x hx => isIso_stalkAb_toExtendByZeroSupported U hC hZ M hx)
    (fun x hx => isZero_stalkAb_extendByZero hZ M hx)
    (fun x hx => isZero_stalkAb_extendByZero_supported U hC M hx)
  choose e he using h
  refine ⟨NatIso.ofComponents e fun {M N} f => (cancel_epi (toExtendByZero U hZ M)).1 ?_⟩
  have h1 : toExtendByZero U hZ M ≫ (extendByZero hZ).map f =
      sectionsSupportedInMap f _ ≫ toExtendByZero U hZ N :=
    (Category.assoc _ _ _).trans
      (congrArg (sectionsSupportedInOfLE M _ ≫ ·) (extendByZeroπ_map hZ f))
  have h2 : toExtendByZeroSupported U hC hZ M ≫
      (extendByZero hC.isLocallyClosed).map (sectionsSupportedInMap f U) =
        sectionsSupportedInMap f _ ≫ toExtendByZeroSupported U hC hZ N :=
    (Category.assoc _ _ _).trans (congrArg (sectionsSupportedInOfLE M _ ≫ ·)
      (restrictToClosed_naturality (sectionsSupportedInMap f U) hC).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e N).hom) h1).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (sectionsSupportedInMap f _ ≫ ·) (he N)).trans ?_)
  exact h2.symm.trans ((congrArg (· ≫ _) (he M).symm).trans (Category.assoc _ _ _))

/-- The sections supported in an open are the extension by zero from it, naturally. -/
def sectionsSupportedInFunctorIso :
    sectionsSupportedInFunctor U ≅ extendByZero (R := R) U.isOpen.isLocallyClosed :=
  NatIso.ofComponents (fun M => (extendByZeroIsoSectionsSupportedIn U M).symm) fun {M _} f =>
    Eq.trans (congrArg (sectionsSupportedInOfLE M (le_coborderOpens U) ≫ ·)
      (extendByZeroπ_map U.isOpen.isLocallyClosed f).symm) (Category.assoc _ _ _).symm

/-- The map from an open to the whole space is the inclusion of the sections supported in it. -/
theorem extendByZeroIsoSectionsSupportedIn_inv_comp (M : SheafOfModules.{u} R)
    (h : IsClosed (Set.univ \ (U : Set X))) :
    (extendByZeroIsoSectionsSupportedIn U M).inv ≫
        (extendByZeroOpen U.isOpen.isLocallyClosed isClosed_univ h).app M =
      sectionsSupportedInι M U ≫ restrictToClosed M isClosed_univ := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ U
  · refine (cancel_mono (stalkExtendByZeroIso isClosed_univ.isLocallyClosed M
      (Set.mem_univ x)).hom).1 ?_
    have hcan := isCanonical_extendByZeroOpen (M := M) U.isOpen.isLocallyClosed isClosed_univ h x hx
      (Set.mem_univ x)
    have hi : (extendByZeroIsoSectionsSupportedIn U M).inv =
      sectionsSupportedInOfLE M (le_coborderOpens U) ≫
        extendByZeroπ U.isOpen.isLocallyClosed M := rfl
    rw [Functor.map_comp, Category.assoc, hcan, hi, Functor.map_comp, Category.assoc,
      map_extendByZeroπ_stalkExtendByZeroIso, ← Functor.map_comp, sectionsSupportedInOfLE_ι,
      Functor.map_comp, Category.assoc, restrictToClosed_stalk, Category.comp_id]
  · exact (isZero_stalkAb_sectionsSupportedIn M hx).eq_of_src _ _

variable {U} {L : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R}
  (adj : L ⊣ overFunctor R U)

/-- The extension by zero from an open is the restriction to it followed by its left adjoint, and
the map to the whole space is the counit. -/
theorem exists_comp_leftAdjoint_iso_extendByZero :
    ∃ e : overFunctor R U ⋙ L ≅ extendByZero (R := R) U.isOpen.isLocallyClosed,
      ∀ M (h : IsClosed (Set.univ \ (U : Set X))),
        e.hom.app M ≫ (extendByZeroOpen U.isOpen.isLocallyClosed isClosed_univ h).app M =
          adj.counit.app M ≫ restrictToClosed M isClosed_univ := by
  obtain ⟨e, he⟩ := exists_comp_leftAdjoint_iso adj
  refine ⟨e ≪≫ sectionsSupportedInFunctorIso U, fun M h => ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (e.hom.app M ≫ ·)
    (extendByZeroIsoSectionsSupportedIn_inv_comp U M h)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ restrictToClosed M isClosed_univ) (he M))

end LanglandsStatement
