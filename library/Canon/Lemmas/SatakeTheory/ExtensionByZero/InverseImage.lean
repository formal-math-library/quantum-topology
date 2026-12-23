import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Extension by zero from a closed subset is the direct image of the inverse image

For a closed embedding `g` and an abelian sheaf `F`, the map `F ⟶ g_* g⁻¹ F` is an isomorphism on
the stalks at the points of the image, and the other stalks of its target vanish. So `g_* g⁻¹ M` is
the extension by zero of a sheaf of modules `M` from the image of `g`.

## Main results

* `LanglandsStatement.isIso_stalkPullback`: the stalks of an inverse image.
* `LanglandsStatement.shortExact_restrictToClosed`: the kernel of restriction to a closed subset.
* `LanglandsStatement.exists_iso_pushforward_pullback`: the identification with `g_* g⁻¹ M`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules TopCat Topology

noncomputable section

namespace LanglandsStatement

variable {X Y : TopCat.{u}} (g : X ⟶ Y)

/-- The map of stalks given by a map of presheaves into a direct image. -/
def stalkOfPushforward {P : Presheaf AddCommGrpCat.{u} Y} {Q : Presheaf AddCommGrpCat.{u} X}
    (α : P ⟶ (Presheaf.pushforward AddCommGrpCat.{u} g).obj Q) (x : X) :
    P.stalk (g x) ⟶ Q.stalk x :=
  (Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map α ≫
    Presheaf.stalkPushforward AddCommGrpCat.{u} g Q x

theorem stalkOfPushforward_comp {P : Presheaf AddCommGrpCat.{u} Y}
    {Q Q' : Presheaf AddCommGrpCat.{u} X}
    (α : P ⟶ (Presheaf.pushforward AddCommGrpCat.{u} g).obj Q) (β : Q ⟶ Q') (x : X) :
    stalkOfPushforward g (α ≫ (Presheaf.pushforward AddCommGrpCat.{u} g).map β) x =
      stalkOfPushforward g α x ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map β := by
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  have h (Q : Presheaf AddCommGrpCat.{u} X)
      (α : P ⟶ (Presheaf.pushforward AddCommGrpCat.{u} g).obj Q) :
      P.germ U (g x) hU ≫ stalkOfPushforward g α x =
        α.app (op U) ≫ Q.germ ((Opens.map g).obj U) x hU :=
    (Presheaf.stalkFunctor_map_germ_assoc U (g x) hU α _).trans
      (congrArg (α.app (op U) ≫ ·) (Presheaf.stalkPushforward_germ AddCommGrpCat.{u} g Q U x hU))
  refine (h _ _).trans (Eq.trans ?_ ((congrArg (· ≫ _) (h _ α)).symm.trans (Category.assoc _ _ _)))
  exact (Category.assoc _ _ _).trans ((congrArg (α.app (op U) ≫ ·)
    (Presheaf.stalkFunctor_map_germ ((Opens.map g).obj U) x hU β).symm).trans
      (Category.assoc _ _ _).symm)

/-- The stalk of an inverse image at `x` is the stalk at `g x`, by pulling germs back. -/
theorem isIso_stalkPullback (F : TopCat.Sheaf AddCommGrpCat.{u} Y) (x : X) :
    IsIso (stalkOfPushforward g
      ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app F).hom x) := by
  let adj := Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
  let padj := Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
  let sadj := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let P := (Presheaf.pullback AddCommGrpCat.{u} g).obj F.obj
  let G := (Sheaf.pullback AddCommGrpCat.{u} g).obj F
  let η : P ⟶ G.obj := (padj.homEquiv F.obj _).symm (adj.unit.app F).hom
  have hη : padj.unit.app F.obj ≫ (Presheaf.pushforward AddCommGrpCat.{u} g).map η =
      (adj.unit.app F).hom :=
    (padj.homEquiv_unit _ _ _).symm.trans ((padj.homEquiv F.obj _).apply_symm_apply _)
  have hbij (H : TopCat.Sheaf AddCommGrpCat.{u} X) :
      Function.Bijective fun φ : G ⟶ H ↦ η ≫ φ.hom := by
    let e : (G ⟶ H) ≃ (P ⟶ H.obj) := ((adj.homEquiv F H).trans
      (fullyFaithfulSheafToPresheaf _ _).homEquiv).trans (padj.homEquiv F.obj H.obj).symm
    refine Eq.mp (congrArg Function.Bijective (funext fun φ ↦ ?_)) e.bijective
    refine (padj.homEquiv F.obj H.obj).injective
      (((padj.homEquiv F.obj H.obj).apply_symm_apply _).trans ?_)
    exact (congrArg (·.hom) (adj.homEquiv_unit F H φ)).trans
      ((padj.homEquiv_naturality_right η φ.hom).trans
        (congrArg (· ≫ _) ((padj.homEquiv _ _).apply_symm_apply _))).symm
  let S : TopCat.Sheaf AddCommGrpCat.{u} X := (presheafToSheaf _ _).obj P
  let s : S ⟶ G := (sadj.homEquiv P G).symm η
  have hs : toSheafify _ P ≫ s.hom = η :=
    (sadj.homEquiv_unit _ _ _).symm.trans ((sadj.homEquiv P _).apply_symm_apply η)
  obtain ⟨t, ht⟩ := (hbij S).2 (toSheafify _ P)
  have hts : t ≫ s = 𝟙 G := (hbij G).1
    ((Category.assoc η t.hom s.hom).symm.trans ((congrArg (· ≫ s.hom) ht).trans
      (hs.trans (Category.comp_id η).symm)))
  have hst : s ≫ t = 𝟙 S := (sadj.homEquiv P S).injective
    (((sadj.homEquiv_unit _ _ _).trans (Category.assoc _ s.hom t.hom).symm).trans
      (((congrArg (· ≫ t.hom) hs).trans ht).trans
        ((sadj.homEquiv_unit _ _ _).trans (Category.comp_id _)).symm))
  have hsIso : IsIso s := ⟨t, hst, hts⟩
  have h₁ : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η) := by
    rw [← hs, Functor.map_comp]
    have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
    exact IsIso.comp_isIso' this (Functor.map_isIso
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x) s)
  have e : stalkOfPushforward g (adj.unit.app F).hom x =
      Presheaf.stalkPullbackHom AddCommGrpCat.{u} g F.obj x ≫
        (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η :=
    (congrArg (fun α ↦ stalkOfPushforward g α x) hη.symm).trans
      (stalkOfPushforward_comp g (padj.unit.app F.obj) η x)
  rw [e]
  exact IsIso.comp_isIso' (Presheaf.stalkPullbackIso AddCommGrpCat.{u} g F.obj x).isIso_hom h₁

variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {g}

/-- The direct image along a closed embedding has stalk zero outside the image. -/
theorem isZero_stalk_pushforward (hg : IsClosedEmbedding g) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    {y : Y} (hy : y ∉ Set.range g) :
    IsZero (Presheaf.stalk ((Sheaf.pushforward AddCommGrpCat.{u} g).obj G).obj y) := by
  let H : Presheaf AddCommGrpCat.{u} Y := ((Sheaf.pushforward AddCommGrpCat.{u} g).obj G).obj
  let V : Opens Y := ⟨(Set.range g)ᶜ, hg.isClosed_range.isOpen_compl⟩
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
  suffices h : ∀ t : ↑(Presheaf.stalk H y), t = 0 from (h a).trans (h b).symm
  intro t
  obtain ⟨W, hW, s, rfl⟩ := Presheaf.exists_germ_eq H t
  have hyV : y ∈ W ⊓ V := ⟨hW, hy⟩
  have h0 : H.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op s = 0 := by
    have := ((G.isTerminalOfEqEmpty (U := (Opens.map g).obj (W ⊓ V))
      (by ext x; simp [V])).isZero : IsZero (H.obj (op (W ⊓ V))))
    exact (AddCommGrpCat.isZero_iff_subsingleton.1 this).elim _ _
  rw [← Presheaf.germ_res_apply H (homOfLE (inf_le_left : W ⊓ V ≤ W)) y hyV, h0, map_zero]

/-- The unit of inverse and direct image along a closed embedding is an isomorphism on the stalks
at the points of the image. -/
theorem isIso_stalk_unit (hg : IsClosedEmbedding g) (F : TopCat.Sheaf AddCommGrpCat.{u} Y) (x : X) :
    IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map
      ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app F).hom) := by
  let G : Presheaf AddCommGrpCat.{u} X := ((Sheaf.pullback AddCommGrpCat.{u} g).obj F).obj
  let α : F.obj ⟶ (Presheaf.pushforward AddCommGrpCat.{u} g).obj G :=
    ((Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app F).hom
  have h : IsIso (stalkOfPushforward g α x) := isIso_stalkPullback g F x
  have h' : IsIso (Presheaf.stalkPushforward AddCommGrpCat.{u} g G x) :=
    Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing AddCommGrpCat.{u} hg.isInducing G x
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (Presheaf.stalkPushforward AddCommGrpCat.{u} g G x)
    h' h

/-- Sections supported off a closed subset restrict to zero on it. -/
theorem sectionsSupportedInι_restrictToClosed {Z : Set Y} (hZ : IsClosed Z)
    (M : SheafOfModules.{u} R) :
    sectionsSupportedInι M (exteriorOpens Z) ≫ restrictToClosed M hZ = 0 := by
  refine hom_ext_stalkAb fun x => ?_
  by_cases hx : x ∈ Z
  · exact (isZero_stalkAb_sectionsSupportedIn M (U := exteriorOpens Z)
      fun h => h (subset_closure hx)).eq_of_src _ _
  · exact (isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx).eq_of_tgt _ _

/-- Restriction to a closed subset is an isomorphism on the stalks at its points. -/
theorem isIso_stalkAb_restrictToClosed {Z : Set Y} (hZ : IsClosed Z) (M : SheafOfModules.{u} R)
    {x : Y} (hx : x ∈ Z) : IsIso ((stalkAb R x).map (restrictToClosed M hZ)) :=
  IsIso.of_isIso_fac_right (restrictToClosed_stalk hZ hx)

/-- The sections supported off a closed subset are the kernel of the restriction to it. -/
theorem shortExact_restrictToClosed {Z : Set Y} (hZ : IsClosed Z) (M : SheafOfModules.{u} R) :
    (ShortComplex.mk (sectionsSupportedInι M (exteriorOpens Z)) (restrictToClosed M hZ)
      (sectionsSupportedInι_restrictToClosed hZ M)).ShortExact := by
  refine (shortExact_iff_stalkAb _).2 fun x => ?_
  by_cases hx : x ∈ Z
  · have h0 := isZero_stalkAb_sectionsSupportedIn M (U := exteriorOpens Z) (x := x)
      fun h => h (subset_closure hx)
    have := isIso_stalkAb_restrictToClosed hZ M hx
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_mono _ (h0.eq_of_src _ _)).2
      (inferInstanceAs (Mono ((stalkAb R x).map (restrictToClosed M hZ)))))
      ⟨fun _ _ _ => h0.eq_of_tgt _ _⟩
      (inferInstanceAs (Epi ((stalkAb R x).map (restrictToClosed M hZ))))
  · have h0 := isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx
    have := isIso_stalkAb_sectionsSupportedInι M (U := exteriorOpens Z) (x := x)
      (fun h => hx (by rwa [hZ.closure_eq] at h))
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ (h0.eq_of_tgt _ _)).2
      (inferInstanceAs (Epi ((stalkAb R x).map (sectionsSupportedInι M (exteriorOpens Z))))))
      (inferInstanceAs (Mono ((stalkAb R x).map (sectionsSupportedInι M (exteriorOpens Z)))))
      ⟨fun _ _ _ => h0.eq_of_src _ _⟩

/-- A map of abelian sheaves that vanishes on all stalks is zero. -/
theorem eq_zero_of_stalkFunctor_map {F G : TopCat.Sheaf AddCommGrpCat.{u} Y} (f : F ⟶ G)
    (h : ∀ y, (Presheaf.stalkFunctor AddCommGrpCat.{u} y).map f.hom = 0) : f = 0 := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
  ext s
  refine Presheaf.section_ext G U.unop _ _ fun y hy => ?_
  refine (Presheaf.stalkFunctor_map_germ_apply U.unop y hy f.hom s).symm.trans ?_
  exact (ConcreteCategory.congr_hom (h y) _).trans (map_zero _).symm

/-- The extension by zero from a closed subset is the direct image of the inverse image. -/
theorem exists_iso_pushforward_pullback (hg : IsClosedEmbedding g) (M : SheafOfModules.{u} R) :
    ∃ e : (SheafOfModules.toSheaf R).obj ((extendByZero hg.isClosed_range.isLocallyClosed).obj M) ≅
        (Sheaf.pushforward AddCommGrpCat.{u} g).obj ((Sheaf.pullback AddCommGrpCat.{u} g).obj
          ((SheafOfModules.toSheaf R).obj M)),
      (SheafOfModules.toSheaf R).map (restrictToClosed M hg.isClosed_range) ≫ e.hom =
        (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app
          ((SheafOfModules.toSheaf R).obj M) := by
  let hZ := hg.isClosed_range
  let F := (toTopSheaf R).obj M
  let G := (Sheaf.pushforward AddCommGrpCat.{u} g).obj ((Sheaf.pullback AddCommGrpCat.{u} g).obj F)
  let η : F ⟶ G := (Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).unit.app F
  have hS := (shortExact_restrictToClosed hZ M).map_of_exact (toTopSheaf R)
  have h0 : (toTopSheaf R).map (sectionsSupportedInι M (exteriorOpens (Set.range g))) ≫ η = 0 :=
    eq_zero_of_stalkFunctor_map _ fun y => by
      by_cases hy : y ∈ Set.range g
      · exact (isZero_stalkAb_sectionsSupportedIn M (U := exteriorOpens (Set.range g))
          fun h => h (subset_closure hy)).eq_of_src _ _
      · exact (isZero_stalk_pushforward hg _ hy).eq_of_tgt _ _
  have := hS.epi_g
  let Q := (toTopSheaf R).obj ((extendByZero hZ.isLocallyClosed).obj M)
  let e : Q ⟶ G := hS.exact.desc η h0
  let r : F ⟶ Q := (toTopSheaf R).map (restrictToClosed M hZ)
  have he : r ≫ e = η := hS.exact.g_desc η h0
  have hi : IsIso e := by
    have (y : Y) : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} y).map e.hom) := by
      by_cases hy : y ∈ Set.range g
      · obtain ⟨x, rfl⟩ := hy
        have h1 : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map r.hom) :=
          isIso_stalkAb_restrictToClosed hZ M ⟨x, rfl⟩
        have h2 : IsIso ((Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map η.hom) :=
          isIso_stalk_unit hg F x
        have h3 : (Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map r.hom ≫
            (Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map e.hom =
              (Presheaf.stalkFunctor AddCommGrpCat.{u} (g x)).map η.hom := by
          rw [← Functor.map_comp, ← he]
          rfl
        exact IsIso.of_isIso_fac_left h3
      · exact isIso_of_source_target_iso_zero _
          (isZero_stalkAb_extendByZero hZ.isLocallyClosed M hy).isoZero
          (isZero_stalk_pushforward hg _ hy).isoZero
    exact Presheaf.isIso_of_stalkFunctor_map_iso e
  exact ⟨@asIso _ _ _ _ e hi, he⟩

end LanglandsStatement
