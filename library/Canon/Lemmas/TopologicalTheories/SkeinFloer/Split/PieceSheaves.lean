/-
Sheaves which are constant of rank one on an open piece and zero elsewhere.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.ClopenIdempotents
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ConstantSheafCriterion

/-!
# Sheaves constant of rank one on a piece and zero elsewhere

For a decomposition into disjoint open pieces `S`, a global section generates a sheaf `F` on the
piece `S i` when it generates the stalks there freely and the other stalks vanish.  Such sheaves
are the image of the idempotent of the piece on the constant sheaf, so each is isomorphic to every
other, carrying generator to generator.

## Main results

* `FarTopology.SkeinFloer.IsPieceGenerator`: the generating sections.
* `FarTopology.SkeinFloer.exists_isPieceGenerator`: there is one for every piece.
* `FarTopology.SkeinFloer.exists_iso_of_isPieceGenerator`: the sheaves are isomorphic.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- The global section `s` generates the stalks of `F` freely on `T` and the other stalks
vanish. -/
def IsPieceGenerator (T : Opens X) (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (s : F.presheaf.obj (op ⊤)) : Prop :=
  (∀ x ∉ T, IsZero (F.presheaf.stalk x)) ∧
    ∀ x ∈ T, Function.Bijective fun r : R => r • F.presheaf.germ ⊤ x (Opens.mem_top x) s

/-- Maps of stalks on germs. -/
theorem moduleStalk_map_germ {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (f : F ⟶ G) {x : X}
    (U : Opens X) (hx : x ∈ U) (s : F.presheaf.obj (op U)) :
    (moduleStalk R x).map f (F.presheaf.germ U x hx s) =
      G.presheaf.germ U x hx (f.hom.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.hom s

variable (R X) in
/-- The constant sheaf of rank one. -/
abbrev rankOneSheaf : TopCat.Sheaf (ModuleCat.{u} R) X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj (ModuleCat.of R R)

variable (R X) in
/-- The constant presheaf of rank one, whose sheafification is the constant sheaf. -/
abbrev rankOnePresheaf : TopCat.Presheaf (ModuleCat.{u} R) X :=
  (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of R R)

variable (R X) in
/-- The section one of the constant sheaf. -/
def rankOneSection : (rankOneSheaf R X).presheaf.obj (op ⊤) :=
  (toSheafify (Opens.grothendieckTopology X) (rankOnePresheaf R X)).app (op ⊤) (1 : R)

/-- The section one generates every stalk of the constant sheaf freely. -/
theorem bijective_smul_germ_rankOneSection (x : X) :
    Function.Bijective fun r : R => r • (rankOneSheaf R X).presheaf.germ ⊤ x (Opens.mem_top x)
      (rankOneSection R X) := by
  have hu := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} R)
    (rankOnePresheaf R X)
  have hb := (ConcreteCategory.isIso_iff_bijective _).1 hu
  have hP : Function.Bijective fun r : R =>
      (rankOnePresheaf R X).germ ⊤ x (Opens.mem_top x) r := by
    refine ⟨fun a b h => ?_, fun c => ?_⟩
    · obtain ⟨W, _, i₁, i₂, hW⟩ :=
        (rankOnePresheaf R X).germ_eq x (Opens.mem_top x) (Opens.mem_top x) a b h
      exact hW
    · obtain ⟨U, hU, m, rfl⟩ := (rankOnePresheaf R X).exists_germ_eq c
      exact ⟨m, ((rankOnePresheaf R X).germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hU m).symm⟩
  have he : (fun r : R => r • (rankOneSheaf R X).presheaf.germ ⊤ x (Opens.mem_top x)
      (rankOneSection R X)) =
      fun r : R => (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map
        (toSheafify (Opens.grothendieckTopology X) (rankOnePresheaf R X))
        ((rankOnePresheaf R X).germ ⊤ x (Opens.mem_top x) r) := funext fun r => by
    refine Eq.trans ?_ (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x)
      (toSheafify (Opens.grothendieckTopology X) (rankOnePresheaf R X)) r).symm
    refine (map_smul _ r _).symm.trans (congrArg _ ?_)
    exact (map_smul ((toSheafify (Opens.grothendieckTopology X) (rankOnePresheaf R X)).app
      (op ⊤)).hom r (1 : R)).symm.trans (congrArg _ (mul_one r))
  rw [he]
  exact hb.comp hP

/-- The map out of the constant sheaf given by a global section. -/
theorem exists_hom_rankOneSection (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    (s : F.presheaf.obj (op ⊤)) :
    ∃ θ : rankOneSheaf R X ⟶ F, θ.hom.app (op ⊤) (rankOneSection R X) = s := by
  let ψ : rankOnePresheaf R X ⟶ F.presheaf :=
    { app := fun U => ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight
        (F.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op s))
      naturality := fun U V i => ModuleCat.hom_ext <| LinearMap.ext fun r => by
        change r • F.presheaf.map _ s = F.presheaf.map i (r • F.presheaf.map _ s)
        rw [map_smul, ← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl }
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} R)
  refine ⟨(adj.homEquiv (rankOnePresheaf R X) F).symm ψ, ?_⟩
  have h : toSheafify (Opens.grothendieckTopology X) (rankOnePresheaf R X) ≫
      ((adj.homEquiv (rankOnePresheaf R X) F).symm ψ).hom = ψ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ F).apply_symm_apply ψ)
  refine (ConcreteCategory.congr_hom (congrArg (fun φ => φ.app (op ⊤)) h) (1 : R)).trans ?_
  change (1 : R) • F.presheaf.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op s = s
  rw [one_smul, Subsingleton.elim (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)) (𝟙 _), op_id,
    F.presheaf.map_id]
  rfl

variable {ι : Type*} {S : ι → Opens X}
  (hd : Pairwise fun a b => Disjoint (S a) (S b)) (hc : ⨆ a, S a = ⊤)

open scoped Classical in
include hd hc in
/-- At a point of a piece the idempotent of a piece is zero or one on germs. -/
theorem germ_pieceEndo (F : TopCat.Sheaf (ModuleCat.{u} R) X) (i a : ι) {x : X} (ha : x ∈ S a)
    (U : Opens X) (hx : x ∈ U) (s : F.presheaf.obj (op U)) :
    F.presheaf.germ U x hx (((pieceEndo (R := R) hd hc i).app F).hom.app (op U) s) =
      if a = i then F.presheaf.germ U x hx s else 0 := by
  have h := congrArg (F.presheaf.germ (U ⊓ S a) x ⟨hx, ha⟩)
    (map_pieceSection hd hc F i a U s)
  refine (F.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hx, ha⟩ _).symm.trans
    (h.trans ?_)
  split_ifs
  · exact F.presheaf.germ_res_apply _ _ _ _
  · exact map_zero _

include hd hc

/-- Every piece carries a generated sheaf, a retract of the constant sheaf by its idempotent. -/
theorem exists_isPieceGenerator_retract (i : ι) :
    ∃ (Y : TopCat.Sheaf (ModuleCat.{u} R) X) (u : Y ⟶ rankOneSheaf R X)
      (r : rankOneSheaf R X ⟶ Y), u ≫ r = 𝟙 Y ∧
        r ≫ u = (pieceEndo (R := R) hd hc i).app _ ∧
        IsPieceGenerator (S i) Y (r.hom.app (op ⊤) (rankOneSection R X)) := by
  obtain ⟨Y, u, r, hur, hru⟩ := IsIdempotentComplete.idempotents_split (rankOneSheaf R X)
    ((pieceEndo (R := R) hd hc i).app _) (pieceEndo_idem hd hc i _)
  refine ⟨Y, u, r, hur, hru, ?_⟩
  let su := fun x => (moduleStalk R x).map u
  let sr := fun x => (moduleStalk R x).map r
  have hsur : ∀ x c, sr x (su x c) = c := fun x c =>
    ConcreteCategory.congr_hom (((moduleStalk R x).map_comp u r).symm.trans
      ((congrArg (moduleStalk R x).map hur).trans ((moduleStalk R x).map_id Y))) c
  classical
  have hp : ∀ a x, x ∈ S a → ∀ c, su x (sr x c) = if a = i then c else 0 := fun a x hxa c => by
    obtain ⟨U, hU, m, rfl⟩ := (rankOneSheaf R X).presheaf.exists_germ_eq c
    refine Eq.trans ?_ (germ_pieceEndo hd hc (rankOneSheaf R X) i a hxa U hU m)
    refine (ConcreteCategory.congr_hom (((moduleStalk R x).map_comp r u).symm.trans
      (congrArg (moduleStalk R x).map hru)) _).trans ?_
    exact moduleStalk_map_germ _ U hU m
  constructor
  · intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hc ▸ (Opens.mem_top x) : x ∈ ⨆ a, S a)
    have hai : a ≠ i := fun h => hx (h ▸ ha)
    have hz : ∀ c : (moduleStalk R x).obj Y, c = 0 := fun c =>
      calc c = sr x (su x (sr x (su x c))) := by rw [hsur, hsur]
        _ = 0 := by rw [hp a x ha, if_neg hai, map_zero]
    have : Subsingleton (Y.presheaf.stalk x) := ⟨fun c c' => (hz c).trans (hz c').symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  · intro x hx
    have hs : Function.Bijective (sr x) :=
      ⟨fun c c' h => by
        have h' := congrArg (su x) h
        rwa [hp i x hx, hp i x hx, if_pos rfl, if_pos rfl] at h',
      fun c => ⟨su x c, hsur x c⟩⟩
    have he : (fun t : R => t • Y.presheaf.germ ⊤ x (Opens.mem_top x)
        (r.hom.app (op ⊤) (rankOneSection R X))) = fun t : R => sr x
        (t • (rankOneSheaf R X).presheaf.germ ⊤ x (Opens.mem_top x) (rankOneSection R X)) :=
      funext fun t => ((map_smul (sr x).hom t _).trans (congrArg (t • ·)
        (moduleStalk_map_germ r ⊤ (Opens.mem_top x) (rankOneSection R X)))).symm
    rw [he]
    exact hs.comp (bijective_smul_germ_rankOneSection (R := R) x)

/-- Every piece carries a generated sheaf. -/
theorem exists_isPieceGenerator (i : ι) :
    ∃ (Y : TopCat.Sheaf (ModuleCat.{u} R) X) (t : Y.presheaf.obj (op ⊤)),
      IsPieceGenerator (S i) Y t :=
  let ⟨Y, _, _, _, _, h⟩ := exists_isPieceGenerator_retract (R := R) hd hc i
  ⟨Y, _, h⟩

/-- **Generated sheaves of one piece are isomorphic**, generator to generator. -/
theorem exists_iso_of_isPieceGenerator (i : ι) {F G : TopCat.Sheaf (ModuleCat.{u} R) X}
    {s : F.presheaf.obj (op ⊤)} {t : G.presheaf.obj (op ⊤)} (hs : IsPieceGenerator (S i) F s)
    (ht : IsPieceGenerator (S i) G t) : ∃ φ : F ≅ G, φ.hom.hom.app (op ⊤) s = t := by
  obtain ⟨Y, u, r, hur, hru, hY⟩ := exists_isPieceGenerator_retract (R := R) hd hc i
  suffices key : ∀ {H : TopCat.Sheaf (ModuleCat.{u} R) X} {v : H.presheaf.obj (op ⊤)},
      IsPieceGenerator (S i) H v → ∃ φ : Y ≅ H,
        φ.hom.hom.app (op ⊤) (r.hom.app (op ⊤) (rankOneSection R X)) = v by
    obtain ⟨φ, hφ⟩ := key hs
    obtain ⟨ψ, hψ⟩ := key ht
    refine ⟨φ.symm ≪≫ ψ, ?_⟩
    rw [← hφ, ← hψ]
    change ψ.hom.hom.app _ (φ.inv.hom.app _ (φ.hom.hom.app _ _)) = _
    refine congrArg _ ?_
    exact ConcreteCategory.congr_hom
      (congrArg (fun α => α.hom.app (op ⊤)) φ.hom_inv_id) _
  intro H v hv
  obtain ⟨θ, hθ⟩ := exists_hom_rankOneSection H v
  have hH : (pieceEndo (R := R) hd hc i).app H = 𝟙 H := by
    refine ObjectProperty.hom_ext _ ?_
    ext U c
    refine TopCat.Presheaf.section_ext H _ _ _ fun x hx => ?_
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hc ▸ (Opens.mem_top x) : x ∈ ⨆ a, S a)
    refine (germ_pieceEndo hd hc H i a ha U.unop hx c).trans ?_
    split_ifs with hai
    · rfl
    · have := ModuleCat.subsingleton_of_isZero (hv.1 x fun hxi =>
        (hd hai).le_bot (⟨ha, hxi⟩ : x ∈ S a ⊓ S i))
      exact Subsingleton.elim _ _
  have hv' : (u ≫ θ).hom.app (op ⊤) (r.hom.app (op ⊤) (rankOneSection R X)) = v := by
    have h := ((pieceEndo (R := R) hd hc i).naturality θ).symm
    rw [hH] at h
    replace h := ((Category.assoc r u θ).symm.trans (congrArg (· ≫ θ) hru)).trans
      (h.trans (Category.comp_id θ))
    exact (ConcreteCategory.congr_hom (congrArg (fun α => α.hom.app (op ⊤)) h) _).trans hθ
  have hstalk : ∀ x, IsIso ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (u ≫ θ)) := by
    intro x
    by_cases hx : x ∈ S i
    · rw [ConcreteCategory.isIso_iff_bijective]
      refine (Function.Bijective.of_comp_iff _ (hY.2 x hx)).1 ?_
      have he : (fun c : R => c • H.presheaf.germ ⊤ x (Opens.mem_top x) v) = fun c : R =>
          (moduleStalk R x).map (u ≫ θ) (c • Y.presheaf.germ ⊤ x (Opens.mem_top x)
            (r.hom.app (op ⊤) (rankOneSection R X))) :=
        funext fun c => ((map_smul ((moduleStalk R x).map (u ≫ θ)).hom c _).trans
          (congrArg (c • ·) ((moduleStalk_map_germ _ _ _ _).trans
            (congrArg _ hv')))).symm
      exact (congrArg Function.Bijective he).mp (hv.2 x hx)
    · exact IsZero.isIso (hY.1 x hx) (hv.1 x hx) _
  have : ∀ x, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (u ≫ θ).hom) := hstalk
  have := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (u ≫ θ)
  exact ⟨asIso (u ≫ θ), hv'⟩

end FarTopology.SkeinFloer

end
