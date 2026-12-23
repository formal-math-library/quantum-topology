import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Annihilated
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ConstantScalars

/-!
# Commuting actions and closed embeddings

The inverse image of modules is local along the map, so it carries an action of `P` to one of
`f⁻¹P`; the direct image turns an action of `f⁻¹P` into one of `P`. For a closed embedding, maps
out of the direct image of an annihilated module commute with the actions exactly when the
corresponding maps into the inverse image do.

## Main definitions

* `ClassicalLanglands.isLocalAlong_inverseImageModules`
* `ClassicalLanglands.CommutingAction.pushforward`: the action on the direct image.
* `ClassicalLanglands.CommutingAction.isHom_pushforwardRestrict_iff`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite SheafOfModules

universe u

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

variable (f S) in
/-- The inverse image of modules is local on stalks. -/
theorem isStalkLocalAlong_inverseImageModules :
    IsStalkLocalAlong f (inverseImageModules f S) := fun M N φ x h => by
  have h₁ : IsIso ((stalkAb S (f x)).map φ) := (ConcreteCategory.isIso_iff_bijective _).2 h
  exact (ConcreteCategory.isIso_iff_bijective _).1
    ((NatIso.isIso_map_iff (inverseImageModulesStalkIso f S x) φ).1 h₁)

variable (f S) in
/-- The inverse image of modules is local along the map. -/
theorem isLocalAlong_inverseImageModules : IsLocalAlong f (inverseImageModules f S) :=
  (isStalkLocalAlong_inverseImageModules f S).isLocalAlong

/-- The map of an inverse image on the germs of a section. -/
theorem inverseImageModules_map_moduleToGerms {M M' : SheafOfModules.{u} S} (g : M ⟶ M')
    {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (m : M.val.obj (op V)) :
    ((inverseImageModules f S).map g).val.app (op U) (moduleToGerms f M h m) =
      moduleToGerms f M' h (g.val.app (op V) m) :=
  Subtype.ext (funext fun y => DerivedTensor.moduleStalk_map_germ g.val (h y.2) m)

/-- The unit of the extension from an open on the germs of a section over it. -/
theorem unitEquiv_moduleToGerms {M : SheafOfModules.{u} S} {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (m : M.val.obj (op V)) :
    (isLocalAlong_inverseImageModules f S).unitEquiv h M (moduleToGerms f M h m) =
      moduleToGerms f ((extendFromOpen V S).obj M) h
        (((extendFromOpenUnit V S).app M).val.app (op V) m) :=
  inverseImageModules_map_moduleToGerms _ h m

namespace CommutingAction

variable {N M : SheafOfModules.{u} S} (a : CommutingAction P N)

/-- A section acts on the germs of another over the same open. -/
theorem mapEnd_moduleToGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (p : P.obj.obj (op V)) (m : N.val.obj (op V)) :
    a.mapEnd (isLocalAlong_inverseImageModules f S) h p (moduleToGerms f N h m) =
      moduleToGerms f N h (a.act V p m) := by
  refine ((isLocalAlong_inverseImageModules f S).unitEquiv h N).injective ?_
  refine (a.unitEquiv_mapEnd _ h p _).trans ?_
  rw [unitEquiv_moduleToGerms, unitEquiv_moduleToGerms, inverseImageModules_map_moduleToGerms]
  exact congrArg (moduleToGerms f ((extendFromOpen V S).obj N) h)
    (a.map_act (inf_le_right : V ⊓ V ≤ V) p m).symm

variable {L L' : SheafOfModules.{u} (inverseImageRing f S.obj)}
  (b : CommutingAction (inverseImageRing f P.obj) L)
  (b' : CommutingAction (inverseImageRing f P.obj) L')

/-- Endomorphisms after a restriction of scalars, along a map of the ring that acts. -/
def endRestrictScalars {R R' A A' : Type u} [Ring R] [Ring R'] [Ring A] [Ring A'] (φ : R →+* R')
    (ψ : A →+* A') (N : ModuleCat.{u} R') (ρ : A' →+* Module.End R' N) :
    A →+* Module.End R ((ModuleCat.restrictScalars φ).obj N) where
  toFun p :=
    { toFun := fun x : N => (ρ (ψ p) x : N)
      map_add' := fun x y => map_add (ρ (ψ p)) x y
      map_smul' := fun s (x : N) => (ρ (ψ p)).map_smul (φ s) x }
  map_one' := LinearMap.ext fun x =>
    LinearMap.congr_fun ((congrArg ρ (map_one ψ)).trans (map_one ρ)) x
  map_mul' p q := LinearMap.ext fun x =>
    LinearMap.congr_fun ((congrArg ρ (map_mul ψ p q)).trans (map_mul ρ _ _)) x
  map_zero' := LinearMap.ext fun x =>
    LinearMap.congr_fun ((congrArg ρ (map_zero ψ)).trans (map_zero ρ)) x
  map_add' p q := LinearMap.ext fun x =>
    LinearMap.congr_fun ((congrArg ρ (map_add ψ p q)).trans (map_add ρ _ _)) x

/-- The action on a direct image. -/
def pushforward : CommutingAction P ((inverseImagePushforward f S).obj L) where
  act V := endRestrictScalars ((inverseImageRingUnit f S.obj).app (op V)).hom
    ((inverseImageRingUnit f P.obj).app (op V)).hom (L.val.obj (op ((Opens.map f).obj V)))
      (b.act ((Opens.map f).obj V))
  map_act {V W} i p x := by
    refine (b.map_act ((Opens.map f).map (homOfLE i)).le (toGerms le_rfl p) x).trans ?_
    exact congrArg (fun q => b.act ((Opens.map f).obj W) q _)
      (Subtype.ext (funext fun y =>
        (TopCat.Presheaf.germ_res_apply P.obj (homOfLE i) (f y.1) y.2 p).symm))

variable {b b'} in
/-- The direct image of a commuting map commutes. -/
theorem IsHom.pushforward {g : L ⟶ L'} (hg : b.IsHom b' g) :
    b.pushforward.IsHom b'.pushforward ((inverseImagePushforward f S).map g) :=
  fun V p x => hg ((Opens.map f).obj V) (toGerms le_rfl p) x

/-- The action on a direct image has the constants again. -/
theorem HasConstants.pushforward {K : Type u} [CommRing K] {α : CentralConstants K S}
    {β : CentralConstants K P}
    (hb : b.HasConstants (α.pullback f).toRingHom (β.pullback f).toRingHom) :
    b.pushforward.HasConstants α.toRingHom β.toRingHom :=
  fun V c (x : L.val.obj (op ((Opens.map f).obj V))) =>
    (congrArg (fun q => b.act ((Opens.map f).obj V) q x) (β.toGerms_toRingHom le_rfl c)).trans
      ((hb _ c x).trans (congrArg (fun r => r • x) (α.toGerms_toRingHom le_rfl c).symm))

variable (hf : Topology.IsClosedEmbedding f) (φ : (inverseImagePushforward f S).obj L ⟶ M)

/-- The map into the inverse image on a section over a preimage. -/
theorem pushforwardRestrict_app {V : Opens Y} (s : L.val.obj (op ((Opens.map f).obj V))) :
    (pushforwardRestrict hf φ).val.app (op ((Opens.map f).obj V)) s =
      moduleToGerms f M (le_refl ((Opens.map f).obj V)) (φ.val.app (op V) s) := by
  have := isIso_inverseImageModulesAdjunction_counit L hf.isInducing
  let ε := (inverseImageModulesAdjunction f S).counit.app L
  let W := (Opens.map f).obj V
  have hε : ε.val.app (op W) (moduleToGerms f ((inverseImagePushforward f S).obj L)
      (le_refl W) s) = s := by
    have e := congrArg (fun ψ => ψ.val.app (op V) s)
      ((inverseImageModulesAdjunction f S).right_triangle_components L)
    exact e
  refine (congrArg ((pushforwardRestrict hf φ).val.app (op W)) hε.symm).trans ?_
  have e := congrArg (fun ψ => ψ.val.app (op W)
    (moduleToGerms f ((inverseImagePushforward f S).obj L) (le_refl W) s))
    (IsIso.hom_inv_id_assoc ε ((inverseImageModules f S).map φ))
  exact e.trans (inverseImageModules_map_moduleToGerms φ (le_refl W) s)

variable (a' : CommutingAction P M)

/-- **Adjuncts of commuting maps out of a direct image commute.** -/
theorem isHom_pushforwardRestrict_iff :
    b.IsHom (a'.pullback (isLocalAlong_inverseImageModules f S)) (pushforwardRestrict hf φ) ↔
      b.pushforward.IsHom a' φ := by
  constructor
  · intro h V p s
    refine TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ V _ _ fun y hy => ?_
    by_cases hyf : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hyf
      have e := h ((Opens.map f).obj V) (toGerms le_rfl p) s
      have e' := (pushforwardRestrict_app hf φ _).symm.trans (e.trans ((congrArg _
        (pushforwardRestrict_app hf φ s)).trans ((a'.pullback_act_toGerms _ (le_refl _) p _).trans
          (a'.mapEnd_moduleToGerms (le_refl _) p _))))
      exact congrFun (congrArg Subtype.val e') ⟨x, hy⟩
    · let V' : Opens Y := V ⊓ ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩
      have h0 : ∀ t : L.val.obj (op ((Opens.map f).obj V)),
          resHom M (inf_le_left : V' ≤ V) (φ.val.app (op V) t) = 0 := fun t => by
        refine (PresheafOfModules.naturality_apply φ.val
          (homOfLE (inf_le_left : V' ≤ V)).op t).symm.trans ?_
        refine (congrArg (φ.val.app (op V')) ?_).trans (map_zero _)
        exact TopCat.Presheaf.section_ext ⟨L.val.presheaf, L.isSheaf⟩ _ _ _
          fun x hx => absurd (Set.mem_range_self x) hx.2
      refine (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : V' ≤ V)) y
        ⟨hy, hyf⟩ _).symm.trans (Eq.trans (congrArg _ ?_)
          (TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : V' ≤ V)) y
            ⟨hy, hyf⟩ _))
      refine (h0 _).trans ?_
      refine Eq.trans ?_ (a'.map_act (inf_le_left : V' ≤ V) p _).symm
      exact ((congrArg _ (h0 s)).trans (map_zero _)).symm
  · intro h
    refine isHom_of_toGerms _ fun U V hU p t => ?_
    refine TopCat.Presheaf.section_ext
      ⟨((inverseImageModules f S).obj M).val.presheaf, ((inverseImageModules f S).obj M).isSheaf⟩
      U _ _ fun x hx => ?_
    obtain ⟨O, hO, hOU⟩ := hf.isInducing.isOpen_iff.1 U.isOpen
    let V₁ : Opens Y := ⟨O, hO⟩ ⊓ V
    let W : Opens X := (Opens.map f).obj V₁
    have hWU : W ≤ U := fun y hy => (Set.ext_iff.1 hOU y).1 hy.1
    have hxW : x ∈ W := ⟨(Set.ext_iff.1 hOU x).2 hx, hU hx⟩
    let s : L.val.obj (op W) := resHom L hWU t
    let p₁ : P.obj.obj (op V₁) := P.obj.map (homOfLE (inf_le_right : V₁ ≤ V)).op p
    have hp : (inverseImageRing f P.obj).obj.map (homOfLE hWU).op (toGerms hU p) =
        toGerms (le_refl W) p₁ :=
      Subtype.ext (funext fun y =>
        (TopCat.Presheaf.germ_res_apply P.obj (homOfLE (inf_le_right : V₁ ≤ V)) (f y.1) y.2 p).symm)
    refine (TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) x hxW _).symm.trans
      (Eq.trans (congrArg _ ?_) (TopCat.Presheaf.germ_res_apply _ (homOfLE hWU) x hxW _))
    refine (PresheafOfModules.naturality_apply
      (pushforwardRestrict hf φ).val (homOfLE hWU).op _).symm.trans ?_
    refine (congrArg _ ((b.map_act hWU (toGerms hU p) t).trans
      (congrArg (fun q => b.act W q s) hp))).trans ?_
    refine (pushforwardRestrict_app hf φ _).trans ?_
    refine (congrArg _ (h V₁ p₁ s)).trans ?_
    refine (a'.mapEnd_moduleToGerms (le_refl W) p₁ _).symm.trans ?_
    refine (congrArg _ (pushforwardRestrict_app hf φ s).symm).trans ?_
    refine (congrArg _ (PresheafOfModules.naturality_apply
      (pushforwardRestrict hf φ).val (homOfLE hWU).op t)).trans ?_
    refine Eq.trans ?_ ((a'.pullback (isLocalAlong_inverseImageModules f S)).map_act hWU
      (toGerms hU p) _).symm
    exact ((congrArg (fun q => (a'.pullback (isLocalAlong_inverseImageModules f S)).act W q _)
      hp).trans (a'.pullback_act_toGerms _ (le_refl W) p₁ _)).symm

end CommutingAction

end SatakePackage.ClassicalLanglands

end
