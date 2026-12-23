import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt

/-!
# The map out of a quotient of the ring given by a section

For sections `a` of a sheaf of rings `R` over the whole space and a section `s` of a module `M`
killed by all of them, `r ↦ r • s` is a map from the sheaf `R / ∑ R a_l` to `M`. It is an
isomorphism when it is bijective on sections near every point.

The sheaf of rings is a variable throughout, so that no proof looks inside it; the case of the
differential operators and the section `1` of the functions is then a substitution.

## Main definitions

* `SatakeTheory.QuotientBySection.quotTo`: the map.

## Main results

* `SatakeTheory.QuotientBySection.isIso_quotTo`.
* `SatakeTheory.QuotientBySection.quotSection_quotTo_comp`: composed with `f`, its value is `f s`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace SatakeTheory.QuotientBySection

open ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.RightQuotient
  ClassicalLanglands.SixOperations.SheafRightQuotient

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {d : ℕ}
  {a : Fin d → R.obj.obj (op (⊤ : Opens X))} (M : SheafOfModules.{u} R)
  (s : M.val.obj (op ⊤)) (hs : ∀ l, a l • s = 0)

/-- The restriction of the section. -/
abbrev restrict (V : Opens X) : M.val.obj (op V) :=
  (M.val.map (homOfLE (le_top : V ≤ ⊤)).op).hom s

theorem map_restrict {V W : Opens X} (h : W ≤ V) :
    (M.val.map (homOfLE h).op).hom (restrict M s V) = restrict M s W :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE (le_top : V ≤ ⊤)).op (homOfLE h).op s).symm

include hs in
theorem resElts_smul_restrict {V : Opens X} (h : V ≤ ⊤) (l : Fin d) :
    resElts R a h l • restrict M s V = 0 :=
  ((M.val.map_smul (homOfLE h).op (a l) s).symm.trans
    (congrArg (M.val.map (homOfLE h).op).hom (hs l))).trans (map_zero _)

/-- A class of the ring applied to the section. -/
def applyAt {V : Opens X} (h : V ≤ ⊤) :
    (R.obj.obj (op V) ⧸ leftIdeal (resElts R a h) d) →ₗ[R.obj.obj (op V)] M.val.obj (op V) :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ _ (restrict M s V))
    (Submodule.span_le.2 fun _ ⟨l, _, hl⟩ => hl ▸ resElts_smul_restrict M s hs h l)

/-- If the relations of the restricted section are the left ideal of the restrictions and its
multiples are everything, the map is bijective on that open. -/
theorem bijective_applyAt {V : Opens X} (h : V ≤ ⊤)
    (hker : LinearMap.ker (LinearMap.toSpanSingleton (R.obj.obj (op V)) (M.val.obj (op V))
      (restrict M s V)) ≤ Submodule.span (R.obj.obj (op V)) (Set.range (resElts R a h)))
    (hsurj : ∀ t : M.val.obj (op V), ∃ r : R.obj.obj (op V), r • restrict M s V = t) :
    Function.Bijective (applyAt M s hs h) := by
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_), fun t => ?_⟩
  · exact hker.trans (Submodule.span_mono fun _ ⟨l, hl⟩ => ⟨l, l.2, hl⟩)
  · obtain ⟨r, hr⟩ := hsurj t
    exact ⟨Submodule.Quotient.mk r, hr⟩

/-- The map of presheaves given by the section. -/
def toPiece : piece R a d ⟶ M.val :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom ((applyAt M s hs le_top).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom _ (⟨le_top⟩ : PLift (V.unop ≤ (⊤ : Opens X)))))
      naturality := fun V W i => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f => by
        change applyAt M s hs le_top (pieceRes R a d i.unop.le f ⟨le_top⟩) =
          M.val.map i (applyAt M s hs le_top (f ⟨le_top⟩))
        refine (congrArg (applyAt M s hs le_top)
          (pieceRes_apply R a d i.unop.le (le_top : V.unop ≤ ⊤) f ⟨le_top⟩)).trans ?_
        refine Submodule.Quotient.induction_on _ (f ⟨le_top⟩) fun r => ?_
        refine Eq.trans ?_ (M.val.map_smul i r (restrict M s V.unop)).symm
        exact congrArg (resRing R i.unop.le r • ·) (map_restrict M s i.unop.le).symm }
    fun V r f => (applyAt M s hs le_top).map_smul r (f ⟨le_top⟩)

/-- The sheaf `R / ∑ R a_l` maps to `M` by the section. -/
def quotTo : quot R a d ⟶ M :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map (toPiece M s hs) ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M

theorem homEquiv_quotTo :
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M (quotTo M s hs) =
      toPiece M s hs := by
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have key : ∀ (P : PresheafOfModules.{u} R.obj)
      (φ : P ⟶ (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj M),
      adj.homEquiv P M ((PresheafOfModules.sheafification _).map φ ≫ adj.counit.app M) = φ :=
    fun P φ => by rw [← Adjunction.homEquiv_counit, Equiv.apply_symm_apply]
  exact key _ (toPiece M s hs)

variable (hbij : ∀ (V : Opens X), ∀ x ∈ V, ∃ W : Opens X,
  W ≤ V ∧ x ∈ W ∧ Function.Bijective (applyAt M s hs (le_top : W ≤ ⊤)))

include hbij in
theorem isLocallyInjective_toPiece :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map (toPiece M s hs)) where
  equalizerSieve_mem {V} f f' h x hx := by
    obtain ⟨W, hW, hxW, hWbij⟩ := hbij V.unop x hx
    refine ⟨W, homOfLE hW, funext fun p => ?_, hxW⟩
    refine hWbij.1 ?_
    have key : ∀ f, applyAt M s hs le_top (pieceRes R a d hW f p) =
        M.val.map (homOfLE hW).op (((toPiece M s hs).app V).hom f) := fun f =>
      PresheafOfModules.naturality_apply (toPiece M s hs) (homOfLE hW).op f
    exact (key f).trans ((congrArg (M.val.map (homOfLE hW).op) h).trans (key f').symm)

include hbij in
theorem isLocallySurjective_toPiece :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map (toPiece M s hs)) where
  imageSieve_mem {V} t x hx := by
    obtain ⟨W, hW, hxW, hWbij⟩ := hbij V x hx
    obtain ⟨q, hq⟩ := hWbij.2 (M.val.map (homOfLE hW).op t)
    exact ⟨W, homOfLE hW, ⟨fun _ => q, hq⟩, hxW⟩

include hbij in
/-- The map is an isomorphism if it is bijective on sections near every point. -/
theorem isIso_quotTo : IsIso (quotTo M s hs) := by
  have hW : (Opens.grothendieckTopology X).W (A := AddCommGrpCat.{u})
      ((PresheafOfModules.toPresheaf _).map (toPiece M s hs)) :=
    have := isLocallyInjective_toPiece M s hs hbij
    have := isLocallySurjective_toPiece M s hs hbij
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have : IsIso ((PresheafOfModules.sheafification (𝟙 R.obj)).map (toPiece M s hs)) := by
    have := (GrothendieckTopology.W_iff _ _).1 hW
    have : IsIso ((SheafOfModules.toSheaf.{u} R).map
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map (toPiece M s hs))) := this
    exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf.{u} R)
  have hc' := (PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 R.obj)).counit_isIso_of_R_fully_faithful
  exact IsIso.comp_isIso' this (NatIso.isIso_app_of_isIso _ _)

/-- A map out of `M` composed with the map has at the class of one the image of the section. -/
theorem quotSection_quotTo_comp {a : Fin 1 → R.obj.obj (op (⊤ : Opens X))}
    (hs : ∀ l, a l • s = 0) (hc : ∀ i i', Commute (a i) (a i'))
    (hreg : IsLocallyRightRegular R a) {N : SheafOfModules.{u} R} (f : M ⟶ N) :
    quotSection R hc hreg N (quotTo M s hs ≫ f) = (f.val.app (op ⊤)).hom s := by
  change sectionsEquiv R a N ((tower R hc hreg).fromZero 1 ≫ quotTo M s hs ≫ f) = _
  refine ((congrArg _ (Category.assoc _ _ _).symm).trans (sectionsEquiv_comp _ _ _ f)).trans
    (congrArg _ ?_)
  refine (congrArg (fun g => sectionsEquiv R a M (g ≫ quotTo M s hs))
    (Category.id_comp ((tower R hc hreg).proj 0))).trans ?_
  change sectionsEquiv R a M ((PresheafOfModules.sheafification (𝟙 R.obj)).map (pieceProj R a 0) ≫
    quotTo M s hs) = _
  rw [sectionsEquiv_apply]
  erw [Adjunction.homEquiv_naturality_left]
  erw [homEquiv_quotTo M s hs]
  refine (one_smul (R.obj.obj (op ⊤)) (restrict M s ⊤)).trans ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.val.map_id (op ⊤))) s

end SatakeTheory.QuotientBySection

end
