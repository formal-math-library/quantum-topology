import Canon.ClassicalLanglands.FormalDiscAtPoint
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback
import Canon.Lemmas.SatakeTheory.IndProper.Light.PointModules

/-!
# Fibres of D-modules at rational points

The inverse image of a quasi-coherent D-module `M` at a rational point `x` is the vector space
`k ⊗ M (U)` for every affine open `U` around `x`.  So a section of `M` near `x` gives a map from the
structure sheaf of the point to the fibre, and maps out of the fibre are maps of the sections on
which functions act through their values at `x`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.fibreSection`: the map given by a section near the point.
* `SatakeTheory.CoarseFunctor.fibreSection_map`: it is natural.
* `SatakeTheory.CoarseFunctor.existsUnique_fibreSection_comp`: maps out of the fibre.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite
open DerivedGeometry.SmoothCrystals (HasSectionsOn bijective_operatorSections_map operatorSections)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open Point (point exists_eq_algebraMap sectionOfHom sectionOfHom_homOfSection homOfSection)

attribute [local instance] DerivedGeometry.sectionsAlgebra operatorsRing

variable {k : Type u} [Field k]

section Functions

/-- The global functions on the point are the constants. -/
theorem algebraMap_point (c : k) :
    algebraMap k Γ((point k).left, ⊤) c = (Scheme.ΓSpecIso (CommRingCat.of k)).inv c := by
  have h : (𝟙 (Spec (CommRingCat.of k)) : Spec (CommRingCat.of k) ⟶ _).appLE ⊤ ⊤ le_rfl = 𝟙 _ := by
    simp [Scheme.Hom.appLE]
  exact congr($h ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))

variable {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ X} {U : X.left.Opens}

theorem top_le_preimage (hx : ratPointImage x ∈ U) : ⊤ ≤ x.left ⁻¹ᵁ U := fun y _ => by
  obtain rfl : y = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
  exact hx

/-- The pullback of a function to a rational point is its value. -/
theorem appLE_eq_algebraMap (hx : ratPointImage x ∈ U) (a : Γ(X.left, U)) :
    x.left.appLE U ⊤ (top_le_preimage hx) a = algebraMap k _
      (Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hx a)) := by
  have e : x.left.appLE U ⊤ (top_le_preimage hx) = X.left.presheaf.germ U _ hx ≫
      Scheme.stalkClosedPointTo x.left ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
    rw [Scheme.germ_stalkClosedPointTo_assoc, Iso.trans_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  exact congr($e a).trans (algebraMap_point _).symm

/-- Constants act on D-modules as functions. -/
theorem constantOperator_eq_mulOn (V : X.left.Opens) (c : k) :
    constantOperator X (op V) c = mulOn X V (algebraMap k _ c) :=
  Subtype.ext (funext fun T => LinearMap.ext fun s => by
    change c • s = restrictSections X T.2 (algebraMap k _ c) * s
    rw [AlgHom.commutes, Algebra.smul_def])

theorem hasSectionsOn_top (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    HasSectionsOn ⊤ M := fun V =>
  Function.bijective_iff_has_inverse.2 ⟨resHom M (le_inf le_rfl le_top : V ≤ V ⊓ ⊤),
    fun x => (resHom_resHom M (le_inf le_rfl le_top) (inf_le_left : V ⊓ ⊤ ≤ V) x).trans
      (resHom_self _ _ x),
    fun x => (resHom_resHom M (inf_le_left : V ⊓ ⊤ ≤ V) (le_inf le_rfl le_top) x).trans
      (resHom_self M (le_refl (V ⊓ ⊤)) x)⟩

end Functions

variable [CharZero k]

/-- **Maps of D-modules on the point** are linear maps of the global sections. -/
theorem exists_hom_of_addMonoidHom {M N : DModule (point k)}
    (g : M.obj.val.obj (op ⊤) →+ N.obj.val.obj (op ⊤))
    (hg : ∀ (c : k) m, g (constantOperator (point k) (op ⊤) c • m) =
      constantOperator (point k) (op ⊤) c • g m) :
    ∃ φ : M ⟶ N, ∀ m, φ.hom.val.app (op ⊤) m = g m := by
  have : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))
  obtain ⟨φ, hφ⟩ := (bijective_operatorSections_map (isAffineOpen_top _)
    (hasSectionsOn_top N.obj) (M := M)).2 (ModuleCat.ofHom (X := (operatorSections ⊤).obj M)
      (Y := (operatorSections ⊤).obj N)
      { g with
        map_smul' := fun P m => by
          obtain ⟨c, rfl⟩ := exists_eq_algebraMap ⊤ P
          exact hg c m })
  exact ⟨φ, fun m => congr($hφ m)⟩

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {x : point k ⟶ X} {U : X.left.Opens}
  (hx : ratPointImage x ∈ U)

/-- The map from the structure sheaf of the point to the fibre of a D-module that is given by a
section near the point. -/
def fibreSection (M : DModule X) : M.obj.val.obj (op U) →+
    (DModule.structureSheaf (point k) ⟶ (transferDModule x).obj M) where
  toFun m := ObjectProperty.homMk (homOfSection (M := transferPullback x M.obj)
    (transferUnitOn x M.obj (top_le_preimage hx) m))
  map_zero' := ObjectProperty.hom_ext _ (Point.hom_ext ((sectionOfHom_homOfSection _).trans
    (map_zero (transferUnitOn x M.obj (top_le_preimage hx)))))
  map_add' m m' := ObjectProperty.hom_ext _ (Point.hom_ext ((sectionOfHom_homOfSection _).trans
    ((map_add (transferUnitOn x M.obj (top_le_preimage hx)) m m').trans
      (congrArg₂ (· + ·) (sectionOfHom_homOfSection _).symm (sectionOfHom_homOfSection _).symm))))

theorem sectionOfHom_fibreSection (M : DModule X) (m : M.obj.val.obj (op U)) :
    sectionOfHom (fibreSection hx M m).hom =
      transferUnitOn x M.obj (top_le_preimage hx) m :=
  sectionOfHom_homOfSection _

/-- The maps to the fibres are natural. -/
theorem fibreSection_map {M N : DModule X} (f : M ⟶ N) (m : M.obj.val.obj (op U)) :
    fibreSection hx M m ≫ (transferDModule x).map f =
      fibreSection hx N (f.hom.val.app (op U) m) := by
  refine ObjectProperty.hom_ext _ (Point.hom_ext ?_)
  refine Eq.trans ?_ (sectionOfHom_fibreSection hx N _).symm
  refine Eq.trans ?_ (LanglandsSatake.map_transferUnitOn x f.hom (top_le_preimage hx) m)
  exact congrArg (((transferBimodule x).sheafTensorOnSheaves.map f.hom).val.app (op ⊤))
    (sectionOfHom_fibreSection hx M m)

/-- Functions near the point act on the fibre through their values. -/
theorem fibreSection_functionSMul (M : DModule X) (a : Γ(X.left, U)) (m : M.obj.val.obj (op U)) :
    fibreSection hx M (functionSMul M.obj a m) =
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hx a) • fibreSection hx M m := by
  refine ObjectProperty.hom_ext _ (Point.hom_ext ((sectionOfHom_fibreSection hx M _).trans
    ((transferUnitOn_functionSMul x M.obj (top_le_preimage hx) a m).trans ?_)))
  refine Eq.trans ?_ (congrArg (constantOperator (point k) (op ⊤) _ • ·)
    (sectionOfHom_fibreSection hx M m).symm)
  rw [constantOperator_eq_mulOn, ← appLE_eq_algebraMap hx a]
  rfl

/-- **The fibre of a D-module at a rational point**: maps out of it are maps of the sections near
the point on which functions act through their values. -/
theorem existsUnique_fibreSection_comp (hU : IsAffineOpen U) (M : DModule X)
    {N : DModule (point k)} (w : M.obj.val.obj (op U) →+ (DModule.structureSheaf (point k) ⟶ N))
    (hw : ∀ (a : Γ(X.left, U)) m, w (functionSMul M.obj a m) =
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hx a) • w m) :
    ∃! g : (transferDModule x).obj M ⟶ N, ∀ m, fibreSection hx M m ≫ g = w m := by
  have : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))
  have : ((forgetAction X).obj M.obj).IsQuasicoherent := M.property
  have hb := DModuleMap.isBaseChangeMap_of_bijective
    (bijective_stalkBaseChange_transferUnit x M.obj) hU (isAffineOpen_top _) (top_le_preimage hx)
  have hu (m : M.obj.val.obj (op U)) : restrictDSection (transferPullback x M.obj)
      (top_le_preimage hx) ((transferUnit x M.obj).app U m) =
        sectionOfHom (fibreSection hx M m).hom :=
    (restrict_transferUnitOn x M.obj le_rfl (top_le_preimage hx) m).trans
      (sectionOfHom_fibreSection hx M m).symm
  let w' : M.obj.val.obj (op U) →+ N.obj.val.obj (op ⊤) :=
    { toFun := fun m => sectionOfHom (w m).hom
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun m m' => by rw [map_add]; rfl }
  have hc {N : DModule (point k)} (c : k) (n : N.obj.val.obj (op ⊤)) :
      functionSMul N.obj (algebraMap k _ c) n = constantOperator (point k) (op ⊤) c • n := by
    rw [constantOperator_eq_mulOn]
    rfl
  obtain ⟨g₀, hg₀, -⟩ := hb.existsUnique Γ((forgetAction (point k)).obj N.obj, ⊤) w' fun a m => by
    refine (congrArg (fun φ : DModule.structureSheaf (point k) ⟶ N => sectionOfHom φ.hom)
      (hw a m)).trans ?_
    refine Eq.trans (b := constantOperator (point k) (op ⊤) _ • sectionOfHom (w m).hom) rfl ?_
    rw [← hc, ← appLE_eq_algebraMap hx a]
    rfl
  obtain ⟨g, hg⟩ := exists_hom_of_addMonoidHom (M := (transferDModule x).obj M) (N := N)
    g₀.toAddMonoidHom fun c m => by
      rw [← hc, ← hc]
      exact g₀.map_smul _ m
  refine ⟨g, fun m => ObjectProperty.hom_ext _ (Point.hom_ext (((hg _).trans ?_).trans (hg₀ m))),
    fun g' hg' => (bijective_operatorSections_map (isAffineOpen_top _)
      (hasSectionsOn_top N.obj)).1 (ModuleCat.hom_ext (LinearMap.ext fun y => ?_))⟩
  · exact congrArg g₀ (hu m).symm
  · let l : Γ((forgetAction (point k)).obj (transferPullback x M.obj), ⊤) →ₗ[Γ((point k).left, ⊤)]
        Γ((forgetAction (point k)).obj N.obj, ⊤) :=
      { toFun := g'.hom.val.app (op ⊤)
        map_add' := map_add _
        map_smul' := fun a y => (g'.hom.val.app (op ⊤)).hom.map_smul (mulOn (point k) ⊤ a) y }
    have h : l = g₀ := hb.hom_ext fun m => ((congrArg (g'.hom.val.app (op ⊤)) (hu m)).trans
      (congrArg (fun φ : DModule.structureSheaf (point k) ⟶ N => sectionOfHom φ.hom) (hg' m))).trans
        (hg₀ m).symm
    exact congr($h y).trans (hg y).symm

/-- Maps out of the fibre agree if they agree on the sections near the point. -/
theorem fibre_hom_ext (hU : IsAffineOpen U) (M : DModule X) {N : DModule (point k)}
    {g g' : (transferDModule x).obj M ⟶ N}
    (h : ∀ m, fibreSection hx M m ≫ g = fibreSection hx M m ≫ g') : g = g' :=
  (existsUnique_fibreSection_comp hx hU M
    ((Linear.rightComp k _ g').toAddMonoidHom.comp (fibreSection hx M)) fun a m =>
      (congrArg (· ≫ g') (fibreSection_functionSMul hx M a m)).trans
        (Linear.smul_comp _ _ _ _ _ _)).unique h fun _ => rfl

end SatakeTheory.CoarseFunctor

end
