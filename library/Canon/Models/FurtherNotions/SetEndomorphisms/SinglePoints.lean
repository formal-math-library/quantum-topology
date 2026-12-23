/-
The little `0`-cubes as families of single points.
-/
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.FurtherNotions.SetEndomorphisms.UnderSlice
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LittleCubesModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictedActions
import Canon.Models.FurtherTheory.SetCentres.PairMaps
import Canon.Models.FurtherNotions.SetEndomorphisms.Actions

/-!
# The little `0`-cubes as families of single points

A cube of dimension zero is a point, so the little `0`-cubes are the nerve of an ordinary category,
and so are the arrows out of one of them.

## Main definitions and results

* `FurtherNotions.SetEndomorphisms.SingleFamily`: the category of families of single points.
* `FurtherNotions.SetEndomorphisms.isIso_singleNerve`: its nerve is the ∞-operad of little `0`-cubes.
* `FurtherNotions.SetEndomorphisms.sliceIso x`: the arrows out of `x` are the nerve of a category.
* `FurtherNotions.SetEndomorphisms.isPointed_single`: the conditions for actions in sets.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- The families of single points. -/
def isSingle : ObjectProperty (RectFam.{1} 0) :=
  fun K => ∀ i, K.1.piece i = Sum.inl 1

/-- The category of families of single points. -/
abbrev SingleFamily : Type 1 := isSingle.FullSubcategory

/-- The families of single points as little `0`-cubes. -/
def singleNerve : nerve SingleFamily ⟶ (singleCubes.{1} 0 : SSet.{1}) :=
  Subcomplex.lift (nerveMap isSingle.ι ≫ rectNerve 0)
    (range_le_fullSubcomplex _ fun x => (nerveEquiv x).property)

/-- A family of single points among the families of unions of points. -/
theorem singleNerve_ι :
    singleNerve ≫ (singleCubes 0).ι = nerveMap isSingle.ι ≫ rectNerve 0 :=
  rfl

/-- A family of single points as a vertex. -/
theorem singleNerve_vertex (x : SingleFamily) :
    (singleCubes 0).ι.app (op ⦋0⦌) (singleNerve.app (op ⦋0⦌) (nerveEquiv.symm x)) =
      (rectNerve 0).app (op ⦋0⦌) (nerveEquiv.symm x.obj) :=
  congrArg ((rectNerve 0).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **The little `0`-cubes are the nerve of the category of families of single points.** -/
theorem isIso_singleNerve : IsIso singleNerve := by
  have := isIso_rectNerve_zero.{1}
  obtain ⟨r, hr⟩ : ∃ r : (singleCubes.{1} 0 : SSet.{1}) ⟶ nerve (RectFam.{1} 0),
      r ≫ rectNerve 0 = (singleCubes 0).ι :=
    ⟨(singleCubes 0).ι ≫ inv (rectNerve 0), by rw [Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]⟩
  have h (x : (singleCubes.{1} 0 : SSet.{1}) _⦋0⦌) : isSingle (nerveEquiv (r.app _ x)) := by
    have e : (rectNerve.{1} 0).app (op ⦋0⦌) (r.app (op ⦋0⦌) x) = x.1 :=
      congrArg (fun f : (singleCubes.{1} 0 : SSet.{1}) ⟶ _ => f.app (op ⦋0⦌) x) hr
    have key : ∀ z : (nerve (RectFam.{1} 0)) _⦋0⦌, (rectNerve.{1} 0).app (op ⦋0⦌) z = x.1 →
        isSingle (nerveEquiv z) := fun z hz => by
      have h := (vertex_mem_fullSubcomplex_iff _).1 x.2
      rwa [← hz] at h
    exact key _ e
  refine ⟨toNerveFull isSingle r h, ?_, ?_⟩
  · have : Mono (nerveMap isSingle.ι) := mono_nerveMap_ι _
    rw [← cancel_mono (nerveMap isSingle.ι), Category.assoc, toNerveFull_ι,
      ← cancel_mono (rectNerve 0), Category.assoc, hr, singleNerve_ι, Category.id_comp]
  · rw [← cancel_mono (singleCubes 0).ι, Category.assoc, singleNerve_ι, ← Category.assoc,
      toNerveFull_ι, hr, Category.id_comp]

/-- The identity of an object as an object under it. -/
theorem underToSlice_identity {D : Type 1} [Category.{0} D] (x : D) :
    (underToSlice x).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 x))) =
      identityArrow (O := nerve D) (nerveEquiv.symm x) := by
  refine altSlice.vertex_ext ?_ fun k => ?_
  · refine (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 x))))
      (underToSlice_comp_forget x)).trans ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_const (X := nerve D) (nerveEquiv.symm x)).symm
    exact ComposableArrows.ext₀ rfl
  · refine (legEdge_underToSlice x (Under.mk (𝟙 x)) k).trans ?_
    exact (nerve.σ₀_mk₀_eq x).symm.trans (InfinityCat.const_app_one _ _).symm

variable (x : SingleFamily)

/-- The objects under a family of single points as arrows of little `0`-cubes. -/
def sliceIso : nerve (Under x) ≅
    altSlice (SSet.const (singleNerve.app _ (nerveEquiv.symm x)) :
      (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} 0 : SSet.{1})) :=
  have := isIso_underToSlice x
  have := isIso_singleNerve
  have := altSlice.isIso_postcomp singleNerve
    (const_comp (X := (Δ[0] : SSet.{1})) (nerveEquiv.symm x) singleNerve)
  asIso (underToSlice x ≫ altSlice.postcomp singleNerve (const_comp _ _))

/-- The targets of arrows. -/
theorem sliceIso_comp_forget : (sliceIso x).hom ≫ altSlice.forget _ ≫ (singleCubes 0).ι =
    nerveMap (Under.forget x ⋙ isSingle.ι) ≫ rectNerve 0 := by
  change (underToSlice x ≫ altSlice.postcomp singleNerve _) ≫ _ = _
  rw [Category.assoc, ← Category.assoc _ (altSlice.forget _), altSlice.postcomp_forget,
    Category.assoc, ← Category.assoc, underToSlice_comp_forget, singleNerve_ι]
  rfl

/-- The members of the targets of arrows. -/
theorem sliceIso_comp_proj : (sliceIso x).hom ≫ altSlice.forget _ ≫ singleCubesProj 0 =
    nerveMap (Under.forget x ⋙ isSingle.ι ⋙ RectFam.index 0) := by
  have h := congrArg (· ≫ cubeFamilies.proj.{1} 0) (sliceIso_comp_forget x)
  simp only [Category.assoc, rectNerve_comp_proj] at h
  exact h

/-- Composition keeps identity arrows. -/
theorem postcomp_identityArrow {C D : SSet.{1}} (F : C ⟶ D) (X : C _⦋0⦌) {Y : D _⦋0⦌}
    (hY : F.app _ X = Y) (h : (SSet.const X : (Δ[0] : SSet.{1}) ⟶ C) ≫ F = SSet.const Y) :
    (altSlice.postcomp F h).app (op ⦋0⦌) (identityArrow X) = identityArrow Y := by
  subst hY
  exact altSlice.obj_ext (const_comp X F) (const_comp X F)

/-- The identity arrow. -/
theorem sliceIso_identity : (sliceIso x).hom.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 x))) =
    identityArrow (singleNerve.app _ (nerveEquiv.symm x)) := by
  refine Eq.trans ?_ (postcomp_identityArrow singleNerve (nerveEquiv.symm x) rfl (const_comp _ _))
  rw [← underToSlice_identity]
  rfl

/-- A morphism of families of single points is inert when it is coCartesian among all families. -/
theorem mem_inert {k l : Under x} {f : k ⟶ l} (hf : rectCoCartesian 0 f.right.hom) :
    IsInertEdgeOver (singleCubesProj 0) ((altSlice.forget _).app (op ⦋1⦌)
      ((sliceIso x).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  refine (FieldTheoryResults.DefectTriple.isInertEdgeOver_singleCubes_iff _).2 ?_
  have h := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (sliceIso_comp_forget x)
  refine (congrArg (IsCoCartesianEdge (cubeFamilies.proj.{1} 0)) h).mpr ?_
  exact (congrArg (fun e => IsCoCartesianEdge (cubeFamilies.proj.{1} 0) ((rectNerve 0).app _ e))
    (nerveMap_app_mk₁ (Under.forget x ⋙ isSingle.ι) f)).mpr hf

/-- A family of single points is one of the standard ones. -/
theorem exists_eq_singlePoints (y : SingleFamily) :
    ∃ N, y = ⟨singlePoints N, fun _ => rfl⟩ := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨N, k, rfl⟩ := RectFam.exists_eq_cubes y
  obtain rfl : k = fun _ => 1 := funext fun i => Sum.inl_injective (hy i)
  exact ⟨N, rfl⟩

/-- A morphism of single points that keeps the point is an isomorphism. -/
theorem isIso_of_keeps {y y' : SingleFamily} (g : y ⟶ y')
    (hy : ((RectFam.index 0).obj y.obj).card = 1) (hy' : ((RectFam.index 0).obj y'.obj).card = 1)
    (hg : ∃ b, (RectFam.index 0).map g.hom b ≠ none) : IsIso g := by
  obtain ⟨N, rfl⟩ := exists_eq_singlePoints y
  obtain ⟨M, rfl⟩ := exists_eq_singlePoints y'
  obtain rfl : N = 1 := hy
  obtain rfl : M = 1 := hy'
  obtain rfl : g = 𝟙 _ := ObjectProperty.hom_ext _ (hom_ext_toPoint fun i => by
    obtain ⟨b, hb⟩ := hg
    obtain rfl : b = i := Subsingleton.elim (α := Fin 1) _ _
    refine iff_of_true hb ?_
    exact (congrFun ((RectFam.index 0).map_id _) b).trans_ne (Option.some_ne_none _))
  infer_instance

/-- The arrows out of a single point satisfy the conditions for actions in sets. -/
theorem isPointed_single (hx : ((RectFam.index 0).obj x.obj).card = 1) :
    IsPointed (Under.forget x ⋙ isSingle.ι ⋙ RectFam.index 0)
      {l | IsInertEdgeOver (singleCubesProj 0)
        ((altSlice.forget _).app (op ⦋1⦌) ((sliceIso x).hom.app (op ⦋1⦌) l))} (Under.mk (𝟙 x)) where
  card := hx
  exists_keep k b := by
    obtain ⟨y, h, rfl⟩ := Under.mk_surjective k
    obtain ⟨N, rfl⟩ := exists_eq_singlePoints y
    obtain ⟨c, hc, hb⟩ := exists_keepPoint.{1} (N := N) b
    let c' : (⟨singlePoints N, fun _ => rfl⟩ : SingleFamily) ⟶ ⟨singlePoints 1, fun _ => rfl⟩ :=
      ObjectProperty.homMk c
    exact ⟨Under.mk (h ≫ c'), Under.homMk c', mem_inert x hc, rfl, hb⟩
  isIso f hk hf :=
    have : IsIso ((Under.forget x).map f) := isIso_of_keeps f.right hx hk hf
    isIso_of_reflects_iso f (Under.forget x)
  id_mem k := mem_inert x (rectCoCartesian_id 0 _)

end FurtherNotions.SetEndomorphisms

end
