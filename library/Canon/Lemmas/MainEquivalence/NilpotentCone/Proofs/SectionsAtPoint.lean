import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointVectors
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts

/-!
# Sections of vector bundles along a curve, at a point of the curve

Let `S` be an affine scheme and `X` a smooth projective curve.  A map from a connective sheaf on
`S × X_dR` to a vector bundle is determined by its restriction to one point of `X`: tensoring with
the dual bundle makes it a map to the structure sheaf.  So a section over `S × X_dR` of a vector
bundle is zero if its value at one classical point of the curve is.

## Main results

* `SatakeTheory.MainEquivalence.eq_of_map_atPoint`: maps to vector bundles.
* `SatakeTheory.MainEquivalence.eq_zero_of_sectionValue_eq_zero`: sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori MonoidalCategory
  SatakeTheory.CoarseFunctor
open DerivedGeometry.TrivialTorsors (isStronglyInitial_resolvedGround resolvedGround)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Point

variable {k : Type u} [Field k] [CharZero k]

/-- A prestack with a dg point over an algebra that has a rational point has a rational point. -/
theorem nonempty_point_hom {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : CommAlgCat.{u} k} (hy : IsOverResolution y R) (ε : R →ₐ[k] k) :
    Nonempty (point k ⟶ Y) := by
  let E := (nerve.edgeMk (CommAlgCat.ofHom ε : R ⟶ CommAlgCat.of k k)).map (resolvedPoints k)
  obtain ⟨l, -, hl⟩ := (leftFibrations_dgPointsAlgebra Y).exists_lift_edge y E.edge
    (E.src_eq.trans hy.symm)
  have h₀ : (dgPoints.algebra Y).app (op ⦋0⦌) ((dgPoints Y : SSet.{u + 1}).δ 0 l) =
      algebraVertex (resolvedGround k) :=
    (δ_naturality_apply _ _ _).trans ((congrArg _ hl).trans (E.tgt_eq.trans
      (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))))
  obtain ⟨σ, hσ, -⟩ := LeftClass.exists_section Y.property
    ((isEquivalence_toAnimated k).isStronglyInitial_app isStronglyInitial_resolvedGround)
    (((dgPoints Y : SSet.{u + 1}).δ 0 l).2.trans (congrArg ((toAnimated k).app _) h₀))
  exact ⟨ObjectProperty.homMk (Over.homMk σ hσ)⟩

/-- The affine prestack has an initial point, where functions have homology in degree zero alone. -/
theorem exists_isStronglyInitial_fst {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}
    {R : CommAlgCat.{u} k}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints R P) (q : ReductionPoint X) : ∃ w : (dgPoints S : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial w ∧ ∀ a, ∀ n : ℤ, n ≠ 0 →
        ((valueTuple S (structureSheaf S) w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨H, hH, hH₁, hHa⟩ := hP.exists_fst
  have he := algebra_component_edge hHa rfl hH₁ q
  have hw : (dgPoints.algebra S).app (op ⦋0⦌) ((ι₀ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm q)) =
      algebraVertex (resolvedObj k R) :=
    (isOverResolution_source _ he).trans (congrArg
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  refine ⟨_, hH q, fun a n hn => ?_⟩
  rcases hn.lt_or_gt with h | h
  · exact connectiveHo_unitSheaf S _ a n h
  · exact homologyVanishes_structureSheaf hw a h

end Point

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]
  {S : Prestack k}

section Maps

variable {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  (hS : ∀ a, ∀ n : ℤ, n ≠ 0 →
    ((valueTuple S (structureSheaf S) w).obj a).toDGModule.HomologyVanishes n)

include hw hS

/-- Maps from a connective sheaf to a vector bundle on tuples are determined at a tuple. -/
theorem eq_of_tuple {K : Type u} [Finite K] [Nonempty K]
    {c : SheafClasses (prod S (tuplesDeRham X K))} (hc : c ∈ bundleClasses _)
    (z : point k ⟶ tuplesDeRham X K) {Z : qcohHo.obj (op (prod S (tuplesDeRham X K)))}
    (hZ : connectiveHo _ Z) {f f' : Z ⟶ (tensorClass c).obj (Tori.unitSheaf _)}
    (h : (sheafPullback (atPoint S z)).map f = (sheafPullback (atPoint S z)).map f') : f = f' := by
  obtain ⟨iH, iP, iZ, iA, iT, _, -, _, _, _, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨-, o, o', ⟨_⟩, rfl, h'⟩ := hc
  have : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
  obtain ⟨adj⟩ := nonempty_adjunction_tensorClass o' o
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso (atPoint S z) (toSkeleton o')
  have e : (sheafPullback (prod.fst S (tuplesDeRham X K))).obj (Tori.unitSheaf S) =
      Tori.unitSheaf _ := sheafPullback_unitSheaf _
  have key := (map_eq_iff_of_iso κ f f').2 (congrArg _ h)
  refine (adj.homEquiv _ _).symm.injective ((cancel_mono (eqToHom e.symm)).1
    (eq_of_slice hψ hw (N := Tori.unitSheaf S) hS (connectiveHo_tensorClass h' hZ) z ?_))
  change (sheafPullback (atPoint S z)).map _ = (sheafPullback (atPoint S z)).map _
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp]
  exact congrArg (fun g => (g ≫ _) ≫ _) key

/-- **Maps from a connective sheaf to a vector bundle** on `S × X_dR` are determined at a point of
the curve. -/
theorem eq_of_map_atPoint {L : qcohHo.obj (op (prod S (schemeDeRham X)))}
    (hL : sheafClass L.as.as ∈ bundleClasses _) (x : point k ⟶ schemeDeRham X)
    {Z : qcohHo.obj (op (prod S (schemeDeRham X)))} (hZ : connectiveHo _ Z) {f f' : Z ⟶ L}
    (h : (sheafPullback (atPoint S x)).map f = (sheafPullback (atPoint S x)).map f') : f = f' := by
  let t : tuplesDeRham X (Labels.{u} 0) ⟶ schemeDeRham X := tupleEntry (0 : Fin 1)
  have : IsIso t := isIso_tupleEntry
  let m := prod.map (𝟙 S) t
  let z := x ≫ inv t
  have hm : atPoint S z ≫ m = atPoint S x := by
    rw [atPoint_prodMap, Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hm' : prod.map (𝟙 S) (inv t) ≫ m = 𝟙 _ := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, Category.comp_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have : (sheafPullback m).Faithful := Functor.Faithful.of_comp_eq (G := sheafPullback _)
    (H := 𝟭 _) ((sheafPullback_comp _ m).symm.trans ((congrArg sheafPullback hm').trans
      (sheafPullback_id _)))
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso (a := structureSheaf _)
    (x := ((sheafPullback m).obj L).as.as) (c := pullbackClass m (sheafClass L.as.as))
    ((pullbackClass_sheafClass m L.as.as).symm.trans (by
      rw [sheafClass_structureSheaf, one_mul]))
  let j : (sheafPullback m).obj L ⟶ (tensorClass _).obj (Tori.unitSheaf _) := i.inv
  have : IsIso j := ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩
  refine (sheafPullback m).map_injective ((cancel_mono j).1 (eq_of_tuple hw hS
    (pullbackClass_mem_bundleClasses m hL) z (connectiveHo_pullback m hZ) ?_))
  rw [Functor.map_comp, Functor.map_comp]
  refine congrArg (· ≫ _) ((map_eq_iff_of_iso (eqToIso ((congrArg sheafPullback hm.symm).trans
    (sheafPullback_comp _ m))) f f').1 h)

end Maps

/-- **A section along a curve is zero if its value at one classical point is**: sections over
`S × X_dR` of vector bundles, for affine `S`. -/
theorem eq_zero_of_sectionValue_eq_zero {R : CommAlgCat.{u} k}
    {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    (hP : IsTensorPoints R P) {L : StableHomotopy (isStableCategory_qcoh (prod S (schemeDeRham X)))}
    (hL : sheafClass L.as.as ∈ bundleClasses _) {q : ReductionPoint X} (ε : q.1.obj →ₐ[k] k)
    {r : unitObject (prod S (schemeDeRham X)) ⟶ L}
    (h : sectionValue L (P.app (op ⦋0⦌) (nerveEquiv.symm q)) r = 0) : r = 0 := by
  obtain ⟨Y, d, y, hy, hy', hd⟩ := exists_pointChart q
  obtain ⟨v, hv⟩ := hP.exists_isChartPoint hy hd
  obtain ⟨x⟩ := nonempty_point_hom hy' ε
  obtain ⟨w, hw, hS⟩ := exists_isStronglyInitial_fst hP q
  let o : unitObject (prod S (schemeDeRham X)) ⟶ L := 0
  have h₁ : sectionValue L ((dgPointsMap (prod.map (𝟙 S) d)).app (op ⦋0⦌) v) r = 0 := by
    rw [hv.map_eq]
    exact h
  have h₂ : pullSection (prod.map (𝟙 S) d) r = 0 :=
    (bijective_sectionValue _ hv.isStronglyInitial).1 ((bijective_eqToHom_map
      (sheafValue_pullback _ L v)).1 ((sectionValue_pullSection _ v r).trans (h₁.trans (by
        rw [map_zero, map_zero]))))
  have h₃ : (hoPull (prod.map (𝟙 S) d)).map r = (hoPull (prod.map (𝟙 S) d)).map 0 :=
    (cancel_epi (eqToHom (hoPull_obj_unitObject _).symm)).1 (h₂.trans (by
      rw [Functor.map_zero, Limits.comp_zero]))
  have hx : atPoint S (x ≫ d) = atPoint S x ≫ prod.map (𝟙 S) d :=
    (Category.id_comp _).symm.trans (atPoint_prodMap (𝟙 S) x d).symm
  exact eq_of_map_atPoint hw hS hL (x ≫ d) (connectiveHo_unitSheaf _)
    ((map_eq_iff_of_iso (eqToIso ((congrArg sheafPullback hx).trans (sheafPullback_comp _ _)))
      r o).2 (congrArg (sheafPullback (atPoint S x)).map h₃))

end SatakeTheory.MainEquivalence

end
