import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.AffineImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.PointHomotopy

/-!
# The sheaf of a point as a direct image along a map

A point of a prestack over the ground field is a map from the point.  The sheaf of the point is the
direct image of the structure sheaf along this map.

## Main results

* `SatakeTheory.MainEquivalence.exists_point_hom`: points over the ground field are maps.
* `SatakeTheory.MainEquivalence.IsPointSheaf.exists_forall_bijective`: their sheaves.
* `SatakeTheory.MainEquivalence.IsPointSheaf.of_edge`: isomorphic points.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

open InfinityCat hiding IsInvertibleEdge

/-- The direct image along an equivalence after a left adjoint. -/
theorem CategoryTheory.Adjunction.exists_forall_bijective {C D E : Type*} [Category* C]
    [Category* D] [Category* E] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {U : D} {N : C}
    (i : N ≅ G.obj U) {J : D ⥤ E} [J.Full] [J.Faithful] {U' : E} (j : J.obj U ≅ U') :
    ∃ v : (F ⋙ J).obj N ⟶ U', ∀ V, Function.Bijective fun a : V ⟶ N => (F ⋙ J).map a ≫ v := by
  refine ⟨J.map ((adj.homEquiv _ _).symm i.hom) ≫ j.hom, fun V => ?_⟩
  have h : (fun a : V ⟶ N => (F ⋙ J).map a ≫ J.map ((adj.homEquiv _ _).symm i.hom) ≫ j.hom) =
      fun a => (((i.homToEquiv (Z := V)).trans (adj.homEquiv _ _).symm).trans
        ((Functor.FullyFaithful.ofFullyFaithful J).homEquiv.trans j.homToEquiv)) a := by
    funext a
    simp [Adjunction.homEquiv_counit]
  rw [h]
  exact Equiv.bijective _

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [CommRing k] {Y : Prestack k} {y : Y.points _⦋0⦌}

/-- A point over an initial algebra is a map from the point. -/
theorem exists_point_hom (hy : IsStronglyInitial (Y.proj.app _ y)) :
    ∃ (p : point k ⟶ Y) (z : (point k).points _⦋0⦌), IsStronglyInitial z ∧
      (Hom.points p).app _ z = y := by
  obtain ⟨f, hf, hfy⟩ := leftFibrations.exists_map_of_isStronglyInitial Y.property
    (𝟙 (animatedAlgebras k : SSet.{u + 1})) hy y rfl
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), _, hy, hfy⟩

end

variable {k : Type u} [Field k] [CharZero k] {T Y : Prestack k}

/-- Homotopic maps have isomorphic inverse images. -/
theorem nonempty_hoPull_iso_of_homotopy {f g : T ⟶ Y}
    (h : AreNaturallyEquivalentOver Y.proj (Hom.points f) (Hom.points g)) :
    Nonempty (hoPull f ≅ hoPull g) :=
  have ⟨_, _, h₀, h₁, hh, _⟩ := h
  nonempty_iso_sheafPullback
    (hh.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (Hom.points_proj f))) h₀ h₁

variable {y : Y.points _⦋0⦌} {N : StableHomotopy (isStableCategory_qcoh Y)}

/-- **The sheaf of a point is a direct image** along each map that gives the point. -/
theorem IsPointSheaf.exists_forall_bijective {p : T ⟶ Y} {z : T.points _⦋0⦌}
    (hN : IsPointSheaf Y ((Hom.points p).app _ z) N) (hz : IsStronglyInitial z) :
    ∃ v : (hoPull p).obj N ⟶ unitObject T,
      ∀ V, Function.Bijective fun a : V ⟶ N => (hoPull p).map a ≫ v := by
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_comp_toBase p hz (SSet.Edge.id _)
    ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨G, adj, ⟨i⟩⟩ := hN
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : (hoPull E).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_underlyingPullback_of_isEquivalence E hE')
  rw [← hoPull_comp hE]
  exact adj.exists_forall_bijective i (eqToIso (hoPull_obj_unitObject E))

/-- **Isomorphic points have the same sheaf.** -/
theorem IsPointSheaf.of_edge (hN : IsPointSheaf Y y N) {y' : Y.points _⦋0⦌} (e : SSet.Edge y y')
    (he : Y.points.IsInvertibleEdge e.edge) : IsPointSheaf Y y' N := by
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_comp_toBase (pointSlice.toBase Y y')
    (HomInitial.isStronglyInitial_identity y')
    (SSet.Edge.mk e.edge e.src_eq (e.tgt_eq.trans (pointSlice.toBase_identityPoint Y y').symm)) he
  obtain ⟨G, adj, ⟨i⟩⟩ := hN
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : (hoPull E).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_underlyingPullback_of_isEquivalence E hE')
  have h : hoPull (pointSlice.toBase Y y) ⋙ hoPull E = hoPull (pointSlice.toBase Y y') :=
    hoPull_comp hE
  let j := eqToIso (hoPull_obj_unitObject E)
  exact ⟨(hoPull E).inv ⋙ G,
    (adj.comp (hoPull E).asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso h),
    ⟨i ≪≫ G.mapIso ((hoPull E).asEquivalence.unitIso.app _ ≪≫ (hoPull E).inv.mapIso j)⟩⟩

/-- **Homotopic maps give the same sheaves.** -/
theorem IsPointSheaf.of_homotopy {f g : T ⟶ Y}
    (h : AreNaturallyEquivalentOver Y.proj (Hom.points f) (Hom.points g)) {y : T.points _⦋0⦌}
    (hN : IsPointSheaf Y ((Hom.points f).app _ y) N) :
    IsPointSheaf Y ((Hom.points g).app _ y) N := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  obtain ⟨e, he⟩ := h.areNaturallyEquivalent.exists_edge y
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact hN.of_edge e ⟨I.ofEq rfl⟩

end SatakeTheory.MainEquivalence

end
