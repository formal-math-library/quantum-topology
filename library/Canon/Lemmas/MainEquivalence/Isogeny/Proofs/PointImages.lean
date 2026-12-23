import Canon.Lemmas.DerivedGeometry.Proofs.DGPointsSurjective
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OrbitImages

/-!
# Sheaves of points as direct images from the point

The sheaf of a point of a prestack is defined by the slice over the point.  Here it is compared with
the direct image along a map from the spectrum of the ground field.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversal_of_isPointSheaf`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **The sheaf of a point is the direct image of the structure sheaf of the point** along a map to
this point. -/
theorem exists_couniversal_of_isPointSheaf {Y : Prestack k} {z : Y.points _⦋0⦌}
    {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : IsPointSheaf Y z N) {y : point k ⟶ Y}
    {o : (point k).points _⦋0⦌} (ho : IsStronglyInitial o)
    (i : hoObj z ≅ hoObj ((Hom.points y).app _ o)) :
    ∃ w : (hoPull y).obj N ⟶ unitObject (point k),
      ∀ V, Function.Bijective fun a : V ⟶ N => (hoPull y).map a ≫ w := by
  have := animatedAlgebras.quasicategory k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory (point k).points := quasicategory_of_leftFibrations (point k).property
  obtain ⟨v, ⟨j⟩⟩ := Prestack.exists_dgPoint_iso (point k) o
  obtain ⟨R, hv⟩ : ∃ R, (dgPoints.algebra (point k)).app _ v = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hv' : (dgPoints.algebra Y).app _ ((dgPointsMap y).app _ v) = algebraVertex R := hv
  -- sheaves on the point are modules
  obtain ⟨ε₀, hε₀⟩ := TwoCells.exists_homMk_eq j.inv
  obtain ⟨V₀, _, h₀, h₀'⟩ := exists_pointSlice_equivalence ε₀
    (nonempty_invStruct_of_isIso_homMk ε₀ (hε₀ ▸ j.isIso_inv)) hv
  have ht : pointSlice.toBase (point k) o ≫ toPoint (point k) = pointSlice.toBase (point k) o :=
    toPoint_ext _ _
  have : (hoPull (pointSlice.toBase (point k) o)).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence _
      (ht ▸ isEquivalence_points_pointSlice (point k) o ho))
  let E := StableHomotopy.map (isStableCategory_qcoh (point k)) (isStableCategory_moduleCategory R)
    (pointValue hv)
  have : E.IsEquivalence := by
    rw [← show _ ⋙ V₀ = E from h₀']
    infer_instance
  -- the point of `Y`
  let F := (hoFunctor.map (Hom.points y)).toFunctor
  let j' : hoObj z ≅ hoObj ((Hom.points y).app _ v.1.1) := i ≪≫ F.mapIso j.symm
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq j'.hom
  obtain ⟨V, _, h, h'⟩ := exists_pointSlice_equivalence (v := (dgPointsMap y).app _ v) ε
    (nonempty_invStruct_of_isIso_homMk ε (hε ▸ j'.isIso_hom)) hv'
  obtain ⟨G, adj, ⟨m⟩⟩ := hN
  have hw {W} (m : N ≅ G.obj W) : ∃ w, ∀ V, Function.Bijective fun a : V ⟶ N =>
      (hoPull (pointSlice.toBase Y z)).map a ≫ w := ⟨(adj.homEquiv _ W).symm m.hom, fun V => by
    simp_rw [← adj.homEquiv_naturality_left_symm]
    exact (adj.homEquiv _ _).symm.bijective.comp m.homToEquiv.bijective⟩
  have h₁ := (exists_couniversal_iff (UC := 𝟭 _) (eqToIso h' ≪≫ (Functor.leftUnitor _).symm)
    (Iso.refl N) (eqToIso h)).1 (hw m)
  refine (exists_couniversal_iff (UC := 𝟭 _) (UD := E) (eqToIso ?_ ≪≫ (Functor.leftUnitor _).symm)
    (Iso.refl N) (eqToIso ?_)).2 h₁
  · exact (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue y hv rfl hv'))
  · exact congrArg hoObj (pointValue_structureSheaf hv)

end SatakeTheory.MainEquivalence

end
