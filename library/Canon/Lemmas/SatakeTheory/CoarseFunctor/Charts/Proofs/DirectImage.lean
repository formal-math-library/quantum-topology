import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals

/-!
# Direct images of complexes from a chart

Restriction of crystals on a prestack to the chart of a smooth point has a right adjoint. The
restriction of its values to another smooth point is the direct image from the coproduct of the two
points, so maps to it are maps of inverse images on the coproduct.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_pushforward`: the right adjoint on the charts.
* `SatakeTheory.CoarseFunctor.Joint.exists_directImage`: the right adjoint for complexes of modules
  over the operators.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {a : X.obj}
  (ha : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : a ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : X.obj} (f : x ⟶ y) (g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)

include ha in
/-- Restriction to the chart of `a` has a right adjoint, and maps from crystals on the chart of
another point `w` to its values are determined by their pullbacks to the chart of the coproduct. -/
theorem exists_pushforward {w d : X.obj} {m : w ⟶ d} {n : a ⟶ d}
    (h : ∀ {y : X.obj} (f : w ⟶ y) (g : a ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (W : ChartCrystal a) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (toChart a).obj G ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ G => (toChart a).map φ ≫ ε) ∧
      ∀ N : ChartCrystal w, Function.Injective fun φ : N ⟶ (toChart w).obj G =>
        (chartPull m).map φ ≫ eqToHom (Functor.congr_obj
          ((toChart_chartPull m).trans (toChart_chartPull n).symm) G) ≫ (chartPull n).map ε := by
  have := quasicategory_dgAlgebra k
  have e : deRhamMap (chartMap n) ≫ deRhamMap (elementsProj X (coyoneda.obj (op a))) =
      deRhamMap (chartMap m) ≫ deRhamMap (elementsProj X (coyoneda.obj (op w))) :=
    (deRhamMap_chartMap_comp n).trans (deRhamMap_chartMap_comp m).symm
  obtain ⟨G, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
    (hasPointwisePushforward_elementsProj X ha)
    (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap
      (isPullback_pointsMap_chartMap h).flip e) e) e W
  exact ⟨G, ε, h₁, fun N => (h₂ N).1⟩

include ha in
/-- There are no maps from a crystal to the values of the right adjoint if there are none on the
coproduct. -/
theorem exists_pushforward_subsingleton (W : ChartCrystal a) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (toChart a).obj G ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ G => (toChart a).map φ ≫ ε) ∧
      ∀ {w d : X.obj} {m : w ⟶ d} {n : a ⟶ d},
        (∀ {y : X.obj} (f : w ⟶ y) (g : a ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g) →
        ∀ N : ChartCrystal w, Subsingleton ((chartPull m).obj N ⟶ (chartPull n).obj W) →
          Subsingleton (N ⟶ (toChart w).obj G) := by
  obtain ⟨c, m, n, -, hc⟩ := ha a
  obtain ⟨G, ε, h₁, -⟩ := exists_pushforward ha hc W
  refine ⟨G, ε, h₁, fun h N hN => ⟨fun f g => ?_⟩⟩
  obtain ⟨G', ε', h₁', h₂⟩ := exists_pushforward ha h W
  obtain ⟨φ, hφ⟩ := (h₁' G).2 ε
  obtain ⟨ψ, hψ⟩ := (h₁ G').2 ε'
  have h₃ : φ ≫ ψ = 𝟙 G := (h₁ G).1 (by
    change (toChart a).map (φ ≫ ψ) ≫ ε = (toChart a).map (𝟙 G) ≫ ε
    rw [Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (congrArg (_ ≫ ·) hψ).trans hφ)
  have h₄ : f ≫ (toChart _).map φ = g ≫ (toChart _).map φ :=
    h₂ N (@Subsingleton.elim _ hN _ _)
  have h₅ := congrArg (· ≫ (toChart _).map ψ) h₄
  simpa only [Category.assoc, ← Functor.map_comp, h₃, CategoryTheory.Functor.map_id,
    Category.comp_id] using h₅

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (X.p.obj a)]
  (K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj a))))

include ha in
/-- **The direct image of a complex from a chart**: the right adjoint of restriction to the chart
exists, and changes base.  So maps to its restriction to a point vanish if they vanish on the
coproduct with the chart. -/
theorem exists_directImage :
    ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (chartComplex a).obj M ⟶ K),
      (∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex a).map φ ≫ ε) ∧
      ∀ {w d : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj d)] {m : w ⟶ d}
        {n : a ⟶ d},
        (∀ {y : X.obj} (f : w ⟶ y) (g : a ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g) →
        ∀ L : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))),
          Subsingleton ((derivedPullback (X.p.map m).hom).obj L ⟶
            (derivedPullback (X.p.map n).hom).obj K) →
              Subsingleton (L ⟶ (chartComplex w).obj M) := by
  let W := (chartOperators a).objPreimage K
  let j : (chartOperators a).obj W ≅ K := (chartOperators a).objObjPreimageIso K
  obtain ⟨G, ε, h₁, h₂⟩ := exists_pushforward_subsingleton ha W
  obtain ⟨i⟩ := nonempty_chartOperators_iso a
  refine ⟨G, i.inv.app G ≫ (chartOperators a).map ε ≫ j.hom, fun Q => ?_, ?_⟩
  · let e : (Q ⟶ G) ≃ ((chartComplex a).obj Q ⟶ K) := (Equiv.ofBijective _ (h₁ Q)).trans
      ((Functor.FullyFaithful.ofFullyFaithful (chartOperators a)).homEquiv.trans
        (Iso.homCongr (i.app Q) j))
    convert e.bijective using 1
    funext φ
    change (chartComplex a).map φ ≫ i.inv.app G ≫ (chartOperators a).map ε ≫ j.hom =
      i.inv.app Q ≫ (chartOperators a).map ((toChart a).map φ ≫ ε) ≫ j.hom
    rw [i.inv.naturality_assoc, Functor.map_comp, Category.assoc]
    rfl
  · intro w d _ _ m n h L hL
    let N := (chartOperators w).objPreimage L
    let l : (chartOperators w).obj N ≅ L := (chartOperators w).objObjPreimageIso L
    obtain ⟨i'⟩ := nonempty_chartOperators_iso w
    obtain ⟨p⟩ := nonempty_chartPull_iso m
    obtain ⟨q⟩ := nonempty_chartPull_iso n
    have h₃ := h₂ h N ((Functor.FullyFaithful.ofFullyFaithful (chartOperators d)).homEquiv.trans
      (Iso.homCongr ((p.app N).symm ≪≫ (derivedPullback (X.p.map m).hom).mapIso l)
        ((q.app W).symm ≪≫ (derivedPullback (X.p.map n).hom).mapIso j))).subsingleton
    exact ((Functor.FullyFaithful.ofFullyFaithful (chartOperators w)).homEquiv.trans
      (Iso.homCongr l (i'.app G))).symm.subsingleton

end SatakeTheory.CoarseFunctor.Joint
