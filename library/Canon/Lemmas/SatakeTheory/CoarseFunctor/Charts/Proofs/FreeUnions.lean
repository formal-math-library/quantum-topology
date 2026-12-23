import Canon.Lemmas.CategoryTheory.Functor.FullSquares
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasFreeInvariance
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.DisjointUnions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Maps of crystals on a union of free extensions of a point

Pullback of crystals along a free extension of a point with values in the field is full on the maps
out of the shifts of the unit. So such a map on a finite disjoint union of free extensions, to a
crystal pulled back from the point, is zero if it is zero on one point of each part.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_chartPull_map_eq`
* `SatakeTheory.CoarseFunctor.Joint.eq_zero_of_forall_chartPull_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
open BunUnipotent (IsFreeExtension)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {b c : X.obj}

omit [CharZero k] in
/-- An algebra equal to the field is a polynomial algebra in no variables. -/
private theorem nonempty_iso_of_bijective_algebraMap {A : CommAlgCat.{u} k}
    (h : Function.Bijective (algebraMap k A)) :
    Nonempty (A ≅ CommAlgCat.of k (MvPolynomial (Fin 0) k)) :=
  ⟨CommAlgCat.isoMk ((AlgEquiv.ofBijective (Algebra.ofId k A) h).symm.trans
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm)⟩

/-- **Pullback along a free extension of a point** with values in the field is full on the maps out
of the shifts of the unit. -/
theorem exists_chartPull_map_eq (hb : Function.Bijective (algebraMap k (X.p.obj b))) {u : b ⟶ c}
    {N : ℕ} {x : Fin N → X.p.obj c} (hx : IsFreeExtension (X.p.map u) x) {j : ℤ}
    {V : ChartCrystal b}
    (η : (chartPull u).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ⟶ (chartPull u).obj V) :
    ∃ ζ, (chartPull u).map ζ = η := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (chartMap u)))
  have := (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec b))).quasicategory
  have := (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec c))).quasicategory
  obtain ⟨σ⟩ := nonempty_iso_of_bijective_algebraMap hb
  have h : ofScheme b ⋙ chartPull u = pointPullback u ⋙ ofScheme c :=
    (hoPull_hoPull _ _).trans ((congrArg hoPull (deRhamMap_chartMap_chartToScheme u)).trans
      (hoPull_hoPull _ _).symm)
  refine Functor.exists_map_eq_of_comp_iso ((chartPull u).commShiftIso j) (fun η => ?_)
    (Iso.refl _) η
  refine Functor.exists_map_eq_of_comp_iso (eqToIso h) (a := unitObject _) (fun η => ?_)
    (eqToIso (hoPull_obj_unitObject _).symm) η
  exact (InfinityCat.MappingClass.bijective_map_of_isHomotopyEquivalence _
    (isHomotopyEquivalence_underlyingPullback_of_isFreeExtension σ _ x hx _)).2 η

/-- Pullbacks of the shifts of the unit along maps of points are isomorphic. -/
theorem nonempty_chartPull_unitObject_iso (u u' : b ⟶ c) (j : ℤ) :
    Nonempty ((chartPull u).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ≅
      (chartPull u').obj ((unitObject _ : ChartCrystal b)⟦j⟧)) := by
  have h (u : b ⟶ c) : Nonempty ((chartPull u).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ≅
      (unitObject _ : ChartCrystal c)⟦j⟧) := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (chartMap u)))
    exact ⟨((chartPull u).commShiftIso j).app _ ≪≫
      (shiftFunctor _ j).mapIso (eqToIso (hoPull_obj_unitObject _))⟩
  exact ⟨(h u).some ≪≫ (h u').some.symm⟩

variable {w d : X.obj} {g : w ⟶ b} {m : b ⟶ d} {n : w ⟶ d} {ι : Type} [Finite ι] {D : ι → X.obj}
  {p : ∀ i, d ⟶ D i} {s : ∀ i, D i ⟶ b}

/-- **Maps on a union of free extensions** of a point with values in the field, from a shift of the
unit to a crystal pulled back along a map that factors through the point on functions, are zero if
they are zero on one point of each part. -/
theorem eq_zero_of_forall_chartPull_eq_zero (hb : Function.Bijective (algebraMap k (X.p.obj b)))
    (hg : Function.Surjective (X.p.map g).hom)
    (hn : ∀ r, (X.p.map g).hom r = 0 → (X.p.map n).hom r = 0)
    (hp : Function.Bijective fun (r : X.p.obj d) i => (X.p.map (p i)).hom r)
    (hfree : ∀ i, ∃ (N : ℕ) (x : Fin N → X.p.obj (D i)), IsFreeExtension (X.p.map (m ≫ p i)) x)
    {j : ℤ} {V : ChartCrystal w}
    (ξ : (chartPull m).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ⟶ (chartPull n).obj V)
    (hξ : ∀ i, (chartPull (p i ≫ s i)).map ξ = 0) : ξ = 0 := by
  have hk {a : X.obj} (t t' : b ⟶ a) : X.p.map t = X.p.map t' := by
    ext r
    obtain ⟨r, rfl⟩ := hb.2 r
    exact ((X.p.map t).hom.commutes r).trans ((X.p.map t').hom.commutes r).symm
  obtain ⟨n', rfl⟩ := exists_comp_eq_of_surjective hg n hn
  have : (Functor.pi' fun i => chartPull (p i)).IsEquivalence := isEquivalence_pi'_chartMap hp
  refine (Functor.pi' fun i => chartPull (p i)).map_injective (funext fun i => ?_)
  refine Eq.trans ?_ ((chartPull (p i)).map_zero _ _).symm
  obtain ⟨N, x, hx⟩ := hfree i
  obtain ⟨a⟩ := nonempty_chartPull_unitObject_iso (n' ≫ p i) (m ≫ p i) j
  let a' : (chartPull (n' ≫ p i)).obj ((unitObject _ : ChartCrystal b)⟦j⟧) ≅
      (chartPull (p i)).obj ((chartPull m).obj (unitObject _⟦j⟧)) :=
    a ≪≫ eqToIso (Functor.congr_obj (chartPull_chartPull m (p i)).symm _)
  have e : chartPull (g ≫ n') ⋙ chartPull (p i) = chartPull g ⋙ chartPull (n' ≫ p i) := by
    rw [chartPull_chartPull, chartPull_chartPull, Category.assoc]
  let e' : (chartPull (p i)).obj ((chartPull (g ≫ n')).obj V) ≅
      (chartPull (n' ≫ p i)).obj ((chartPull g).obj V) := eqToIso (Functor.congr_obj e V)
  obtain ⟨ζ, hζ⟩ := exists_chartPull_map_eq hb (hk (m ≫ p i) (n' ≫ p i) ▸ hx)
    (a'.hom ≫ (chartPull (p i)).map ξ ≫ e'.hom)
  have h₁ : (chartPull (s i)).map ((chartPull (p i)).map ξ) = 0 :=
    Functor.map_eq_zero_of_iso (eqToIso (chartPull_chartPull (p i) (s i))) (hξ i)
  have h₂ : (chartPull ((n' ≫ p i) ≫ s i)).map ζ = 0 := by
    refine Functor.map_eq_zero_of_iso (eqToIso (chartPull_chartPull (n' ≫ p i) (s i)).symm) ?_
    change (chartPull (s i)).map ((chartPull (n' ≫ p i)).map ζ) = 0
    rw [hζ, Functor.map_comp, Functor.map_comp, h₁, zero_comp, comp_zero]
  obtain ⟨v, ⟨-, hv⟩, -⟩ := X.existsUnique_factor ((n' ≫ p i) ≫ s i) (𝟙 b) (𝟙 _)
    ((Category.comp_id _).trans (hk _ _))
  have h₃ : ζ = 0 := by
    refine Functor.map_eq_zero_of_iso (F := 𝟭 _) (eqToIso ((chartPull_id b).symm.trans
      ((congrArg chartPull hv.symm).trans (chartPull_chartPull _ v).symm))) ?_
    exact (congrArg (chartPull v).map h₂).trans ((chartPull v).map_zero _ _)
  rw [h₃, Functor.map_zero] at hζ
  have h₄ := (zero_of_epi_comp a'.hom hζ.symm :)
  exact zero_of_comp_mono (f := (chartPull (p i)).map ξ) e'.hom h₄

end SatakeTheory.CoarseFunctor.Joint

end
