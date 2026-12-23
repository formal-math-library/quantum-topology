import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.PointedMorita.HyperplaneLabels
import Canon.Lemmas.PointedMorita.Stratification

/-!
# Boxes with the same labels

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  Two boxes have the same labels if in
every direction their sides start between the same hyperplanes and end between the same hyperplanes.
Such boxes meet the same flats, so constructible factorization algebras do not distinguish them.

## Main definitions

* `FactorizationHomology.RnBox.SameLabels`: boxes with the same labels.
* `FactorizationHomology.InvertsSameLabels`: maps that invert the inclusions of such boxes.

## Main results

* `FactorizationHomology.Stratification.MeetSameFlats.of_sameLabels`
* `FactorizationHomology.InvertsSameLabels.of_forget`: pointings do not matter.
-/

universe u

open CategoryTheory Opposite SSet Simplicial TopologicalSpace InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- Two boxes *have the same labels* if in every direction their sides start between the same
hyperplanes, and end between the same hyperplanes. -/
def RnBox.SameLabels (s : ∀ d, Fin (K d).len → ℝ) (b c : RnBox n) : Prop :=
  ∀ d, startLabel (s d) (b.lo d) = startLabel (s d) (c.lo d) ∧
    stopLabel (s d) (b.hi d) = stopLabel (s d) (c.hi d)

theorem RnBox.isOpenBox (b : RnBox n) : IsOpenBox b.openSet.{u} :=
  ⟨b.lo, b.hi, b.lo_lt_hi, Set.ext fun _ => RnBox.mem_set.trans Set.mem_univ_pi.symm⟩

/-- An open box is the set of points of a box. -/
theorem IsOpenBox.exists_eq {U : Opens (ULift.{u} (Fin n → ℝ))} (hU : IsOpenBox U) :
    ∃ a : RnBox n, U = a.openSet := by
  obtain ⟨lo, hi, h, hU⟩ := hU
  refine ⟨RnBox.ofEnds lo hi h, Opens.ext (hU.trans (Set.ext fun x => ?_))⟩
  rw [SetLike.mem_coe, RnBox.mem_openSet, RnBox.mem_set, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  exact Set.mem_univ_pi

/-- A box has a point with given coordinates in some directions if and only if these lie in the
sides of the box. -/
theorem RnBox.exists_mem_openSet_iff {b : RnBox n} {T : Set (Fin n)} {x : ULift.{u} (Fin n → ℝ)} :
    (∃ y ∈ b.openSet, ∀ d ∈ T, y.down d = x.down d) ↔
      ∀ d ∈ T, b.lo d < x.down d ∧ x.down d < b.hi d := by
  classical
  refine ⟨fun ⟨y, hy, h⟩ d hd => h d hd ▸ RnBox.mem_set.1 hy d, fun h => ?_⟩
  refine ⟨⟨fun d => if d ∈ T then x.down d else b.center d⟩, RnBox.mem_set.2 fun d => ?_,
    fun d hd => if_pos hd⟩
  by_cases hd : d ∈ T
  · simpa only [if_pos hd] using h d hd
  · simpa only [if_neg hd] using RnBox.mem_set.1 b.center_mem d

/-- **Boxes with the same labels meet the same flats.** -/
theorem Stratification.MeetSameFlats.of_sameLabels {m : ℕ} {X : Stratification n m}
    {𝒯 : Set (Set (Fin n))} {b c : RnBox n}
    (h : b.SameLabels (K := fun d => X.index (Fin.castAdd m d.castSucc)) X.cut c) :
    X.MeetSameFlats 𝒯 (b.openSet : Set (ULift.{u} (Fin n → ℝ))) c.openSet := by
  refine fun T _ x hx => RnBox.exists_mem_openSet_iff.trans
    (Iff.trans (forall₂_congr fun d hd => ?_) RnBox.exists_mem_openSet_iff.symm)
  obtain ⟨i, hi⟩ := hx d hd
  have hs := (X.strictMono_cut d).monotone
  have key (a : RnBox n) : a.lo d < X.cut d i ∧ X.cut d i < a.hi d ↔
      ¬i.val < startLabel (X.cut d) (a.lo d) ∧ i.val < stopLabel (X.cut d) (a.hi d) :=
    and_congr (not_le.symm.trans (not_congr (le_iff_lt_startLabel hs _ i)))
      (lt_iff_lt_stopLabel hs _ i)
  rw [← hi, key, key, (h d).1, (h d).2]

/-- A map out of the families of open subsets of `ℝⁿ` *inverts the inclusions of boxes with the same
labels*. -/
def InvertsSameLabels (s : ∀ d, Fin (K d).len → ℝ) {V : SSet.{u}}
    (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V) : Prop :=
  ∀ ⦃b c : RnBox n⦄ (h : b.openSet ≤ c.openSet), b.SameLabels s c → IsInvertibleEdge
    (Edge.mk' (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)))))

namespace InvertsSameLabels

variable {s : ∀ d, Fin (K d).len → ℝ} {V V' : SSet.{u}}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V}

theorem comp (hF : InvertsSameLabels s F) (G : V ⟶ V') : InvertsSameLabels s (F ≫ G) :=
  fun _ _ h hbc => isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map G) rfl ((hF h hbc).map G)

/-- A map to pointed objects inverts these inclusions if it does so without the pointings. -/
theorem of_forget {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
    (h : IsPointedObjects q q' U) (hq : IsSymmetricMonoidal q)
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V'} (hF : InvertsSameLabels s (F ≫ U)) :
    InvertsSameLabels s F := fun _ _ hle hbc => by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.isCoCartesianFibration.1
  have := h.1.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q
  have := quasicategory_of_innerFibration q'
  exact (isInvertibleEdge_iff_edge _).2
    (h.isInvertibleEdge_of_app hq ((isInvertibleEdge_iff_edge _).1 (hF hle hbc)))

end InvertsSameLabels

end FactorizationHomology
