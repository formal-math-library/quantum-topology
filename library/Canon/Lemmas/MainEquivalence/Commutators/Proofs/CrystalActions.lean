import Canon.Lemmas.MainEquivalence.Commutators.Proofs.BaseCommutators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CurveAction

/-!
# Crystals on tuples of points act on sheaves

A crystal on tuples of points is a base colour.  It acts on the colours of sheaves on the spread
prestack with the same labels by tensor products.  So its pullback is the trivial sheaf acted on by
a base colour.

## Main results

* `SatakeTheory.MainEquivalence.exists_crystalArrows`: the action.
* `SatakeTheory.MainEquivalence.nonempty_baseAction_crystal`: pullbacks of crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet SatakeTheory.CoarseFunctor LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels wholeObj)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **Crystals on tuples of points act** on sheaves at the same labels by tensor products. -/
theorem exists_crystalArrows {M : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {V N : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj (spreadPrestack X W (Labels.{u} n)))
      ![((underlyingPullback (spreadProj X W (Labels.{u} n))).app _ M).1, V.1] N.1) :
    ∃ (x : ((truncation 2).obj (representationFamily X W)).HomotopyCategory)
      (p : x ⟶ representationObject ((crystalColour X W n).app _ M))
      (q : x ⟶ representationObject ((fromSpreadSheaves X W n).app _ V))
      (a : x ⟶ representationObject ((fromSpreadSheaves X W n).app _ N)),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (positionMap (baseBeside n n) (0 : Fin 2)) p ∧
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (positionMap (baseBeside n n) (1 : Fin 2)) q ∧
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
        (actBase (s := n) id) a := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have : Quasicategory (representationFamily X W) :=
    quasicategory_of_innerFibration (representationFamily.proj X W)
  let A : Fin 2 → ((Δ[0] : SSet.{u + 1}) ⟶
      (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) :=
    ![SSet.const M ≫ underlyingPullback (spreadProj X W (Labels.{u} n)), SSet.const V]
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_const (K := Δ[0]) (b := SSet.const N) (a := A)
    h (Fin.forall_fin_two.2 ⟨by simp [A, SSet.const_comp], SSet.const_comp _ _⟩)
    (SSet.const_comp _ _)
  let Y := baseBeside.{u + 1} n n
  have hY (i : Fin 2) (j j') : (Y.colour i).cluster j j' := by
    match i with
    | 0 => trivial
    | 1 => trivial
  have hs (i : Fin 2) : (Y.colour i).size + 1 = n + 1 := by
    match i with
    | 0 => rfl
    | 1 => rfl
  obtain ⟨w, hw, hw'⟩ := exists_colours (X := X) (W := W) (n := n) (Y := Y) hY
    (fun i => (finCongr (hs i)).trans Equiv.ulift.symm) (V := A) (M := fun _ _ => SSet.const M)
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => nomatch h⟩)
  let z : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key {b} {D : SSet.{u + 1}} (F : D ⟶ (fibre (representationFamily.proj X W)
      (nerveEquiv.symm (oneColour.{u} n b)) : SSet.{u + 1})) (v : D _⦋0⦌) {f}
      (hf : Carries (representationFamily.proj X W) f w (SSet.const v ≫ F)) :
      ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W))
          (w.app _ z).1 ⟶ representationObject (F.app _ v),
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f φ := by
    have e : representationObject ((SSet.const (X := Δ[0]) v ≫ F).app _ z) =
        representationObject (F.app _ v) :=
      congrArg (fun t => representationObject (F.app (op ⦋0⦌) t))
        (InfinityCat.const_app_vertex v z)
    rw [← e]
    exact hf.exists_isStronglyCocartesian z
  have hi (a i : Fin 2) : (positionMap Y a).index i = some (0 : Fin 1) ↔
      i ∈ Set.range fun _ : Fin 1 => a :=
    index_positionMap.trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  obtain ⟨φ₀, h₀⟩ := key (crystalColour X W n) M (hw' (f := positionMap Y (0 : Fin 2))
    (fun (i : Fin 2) h _ => match i, h with
      | 0, _ => rfl)
    (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2)) (hi 0) (fun _ => rfl)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)))
  obtain ⟨φ₁, h₁⟩ := key (fromSpreadSheaves X W n) V (hw (f := positionMap Y (1 : Fin 2))
    (fun (i : Fin 2) h _ => match i, h with
      | 1, _ => rfl)
    (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2)) (hi 1)
    (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)))
  obtain ⟨φ₂, h₂⟩ := key (fromSpreadSheaves X W n) N (hw (f := actBase (s := n) id)
    (fun (i : Fin 2) _ _ => match i with
      | 0 => rfl
      | 1 => rfl) (i₀ := id) strictMono_id (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩)
    hN.isTensorOfSheaves)
  exact ⟨_, φ₀, φ₁, φ₂, h₀, h₁, h₂⟩

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Crystals on tuples of points** are the trivial sheaf acted on by a base colour. -/
theorem nonempty_baseAction_crystal (P : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :
    Nonempty (BaseAction (representationReading X W hm)
      (𝟙_ (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))))
      ((pullbackColourMap hm (spreadProj X W (Labels.{u} n))).obj P)) := by
  have key {Y : Prestack k} (A : ColoursQCoh hm Y) :
      ∃ x, Operators.underlyingColour (C := qcohMonoidal hm Y) x = A := by
    obtain ⟨I, -, hI⟩ := exists_fromColours (qcohMonoidal hm Y)
    obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective (I.obj A)
    exact ⟨x, (congrArg (Operators.underlyingToColours _).obj hx).trans (Functor.congr_obj hI A)⟩
  obtain ⟨M, rfl⟩ := key P
  obtain ⟨V, hV⟩ := key (𝟙_ (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))))
  let N := (underlyingPullback (spreadProj X W (Labels.{u} n))).app _ M
  have e (A) : representationObject ((fromSpreadSheaves X W n).app _ A) =
      ((representationReading X W hm).colour n).obj
        (Operators.underlyingColour (C := qcohMonoidal hm _) A) :=
    (Functor.congr_obj (toColours_comp_sheafColour X W hm n) (HomotopyCategory.mk A)).symm
  have h := exists_crystalArrows (M := M) (V := V) (N := N)
    ((Operators.isTensorOf_pair_iff (C := qcohMonoidal hm _)).2
      ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (eqToIso hV.symm)⟩)
  rw [e V, e N, hV] at h
  obtain ⟨x, p, q, a, hp, hq, ha⟩ := h
  exact ⟨⟨_, x, p, q, a, hp, hq, ha⟩⟩

end SatakeTheory.MainEquivalence
