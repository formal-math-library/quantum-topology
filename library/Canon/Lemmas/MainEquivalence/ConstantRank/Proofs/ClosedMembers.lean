import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Lemmas.MainEquivalence.ConstantRank.FiniteFrom
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ClosedFibres
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages

/-!
# Closed members of a family

Let a functor `e` be finite on the direct images from a family of points of a prestack.  If it is
bijective on the maps from the structure sheaf to the direct images from the closed members of the
family, then it is so on those from the whole family.

## Main results

* `SatakeTheory.IsResolvedLift.pointImages_le_of_closedMembers`: properties of direct images.
* `SatakeTheory.IsResolvedLift.pointImages_le_homBijectiveFrom`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

/-- A map to a shift is zero if all maps from the inverse shift are. -/
theorem hom_to_shift_eq_zero {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X Y : C} {i j : ℤ} (hij : i + j = 0)
    (h : ∀ f : X⟦j⟧ ⟶ Y, f = 0) (f : X ⟶ Y⟦i⟧) : f = 0 := by
  refine (shiftFunctor C j).map_injective ?_
  rw [Functor.map_zero]
  refine (cancel_mono ((shiftFunctorCompIsoId C i j hij).hom.app Y)).1 ?_
  rw [zero_comp]
  exact h _

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The maps between shifts of an algebra with homology in degree zero are a finite module. -/
theorem isFiniteFrom_freeModule
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0) (i : ℤ) :
    IsFiniteFrom (𝟭 _) (freeModule R) ((freeModule R)⟦i⟧) := by
  by_cases hi : i = 0
  · subst hi
    exact ⟨{(shiftFunctorZero _ ℤ).inv.app (freeModule R)}, eq_top_iff.2 fun g _ =>
      AddSubgroup.subset_closure ⟨_, Finset.mem_singleton_self _,
        (shiftFunctorZero _ ℤ).hom.app (freeModule R) ≫ g,
          (Iso.inv_hom_id_app_assoc (shiftFunctorZero _ ℤ) (freeModule R) g).symm⟩⟩
  · refine ⟨∅, eq_top_iff.2 fun g _ => ?_⟩
    rw [hom_to_shift_eq_zero (add_neg_cancel i) (hR (-i) (neg_ne_zero.2 hi)) g]
    exact zero_mem _

/-- Finiteness on a shift of the algebra as a module. -/
theorem IsFiniteFrom.finite_freeModule {C : Type*} [Category* C] [Preadditive C]
    {F : StableHomotopy (isStableCategory_moduleCategory R) ⥤ C} [F.Additive] {Y : C} {i : ℤ}
    (h : IsFiniteFrom F Y ((freeModule R)⟦i⟧)) :
    Module.Finite (zeroHomology R.1)
      ((homFunctor (zeroHomology R.1) F Y).obj ((freeModule R)⟦i⟧)) :=
  h.finite_homFunctor fun f => by
    obtain ⟨g, rfl⟩ := (shiftFunctor _ i).map_surjective f
    obtain ⟨r, rfl⟩ := bijective_smul_id_freeModule.2 g
    exact ⟨r, by rw [Functor.map_smul, CategoryTheory.Functor.map_id]⟩

end MainEquivalence

open MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s) {c : J}

include h in
/-- **Closed members suffice** for a property of direct images, if closed points suffice for the
images of the modules over the algebra of the family. -/
theorem IsResolvedLift.pointImages_le_of_closedMembers
    {P : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))} [P.IsLocalizing.{u}]
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G) [G.CommShift ℤ]
    [G.IsTriangulated] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G]
    (hP : (∀ m : Ideal (zeroHomology (resolvedObj k (D.obj c)).1), m.IsMaximal →
      ∀ V : ModuleCat.{u} (zeroHomology (resolvedObj k (D.obj c)).1),
        (∀ a ∈ m, ∀ v : V, a • v = 0) → P (G.obj ((heart _).obj V))) → P (G.obj (freeModule _)))
    (hc : ∀ m : Ideal (D.obj c), m.IsMaximal → ∃ (a : J) (φ : c ⟶ a),
      Function.Surjective (D.map φ).hom ∧ (∀ b, (D.map φ).hom b = 0 → b ∈ m) ∧
        pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤ P) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm c)) ≤ P := by
  let ρ := resolvedZeroHomologyEquiv (D.obj c)
  have key : P (G.obj (freeModule _)) := hP fun m hm V hV => by
    have : (m.comap ρ.symm).IsMaximal := Ideal.comap_isMaximal_of_equiv ρ.symm
    obtain ⟨a, φ, hφ, hφm, ha⟩ := hc _ this
    obtain ⟨j⟩ := nonempty_ordinaryModules_iso (D.obj c) V
    exact P.prop_of_iso (G.mapIso j) (ha _ (h.pointImages_of_ker φ adj hφ _
      fun b hb v => hV _ (hφm b hb) v))
  intro N hN
  obtain ⟨G', adj', M, ⟨a⟩⟩ := (h.pointImages_iff c).1 hN
  refine P.prop_of_iso (a ≪≫ (adj'.rightAdjointUniq adj).app M).symm ?_
  have : (P.inverseImage G).IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => P.prop_of_isColimit
        (isColimitOfPreserves G p.isColimit) fun j => p.prop_diag_obj j⟩ }
  exact prop_of_freeModule (P.inverseImage G) key M

variable {C : Type*} [Category.{u + 1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C) [e.CommShift ℤ] [e.IsTriangulated]

include h in
/-- **Closed members suffice** for bijectivity on the maps from the structure sheaf. -/
theorem IsResolvedLift.pointImages_le_homBijectiveFrom
    [(e.homBijectiveFrom (hoObj (structureSheaf Y))).IsLocalizing.{u}] [IsNoetherianRing (D.obj c)]
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G) [G.CommShift ℤ]
    [G.IsTriangulated] [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G]
    (hG : ∀ i : ℤ, IsFiniteFrom (G ⋙ e) ((e.obj (hoObj (structureSheaf Y)))⟦i⟧) (freeModule _))
    (hc : ∀ m : Ideal (D.obj c), m.IsMaximal → ∃ (a : J) (φ : c ⟶ a),
      Function.Surjective (D.map φ).hom ∧ (∀ b, (D.map φ).hom b = 0 → b ∈ m) ∧
        pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) ≤
          e.homBijectiveFrom (hoObj (structureSheaf Y))) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm c)) ≤
      e.homBijectiveFrom (hoObj (structureSheaf Y)) := by
  have hR := fun (n : ℤ) (hn : n ≠ 0) => hom_shift_freeModule_eq_zero (D.obj c) hn
  have : IsNoetherianRing (zeroHomology (resolvedObj k (D.obj c)).1) :=
    isNoetherianRing_of_ringEquiv _ (resolvedZeroHomologyEquiv (D.obj c)).symm
  refine h.pointImages_le_of_closedMembers adj (homBijectiveFrom_of_maximalIdeals G e hR
    (fun i => ?_) fun i => ((hG (-i)).shift (neg_add_cancel i)).finite_freeModule) hc
  refine (IsFiniteFrom.of_adjunction adj ?_).finite_freeModule
  rw [show (h.value c).obj (hoObj (structureSheaf Y)) = freeModule (resolvedObj k (D.obj c))
    from congrArg hoObj (pointValue_structureSheaf (h.algebra_app c))]
  exact isFiniteFrom_freeModule hR i

end SatakeTheory
