import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointSigns
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.StrataMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.Diagonals
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PureCrystals

/-!
# Joins of values are perverse

The restrictions of joins of values of a functor of one label to the Beilinson–Drinfeld
Grassmannians are perverse up to shift as soon as this holds where the labels are disjoint, for
joins of one value at each label, and they are pure along the diagonals.

## Main results

* `SatakeTheory.exists_isShift_isPerverse_iff`
* `SatakeTheory.LocalHecke.subsingleton_hom_of_isValueJoin`
* `SatakeTheory.LocalHecke.isShiftedPerverse_of_isValueJoin`
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Two labels can be identified. -/
theorem exists_surjective_identify {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ q : Fin (n + 2) → Fin (n + 1), Function.Surjective q ∧ q i = q j ∧
      ∀ a b, q a = q b → a = b ∨ a = i ∧ b = j ∨ a = j ∧ b = i := by
  let e := finSuccAboveEquiv j
  let q : Fin (n + 2) → Fin (n + 1) := fun a => if h : a = j then e.symm ⟨i, hij⟩ else e.symm ⟨a, h⟩
  have hq (a : {a // a ≠ j}) : q a = e.symm a := dif_neg a.2
  have hj : q j = e.symm ⟨i, hij⟩ := dif_pos rfl
  refine ⟨q, fun b => ⟨e b, by simp [hq]⟩, (hq ⟨i, hij⟩).trans hj.symm, fun a b h => ?_⟩
  by_cases ha : a = j <;> by_cases hb : b = j
  · exact .inl (ha.trans hb.symm)
  · rw [ha, hj, hq ⟨b, hb⟩] at h
    exact .inr (.inr ⟨ha, (congrArg Subtype.val (e.symm.injective h)).symm⟩)
  · rw [hb, hj, hq ⟨a, ha⟩] at h
    exact .inr (.inl ⟨congrArg Subtype.val (e.symm.injective h), hb⟩)
  · rw [hq ⟨a, ha⟩, hq ⟨b, hb⟩] at h
    exact .inl (congrArg Subtype.val (e.symm.injective h))

/-- A morphism that reaches the points of a locus up to isomorphism covers it. -/
theorem coversLocus_of_iso {k : Type u} [CommRing k] {E P : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S : Set P.obj} (h : ∀ b, Φ.obj b ∈ S)
    (h' : ∀ a ∈ S, ∃ b, Nonempty (a ≅ Φ.obj b)) : CoversLocus Φ S where
  mem b _ := h b
  exists_smooth a ha _ p := by
    obtain ⟨b, ⟨i⟩⟩ := h' a ha
    have hi := congrArg (fun f => f.hom.toRingHom) (P.p.mapIso i).hom_inv_id
    refine ⟨b, i.hom, .of_bijective (ConcreteCategory.bijective_of_isIso (P.p.mapIso i).hom),
      PrimeSpectrum.comap (P.p.mapIso i).inv.hom.toRingHom p, ?_⟩
    exact congrArg (PrimeSpectrum.comap · p) hi

/-- **Shifts of perverse crystals** are the crystals with a bound at charts that have no maps to
crystals with the next bound. -/
theorem exists_isShift_isPerverse_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P : ClassicalPrestack k} {s : ℤ} {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} :
    (∃ N, IsShift _ (-s) M N ∧ IsPerverse P N) ↔ HasChartBound P s M ∧
      ∀ K, HasChartBound P (s - 1) K → Subsingleton (hoObj M ⟶ hoObj K) := by
  have hst := isStableCategory_qcoh P.deRham
  have hex (n : ℤ) (x : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) : ∃ y, IsShift _ n x y :=
    (DerivedFoundations.exists_isShift hst n x).imp fun y hy => (hy y).2 ⟨Iso.refl _⟩
  refine ⟨fun ⟨N, hN, hNP, hNQ⟩ => ⟨?_, fun K hK => ?_⟩, fun ⟨hM, h⟩ => ?_⟩
  · simpa using ((mem_perverseCoconnective_iff_hasChartBound P N).1 hNQ).of_isShift (hN.neg hst)
  · obtain ⟨K', hK'⟩ := hex (-s) K
    obtain ⟨L, T, hT, ⟨e⟩⟩ := hex 1 K'
    refine subsingleton_hom_of_isShift hst (hN.neg hst) (hK'.neg hst) (hNP T ?_ K' hT)
    exact (mem_perverseCoconnective_iff_hasChartBound P T).2
      (((hK.of_isShift hK').of_isShift (n := 1) ⟨T, hT, ⟨Iso.refl _⟩⟩).mono (by omega))
  · obtain ⟨N, hN⟩ := hex (-s) M
    refine ⟨N, hN, fun K hK K' hK' => ?_, (mem_perverseCoconnective_iff_hasChartBound P N).2
      (by simpa using hM.of_isShift hN)⟩
    obtain ⟨L, hL⟩ := hex s K'
    have hK₁ : IsShift (QCoh P.deRham : SSet.{u + 1}) (-1) K K' := ⟨K, hK', ⟨Iso.refl _⟩⟩
    have := ((mem_perverseCoconnective_iff_hasChartBound P K).1 hK).of_isShift hK₁
    exact subsingleton_hom_of_isShift hst hN (hL.neg hst)
      (h L ((this.of_isShift hL).mono (by omega)))

namespace LocalHecke

/-- A crystal on the Beilinson–Drinfeld Grassmannian is *pure along the diagonals* if it is pure,
with the second shift, along the negated crystals on the diagonal of any two labels. -/
def IsDiagonallyPure (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)
    (J : HoCrystals (grassmannianGerbe k H X n)) : Prop :=
  ∀ ⦃i j : (FactorisationColour.whole.{u + 1} n true).Label⦄, i ≠ j →
    IsPure (negatedCrystalsOff ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n))
        {A | (grassmannianLabels k H X n).IsDisjoint i j A})
      (fun G G' => IsShift (QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) 2 G.as.as
        G'.as.as) J

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C (twistedIndex k H X)}
  (h : ∀ {l : ℕ} (W : Fin (l + 1) → C),
    ∃ (o : Equiv.Perm (Fin (l + 1))) (N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
      (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l))),
      F.IsValueJoin W (joinSteps l o) (HomotopyCategory.mk N) ∧
        ∀ K, HasChartBound (disjointGrassmannian k H X l) l K →
          Subsingleton (hoObj ((ClassicalPrestack.dmodPullback
            (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N.1 hN)) ⟶ hoObj K))

include hL hH hA h

/-- The maps out of joins of values are seen on crystals supported on a diagonal. -/
theorem subsingleton_hom_of_isDisjoint {n p : ℕ} {V : Fin p → C}
    {f : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hS : ∀ i j, i ≠ j → ∀ K, HasChartBound (grassmannianGerbe k H X n) n K →
      K ∈ Kashiwara.zeroCrystals _ {A | (grassmannianLabels k H X n).IsDisjoint i j A} →
        Subsingleton (hoObj (grassmannianRestriction M.1 hM) ⟶ hoObj K))
    {K : (QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : HasChartBound (grassmannianGerbe k H X n) n K) :
    Subsingleton (hoObj (grassmannianRestriction M.1 hM) ⟶ hoObj K) := by
  let x := grassmannianLabels k H X n
  refine subsingleton_hom_of_strata
    (κ := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}) (fun p => x.cutOut p.1.1 p.1.2)
    (fun p _ t => x.isAffineMorphism_isDisjoint p.1.1 p.1.2 t) (L := x.locus ⊥ ⊥)
    (fun φ => PointLabels.locus_of_hom φ) (fun a ha => ⟨fun i j hij => hij ▸ rfl,
      fun i j hij => ha ⟨(i, j), hij⟩⟩) (fun N hN => ?_) (fun p N hN hNO => hS _ _ p.2 N hN ?_) hK
  · have hP := hasTuples_automorphicFamily hH hA
    obtain ⟨y, ζ, hζ⟩ := hP.hasImages (separateLabels n) (HomotopyCategory.mk M) hJ.obj_eq
    obtain ⟨W, hW⟩ := hJ.exists_separate hP hζ
    obtain ⟨o, T, hT, hTW, hT'⟩ := h W
    obtain ⟨ζ', hζ'⟩ := hW hTW
    obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
      ((sheafClass_disjointGrassmannian_eq hL hH hA hζ hζ' hM hT).trans
        (pullbackClass_sheafClass _ _)))
    exact @Equiv.subsingleton _ _ (i.homCongr (Iso.refl (hoObj N))) (hT' N hN)
  · exact Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n => hNO y hy n

variable (hneg : ∀ {n : ℕ} (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))),
      negatedCrystals ((grassmannianGerbe k H X n).hoCentre (grassmannianSign k H X n))
        (hoObj (grassmannianRestriction M.1 hM)))

include hneg

variable (hpure : ∀ {n p : ℕ} {V : Fin p → C}
  {f : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
  {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
  (_ : F.IsValueJoin V f (HomotopyCategory.mk M))
  (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))),
    IsDiagonallyPure k H X n (hoObj (grassmannianRestriction M.1 hM)))

include hpure

/-- **Joins of values have no maps to crystals with a lower bound at charts** if this holds where
the labels are disjoint and their restrictions are pure along the diagonals. -/
theorem subsingleton_hom_of_isValueJoin
    {n p : ℕ} {V : Fin p → C} {f : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    {K : (QCoh (grassmannianGerbe k H X n).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : HasChartBound (grassmannianGerbe k H X n) n K) :
    Subsingleton (hoObj (grassmannianRestriction M.1 hM) ⟶ hoObj K) := by
  induction n generalizing p M with
  | zero =>
    exact subsingleton_hom_of_isDisjoint hL hH hA h hJ hM
      (fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij) hK
  | succ n ih =>
    refine subsingleton_hom_of_isDisjoint hL hH hA h hJ hM (fun i j hij K hK hKO => ?_) hK
    obtain ⟨q, hq, hqij, hqe⟩ := exists_surjective_identify hij
    let x := grassmannianLabels k H X (n + 1)
    have hlocus : x.locus (Setoid.ker q) ⊤ = {A | x.point i A = x.point j A} := by
      refine Set.ext fun A => ⟨fun hA => hA.1 i j hqij, fun hA => ⟨fun a b hab => ?_,
        fun _ _ e => absurd trivial e⟩⟩
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hqe a b hab
      exacts [rfl, hA, hA.symm]
    have hD : CoversLocus (diagonalMap hL hH hq) {A | x.point i A = x.point j A} :=
      hlocus ▸ coversLocus_of_iso (diagonalMap_mem_locus hL hH hq)
        fun _ => exists_iso_diagonalMap hL hH hq
    refine hD.subsingleton_hom_of_isPure (x.cutOut i j)
      (fun a b _ => bijective_map_diagonalMap hL hH hq a b) ?_ (hneg M hM) (hpure hJ hM hij)
      (fun N hN => ?_) hK hKO
    · exact (map_mul (grassmannianGerbe k H X (n + 1)).hoCentre _ _).symm.trans
        ((congrArg _ (grassmannianSign_mul_self (n + 1))).trans (map_one _))
    · have hP := hasTuples_automorphicFamily hH hA
      obtain ⟨z, θ, hθ⟩ := hP.hasImages (identifyLabels q hq) (HomotopyCategory.mk M) hJ.obj_eq
      obtain ⟨T, rfl⟩ := HomotopyCategory.mk_surjective z
      have hT : T.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)) :=
        ComposableArrows.ext₀ (IsHomLift.codomain_eq (twistedIndex k H X) (identifyLabels q hq) θ)
      have hT' : F.IsValueJoin V (f ≫ identifyLabels q hq) (HomotopyCategory.mk T) := by
        obtain ⟨U, a, hU, ha⟩ := hJ
        exact ⟨U, a ≫ θ, hU, isStronglyCocartesian_comp ha hθ rfl⟩
      obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
        (pullbackClass_diagonalMap hL hH hq hA hθ hM hT))
      exact @Equiv.subsingleton _ _ (i.homCongr (Iso.refl (hoObj N)))
        (ih hT' hT (hN.mono (by push_cast; omega)))

omit h

/-- **Joins of values are perverse on the Grassmannians** if this holds where the labels are
disjoint and their restrictions are pure along the diagonals. -/
theorem isShiftedPerverse_of_isValueJoin (h : ∀ {l : ℕ} (W : Fin (l + 1) → C),
      ∃ (o : Equiv.Perm (Fin (l + 1))) (N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
        (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l))),
        F.IsValueJoin W (joinSteps l o) (HomotopyCategory.mk N) ∧
          ∃ T, IsShift _ (perverseShift l) ((ClassicalPrestack.dmodPullback
            (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N.1 hN)) T ∧
              IsPerverse (disjointGrassmannian k H X l) T)
    {n p : ℕ} {V : Fin p → C} {f : steps p ⟶ FactorisationOperad.single (heckeColour.{u} n)}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))) :
    IsShiftedPerverse M.1 hM := by
  refine exists_isShift_isPerverse_iff.2 ⟨hasChartBound_of_isValueJoin hL hH hA (fun W => ?_) hJ hM,
    fun K hK => subsingleton_hom_of_isValueJoin hL hH hA (fun W => ?_) hneg hpure hJ hM
      (by simpa using hK)⟩ <;>
    obtain ⟨o, N, hN, hW, hT⟩ := h W
  · exact ⟨o, N, hN, hW, (exists_isShift_isPerverse_iff.1 hT).1⟩
  · exact ⟨o, N, hN, hW, fun K hK => (exists_isShift_isPerverse_iff.1 hT).2 K (by simpa using hK)⟩

end LocalHecke

end SatakeTheory

end
