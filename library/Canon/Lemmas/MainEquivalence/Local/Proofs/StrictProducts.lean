import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ExternalProducts

/-!
# External products with a strict factor

At the trivial chains, a sheaf has no homology in positive degrees at the points over fields if its
factors over separate labels have none.  If moreover one factor has none in degree zero, neither has
the external product: bounds of tensor products over a field add up.

## Main results

* `SatakeTheory.MainEquivalence.homologyVanishes_of_isTensorOf_sum`: bounds of tensor products.
* `SatakeTheory.MainEquivalence.triviallyCoconnective_shift_iff`: shifts.
* `SatakeTheory.MainEquivalence.triviallyCoconnective_shift_transport`: external products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory Simplicial
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack
open LanglandsTheory.CrystalPoint (dgPoint mapPoints)
open SatakeTheory.LocalHecke

namespace SatakeTheory.MainEquivalence

section Tensor

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : IsFieldAlgebra R) {X : Prestack k} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hz : (dgPoints.algebra X).app _ z = algebraVertex R)

include hR hz

/-- **A tensor product of sheaves has no values above the sum of bounds** of its factors, at a point
over a field. -/
theorem homologyVanishes_of_isTensorOf_sum {m : ℕ} {a : Fin m → (QCoh X : SSet.{u + 1}) _⦋0⦌}
    {t : (QCoh X : SSet.{u + 1}) _⦋0⦌} (ht : IsTensorOf (qcohProj X) (fun j => (a j).1) t.1)
    {b : Fin m → ℤ}
    (ha : ∀ j (n : ℤ), b j < n → ∀ i, ((valueTuple X (a j) z).obj i).toDGModule.HomologyVanishes n)
    {n : ℤ} (hn : ∑ j, b j < n) :
    ∀ i, ((valueTuple X t z).obj i).toDGModule.HomologyVanishes n := by
  classical
  have hp : sheafClass t = ∏ j, sheafClass (a j) :=
    toSkeleton_eq_prod_of_isTensorOf (C := ⟨_, qcohProj X, isSymmetricMonoidal_qcoh X⟩) ht
  suffices ∀ (s : Finset (Fin m)) x, sheafClass x = ∏ j ∈ s, sheafClass (a j) → ∀ n : ℤ,
      ∑ j ∈ s, b j < n → ∀ i, ((valueTuple X x z).obj i).toDGModule.HomologyVanishes n from
    this _ t hp n hn
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx n hn
    exact homologyVanishes_of_isTensorOf hR hz (m := 0) (a := Fin.elim0)
      (isTensorOf_iff_sheafClass.2 (hx.trans (by simp))) (fun j => j.elim0) (by simpa using hn)
  | insert j s hj ih =>
    intro x hx n hn
    rw [Finset.prod_insert hj] at hx
    rw [Finset.sum_insert hj] at hn
    obtain ⟨y, hy⟩ := exists_sheafClass_eq (∏ j ∈ s, sheafClass (a j))
    rw [← hy] at hx
    obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := Tori.exists_pairTensor_value hz hx
    have hv {w} {P : SemifreeModule R.1.obj} (hP : (pointValue hz).app _ w = moduleObject R P)
        {d : ℤ} (h : ∀ n : ℤ, d < n → ∀ i,
          ((valueTuple X w z).obj i).toDGModule.HomologyVanishes n)
        (n : ℤ) (hn : d < n) : P.toDGModule.HomologyVanishes n := by
      have := h n hn
      rw [valueTuple_eq_pointValue hz, hP, moduleOf_moduleObject] at this
      exact this 0
    rw [valueTuple_eq_pointValue hz]
    refine fun _ => homologyVanishes_moduleOf_of_iso e.symm ?_
    rw [moduleOf_moduleObject]
    exact homologyVanishes_pairTensor hR (hv hM (ha j)) (hv hN (ih y hy)) hn

end Tensor

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {Y Z : FactorisationOperad.{u + 1}}
  {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Y)}

/-- The first shift has no homology in positive degrees at the trivial chains when the sheaf has
none from degree zero on. -/
theorem triviallyCoconnective_shift_iff {r : Fin Y.index.card} :
    triviallyCoconnective hL hH Y r (A⟦(1 : ℤ)⟧) ↔
      ∀ w : CrystalPoint (ofFunctor (colourTuples X (Y.colour r))), IsField w.alg →
        ∀ n : ℤ, -1 < n → ∀ i, ((valueTuple _ ((trivialCrystalHo hL hH Y r).obj A).as.as
          (dgPoint w)).obj i).toDGModule.HomologyVanishes n := by
  have hC := isStableCategory_qcoh (ofFunctor (colourTuples X (Y.colour r))).deRham
  let := suspensionHasShift hC
  obtain ⟨j⟩ := (isExactFunctor_trivialCrystalHo hL hH Y r).nonempty_shiftIso A
  have key (w : CrystalPoint (ofFunctor (colourTuples X (Y.colour r)))) (n : ℤ) :=
    (forall_homologyVanishes_iff_of_hoObj_iso j (dgPoint w) n).trans
      (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso hC)
        ((trivialCrystalHo hL hH Y r).obj A) (dgPoint w) 1 n)
  refine ⟨fun h w hw n hn => ?_, fun h w hw n hn => (key w n).2 (h w hw _ (by lia))⟩
  have := (key w (n + 1)).1 (h w hw _ (by lia))
  rwa [add_sub_cancel_right] at this

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

/-- **External products with a strict factor**: if the factors have no homology in positive degrees
at the trivial chains, and one of them has none in degree zero, neither has the product. -/
theorem triviallyCoconnective_shift_transport {f : Y ⟶ Z} {c : Fin Z.index.card}
    (ho : JoinsApart (toOutputIdentity c f)) (hA𝒬 : IsHalfTwisted A.as.as.1)
    (hA : ∀ r, InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some c →
      triviallyCoconnective hL hH Y r A) {r₀ : Fin Y.index.card}
    (h₀ : InfinityCat.positionMap FactorisationOperad.toFinPtd f r₀ = some c)
    (hA₀ : triviallyCoconnective hL hH Y r₀ (A⟦(1 : ℤ)⟧)) :
    triviallyCoconnective hL hH Z c (((sheafTransport hq f).obj A)⟦(1 : ℤ)⟧) := by
  classical
  refine triviallyCoconnective_shift_iff.2 fun w hw n hn => ?_
  obtain ⟨m, i, h, -, hK⟩ := exists_isTensorOf_transport hL hH f c hq ho
  obtain ⟨K, hK, η, -⟩ := hK A.as.as hA𝒬
  let w' := (mapPoints (trivialFibre hL hH ⟨Y, Z, f, c⟩)).obj w
  have h₁ := forall_homologyVanishes_trivialFibre_iff (hL := hL) (hH := hH) (toOutputIdentity c f)
    ((colourCrystalHo hL hH Z c).obj ((sheafTransport hq f).obj A)).as.as w n
  have h₂ := forall_homologyVanishes_iff_of_hoObj_iso η (dgPoint w') n
  let _ : Field w.alg := hw.toField
  let b (j : Fin m) : ℤ := if i j = r₀ then -1 else 0
  have hb : ∑ j, b j < n := by
    obtain ⟨j₀, hj₀⟩ := (h r₀).1 h₀
    refine lt_of_le_of_lt ?_ hn
    refine (Finset.sum_le_sum (g := fun j => if j = j₀ then (-1 : ℤ) else 0) fun j _ => ?_).trans
      (by simp)
    by_cases hj : j = j₀
    · simp [b, hj, hj₀]
    · simp only [b, hj, if_false]
      split_ifs <;> lia
  have h₃ := homologyVanishes_of_isTensorOf_sum (isFieldAlgebra_resolvedAlgebra w.alg)
    (CrystalPoint.algebra_dgPoint w') hK (b := b) (fun j n hn => by
      have hj := (h (i j)).2 ⟨j, rfl⟩
      have e := forall_homologyVanishes_trivialFibre_iff (hL := hL) (hH := hH) (toInputIdentity hj)
        ((colourCrystal hL hH Y (i j)).app _ A.as.as) w n
      let v := (mapPoints (ofFunctorMap (restrictTuples X (toInputIdentity hj)))).obj w
      refine e.2 ?_
      by_cases hr : i j = r₀
      · subst hr
        exact triviallyCoconnective_shift_iff.1 hA₀ v hw n (by simpa [b] using hn)
      · exact hA (i j) hj v hw n (by simpa [b, hr] using hn)) hb
  exact h₁.1 (h₂.1 h₃)

end SatakeTheory.MainEquivalence

end
