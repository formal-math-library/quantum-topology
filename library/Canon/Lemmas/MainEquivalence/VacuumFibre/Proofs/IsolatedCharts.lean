import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.GerbeCharts
import Canon.Lemmas.MainEquivalence.Groups.DerivedLevi
import Canon.Lemmas.MainEquivalence.VacuumFibre.NilpotentBundles
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.IsolatedBundles

/-!
# Charts that contain a bundle once

Each bundle of a simply connected group is a point of a smooth chart of the gerbe of square roots in
which no other point is isomorphic to it.

## Main results

* `MainEquivalence.exists_isolated_chart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  DerivedGeometry SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Charts that contain a bundle once**, for simply connected groups. -/
theorem exists_isolated_chart (hG : IsReductive k H)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (C : TwoChartCover X.hom)
    {x : (squareRootGerbe L).obj}
    (hx : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x))) :
    ∃ (a : (squareRootGerbe L).obj) (s : a ⟶ x), IsNoetherianRing ((squareRootGerbe L).p.obj a) ∧
      (∀ y : (squareRootGerbe L).obj, ∃ (d : (squareRootGerbe L).obj) (m : y ⟶ d) (n : a ⟶ d),
        ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {z : (squareRootGerbe L).obj} (f : y ⟶ z) (g : a ⟶ z),
            ∃! t : d ⟶ z, m ≫ t = f ∧ n ≫ t = g) ∧
      ∀ {z : (squareRootGerbe L).obj} (_ : x ⟶ z) (g : a ⟶ z), ∃ h : x ⟶ z, s ≫ h = g := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : LieAlgebra.IsKilling k (PointDerivation k H) :=
    isKilling_of_forall_positiveCoroots hG P fun x hx =>
      (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun l =>
        AddSubgroup.closure_induction (p := fun c _ => c x = 0) hx rfl
          (fun a b _ _ ha hb => by simp [ha, hb]) (fun a _ ha => by simp [ha])
          (hP ▸ AddSubgroup.mem_top l.toAddMonoidHom)
  obtain ⟨ι, _, D, b, F, -, -, -, -, hev, -, -, -, hb, hpos⟩ := P.toBorelTorus.exists_cellDatum hG
  have hD (y : Λ →+ ℤ) : 1 • y ∈ Submodule.span ℤ (Set.range D.P.coroot) := by
    have h : AddSubgroup.closure P.toBorelTorus.positiveCoroots ≤
        (Submodule.span ℤ (Set.range D.P.coroot)).toAddSubgroup := by
      refine (AddSubgroup.closure_le _).2 fun c ⟨α, hα, hc⟩ => ?_
      obtain ⟨i, -, rfl⟩ := hpos.le hα
      rw [← (hb.isCoroot i).unique P.toBorelTorus hc]
      exact Submodule.subset_span ⟨i, AddMonoidHom.ext fun x => (hev x _).symm⟩
    rw [one_smul]
    exact h (hP ▸ AddSubgroup.mem_top y)
  obtain ⟨n, w, c, g, hw, hw', h⟩ := exists_minimal_rootedChart (L := L) hG (C := C)
    (verticalDerivations_le_span_nilpotent D one_ne_zero hD) x hx
  obtain ⟨a, s, ha, ha', hs⟩ := exists_isolated_point (hasAffineDiagonal_squareRootGerbe L) c hw' h
    hx c hw' g hx
  have := ha
  exact ⟨a, s, Algebra.FiniteType.isNoetherianRing k _,
    exists_smooth_coproduct_of_lifting hG L ha', fun {z} f g => hs g f⟩

end MainEquivalence
