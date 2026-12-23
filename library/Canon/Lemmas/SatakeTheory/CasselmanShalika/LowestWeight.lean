import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Cohomology
import Canon.Lemmas.LanglandsSatake.Pinning.LowestClassChart
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.OrbitCostalk

/-!
# Coefficients off the closure of an orbit and at its lowest point

Restrict the intersection cohomology module of the orbit of `t^ν` to the lattices of the loops
`t^(-l - κ) n t^l` and twist it by the exponential of a function.  The cohomology vanishes if
`t^(-κ)` is not in the closure of the orbit.  If `t^(-κ)` is the lowest point of the orbit, it is
the only lattice of these in the closure, and the cohomology is a line.

## Main results

* `SatakeTheory.isZero_coefficient_of_notMem`: off the closure.
* `SatakeTheory.nonempty_coefficient_iso_holUnit`: at the lowest point.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite
  PositiveGradedBialgebra
open SatakeTheory.OneLabel (HasLevel loopPointOver hasLevel_iff_isBounded)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N m : ℕ} {l κ ν : X →+ ℤ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}

/-- The lattices of the moved arcs, as a map of varieties. -/
private abbrev arcMap (hx : HasLevel ρ N (P.movedArc l κ u)) :
    algebraVariety (affineAlgebra k m) ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (loopPointOver hx)

include hH in
/-- The lattices of moved arcs in a Schubert variety come from the closure of the orbit. -/
private theorem exists_loopClosedPoint_eq (hx : HasLevel ρ N (P.movedArc l κ u))
    (hne : (ρ.schubertPoints P N ν).Nonempty) (y : point ⟶ algebraVariety (affineAlgebra k m))
    (hy : pointImage (y ≫ arcMap hx) ∈ ρ.schubertVariety P N ν) :
    ∃ g, ρ.IsBounded N g ∧ pointImage (y ≫ arcMap hx) = ρ.loopClosedPoint N g ∧
      loopQuotientPoint k H (.of k k) g ∈ P.semiInfiniteOrbit (-κ) ∩ closure (P.arcOrbit ν) := by
  obtain ⟨v, rfl⟩ := exists_algebraPoint_eq y
  have hg := hasLevel_iff_isBounded.1 (hx.map v.hom)
  have h1 := pointImage_algebraPoint_comp hx v
  refine ⟨_, hg, h1, ?_, ?_⟩
  · rw [BorelTorus.pointsMap_movedArc v l κ u]
    exact BorelTorus.loopQuotientPoint_movedArc_mem P l κ _
  · obtain ⟨g', ⟨hg', hg'ν⟩, he⟩ := (ρ.schubertVariety_inter_closedPoints hH P hne).subset
      ⟨h1 ▸ hy, closedPoint_mem_closedPoints (ρ.loopPoint N _)⟩
    exact ((ρ.loopClosedPoint_eq_iff_class hH P hg hg').1 he.symm).symm ▸ hg'ν

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q)
  (hu : IsUniversalArc P.radicalGrading l u) (hl : P.IsDominant l)
  (hx : HasLevel ρ N (P.movedArc l κ u))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hM : IsHolonomicDModule M)

include hH in
/-- **The coefficient off the closure of the orbit** is zero. -/
theorem isZero_coefficient_of_notMem (hν : P.IsDominant ν)
    (hκ : P.grassmannianPoint (-κ) ∉ closure (P.arcOrbit ν))
    (hIC : ρ.IsIntersectionCohomology P N ν M) (F : affineAlgebra k m) :
    IsZero ((coefficient E F hx).obj (moduleComplex (ambientVariety ρ N) hM)) := by
  have ht {Y : SmoothVariety k} (G : Γ(Y.obj.left, ⊤)) {K : Hol.{w} Y} (hK : IsZero K) :
      IsZero ((E.twist Y G).obj K) := (E.twist Y G).map_isZero hK
  refine (Q.holPush (toPoint _)).map_isZero (ht (algebraFunction F)
    (isZero_of_isZero_pull Q fun y => ?_))
  obtain ⟨c⟩ := Q.nonempty_holPullComp y (arcMap hx)
  refine (isZero_holPull_of_notMem_schubertVariety Q hM hIC (y ≫ arcMap hx) fun hy =>
    hκ ?_).of_iso (c.app _)
  obtain ⟨g, -, -, hg⟩ :=
    exists_loopClosedPoint_eq hH hx ((ρ.schubertPoints_nonempty_iff P).2 hIC.1) y hy
  exact (P.semiInfiniteOrbit_inter_closure_arcOrbit hH (-κ) hν).1.1 ⟨_, hg⟩

include hH hu hl in
/-- **The coefficient at the lowest point of the orbit** is a line. -/
theorem nonempty_coefficient_iso_holUnit (hκ : P.IsDominant κ) (hν : P.IsDominant ν)
    (h : P.grassmannianPoint (-κ) ∈ P.arcOrbit ν) (hIC : ρ.IsIntersectionCohomology P N ν M)
    (F : affineAlgebra k m) :
    Nonempty ((coefficient E F hx).obj (moduleComplex (ambientVariety ρ N) hM) ≅
      (holUnit : Hol.{w} (point (k := k)))⟦-(κ P.twoRho)⟧) := by
  have := hH.1
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hIC.1
  obtain ⟨hρ, hlow⟩ := lowest_translation hH P hν (y := -κ) (by rwa [neg_neg]) h
  replace hlow (z) (hz : z ∈ P.semiInfiniteOrbit (-κ) ∩ closure (P.arcOrbit ν)) :=
    hlow (-κ) (by simp [BorelTorus.DominanceLE]) z hz.1 hz.2
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let A := algebraVariety (affineAlgebra k m)
  -- the lowest point is in the family
  have hone : loopQuotientPoint k H (.of k k) (P.movedArc (R := .of k k) l κ 1) =
      P.grassmannianPoint (-κ) := by
    have ht (m : X →+ ℤ) : pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k k))
      (P.loopPoint m) = P.loopPoint m := rfl
    refine congrArg (loopQuotientPoint k H (.of k k)) ?_
    rw [BorelTorus.movedArc, BorelTorus.arcLoop, map_one, map_one, one_mul]
    refine (congrArg₂ (fun x y => x⁻¹ * y) (ht (l + κ)) (ht l)).trans ?_
    rw [inv_mul_eq_iff_eq_mul, ← BorelTorus.loopPoint_add, add_neg_cancel_right]
  obtain ⟨g₀, hg₀, hc₀⟩ := ρ.exists_isBounded_of_mem_closure hH P hne (subset_closure h)
  obtain ⟨y₀, hy₀⟩ := exists_pointImage_eq_of_isFar hH hl hu hx (ν := ν)
    (fun z hz => ⟨1, hone.trans (hlow z hz).symm⟩) hg₀
    (by rw [hc₀, ← hone]; exact BorelTorus.loopQuotientPoint_movedArc_mem P l κ 1)
    (hc₀ ▸ subset_closure h)
  have himm := isImmersion_loopPointOver_movedArc hH hl hu hx
  let K := (Q.holPull (arcMap hx)).obj (moduleComplex (ambientVariety ρ N) hM)
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_support Q I y₀ K fun y hy => by
    obtain ⟨c⟩ := Q.nonempty_holPullComp y (arcMap hx)
    refine (isZero_holPull_of_notMem_schubertVariety Q hM hIC (y ≫ arcMap hx) fun hy' =>
      hy ?_).of_iso (c.app _)
    obtain ⟨g, hg, hyg, hgκ⟩ := exists_loopClosedPoint_eq hH hx hne y hy'
    exact ⟨default, (loopPointOver hx).left.isEmbedding.injective (hy₀.trans
      (((ρ.loopClosedPoint_eq_iff_class hH P hg₀ hg).2
        (hc₀.trans (hlow _ hgκ).symm)).trans hyg.symm))⟩
  have hx₀ : pointImage (y₀ ≫ arcMap hx) ∈ ρ.schubertCell P N ν := by
    rw [hy₀]
    exact ((ρ.schubertCell_inter_closedPoints hH P hν).superset
      ⟨g₀, ⟨hg₀, show loopQuotientPoint k H (.of k k) g₀ ∈ P.arcOrbit ν from hc₀ ▸ h⟩, rfl⟩).1
  obtain ⟨a⟩ := nonempty_holPull_iso_of_mem_schubertCell Q hM hIC hH hν (y₀ ≫ arcMap hx) hx₀
  obtain ⟨c⟩ := Q.nonempty_holPullComp y₀ (arcMap hx)
  obtain ⟨p⟩ := E.push y₀ (algebraFunction F)
  obtain ⟨t⟩ := E.constant point (pullFunction y₀ (algebraFunction F))
  obtain ⟨q⟩ := I.operations.nonempty_pushComp_eq y₀ (toPoint A) (h := 𝟙 _)
    ((LanglandsSatake.eq_toPoint _).trans (LanglandsSatake.eq_toPoint _).symm)
  obtain ⟨i⟩ := I.operations.push_id (point (k := k))
  have hpt : toPoint (point (k := k)) = 𝟙 _ := (LanglandsSatake.eq_toPoint _).symm
  have ht : pullFunction (toPoint (point (k := k))) (pullFunction y₀ (algebraFunction F)) =
      pullFunction y₀ (algebraFunction F) := by
    rw [hpt]
    rfl
  rw [ht] at t
  have hκν : -(κ P.twoRho) = -(ν P.twoRho) := hρ
  rw [hκν]
  exact ⟨(E.twist A _ ⋙ Q.holPush (toPoint A)).mapIso e.symm ≪≫
    (Q.holPush (toPoint A)).mapIso (p.symm.app _) ≪≫ q.app _ ≪≫ i.app _ ≪≫ t.app _ ≪≫
      c.app _ ≪≫ a⟩

end SatakeTheory

end
