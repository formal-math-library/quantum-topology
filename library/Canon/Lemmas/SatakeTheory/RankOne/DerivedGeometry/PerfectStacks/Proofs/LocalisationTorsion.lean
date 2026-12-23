import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.ChartLocality

/-!
# Torsion of the values of sheaves that vanish on a localisation

A quasi-coherent sheaf that is acyclic at every dg point over a localisation at `f` of the
algebra of a dg point `c` has homology at `c` killed by powers of `f`.  Acyclicity passes along
edges, so it is enough that those points receive an edge from a point where the sheaf is acyclic.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_pow_smul_eq_zero_of_edges`: torsion.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry
open _root_.DerivedGeometry.Prestack CommDGAlgCat

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- Acyclicity of a sheaf passes along every edge of dg points. -/
theorem homologyVanishes_of_edge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {z w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge z w)
    (h : ∀ n a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n) (n : ℤ) :
    ∀ a, ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, S, φ, hφ⟩ := exists_eq_algebraEdge ((dgPoints.algebra Y).app _ e.edge)
  have hR : (dgPoints.algebra Y).app _ z = algebraVertex R := by
    have h' := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 1 e.edge
    rwa [e.src_eq, hφ, (algebraEdge φ).src_eq] at h'
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR
  have hv : ∀ m, M.toDGModule.HomologyVanishes m := fun m => by
    have h' := h m
    rw [hM] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  intro a
  have := forall_homologyVanishes_valueTuple_of_edge F φ hφ
    ((congrArg (valueTuple Y F) e.src_eq).trans hM) hv n
  rw [e.tgt_eq] at this
  exact this a

/-- **Torsion where a sheaf vanishes**: if the dg points over localisations at `f` of the algebra
at `c` receive edges from a dg point at which a sheaf is acyclic, its homology at `c` is killed by
powers of `f`. -/
theorem exists_pow_smul_eq_zero_of_edges (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {c z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ c = algebraVertex R) {f : R.1.zeroHomology}
    (hedge : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      IsUnit (zeroHomologyMap φ f) → ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge c w),
        (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge → Nonempty (SSet.Edge z w))
    (hF : ∀ n a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n)
    {M : SemifreeModule R.1.obj} (hM : valueTuple Y F c = oneTuple R M) (n : ℤ)
    (m : M.toDGModule.homology n) : ∃ N : ℕ, f ^ N • m = 0 := by
  obtain ⟨S, φ, hφ, hloc⟩ := exists_localisation_model R f
  obtain ⟨w, e, he⟩ := exists_dgPoints_edge hR φ
  have hu : IsUnit (zeroHomologyMap φ f) := by
    let := (zeroHomologyMap φ).toRingHom.toAlgebra
    have := hloc
    exact IsLocalization.Away.algebraMap_isUnit (S := S.1.zeroHomology) f
  obtain ⟨ez⟩ := hedge S φ hu w e he
  obtain ⟨M', N, hM', hN, hg⟩ := exists_homology_baseChange F e hφ he
  obtain rfl : M' = M :=
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp (hM'.symm.trans hM)).2.2) 0
  obtain ⟨g, hg⟩ := hg n
  have hv := homologyVanishes_of_edge F ez hF n
  rw [hN] at hv
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hv (⟨0, Nat.one_pos⟩ : Fin 1))
  exact hg.exists_pow_smul_eq_zero hloc (Subsingleton.elim _ _)

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
