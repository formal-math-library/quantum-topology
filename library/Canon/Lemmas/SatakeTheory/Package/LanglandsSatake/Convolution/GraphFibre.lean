import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsSatake.Convolution.ImageDimension
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SliceLoop
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata

/-!
# The fibres of the lattice on graphs of loops

The graphs of the translates of a bounded loop by arcs are values of one morphism from the jets,
so a closed set of the graph ambient whose closed points are graphs of bounded loops meets the
fibre of the lattice over a closed point in dimension at most that of the jets.

## Main results

* `LanglandsSatake.exists_jetGraph`: the morphism from the jets.
* `LanglandsSatake.topologicalKrullDim_inter_fibre_le`: the dimension of the fibres.
-/

noncomputable section

universe u

open Matrix AlgebraicGeometry CategoryTheory Topology TopologicalSpace LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {M N : ℕ} {μ : H →ₗ[k] k}

/-- **The graphs of the translates of a loop by arcs are values of one map from the jets.** -/
theorem exists_jetGraph (hμ : RightComodule.IsNormalizedIntegral μ) {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) :
    ∃ f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * M))))) ⟶
        graphAmbient ρ M (M + N),
      ∀ (z : LoopGroup k H k) (hz : ρ.IsBounded N z),
        g⁻¹ * z ∈ (ArcGroup.toLoopGroup k H k).range →
          (graphPoint ρ M N z hz).left.base (IsLocalRing.closedPoint k) ∈
            Set.range f.left.base := by
  obtain ⟨R, _, _, D, u, -, -, -, ⟨ψ₀, hψ₀⟩, hsec⟩ := exists_sectionSlice ρ (M := M) hμ hg
  obtain ⟨y, hy, -, hX, hY⟩ := hsec ψ₀ g hg hψ₀
  let : Algebra R (JetAlgebra k H (2 * M)) :=
    ((algebraMap k (JetAlgebra k H (2 * M))).comp ψ₀.toRingHom).toAlgebra
  have hC : ∀ j, IsUnit (ρ.jetMatrix j M).det := fun j => by
    obtain ⟨E, hE⟩ := ρ.jetMatrix_rightInverse j M
    exact Matrix.isUnit_det_of_right_inverse hE
  refine ⟨Over.homMk (D.point (fun j => ρ.jetMatrix j M) hC) (D.point_hom _ hC),
    fun z hz hgz => ?_⟩
  obtain ⟨η, hη⟩ : y⁻¹ * z ∈ (ArcGroup.toLoopGroup k H k).range := by
    have := mul_mem (inv_mem hy) hgz
    rwa [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  have hyη : y * ArcGroup.toLoopGroup k H k η = z := by rw [hη, mul_inv_cancel_left]
  subst hyη
  let ψ := ArcGroup.jetPoint η (2 * M)
  have hval : ∀ r, ψ (algebraMap R (JetAlgebra k H (2 * M)) r) = ψ₀ r := fun r => ψ.commutes _
  refine ⟨(Spec.map (CommRingCat.ofHom ψ.toRingHom)).base (IsLocalRing.closedPoint k), ?_⟩
  refine congrArg (fun q => q.base (IsLocalRing.closedPoint k))
    (D.point_eq_graphPoint ρ (fun j => ρ.jetMatrix j M) hC ψ η hz (fun j p => ?_) (fun j => ?_)
      fun j => rfl)
  · rw [← hX j p]
    exact funext fun q => hval _
  · rw [← hY j]
    exact congrArg (fun f => Submodule.span k (Set.range ((D.upper j).map f).row)) (funext hval)

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P

/-- **Fibres of the lattice on graphs.** A closed set whose closed points are graphs of loops of
level `N` meets the fibre of the lattice over a closed point in dimension at most `2 M dim G`. -/
theorem topologicalKrullDim_inter_fibre_le {T : Set (graphAmbient ρ M (M + N)).left}
    (hT : IsClosed T)
    (hpts : ∀ x ∈ T, x ∈ closedPoints (graphAmbient ρ M (M + N)).left →
      ∃ g hg, (graphPoint ρ M N g hg).left.base (IsLocalRing.closedPoint k) = x)
    {y : (ρ.latticeAmbient (M + N) k).left}
    (hy : y ∈ closedPoints (ρ.latticeAmbient (M + N) k).left) :
    topologicalKrullDim ↥(T ∩ (graphLattice ρ M (M + N)).left.base ⁻¹' {y}) ≤
      (jetsDimension k H (2 * M) : ℕ) := by
  have := hG.1
  have := hG.2
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  have : JacobsonSpace (graphAmbient ρ M (M + N)).left :=
    LocallyOfFiniteType.jacobsonSpace (graphAmbient ρ M (M + N)).hom
  set F := T ∩ (graphLattice ρ M (M + N)).left.base ⁻¹' {y}
  have hF : IsClosed F :=
    hT.inter ((show IsClosed {y} from hy).preimage
      (graphLattice ρ M (M + N)).left.continuous)
  by_cases hne : F.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact (Order.krullDim_eq_bot_iff.2 ⟨fun C =>
      C.isIrreducible'.nonempty.elim fun x _ => x.2.elim⟩).trans_le bot_le
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne hF.isLocallyClosed
  obtain ⟨g, hg, rfl⟩ := hpts x hx.1 hxc
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨f, hf⟩ := exists_jetGraph ρ (M := M) hμ hg
  have := JetAlgebra.isDomain_of_smooth k H (2 * M)
  have := JetAlgebra.finiteType (k := k) (H := H) (m := 2 * M)
  have hsub : F ⊆ closure (Set.range f.left.base) := by
    rw [← JacobsonSpace.closure_inter_closedPoints hF]
    refine closure_mono ?_
    rintro z ⟨hz, hzc⟩
    obtain ⟨g', hg', rfl⟩ := hpts z hz.1 hzc
    refine hf g' hg' ?_
    rw [← loopQuotientPoint_ground_eq_iff]
    have hb : ∀ {g : LoopGroup k H k}, ρ.IsBounded N g → ρ.IsBounded (M + N) g :=
      fun h => isBounded_mono ρ (Nat.le_add_left N M) h
    refine (ρ.loopClosedPoint_eq_iff_class hG P (hb hg) (hb hg')).1 ?_
    rw [← graphLattice_graphPoint_closedPoint ρ (M := M) hg,
      ← graphLattice_graphPoint_closedPoint ρ (M := M) hg']
    exact hx.2.trans hz.2.symm
  exact ((topologicalKrullDim_mono hsub).trans (topologicalKrullDim_closure_range_le f)).trans
    (ringKrullDim_jetAlgebra k H (2 * M)).le

end SatakePackage.LanglandsSatake

end
