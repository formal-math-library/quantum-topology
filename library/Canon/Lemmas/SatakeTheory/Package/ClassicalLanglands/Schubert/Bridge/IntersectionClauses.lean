import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Dimension
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandTopology
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.SemiInfiniteClauses

/-!
# Semi-infinite orbits in Schubert varieties

`S_l` meets the closure of `Gr^m` exactly when that closure contains `t^l`, and every component
of the intersection then has dimension `⟨ρ, l + m⟩`, as it has in the lattice model.

## Main results

* `HopfAlgebra.BorelTorus.semiInfiniteOrbit_inter_closure_nonempty_iff`: when they meet.
* `HopfAlgebra.BorelTorus.exists_pointsDimension_component`: the dimension of the components.
-/

noncomputable section

open CategoryTheory

open Multiplicative (ofAdd)

open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint zariskiTopologyPoints
  pointsDimension loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective)

universe u v

namespace SatakePackage.HopfAlgebra.CellDatum

open _root_.HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- The union of the orbits below a coweight is stable under arcs on the right. -/
theorem schubertUnion_mul_mem (μ : Y) : ∀ g ∈ D.schubertUnion b μ,
    ∀ c ∈ (ArcGroup.toLoopGroup k H k).range, g * c ∈ D.schubertUnion b μ :=
  fun _ ⟨ν, hν, hle, hg⟩ _ hc => ⟨ν, hν, hle, D.mul_mem_arcCell hg hc⟩

end SatakePackage.HopfAlgebra.CellDatum

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

attribute [local instance] zariskiTopologyPoints

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v} [Finite ι]
  {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {F : RootDecomposition P.torus D.P} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hrad : P.radical = F.radicalIdeal b) (hsurj : Function.Surjective D.torus) {n : ℕ} [NeZero n]
  (V : WeightRep D.torus n) {m : X →+ ℤ} (hm : b.IsDominantCoweight m)
  (hcl : closure (P.arcOrbit m) =
    loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m)

include hev htor hlpos hrad hsurj hcl

omit [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced] hsurj in
/-- The intersection as a set of classes of loops. -/
theorem semiInfiniteOrbit_inter_closure_eq (l : X →+ ℤ) :
    P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m) =
      loopQuotientPoint k H (CommAlgCat.of k k) '' (D.semiOrbit b l ∩ D.schubertUnion b m) := by
  rw [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad, hcl]
  refine subset_antisymm (fun x ⟨⟨g, hg, hx⟩, hx'⟩ => ⟨g, ⟨hg, ?_⟩, hx⟩)
    (Set.image_inter_subset _ _ _)
  rwa [← hx, WeightRep.mem_image_loopQuotientPoint_iff
    (D.schubertUnion_mul_mem b m)] at hx'

include V hm in
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **When a semi-infinite orbit meets a Schubert variety.** -/
theorem semiInfiniteOrbit_inter_closure_nonempty_iff (l : X →+ ℤ) :
    (P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty ↔
      P.grassmannianPoint l ∈ closure (P.arcOrbit m) := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  rw [semiInfiniteOrbit_inter_closure_eq hev htor hlpos hrad hcl, Set.image_nonempty]
  rw [hcl, grassmannianPoint, loopPoint_eq_tpow hev htor,
    WeightRep.mem_image_loopQuotientPoint_iff (D.schubertUnion_mul_mem b m)]
  exact ⟨fun ⟨g, hg, hgm⟩ => V.tpow_mem_schubertUnion b hsurj hm hg hgm,
    fun h => ⟨_, ⟨1, one_mem _, 1, one_mem _, by simp⟩, h⟩⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
include hm in
/-- **The components of the intersection have dimension `⟨ρ, l + m⟩`.** -/
theorem exists_pointsDimension_component (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) (l : X →+ ℤ)
    (hl : P.grassmannianPoint l ∈ closure (P.arcOrbit m)) :
    ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
      ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
        pointsDimension (loopQuotient k H) (Subtype.val '' C) = d := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  rw [hcl, grassmannianPoint, loopPoint_eq_tpow hev htor,
    WeightRep.mem_image_loopQuotientPoint_iff (D.schubertUnion_mul_mem b m)] at hl
  obtain ⟨N₁, h₁⟩ := V.exists_topologicalKrullDim_component b hsurj hm
  obtain ⟨N₀, hband, -, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hm
  set e := V.degree (D.tpow (ofAdd m))
  set N := N₁ + N₀ + 1
  set d := Module.finrank k
    ((Fin n × Fin (2 * N) → k) ⧸ LaurentSeries.bandWindow N (V.lattice (D.tpow (ofAdd l))))
  have hd : (d : ℤ) = n * N + e := by
    have h := V.finrank_window_lattice b ((hband hl).1.mono (show N₀ ≤ N by omega))
    rwa [(hband hl).2] at h
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin d → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  obtain ⟨q, hq, hcomp⟩ := h₁ N d (by omega) hd l hl
  refine ⟨q, ?_, fun C hC => ?_⟩
  · rw [hq, twoRho_eq hpos, RootPairing.Base.posRootPairing, hev]
  have hT : D.semiOrbit b l ∩ D.schubertUnion b m ⊆ V.band N e := fun g hg =>
    V.band_mono (show N₀ ≤ N by omega) e (hband hg.2)
  revert C
  rw [semiInfiniteOrbit_inter_closure_eq hev htor hlpos hrad hcl l]
  intro C hC
  obtain ⟨C', hC', hdim⟩ := V.exists_component_points b
    (fun W hW => V.isIndClosed_preimage b hgen hμ hW) hd hT hC
  rw [hdim, hcomp C' hC']

end SatakePackage.HopfAlgebra.BorelTorus
