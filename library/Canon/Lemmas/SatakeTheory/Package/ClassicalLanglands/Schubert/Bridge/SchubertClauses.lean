import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.ArcOrbitScheme
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Dimension
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandTopology
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.SemiInfiniteClauses

/-!
# Schubert varieties in the affine Grassmannian

For a dominant `m` the classes of the orbits below `m` form a closed set inside one band, it is
the closure of `Gr^m`, and `Gr^m` is open in it and has dimension `⟨2ρ, m⟩`.  So the reduced
closure is a projective scheme with `Gr^m` an open subscheme smooth of that dimension.

## Main results

* `HopfAlgebra.WeightRep.closure_image_arcCell`: the closure of the classes of an orbit.
* `HopfAlgebra.BorelTorus.closure_arcOrbit`: the closure of `Gr^m`.
* `HopfAlgebra.BorelTorus.exists_schubertVariety_arcOrbit`: the projective scheme.
-/

noncomputable section

open CategoryTheory Topology

open Multiplicative (ofAdd)

open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint IsClosedSubfunctor
  zariskiTopologyPoints isClosed_zariskiTopologyPoints_iff pointsDimension
  loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective pointsClosure IsProjectiveOver
  SmoothOfRelativeDimension)

universe u v w

namespace SatakePackage.HopfAlgebra.WeightRep

open _root_.HopfAlgebra

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) (b : D.P.Base) [NeZero n]
  [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

include b in
/-- A closed set of lattices has a closed set of classes. -/
theorem isClosed_image_of_isClosedSet {S : Set (LoopGroup k H k)} (hS : V.IsClosedSet S)
    (hsat : ∀ g ∈ S, ∀ g', V.lattice g = V.lattice g' → g' ∈ S) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' S) := by
  obtain ⟨W, hW, hWS⟩ := V.exists_subfunctor_of_isClosedSet b hS hsat
  refine isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, Set.ext fun x => ?_⟩
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
  refine (hWS g).trans ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', h⟩ => hsat g' hg' g ?_⟩
  exact V.lattice_eq_iff_loopQuotientPoint.2 h

variable [NeZero (2 : k)] (hsurj : Function.Surjective D.torus) {m : Y}
  (hm : b.IsDominantCoweight m)

include V hsurj hm

/-- The classes of the orbits below a dominant coweight form a closed set. -/
theorem isClosed_image_schubertUnion :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m) := by
  obtain ⟨_, -, -, hset, -⟩ := V.exists_closure_points_unipotentCell b hsurj hm
  exact V.isClosed_image_of_isClosedSet b hset fun g hg g' h =>
    (V.isIndClosed_schubertUnion b hsurj hm).mem_of_lattice_eq V hg h

variable [Algebra.Smooth k H]
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)

include hgen hμ

/-- **The closure of the classes of an orbit of the arcs.** -/
theorem closure_image_arcCell :
    closure (loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell m) =
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m := by
  refine subset_antisymm (closure_minimal (Set.image_mono fun g hg => ⟨m, hm, by simp, hg⟩)
    (V.isClosed_image_schubertUnion b hsurj hm)) ?_
  obtain ⟨W, hW, hWk⟩ := isClosed_zariskiTopologyPoints_iff.1
    (isClosed_closure (s := loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell m))
  rw [← hWk]
  refine Set.image_subset_iff.2
    (V.schubertUnion_subset b (V.isIndClosed_preimage b hgen hμ hW) hm fun g hg => ?_)
  rw [Set.mem_ofPred_eq, hWk]
  exact subset_closure ⟨g, hg, rfl⟩

/-- The classes of an orbit are open in their closure. -/
theorem isClosed_closure_diff_image_arcCell :
    IsClosed (closure (loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell m) \
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell m) := by
  obtain ⟨N, hband, -, -, -⟩ := V.exists_closure_points_unipotentCell b hsurj hm
  obtain ⟨Z, hZ, hdiff⟩ := V.arcCell_eq_diff b hsurj hm
  set e := V.degree (D.tpow (ofAdd m))
  have hsat : ∀ g ∈ Z ∩ V.band N e, ∀ g', V.lattice g = V.lattice g' → g' ∈ Z ∩ V.band N e :=
    fun g hg g' h => ⟨hZ.mem_of_lattice_eq V hg.1 h, h ▸ hg.2.1,
      (V.degree_eq_of_lattice_eq h).symm.trans hg.2.2⟩
  rw [V.closure_image_arcCell b hsurj hm hgen hμ]
  convert (V.isClosed_image_schubertUnion b hsurj hm).inter
    (V.isClosed_image_of_isClosedSet b (hZ.2 N e) hsat) using 1
  ext x
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
  simp only [Set.mem_sdiff, Set.mem_inter_iff,
    mem_image_loopQuotientPoint_iff (V.isIndClosed_schubertUnion b hsurj hm).1,
    mem_image_loopQuotientPoint_iff fun g hg c hc => D.mul_mem_arcCell (μ := m) hg hc,
    mem_image_loopQuotientPoint_iff fun g (hg : g ∈ Z ∩ V.band N e) c hc =>
      hsat g hg _ (V.lattice_eq_iff.2 (by simpa using hc))]
  rw [hdiff]
  exact ⟨fun h => ⟨h.1, by_contra fun h' => h.2 ⟨h.1, fun hgZ => h' hgZ⟩,
    hband h.1⟩, fun h => ⟨h.1, fun h' => h'.2 h.2.1⟩⟩

/-- The classes of the orbit of `m` have dimension `⟨2ρ, m⟩`. -/
theorem exists_pointsDimension_image_arcCell :
    ∃ d : ℕ, (d : ℤ) = b.posRootPairing m ∧
      pointsDimension (loopQuotient k H)
        (loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell m) = d := by
  obtain ⟨N₀, d, hd, hdim⟩ := V.exists_topologicalKrullDim_arcCell b hsurj hm
  obtain ⟨N₁, hN₁⟩ := V.exists_arcCell_subset_band m
  set e := V.degree (D.tpow (ofAdd m))
  set N := N₀ + N₁ + 1
  have hb : D.arcCell m ⊆ V.band N e := fun g hg => V.band_mono (by omega) e (hN₁ hg)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = n * N + e :=
    ⟨_, V.finrank_window_lattice b (hb (D.tpow_mem_arcCell m)).1⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  have : Nonempty (Fin r → Fin n × Fin (2 * N)) := ⟨fun _ => (0, 0)⟩
  refine ⟨d, hd, ?_⟩
  rw [V.pointsDimension_image_class b (fun W hW => V.isIndClosed_preimage b hgen hμ hW) hr hb]
  exact hdim N r (by omega) hr

end SatakePackage.HopfAlgebra.WeightRep

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v}
  {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)

include hev htor

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] in
/-- An orbit of the arc group is the set of classes of its loops. -/
theorem arcOrbit_eq_image_arcCell (l : X →+ ℤ) :
    P.arcOrbit l = loopQuotientPoint k H (CommAlgCat.of k k) '' D.arcCell l := by
  ext x
  simp only [arcOrbit, loopPoint_eq_tpow hev htor]
  refine ⟨fun ⟨a, ha⟩ => ⟨_, ⟨_, ⟨a, rfl⟩, 1, one_mem _, (mul_one _).symm⟩, ha⟩, ?_⟩
  rintro ⟨_, ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩, rfl⟩
  exact ⟨a, loopQuotientPoint_ground_eq_iff.2 (by rwa [inv_mul_cancel_left])⟩

variable [Finite ι] [D.P.IsReduced] (hsurj : Function.Surjective D.torus)
  (hbrd : P.HasBasedRootDatum D.P b) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  {n : ℕ} [NeZero n] (V : WeightRep D.torus n)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {m : X →+ ℤ} (hm : P.IsDominant m)

include hsurj hbrd hpos hgen hμ hm

/-- **The closure of `Gr^m` is the union of the `Gr^l` with `l` dominant and below `m`.** -/
theorem closure_arcOrbit :
    closure (P.arcOrbit m) = ⋃ l ∈ {l | P.IsDominant l ∧ P.DominanceLE l m}, P.arcOrbit l := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  simp only [arcOrbit_eq_image_arcCell hev htor, isDominant_iff hev hpos,
    dominanceLE_iff hev hbrd hpos]
  rw [V.closure_image_arcCell b hsurj ((isDominant_iff hev hpos).1 hm) hgen hμ,
    ← Set.image_iUnion₂]
  congr 1
  ext g
  simp [CellDatum.schubertUnion, and_assoc]

omit hbrd in
/-- **The reduced closure of `Gr^m` is a projective scheme in which `Gr^m` is open and smooth of
dimension `⟨2ρ, m⟩`.** -/
theorem exists_schubertVariety_arcOrbit :
    ∃ (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙
            uliftFunctor.{u + 1} ≅ (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
        (U : Y.left.Opens) (d : ℕ),
      IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
      (∀ z : ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj Y).obj
          (CommAlgCat.of k k),
        Set.range z.left ⊆ U ↔
          (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
      (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom) := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  have hm' := (isDominant_iff hev hpos).1 hm
  have horb := arcOrbit_eq_image_arcCell hev htor m
  obtain ⟨N, hN⟩ := V.exists_arcCell_subset_band m
  obtain ⟨B, G, hB, hG, hloc, hproj, -, -, hmem, -⟩ :=
    (V.matrixModel hgen hμ).exists_bandPieces_clopen
  have := hloc N
  obtain ⟨d, hd, hdim⟩ := V.exists_pointsDimension_image_arcCell b hsurj hm' hgen hμ
  have hl : P.arcOrbit m ⊆ (B N).obj (CommAlgCat.of k k) := by
    rw [horb]
    rintro _ ⟨g, hg, rfl⟩
    exact (hmem N (CommAlgCat.of k k) g).2 (V.inBand_pointLattice_iff.2 (hN hg).1)
  obtain ⟨Y, e, U, hY, hU, hsm⟩ := P.exists_schubertVariety (hB N) (hG N).some (hproj N) hl
    (d := d) (horb ▸ V.isClosed_closure_diff_image_arcCell b hsurj hm' hgen hμ)
    (horb ▸ hdim)
  refine ⟨Y, e, U, d, hY, hU, ?_, hsm⟩
  rw [hd, RootPairing.Base.posRootPairing, hev, twoRho_eq hpos]

end SatakePackage.HopfAlgebra.BorelTorus
