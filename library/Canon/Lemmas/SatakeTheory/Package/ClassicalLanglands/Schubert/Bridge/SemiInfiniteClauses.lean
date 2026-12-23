import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.BandClosed
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Classes
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandChart
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.Schubert.Bridge.BandScheme

/-!
# Semi-infinite orbits in the affine Grassmannian

A union of classes modulo coroots meets every band in a closed and open set, so it is closed in
`Gr(k)`.  With the bound by upper half spaces this makes the union of the semi-infinite orbits
below `l` closed, and it is then the closure of `S_l`.

## Main results

* `HopfAlgebra.WeightRep.isClosed_image_classSet`: unions of classes are closed.
* `HopfAlgebra.WeightRep.isClosed_image_semiOrbitLE`: the union of the orbits below `l` is closed.
* `HopfAlgebra.BorelTorus.closure_semiInfiniteOrbit`: it is the closure of `S_l`.
* `HopfAlgebra.BorelTorus.isLocallyClosed_semiInfiniteOrbit`: orbits are locally closed.
-/

noncomputable section

open CategoryTheory

open Multiplicative (ofAdd)

open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint IsClosedSubfunctor
  zariskiTopologyPoints isClosed_zariskiTopologyPoints_iff isClosedSubfunctor_pointsClosure
  pointsClosure_obj_eq_closure loopQuotientPoint_ground_eq_iff loopQuotientPoint_ground_surjective)

universe u v w

namespace SatakePackage.HopfAlgebra.WeightRep

open _root_.HopfAlgebra

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} {X : Type u} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) (b : D.P.Base)

/-- The class of a loop lies among those of a set stable under arcs exactly when the loop lies in
it. -/
theorem mem_image_loopQuotientPoint_iff {Z : Set (LoopGroup k H k)}
    (hZ : ∀ g ∈ Z, ∀ c ∈ (ArcGroup.toLoopGroup k H k).range, g * c ∈ Z) {g : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈
      loopQuotientPoint k H (CommAlgCat.of k k) '' Z ↔ g ∈ Z := by
  refine ⟨fun ⟨g', hg', h⟩ => ?_, fun hg => ⟨g, hg, rfl⟩⟩
  simpa using hZ g' hg' _ (loopQuotientPoint_ground_eq_iff.1 h)

variable [NeZero n] [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

omit [NeZero n] in
include b in
/-- The degrees in a band are bounded. -/
theorem degree_mem_Icc_of_inBand {N : ℕ} {g : LoopGroup k H k}
    (hg : LaurentSeries.InBand N (V.lattice g)) :
    V.degree g ∈ Finset.Icc (-(n * N : ℤ)) (n * N) := by
  have h1 := V.finrank_window_lattice b hg
  have h2 := Submodule.finrank_quotient_le (LaurentSeries.bandWindow N (V.lattice g))
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  rw [Finset.mem_Icc]
  have h3 : ((n * (2 * N) : ℕ) : ℤ) = 2 * (n * N : ℤ) := by push_cast; ring
  omega

include b in
/-- An ind-closed set of loops has closed classes in each band. -/
theorem isClosed_image_inter_of_isIndClosed {Z : Set (LoopGroup k H k)} (hZ : V.IsIndClosed Z)
    (N : ℕ) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' {g ∈ Z |
      LaurentSeries.InBand N (V.lattice g)}) := by
  have heq : {g ∈ Z | LaurentSeries.InBand N (V.lattice g)} =
      ⋃ e ∈ Finset.Icc (-(n * N : ℤ)) (n * N), Z ∩ V.band N e := by
    ext g
    simp only [Set.mem_iUnion₂, exists_prop]
    exact ⟨fun h => ⟨_, V.degree_mem_Icc_of_inBand b h.2, h.1, h.2, rfl⟩,
      fun ⟨e, _, h⟩ => ⟨h.1, h.2.1⟩⟩
  rw [heq, Set.image_iUnion₂]
  refine isClosed_biUnion_finset fun e _ => ?_
  obtain ⟨W, hW, hWmem⟩ := V.exists_subfunctor_of_isClosedSet b (hZ.2 N e) fun g hg g' h =>
    ⟨hZ.mem_of_lattice_eq V hg.1 h, h ▸ hg.2.1,
      (V.degree_eq_of_lattice_eq h).symm.trans hg.2.2⟩
  refine isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, Set.ext fun x => ?_⟩
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
  refine (hWmem g).trans ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨g', hg', h⟩ => ?_⟩
  have hlat := V.lattice_eq_iff_loopQuotientPoint.2 h
  exact ⟨hZ.mem_of_lattice_eq V hg'.1 hlat, hlat ▸ hg'.2.1,
    (V.degree_eq_of_lattice_eq hlat).symm.trans hg'.2.2⟩

variable [NeZero (2 : k)] [Algebra.Smooth k H] (hsurj : Function.Surjective D.torus)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)

include hsurj hgen hμ

/-- The classes of a union of classes modulo coroots form a closed set. -/
theorem isClosed_image_classSet {p : Y → Prop}
    (hp : ∀ x y, y - x ∈ b.corootLattice → p x → p y) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' D.classSet b p) := by
  obtain ⟨B, -, -, -, -, -, -, -, hmem, hclopen⟩ :=
    (V.matrixModel hgen hμ).exists_bandPieces_clopen
  have hB : ∀ N g, loopQuotientPoint k H (CommAlgCat.of k k) g ∈ (B N).obj (CommAlgCat.of k k) ↔
      LaurentSeries.InBand N (V.lattice g) := fun N g =>
    (hmem N (CommAlgCat.of k k) g).trans V.inBand_pointLattice_iff
  have hp' : ∀ x y, y - x ∈ b.corootLattice → ¬ p x → ¬ p y := fun x y h hx hy =>
    hx (hp y x (by rw [← neg_sub]; exact neg_mem h) hy)
  have hnot : ∀ g, g ∈ D.classSet b (fun x => ¬ p x) ↔ g ∉ D.classSet b p := fun g => by
    obtain ⟨u, hu, η, a, ha⟩ := D.exists_loopUnipotent_mul b g
    have hg : g ∈ D.semiOrbit b η := ⟨u, hu, _, ⟨a, rfl⟩, ha⟩
    rw [V.mem_classSet_iff b hsurj hp hg, V.mem_classSet_iff b hsurj hp' hg]
  have hstab := (V.isIndClosed_classSet b hsurj hp).1
  have hband : ∀ (q : Y → Prop) (N : ℕ), (∀ g ∈ D.classSet b q,
      ∀ c ∈ (ArcGroup.toLoopGroup k H k).range, g * c ∈ D.classSet b q) →
      ∀ g ∈ {g ∈ D.classSet b q | LaurentSeries.InBand N (V.lattice g)},
        ∀ c ∈ (ArcGroup.toLoopGroup k H k).range,
          g * c ∈ {g ∈ D.classSet b q | LaurentSeries.InBand N (V.lattice g)} :=
    fun q N hq g hg c hc => ⟨hq g hg.1 c hc,
      (V.lattice_eq_iff.2 (by simpa using hc) : V.lattice g = V.lattice (g * c)) ▸ hg.2⟩
  refine hclopen _ fun N => ⟨?_, ?_⟩
  · convert V.isClosed_image_inter_of_isIndClosed b (V.isIndClosed_classSet b hsurj hp) N using 1
    ext x
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
    rw [Set.mem_inter_iff, mem_image_loopQuotientPoint_iff hstab, hB,
      mem_image_loopQuotientPoint_iff (hband p N hstab)]
    rfl
  · convert V.isClosed_image_inter_of_isIndClosed b (V.isIndClosed_classSet b hsurj hp') N using 1
    ext x
    obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
    rw [Set.mem_sdiff, mem_image_loopQuotientPoint_iff hstab, hB,
      mem_image_loopQuotientPoint_iff (hband _ N (V.isIndClosed_classSet b hsurj hp').1)]
    exact ⟨fun h => ⟨(hnot g).2 h.2, h.1⟩, fun h => ⟨h.2, (hnot g).1 h.1⟩⟩

/-- The classes of the union of the orbits below `l` form a closed set. -/
theorem isClosed_image_semiOrbitLE (l : Y) :
    IsClosed (loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbitLE b l) := by
  obtain ⟨Z, hZ, hZmem⟩ := V.exists_subfunctor_isBelow b l
  have hp : ∀ x y, y - x ∈ b.corootLattice → x - l ∈ b.corootLattice →
      y - l ∈ b.corootLattice := fun x y h hx => by simpa using add_mem h hx
  convert (isClosed_zariskiTopologyPoints_iff.2 ⟨Z, hZ, rfl⟩).inter
    (V.isClosed_image_classSet b hsurj hgen hμ hp) using 1
  ext x
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
  obtain ⟨u, hu, η, a, rfl⟩ := D.exists_loopUnipotent_mul b g
  rw [Set.mem_inter_iff, hZmem u hu, mem_image_loopQuotientPoint_iff
      (V.isIndClosed_semiOrbitLE b hsurj l).1,
    mem_image_loopQuotientPoint_iff (V.isIndClosed_classSet b hsurj hp).1]
  exact V.mem_semiOrbitLE_iff b hsurj ⟨u, hu, _, ⟨a, rfl⟩, rfl⟩

omit hsurj in
/-- A closed set with the classes of the orbit of `l` contains those of the orbits below. -/
theorem image_semiOrbitLE_subset {C : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hC : IsClosed C) {l : Y}
    (h : loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b l ⊆ C) :
    loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbitLE b l ⊆ C := by
  obtain ⟨W, hW, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hC
  exact Set.image_subset_iff.2 (V.semiOrbitLE_subset b (V.isIndClosed_preimage b hgen hμ hW)
    (Set.image_subset_iff.1 h))

end SatakePackage.HopfAlgebra.WeightRep

namespace SatakePackage.HopfAlgebra.BorelTorus

open _root_.HopfAlgebra _root_.HopfAlgebra.BorelTorus

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v} [Finite ι]
  {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {F : RootDecomposition P.torus D.P} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hrad : P.radical = F.radicalIdeal b)

include hev htor hlpos hrad

omit [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced] in
/-- A semi-infinite orbit is the set of classes of its loops. -/
theorem semiInfiniteOrbit_eq_image_semiOrbit (l : X →+ ℤ) :
    P.semiInfiniteOrbit l = loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b l := by
  rw [semiInfiniteOrbit_eq_image hev htor hlpos hrad]
  ext x
  refine ⟨fun ⟨u, hu, hx⟩ => ⟨_, ⟨u, hu, 1, one_mem _, (mul_one _).symm⟩, hx⟩, ?_⟩
  rintro ⟨_, ⟨u, hu, c, hc, rfl⟩, rfl⟩
  exact ⟨u, hu, loopQuotientPoint_ground_eq_iff.2 (by rwa [inv_mul_cancel_left])⟩

variable (hsurj : Function.Surjective D.torus) (hbrd : P.HasBasedRootDatum D.P b)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {n : ℕ} [NeZero n]
  (V : WeightRep D.torus n)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)

include hsurj hbrd hpos hgen hμ

/-- **The closure of a semi-infinite orbit is the union of those below it.** -/
theorem closure_semiInfiniteOrbit (l : X →+ ℤ) :
    closure (P.semiInfiniteOrbit l) =
      ⋃ m ∈ {m | P.DominanceLE m l}, P.semiInfiniteOrbit m := by
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  simp only [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad,
    dominanceLE_iff hev hbrd hpos]
  have h : ⋃ m ∈ {m : X →+ ℤ | l - m ∈ b.corootCone},
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbit b m =
        loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbitLE b l := by
    rw [← Set.image_iUnion₂]
    congr 1
    ext g
    simp [CellDatum.semiOrbitLE]
  rw [h]
  refine subset_antisymm (closure_minimal (Set.image_mono fun g hg => ⟨l, by simp, hg⟩)
    (V.isClosed_image_semiOrbitLE b hsurj hgen hμ l)) ?_
  exact V.image_semiOrbitLE_subset b hgen hμ isClosed_closure subset_closure

omit hbrd hpos [ConnectedSpace (PrimeSpectrum H)] in
/-- **Semi-infinite orbits are locally closed.** -/
theorem isLocallyClosed_semiInfiniteOrbit (l : X →+ ℤ) :
    IsLocallyClosed (P.semiInfiniteOrbit l) := by
  classical
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  rw [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad]
  refine ⟨(⋃ j ∈ b.support,
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.semiOrbitLE b (l - D.P.coroot j))ᶜ, _,
    (isClosed_biUnion_finset fun j _ =>
      V.isClosed_image_semiOrbitLE b hsurj hgen hμ _).isOpen_compl,
    V.isClosed_image_semiOrbitLE b hsurj hgen hμ l, ?_⟩
  ext x
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective x
  rw [WeightRep.mem_image_loopQuotientPoint_iff fun g hg c hc => D.mul_mem_semiOrbit b hg hc,
    WeightRep.semiOrbit_eq_diff b hsurj, Set.mem_inter_iff, Set.mem_compl_iff,
    WeightRep.mem_image_loopQuotientPoint_iff (V.isIndClosed_semiOrbitLE b hsurj l).1]
  simp only [Set.mem_sdiff, Set.mem_iUnion₂, exists_prop,
    WeightRep.mem_image_loopQuotientPoint_iff (V.isIndClosed_semiOrbitLE b hsurj _).1]
  exact and_comm

end SatakePackage.HopfAlgebra.BorelTorus
