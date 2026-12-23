/-
Tests of the alternating sum of a family of disjoint Y-graphs in a closed oriented 3-manifold.
-/
import Canon.Manifold3.YGraphSum
import Canon.Manifold3.FiniteType.Sanity
import Canon.Bordism.Empty
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Clasper.TorusY.Surgery

/-!
# Tests for the alternating sum of a family of Y-graphs

* The set of closed oriented 3-manifolds: two manifolds have the same class exactly when an
  orientation-preserving diffeomorphism carries one to the other; the 3-sphere, the Poincaré
  sphere and the empty manifold have three different classes; the classes of the integral
  homology spheres form a subset, on which the set of homology spheres of the library maps
  bijectively.
* The alternating sum: it is determined by the family alone, any two choices of solid tori and
  neighbourhoods giving the same sum; for the empty family
  it is the class of the manifold; for one Y-graph it is the class of the manifold minus the
  class of the surgered manifold; the coefficients of a sum over a non-empty family add up to
  zero, so a single class is no such sum; each member has to be a Y-graph, and the members
  have to be disjoint.
* Examples: the Y-clasper of the 3-sphere; in every non-empty closed oriented 3-manifold, which
  need not be a homology sphere, a Y-graph in a coordinate ball whose alternating sum is zero;
  the Y-graph of the flat 3-torus with its leaves around the three circles, whose alternating
  sum is not zero, surgery on it giving a manifold with a non-commutative fundamental group;
  the empty manifold contains no Y-graph.
* In an integral homology sphere: every manifold of the sum is an integral homology sphere, and
  the sum is the image of the alternating sum `Manifold3.IsYBracket` of the library.  In
  general every manifold of the sum is `Y_1`-equivalent to the given one.
-/

namespace Manifold3.YGraphSumSanity

open scoped Manifold ContDiff

open Manifold3.FiniteTypeSanity (sphere isIntegralHomologySphere_sphere)

/-! ### The set of closed oriented 3-manifolds -/

/-- Orientation-preserving diffeomorphism is an equivalence relation on the closed oriented
3-manifolds. -/
theorem diffeomorphic_equivalence :
    Equivalence fun M N : BordismB.ClosedOrientedManifold 3 =>
      M.orientation.Diffeomorphic N.orientation where
  refl M := ⟨Diffeomorph.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩
  symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩
  trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Two closed oriented 3-manifolds have the same class exactly when some orientation-preserving
diffeomorphism carries one to the other. -/
theorem mk_eq_mk_iff (M M' : BordismB.ClosedOrientedManifold 3) :
    ClosedManifoldClass.mk M = ClosedManifoldClass.mk M' ↔
      M.orientation.Diffeomorphic M'.orientation := by
  constructor
  · intro e
    exact diffeomorphic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact e)
  · intro e
    exact Quot.sound e

/-- Every element of the set is the class of a closed oriented 3-manifold. -/
theorem exists_mk_eq (x : ClosedManifoldClass) :
    ∃ M : BordismB.ClosedOrientedManifold 3, ClosedManifoldClass.mk M = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a, rfl⟩

/-- Example. The class of the empty manifold is not the class of the 3-sphere, and neither is
the class of the Poincaré homology sphere with any of its orientations. -/
theorem mk_ne_mk_sphere :
    ClosedManifoldClass.mk (BordismB.ClosedOrientedManifold.empty 3) ≠
        ClosedManifoldClass.mk sphere ∧
      ∀ o : Manifold.Orientation (𝓡 3) PoincareSphere,
        ClosedManifoldClass.mk { carrier := PoincareSphere, orientation := o } ≠
          ClosedManifoldClass.mk sphere := by
  refine ⟨fun e => ?_, fun o e => ?_⟩
  · obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _).1 e
    obtain ⟨x⟩ : Nonempty sphere.carrier :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact isEmptyElim (f.symm x)
  · obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _).1 e
    exact PoincareSphere.not_nonempty_homeomorph_sphere ⟨f.toHomeomorph⟩

/-- The class, among all closed oriented 3-manifolds, of an integral homology sphere. -/
def ofHomologySphere : HomologySphereClass → ClosedManifoldClass :=
  Quot.map Subtype.val fun _ _ h => h

/-- The class of a homology sphere among all closed oriented 3-manifolds is the class of the
manifold. -/
theorem ofHomologySphere_mk (M : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    ofHomologySphere (HomologySphereClass.mk M h) = ClosedManifoldClass.mk M :=
  rfl

/-- Distinct elements of the set of homology spheres have distinct classes among all closed
oriented 3-manifolds. -/
theorem ofHomologySphere_injective : Function.Injective ofHomologySphere := by
  intro x y hxy
  obtain ⟨M, hM, rfl⟩ := FiniteTypeSanity.exists_mk_eq x
  obtain ⟨N, hN, rfl⟩ := FiniteTypeSanity.exists_mk_eq y
  rw [ofHomologySphere_mk, ofHomologySphere_mk, mk_eq_mk_iff] at hxy
  exact (FiniteTypeSanity.mk_eq_mk_iff M N hM hN).2 hxy

/-- The classes that come from the set of homology spheres are the classes of the integral
homology spheres. -/
theorem mk_mem_range_ofHomologySphere_iff (M : BordismB.ClosedOrientedManifold 3) :
    ClosedManifoldClass.mk M ∈ Set.range ofHomologySphere ↔
      IsIntegralHomologySphere (𝓡 3) M.carrier := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨N, hN, rfl⟩ := FiniteTypeSanity.exists_mk_eq x
    rw [ofHomologySphere_mk, mk_eq_mk_iff] at hx
    obtain ⟨f, -⟩ := hx
    exact hN.of_homeomorph f.toHomeomorph (by simp)
  · intro h
    exact ⟨HomologySphereClass.mk M h, rfl⟩

/-- Non-example. The class of the empty manifold does not come from the set of homology
spheres. -/
theorem mk_empty_notMem_range_ofHomologySphere :
    ClosedManifoldClass.mk (BordismB.ClosedOrientedManifold.empty 3) ∉
      Set.range ofHomologySphere := fun h => by
  have h' := (mk_mem_range_ofHomologySphere_iff _).1 h
  obtain ⟨x⟩ := h'.2.2.2.2.1.toNonempty
  exact isEmptyElim x

/-! ### The alternating sum -/

/-- The augmentation of the free module on the set of closed oriented 3-manifolds: the linear
form with the value `1` on every class. -/
noncomputable def augmentation (R : Type*) [CommRing R] :
    (ClosedManifoldClass →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => (1 : R)

/-- The augmentation of a multiple of a class is the coefficient. -/
theorem augmentation_single (R : Type*) [CommRing R] (c : ClosedManifoldClass) (r : R) :
    augmentation R (Finsupp.single c r) = r := by
  simp [augmentation]

section Sums

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- The alternating sum of a family of disjoint Y-graphs with given solid tori around their
framed links is unique: it does not depend on the neighbourhoods that carry the solid tori, nor
on the manifolds taken as results of the surgeries. -/
theorem isYGraphSum_unique (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) {x y : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) (hy : IsYGraphSum R S κ y) : x = y := by
  obtain ⟨U, W, -, -, hS, rfl⟩ := hx
  obtain ⟨U', W', -, -, hS', rfl⟩ := hy
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(mk_eq_mk_iff (W s) (W' s)).2 ((hS s).diffeomorphic (hS' s))]

/-- Each member of a family with an alternating sum is a Y-graph: a connected surface with one
node, three leaves, no disk-leaf and three edges; so it has seven pieces, and the framed link of
its surgery, which has two components for each edge, has six components. -/
theorem IsYGraphSum.isYGraph {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) (i : Fin d) :
    (S i).IsYGraph ∧ (S i).numNodes = 1 ∧ (S i).numLeaves = 3 ∧ (S i).numEdges = 3 ∧
      (S i).numNodes + (S i).numLeaves + (S i).numDiskLeaves + (S i).numEdges = 7 ∧
      Fintype.card (Fin (S i).numEdges × Bool) = 6 := by
  obtain ⟨U, W, hS, -, -, -⟩ := hx
  have h3 : (S i).numEdges = 3 := ((FiniteTypeSanity.isYGraph_iff_numEdges (S i)).1 (hS i).1).2.2.2
  refine ⟨(hS i).1, (hS i).1.1, (hS i).1.2.1, h3, ?_, ?_⟩
  · rw [(hS i).1.1, (hS i).1.2.1, (hS i).1.2.2.1, h3]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, h3]

/-- The members of a family with an alternating sum are pairwise disjoint. -/
theorem IsYGraphSum.disjoint_carrier
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) :
    Pairwise fun i j => Disjoint (S i).carrier (S j).carrier := by
  obtain ⟨U, W, hS, hU, -, -⟩ := hx
  intro i j hij
  exact (hU hij).mono (Clasper.GraphClasper.IsSurgeryTube.carrier_subset (hS i).2)
    (Clasper.GraphClasper.IsSurgeryTube.carrier_subset (hS j).2)

/-- Non-example. A Y-graph taken twice is not a family of disjoint Y-graphs: it has no
alternating sum, whatever solid tori are taken. -/
theorem not_isYGraphSum_twice (G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : Fin 2 → Fin G.numEdges × Bool → ℝ × ℂ → M.carrier) (x : ClosedManifoldClass →₀ R) :
    ¬ IsYGraphSum R (fun _ : Fin 2 => G) κ x := fun hx => by
  have hd := IsYGraphSum.disjoint_carrier R hx (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨p, hp⟩ := (IsYGraphSum.isYGraph R hx 0).1.2.2.2.nonempty
  exact Set.disjoint_left.1 hd hp hp

/-- Non-example. A family with a member that is not a Y-graph has no alternating sum; so the
graph clasper without constituents, taken as a family of one member, has none. -/
theorem not_isYGraphSum_empty (κ : Fin 1 → Fin (Clasper.GraphClasper.empty M.orientation
      (∅ : Set M.carrier)).numEdges × Bool → ℝ × ℂ → M.carrier)
    (x : ClosedManifoldClass →₀ R) :
    ¬ IsYGraphSum R (fun _ : Fin 1 => Clasper.GraphClasper.empty M.orientation ∅) κ x :=
  fun hx => FiniteTypeSanity.not_isYGraph_empty M.orientation ∅ (IsYGraphSum.isYGraph R hx 0).1

/-- The augmentation kills the alternating sum of a non-empty family of Y-graphs. -/
theorem augmentation_eq_zero_of_isYGraphSum
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (hd : 0 < d)
    {x : ClosedManifoldClass →₀ R} (hx : IsYGraphSum R S κ x) : augmentation R x = 0 := by
  obtain ⟨U, W, -, -, -, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul, augmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin R hd

/-- Non-example. Over a non-trivial ring a single class is not the alternating sum of a
non-empty family of Y-graphs. -/
theorem not_isYGraphSum_single [Nontrivial R]
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (hd : 0 < d)
    (c : ClosedManifoldClass) : ¬ IsYGraphSum R S κ (Finsupp.single c 1) := fun hx => by
  have h := augmentation_eq_zero_of_isYGraphSum R S κ hd hx
  rw [augmentation_single] at h
  exact one_ne_zero h

/-- The alternating sum of the empty family of Y-graphs in a closed oriented 3-manifold is the
class of that manifold. -/
theorem isYGraphSum_zero_iff (S : Fin 0 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : ClosedManifoldClass →₀ R) :
    IsYGraphSum R S κ x ↔ x = Finsupp.single (ClosedManifoldClass.mk M) 1 := by
  have hemp : ∀ s : Finset (Fin 0), IsEmpty (Σ i : s, Fin (S i).numEdges × Bool) :=
    fun s => ⟨fun p => p.1.1.elim0⟩
  constructor
  · rintro ⟨U, W, -, -, hS, rfl⟩
    have := hemp ∅
    rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul,
      (mk_eq_mk_iff M (W ∅)).2 ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro rfl
    refine ⟨fun i => i.elim0, fun _ => M, fun i => i.elim0, fun i => i.elim0, fun s => ?_, ?_⟩
    · have := hemp s
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]

/-- The alternating sum of a single Y-graph `G` in a closed oriented 3-manifold `M`, with solid
tori `κ 0` around its framed link, is the class of `M` minus the class of a manifold obtained
from `M` by surgery along these solid tori; a single clasper that is not a Y-graph has no
alternating sum. -/
theorem isYGraphSum_one_iff (S : Fin 1 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : ClosedManifoldClass →₀ R) :
    IsYGraphSum R S κ x ↔ (S 0).IsYGraph ∧ (∃ U, (S 0).IsSurgeryTube U (κ 0)) ∧
      ∃ W : BordismB.ClosedOrientedManifold 3,
        Clasper.IsTubeSurgery M.orientation (κ 0) W.orientation ∧
        x = Finsupp.single (ClosedManifoldClass.mk M) 1 -
          Finsupp.single (ClosedManifoldClass.mk W) 1 := by
  let hu : Unique ↥({0} : Finset (Fin 1)) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  have hemp : IsEmpty (Σ i : ((∅ : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  have hre : ∀ W : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery M.orientation (κ 0) W.orientation ↔
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) W.orientation := fun W =>
    Clasper.isTubeSurgery_reindex_iff
      (κ := fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
        κ p.1 p.2)
      (Equiv.uniqueSigma
        (fun i : (({0} : Finset (Fin 1)) : Type) => Fin (S i).numEdges × Bool)).symm
  constructor
  · rintro ⟨U, W, hκ, -, hS, rfl⟩
    refine ⟨(hκ 0).1, ⟨U 0, (hκ 0).2⟩, W {0}, (hre _).2 (hS {0}), ?_⟩
    rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
      (mk_eq_mk_iff M (W ∅)).2 ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro ⟨hG, ⟨U, hκ⟩, W, hS, rfl⟩
    have hS0 : ∀ i : Fin 1, (S i).IsYGraph ∧ (S i).IsSurgeryTube U (κ i) := by
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨hG, hκ⟩
    have key0 : ∀ P : BordismB.ClosedOrientedManifold 3, P = M →
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : ((∅ : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) P.orientation := by
      rintro P rfl
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    have key1 : ∀ P : BordismB.ClosedOrientedManifold 3, P = W →
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) P.orientation := by
      rintro P rfl
      exact (hre _).1 hS
    refine ⟨fun _ => U, fun s => if s = ∅ then M else W, hS0,
      fun i j h => absurd (Subsingleton.elim i j) h, fun s => ?_, ?_⟩
    · have hs : s = ∅ ∨ s = {0} := by
        revert s
        decide
      rcases hs with rfl | rfl
      · exact key0 _ (if_pos rfl)
      · exact key1 _ (if_neg (by decide))
    · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
        pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
      rfl

/-- **The alternating sum depends only on the Y-graphs.**  Two systems of solid tori around the
framed links of the members, each with its own pairwise disjoint neighbourhoods, give the same
alternating sum. -/
theorem isYGraphSum_independent
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ κ' : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) {x y : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) (hy : IsYGraphSum R S κ' y) : x = y := by
  obtain ⟨U, W, hκ, hU, hS, rfl⟩ := hx
  obtain ⟨U', W', hκ', hU', hS', rfl⟩ := hy
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (W s).orientation.Diffeomorphic (W' s).orientation :=
    Clasper.GraphClasper.diffeomorphic_of_isTubeSurgery_family (G := fun i : s => S i)
      (κ := fun i : s => κ i) (κ' := fun i : s => κ' i) (U := fun i : s => U i)
      (U' := fun i : s => U' i) (fun i => (hκ i).2) (fun i => (hκ' i).2)
      (fun i j hij => hU (Subtype.coe_ne_coe.2 hij))
      (fun i j hij => hU' (Subtype.coe_ne_coe.2 hij)) (hS s) (hS' s)
  rw [(mk_eq_mk_iff (W s) (W' s)).2 h]

/-- The alternating sum of one Y-graph is the class of `M` minus the class of any result of
surgery on the Y-graph. -/
theorem IsYGraphSum.eq_sub_of_isSurgeryResult
    {S : Fin 1 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) {N : BordismB.ClosedOrientedManifold 3}
    (hN : (S 0).IsSurgeryResult N.orientation) :
    x = Finsupp.single (ClosedManifoldClass.mk M) 1 -
      Finsupp.single (ClosedManifoldClass.mk N) 1 := by
  obtain ⟨-, ⟨U, hκ⟩, W, hW, rfl⟩ := (isYGraphSum_one_iff R S κ x).1 hx
  obtain ⟨U', κ', hκ', hS'⟩ := hN
  rw [(mk_eq_mk_iff W N).2 (hκ.diffeomorphic hκ' hW hS')]

end Sums

/-! ### Examples -/

/-- Example. The alternating sum of a Y-graph in a homology sphere: surgery on the Y-clasper of
the 3-sphere, along the solid tori of its framed link of six components, gives an integral
homology sphere `N`, and the class of the 3-sphere minus the class of `N` is the alternating sum
of the family with the one member `Clasper.sphereY`. -/
theorem exists_isYGraphSum_sphereY (R : Type*) [CommRing R] :
    ∃ (κ : Fin 1 → Fin Clasper.sphereY.numEdges × Bool → ℝ × ℂ → sphere.carrier)
      (N : BordismB.ClosedOrientedManifold 3), IsIntegralHomologySphere (𝓡 3) N.carrier ∧
      IsYGraphSum R (M := sphere) (fun _ : Fin 1 => Clasper.sphereY) κ
        (Finsupp.single (ClosedManifoldClass.mk sphere) 1 -
          Finsupp.single (ClosedManifoldClass.mk N) 1) := by
  obtain ⟨N, hN, U, κ, hκ, hT⟩ := Clasper.exists_isIntegralHomologySphere_isSurgeryResult_sphereY
  exact ⟨fun _ => κ, N, hN, (isYGraphSum_one_iff R _ _ _).2
    ⟨FiniteTypeSanity.isYGraph_sphereY.1, ⟨U, hκ⟩, N, hT, rfl⟩⟩

/-- Example (a sum computed, in any manifold). Every non-empty closed oriented 3-manifold `M`,
homology sphere or not, contains a Y-graph whose alternating sum is zero: for a Y-graph in a
coordinate ball whose three leaves are unknotted and unlinked, surgery gives `M` back, so the
sum is the class of `M` minus itself. -/
theorem exists_isYGraphSum_eq_zero (R : Type*) [CommRing R]
    (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    ∃ (G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → M.carrier), G.IsYGraph ∧
      IsYGraphSum R (fun _ : Fin 1 => G) (fun _ => κ) 0 := by
  obtain ⟨j, hj, hinj, hor, -⟩ :=
    Clasper.exists_modelEmbedding M.orientation (Classical.arbitrary M.carrier)
  have hint : ∀ x, j x ∈ (𝓡 3).interior M.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hcon : IsConnected ((Clasper.flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map M.orientation
      (∅ : Set M.carrier) j hj hinj hor hint (fun _ => Iff.rfl)).carrier := by
    rw [Clasper.GraphClasper.carrier_map]
    exact Clasper.isConnected_flatY_carrier.image _ hj.continuous.continuousOn
  obtain ⟨U, κ, hκ, hT⟩ := Clasper.isSurgeryResult_map_flatY (oM := M.orientation)
    (γ₀ := ∅) (γ := ∅) (hl := fun _ _ _ => id) (hn := fun _ _ => id) hj hinj hor hint
    (fun _ => Iff.rfl)
  have hY : ((Clasper.flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map M.orientation
      (∅ : Set M.carrier) j hj hinj hor hint (fun _ => Iff.rfl)).IsYGraph :=
    ⟨rfl, rfl, rfl, hcon⟩
  refine ⟨_, κ, hY, (isYGraphSum_one_iff R _ _ _).2 ⟨hY, ⟨U, hκ⟩, M, hT, ?_⟩⟩
  rw [sub_self]

/-- Example (a sum that is not zero).  The Y-clasper of the flat 3-torus, a disc joined by three
bands to three annuli which run around the three circles of the torus, is a Y-graph, and its
alternating sum is not zero.  Surgery along the six solid tori of its framed link gives a closed
oriented 3-manifold `W` whose fundamental group is not commutative; that of the torus is
commutative, so `W` is not homeomorphic to the torus and its class is not the class of the
torus.  Over a non-trivial ring the alternating sum, the class of the torus minus the class of
`W`, is therefore not zero. -/
theorem exists_isYGraphSum_torusY_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    Clasper.TorusY.torusY.IsYGraph ∧
      ∃ (κ : Fin Clasper.TorusY.torusY.numEdges × Bool → ℝ × ℂ → Manifold.FlatTorus 3)
        (W : BordismB.ClosedOrientedManifold 3),
        (∃ (b : W.carrier) (p q : FundamentalGroup W.carrier b), p * q ≠ q * p) ∧
        ¬ Nonempty (W.carrier ≃ₜ Manifold.FlatTorus 3) ∧
        ClosedManifoldClass.mk W ≠
          ClosedManifoldClass.mk InstantonFloer.TorusAxis.closedManifold ∧
        Finsupp.single (ClosedManifoldClass.mk InstantonFloer.TorusAxis.closedManifold) (1 : R) -
            Finsupp.single (ClosedManifoldClass.mk W) 1 ≠ 0 ∧
        IsYGraphSum R (M := InstantonFloer.TorusAxis.closedManifold)
          (fun _ : Fin 1 => Clasper.TorusY.torusY) (fun _ => κ)
          (Finsupp.single (ClosedManifoldClass.mk InstantonFloer.TorusAxis.closedManifold) 1 -
            Finsupp.single (ClosedManifoldClass.mk W) 1) := by
  obtain ⟨c, e, L, T, W, hT, hW, hne⟩ := Clasper.TorusY.exists_isOrientedDehnSurgery_mul_ne_mul
  have hY : Clasper.TorusY.torusY.IsYGraph :=
    ⟨rfl, rfl, rfl, Clasper.TorusY.isConnected_torusY_carrier⟩
  have hnh : ¬ Nonempty (W.carrier ≃ₜ Manifold.FlatTorus 3) := fun ⟨f⟩ => by
    obtain ⟨b, p, q, hpq⟩ := hne
    exact hpq (FundamentalGroup.mul_comm_of_homeomorph f
      (Clasper.TorusY.mul_comm_fundamentalGroup_flatTorus 3) b p q)
  have hmk : ClosedManifoldClass.mk W ≠
      ClosedManifoldClass.mk InstantonFloer.TorusAxis.closedManifold := fun h => by
    obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _).1 h
    exact hnh ⟨f.toHomeomorph⟩
  refine ⟨hY, _, W, hne, hnh, hmk, fun h0 => ?_, (isYGraphSum_one_iff R _ _ _).2
    ⟨hY, ⟨_, Clasper.TorusY.isSurgeryTube_torusY⟩, W, ⟨c, e, L, T, hT, hW⟩, rfl⟩⟩
  exact hmk (Finsupp.single_left_injective (one_ne_zero (α := R)) (sub_eq_zero.1 h0)).symm

/-- Non-example. The empty manifold contains no Y-graph, so the only family of Y-graphs in it is
the empty one, whose alternating sum is the class of the empty manifold. -/
theorem not_isYGraph_of_isEmpty
    (G : Clasper.GraphClasper (BordismB.ClosedOrientedManifold.empty 3).orientation ∅) :
    ¬ G.IsYGraph := fun h => by
  obtain ⟨p, -⟩ := h.2.2.2.nonempty
  exact isEmptyElim p

/-! ### Homology spheres, and `Y_1`-equivalence -/

section HomologySpheres

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- Every manifold in the alternating sum of a family of disjoint Y-graphs in `M` is
`Y_1`-equivalent to `M`; in particular it is an integral homology sphere if `M` is one. -/
theorem IsYGraphSum.exists_yEquivalent
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : ClosedManifoldClass →₀ R}
    (hx : IsYGraphSum R S κ x) :
    ∃ W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3,
      (∀ s, Clasper.YEquivalent 1 M (W s)) ∧
      (∀ s, IsIntegralHomologySphere (𝓡 3) M.carrier ↔
        IsIntegralHomologySphere (𝓡 3) (W s).carrier) ∧
      x = ∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (ClosedManifoldClass.mk (W s)) 1 := by
  obtain ⟨U, W, hS, hU, hT, rfl⟩ := hx
  have hY := FiniteTypeSanity.yEquivalent_of_forall_isTubeSurgery hS hU hT
  exact ⟨W, hY, fun s => (hY s).isIntegralHomologySphere_iff, rfl⟩

/-- **In a homology sphere the alternating sum is the one of the library.**  The alternating
sum `Manifold3.IsYBracket` of a family of Y-graphs in an integral homology sphere, an element
of the free module on the set of homology spheres, becomes the alternating sum among all closed
oriented 3-manifolds when each homology sphere is replaced by its class there. -/
theorem isYGraphSum_mapDomain_of_isYBracket
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {x : HomologySphereClass →₀ R}
    (hx : IsYBracket R S κ x) : IsYGraphSum R S κ (x.mapDomain ofHomologySphere) := by
  obtain ⟨U, W, hW, hS, hU, hT, rfl⟩ := hx
  refine ⟨U, W, hS, hU, hT, ?_⟩
  rw [Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ofHomologySphere_mk]

/-- **In a homology sphere the two alternating sums agree.**  For a family of Y-graphs in an
integral homology sphere, an element `x` of the free module on the set of homology spheres is
the alternating sum of the library exactly when its image is the alternating sum among all
closed oriented 3-manifolds. -/
theorem isYBracket_iff_isYGraphSum (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : HomologySphereClass →₀ R) :
    IsYBracket R S κ x ↔ IsYGraphSum R S κ (x.mapDomain ofHomologySphere) := by
  refine ⟨isYGraphSum_mapDomain_of_isYBracket R, fun hx => ?_⟩
  obtain ⟨U, W, hS, hU, hT, hsum⟩ := hx
  have hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier := fun s =>
    (FiniteTypeSanity.yEquivalent_of_forall_isTubeSurgery hS hU hT s).isIntegralHomologySphere_iff.1
      hM
  refine ⟨U, W, hW, hS, hU, hT, ?_⟩
  apply Finsupp.mapDomain_injective ofHomologySphere_injective
  rw [hsum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, ofHomologySphere_mk]

/-- In a manifold that is not an integral homology sphere the library's alternating sum does not
exist, while the alternating sum among all closed oriented 3-manifolds does: for the empty
family it is the class of the manifold. -/
theorem isYGraphSum_zero_of_not_isIntegralHomologySphere
    (hM : ¬ IsIntegralHomologySphere (𝓡 3) M.carrier)
    (S : Fin 0 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) :
    IsYGraphSum R S κ (Finsupp.single (ClosedManifoldClass.mk M) 1) ∧
      ∀ x : HomologySphereClass →₀ R, ¬ IsYBracket R S κ x :=
  ⟨(isYGraphSum_zero_iff R S κ _).2 rfl,
    fun _ hx => hM (FiniteTypeSanity.isIntegralHomologySphere_of_isYBracket R S κ hx)⟩

end HomologySpheres

end Manifold3.YGraphSumSanity
