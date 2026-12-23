/-
Simplices through given vertices in a box of a half-space chart.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.RelativeCycles
import Canon.Lemmas.Manifold.LocalCohomology.Relative
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Simplices in a box of a chart of a manifold with boundary

A box is a product of convex sets of real numbers.  In the half-space the simplex through given
vertices is taken with the coordinate `0` the square of the affine interpolation of the square
roots: it is polynomial, so smooth on the whole space of weights, it never leaves the half-space,
and it stays in a box with the vertices and on the wall with them.  A simplex in the preimage of a
box under a chart is deformed to the one through its vertices by combinations with smooth
nonnegative weights; the deformation is natural in faces, keeps smooth simplices and keeps
simplices in a part of the boundary which is closed and open in it.

## Main definitions

* `Manifold.DeRhamPeriods.halfSpaceJoin`, `boxSet`, `chartBox`.
* `Manifold.DeRhamPeriods.boxChain`, `vertexChain`, `boxPrism`.

## Main results

* `Manifold.DeRhamPeriods.sbdry_boxChain`, `sbdry_boxPrism`.
* `Manifold.DeRhamPeriods.boxPrism_mem_relSmoothChains`.
-/

open Set Filter SingularSubdivision Finsupp
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

section Model

variable {n : ℕ} [NeZero n] {m k : ℕ}

omit [NeZero n] in
/-- A product of sets of real numbers, in Euclidean space. -/
def boxSet (B : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {z | ∀ i, z i ∈ B i}

omit [NeZero n] in
/-- A box with open sides is open. -/
theorem isOpen_boxSet {B : Fin n → Set ℝ} (hB : ∀ i, IsOpen (B i)) : IsOpen (boxSet B) := by
  rw [show boxSet B = ⋂ i, (fun z : EuclideanSpace ℝ (Fin n) => z i) ⁻¹' B i by
    ext z; simp [boxSet]]
  exact isOpen_iInter_of_finite fun i =>
    (hB i).preimage (PiLp.continuous_apply (p := 2) (fun _ : Fin n => ℝ) i)

omit [NeZero n] in
/-- A box with convex sides is convex. -/
theorem convex_boxSet {B : Fin n → Set ℝ} (hB : ∀ i, Convex ℝ (B i)) : Convex ℝ (boxSet B) :=
  fun x hx y hy a b ha hb hab i => by simpa using hB i (hx i) (hy i) ha hb hab

/-- The simplex through points of the half-space: affine in the coordinates other than `0`, the
square of an affine function in the coordinate `0`. -/
def halfSpaceJoin (p : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if i = 0 then (∑ l, t l * √(p l 0)) ^ 2 else ∑ l, t l * p l i

/-- The coordinates of the simplex. -/
theorem halfSpaceJoin_apply (p : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) (i : Fin n) :
    halfSpaceJoin p t i = if i = 0 then (∑ l, t l * √(p l 0)) ^ 2 else ∑ l, t l * p l i :=
  rfl

/-- The simplex is smooth in the weights. -/
theorem contDiff_halfSpaceJoin (p : Fin m → EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (halfSpaceJoin p) := by
  refine contDiff_piLp' 2 fun i => ?_
  simp only [halfSpaceJoin_apply]
  split_ifs
  · exact (ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).mul contDiff_const).pow 2
  · exact ContDiff.sum fun l _ => (contDiff_apply ℝ ℝ l).mul contDiff_const

/-- The simplex lies in the half-space. -/
theorem halfSpaceJoin_mem_range (p : Fin m → EuclideanSpace ℝ (Fin n)) (t : Fin m → ℝ) :
    halfSpaceJoin p t ∈ range (𝓡∂ n) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) ≤ halfSpaceJoin p t 0
  rw [halfSpaceJoin_apply, if_pos rfl]
  exact sq_nonneg _

/-- The simplex through points of the wall lies on it. -/
theorem halfSpaceJoin_apply_zero {p : Fin m → EuclideanSpace ℝ (Fin n)} (hp : ∀ l, p l 0 = 0)
    (t : Fin m → ℝ) : halfSpaceJoin p t 0 = 0 := by
  simp [halfSpaceJoin_apply, hp]

/-- The simplex through points of a convex box in the half-space stays in the box. -/
theorem halfSpaceJoin_mem_boxSet {B : Fin n → Set ℝ} (hB : ∀ i, Convex ℝ (B i))
    {p : Fin m → EuclideanSpace ℝ (Fin n)} (hp : ∀ l, p l ∈ boxSet B)
    (hp0 : ∀ l, 0 ≤ p l 0) {t : Fin m → ℝ} (ht : t ∈ stdSimplex ℝ (Fin m)) :
    halfSpaceJoin p t ∈ boxSet B := fun i => by
  rw [halfSpaceJoin_apply]
  split_ifs with hi
  · subst hi
    have hJ : Convex ℝ {s : ℝ | 0 ≤ s ∧ s ^ 2 ∈ B 0} :=
      (⟨fun x hx y hy s hs => ⟨hx.1.trans hs.1, (hB 0).ordConnected.out hx.2 hy.2
        ⟨pow_le_pow_left₀ hx.1 hs.1 2, pow_le_pow_left₀ (hx.1.trans hs.1) hs.2 2⟩⟩⟩ :
          OrdConnected {s : ℝ | 0 ≤ s ∧ s ^ 2 ∈ B 0}).convex
    refine (hJ.sum_mem (fun l _ => ht.1 l) ht.2 (z := fun l => √(p l 0)) fun l _ => ?_).2
    exact ⟨Real.sqrt_nonneg _, by rw [Real.sq_sqrt (hp0 l)]; exact hp l 0⟩
  · exact (hB i).sum_mem (fun l _ => ht.1 l) ht.2 fun l _ => hp l i

/-- The simplex on the weights of an affine image of vertices is that through the chosen
points. -/
theorem halfSpaceJoin_affine (p : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (w : Fin (k + 1) → Fin (m + 1)) (t : Splx k) :
    halfSpaceJoin p (SingularSubdivision.affine (vertices m ∘ w) t) = halfSpaceJoin (p ∘ w) t := by
  have h : ∀ g : Fin (m + 1) → ℝ,
      ∑ l, SingularSubdivision.affine (vertices m ∘ w) t l * g l = ∑ j, t j * g (w j) := fun g => by
    simp only [SingularSubdivision.affine_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [vertices, Pi.single_apply]
  refine PiLp.ext fun i => ?_
  simp only [halfSpaceJoin_apply, Function.comp_apply, h (fun l => √(p l 0)), h (fun l => p l i)]

/-- The simplex through one point of the half-space is that point. -/
theorem halfSpaceJoin_one (p : Fin 1 → EuclideanSpace ℝ (Fin n)) (hp : 0 ≤ p 0 0) (t : Splx 0) :
    halfSpaceJoin p t = p 0 := by
  refine PiLp.ext fun i => ?_
  rw [halfSpaceJoin_apply]
  split_ifs with hi
  · subst hi
    simp [Real.sq_sqrt hp]
  · simp

end Model

section Weights

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The combination of two points with the smooth nonnegative weights of `1 - s` and `s`. -/
def weightedMix (s : ℝ) (z w : V) : V :=
  ((1 - s) ^ 2 / ((1 - s) ^ 2 + s ^ 2)) • z + (s ^ 2 / ((1 - s) ^ 2 + s ^ 2)) • w

/-- The sum of the squared weights is positive. -/
theorem weights_pos (s : ℝ) : 0 < (1 - s) ^ 2 + s ^ 2 := by nlinarith

/-- The combination lies in every convex set with the two points. -/
theorem weightedMix_mem {S : Set V} (hS : Convex ℝ S) (s : ℝ) {z w : V} (hz : z ∈ S) (hw : w ∈ S) :
    weightedMix s z w ∈ S := by
  have := weights_pos s
  exact hS hz hw (by positivity) (by positivity) (by rw [← add_div]; exact div_self this.ne')

/-- The combination is smooth in the weight and the points. -/
theorem contDiff_weightedMix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ContDiff ℝ ∞ fun p : ℝ × W × W => weightedMix p.1 p.2.1 p.2.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × W × W => (1 - p.1) ^ 2 :=
    (contDiff_const.sub contDiff_fst).pow 2
  have h2 : ContDiff ℝ ∞ fun p : ℝ × W × W => p.1 ^ 2 := contDiff_fst.pow 2
  exact ((h1.div (h1.add h2) fun p => (weights_pos p.1).ne').smul
    (contDiff_fst.comp contDiff_snd)).add
      ((h2.div (h1.add h2) fun p => (weights_pos p.1).ne').smul (contDiff_snd.comp contDiff_snd))

/-- Continuous weights and points give continuous combinations. -/
theorem continuous_weightedMix {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {s : X → ℝ} {z w : X → W} (hs : Continuous s) (hz : Continuous z)
    (hw : Continuous w) : Continuous fun x => weightedMix (s x) (z x) (w x) :=
  contDiff_weightedMix.continuous.comp (hs.prodMk (hz.prodMk hw))

/-- Smooth weights and points give smooth combinations. -/
theorem contDiffOn_weightedMix {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set X} {s : X → ℝ} {z w : X → W}
    {r : WithTop ℕ∞} (hr : r ≤ ∞) (hs : ContDiffOn ℝ r s S) (hz : ContDiffOn ℝ r z S)
    (hw : ContDiffOn ℝ r w S) :
    ContDiffOn ℝ r (fun x => weightedMix (s x) (z x) (w x)) S :=
  (contDiff_weightedMix.of_le hr).comp_contDiffOn (hs.prodMk (hz.prodMk hw))

/-- At weight zero the combination is the first point. -/
theorem weightedMix_zero (z w : V) : weightedMix 0 z w = z := by simp [weightedMix]

/-- At weight one the combination is the second point. -/
theorem weightedMix_one (z w : V) : weightedMix 1 z w = w := by simp [weightedMix]

end Weights

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} {c : M} {B : Fin n → Set ℝ} {R : Set M}

/-- The part of the domain of a chart over a box. -/
def chartBox (c : M) (B : Fin n → Set ℝ) : Set M :=
  (extChartAt (𝓡∂ n) c).source ∩ extChartAt (𝓡∂ n) c ⁻¹' boxSet B

/-- A box with open convex sides whose trace on the half-space lies in the image of a chart. -/
structure IsChartBox (c : M) (B : Fin n → Set ℝ) : Prop where
  isOpen : ∀ i, IsOpen (B i)
  convex : ∀ i, Convex ℝ (B i)
  subset_target : boxSet B ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) c).target

/-- The preimage of a box is open. -/
theorem IsChartBox.isOpen_chartBox (hB : IsChartBox c B) : IsOpen (chartBox c B) :=
  (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
    (isOpen_boxSet hB.isOpen)

/-- The coordinates of a point over a box lie in the box and in the half-space. -/
theorem coords_mem {x : M} (hx : x ∈ chartBox c B) :
    extChartAt (𝓡∂ n) c x ∈ boxSet B ∩ range (𝓡∂ n) :=
  ⟨hx.2, extChartAt_target_subset_range c ((extChartAt (𝓡∂ n) c).map_source hx.1)⟩

/-- The coordinate `0` of a point over a box is nonnegative. -/
theorem coords_zero_nonneg {x : M} (hx : x ∈ chartBox c B) : 0 ≤ extChartAt (𝓡∂ n) c x 0 := by
  have := (coords_mem hx).2
  rwa [range_modelWithCornersEuclideanHalfSpace] at this

/-- The box and the half-space make a convex set. -/
theorem IsChartBox.convex_inter (hB : IsChartBox c B) :
    Convex ℝ (boxSet B ∩ range (𝓡∂ n)) :=
  (convex_boxSet hB.convex).inter (𝓡∂ n).convex_range

/-- A point of the box in the half-space lifts to the preimage. -/
theorem IsChartBox.symm_mem (hB : IsChartBox c B) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ boxSet B ∩ range (𝓡∂ n)) : (extChartAt (𝓡∂ n) c).symm z ∈ chartBox c B := by
  refine ⟨(extChartAt (𝓡∂ n) c).map_target (hB.subset_target hz), ?_⟩
  rw [mem_preimage, (extChartAt (𝓡∂ n) c).right_inv (hB.subset_target hz)]
  exact hz.1

/-- The simplex through points over a box stays in the box and the half-space. -/
theorem IsChartBox.join_mem (hB : IsChartBox c B) {v : Fin (k + 1) → M}
    (hv : ∀ l, v l ∈ chartBox c B) (t : Splx k) :
    halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ v) t ∈ boxSet B ∩ range (𝓡∂ n) :=
  ⟨halfSpaceJoin_mem_boxSet hB.convex (fun l => (coords_mem (hv l)).1)
    (fun l => coords_zero_nonneg (hv l)) t.2, halfSpaceJoin_mem_range _ _⟩

open Classical in
/-- The simplex through points over a box, or a constant. -/
def boxSimplex (c : M) (B : Fin n → Set ℝ) (v : Fin (k + 1) → M) : C(Splx k, M) :=
  if h : (∀ l, v l ∈ chartBox c B) ∧ Continuous fun t : Splx k =>
      (extChartAt (𝓡∂ n) c).symm (halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ v) t)
  then ⟨_, h.2⟩ else ContinuousMap.const _ (v 0)

/-- The value of the simplex through points over a box. -/
theorem boxSimplex_apply (hB : IsChartBox c B) {v : Fin (k + 1) → M}
    (hv : ∀ l, v l ∈ chartBox c B) (t : Splx k) :
    boxSimplex c B v t =
      (extChartAt (𝓡∂ n) c).symm (halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ v) t) := by
  have h : Continuous fun t : Splx k =>
      (extChartAt (𝓡∂ n) c).symm (halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ v) t) :=
    (continuousOn_extChartAt_symm c).comp_continuous
      ((contDiff_halfSpaceJoin _).continuous.comp continuous_subtype_val)
      fun t => hB.subset_target (hB.join_mem hv t)
  rw [boxSimplex, dif_pos ⟨hv, h⟩]
  rfl

/-- The simplex through points over a box lies over it. -/
theorem range_boxSimplex_subset (hB : IsChartBox c B) {v : Fin (k + 1) → M}
    (hv : ∀ l, v l ∈ chartBox c B) : range (boxSimplex c B v) ⊆ chartBox c B := by
  rintro _ ⟨t, rfl⟩
  rw [boxSimplex_apply hB hv]
  exact hB.symm_mem (hB.join_mem hv t)

/-- The simplex through points over a box is smooth. -/
theorem boxSimplex_mem_smoothMaps [IsManifold (𝓡∂ n) ∞ M] (hB : IsChartBox c B)
    {v : Fin (k + 1) → M} (hv : ∀ l, v l ∈ chartBox c B) :
    boxSimplex c B v ∈ smoothMaps (𝓡∂ n) M k := by
  set Q := halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ v)
  refine ⟨Q ⁻¹' boxSet B, fun t => (extChartAt (𝓡∂ n) c).symm (Q t),
    (isOpen_boxSet hB.isOpen).preimage (contDiff_halfSpaceJoin _).continuous,
    fun t ht => (hB.join_mem hv ⟨t, ht⟩).1, ?_, fun t => (boxSimplex_apply hB hv t).symm⟩
  exact (contMDiffOn_extChartAt_symm c).comp
    (contDiff_halfSpaceJoin _).contMDiff.contMDiffOn
    fun t ht => hB.subset_target ⟨ht, halfSpaceJoin_mem_range _ _⟩

/-- A face of the simplex through points is the simplex through the points of the face. -/
theorem boxSimplex_comp_face (hB : IsChartBox c B) {v : Fin (k + 2) → M}
    (hv : ∀ l, v l ∈ chartBox c B) (i : Fin (k + 2)) :
    (boxSimplex c B v).comp (face k i) = boxSimplex c B (v ∘ i.succAbove) := by
  ext t
  rw [ContinuousMap.comp_apply, boxSimplex_apply hB hv,
    boxSimplex_apply hB (v := v ∘ i.succAbove) fun l => hv _, face_eq_affine,
    halfSpaceJoin_affine]
  rfl

/-- The simplex through one point is the point. -/
theorem boxSimplex_zero (hB : IsChartBox c B) {v : Fin 1 → M} (hv : ∀ l, v l ∈ chartBox c B) :
    boxSimplex c B v = ContinuousMap.const _ (v 0) := by
  ext t
  rw [boxSimplex_apply hB hv,
    halfSpaceJoin_one (extChartAt (𝓡∂ n) c ∘ v) (coords_zero_nonneg (hv 0)) t]
  exact (extChartAt (𝓡∂ n) c).left_inv (hv 0).1

/-- The chain of simplices through the tuples of a chain. -/
def boxChain (c : M) (B : Fin n → Set ℝ) (k : ℕ) :
    TupleComplex.Chain M (k + 1) →ₗ[ℤ] SChain M k :=
  lmapDomain ℤ ℤ (boxSimplex c B)

omit [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The tuples of vertices of the simplices of a chain. -/
def vertexChain (k : ℕ) : SChain M k →ₗ[ℤ] TupleComplex.Chain M (k + 1) :=
  lmapDomain ℤ ℤ fun σ : C(Splx k, M) => σ ∘ vertices k

omit [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The tuples of vertices commute with the boundary. -/
theorem bdry_vertexChain (d : SChain M (k + 1)) :
    TupleComplex.bdry M (k + 1) (vertexChain (k + 1) d) = vertexChain k (sbdry M k d) := by
  suffices h : TupleComplex.bdry M (k + 1) ∘ₗ vertexChain (k + 1) =
      vertexChain (M := M) k ∘ₗ sbdry M k from LinearMap.congr_fun h d
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, vertexChain, lmapDomain_apply, mapDomain_single,
    TupleComplex.bdry_single, sbdry_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (fun w => _ • single w (1 : ℤ)) (funext fun l => congrArg σ ?_)
  rw [face_eq_affine]
  exact (affine_vertex (vertices (k + 1) ∘ i.succAbove) l).symm

omit [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The chains of tuples with all entries in `S`. -/
def tuplesIn (S : Set M) (k : ℕ) : Submodule ℤ (TupleComplex.Chain M k) :=
  supported ℤ ℤ {v | ∀ l, v l ∈ S}

omit [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The tuples of vertices of a chain in `S` lie in `S`. -/
theorem vertexChain_mem {S : Set M} {d : SChain M k} (hd : d ∈ chainsIn S k) :
    vertexChain k d ∈ tuplesIn S (k + 1) := by
  classical
  intro v hv
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
  exact fun l => hd hσ ⟨_, rfl⟩

omit [NeZero n] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The cone on a chain of tuples in `S` from a point of `S` lies in `S`. -/
theorem cone_mem_tuplesIn {S : Set M} {p : M} (hp : p ∈ S) {d : TupleComplex.Chain M k}
    (hd : d ∈ tuplesIn S k) : TupleComplex.cone p k d ∈ tuplesIn S (k + 1) := by
  classical
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
  exact Fin.cases hp (hd hw)

omit [NeZero n] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] in
/-- The tuples in a smaller set are tuples in a larger one. -/
theorem tuplesIn_mono {S T : Set M} (h : S ⊆ T) : tuplesIn S k ≤ tuplesIn T k :=
  supported_mono fun _ hv l => h (hv l)

/-- The simplices through tuples over a box form a smooth chain over it. -/
theorem boxChain_mem_smoothIn [IsManifold (𝓡∂ n) ∞ M] (hB : IsChartBox c B)
    {d : TupleComplex.Chain M (k + 1)} (hd : d ∈ tuplesIn (chartBox c B) (k + 1)) :
    boxChain c B k d ∈ smoothIn (𝓡∂ n) (chartBox c B) k := by
  classical
  constructor <;>
  · intro σ hσ
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    first
      | exact boxSimplex_mem_smoothMaps hB (hd hv)
      | exact range_boxSimplex_subset hB (hd hv)

/-- The simplices through tuples over a box commute with the boundary. -/
theorem sbdry_boxChain (hB : IsChartBox c B) {d : TupleComplex.Chain M (k + 2)}
    (hd : d ∈ tuplesIn (chartBox c B) (k + 2)) :
    sbdry M k (boxChain c B (k + 1) d) = boxChain c B k (TupleComplex.bdry M (k + 1) d) := by
  rw [tuplesIn, supported_eq_span_single] at hd
  refine LinearMap.eqOn_span (f := sbdry M k ∘ₗ boxChain c B (k + 1))
    (g := boxChain c B k ∘ₗ TupleComplex.bdry M (k + 1)) ?_ hd
  rintro _ ⟨v, hv, rfl⟩
  simp only [LinearMap.comp_apply, boxChain, lmapDomain_apply, mapDomain_single,
    TupleComplex.bdry_single, sbdry_single, boxSimplex_comp_face hB hv]
  rw [← lmapDomain_apply ℤ ℤ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, lmapDomain_apply, mapDomain_single]

section Wall

variable [IsManifold (𝓡∂ n) ∞ M] (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRb in
omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A point of `R` over a box has coordinate `0` zero. -/
theorem coords_zero_eq [IsManifold (𝓡∂ n) ∞ M] {x : M} (hx : x ∈ chartBox c B) (hxR : x ∈ R) :
    extChartAt (𝓡∂ n) c x 0 = 0 :=
  (isBoundaryPoint_iff_extChartAt_apply_zero hx.1).1 (hRb hxR)

include hRc hRb hRo in
/-- A point of the wall over a box which meets `R` lifts into `R`. -/
theorem IsChartBox.symm_mem_wall (hB : IsChartBox c B) {x : M} (hx : x ∈ chartBox c B)
    (hxR : x ∈ R) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet B ∩ range (𝓡∂ n))
    (hz0 : z 0 = 0) : (extChartAt (𝓡∂ n) c).symm z ∈ R :=
  LocalCohomology.symm_mem_of_convex hRc hRo hB.convex_inter hB.subset_target (coords_mem hx)
    (coords_zero_eq hRb hx hxR) hz hz0 (by rwa [(extChartAt (𝓡∂ n) c).left_inv hx.1])

include hRc hRb hRo in
/-- The simplex through points of `R` over a box lies in `R`. -/
theorem range_boxSimplex_subset_wall (hB : IsChartBox c B) {v : Fin (k + 1) → M}
    (hv : ∀ l, v l ∈ chartBox c B ∩ R) : range (boxSimplex c B v) ⊆ R := by
  rintro _ ⟨t, rfl⟩
  rw [boxSimplex_apply hB fun l => (hv l).1]
  exact hB.symm_mem_wall hRc hRb hRo (hv 0).1 (hv 0).2 (hB.join_mem (fun l => (hv l).1) t)
    (halfSpaceJoin_apply_zero (fun l => coords_zero_eq hRb (hv l).1 (hv l).2) _)

include hRc hRb hRo in
/-- The simplices through tuples of `R` over a box form a smooth chain in `R`. -/
theorem boxChain_mem_smoothIn_wall (hB : IsChartBox c B) {d : TupleComplex.Chain M (k + 1)}
    (hd : d ∈ tuplesIn (chartBox c B ∩ R) (k + 1)) :
    boxChain c B k d ∈ smoothIn (𝓡∂ n) (chartBox c B ∩ R) k := by
  classical
  have h := boxChain_mem_smoothIn hB (tuplesIn_mono inter_subset_left hd)
  refine ⟨h.1, fun σ hσ => subset_inter (h.2 hσ) ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  exact range_boxSimplex_subset_wall hRc hRb hRo hB (hd hv)

end Wall

section Homotopy

/-- The coordinates of the deformation of a simplex to the one through its vertices, on the
doubled simplex. -/
def boxValue (c : M) (σ : C(Splx k, M)) (x : Splx (k + 1 + k)) : EuclideanSpace ℝ (Fin n) :=
  weightedMix (secondWeight k x) (extChartAt (𝓡∂ n) c (σ (collapse k x)))
    (halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ σ ∘ vertices k) (collapse k x))

open Classical in
/-- The deformation of a simplex over a box to the simplex through its vertices, or a constant. -/
def boxHomotopy (c : M) (B : Fin n → Set ℝ) (k : ℕ) (σ : C(Splx k, M)) :
    C(Splx (k + 1 + k), M) :=
  if h : range σ ⊆ chartBox c B ∧
      Continuous fun x : Splx (k + 1 + k) => (extChartAt (𝓡∂ n) c).symm (boxValue c σ x)
  then ⟨_, h.2⟩ else ContinuousMap.const _ (σ (vertices k 0))

/-- The deformation stays in the box and the half-space. -/
theorem IsChartBox.boxValue_mem (hB : IsChartBox c B) {σ : C(Splx k, M)}
    (hσ : range σ ⊆ chartBox c B) (x : Splx (k + 1 + k)) :
    boxValue c σ x ∈ boxSet B ∩ range (𝓡∂ n) :=
  weightedMix_mem hB.convex_inter _ (coords_mem (hσ ⟨_, rfl⟩))
    (hB.join_mem (fun _ => hσ ⟨_, rfl⟩) _)

/-- The value of the deformation. -/
theorem boxHomotopy_apply (hB : IsChartBox c B) {σ : C(Splx k, M)}
    (hσ : range σ ⊆ chartBox c B) (x : Splx (k + 1 + k)) :
    boxHomotopy c B k σ x = (extChartAt (𝓡∂ n) c).symm (boxValue c σ x) := by
  have hw : Continuous fun x : Splx (k + 1 + k) => secondWeight k x :=
    continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
  have h1 : Continuous fun x : Splx (k + 1 + k) => extChartAt (𝓡∂ n) c (σ (collapse k x)) :=
    (continuousOn_extChartAt (I := 𝓡∂ n) c).comp_continuous
      (σ.continuous.comp (collapse k).continuous) fun x => (hσ ⟨_, rfl⟩).1
  have h2 : Continuous fun x : Splx (k + 1 + k) =>
      halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ σ ∘ vertices k) (collapse k x) :=
    (contDiff_halfSpaceJoin _).continuous.comp
      (continuous_subtype_val.comp (collapse k).continuous)
  have h : Continuous fun x => boxValue (n := n) c σ x := by
    unfold boxValue
    exact continuous_weightedMix hw h1 h2
  have h' : Continuous fun x => (extChartAt (𝓡∂ n) c).symm (boxValue c σ x) :=
    (continuousOn_extChartAt_symm (I := 𝓡∂ n) c).comp_continuous h
      fun x => hB.subset_target (hB.boxValue_mem hσ x)
  rw [boxHomotopy, dif_pos ⟨hσ, h'⟩]
  rfl

/-- The deformation starts at the simplex. -/
theorem boxHomotopy_inl (hB : IsChartBox c B) {σ : C(Splx k, M)} (hσ : range σ ⊆ chartBox c B) :
    (boxHomotopy c B k σ).comp (SingularSubdivision.affine (doubledVertex k ∘ Sum.inl)) = σ := by
  ext t
  rw [ContinuousMap.comp_apply, boxHomotopy_apply hB hσ, boxValue, collapse_affine,
    secondWeight_affine]
  simp only [Function.comp_apply, secondWeight_doubledVertex, Sum.elim_inl, mul_zero,
    Finset.sum_const_zero, weightedMix_zero]
  rw [(extChartAt (𝓡∂ n) c).left_inv (hσ ⟨_, rfl⟩).1]
  exact congrArg σ (affine_vertices t)

/-- The deformation ends at the simplex through the vertices. -/
theorem boxHomotopy_inr (hB : IsChartBox c B) {σ : C(Splx k, M)} (hσ : range σ ⊆ chartBox c B) :
    (boxHomotopy c B k σ).comp (SingularSubdivision.affine (doubledVertex k ∘ Sum.inr)) =
      boxSimplex c B (σ ∘ vertices k) := by
  ext t
  have ht : ∑ i, t i = 1 := t.2.2
  rw [ContinuousMap.comp_apply, boxHomotopy_apply hB hσ, boxValue, collapse_affine,
    secondWeight_affine, boxSimplex_apply hB (v := σ ∘ vertices k) fun l => hσ ⟨_, rfl⟩]
  simp only [Function.comp_apply, secondWeight_doubledVertex, Sum.elim_inr, mul_one, ht,
    weightedMix_one]
  refine congrArg (fun x : Splx k =>
    (extChartAt (𝓡∂ n) c).symm (halfSpaceJoin (extChartAt (𝓡∂ n) c ∘ σ ∘ vertices k) x)) ?_
  exact affine_vertices t

/-- The deformation is natural in faces. -/
theorem boxHomotopy_face (hB : IsChartBox c B) {σ : C(Splx (k + 1), M)}
    (hσ : range σ ⊆ chartBox c B) (i : Fin (k + 2)) :
    (boxHomotopy c B (k + 1) σ).comp (doubledFace k i) =
      boxHomotopy c B k (σ.comp (face k i)) := by
  ext x
  rw [ContinuousMap.comp_apply, boxHomotopy_apply hB hσ,
    boxHomotopy_apply hB (σ := σ.comp (face k i)) (SingularSubdivision.range_comp_subset hσ _)]
  have hv : σ.comp (face k i) ∘ vertices k = (σ ∘ vertices (k + 1)) ∘ i.succAbove :=
    funext fun j => congrArg σ (by rw [face_eq_affine]; exact affine_vertex _ _)
  simp only [boxValue, secondWeight_doubledFace, collapse_doubledFace, hv]
  rw [face_eq_affine, halfSpaceJoin_affine]
  rfl

/-- The deformation of a simplex over a box stays over it. -/
theorem range_boxHomotopy_subset (hB : IsChartBox c B) {σ : C(Splx k, M)}
    (hσ : range σ ⊆ chartBox c B) : range (boxHomotopy c B k σ) ⊆ chartBox c B := by
  rintro _ ⟨x, rfl⟩
  rw [boxHomotopy_apply hB hσ]
  exact hB.symm_mem (hB.boxValue_mem hσ x)

variable [IsManifold (𝓡∂ n) ∞ M]

/-- The deformation of a simplex of class `r` is of class `r`. -/
theorem boxHomotopy_mem_smoothMapsOfClass {r : WithTop ℕ∞} (hr : r ≤ ∞) (hB : IsChartBox c B)
    {σ : C(Splx k, M)} (hσ : range σ ⊆ chartBox c B)
    (hs : σ ∈ smoothMapsOfClass (𝓡∂ n) M r k) :
    boxHomotopy c B k σ ∈ smoothMapsOfClass (𝓡∂ n) M r (k + 1 + k) := by
  obtain ⟨U, g, hU, hsub, hg, hgσ⟩ := hs
  set e := extChartAt (𝓡∂ n) c
  let L : (Fin (k + 1 + k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x l =>
    ∑ i, x i * vertices k
      (Sum.elim id id ((finSumFinEquiv (m := k + 1) (n := k + 1)).symm i)) l
  have hL : ContDiff ℝ ∞ L :=
    contDiff_pi.2 fun l => ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  have hw : ContDiff ℝ ∞ (secondWeight k) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const
  let D := L ⁻¹' U ∩ (g ∘ L) ⁻¹' chartBox c B
  have hgL : ContMDiffOn 𝓘(ℝ, Fin (k + 1 + k + 1) → ℝ) (𝓡∂ n) r (g ∘ L) (L ⁻¹' U) :=
    hg.comp (hL.of_le hr).contMDiff.contMDiffOn fun _ h => h
  have hD : IsOpen D :=
    hgL.continuousOn.isOpen_inter_preimage (hU.preimage hL.continuous) hB.isOpen_chartBox
  let G : (Fin (k + 1 + k + 1) → ℝ) → EuclideanSpace ℝ (Fin n) := fun x =>
    weightedMix (secondWeight k x) (e (g (L x))) (halfSpaceJoin (e ∘ σ ∘ vertices k) (L x))
  have he : ContMDiffOn 𝓘(ℝ, Fin (k + 1 + k + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      (e ∘ (g ∘ L)) D :=
    ((contMDiffOn_extChartAt (I := 𝓡∂ n) (x := c)).of_le hr).comp (hgL.mono inter_subset_left)
      fun x hx =>
      extChartAt_source (𝓡∂ n) c ▸ hx.2.1
  have heg : ContDiffOn ℝ r (e ∘ (g ∘ L)) D := he.contDiffOn
  have hQ : ContDiffOn ℝ r (halfSpaceJoin (e ∘ σ ∘ vertices k) ∘ L) D :=
    (((contDiff_halfSpaceJoin _).comp hL).of_le hr).contDiffOn
  have hG : ContDiffOn ℝ r G D := contDiffOn_weightedMix hr (hw.of_le hr).contDiffOn heg hQ
  refine ⟨D ∩ G ⁻¹' boxSet B, fun x => e.symm (G x),
    hG.continuousOn.isOpen_inter_preimage hD (isOpen_boxSet hB.isOpen), fun x hx => ?_, ?_,
    fun x => ?_⟩
  · have hxg : g (L x) = σ (collapse k ⟨x, hx⟩) := hgσ (collapse k ⟨x, hx⟩)
    refine ⟨⟨hsub (collapse k ⟨x, hx⟩).2, ?_⟩, ?_⟩
    · show g (L x) ∈ chartBox c B
      rw [hxg]
      exact hσ ⟨_, rfl⟩
    · show G x ∈ boxSet B
      simp only [G, hxg]
      exact (hB.boxValue_mem hσ ⟨x, hx⟩).1
  · refine ((contMDiffOn_extChartAt_symm c).of_le hr).comp (hG.mono inter_subset_left).contMDiffOn
      fun x hx => hB.subset_target ⟨hx.2, weightedMix_mem (𝓡∂ n).convex_range _
        (coords_mem hx.1.2).2 (halfSpaceJoin_mem_range _ _)⟩
  · rw [boxHomotopy_apply hB hσ]
    have hxg : g (L x.1) = σ (collapse k x) := hgσ (collapse k x)
    show e.symm (G x.1) = e.symm (boxValue c σ x)
    simp only [G, hxg]
    rfl

/-- The deformation of a smooth simplex is smooth. -/
theorem boxHomotopy_mem_smoothMaps (hB : IsChartBox c B) {σ : C(Splx k, M)}
    (hσ : range σ ⊆ chartBox c B) (hs : σ ∈ smoothMaps (𝓡∂ n) M k) :
    boxHomotopy c B k σ ∈ smoothMaps (𝓡∂ n) M (k + 1 + k) :=
  boxHomotopy_mem_smoothMapsOfClass le_rfl hB hσ hs

/-- The prism of the deformation. -/
def boxPrism (c : M) (B : Fin n → Set ℝ) (k : ℕ) : SChain M k →ₗ[ℤ] SChain M (k + 1) :=
  prismChain (boxHomotopy c B) k

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- **The deformation of a chain over a box to the chain through its vertices.** -/
theorem sbdry_boxPrism (hB : IsChartBox c B) {d : SChain M (k + 1)}
    (hd : d ∈ chainsIn (chartBox c B) (k + 1)) :
    sbdry M (k + 1) (boxPrism c B (k + 1) d) + boxPrism c B k (sbdry M k d) =
      boxChain c B (k + 1) (vertexChain (k + 1) d) - d := by
  rw [boxPrism, boxPrism, sbdry_prismChain k fun σ hσ =>
    ⟨boxHomotopy_inl hB (hd hσ), fun i => boxHomotopy_face hB (hd hσ) i⟩]
  congr 1
  rw [chainsIn, supported_eq_span_single] at hd
  refine LinearMap.eqOn_span (f := moveChain (boxHomotopy c B) (k + 1))
    (g := boxChain c B (k + 1) ∘ₗ vertexChain (k + 1)) ?_ hd
  rintro _ ⟨σ, hσ, rfl⟩
  simp only [LinearMap.comp_apply, moveChain, linearCombination_single, one_smul, boxChain,
    vertexChain, lmapDomain_apply, mapDomain_single, boxHomotopy_inr hB hσ]

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The simplices of the prism lie in a set with the deformations. -/
theorem boxPrism_mem_supported {S : Set C(Splx (k + 1), M)} {d : SChain M k}
    (h : ∀ σ ∈ d.support, ∀ w, (boxHomotopy c B k σ).comp (SingularSubdivision.affine w) ∈ S) :
    boxPrism c B k d ∈ supported ℤ ℤ S := by
  classical
  rw [← d.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [← Finsupp.smul_single_one σ (d σ), map_smul]
  refine Submodule.smul_mem _ _ fun τ hτ => ?_
  simp only [boxPrism, prismChain, linearCombination_single, one_smul] at hτ
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact h σ hσ w

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The prism keeps the chains over the box. -/
theorem boxPrism_mem_chainsIn (hB : IsChartBox c B) {d : SChain M k}
    (hd : d ∈ chainsIn (chartBox c B) k) : boxPrism c B k d ∈ chainsIn (chartBox c B) (k + 1) :=
  boxPrism_mem_supported fun _ hσ _ =>
    SingularSubdivision.range_comp_subset (range_boxHomotopy_subset hB (hd hσ)) _

/-- The prism keeps the smooth chains over the box. -/
theorem boxPrism_mem_smoothIn (hB : IsChartBox c B) {d : SChain M k}
    (hd : d ∈ smoothIn (𝓡∂ n) (chartBox c B) k) :
    boxPrism c B k d ∈ smoothIn (𝓡∂ n) (chartBox c B) (k + 1) :=
  ⟨boxPrism_mem_supported fun _ hσ w => comp_affine_mem_smoothMaps
    (boxHomotopy_mem_smoothMaps hB (hd.2 hσ) (hd.1 hσ)) w, boxPrism_mem_chainsIn hB hd.2⟩

variable (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo

/-- The deformation of a simplex in `R` over a box stays in `R`. -/
theorem range_boxHomotopy_subset_wall (hB : IsChartBox c B) {σ : C(Splx k, M)}
    (hσ : range σ ⊆ chartBox c B) (hσR : range σ ⊆ R) : range (boxHomotopy c B k σ) ⊆ R := by
  rintro _ ⟨x, rfl⟩
  rw [boxHomotopy_apply hB hσ]
  have h0 : ∀ y, extChartAt (𝓡∂ n) c (σ y) 0 = 0 := fun y =>
    coords_zero_eq hRb (hσ ⟨y, rfl⟩) (hσR ⟨y, rfl⟩)
  refine hB.symm_mem_wall hRc hRb hRo (hσ ⟨vertices k 0, rfl⟩) (hσR ⟨_, rfl⟩)
    (hB.boxValue_mem hσ x) ?_
  have h1 := halfSpaceJoin_apply_zero (p := extChartAt (𝓡∂ n) c ∘ σ ∘ vertices k) (fun _ => h0 _)
    (collapse k x)
  simp only [boxValue, weightedMix, PiLp.add_apply, PiLp.smul_apply, h0, h1, smul_zero, add_zero]

/-- The prism keeps the chains in `R` over the box. -/
theorem boxPrism_mem_wall (hB : IsChartBox c B) {d : SChain M k}
    (hd : d ∈ chainsIn (chartBox c B ∩ R) k) :
    boxPrism c B k d ∈ chainsIn (chartBox c B ∩ R) (k + 1) :=
  boxPrism_mem_supported fun _ hσ _ => SingularSubdivision.range_comp_subset
    (subset_inter (range_boxHomotopy_subset hB ((hd hσ).trans inter_subset_left))
      (range_boxHomotopy_subset_wall hRc hRb hRo hB ((hd hσ).trans inter_subset_left)
        ((hd hσ).trans inter_subset_right))) _

/-- The prism keeps the chains over the box which are smooth relative to `R`. -/
theorem boxPrism_mem_relSmoothChains (hB : IsChartBox c B) {d : SChain M k}
    (hd : d ∈ chainsIn (chartBox c B) k) (hdR : d ∈ relSmoothChains (𝓡∂ n) R k) :
    boxPrism c B k d ∈ relSmoothChains (𝓡∂ n) R (k + 1) :=
  boxPrism_mem_supported fun _ hσ w => (hdR hσ).imp
    (fun h => comp_affine_mem_smoothMaps (boxHomotopy_mem_smoothMaps hB (hd hσ) h) w)
    fun h => SingularSubdivision.range_comp_subset
      (range_boxHomotopy_subset_wall hRc hRb hRo hB (hd hσ) h) _

end Homotopy

end Manifold.DeRhamPeriods
