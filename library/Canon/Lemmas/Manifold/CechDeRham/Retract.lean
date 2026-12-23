/-
Straight simplices and fine partitions on a retract of Euclidean space.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.Manifold.CechDeRham.Product
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.UniformSpace.Compact

/-!
# Straight simplices of a retract

A closed manifold is a smooth retract of a tube in a Euclidean space.  A tuple of nearby points
spans a straight singular simplex, the retraction of the affine one, and a singular cochain gives
a cochain on tuples.  The passage commutes with the coboundaries and with the cup product on
nearby tuples.

## Main definitions

* `CechDeRham.Retract`: the embedding and the retraction of a tube.
* `CechDeRham.Retract.straight`: the straight simplex of a tuple.
* `CechDeRham.Retract.pull`: the cochain on tuples of a singular cochain.
* `CechDeRham.toSingular`: the singular cochain of a cochain on tuples.

## Main results

* `CechDeRham.Retract.coboundary_pull`, `CechDeRham.Retract.pull_cochainCup`: compatibility on
  nearby tuples.
* `CechDeRham.Retract.exists_forall_dist_straight`: straight simplices of nearby points are small.
* `CechDeRham.Retract.exists_isPartition`: fine finite partitions of unity exist.
-/

open Set Finset CategoryTheory Simplicial Opposite AlgebraicTopology Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

variable {n k : ℕ} {A : Type*} [CommRing A]

/-- An embedding in a Euclidean space with a smooth retraction of a tube round the image. -/
structure Retract (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The dimension of the ambient space. -/
  dim : ℕ
  /-- The embedding. -/
  emb : M → EuclideanSpace ℝ (Fin dim)
  /-- The retraction. -/
  proj : EuclideanSpace ℝ (Fin dim) → M
  /-- The radius of the tube. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The embedding is smooth. -/
  smooth_emb : ContMDiff (𝓡 n) (𝓡 dim) ∞ emb
  /-- The retraction is smooth on the tube. -/
  smooth_proj : ContMDiffOn (𝓡 dim) (𝓡 n) ∞ proj (thickening radius (range emb))
  /-- The retraction is left inverse to the embedding. -/
  proj_emb : ∀ x, proj (emb x) = x

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The singular cochain of a cochain on tuples, by the vertices. -/
def toSingular (c : (Fin (k + 1) → M) → A) : singularCochain M A k :=
  fun σ => c fun i => SingularSimplex.toMap σ (stdSimplex.vertex i)

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- The singular cochain of a coboundary is the coboundary. -/
theorem singularCoboundary_toSingular (c : (Fin (k + 1) → M) → A) :
    singularCoboundary A M A k (toSingular c) = toSingular (coboundary c) := by
  funext σ
  rw [singularCoboundary_apply_eq_sum, toSingular, coboundary]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  refine congrArg c (funext fun j => ?_)
  have h := SingularSimplex.δ_ofMap (SingularSimplex.toMap σ) i
  rw [SingularSimplex.ofMap_toMap] at h
  rw [h, SingularSimplex.toMap_ofMap]
  simp [Fin.removeNth]

namespace Retract

/-- A closed manifold has a retract. -/
theorem nonempty [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] :
    Nonempty (Retract n M) := by
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction (n := n) (M := M)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range hι.continuous).exists_thickening_subset_open hU
    (range_subset_iff.2 hmem)
  exact ⟨⟨N, ι, r, δ, hδ, hι, hr.mono hsub, hinv⟩⟩

variable (R : Retract n M)

/-- The points of a tuple are at distances less than `δ`. -/
def Near (δ : ℝ) {k : ℕ} (v : Fin k → M) : Prop :=
  ∀ i j, dist (R.emb (v i)) (R.emb (v j)) < δ

variable {R}

/-- Nearness is monotone. -/
theorem Near.mono {δ δ' : ℝ} (hδ : δ ≤ δ') {v : Fin k → M} (h : R.Near δ v) : R.Near δ' v :=
  fun i j => (h i j).trans_le hδ

/-- A subtuple of a near tuple is near. -/
theorem Near.comp {δ : ℝ} {l : ℕ} {v : Fin k → M} (h : R.Near δ v) (f : Fin l → Fin k) :
    R.Near δ (v ∘ f) := fun i j => h (f i) (f j)

/-- The embedding is injective. -/
theorem injective (R : Retract n M) : Function.Injective R.emb :=
  fun x y h => by rw [← R.proj_emb x, h, R.proj_emb y]

/-- The affine points of a near tuple lie in the balls round its points. -/
theorem affine_mem_ball {δ : ℝ} {v : Fin (k + 1) → M} (h : R.Near δ v)
    (s : stdSimplex ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    SingularSimplex.affine (R.emb ∘ v) s ∈ ball (R.emb (v i)) δ := by
  rw [SingularSimplex.affine_apply]
  exact (convex_ball _ _).sum_mem (fun j _ => stdSimplex.zero_le s j)
    (stdSimplex.sum_eq_one s) fun j _ => mem_ball.2 (h j i)

/-- The affine points of a near tuple lie in the tube. -/
theorem affine_mem_thickening {v : Fin (k + 1) → M} (h : R.Near R.radius v)
    (s : stdSimplex ℝ (Fin (k + 1))) :
    SingularSimplex.affine (R.emb ∘ v) s ∈ thickening R.radius (range R.emb) :=
  mem_thickening_iff.2 ⟨_, mem_range_self (v 0), mem_ball.1 (affine_mem_ball h s 0)⟩

variable (R)

open Classical in
/-- The straight simplex of a tuple: the retraction of the affine simplex when the points are
near, the constant simplex otherwise. -/
def straight (v : Fin (k + 1) → M) : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌ :=
  if h : R.Near R.radius v then
    SingularSimplex.ofMap ⟨fun s => R.proj (SingularSimplex.affine (R.emb ∘ v) s),
      R.smooth_proj.continuousOn.comp_continuous (SingularSimplex.affine (R.emb ∘ v)).continuous
        fun s => affine_mem_thickening h s⟩
  else SingularSimplex.ofMap (ContinuousMap.const _ (v 0))

/-- The points of a straight simplex. -/
theorem toMap_straight {v : Fin (k + 1) → M} (h : R.Near R.radius v)
    (s : stdSimplex ℝ (Fin (k + 1))) :
    SingularSimplex.toMap (R.straight v) s = R.proj (SingularSimplex.affine (R.emb ∘ v) s) := by
  rw [straight, dif_pos h, SingularSimplex.toMap_ofMap]
  rfl

/-- The vertices of a straight simplex. -/
theorem toMap_straight_vertex {v : Fin (k + 1) → M} (h : R.Near R.radius v) (i : Fin (k + 1)) :
    SingularSimplex.toMap (R.straight v) (stdSimplex.vertex i) = v i := by
  rw [toMap_straight R h, SingularSimplex.affine_apply]
  simp [Pi.single_apply, R.proj_emb]

/-- The faces of a straight simplex are straight. -/
theorem δ_straight {v : Fin (k + 2) → M} (h : R.Near R.radius v) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj (TopCat.of M)).δ i (R.straight v) = R.straight (i.removeNth v) := by
  rw [straight, dif_pos h, SingularSimplex.δ_ofMap]
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.toMap_ofMap, show i.removeNth v = v ∘ i.succAbove from rfl,
    toMap_straight R (h.comp i.succAbove)]
  exact congrArg R.proj (SingularSimplex.affine_map (R.emb ∘ v) i.succAbove s)

/-- The cochain on tuples of a singular cochain. -/
def pull (φ : singularCochain M A k) (v : Fin (k + 1) → M) : A := φ (R.straight v)

/-- The pull is additive. -/
theorem pull_add (φ ψ : singularCochain M A k) : R.pull (φ + ψ) = R.pull φ + R.pull ψ := rfl

/-- The pull commutes with multiples. -/
theorem pull_smul (c : A) (φ : singularCochain M A k) : R.pull (c • φ) = c • R.pull φ := rfl

/-- The pull commutes with the coboundaries on near tuples. -/
theorem coboundary_pull (φ : singularCochain M A k) {v : Fin (k + 2) → M}
    (h : R.Near R.radius v) :
    coboundary (R.pull φ) v = R.pull (singularCoboundary A M A k φ) v := by
  rw [coboundary, pull, singularCoboundary_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ_straight R h, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

omit [CommRing A] in
/-- The pull of the singular cochain of a cochain on tuples is that cochain on near tuples. -/
theorem pull_toSingular (c : (Fin (k + 1) → M) → A) {v : Fin (k + 1) → M}
    (h : R.Near R.radius v) : R.pull (toSingular c) v = c v :=
  congrArg c (funext fun i => toMap_straight_vertex R h i)

/-- The pull of a cup product of two cochains of degree two. -/
theorem pull_cochainCup (φ ψ : singularCochain M A 2) {v : Fin 5 → M}
    (h : R.Near R.radius v) :
    R.pull (cochainCup (LinearMap.mul A A) 2 2 φ ψ) v = cupTwo (R.pull φ) (R.pull ψ) v := by
  have key : ∀ f : ⦋2⦌ ⟶ ⦋4⦌, (TopCat.toSSet.obj (TopCat.of M)).map f.op (R.straight v) =
      R.straight (v ∘ f.toOrderHom) := by
    intro f
    rw [straight, dif_pos h]
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [toMap_straight R (h.comp _)]
    exact congrArg R.proj (SingularSimplex.affine_map (R.emb ∘ v) f.toOrderHom s)
  have hf : v ∘ (frontFace 2 (2 + 2)).toOrderHom = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  have hb : v ∘ (backFace 2 (2 + 2)).toOrderHom = ![v 2, v 3, v 4] := by
    funext i
    fin_cases i <;> rfl
  show φ ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 (2 + 2)).op (R.straight v)) *
      ψ ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 2 (2 + 2)).op (R.straight v)) = _
  rw [key, key, hf, hb]
  rfl

variable [CompactSpace M]

/-- **The retraction of a point near the image is near that point of the image.** -/
theorem exists_forall_dist_proj {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ R.radius ∧
      ∀ x, ∀ z ∈ ball (R.emb x) ε, dist (R.emb (R.proj z)) (R.emb x) < δ := by
  have hc : ∀ p ∈ range R.emb, ContinuousAt (fun q => R.emb (R.proj q)) p := fun p hp =>
    R.smooth_emb.continuous.continuousAt.comp (R.smooth_proj.continuousOn.continuousAt
      (isOpen_thickening.mem_nhds (self_subset_thickening R.radius_pos _ hp)))
  obtain ⟨ε, hε, hεδ⟩ := mem_uniformity_dist.1
    ((isCompact_range R.smooth_emb.continuous).uniformContinuousAt_of_continuousAt _ hc
      (dist_mem_uniformity hδ))
  refine ⟨min ε R.radius, lt_min hε R.radius_pos, min_le_right _ _, fun x z hz => ?_⟩
  have := hεδ (a := R.emb x) (b := z)
    (by rw [dist_comm]; exact (mem_ball.1 hz).trans_le (min_le_left _ _)) (mem_range_self _)
  rw [dist_comm]
  simpa [R.proj_emb] using this

/-- **Straight simplices of nearby points are small.** -/
theorem exists_forall_dist_straight {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ R.radius ∧ ∀ (k : ℕ) (v : Fin (k + 1) → M), R.Near ε v →
      ∀ s i, dist (R.emb (SingularSimplex.toMap (R.straight v) s)) (R.emb (v i)) < δ := by
  obtain ⟨ε, hε, hεR, h⟩ := R.exists_forall_dist_proj hδ
  refine ⟨ε, hε, hεR, fun k v hv s i => ?_⟩
  rw [toMap_straight R (hv.mono hεR)]
  exact h (v i) _ (affine_mem_ball hv s i)

/-- **Fine finite partitions of unity exist.** -/
theorem exists_isPartition [IsManifold (𝓡 n) ∞ M] [T2Space M] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Type) (_ : Fintype A) (p : A → M) (ρ : A → M → ℝ), IsPartition (𝓡 n) ρ ∧
      ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ := by
  have ho : ∀ p : M, IsOpen (R.emb ⁻¹' ball (R.emb p) δ) := fun p =>
    isOpen_ball.preimage R.smooth_emb.continuous
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho
    fun x _ => mem_iUnion.2 ⟨x, mem_ball_self hδ⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun a : t => R.emb ⁻¹' ball (R.emb (a : M)) δ) (fun a => ho a) fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  refine ⟨t, inferInstance, fun a => a, fun a => f a, ⟨fun a => (f a).contMDiff, fun x => ?_⟩,
    fun a x hx => hf a hx⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

omit [CompactSpace M] in
/-- The tuple of centres of the supports round a point is near. -/
theorem near_of_mem_tsupport {A : Type*} {ρ : A → M → ℝ} {p : A → M} {δ : ℝ}
    (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ) {k : ℕ}
    {a : Fin k → A} {x : M} (h : ∀ i, x ∈ tsupport (ρ (a i))) : R.Near (2 * δ) (p ∘ a) :=
  fun i j => by
    calc dist (R.emb (p (a i))) (R.emb (p (a j)))
        ≤ dist (R.emb x) (R.emb (p (a i))) + dist (R.emb x) (R.emb (p (a j))) :=
          dist_triangle_left _ _ _
      _ < 2 * δ := by linarith [hp _ _ (h i), hp _ _ (h j)]

end Retract

end CechDeRham
