/-
Clusters of generators of a complex with levels.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Perturbation
import Canon.Lemmas.MonopoleFloer.Levels.Basic
import Canon.Lemmas.MonopoleFloer.Levels.ClusterReduction

/-!
# Clusters of generators

The generators of a monopole complex of levels at most `a` may form clusters. The differential of a
generator lies in its cluster and in clusters of smaller levels. If each cluster has the homology of
one generator, the complex is homotopy equivalent to one with a single generator for each cluster.

## Main definitions

* `MonopoleFloer.LevelComplex.IsClustered A d S a η K lab deg`: the generators of `K` form clusters.
* `MonopoleFloer.LevelComplex.IsReduction A a d K lab D I P H`: maps between the complex `K` and a
  smaller one with the differential `D`.

## Main result

* `MonopoleFloer.LevelComplex.IsClustered.exists_isReduction`: one generator for each cluster.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} {Λ : Type} [CommRing R] {A : Λ → ℝ} {a η : ℝ} {d : Λ → ZMod N}
  {S : Set ℤ} {K : LevelComplex N R} {lab : K.Generator → Λ} {deg : K.Generator → ℤ}

/-- The generators of the complex `K` of levels at most `a` form clusters: `lab x` is the cluster of
`x`, and `deg x` is its degree there. The clusters have an action `A` and a degree `d`. The
differential leads from a cluster to itself and to those of smaller action, and on the way to them
the degrees in the clusters do not fall. -/
structure IsClustered (A : Λ → ℝ) (d : Λ → ZMod N) (S : Set ℤ) (a η : ℝ) (K : LevelComplex N R)
    (lab : K.Generator → Λ) (deg : K.Generator → ℤ) : Prop where
  degree_eq {x} (hx : A (lab x) ≤ a) : K.degree x = d (lab x) + deg x
  abs_level_sub_le {x} (hx : A (lab x) ≤ a) {k} (hk : k ∈ S) (h : K.degree x = k) :
    |K.level x k - A (lab x)| ≤ η
  lt_level {x} (hx : a < A (lab x)) {k} (hk : k ∈ S) (h : K.degree x = k) : a < K.level x k
  isClusterMap : IsClusterMap A a lab deg lab deg (-1) K.differential

/-- The degrees of the smaller complex. -/
def reducedDegree (A : Λ → ℝ) (a : ℝ) (d : Λ → ZMod N) (K : LevelComplex N R)
    (lab : K.Generator → Λ) : ReducedGenerator A a lab → ZMod N :=
  Sum.elim (fun l => d l) fun x => K.degree x

section Degrees

variable {i : Λ → K.Generator →₀ R} {p : Λ → (K.Generator →₀ R) →ₗ[R] R}
  {h : Λ → Module.End R (K.Generator →₀ R)} {κ : ZMod N}

/-- The rest of the differential lowers degrees by one. -/
theorem sub_clusterDifferential_mem_degree {v : K.Generator →₀ R}
    (hv : v ∈ supported R R {x | K.degree x = κ}) :
    (K.differential - clusterDifferential A a lab K.differential) v ∈
      supported R R {x | K.degree x = κ - 1} := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain rfl : K.degree x = κ := hx
  refine sub_mem (K.differential_mem x) ?_
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · rw [clusterDifferential_apply h1 (single_mem_supported R 1 rfl)]
    intro y hy
    refine K.differential_mem x (mem_support_iff.2 fun h2 => mem_support_iff.1 hy ?_)
    obtain h3 | h3 := eq_or_ne (lab y) (lab x)
    · rw [innerPart_single_apply h3, h2]
    · exact innerPart_single_apply_of_ne h3
  · rw [clusterDifferential_single_of_lt h1]
    exact zero_mem _

variable (hK : IsClustered A d S a η K lab deg)
  (hc : ∀ l, A l ≤ a → IsClusterContraction lab deg K.differential l (i l) (p l) (h l))
include hK hc

/-- The homotopy of the clusters raises degrees by one. -/
theorem clusterHomotopy_mem_degree {v : K.Generator →₀ R}
    (hv : v ∈ supported R R {x | K.degree x = κ}) :
    clusterHomotopy A a lab h v ∈ supported R R {x | K.degree x = κ + 1} := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain rfl : K.degree x = κ := hx
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · refine supported_mono ?_ (clusterHomotopy_single hc h1)
    rintro y ⟨hy, hy'⟩
    change K.degree y = K.degree x + 1
    rw [hK.degree_eq h1, hK.degree_eq (hy ▸ h1), hy, hy', Int.cast_add, Int.cast_one, add_assoc]
  · rw [clusterHomotopy_single_of_lt h1]
    exact zero_mem _

/-- The inclusion keeps degrees. -/
theorem clusterInclusion_mem_degree {v : ReducedGenerator A a lab →₀ R}
    (hv : v ∈ supported R R {x | reducedDegree A a d K lab x = κ}) :
    clusterInclusion A a lab i v ∈ supported R R {x | K.degree x = κ} := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain rfl : reducedDegree A a d K lab x = κ := hx
  obtain l | x := x
  · rw [clusterInclusion_inl]
    intro y hy
    obtain ⟨h1, h2⟩ := (hc l l.2).chain_apply (mem_support_iff.1 hy)
    change K.degree y = d l
    rw [hK.degree_eq (h1 ▸ l.2), h1, h2, Int.cast_zero, add_zero]
  · rw [clusterInclusion_inr]
    exact single_mem_supported R 1 rfl

/-- The projection keeps degrees. -/
theorem clusterProjection_mem_degree {v : K.Generator →₀ R}
    (hv : v ∈ supported R R {x | K.degree x = κ}) :
    clusterProjection A a lab p v ∈ supported R R {x | reducedDegree A a d K lab x = κ} := by
  refine map_mem_supported (fun x hx => ?_) hv
  obtain rfl : K.degree x = κ := hx
  obtain h1 | h1 := le_or_gt (A (lab x)) a
  · rw [clusterProjection_apply h1 (single_mem_supported R 1 rfl)]
    obtain h2 | h2 := eq_or_ne (p (lab x) (single x 1)) 0
    · rw [h2, single_zero]
      exact zero_mem _
    · refine single_mem_supported R _ ?_
      change d (lab x) = K.degree x
      rw [hK.degree_eq h1, ((hc _ h1).functional_single h2).2, Int.cast_zero, add_zero]
  · rw [clusterProjection_single_of_lt h1]
    exact single_mem_supported R 1 rfl

end Degrees

/-- The maps `I` and `P` are homotopy equivalences between the complex `K` and a smaller one with
the differential `D`, which has one generator for each cluster. They change the generators of large
action by chains of smaller action only, and they do not raise the action of the clusters. -/
structure IsReduction (A : Λ → ℝ) (a : ℝ) (d : Λ → ZMod N) (K : LevelComplex N R)
    (lab : K.Generator → Λ) (D : Module.End R (ReducedGenerator A a lab →₀ R))
    (I : (ReducedGenerator A a lab →₀ R) →ₗ[R] (K.Generator →₀ R))
    (P : (K.Generator →₀ R) →ₗ[R] (ReducedGenerator A a lab →₀ R))
    (H : Module.End R (K.Generator →₀ R)) : Prop where
  comp_self : D ∘ₗ D = 0
  differential_comp_inclusion : K.differential ∘ₗ I = I ∘ₗ D
  projection_comp_differential : P ∘ₗ K.differential = D ∘ₗ P
  inclusion_comp_projection : I ∘ₗ P - .id = K.differential ∘ₗ H + H ∘ₗ K.differential
  projection_comp_inclusion : P ∘ₗ I - .id = D ∘ₗ (P ∘ₗ H ∘ₗ I) + (P ∘ₗ H ∘ₗ I) ∘ₗ D
  differential_single (q : ReducedGenerator A a lab) : D (single q 1) ∈
    supported R R {r | reducedDegree A a d K lab r = reducedDegree A a d K lab q - 1}
  differential_inl (l : {l // A l ≤ a}) : D (single (.inl l) 1) ∈
    supported R R (Sum.inl '' {m : {l // A l ≤ a} | A m ≤ A l})
  inclusion_inl (l : {l // A l ≤ a}) : I (single (.inl l) 1) ∈
    supported R R {x | K.degree x = d l ∧ A (lab x) ≤ A l}
  inclusion_inr (x : {x // a < A (lab x)}) : I (single (.inr x) 1) - single x.1 1 ∈
    supported R R {y | K.degree y = K.degree x ∧ A (lab y) ≤ a}
  projection_of_le {x} (hx : A (lab x) ≤ a) : P (single x 1) ∈
    supported R R {q | ∃ l : {l // A l ≤ a}, .inl l = q ∧ d l = K.degree x ∧ A l ≤ A (lab x)}
  projection_of_lt {x} (hx : a < A (lab x)) : P (single x 1) = single (.inr ⟨x, hx⟩) 1
  homotopy_of_le {x} (hx : A (lab x) ≤ a) : H (single x 1) ∈
    supported R R {y | K.degree y = K.degree x + 1 ∧ A (lab y) ≤ A (lab x)}
  homotopy_of_lt {x} (hx : a < A (lab x)) : H (single x 1) = 0

/-- The projection does not raise the action of chains of small action. -/
theorem IsReduction.projection_mem_of_le {D I P H} (hr : IsReduction A a d K lab D I P H) {b : ℝ}
    (hb : b ≤ a) {v : K.Generator →₀ R} (hv : v ∈ supported R R {x | A (lab x) ≤ b}) :
    P v ∈ supported R R (Sum.inl '' {l : {l // A l ≤ a} | A l ≤ b}) := by
  refine map_mem_supported (fun x hx => ?_) hv
  refine supported_mono ?_ (hr.projection_of_le (le_trans hx hb))
  rintro _ ⟨l, rfl, -, hl⟩
  exact ⟨l, hl.trans hx, rfl⟩

/-- **One generator for each cluster.** If each cluster has the homology of one generator, there is
a homotopy equivalence to a smaller complex. The matrix of its differential is given by the chains
and functionals of the clusters, and so are those of maps that do not raise the action and do not
lower the degrees in the clusters. -/
theorem IsClustered.exists_isReduction {i : Λ → K.Generator →₀ R}
    {p : Λ → (K.Generator →₀ R) →ₗ[R] R} {h : Λ → Module.End R (K.Generator →₀ R)}
    (hK : IsClustered A d S a η K lab deg) (hA : {l | A l ≤ a}.Finite)
    (hc : ∀ l, A l ≤ a → IsClusterContraction lab deg K.differential l (i l) (p l) (h l)) :
    ∃ D I P H, IsReduction A a d K lab D I P H ∧ ∀ l m,
      D (single (.inl l) 1) (.inl m) = p m (K.differential (i l)) ∧
      ∀ X : Module.End R (K.Generator →₀ R), (∀ x, A (lab x) ≤ a → ∀ y, X (single x 1) y ≠ 0 →
        A (lab y) ≤ A (lab x) ∧ deg x ≤ deg y) →
          P (X (I (single (.inl l) 1))) (.inl m) = p m (X (i l)) := by
  have h0 : K.differential ∘ₗ K.differential = 0 := LinearMap.ext K.differential_differential
  obtain ⟨B, hB, hB', hBW⟩ :=
    exists_inverse_one_sub (isNilpotent_clusterHomotopy_mul hc hK.isClusterMap hA)
  obtain ⟨hDI, hPD, hIP⟩ := comp_eq_of_changed_differential
    (clusterDifferential_comp_self hK.isClusterMap h0) h0
    (clusterDifferential_comp_inclusion hc) (clusterProjection_comp_differential hc)
    (clusterInclusion_comp_projection hc) hB hB'
  -- the change of the differential
  have hT {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :=
    sub_clusterDifferential_mem hK.isClusterMap hb hv
  have hT' {κ v} (hv : v ∈ supported R R {x | K.degree x = κ}) :=
    sub_clusterDifferential_mem_degree (A := A) (a := a) (lab := lab) hv
  have hTi (l : {l // A l ≤ a}) : clusterProjection A a lab p
      ((K.differential - clusterDifferential A a lab K.differential) (i l)) =
        clusterProjection A a lab p (K.differential (i l)) := by
    rw [LinearMap.sub_apply, map_sub, sub_eq_self]
    exact congr($(clusterProjection_comp_differential hc) (i l))
  generalize K.differential - clusterDifferential A a lab K.differential = T at *
  have hlow (x : K.Generator) : single x 1 ∈ lowerChains R A lab deg (A (lab x)) (deg x) :=
    single_mem_supported R 1 ⟨le_rfl, le_rfl⟩
  -- the inverse of `1 - h T`
  have hB1 {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :
      B v - v ∈ lowerChains R A lab deg b (j + 1) := by
    refine hBW _ (fun v hv => ?_) v (clusterHomotopy_mem_lowerChains hc hb (hT hb hv))
    refine supported_mono ?_ (clusterHomotopy_mem_lowerChains hc hb (hT hb hv))
    exact fun x hx => ⟨hx.1, (lt_add_one _).le.trans hx.2⟩
  have hB2 {κ v} (hv : v ∈ supported R R {x | K.degree x = κ}) : B v - v ∈
      supported R R {x | K.degree x = κ} ⊓ supported R R {x | A (lab x) ≤ a} := by
    have h1 {v} (hv : v ∈ supported R R {x | K.degree x = κ}) :
        clusterHomotopy A a lab h (T v) ∈
          supported R R {x | K.degree x = κ} ⊓ supported R R {x | A (lab x) ≤ a} :=
      ⟨sub_add_cancel κ 1 ▸ clusterHomotopy_mem_degree hK hc (hT' hv), clusterHomotopy_mem hc _⟩
    exact hBW _ (fun v hv => h1 hv.1) v (h1 hv)
  have hB3 {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :
      B v ∈ lowerChains R A lab deg b j := by
    rw [← sub_add_cancel (B v) v]
    refine add_mem (supported_mono ?_ (hB1 hb hv)) hv
    exact fun x hx => ⟨hx.1, (lt_add_one _).le.trans hx.2⟩
  -- the inclusion
  have hi (l : {l // A l ≤ a}) : i l ∈ lowerChains R A lab deg (A l) 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := (hc l l.2).chain_apply (mem_support_iff.1 hx)
    exact ⟨(congrArg A h1).le, h2.ge⟩
  have hI1 (l : {l // A l ≤ a}) : (B ∘ₗ clusterInclusion A a lab i) (single (.inl l) 1) - i l ∈
      lowerChains R A lab deg (A l) 1 := by
    rw [LinearMap.comp_apply, clusterInclusion_inl]
    exact hB1 l.2 (hi l)
  have hI0 (l : {l // A l ≤ a}) : (B ∘ₗ clusterInclusion A a lab i) (single (.inl l) 1) ∈
      lowerChains R A lab deg (A l) 0 := by
    rw [LinearMap.comp_apply, clusterInclusion_inl]
    exact hB3 l.2 (hi l)
  have hI2 (x : {x // a < A (lab x)}) :
      (B ∘ₗ clusterInclusion A a lab i) (single (.inr x) 1) - single x.1 1 ∈
        supported R R {y | K.degree y = K.degree x} ⊓ supported R R {y | A (lab y) ≤ a} := by
    rw [LinearMap.comp_apply, clusterInclusion_inr]
    exact hB2 (single_mem_supported R 1 rfl)
  have hI3 {κ v} (hv : v ∈ supported R R {x | reducedDegree A a d K lab x = κ}) :
      (B ∘ₗ clusterInclusion A a lab i) v ∈ supported R R {x | K.degree x = κ} := by
    have h1 := clusterInclusion_mem_degree hK hc hv
    rw [LinearMap.comp_apply, ← sub_add_cancel (B _) (clusterInclusion A a lab i v)]
    exact add_mem (hB2 h1).1 h1
  generalize B ∘ₗ clusterInclusion A a lab i = I at *
  -- the homotopy
  have hH1 {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :
      (B * clusterHomotopy A a lab h) v ∈ lowerChains R A lab deg b (j + 1) :=
    hB3 hb (clusterHomotopy_mem_lowerChains hc hb hv)
  have hH2 {x} (hx : a < A (lab x)) : (B * clusterHomotopy A a lab h) (single x 1) = 0 := by
    rw [Module.End.mul_apply, clusterHomotopy_single_of_lt hx, map_zero]
  have hH3 {κ v} (hv : v ∈ supported R R {x | K.degree x = κ}) :
      (B * clusterHomotopy A a lab h) v ∈ supported R R {x | K.degree x = κ + 1} := by
    have h1 := clusterHomotopy_mem_degree hK hc hv
    rw [Module.End.mul_apply, ← sub_add_cancel (B _) (clusterHomotopy A a lab h v)]
    exact add_mem (hB2 h1).1 h1
  generalize B * clusterHomotopy A a lab h = H at *
  -- the projection
  have hp {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :
      clusterProjection A a lab p v ∈
        supported R R (Sum.inl '' {l : {l // A l ≤ a} | A l ≤ b}) := by
    refine map_mem_supported (fun x hx => ?_) hv
    rw [clusterProjection_apply (hx.1.trans hb) (single_mem_supported R 1 rfl)]
    exact single_mem_supported R _ (Set.mem_image_of_mem _ hx.1)
  have hP1 {b} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b 0) :
      (clusterProjection A a lab p ∘ₗ (1 + T * H)) v = clusterProjection A a lab p v := by
    have h1 : clusterProjection A a lab p (T (H v)) = 0 :=
      clusterProjection_eq_zero hc hb (hT hb (hH1 hb hv))
    rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, Module.End.mul_apply, h1, add_zero,
      Module.End.one_apply]
  have hP2 {b j} (hb : b ≤ a) {v} (hv : v ∈ lowerChains R A lab deg b j) :
      (clusterProjection A a lab p ∘ₗ (1 + T * H)) v ∈
        supported R R (Sum.inl '' {l : {l // A l ≤ a} | A l ≤ b}) := by
    rw [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    exact add_mem (hp hb hv) (hp hb (hT hb (hH1 hb hv)))
  have hP3 {x} (hx : a < A (lab x)) :
      (clusterProjection A a lab p ∘ₗ (1 + T * H)) (single x 1) = single (.inr ⟨x, hx⟩) 1 := by
    rw [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply, hH2 hx, map_zero, add_zero,
      Module.End.one_apply, clusterProjection_single_of_lt hx]
  have hP4 {κ v} (hv : v ∈ supported R R {x | K.degree x = κ}) :
      (clusterProjection A a lab p ∘ₗ (1 + T * H)) v ∈
        supported R R {x | reducedDegree A a d K lab x = κ} :=
    clusterProjection_mem_degree hK hc (add_mem hv (add_sub_cancel_right κ 1 ▸ hT' (hH3 hv)))
  generalize clusterProjection A a lab p ∘ₗ (1 + T * H) = P at *
  -- the second composition
  have hpi (l : {l // A l ≤ a}) : clusterProjection A a lab p (i l) = single (.inl l) 1 := by
    rw [← clusterInclusion_inl (lab := lab) (i := i)]
    exact congr($(clusterProjection_comp_inclusion hc) (single (.inl l) 1))
  have hPI1 (l : {l // A l ≤ a}) : P (I (single (.inl l) 1)) = single (.inl l) 1 := by
    rw [hP1 l.2 (hI0 l), ← sub_add_cancel (I _) (i l), map_add,
      clusterProjection_eq_zero hc l.2 (hI1 l), zero_add, hpi]
  have hPI2 (x : {x // a < A (lab x)}) : P (I (single (.inr x) 1)) - single (.inr x) 1 ∈
      supported R R (Set.range Sum.inl) := by
    obtain ⟨j, hj⟩ := exists_mem_lowerChains (deg := deg) (hI2 x).2
    have h1 := hP2 le_rfl hj
    rw [map_sub, hP3 x.2] at h1
    exact supported_mono (Set.image_subset_range _ _) h1
  have hn : (P ∘ₗ I - .id) ∘ₗ (P ∘ₗ I - .id) = 0 := by
    have h1 (l : {l // A l ≤ a}) : (P ∘ₗ I - .id) (single (.inl l) 1) = 0 :=
      sub_eq_zero.2 (hPI1 l)
    refine lhom_ext' fun q => LinearMap.ext_ring ?_
    change (P ∘ₗ I - .id) ((P ∘ₗ I - .id) (single q 1)) = 0
    obtain l | x := q
    · rw [h1, map_zero]
    · refine eqOn_supported (g := 0) ?_ (hPI2 x)
      rintro _ ⟨l, rfl⟩
      exact h1 l
  obtain ⟨hPI, hDD⟩ := comp_sub_id_of_sq_eq_zero h0 hDI hPD hIP hn
  -- the new differential
  have hD1 (l : {l // A l ≤ a}) : (clusterProjection A a lab p ∘ₗ T ∘ₗ I) (single (.inl l) 1) =
      clusterProjection A a lab p (K.differential (i l)) := by
    have h1 := clusterProjection_eq_zero hc l.2 (hT l.2 (hI1 l))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_add_cancel (I _) (i l), map_add, map_add,
      h1, zero_add, hTi]
  have hD2 {κ v} (hv : v ∈ supported R R {x | reducedDegree A a d K lab x = κ}) :
      (clusterProjection A a lab p ∘ₗ T ∘ₗ I) v ∈
        supported R R {x | reducedDegree A a d K lab x = κ - 1} :=
    clusterProjection_mem_degree hK hc (hT' (hI3 hv))
  generalize clusterProjection A a lab p ∘ₗ T ∘ₗ I = D at *
  refine ⟨D, I, P, H, ⟨hDD, hDI, hPD, hIP, hPI, fun q => hD2 (single_mem_supported R 1 rfl),
    fun l => (hD1 l).symm ▸ hp l.2 (hK.isClusterMap.map_mem_lowerChains l.2 (hi l)),
    fun l x hx => ⟨hI3 (single_mem_supported R 1 rfl) hx, (hI0 l hx).1⟩,
    fun x y hy => ⟨(hI2 x).1 hy, (hI2 x).2 hy⟩, fun {x} hx q hq => ?_, hP3, fun {x} hx y hy =>
      ⟨hH3 (single_mem_supported R 1 rfl) hy, (hH1 hx (hlow x) hy).1⟩, hH2⟩,
    fun l m => ⟨?_, fun X hX => ?_⟩⟩
  · obtain ⟨l, hl, rfl⟩ := hP2 hx (hlow x) hq
    exact ⟨l, rfl, hP4 (single_mem_supported R 1 rfl) hq, hl⟩
  · rw [hD1, clusterProjection_apply_inl hc]
  · have h1 {j v} (hv : v ∈ lowerChains R A lab deg (A l) j) :
        X v ∈ lowerChains R A lab deg (A l) j := by
      refine map_mem_supported (fun x hx y hy => ?_) hv
      obtain ⟨h1, h2⟩ := hX x (hx.1.trans l.2) y (mem_support_iff.1 hy)
      exact ⟨h1.trans hx.1, hx.2.trans h2⟩
    rw [hP1 l.2 (h1 (hI0 l)), ← sub_add_cancel (I _) (i l), map_add, map_add,
      clusterProjection_eq_zero hc l.2 (h1 (hI1 l)), zero_add, clusterProjection_apply_inl hc]

end MonopoleFloer.LevelComplex
