/-
The class of the closed ball modulo its bounding sphere, in singular homology.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.TopManifold.RelativeFundamentalClass

/-!
# The closed ball modulo its bounding sphere

For the closed unit ball `D` of `ℝⁿ` with bounding sphere `S`, the inclusion of pairs induces
isomorphisms `H_k(D, S) → H_k(ℝⁿ, ℝⁿ ∖ {0})` and, at every interior point `x`,
`H_k(D, S) → H_k(D, D ∖ {x})`.  A generator of `H_n(D, S)` is therefore a relative fundamental
class.

## Main results

* `AlgebraicTopology.relativeHomology.bijective_map_ball_restrict`: restriction at interior points.
* `TopManifold.exists_rOrientation_ball_of_span_eq_top`: generators give fundamental classes.
-/

open CategoryTheory Set Metric

universe v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {n : ℕ}

/-- The inclusion of the ball in `ℝⁿ`. -/
def ballInclusion (n : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, EuclideanSpace ℝ (Fin n)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The bounding sphere, as a subset of the closed ball. -/
def ballSphere (n : ℕ) : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {y | ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1}

/-- For an interior point `x` the inclusion sends the bounding sphere into the complement of `x`. -/
theorem mapsTo_ballInclusion_sphere {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    MapsTo (ballInclusion n) (ballSphere n)
      ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro y hy h
  rw [← mem_singleton_iff.1 h] at hx
  exact absurd hy hx.ne

/-- The bounding sphere of the ball is a deformation retract of `ℝⁿ ∖ {0}`. -/
theorem exists_homotopyEquiv_sphere_compl_zero :
    ∃ e : ContinuousMap.HomotopyEquiv
        ↥(ballSphere n)
        ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y, (e y : EuclideanSpace ℝ (Fin n)) = y.1.1 := by
  set E := EuclideanSpace ℝ (Fin n) with hE
  have hpos : ∀ y : ↥({0}ᶜ : Set E), 0 < ‖(y : E)‖ := fun y => norm_pos_iff.2 y.2
  have hnorm : ∀ y : ↥({0}ᶜ : Set E), ‖‖(y : E)‖⁻¹ • (y : E)‖ = 1 := fun y => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos y).ne']
  have hcinv : Continuous fun y : ↥({0}ᶜ : Set E) => ‖(y : E)‖⁻¹ :=
    (continuous_norm.comp continuous_subtype_val).inv₀ fun y => (hpos y).ne'
  let i : C(↥(ballSphere n), ↥({0}ᶜ : Set E)) :=
    ⟨fun y => ⟨y.1.1, fun h => by
        have : ‖(y.1.1 : E)‖ = 1 := y.2
        rw [mem_singleton_iff.1 h, norm_zero] at this
        exact zero_ne_one this⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let r : C(↥({0}ᶜ : Set E), ↥(ballSphere n)) :=
    ⟨fun y => ⟨⟨‖(y : E)‖⁻¹ • (y : E), mem_closedBall_zero_iff.2 (hnorm y).le⟩, hnorm y⟩,
      ((hcinv.smul continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hH : ∀ p : unitInterval × ↥({0}ᶜ : Set E),
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖(p.2 : E)‖⁻¹) • (p.2 : E) ∈ ({0}ᶜ : Set E) := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hc := inv_pos.2 (hpos p.2)
    have hs : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖(p.2 : E)‖⁻¹ := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simpa using hc
      · nlinarith
    exact fun h => hs.ne' ((smul_eq_zero.1 (mem_singleton_iff.1 h)).resolve_right p.2.2)
  let H : C(unitInterval × ↥({0}ᶜ : Set E), ↥({0}ᶜ : Set E)) :=
    ⟨fun p => ⟨_, hH p⟩, Continuous.subtype_mk
      (((continuous_subtype_val.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hcinv.comp continuous_snd))).smul (continuous_subtype_val.comp continuous_snd)) _⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext1 y
    apply Subtype.ext
    apply Subtype.ext
    change ‖(y.1.1 : E)‖⁻¹ • (y.1.1 : E) = y.1.1
    rw [show ‖(y.1.1 : E)‖ = 1 from y.2, inv_one, one_smul]
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩, fun y => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    change (((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) * ‖(y : E)‖⁻¹) • (y : E) =
      ‖(y : E)‖⁻¹ • (y : E)
    simp
  · apply Subtype.ext
    change (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) * ‖(y : E)‖⁻¹) • (y : E) = y
    simp

/-- The inclusion induces isomorphisms `H_k(D, S) → H_k(ℝⁿ, ℝⁿ ∖ {0})`. -/
theorem relativeHomology.isIso_map_ball_zero (k : ℕ) :
    IsIso (relativeHomology.map R (ballInclusion n)
      (subset_univ (ballSphere n)) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_ballInclusion_sphere (n := n) (x := 0) (by simp)) k) := by
  have h1 : ContractibleSpace ↥(univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    exact (Homeomorph.Set.univ _).contractibleSpace
  have h2 : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin n))) :=
    (Homeomorph.Set.univ _).contractibleSpace
  obtain ⟨e, he⟩ := exists_homotopyEquiv_sphere_compl_zero (n := n)
  exact relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
    (quasiIso_singularChainMap_of_contractibleSpace R _)
    (quasiIso_singularChainMap_of_homotopyEquiv R _ e fun y => Subtype.ext ((he y).trans rfl)) k

/-- The inclusion induces isomorphisms `H_k(D, S) → H_k(ℝⁿ, ℝⁿ ∖ {x})` for `‖x‖ < 1`. -/
theorem relativeHomology.isIso_map_ball_point {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1)
    (k : ℕ) :
    IsIso (relativeHomology.map R (ballInclusion n)
      (subset_univ (ballSphere n)) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_ballInclusion_sphere hx) k) := by
  have h0 := relativeHomology.isIso_map_ball_zero R (n := n) k
  let τ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y => y + x, continuous_id.add continuous_const⟩
  have hτ : MapsTo τ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) {x}ᶜ := fun y hy h =>
    hy (mem_singleton_iff.2 (add_eq_right.1 (mem_singleton_iff.1 h)))
  let τ' : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y => y - x, continuous_id.sub continuous_const⟩
  have hτ' : MapsTo τ' ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) {0}ᶜ := fun y hy h =>
    hy (mem_singleton_iff.2 (sub_eq_zero.1 (mem_singleton_iff.1 h)))
  have hiso : IsIso (relativeHomology.map R τ (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      hτ k) := by
    refine ⟨relativeHomology.map R τ' (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hτ' k,
      ?_, ?_⟩
    · rw [← relativeHomology.map_comp]
      exact (relativeHomology.map_congr R (g := ContinuousMap.id _)
        (ContinuousMap.ext fun y => add_sub_cancel_right y x) _ _ _ _ (mapsTo_univ _ _) (mapsTo_id _) k).trans
        (relativeHomology.map_id R _ _ _ k)
    · rw [← relativeHomology.map_comp]
      exact (relativeHomology.map_congr R (g := ContinuousMap.id _)
        (ContinuousMap.ext fun y => sub_add_cancel y x) _ _ _ _ (mapsTo_univ _ _) (mapsTo_id _) k).trans
        (relativeHomology.map_id R _ _ _ k)
  let H : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × unitInterval,
      EuclideanSpace ℝ (Fin n)) :=
    ⟨fun p => p.1.1 + (p.2 : ℝ) • x, (continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)⟩
  have key := relativeHomology.map_eq_of_homotopy R (f := ballInclusion n)
    (g := τ.comp (ballInclusion n)) (mapsTo_ballInclusion_sphere hx)
    (hτ.comp (mapsTo_ballInclusion_sphere (x := 0) (by simp))) H
    (fun y => by simp [H, ballInclusion]) (fun y => by simp [H, ballInclusion, τ])
    (fun y hy t h => by
      have h' : (y : EuclideanSpace ℝ (Fin n)) = (1 - (t : ℝ)) • x := by
        have := mem_singleton_iff.1 h
        change (y : EuclideanSpace ℝ (Fin n)) + (t : ℝ) • x = x at this
        rw [sub_smul, one_smul, eq_sub_iff_add_eq]
        exact this
      have hn : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := hy
      rw [h', norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])] at hn
      nlinarith [t.2.1, norm_nonneg x]) k
  rw [key, relativeHomology.map_comp R (ballInclusion n) τ (subset_univ _) (subset_univ _)
    (subset_univ _) (mapsTo_univ _ _) (mapsTo_ballInclusion_sphere (x := 0) (by simp))
    (mapsTo_univ _ _) hτ k]
  infer_instance

/-- For an interior point `x` of the ball the inclusion of `(D, D ∖ {x})` in
`(ℝⁿ, ℝⁿ ∖ {x})` induces bijections: both receive an open embedding of the open ball. -/
theorem relativeHomology.bijective_map_ball_local
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1)
    (hm : MapsTo (ballInclusion n) ({x}ᶜ : Set _) ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℕ) :
    Function.Bijective (relativeHomology.map R (ballInclusion n) (subset_univ ({x}ᶜ : Set _))
      (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) hm k).hom := by
  let U : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {y | ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1}
  have hU : IsOpen U := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  let j : C(↥U, closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Topology.IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hij : Topology.IsOpenEmbedding ((ballInclusion n).comp j) := by
    refine ⟨Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    have : range ((ballInclusion n).comp j) = ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact mem_ball_zero_iff.2 z.2
      · intro hy
        exact ⟨⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy⟩, rfl⟩
    rw [this]
    exact isOpen_ball
  have hm₁ : MapsTo j ({(⟨x, hx⟩ : U)}ᶜ : Set U) ({x}ᶜ : Set _) := fun y hy h =>
    hy (Subtype.ext h)
  have b₁ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R j hj ⟨x, hx⟩
    isClosed_singleton hm₁ k
  have b₂ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding R ((ballInclusion n).comp j)
    hij ⟨x, hx⟩ isClosed_singleton (hm.comp hm₁) k
  have hc : relativeHomology.map R ((ballInclusion n).comp j)
      (subset_univ ({(⟨x, hx⟩ : U)}ᶜ : Set U)) (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _)
      (hm.comp hm₁) k =
    relativeHomology.map R j (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hm₁ k ≫
      relativeHomology.map R (ballInclusion n) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        hm k :=
    relativeHomology.map_comp R j (ballInclusion n) (subset_univ _) (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) hm₁ (mapsTo_univ _ _) hm k
  replace b₂ := hc ▸ b₂
  exact (Function.Bijective.of_comp_iff _ b₁).1 b₂

/-- For an interior point `x` of the closed ball the restriction `H_k(D, S) → H_k(D, D ∖ {x})`
is bijective. -/
theorem relativeHomology.bijective_map_ball_restrict
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1)
    (hm : MapsTo (ContinuousMap.id (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
      (ballSphere n) ({x}ᶜ : Set _)) (k : ℕ) :
    Function.Bijective (relativeHomology.map R
      (ContinuousMap.id (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
      (subset_univ (ballSphere n)) (subset_univ ({x}ᶜ : Set _))
      (mapsTo_univ _ _) hm k).hom := by
  have hm₂ : MapsTo (ballInclusion n) ({x}ᶜ : Set _)
      ({x.1}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun y hy h => hy (Subtype.ext h)
  have := relativeHomology.isIso_map_ball_point R hx k
  have h0 := ConcreteCategory.bijective_of_isIso (relativeHomology.map R (ballInclusion n)
    (subset_univ (ballSphere n)) (subset_univ _) (mapsTo_univ _ _)
    (mapsTo_ballInclusion_sphere hx) k)
  have hc : relativeHomology.map R (ContinuousMap.id _) (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) hm k ≫ relativeHomology.map R (ballInclusion n) (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) hm₂ k =
    relativeHomology.map R (ballInclusion n) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_ballInclusion_sphere hx) k :=
    (relativeHomology.map_comp R _ _ _ _ _ _ _ _ _ k).symm
  rw [← hc] at h0
  exact (Function.Bijective.of_comp_iff' (relativeHomology.bijective_map_ball_local R hx hm₂ k)
    _).1 h0

/-- `H_n(D, S)` has a free generator. -/
theorem relativeHomology.exists_bijective_smul_ball (n : ℕ) :
    ∃ z : relativeHomology R (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
        (ballSphere n) (subset_univ _) n,
      Function.Bijective fun r : R => r • z := by
  have := relativeHomology.isIso_map_ball_zero R (n := n) n
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (x := 0) (mem_univ _)
    finrank_euclideanSpace_fin
  have hb := ConcreteCategory.bijective_of_isIso (relativeHomology.map R (ballInclusion n)
      (subset_univ (ballSphere n)) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_ballInclusion_sphere (n := n) (x := 0) (by simp)) n)
  obtain ⟨z, hz⟩ := hb.2 μ
  exact ⟨z, (bijective_smul_apply_iff _ hb z).1 (by rw [hz]; exact hμ)⟩

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

variable {R : Type v} [CommRing R]

/-- A generator of `H_n(D, ∂D)` of the closed ball is a relative fundamental class. -/
theorem exists_rOrientation_ball_of_span_eq_top {n : ℕ} (hn : n ≠ 0)
    (z : relativeHomology R (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
      (manifoldBoundary n _) (subset_univ _) n) (hz : Submodule.span R {z} = ⊤) :
    ∃ μ, IsRelativeFundamentalClass μ z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hS : manifoldBoundary (m + 1) (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      ballSphere (m + 1) := boundary_closedBall
  have hcl : IsClosed (manifoldBoundary (m + 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
    rw [hS]
    exact isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top hcl z fun x => by
    have hx : ‖((x : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) fun h => x.2 ((Set.ext_iff.1 hS x.1).2 h)
    refine LinearMap.span_singleton_apply_eq_top _ ?_ hz
    have key : ∀ (B : Set (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)),
        B = ballSphere (m + 1) → ∀ hm : MapsTo
          (ContinuousMap.id (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) B
          ({x.1}ᶜ : Set _),
        Function.Surjective (relativeHomology.map R (ContinuousMap.id _) (subset_univ B)
          (subset_univ ({x.1}ᶜ : Set _)) (mapsTo_univ _ _) hm (m + 1)).hom := by
      rintro B rfl hm
      exact (relativeHomology.bijective_map_ball_restrict R hx hm (m + 1)).2
    exact key _ hS _
  exact ⟨μ, fun x => (hμ x).symm⟩

end TopManifold
