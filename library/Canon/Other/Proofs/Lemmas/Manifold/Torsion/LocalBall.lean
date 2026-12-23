import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LocalDegree

/-!
# Local homology of the open cube at its centre

Outside the dimension every cycle modulo the chains missing the centre is null, and in the
dimension it is a multiple of the shrunk radial simplex.
-/

noncomputable section

open Metric Set Module

namespace Canon

/-- Chains of degree zero are null away from a point of a non-trivial space. -/
theorem isNullAway_singleton_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (x : E) (z : singularChains E 0) : IsNullAway {x} z := by
  obtain ⟨q, hq⟩ := exists_ne x
  let H : AddSubgroup (singularChains E 0) :=
    { carrier := {z | IsNullAway {x} z}
      zero_mem' := isNullAway_of_mem (zero_mem _)
      add_mem' := fun h h' ↦ h.add h'
      neg_mem' := fun h ↦ h.neg }
  refine (chainsOf_le (P := fun _ ↦ True) (H := H) (fun σ _ ↦ ?_)
    (show z ∈ chainsOf _ by rw [chainsOf_true]; exact AddSubgroup.mem_top z))
  show IsNullAway {x} σ.toChain
  let l := straightSimplex ![q, σ (stdSimplex.vertex 0)]
  have hf : ∀ i : Fin 2,
      l.face i = straightSimplex fun j ↦ ![q, σ (stdSimplex.vertex 0)] (i.succAbove j) :=
    fun i ↦ ContinuousMap.ext fun t ↦ (straightSimplex_comp _ i.succAbove t).symm
  have hc : ∀ v : Fin 1 → E, straightSimplex v = ContinuousMap.const _ (v 0) := fun v ↦ by
    ext t
    simp [straightSimplex_apply, Subsingleton.elim t (stdSimplex.vertex 0)]
  have hb : singularBoundary E 0 l.toChain = σ.toChain -
      SingularSimplex.toChain (ContinuousMap.const _ q) := by
    have h0 : l.face 0 = σ := by
      rw [hf, hc]
      ext t
      simp [Subsingleton.elim t (stdSimplex.vertex 0)]
    have h1 : l.face 1 = ContinuousMap.const _ q := by
      rw [hf, hc]
      simp
    rw [singularBoundary_toChain, Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  refine ⟨l.toChain, ?_⟩
  rw [hb, sub_sub_cancel]
  exact toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; exact hq)

section Pi

variable {n : ℕ}

private theorem mapsTo_compl_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    MapsTo e ({0}ᶜ : Set E) ({0}ᶜ : Set F) :=
  fun _ hy ↦ (map_ne_zero_iff e e.injective).2 hy

/-- The coordinates of Euclidean space. -/
private def toCoordinates (n : ℕ) : C(EuclideanSpace ℝ (Fin n), Fin n → ℝ) :=
  ⟨EuclideanSpace.equiv (Fin n) ℝ, (EuclideanSpace.equiv (Fin n) ℝ).continuous⟩

/-- The point with the given coordinates. -/
private def ofCoordinates (n : ℕ) : C(Fin n → ℝ, EuclideanSpace ℝ (Fin n)) :=
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm, (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous⟩

private theorem pushChain_toCoordinates_ofCoordinates {i : ℕ}
    (z : singularChains (Fin n → ℝ) i) :
    pushChain (toCoordinates n) i (pushChain (ofCoordinates n) i z) = z := by
  rw [← pushChain_comp, show (toCoordinates n).comp (ofCoordinates n) = ContinuousMap.id _ from
    ContinuousMap.ext (EuclideanSpace.equiv (Fin n) ℝ).apply_symm_apply, pushChain_id]

/-- Outside the dimension a cycle modulo the chains missing the origin is null. -/
theorem isNullAway_origin_of_ne {i : ℕ} (h : i ≠ n) {z : singularChains (Fin n → ℝ) i}
    (hz : IsCycleAway {0} z) : IsNullAway {0} z := by
  cases i with
  | zero =>
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact isNullAway_singleton_zero 0 z
  | succ i =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : ({0}ᶜ : Set (Fin 0 → ℝ)) = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hy (Subsingleton.elim y 0)
      have hd : singularBoundary _ i z = 0 := by
        have := isCycleAway_succ.1 hz
        rwa [hempty, chainsWithin_empty, AddSubgroup.mem_bot] at this
      have := subsingleton_reducedHomology_of_contractible (X := Fin 0 → ℝ) (n := i + 1)
      obtain ⟨a, ha⟩ := reducedClass_eq_zero.1
        (Subsingleton.elim (reducedClass (⟨z, hd⟩ : reducedCycles _ (i + 1))) 0)
      exact ⟨a, by rw [ha, sub_self]; exact zero_mem _⟩
    have h' := isNullAway_singleton_of_ne (x := (0 : EuclideanSpace ℝ (Fin n))) (i := i)
      (by simp; omega) (by simp; omega) (hz.pushChain (ofCoordinates n) (mapsTo_compl_zero _))
    have h'' := h'.pushChain (toCoordinates n) (B := {0}) (mapsTo_compl_zero _)
    rwa [pushChain_toCoordinates_ofCoordinates] at h''

/-- In the dimension every cycle modulo the chains missing the origin is a multiple of the shrunk
radial simplex. -/
theorem exists_isNullAway_origin_sub (n : ℕ) {z : singularChains (Fin (n + 1) → ℝ) (n + 1)}
    (hz : IsCycleAway {0} z) : ∃ m : ℤ, IsNullAway {0} (z - m •
      pushChain (subtypeInclusion (ball (0 : Fin (n + 1) → ℝ) 1)) (n + 1)
        (shrunkCubeSimplex (n + 1)).toChain) := by
  set s := pushChain (subtypeInclusion (ball (0 : Fin (n + 1) → ℝ) 1)) (n + 1)
    (shrunkCubeSimplex (n + 1)).toChain
  have hs : IsCycleAway {0} s := (isCycleAway_shrunkCubeSimplex (n + 1)).pushChain _
    fun y hy h ↦ hy (Subtype.ext h)
  obtain ⟨g, hg, hgen⟩ := exists_forall_isNullAway_zsmul_sub
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)) 0
  have hgen' : ∀ w : singularChains (Fin (n + 1) → ℝ) (n + 1), IsCycleAway {0} w →
      ∃ k : ℤ, IsNullAway {0} (w - k • pushChain (toCoordinates (n + 1)) (n + 1) g) := fun w hw ↦ by
    obtain ⟨k, hk⟩ := hgen _ (hw.pushChain (ofCoordinates (n + 1)) (mapsTo_compl_zero _))
    have := hk.pushChain (toCoordinates (n + 1)) (B := {0}) (mapsTo_compl_zero _)
    rw [map_sub, map_zsmul, pushChain_toCoordinates_ofCoordinates] at this
    exact ⟨k, this⟩
  obtain ⟨k, hk⟩ := hgen' s hs
  obtain ⟨j, hj⟩ := hgen' z hz
  have hdvd : k ∣ 1 := dvd_of_isNullAway_offsetSimplex_sub (n + 1) 1 k _
    (hg.pushChain (toCoordinates (n + 1)) (mapsTo_compl_zero _)) (by
      have := hk.sub (isNullAway_shrunkCubeSimplex_sub_offsetSimplex (n + 1))
      rwa [sub_sub_sub_cancel_left, ← one_zsmul (SingularSimplex.toChain _)] at this)
  have hkk : k * k = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hdvd) with rfl | rfl <;> rfl
  refine ⟨j * k, ?_⟩
  have := hj.sub (hk.zsmul (j * k))
  rw [zsmul_sub, ← mul_zsmul, mul_assoc, hkk, mul_one, sub_sub_sub_cancel_right] at this
  exact this

end Pi

private theorem preimage_origin (k : ℕ) :
    ((↑) : ball (0 : Fin k → ℝ) 1 → Fin k → ℝ) ⁻¹' {0} = {⟨0, mem_ball_self one_pos⟩} := by
  ext y
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

private theorem isNullAway_centre_of_pushChain {n k : ℕ}
    {z : singularChains (ball (0 : Fin k → ℝ) 1) n}
    (hz : IsCycleAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin k → ℝ) 1)} z)
    (h : IsNullAway {0} (pushChain (subtypeInclusion (ball (0 : Fin k → ℝ) 1)) n z)) :
    IsNullAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin k → ℝ) 1)} z := by
  rw [← preimage_origin] at hz ⊢
  exact IsNullAway.of_pushChain isClosed_singleton
    (singleton_subset_iff.2 (by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)) hz h

/-- Outside the dimension every cycle of the open cube modulo the chains missing the centre is
null. -/
theorem isNullAway_centre_of_ne {n k : ℕ} (h : n ≠ k)
    {z : singularChains (ball (0 : Fin k → ℝ) 1) n}
    (hz : IsCycleAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin k → ℝ) 1)} z) :
    IsNullAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin k → ℝ) 1)} z :=
  isNullAway_centre_of_pushChain hz
    (isNullAway_origin_of_ne h (hz.pushChain _ fun _ hy h ↦ hy (Subtype.ext h)))

/-- Modulo the chains missing the centre, every cycle of the dimension of the open cube is a
multiple of the shrunk radial simplex. -/
theorem exists_isNullAway_sub_zsmul_shrunkCubeSimplex (n : ℕ)
    {z : singularChains (ball (0 : Fin n → ℝ) 1) n}
    (hz : IsCycleAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin n → ℝ) 1)} z) :
    ∃ m : ℤ, IsNullAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin n → ℝ) 1)}
      (z - m • (shrunkCubeSimplex n).toChain) := by
  cases n with
  | zero =>
    let H : AddSubgroup (singularChains (ball (0 : Fin 0 → ℝ) 1) 0) :=
      AddSubgroup.zmultiples (shrunkCubeSimplex 0).toChain
    obtain ⟨m, hm⟩ := chainsOf_le (P := fun _ ↦ True) (H := H) (fun σ _ ↦ by
      rw [show σ = shrunkCubeSimplex 0 from
        ContinuousMap.ext fun t ↦ Subtype.ext (Subsingleton.elim _ _)]
      exact AddSubgroup.mem_zmultiples _)
      (show z ∈ chainsOf _ by rw [chainsOf_true]; exact AddSubgroup.mem_top z)
    exact ⟨m, isNullAway_of_mem (by rw [show m • _ = z from hm, sub_self]; exact zero_mem _)⟩
  | succ n =>
    obtain ⟨m, hm⟩ := exists_isNullAway_origin_sub n
      (hz.pushChain (subtypeInclusion _) (B := {0}) fun _ hy h ↦ hy (Subtype.ext h))
    exact ⟨m, isNullAway_centre_of_pushChain
      (hz.sub ((isCycleAway_shrunkCubeSimplex (n + 1)).zsmul m))
      (by rwa [map_sub, map_zsmul])⟩

end Canon

end
