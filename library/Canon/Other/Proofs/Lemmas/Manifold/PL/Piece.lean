import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Piecewise-affine bijections and their gluing

Piecewise-affine bijections between two sets can be composed and glued along closed sets; the
simplest pieces are the affine parametrisations of triangles by the standard simplex and its two
subdivisions, at the centre and at the middle of an edge.
-/

open Set Topology

namespace Canon

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A piecewise-affine map which restricts to a bijection of two sets. -/
structure IsPiecewiseAffineBijOn (f : E → F) (s : Set E) (t : Set F) : Prop where
  isPiecewiseAffineOn : IsPiecewiseAffineOn f s
  bijOn : BijOn f s t

variable {f g : E → F} {s s₁ s₂ : Set E} {t t₁ t₂ : Set F}

/-- Piecewise-affine maps on two closed sets which agree on their intersection combine. -/
theorem IsPiecewiseAffineOn.union (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂)
    (h₁ : IsPiecewiseAffineOn f s₁) (h₂ : IsPiecewiseAffineOn f s₂) :
    IsPiecewiseAffineOn f (s₁ ∪ s₂) := by
  rw [union_eq_iUnion]
  refine isPiecewiseAffineOn_of_finite_cover (ι := Bool) (s := fun b ↦ cond b s₁ s₂)
    (fun b ↦ by cases b <;> assumption) subset_rfl fun b ↦ ?_
  cases b
  · exact h₂.mono inter_subset_right
  · exact h₁.mono inter_subset_right

namespace IsPiecewiseAffineBijOn

/-- A piecewise-affine bijection may be changed outside its source. -/
theorem congr (h : IsPiecewiseAffineBijOn f s t) (he : EqOn g f s) :
    IsPiecewiseAffineBijOn g s t :=
  ⟨h.isPiecewiseAffineOn.congr he, h.bijOn.congr he.symm⟩

/-- Piecewise-affine bijections compose. -/
theorem comp {k : F → G} {u : Set G} (hk : IsPiecewiseAffineBijOn k t u)
    (h : IsPiecewiseAffineBijOn f s t) : IsPiecewiseAffineBijOn (k ∘ f) s u :=
  ⟨hk.isPiecewiseAffineOn.comp h.isPiecewiseAffineOn h.bijOn.mapsTo, hk.bijOn.comp h.bijOn⟩

/-- An affine bijection is a piecewise-affine one. -/
theorem of_affine (a : E →ᴬ[ℝ] F) (h : BijOn a s t) : IsPiecewiseAffineBijOn a s t :=
  ⟨isPiecewiseAffineOn_continuousAffineMap a s, h⟩

/-- Two piecewise-affine bijections which agree on the common part of their sources glue to one,
provided that the common part of the targets comes from that of the sources. -/
theorem exists_union (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂)
    (hf : IsPiecewiseAffineBijOn f s₁ t₁) (hg : IsPiecewiseAffineBijOn g s₂ t₂)
    (hfg : EqOn f g (s₁ ∩ s₂)) (ht : t₁ ∩ t₂ ⊆ f '' (s₁ ∩ s₂)) :
    ∃ k, IsPiecewiseAffineBijOn k (s₁ ∪ s₂) (t₁ ∪ t₂) ∧ EqOn k f s₁ ∧ EqOn k g s₂ := by
  classical
  let k := s₁.piecewise f g
  have h₁ : EqOn k f s₁ := fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  have h₂ : EqOn k g s₂ := fun x hx ↦ by
    by_cases hx₁ : x ∈ s₁
    · exact (h₁ hx₁).trans (hfg ⟨hx₁, hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ hx₁
  have hf' := hf.congr h₁
  have hg' := hg.congr h₂
  refine ⟨k, ⟨hf'.isPiecewiseAffineOn.union hs₁ hs₂ hg'.isPiecewiseAffineOn, ?_⟩, h₁, h₂⟩
  refine ⟨hf'.bijOn.mapsTo.union_union hg'.bijOn.mapsTo, ?_, ?_⟩
  · have cross : ∀ x ∈ s₁, ∀ y ∈ s₂, k x = k y → x = y := fun x hx y hy he ↦ by
      obtain ⟨w, hw, hwe⟩ := ht ⟨hf'.bijOn.mapsTo hx, he ▸ hg'.bijOn.mapsTo hy⟩
      have hkw : k w = k x := (h₁ hw.1).trans hwe
      have := hf'.bijOn.injOn hw.1 hx hkw
      subst this
      exact hg'.bijOn.injOn hw.2 hy he
    rintro x (hx | hx) y (hy | hy) he
    · exact hf'.bijOn.injOn hx hy he
    · exact cross x hx y hy he
    · exact (cross y hy x hx he.symm).symm
    · exact hg'.bijOn.injOn hx hy he
  · exact hf'.bijOn.surjOn.union_union hg'.bijOn.surjOn

end IsPiecewiseAffineBijOn

/-- The affine parametrisation by the standard simplex of the triangle on three points. -/
def simplexMap (p : Fin 3 → E) : (Fin 3 → ℝ) →ᴬ[ℝ] E :=
  (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).smulRight
    (p i)).toContinuousAffineMap

/-- The value of the parametrisation is the weighted sum. -/
@[simp]
theorem simplexMap_apply (p : Fin 3 → E) (w : Fin 3 → ℝ) :
    simplexMap p w = ∑ i, w i • p i := by
  simp [simplexMap]

/-- A triangle on affinely independent points is parametrised bijectively by the standard
simplex. -/
theorem bijOn_simplexMap {p : Fin 3 → E} (hp : AffineIndependent ℝ p) :
    BijOn (simplexMap p) (stdSimplex ℝ (Fin 3)) (convexHull ℝ (range p)) := by
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' h ↦ ?_, fun x hx ↦ ?_⟩
  · rw [simplexMap_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  · rw [affineIndependent_iff] at hp
    have := hp Finset.univ (w - w') (by simp [Finset.sum_sub_distrib, hw.2, hw'.2])
      (by simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h)
    exact funext fun i ↦ sub_eq_zero.1 (this i (Finset.mem_univ i))
  · rw [Set.range_eq_iUnion] at hx
    have : convexHull ℝ (range p) = simplexMap p '' stdSimplex ℝ (Fin 3) := by
      refine Subset.antisymm (convexHull_min ?_ ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, by simp [Pi.single_apply]⟩
      · exact (convex_stdSimplex ℝ _).affine_image (simplexMap p : (Fin 3 → ℝ) →ᵃ[ℝ] E)
      · rintro _ ⟨w, hw, rfl⟩
        rw [simplexMap_apply]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2
          fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [← Set.range_eq_iUnion, this] at hx
    exact hx

/-- The part of the standard simplex where the weight at `k` is the least. -/
def centralPiece (k : Fin 3) : Set (Fin 3 → ℝ) :=
  {w | w ∈ stdSimplex ℝ (Fin 3) ∧ ∀ i, w k ≤ w i}

/-- The affine map which stretches the part with the least weight at `k` over the whole simplex:
the centre goes to the corner `k`. -/
def centralStretch (k : Fin 3) : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.pi fun i ↦ if i = k
    then (3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).toContinuousAffineMap

/-- The weights after stretching. -/
theorem centralStretch_apply (k : Fin 3) (w : Fin 3 → ℝ) (i : Fin 3) :
    centralStretch k w i = if i = k then 3 * w k else w i - w k := by
  rw [centralStretch]
  simp only [ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- Stretching maps the part with the least weight at `k` bijectively onto the simplex. -/
theorem bijOn_centralStretch (k : Fin 3) :
    BijOn (centralStretch k) (centralPiece k) (stdSimplex ℝ (Fin 3)) := by
  have hsum : ∀ w, ∑ i, centralStretch k w i = ∑ i, w i := fun w ↦ by
    simp only [centralStretch_apply, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  refine ⟨fun w hw ↦ ⟨fun i ↦ ?_, (hsum w).trans hw.1.2⟩, fun w hw w' hw' h ↦ ?_, fun v hv ↦ ?_⟩
  · rw [centralStretch_apply]
    split_ifs
    · linarith [hw.1.1 k]
    · linarith [hw.2 i]
  · have hk := congrFun h k
    simp only [centralStretch_apply, if_true] at hk
    funext i
    rcases eq_or_ne i k with rfl | hi
    · linarith
    · have := congrFun h i
      simp only [centralStretch_apply, if_neg hi] at this
      linarith
  · refine ⟨fun i ↦ if i = k then v k / 3 else v i + v k / 3, ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩, ?_⟩
    · dsimp only
      split_ifs <;> linarith [hv.1 i, hv.1 k]
    · have := hv.2
      simp only [Fin.sum_univ_three] at this ⊢
      fin_cases k <;> simp at this ⊢ <;> linarith
    · dsimp only
      rw [if_pos rfl]
      split_ifs <;> linarith [hv.1 i, hv.1 k]
    · funext i
      simp only [centralStretch_apply, if_true]
      split_ifs with h
      · subst h; ring
      · ring

/-- The piece with the least weight at `k` is closed. -/
theorem isClosed_centralPiece (k : Fin 3) : IsClosed (centralPiece k) := by
  rw [centralPiece, show {w : Fin 3 → ℝ | w ∈ stdSimplex ℝ (Fin 3) ∧ ∀ i, w k ≤ w i} =
    stdSimplex ℝ (Fin 3) ∩ ⋂ i, {w | w k ≤ w i} by ext; simp]
  exact (isClosed_stdSimplex _ _).inter
    (isClosed_iInter fun i ↦ isClosed_le (continuous_apply k) (continuous_apply i))

/-- The half of the standard simplex on the side of the vertex `j` of the median to the middle of
the edge from `i` to `j`. -/
def edgePiece (i j : Fin 3) : Set (Fin 3 → ℝ) :=
  {w | w ∈ stdSimplex ℝ (Fin 3) ∧ w i ≤ w j}

/-- A half of the standard simplex is closed. -/
theorem isClosed_edgePiece (i j : Fin 3) : IsClosed (edgePiece i j) :=
  (isClosed_stdSimplex _ _).inter (isClosed_le (continuous_apply i) (continuous_apply j))

/-- The affine map which stretches a half over the whole simplex: the middle of the edge goes to
the corner `i`. -/
def edgeStretch (i j : Fin 3) : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.pi fun m ↦ if m = i
    then (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    else if m = j then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) m).toContinuousAffineMap

/-- The weights after stretching a half. -/
theorem edgeStretch_apply (i j : Fin 3) (w : Fin 3 → ℝ) (m : Fin 3) :
    edgeStretch i j w m = if m = i then 2 * w i else if m = j then w j - w i else w m := by
  rw [edgeStretch]
  simp only [ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- Stretching maps a half bijectively onto the simplex. -/
theorem bijOn_edgeStretch {i j : Fin 3} (hij : i ≠ j) :
    BijOn (edgeStretch i j) (edgePiece i j) (stdSimplex ℝ (Fin 3)) := by
  refine ⟨fun w hw ↦ ⟨fun m ↦ ?_, ?_⟩, fun w _ w' _ h ↦ ?_, fun v hv ↦ ?_⟩
  · rw [edgeStretch_apply]
    split_ifs
    · linarith [hw.1.1 i]
    · linarith [hw.2]
    · exact hw.1.1 m
  · have := hw.1.2
    simp only [edgeStretch_apply, Fin.sum_univ_three] at this ⊢
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · have hi := congrFun h i
    have hj := congrFun h j
    simp only [edgeStretch_apply, if_true, if_neg hij.symm] at hi hj
    funext m
    have hm := congrFun h m
    simp only [edgeStretch_apply] at hm
    split_ifs at hm with h₁ h₂ <;> subst_vars <;> linarith
  · refine ⟨fun m ↦ if m = i then v i / 2 else if m = j then v j + v i / 2 else v m,
      ⟨⟨fun m ↦ ?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only
      split_ifs <;> linarith [hv.1 i, hv.1 j, hv.1 m]
    · have := hv.2
      simp only [Fin.sum_univ_three] at this ⊢
      fin_cases i <;> fin_cases j <;> simp at hij this ⊢ <;> linarith
    · dsimp only
      rw [if_pos rfl, if_neg hij.symm, if_pos rfl]
      linarith [hv.1 j]
    · funext m
      simp only [edgeStretch_apply, if_true, if_neg hij.symm]
      split_ifs <;> subst_vars <;> ring

end Canon
