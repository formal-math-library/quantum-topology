import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceTime
import Canon.Lemmas.Tangle.Higher.LittleDisks.Ball
import Canon.Lemmas.Tangle.Higher.LittleDisks.Scale

/-!
# Scaling framed tangles into the unit ball

Every framed tangle in `ℝ^N × ℝ^k` with walls in the first `N` directions is scaled into the open
unit ball of `ℝ^N`, by a factor that depends on its walls alone.  The space of tangles over the ball
is therefore weakly equivalent to that of all tangles.

## Main results

* `HigherCat.isWeakEquivalence_of_deformation`: an injective map onto whose image the target is
  deformed, naturally in the simplices, is a weak equivalence.
* `HigherTangle.isWeakEquivalence_ballTangι`: the tangles over the ball among all tangles.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace HigherCat

open HigherTangle.Bridge

/-- An injective map is a weak equivalence when natural operations with values at the vertices
deform its target onto its image and preserve the image. -/
theorem isWeakEquivalence_of_deformation {A B : SSet.{u}} (i : A ⟶ B)
    (hi : ∀ L, Function.Injective (i.app L))
    (H : ∀ L, B.obj L → (Fin (L.unop.len + 1) → ℝ) → B.obj L)
    (hH : ∀ {L L'} (f : L ⟶ L') (σ : B.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      B.map f (H L σ c) = H L' (B.map f σ) (c ∘ f.unop.toOrderHom))
    (h₀ : ∀ L σ, H L σ (fun _ => 0) = σ) (h₁ : ∀ L σ, ∃ x, i.app L x = H L σ fun _ => 1)
    (hA : ∀ L x c, ∃ x', i.app L x' = H L (i.app L x) c) : IsWeakEquivalence i := by
  choose r hr using h₁
  choose h hh using hA
  have hi' : ∀ {L L'} (f : L ⟶ L') (x : A.obj L), i.app L' (A.map f x) = B.map f (i.app L x) :=
    fun f x => ConcreteCategory.congr_hom (i.naturality f) x
  let ρ : B ⟶ A :=
    { app := fun L => TypeCat.ofHom (r L)
      naturality := fun L L' f => by
        ext σ : 3
        refine hi L' ((hr L' _).trans ?_)
        exact ((hH f σ _).symm.trans (congrArg (B.map f) (hr L σ).symm)).trans (hi' f _).symm }
  have hn : ∀ {L L'} (f : L ⟶ L') (x : A.obj L) (c : Fin (L.unop.len + 1) → ℝ),
      A.map f (h L x c) = h L' (A.map f x) (c ∘ f.unop.toOrderHom) := fun {L L'} f x c => by
    refine hi L' ((hi' f _).trans ?_)
    rw [hh, hh, hH, hi']
  refine isWeakEquivalence_of_homotopyInverse i ρ (Eq.symm ?_) (Eq.symm ?_)
  · exact HomotopyClass.mk_eq_of_homotopy
      { h := cylinderMap h hn
        h₀ := ι₀_cylinderMap h hn fun L x => hi L ((hh L x _).trans (h₀ L _))
        h₁ := ι₁_cylinderMap h hn fun L x => hi L ((hh L x _).trans (hr L _).symm)
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
  · exact HomotopyClass.mk_eq_of_homotopy
      { h := cylinderMap H hH
        h₀ := ι₀_cylinderMap H hH fun L σ => h₀ L σ
        h₁ := ι₁_cylinderMap H hH fun L σ => (hr L σ).symm
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }

end HigherCat

namespace HigherTangle

open HigherBord HigherCat Bridge

variable {N k l l' : ℕ} {K : Fin (N + k) → ℕ} (σ : TangSimplex 0 N k K l)

/-- A family lies over the unit ball when the squares of the first coordinates of its points sum to
less than one. -/
theorem TangSimplex.inBall_iff : σ.InBall ↔
    ∀ x ∈ σ.M, ∑ i : Fin N, x.2.1 (Fin.castAdd k i) ^ 2 < 1 := by
  refine forall₂_congr fun x _ => ?_
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp

/-- The sum of the squares of the positions of the outer walls of the first `N` directions. -/
noncomputable def wallBound (s : ExtSimplex l) : ℝ :=
  ∑ i : Fin N, ((σ.I (Fin.castAdd k i)).a 0 s ^ 2 + (σ.I (Fin.castAdd k i)).b (Fin.last _) s ^ 2)

/-- The sum of squares of the positions of the walls is not negative. -/
theorem wallBound_nonneg (s : ExtSimplex l) : 0 ≤ wallBound σ s :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The sum of squares of the positions of the walls is smooth. -/
theorem isSmooth_wallBound : ExtSimplex.IsSmooth (wallBound σ) := by
  choose A hA hAa using fun i : Fin N => (σ.I (Fin.castAdd k i)).smooth_a 0
  choose B hB hBb using fun i : Fin N => (σ.I (Fin.castAdd k i)).smooth_b (Fin.last _)
  exact ⟨fun y => ∑ i, (A i y ^ 2 + B i y ^ 2),
    ContDiff.sum fun i _ => ((hA i).pow 2).add ((hB i).pow 2),
    fun s => Finset.sum_congr rfl fun i _ => by rw [hAa, hBb]⟩

/-- The points of a family of tangles lie between its outer walls. -/
theorem TangSimplex.sum_sq_le_wallBound {x : Total 0 (N + k) l} (hx : x ∈ σ.M) :
    ∑ i : Fin N, x.2.1 (Fin.castAdd k i) ^ 2 ≤ wallBound σ x.2.2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h1, h2⟩ := σ.subset_box x hx (Fin.castAdd k i)
  rcases le_total 0 (x.2.1 (Fin.castAdd k i)) with h | h <;> nlinarith

/-- The family of tangles scaled towards the unit ball, with times given at the vertices. -/
noncomputable def towardsBall (c : Fin (l + 1) → ℝ) : TangSimplex 0 N k K l :=
  σ.scaleHead (fun s => (0 - moveTime c s) * wallBound σ s)
    (((ExtSimplex.isSmooth_const 0).sub (isSmooth_moveTime c)).mul (isSmooth_wallBound σ))

/-- Scaling towards the ball is natural in the simplex. -/
theorem towardsBall_spatial (f : Fin (l' + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    (towardsBall σ c).spatial f = towardsBall (σ.spatial f) (c ∘ f) := by
  refine (TangSimplex.scaleHead_spatial _ _ σ f).symm.trans ?_
  have e : (fun s => (0 - moveTime c (ExtSimplex.map f s)) * wallBound σ (ExtSimplex.map f s)) =
      fun s => (0 - moveTime (c ∘ f) s) * wallBound (σ.spatial f) s :=
    funext fun s => by rw [moveTime_map]; rfl
  simp only [towardsBall, e]

/-- At the beginning nothing is scaled. -/
theorem towardsBall_zero : towardsBall σ (fun _ => 0) = σ :=
  σ.scaleHead_eq_self _ _ fun s => by
    rw [(moveTime_frameTime_of_zero s fun _ => rfl).1, sub_zero, zero_mul]

/-- The first coordinates of the points of the scaled family. -/
theorem exists_of_mem_towardsBall {c : Fin (l + 1) → ℝ} {y : Total 0 (N + k) l}
    (hy : y ∈ (towardsBall σ c).M) : ∃ x ∈ σ.M, ∑ i : Fin N, y.2.1 (Fin.castAdd k i) ^ 2 =
      Real.exp ((0 - moveTime c x.2.2) * wallBound σ x.2.2) ^ 2 *
        ∑ i : Fin N, x.2.1 (Fin.castAdd k i) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := (σ.scaleHead_M _ _).subset hy
  refine ⟨x, hx, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [joinTotal, headScale, headTotal, mul_pow]

/-- At the end the family lies over the ball. -/
theorem inBall_towardsBall_one : (towardsBall σ fun _ => 1).InBall := by
  refine (TangSimplex.inBall_iff _).2 fun y hy => ?_
  obtain ⟨x, hx, h⟩ := exists_of_mem_towardsBall σ hy
  rw [h, (moveTime_frameTime_of_one x.2.2 fun _ => rfl).1, zero_sub, neg_one_mul]
  have h1 := σ.sum_sq_le_wallBound hx
  have h2 := Real.add_one_le_exp (wallBound σ x.2.2)
  have h3 : Real.exp (-wallBound σ x.2.2) * Real.exp (wallBound σ x.2.2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-wallBound σ x.2.2)
  have h5 := mul_le_mul_of_nonneg_left h2 h4.le
  have h6 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.exp (-wallBound σ x.2.2)))
  nlinarith

/-- A family over the ball stays there. -/
theorem TangSimplex.InBall.towardsBall {σ : TangSimplex 0 N k K l} (h : σ.InBall)
    (c : Fin (l + 1) → ℝ) : (towardsBall σ c).InBall := by
  refine (TangSimplex.inBall_iff _).2 fun y hy => ?_
  obtain ⟨x, hx, e⟩ := exists_of_mem_towardsBall σ hy
  have h1 : Real.exp ((0 - moveTime c x.2.2) * wallBound σ x.2.2) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (moveTime_mem c x.2.2).1) (wallBound_nonneg σ _))
  rw [e]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (pow_le_one₀ (Real.exp_pos _).le h1)).trans_lt (σ.inBall_iff.1 h x hx)

/-- **The tangles over the unit ball**: their inclusion in all framed tangles is a weak equivalence
at every level. -/
theorem isWeakEquivalence_ballTangι (X : (Fin (N + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((ballTangι N k).app X) :=
  isWeakEquivalence_of_deformation _ (fun _ => Subtype.val_injective)
    (fun L (σ : TangSimplex 0 N k (fun i => (X.unop i).len) L.unop.len) c => towardsBall σ c)
    (fun f σ c => towardsBall_spatial σ f.unop.toOrderHom c) (fun _ σ => towardsBall_zero σ)
    (fun _ σ => ⟨⟨_, inBall_towardsBall_one σ⟩, rfl⟩) fun _ x c => ⟨⟨_, x.2.towardsBall c⟩, rfl⟩

end HigherTangle
