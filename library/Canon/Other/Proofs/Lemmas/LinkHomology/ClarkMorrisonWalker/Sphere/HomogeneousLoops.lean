import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Loops

/-!
# Loops and isotopies given in space

A pair of a vector and a weight stands for the point of space that is the quotient, or for the
pole at weight zero. Continuous paths of pairs give loops of the pole, and smooth families of
curves in space give isotopies off the pole.

## Main definitions

* `SphereTurn.homPoint`, `Link.IsPairLoopOff`;
* `SphereIsotopy.ofFamily`.

## Main results

* `Link.IsPairLoopOff.isLoopOff`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

open SphereTurn

namespace SphereTurn

variable {Y : EuclideanSpace ℝ (Fin 3)} {w : ℝ}

/-- The point of the sphere over the point `Y / w` of space, the pole at weight zero. -/
def homPoint (Y : EuclideanSpace ℝ (Fin 3)) (w : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (sqLength Y + w ^ 2)⁻¹ • !₂[2 * w * Y 0, 2 * w * Y 1, 2 * w * Y 2, sqLength Y - w ^ 2]

theorem sqLength_eq_norm_sq (Y : EuclideanSpace ℝ (Fin 3)) : sqLength Y = ‖Y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sqLength]

theorem sqLength_add_sq_pos (h : Y ≠ 0 ∨ w ≠ 0) : 0 < sqLength Y + w ^ 2 := by
  rw [sqLength_eq_norm_sq]
  rcases h with h | h
  · linarith [sq_nonneg w, pow_pos (norm_pos_iff.2 h) 2]
  · linarith [sq_nonneg ‖Y‖, sq_pos_of_ne_zero h]

theorem norm_homPoint (h : Y ≠ 0 ∨ w ≠ 0) : ‖homPoint Y w‖ = 1 := by
  have h0 := (sqLength_add_sq_pos h).ne'
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [sq_norm]
  simp [homPoint, sqLength] at h0 ⊢
  field_simp
  ring

theorem homPoint_zero_weight (h : Y ≠ 0) : homPoint Y 0 = pole := by
  have h0 : sqLength Y ≠ 0 := by simpa using (sqLength_add_sq_pos (w := 0) (.inl h)).ne'
  ext i
  fin_cases i <;> simp [homPoint, pole, h0]

theorem homPoint_eq_toSphereThree (hw : w ≠ 0) :
    homPoint Y w = (toSphereThree (w⁻¹ • Y)).1 := by
  have h0 := (sqLength_add_sq_pos (Y := Y) (.inr hw)).ne'
  ext i
  fin_cases i <;> simp [homPoint, toSphereThree, SphereThree.mk', sqLength] at h0 ⊢ <;> field_simp

theorem contDiff_homPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 3)} {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, f x ≠ 0 ∨ g x ≠ 0) : ContDiff ℝ ∞ fun x => homPoint (f x) (g x) := by
  have hc := contDiff_euclidean.1 hf
  have hs : ContDiff ℝ ∞ fun x => sqLength (f x) :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  refine ((hs.add (hg.pow 2)).inv fun x => (sqLength_add_sq_pos (h x)).ne').smul
    (contDiff_euclidean.2 fun j => ?_)
  fin_cases j
  exacts [(contDiff_const.mul hg).mul (hc 0), (contDiff_const.mul hg).mul (hc 1),
    (contDiff_const.mul hg).mul (hc 2), hs.sub (hg.pow 2)]

theorem continuous_homPoint {E : Type*} [TopologicalSpace E]
    {f : E → EuclideanSpace ℝ (Fin 3)} {g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≠ 0 ∨ g x ≠ 0) : Continuous fun x => homPoint (f x) (g x) := by
  have hc : ∀ j, Continuous fun x => f x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hf
  have hs : Continuous fun x => sqLength (f x) :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  refine ((hs.add (hg.pow 2)).inv₀ fun x => (sqLength_add_sq_pos (h x)).ne').smul
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
  fin_cases j
  exacts [(continuous_const.mul hg).mul (hc 0), (continuous_const.mul hg).mul (hc 1),
    (continuous_const.mul hg).mul (hc 2), hs.sub (hg.pow 2)]

theorem toSphereThree_ne_homPoint {p : EuclideanSpace ℝ (Fin 3)} (h : Y ≠ 0 ∨ w ≠ 0)
    (hne : w ≠ 0 → p ≠ w⁻¹ • Y) : (toSphereThree p).1 ≠ homPoint Y w := fun e => by
  rcases eq_or_ne w 0 with rfl | hw
  · exact toSphereThree_ne_pole p (e.trans (homPoint_zero_weight (h.resolve_right (by simp))))
  · exact hne hw (toSphereThree_injective (Subtype.ext (e.trans (homPoint_eq_toSphereThree hw))))

end SphereTurn

namespace Link

/-- A path of pairs that gives a loop of the pole off the link. -/
structure IsPairLoopOff (A : Link) (Y : ℝ → EuclideanSpace ℝ (Fin 3)) (w : ℝ → ℝ) : Prop where
  ne_zero : ∀ s, Y s ≠ 0 ∨ w s ≠ 0
  eq_zero : ∀ s, s ≤ 0 ∨ 1 ≤ s → w s = 0
  ne_curve : ∀ s, w s ≠ 0 → ∀ i t, A.curve i t ≠ (w s)⁻¹ • Y s

variable {A : Link} {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {w : ℝ → ℝ}

theorem IsPairLoopOff.isLoopOff (h : A.IsPairLoopOff Y w) (hY : Continuous Y)
    (hw : Continuous w) : A.IsLoopOff fun s => homPoint (Y s) (w s) where
  continuous := continuous_homPoint hY hw h.ne_zero
  norm_eq s := norm_homPoint (h.ne_zero s)
  eq_of_nonpos s hs := by
    rw [h.eq_zero s (.inl hs), homPoint_zero_weight]
    exact (h.ne_zero s).resolve_right (by simp [h.eq_zero s (.inl hs)])
  eq_of_one_le s hs := by
    rw [h.eq_zero s (.inr hs), homPoint_zero_weight]
    exact (h.ne_zero s).resolve_right (by simp [h.eq_zero s (.inr hs)])
  ne_curve i s t := toSphereThree_ne_homPoint (h.ne_zero s) fun hw0 => h.ne_curve s hw0 i t

end Link

namespace SphereIsotopy

/-- The isotopy given by a smooth family of links in space. -/
def ofFamily {A B : Link} (e : Fin A.numComponents ≃ Fin B.numComponents)
    (c : Fin A.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i))) (hper : ∀ i s, Periodic (c i s) 1)
    (hd : ∀ i s t, deriv (c i s) t ≠ 0)
    (hinj : ∀ i j s t t', c i s t = c j s t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (h0 : ∀ i s, s ≤ 0 → c i s = A.curve i)
    (h1 : ∀ i s t, 1 ≤ s → c i s t = B.curve (e i) t) :
    SphereIsotopy A.toSphereLink B.toSphereLink where
  curve i s t := (toSphereThree (c i s t)).1
  norm_curve i s t := mem_sphere_zero_iff_norm.1 (toSphereThree (c i s t)).2
  smooth i := contDiff_coe_toSphereThree.comp (hc i)
  periodic i s t := by simp only [hper i s t]
  deriv_ne_zero i s t := deriv_coe_toSphereThree_comp_ne_zero
    ((((hc i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) t) (hd i s t)
  eq_imp i j s t t' h := hinj i j s t t' (toSphereThree_injective (Subtype.ext h))
  start_eq i s hs := funext fun t => by
    simp only [h0 i s hs]
    rfl
  component := e
  reparam _ := .id
  final_eq i s t hs := by
    simp only [h1 i s t hs]
    rfl

end SphereIsotopy

end Canon

end
