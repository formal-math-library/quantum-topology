import Canon.Lemmas.StatementNotions.PLPolytope.Cone
import Canon.Lemmas.StatementNotions.PLTopology.Embeddings

/-!
# Manifolds near their points

The orthant is piecewise linearly homeomorphic to a half space.  So near each of its points a
compact piecewise-linear manifold of positive dimension is a half space.

## Main definitions

* `PLTopology.unfold`, `PLTopology.refold`: the orthant as a half space.

## Main results

* `PLTopology.exists_sameGerm_halfSpace`: a manifold near one of its points.
-/

open Set Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLTopology

variable {k : ℕ}

theorem isPiecewiseAffine_inf' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ i, IsPiecewiseAffine (f i)) :
    IsPiecewiseAffine fun x ↦ s.inf' hs fun i ↦ f i x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hf a).min ih

/-- The coordinates of the orthant in which it is a half space: the smallest coordinate, and the
differences from the first one. -/
def unfold (z : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (Finset.univ.inf' Finset.univ_nonempty z) fun j ↦ z j.succ - z 0

/-- The inverse of `unfold`. -/
def refold (u : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ := foldPoint (fun j ↦ u j.succ) i + u 0

theorem isPiecewiseAffine_unfold : IsPiecewiseAffine (unfold (k := k)) :=
  .pi <| Fin.cases (isPiecewiseAffine_inf' Finset.univ_nonempty fun i ↦ .apply .id i)
    fun _ ↦ (IsPiecewiseAffine.id.apply _).sub (IsPiecewiseAffine.id.apply _)

theorem isPiecewiseAffine_refold : IsPiecewiseAffine (refold (k := k)) := by
  have h (i : Fin (k + 1)) : IsPiecewiseAffine fun u : Fin (k + 1) → ℝ ↦
      Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ u j.succ) i :=
    Fin.cases (by simpa using IsPiecewiseAffine.const 0)
      (fun j ↦ by simpa using IsPiecewiseAffine.id.apply j.succ) i
  exact .pi fun i ↦ ((h i).sub (isPiecewiseAffine_inf' _ h)).add (IsPiecewiseAffine.id.apply 0)

theorem inf'_sub (z : Fin (k + 1) → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ z i - c) =
      Finset.univ.inf' Finset.univ_nonempty z - c :=
  (map_finset_inf' (OrderIso.subRight c) Finset.univ_nonempty z).symm

theorem refold_unfold (z : Fin (k + 1) → ℝ) : refold (unfold z) = z := by
  have h : (Fin.cons 0 fun j ↦ unfold z j.succ : Fin (k + 1) → ℝ) = fun l ↦ z l - z 0 :=
    funext fun l ↦ Fin.cases (by simp) (fun j ↦ by simp [unfold]) l
  ext i
  rw [refold, foldPoint, h, inf'_sub, unfold, Fin.cons_zero]
  ring

theorem unfold_refold (u : Fin (k + 1) → ℝ) : unfold (refold u) = u := by
  set c : Fin (k + 1) → ℝ := Fin.cons 0 fun j ↦ u j.succ with hc
  have h : refold u = fun i ↦ c i - (Finset.univ.inf' Finset.univ_nonempty c - u 0) :=
    funext fun i ↦ by rw [refold, foldPoint, ← hc]; ring
  refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · rw [unfold, Fin.cons_zero, h, inf'_sub]
    ring
  · simp only [unfold, h, hc, Fin.cons_succ, Fin.cons_zero]
    ring

/-- The half space in `ℝᵏ⁺¹`. -/
abbrev halfSpace (k : ℕ) : Set (Fin (k + 1) → ℝ) := {u | 0 ≤ u 0}

theorem unfold_mem_halfSpace_iff {w : Fin (k + 1) → ℝ} :
    unfold w ∈ halfSpace k ↔ w ∈ orthant (k + 1) := by
  simp [unfold, Pi.le_def]

/-- Near each of its points the orthant is a half space. -/
theorem sameGerm_orthant_halfSpace {w : Fin (k + 1) → ℝ} (hw : w ∈ orthant (k + 1)) :
    SameGerm (orthant (k + 1)) w (halfSpace k) (unfold w) :=
  sameGerm_iff.2 ⟨_, subset_rfl, _, subset_rfl, self_mem_nhdsWithin, self_mem_nhdsWithin,
    .ofPiecewiseAffine isPiecewiseAffine_unfold isPiecewiseAffine_refold
      (fun _ h ↦ unfold_mem_halfSpace_iff.2 h)
      (fun _ h ↦ unfold_mem_halfSpace_iff.1 (by rwa [unfold_refold]))
      (fun w _ ↦ refold_unfold w) fun u _ ↦ unfold_refold u, hw, rfl⟩

/-- The boundary points of a half space. -/
theorem mem_boundarySet_halfSpace_iff {u : Fin (k + 1) → ℝ} (hu : u ∈ halfSpace k) :
    u ∈ boundarySet (k + 1) (halfSpace k) ↔ u 0 = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, unfold w = u := ⟨_, unfold_refold u⟩
  have hw := unfold_mem_halfSpace_iff.1 hu
  rw [← mem_boundarySet_iff_of_sameGerm (sameGerm_orthant_halfSpace hw),
    mem_boundarySet_orthant_iff hw]
  constructor
  · rintro ⟨i, hi⟩
    exact ((Finset.inf'_le _ (Finset.mem_univ i)).trans hi.le).antisymm hu
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    exact fun h ↦ ⟨i, hi.symm.trans h⟩

/-- Near each of its points a manifold is a half space. -/
theorem exists_sameGerm_halfSpace {V : Manifold (k + 1)} (z : V) :
    ∃ p : Fin (k + 1) → ℝ, SameGerm V.carrier (z : Fin V.ambientDim → ℝ) (halfSpace k) p := by
  obtain ⟨w, hw⟩ := exists_sameGerm_orthant (V.isLocallyCube z z.2) z.2
  exact ⟨_, hw.trans (sameGerm_orthant_halfSpace hw.symm.choose_spec.choose_spec.mem)⟩

end PLTopology
