/-
Every oriented manifold can be cut along an oriented hypersurface.
-/
import Canon.Lemmas.Manifold.CutAlongModel.Faces
import Canon.Lemmas.Manifold.CutAlongModel.OrientedBicollar
import Canon.Lemmas.Manifold.CutAlongModel.Outward
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The cut along an oriented hypersurface

## Main results

* `Manifold.exists_oriented_isCutAlong`: an oriented manifold with boundary is cut along a compact
  oriented hypersurface in its interior; the boundary of what results consists of the old boundary
  and of two copies of the hypersurface with opposite orientations.
-/

open Set Function Topology Module ComplementaryLemmas
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] {D Y : Type} [TopologicalSpace D] [CompactSpace D]
  [ChartedSpace G D] [IsManifold J ∞ D] [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace G Y]
  [IsManifold J ∞ Y] {oX : Orientation (𝓡∂ n) X} {oD : Orientation J D} (oY : Orientation J Y)
  {i : D → X} {e : Y → X}

/-- **The cut along an oriented hypersurface exists.** -/
theorem exists_oriented_isCutAlong (hi : ContMDiff J (𝓡∂ n) ∞ i) (hD : oD.IsBoundary i oX)
    (he : ContMDiff J (𝓡∂ n) ∞ e) (hinj : Injective e)
    (hed : ∀ y, Injective (mfderiv J (𝓡∂ n) e y)) (hint : ∀ y, (𝓡∂ n).IsInteriorPoint (e y)) :
    ∃ (X' : Set X) (_ : ChartedSpace (EuclideanHalfSpace n) X') (_ : IsManifold (𝓡∂ n) ∞ X')
      (oX' : Orientation (𝓡∂ n) X') (π : X' → X) (j : D → X') (jp jm : Y → X'),
      IsCutAlong (𝓡∂ n) (𝓡∂ n) J e π jp jm ∧ oX'.Preserves oX π ∧ ContMDiff J (𝓡∂ n) ∞ j ∧
        π ∘ j = i ∧ (oD.sum (oY.sum (-oY))).IsBoundary (Sum.elim j (Sum.elim jp jm)) oX' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : finrank ℝ F + 1 = n := hD.2.2.2.2.choose.trans finrank_euclideanSpace_fin
  obtain ⟨B, hB, hBi, hB0, hBo⟩ :=
    exists_orientedBicollar oX oY he hinj hed hD.2.2.2.2.choose hint
  obtain ⟨cs, im, jp, jm, hjp, hjm, hval, hbij, hsm, hcut⟩ :=
    exists_isCutAlong_of_bicollar hB hBi hd
  rw [show (fun y => B (y, 0)) = e from funext hB0] at hcut
  set π : bicollarCompl B → X := bicollarMap B lineFold ∘ Subtype.val with hπ
  obtain ⟨-, ⟨-, -, -, hei⟩, ⟨hps, hpe, -⟩, ⟨hms, hme, -⟩, hdis, ⟨hπs, -, -, hπb⟩,
    ⟨hπp, hπm, hπe, hπi⟩, hbd⟩ := id hcut
  -- the old boundary is off the bicollar
  have hiB : ∀ d, i d ∉ range B := fun d ⟨q, hq⟩ => by
    have h1 : i d ∈ (𝓡∂ n).boundary X := hD.2.2.1 ▸ mem_range_self d
    rw [← hq] at h1
    exact (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).1 (((hB q).isInteriorPoint_iff hn).1
      BoundarylessManifold.isInteriorPoint)) h1
  have hie : ∀ d, i d ∉ range e := fun d ⟨y, hy⟩ => hiB d ⟨(y, 0), (hB0 y).trans hy⟩
  let j : D → bicollarCompl B := fun d => ⟨i d, mem_bicollarCompl_of_notMem (hiB d)⟩
  have hj : ContMDiff J (𝓡∂ n) ∞ j := hsm hi
  have hπj : π ∘ j = i := funext fun d => bicollarMap_of_notMem_range (hiB d) _
  have ho := oX.preserves_comap π (hπs.of_le (by simp)) hπb
  refine ⟨_, cs, im, oX.comap π (hπs.of_le (by simp)) hπb, π, j, jp, jm, hcut, ho, hj, hπj, ?_⟩
  have hbj : ∀ d, j d ∈ (𝓡∂ n).boundary (bicollarCompl B) := fun d => by
    rw [hbd, mem_union, mem_preimage, ← comp_apply (f := π), hπj, ← hD.2.2.1]
    exact Or.inl (mem_range_self d)
  have hbp : ∀ y, jp y ∈ (𝓡∂ n).boundary (bicollarCompl B) := fun y =>
    hbd ▸ Or.inr (Or.inl (mem_range_self y))
  have hbm : ∀ y, jm y ∈ (𝓡∂ n).boundary (bicollarCompl B) := fun y =>
    hbd ▸ Or.inr (Or.inr (mem_range_self y))
  have hf := isOrientedFace_of_comp hπs ho rfl hj hbj
    (hπj ▸ ((OrientedFace.isBoundary_iff hi).1 hD).1)
  -- the two copies of the hypersurface
  have hβd : ∀ p : ℝ × Y, HasMFDerivAt (𝓘(ℝ, ℝ).prod J) (𝓡∂ n) (fun p => B (p.2, p.1)) p
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (p.2, p.1)).comp
        ((ContinuousLinearMap.snd ℝ ℝ F).prod (ContinuousLinearMap.fst ℝ ℝ F))) := fun p =>
    ((hB (p.2, p.1)).mdifferentiableAt hn).hasMFDerivAt.comp p
      ((hasMFDerivAt_snd p).prodMk (hasMFDerivAt_fst p))
  have hβ : MDifferentiable (𝓘(ℝ, ℝ).prod J) (𝓡∂ n) fun p : ℝ × Y => B (p.2, p.1) := fun p =>
    (hβd p).mdifferentiableAt
  have hβ0 : ∀ (y : Y) (a b : ℝ) (u : F), b = a →
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ n) B (y, (0 : ℝ)) (u, b) : EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ n) (fun p : ℝ × Y => B (p.2, p.1)) ((0 : ℝ), y) (a, u) := by
    rintro y _ b u rfl
    exact (DFunLike.congr_fun (hβd ((0 : ℝ), y)).mfderiv (b, u)).symm
  have hfp := (isOrientedFace_of_line hπs ho (hd.trans finrank_euclideanSpace_fin.symm) hps hbp hβ
    (fun y => (hB0 y).trans (congrFun hπp y).symm) hBo (fun a => 0 < a) fun y v hv => by
      obtain ⟨u, a, ha, h⟩ := exists_mfderiv_of_isOutwardPointing hB hBi hval hbij hv (s := -1)
        (by rw [abs_neg, abs_one]) (hjp y)
      exact ⟨a, u, ha, h.trans (hβ0 y _ _ _ (by ring))⟩).1 fun _ => id
  have hfm := (isOrientedFace_of_line hπs ho (hd.trans finrank_euclideanSpace_fin.symm) hms hbm hβ
    (fun y => (hB0 y).trans (congrFun hπm y).symm) hBo (fun a => a < 0) fun y v hv => by
      obtain ⟨u, a, ha, h⟩ := exists_mfderiv_of_isOutwardPointing hB hBi hval hbij hv (s := 1)
        abs_one (hjm y)
      exact ⟨-a, u, neg_neg_of_pos ha, h.trans (hβ0 y _ _ _ (by ring))⟩).2 fun _ => id
  refine OrientedFace.isBoundary_sum hf (OrientedFace.sumElim hfp hfm) ?_ ?_ ?_ ?_
  · exact fun d d' h => hD.2.1.injective (congrArg Subtype.val h)
  · exact hpe.injective.sumElim hme.injective fun a b h => disjoint_left.1 hdis ⟨a, rfl⟩ ⟨b, h.symm⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨d, rfl⟩ h
    rw [Set.Sum.elim_range, ← hπe, mem_preimage, ← comp_apply (f := π), hπj] at h
    exact hie d h
  · rw [hbd, Set.Sum.elim_range]
    congr 1
    refine Subset.antisymm (range_subset_iff.2 fun d => ?_) fun x hx => ?_
    · rw [mem_preimage, ← comp_apply (f := π), hπj, ← hD.2.2.1]
      exact mem_range_self d
    · rw [mem_preimage, ← hD.2.2.1] at hx
      obtain ⟨d, hd⟩ := hx
      refine ⟨d, hπi (fun h => hie d ?_) (fun h => hie d (hd ▸ h)) ((congrFun hπj d).trans hd)⟩
      rwa [mem_preimage, ← comp_apply (f := π), hπj] at h

end Manifold

end
