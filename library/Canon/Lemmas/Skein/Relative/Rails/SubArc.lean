/-
Sub-arcs of boundary arcs and of systems of framed points.
-/
import Canon.Lemmas.Skein.Relative.Rails.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sub-arcs and systems of framed points

Basic facts on reparametrisations onto sub-arcs (`Skein.IsSubArcParam`) and boundary arcs
(`Skein.IsFramedArc`), the description of a system of framed points on the boundary of a
manifold as a family of pairwise disjoint boundary arcs, and the transfer of the equivalence of
arcs to systems: for an equivalence relation `r` on systems which contains the passage from one
arc to a sub-arc, an arc of a system may be replaced by any arc equivalent to it, at the cost of
shrinking the other arcs about their centres (`Skein.exists_rel_update_of_arcEquiv`).
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

namespace IsSubArcParam

variable {φ ψ : ℝ → ℝ}

/-- A reparametrisation onto a sub-arc is strictly increasing on `[-1, 1]`. -/
theorem strictMonoOn (h : IsSubArcParam φ) : StrictMonoOn φ (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.1.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  have := h.2.1 t (Ioo_subset_Icc_self ht)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at this

/-- A map that agrees on `[-1, 1]` with a reparametrisation onto a sub-arc is one. -/
theorem congr (h : IsSubArcParam φ) (hψ : EqOn ψ φ (Icc (-1) 1)) : IsSubArcParam ψ := by
  refine ⟨h.1.congr hψ, fun t ht => ?_, fun t ht => ?_⟩
  · rw [derivWithin_congr hψ (hψ ht)]
    exact h.2.1 t ht
  · rw [hψ ht]
    exact h.2.2 ht

/-- The composition of two reparametrisations onto sub-arcs is one. -/
theorem comp (h : IsSubArcParam φ) (h' : IsSubArcParam ψ) : IsSubArcParam (φ ∘ ψ) := by
  refine ⟨h.1.comp h'.1 h'.2.2, fun t ht => ?_, h.2.2.comp h'.2.2⟩
  rw [derivWithin_comp t (h.1.differentiableOn (by simp) _ (h'.2.2 ht))
    (h'.1.differentiableOn (by simp) t ht) h'.2.2]
  exact mul_pos (h.2.1 _ (h'.2.2 ht)) (h'.2.1 t ht)

/-- An increasing affine map which maps `[-1, 1]` into itself is a reparametrisation onto a
sub-arc. -/
theorem affine {c d : ℝ} (hc : 0 < c) (h1 : -1 ≤ d - c) (h2 : d + c ≤ 1) :
    IsSubArcParam fun t => d + c * t := by
  refine ⟨by fun_prop, fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) t :=
      uniqueDiffOn_Icc (by norm_num) t ht
    have hd : HasDerivAt (fun t : ℝ => d + c * t) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add d
    rw [hd.hasDerivWithinAt.derivWithin hu]
    exact hc
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2]

end IsSubArcParam

/-- The identity is a reparametrisation onto a sub-arc. -/
theorem isSubArcParam_id : IsSubArcParam fun t : ℝ => t := by
  have := IsSubArcParam.affine (c := 1) (d := 0) one_pos (by norm_num) (by norm_num)
  simpa using this

section Arc

variable {X Y : Set W} {α β : ℝ → W} {φ : ℝ → ℝ}

/-- The velocity of a reparametrised arc does not vanish where the velocity of the arc does
not. -/
theorem mfderivWithin_comp_ne_zero (hα : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ α (Icc (-1) 1))
    (hφ : IsSubArcParam φ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : mfderivWithin 𝓘(ℝ, ℝ) I α (Icc (-1) 1) (φ t) ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) I (α ∘ φ) (Icc (-1) 1) t ≠ 0 := by
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht
  have hφd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc (-1) 1) t :=
    (hφ.1.differentiableOn (by simp) t ht).mdifferentiableWithinAt
  have had : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I α (Icc (-1) 1) (φ t) :=
    (hα (φ t) (hφ.2.2 ht)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp t had hφd hφ.2.2 huniq
  intro h0
  rw [hcomp] at h0
  apply h
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) I α (Icc (-1) 1) (φ t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc (-1) 1) t (1 : ℝ)) = 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ φ (Icc (-1) 1) t (1 : ℝ) = derivWithin φ (Icc (-1) 1) t • (1 : ℝ) := by
    simp [derivWithin]
  refine ContinuousLinearMap.ext_ring ?_
  erw [h2, map_smul] at h1
  have hne : derivWithin φ (Icc (-1) 1) t ≠ 0 := (hφ.2.1 t ht).ne'
  exact ((smul_eq_zero.1 h1).resolve_left hne).trans rfl

/-- A sub-arc of a boundary arc is a boundary arc. -/
theorem IsFramedArc.comp (hα : IsFramedArc I X α) (hφ : IsSubArcParam φ) :
    IsFramedArc I X (α ∘ φ) :=
  ⟨hα.1.comp (contMDiffOn_iff_contDiffOn.2 hφ.1) hφ.2.2,
    fun _ ht => mfderivWithin_comp_ne_zero hα.1 hφ ht (hα.2.1 _ (hφ.2.2 ht)),
    hα.2.2.1.comp hφ.strictMonoOn.injOn hφ.2.2, fun _ ht => hα.2.2.2 _ (hφ.2.2 ht)⟩

/-- A map that agrees on `[-1, 1]` with a boundary arc is a boundary arc. -/
theorem IsFramedArc.congr (hα : IsFramedArc I X α) (h : EqOn β α (Icc (-1) 1)) :
    IsFramedArc I X β := by
  refine ⟨hα.1.congr h, fun t ht h0 => ?_, fun t ht t' ht' htt => ?_, fun t ht => ?_⟩
  · exact hα.2.1 t ht ((mfderivWithin_congr_of_mem h ht).symm.trans h0)
  · exact hα.2.2.1 ht ht' (by rw [← h ht, ← h ht', htt])
  · rw [h ht]
    exact hα.2.2.2 t ht

/-- A boundary arc that misses a set misses every subset of it. -/
theorem IsFramedArc.mono (hα : IsFramedArc I X α) (h : Y ⊆ X) : IsFramedArc I Y α :=
  ⟨hα.1, hα.2.1, hα.2.2.1, fun t ht => ⟨(hα.2.2.2 t ht).1, fun hy => (hα.2.2.2 t ht).2 (h hy)⟩⟩

/-- A boundary arc is equivalent to each of its sub-arcs. -/
theorem IsFramedArc.arcEquiv_comp (hα : IsFramedArc I X α) (hφ : IsSubArcParam φ) :
    ArcEquiv I X (α ∘ φ) α :=
  Relation.EqvGen.rel _ _ ⟨hα.comp hφ, hα, φ, hφ, fun _ _ => rfl⟩

/-- Two boundary arcs that agree on `[-1, 1]` are equivalent. -/
theorem IsFramedArc.arcEquiv_congr (hα : IsFramedArc I X α) (h : EqOn β α (Icc (-1) 1)) :
    ArcEquiv I X β α :=
  Relation.EqvGen.rel _ _ ⟨hα.congr h, hα, fun t => t, isSubArcParam_id, h⟩

end Arc

section System

variable [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ ξ' : Fin k → ℝ → W}

/-- A system of framed points on the boundary of `W` is a family of boundary arcs with pairwise
disjoint images. -/
theorem isFramedPoints_univ_iff :
    IsFramedPoints I univ ξ ↔ (∀ i, IsFramedArc I ∅ (ξ i)) ∧
      ∀ i j, i ≠ j → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ i t ≠ ξ j t' := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ⟨h1 i, h2 i, fun t ht t' ht' h => (h3 i i t ht t' ht' h).2, fun t ht => ?_⟩,
      fun i j hij t ht t' ht' h => hij (h3 i j t ht t' ht' h).1⟩
    have := h4 i t ht
    simp only [regionBoundary, frontier_univ, univ_inter, empty_union] at this
    exact ⟨this, notMem_empty _⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i).1, fun i => (h1 i).2.1, fun i j t ht t' ht' h => ?_, fun i t ht => ?_⟩
    · by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (h1 i).2.2.1 ht ht' h⟩
      · exact absurd h (h2 i j hij t ht t' ht')
    · simp only [regionBoundary, frontier_univ, univ_inter, empty_union]
      exact ((h1 i).2.2.2 t ht).1

/-- A system that agrees on `[-1, 1]` with a system of framed points is one. -/
theorem IsFramedPoints.congr_univ (hξ : IsFramedPoints I univ ξ)
    (h : ∀ j, EqOn (ξ' j) (ξ j) (Icc (-1) 1)) : IsFramedPoints I univ ξ' := by
  rw [isFramedPoints_univ_iff] at hξ ⊢
  refine ⟨fun i => (hξ.1 i).congr (h i), fun i j hij t ht t' ht' => ?_⟩
  rw [h i ht, h j ht']
  exact hξ.2 i j hij t ht t' ht'

/-- Replacing one arc of a system of framed points by a boundary arc disjoint from the other
arcs gives a system of framed points. -/
theorem IsFramedPoints.update_univ (hξ : IsFramedPoints I univ ξ) (i : Fin k) {β : ℝ → W}
    (hβ : IsFramedArc I ∅ β)
    (hdisj : ∀ j, j ≠ i → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, β t ≠ ξ j t') :
    IsFramedPoints I univ (Function.update ξ i β) := by
  rw [isFramedPoints_univ_iff] at hξ ⊢
  refine ⟨fun j => ?_, fun j j' hjj t ht t' ht' => ?_⟩
  · by_cases hj : j = i
    · subst hj
      simpa using hβ
    · simpa [Function.update_of_ne hj] using hξ.1 j
  · by_cases hj : j = i
    · subst hj
      have hj' : j' ≠ j := fun h => hjj h.symm
      simpa [Function.update_of_ne hj'] using hdisj j' hj' t ht t' ht'
    · by_cases hj' : j' = i
      · subst hj'
        simpa [Function.update_of_ne hj] using (hdisj j hj t' ht' t ht).symm
      · simpa [Function.update_of_ne hj, Function.update_of_ne hj'] using
          hξ.2 j j' hjj t ht t' ht'

/-- Replacing every arc of a system of framed points by a sub-arc gives a system of framed
points. -/
theorem IsFramedPoints.comp_univ (hξ : IsFramedPoints I univ ξ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ j, IsSubArcParam (φ j)) : IsFramedPoints I univ fun j => ξ j ∘ φ j := by
  rw [isFramedPoints_univ_iff] at hξ ⊢
  exact ⟨fun i => (hξ.1 i).comp (hφ i), fun i j hij t ht t' ht' =>
    hξ.2 i j hij _ ((hφ i).2.2 ht) _ ((hφ j).2.2 ht')⟩

/-- Replacing one arc of a system of framed points by a sub-arc gives a system of framed
points. -/
theorem IsFramedPoints.update_comp_univ (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) : IsFramedPoints I univ (Function.update ξ i (ξ i ∘ φ)) := by
  have h := isFramedPoints_univ_iff.1 hξ
  exact hξ.update_univ i ((h.1 i).comp hφ) fun j hj t ht t' ht' =>
    h.2 i j (fun h => hj h.symm) _ (hφ.2.2 ht) t' ht'

end System

section Rel

variable [T2Space W] [IsManifold I ∞ W] {k : ℕ}
  {r : (Fin k → ℝ → W) → (Fin k → ℝ → W) → Prop}

/-- For a relation on systems of framed points which is transitive, reflexive and contains the
passage from one arc to a sub-arc, a system of framed points is related to the system of the
sub-arcs `t ↦ η j (c j * t)`, `0 < c j ≤ 1`, and the latter is a system of framed points. -/
theorem rel_mul_of_subArc (hr : Equivalence r)
    (hsub : ∀ ξ, IsFramedPoints I univ ξ → ∀ i φ, IsSubArcParam φ →
      r ξ (Function.update ξ i (ξ i ∘ φ)))
    {η : Fin k → ℝ → W} (hη : IsFramedPoints I univ η) {c : Fin k → ℝ}
    (hc : ∀ j, 0 < c j ∧ c j ≤ 1) :
    IsFramedPoints I univ (fun j t => η j (c j * t)) ∧ r η fun j t => η j (c j * t) := by
  have hparam : ∀ c' : ℝ, 0 < c' → c' ≤ 1 → IsSubArcParam fun t => c' * t := fun c' h0 h1 => by
    have := IsSubArcParam.affine (c := c') (d := 0) h0 (by linarith) (by linarith)
    simpa using this
  have hfr : ∀ S : Finset (Fin k), IsFramedPoints I univ
      (fun j t => η j ((if j ∈ S then c j else 1) * t)) := fun S =>
    hη.comp_univ (φ := fun j t => (if j ∈ S then c j else 1) * t) fun j => by
      by_cases hj : j ∈ S
      · simpa [hj] using hparam (c j) (hc j).1 (hc j).2
      · simpa [hj] using hparam 1 one_pos le_rfl
  have key : ∀ S : Finset (Fin k), r η (fun j t => η j ((if j ∈ S then c j else 1) * t)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hr.refl η
    | insert a S ha ih =>
      have h1 := hsub _ (hfr S) a _ (hparam (c a) (hc a).1 (hc a).2)
      have h2 : Function.update (fun j t => η j ((if j ∈ S then c j else 1) * t)) a
          ((fun t => η a ((if a ∈ S then c a else 1) * t)) ∘ fun t => c a * t) =
          fun j t => η j ((if j ∈ insert a S then c j else 1) * t) := by
        funext j t
        by_cases hj : j = a
        · subst hj
          simp [ha]
        · simp [Finset.mem_insert, hj]
      rw [h2] at h1
      exact hr.trans ih h1
  have h3 := key Finset.univ
  have h4 := hfr Finset.univ
  simp only [Finset.mem_univ, if_true] at h3 h4
  exact ⟨h4, h3⟩

/-- **Moving one framed point along the boundary.**  Let `r` be an equivalence relation on
systems of framed points on the boundary of `W` which contains the passage from one arc to a
sub-arc and relates systems that agree on `[-1, 1]`.  If the `i`-th arc of a system `ξ` is
equivalent, through sub-arcs and longer arcs missing the centres of the other arcs, to a
boundary arc `β`, then `ξ` is related to a system whose `i`-th arc is `β` and whose other arcs
are sub-arcs `t ↦ ξ j (δ j * t)` of the arcs of `ξ` about the same centres. -/
theorem exists_rel_update_of_arcEquiv (hr : Equivalence r)
    (hsub : ∀ ξ, IsFramedPoints I univ ξ → ∀ i φ, IsSubArcParam φ →
      r ξ (Function.update ξ i (ξ i ∘ φ)))
    (hcongr : ∀ ξ ξ', IsFramedPoints I univ ξ → (∀ i, EqOn (ξ i) (ξ' i) (Icc (-1) 1)) → r ξ ξ')
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {β : ℝ → W}
    (h : ArcEquiv I {x | ∃ j, j ≠ i ∧ ξ j 0 = x} (ξ i) β) :
    ∃ δ : Fin k → ℝ, (∀ j, 0 < δ j ∧ δ j ≤ 1) ∧
      IsFramedPoints I univ (Function.update (fun j t => ξ j (δ j * t)) i β) ∧
      r ξ (Function.update (fun j t => ξ j (δ j * t)) i β) := by
  set X : Set W := {x | ∃ j, j ≠ i ∧ ξ j 0 = x} with hX
  have hξa := isFramedPoints_univ_iff.1 hξ
  let P : (ℝ → W) → Prop := fun γ => ∃ δ : Fin k → ℝ, (∀ j, 0 < δ j ∧ δ j ≤ 1) ∧
    IsFramedPoints I univ (Function.update (fun j t => ξ j (δ j * t)) i γ) ∧
    r ξ (Function.update (fun j t => ξ j (δ j * t)) i γ)
  have hagree : ∀ (δ : Fin k → ℝ) (γ γ' : ℝ → W), EqOn γ γ' (Icc (-1) 1) → ∀ j,
      EqOn (Function.update (fun j t => ξ j (δ j * t)) i γ j)
        (Function.update (fun j t => ξ j (δ j * t)) i γ' j) (Icc (-1) 1) := by
    intro δ γ γ' hγ j
    by_cases hj : j = i
    · subst hj
      simpa using hγ
    · simp only [Function.update_of_ne hj]
      exact fun t _ => rfl
  have hdown : ∀ α β, SubArcStep I X α β → P β → P α := by
    rintro α β ⟨-, -, φ, hφ, hαβ⟩ ⟨δ, hδ, hfr, hrel⟩
    have h1 := hsub _ hfr i φ hφ
    have hfr2 := hfr.update_comp_univ i hφ
    simp only [Function.update_idem, Function.update_self] at h1 hfr2
    have hag := hagree δ α (β ∘ φ) hαβ
    exact ⟨δ, hδ, hfr2.congr_univ hag,
      hr.trans (hr.trans hrel h1) (hcongr _ _ hfr2 fun j => (hag j).symm)⟩
  have hup : ∀ α β, SubArcStep I X α β → P α → P β := by
    rintro α β ⟨-, hβ, φ, hφ, hαβ⟩ ⟨δ, hδ, hfr, hrel⟩
    have hC : IsClosed (β '' Icc (-1 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hβ.1.continuousOn).isClosed
    have hfar : ∀ j, j ≠ i → ∃ ε > 0, ∀ t, |t| < ε → t ∈ Icc (-1 : ℝ) 1 →
        ξ j t ∉ β '' Icc (-1 : ℝ) 1 := by
      intro j hj
      have h0 : ξ j 0 ∉ β '' Icc (-1 : ℝ) 1 := by
        rintro ⟨t, ht, hte⟩
        exact (hβ.2.2.2 t ht).2 ⟨j, hj, hte.symm⟩
      have hcw : ContinuousWithinAt (ξ j) (Icc (-1) 1) 0 :=
        (hξa.1 j).1.continuousOn 0 (by constructor <;> norm_num)
      have hmem := hcw.preimage_mem_nhdsWithin (hC.isOpen_compl.mem_nhds h0)
      obtain ⟨ε, hε, hsub'⟩ := Metric.mem_nhdsWithin_iff.1 hmem
      exact ⟨ε, hε, fun t ht ht' => hsub' ⟨by simpa [Real.dist_eq] using ht, ht'⟩⟩
    choose! ε hε hfar using hfar
    set δ' : Fin k → ℝ := fun j => if j = i then δ j else min (δ j) (ε j / 2) with hδ'
    have hδ'1 : ∀ j, 0 < δ' j ∧ δ' j ≤ 1 ∧ δ' j ≤ δ j := by
      intro j
      by_cases hj : j = i
      · simp only [hδ', hj, if_true]
        exact ⟨(hδ i).1, (hδ i).2, le_rfl⟩
      · simp only [hδ', hj, if_false]
        exact ⟨lt_min (hδ j).1 (half_pos (hε j hj)), (min_le_left _ _).trans (hδ j).2,
          min_le_left _ _⟩
    have hsh := (rel_mul_of_subArc hr hsub hξ (c := δ') fun j => ⟨(hδ'1 j).1, (hδ'1 j).2.1⟩).1
    have hmem : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, δ' j * t ∈ Icc (-1 : ℝ) 1 := fun j t ht =>
      ⟨by nlinarith [ht.1, ht.2, (hδ'1 j).1, (hδ'1 j).2.1],
        by nlinarith [ht.1, ht.2, (hδ'1 j).1, (hδ'1 j).2.1]⟩
    -- the new system
    have hfr' : IsFramedPoints I univ (Function.update (fun j t => ξ j (δ' j * t)) i β) := by
      refine hsh.update_univ i (hβ.mono (empty_subset _)) fun j hj t ht t' ht' heq => ?_
      refine hfar j hj (δ' j * t') ?_ (hmem j t' ht') ⟨t, ht, heq⟩
      have h1 : δ' j ≤ ε j / 2 := by
        simp only [hδ', hj, if_false]
        exact min_le_right _ _
      have h2 : |δ' j * t'| ≤ δ' j := by
        rw [abs_mul, abs_of_pos (hδ'1 j).1]
        exact mul_le_of_le_one_right (hδ'1 j).1.le (abs_le.2 ht')
      linarith [hε j hj]
    -- shrink the other arcs of the old system
    set c : Fin k → ℝ := fun j => if j = i then 1 else δ' j / δ j with hc
    have hc1 : ∀ j, 0 < c j ∧ c j ≤ 1 := by
      intro j
      by_cases hj : j = i
      · simp [hc, hj]
      · simp only [hc, hj, if_false]
        exact ⟨div_pos (hδ'1 j).1 (hδ j).1, (div_le_one (hδ j).1).2 (hδ'1 j).2.2⟩
    obtain ⟨hfr3, hrel3⟩ := rel_mul_of_subArc hr hsub hfr hc1
    have hag3 : ∀ j, EqOn
        ((fun j t => Function.update (fun j t => ξ j (δ j * t)) i α j (c j * t)) j)
        (Function.update (fun j t => ξ j (δ' j * t)) i α j) (Icc (-1) 1) := by
      intro j t _
      by_cases hj : j = i
      · subst hj
        simp [hc]
      · simp only [Function.update_of_ne hj, hc, hj, if_false]
        congr 1
        have := (hδ j).1.ne'
        field_simp
    have hrel4 := hcongr _ _ hfr3 hag3
    -- pass to the longer arc
    have h1 := hsub _ hfr' i φ hφ
    have hfr5 := hfr'.update_comp_univ i hφ
    simp only [Function.update_idem, Function.update_self] at h1 hfr5
    have hag := hagree δ' (β ∘ φ) α fun t ht => (hαβ ht).symm
    have hrel5 := hcongr _ _ hfr5 hag
    exact ⟨δ', fun j => ⟨(hδ'1 j).1, (hδ'1 j).2.1⟩, hfr',
      hr.trans (hr.trans (hr.trans hrel hrel3) hrel4) (hr.symm (hr.trans h1 hrel5))⟩
  have hiff : ∀ α β, ArcEquiv I X α β → (P α ↔ P β) := by
    intro α β h
    induction h with
    | rel a b hab => exact ⟨hup a b hab, hdown a b hab⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have h0 : Function.update (fun j t => ξ j ((fun _ => (1 : ℝ)) j * t)) i (ξ i) = ξ := by
    funext j t
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  refine (hiff _ _ h).1 ⟨fun _ => 1, fun _ => ⟨one_pos, le_rfl⟩, ?_, ?_⟩
  · rw [h0]
    exact hξ
  · rw [h0]
    exact hr.refl ξ

end Rel

end Skein
