import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# Surgery of two curves crossing a third once

Two curves cross a curve `y` once each and one another more than once, off `y`. An arc of the
second free of the first holds the crossing with `y`, an arc of the first between the same ends
avoids `y`, and surgery along them gives a curve crossing `y` where the second does.

## Main results

* `Canon.SimpleClosedCurve.exists_dual_arcs`
* `Canon.SimpleClosedCurve.exists_dual_surgery`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A point off the core is off the parallels near it. -/
theorem IsAnnularBand.eventually_notMem_parallel {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {p : F} (hp : p ∉ (he.parallel 0).range) : ∀ᶠ s in 𝓝 0, p ∉ (he.parallel s).range := by
  by_cases hm : p ∈ range e
  · have h0 : bandHeight e p ≠ 0 := fun h => hp (he.mem_range_parallel_iff.2 ⟨hm, h⟩)
    filter_upwards [eventually_ne_nhds h0.symm] with s hs h
    exact hs (he.mem_range_parallel_iff.1 h).2.symm
  · exact .of_forall fun s h => hm (he.mem_range_parallel_iff.1 h).1

/-- Near parallels of a curve crossing `y` once do so as well and avoid a point off the curve. -/
theorem IsAnnularBand.eventually_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {a y : SimpleClosedCurve (𝓡 2) F} (hea : he.parallel 0 = a)
    (ha : a.MeetsOnce y) {p : F} (hp : p ∉ a.range) :
    ∀ᶠ s in 𝓝 0, (he.parallel s).MeetsOnce y ∧ p ∉ (he.parallel s).range := by
  subst hea
  filter_upwards [he.eventually_ncard_eq o ha.1, he.eventually_notMem_parallel hp] with s hs hs'
  exact ⟨⟨hs.1, hs.2.trans ha.2⟩, hs'⟩

namespace SimpleClosedCurve

variable {a b y : SimpleClosedCurve (𝓡 2) F}

/-- Two curves crossing `y` once each and one another at least twice, off `y`, have arcs with
common ends, the one of the second free of the first, meeting `y` together only where the second
does. -/
theorem exists_dual_arcs (o : ManifoldOrientation (𝓡 2) F) (ht : a.IsTransverse b)
    (hay : a.MeetsOnce y) (hby : b.MeetsOnce y) (hoff : Disjoint (a.range ∩ b.range) y.range)
    (h2 : 2 ≤ (a.range ∩ b.range).ncard) :
    ∃ x₀ x₁ φ₀ φ₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧
      (a x₀ = b φ₀ ∧ a x₁ = b φ₁ ∨ a x₀ = b φ₁ ∧ a x₁ = b φ₀) ∧
      (∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) ∧
      (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ y.range = b.range ∩ y.range := by
  obtain ⟨q, hq⟩ := ncard_eq_one.1 hby.2
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hay.2
  obtain ⟨⟨φ, rfl⟩, hqy⟩ : q ∈ b.range ∩ y.range := hq ▸ mem_singleton q
  obtain ⟨hwa, hwy⟩ : w ∈ a.range ∩ y.range := hw ▸ mem_singleton w
  obtain ⟨φ₀, φ₁, h₀, h₁, hlt', hp₀, hp₁, hfree⟩ := exists_consecutive o ht h2 (φ := φ)
    fun h => disjoint_left.1 hoff ⟨h, φ, rfl⟩ hqy
  have hlt : φ₀ < φ₁ := h₀.trans h₁
  have hpq : b φ₀ ≠ b φ₁ := fun h => hlt.ne
    (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hlt'⟩ h)
  obtain ⟨x₀, x, x₁, hx₀, hx₁, hx, hxw, hends⟩ := a.exists_arc hp₀ hp₁ hwa hpq
    (fun h => disjoint_left.1 hoff ⟨hwa, φ₀, h.symm⟩ hwy)
    (fun h => disjoint_left.1 hoff ⟨hwa, φ₁, h.symm⟩ hwy)
  refine ⟨x₁, x₀ + 1, φ₀, φ₁, hx, by linarith, hlt, hlt', ?_, hfree, ?_⟩
  · rw [show a (x₀ + 1) = a x₀ from a.periodic x₀]
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact .inr ⟨e₁, e₀⟩
    · exact .inl ⟨e₁, e₀⟩
  · rw [hq]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨.inr ⟨φ, ⟨h₀, h₁⟩, rfl⟩, hqy⟩)
    rintro z ⟨hz | hz, hzy⟩
    · obtain rfl : z = w := hw.subset ⟨image_subset_range _ _ hz, hzy⟩
      exact absurd (hxw.symm ▸ hz) (a.notMem_image_arc hx₀ hx₁ hx)
    · exact hq.subset ⟨image_subset_range _ _ hz, hzy⟩

/-- The surgery along arcs as in `exists_dual_arcs` crosses `y` once and meets parallels of the
two curves as the other arc does. -/
theorem exists_dual_surgery (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (haU : a.range ⊆ U) (hbU : b.range ⊆ U) (ht : a.IsTransverse b) (hay : a.IsTransverse y)
    (hby : b.MeetsOnce y) (hoff : Disjoint (a.range ∩ b.range) y.range) {x₀ x₁ φ₀ φ₁ : ℝ}
    (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (hends : a x₀ = b φ₀ ∧ a x₁ = b φ₁ ∨ a x₀ = b φ₁ ∧ a x₁ = b φ₀)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range)
    (hy : (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ y.range = b.range ∩ y.range)
    {a' b' : SimpleClosedCurve (𝓡 2) F} (haa' : Disjoint a.range a'.range)
    (hbb' : Disjoint b.range b'.range) (hba' : b.IsTransverse a') (hab' : a.IsTransverse b') :
    ∃ c : SimpleClosedCurve (𝓡 2) F, c.range ⊆ U ∧ c.MeetsOnce y ∧
      c.range ∩ y.range = b.range ∩ y.range ∧
      c.IsTransverse a' ∧ c.range ∩ a'.range = b.toFun '' Ioo φ₀ φ₁ ∩ a'.range ∧
      c.IsTransverse b' ∧ c.range ∩ b'.range = a.toFun '' Ioo x₀ x₁ ∩ b'.range := by
  have hab : a x₀ ∈ a.range ∩ b.range ∧ a x₁ ∈ a.range ∩ b.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨⟨_, rfl⟩, ⟨_, e₀.symm⟩⟩, ⟨_, rfl⟩, _, e₁.symm⟩
  set K := y.range ∪ a'.range ∪ b'.range
  have hoffK : ∀ {x}, x ∈ a.range ∩ b.range → x ∉ K := by
    rintro x hx ((h | h) | h)
    exacts [disjoint_left.1 hoff hx h, disjoint_left.1 haa' hx.1 h, disjoint_left.1 hbb' hx.2 h]
  obtain ⟨c, hcU, hcK, hct⟩ := exists_surgery_inter o hU haU hbU ht hx hx' hφ hφ' hends hfree
    (K := K) ((y.isCompact_range.isClosed.union a'.isCompact_range.isClosed).union
      b'.isCompact_range.isClosed) (hoffK hab.1) (hoffK hab.2)
  have hres : ∀ S ⊆ K, c.range ∩ S = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S :=
    fun S hS => by
      have hk := congrArg (· ∩ S) hcK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
  have hyK : y.range ⊆ K := subset_union_left.trans subset_union_left
  have haK : a'.range ⊆ K := subset_union_right.trans subset_union_left
  have hyc : c.range ∩ y.range = b.range ∩ y.range := (hres _ hyK).trans hy
  refine ⟨c, hcU, ⟨hct y hyK hay hby.1, hyc ▸ hby.2⟩, hyc,
    hct a' haK (isTransverse_of_disjoint haa') hba', ?_,
    hct b' subset_union_right hab' (isTransverse_of_disjoint hbb'), ?_⟩
  · rw [hres _ haK, union_inter_distrib_right,
      (haa'.mono_left (image_subset_range _ _)).inter_eq, empty_union]
  · rw [hres _ subset_union_right, union_inter_distrib_right,
      (hbb'.mono_left (image_subset_range _ _)).inter_eq, union_empty]

end SimpleClosedCurve

end Canon
