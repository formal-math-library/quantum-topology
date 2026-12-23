import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Moves

/-!
# Two systems of one handlebody

Systems of curves with a property as in `CutVertex.HasDiscMoves` are reached from the given system
by words of the class, by induction on the number of crossings: a curve returning to a curve of the
system gives, by surgery, a replacement of that curve which crosses the second system less.

## Main results

* `CutVertex.HasDiscMoves.exists_word`
* `CutVertex.HasDiscMoves.exists_word_between`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

namespace CutVertex

/-- The number of crossings of the curves of two systems. -/
def crossings (x y : CutVertex n F) : ℕ :=
  ∑ l, ∑ k, ((x.curve l).range ∩ (y.curve k).range).ncard

/-- Some isotopy makes the curves of a system transverse to finitely many given curves. -/
theorem exists_isTransverse_family (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (c : ι → SimpleClosedCurve (𝓡 2) F) (y : CutVertex n F) :
    ∃ z : CutVertex n F, y.IsIsotopyStep z ∧ ∀ l k, (c l).IsTransverse (z.curve k) := by
  suffices h : ∀ m ≤ n, ∃ z : CutVertex n F, y.IsIsotopyStep z ∧
      ∀ l (k : Fin n), (k : ℕ) < m → (c l).IsTransverse (z.curve k) by
    obtain ⟨z, hz, ht⟩ := h n le_rfl
    exact ⟨z, hz, fun l k => ht l k k.2⟩
  intro m hm
  induction m with
  | zero => exact ⟨y, .refl y, fun l k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨z, hz, ht⟩ := ih (by omega)
    set j : Fin n := ⟨m, hm⟩
    obtain ⟨e, he, hej, heU⟩ := exists_annularBand_subset o (z.isOpen_complExcept j)
      (z.range_subset_complExcept j)
    obtain ⟨r, -, -, hr⟩ := he.exists_isTransverse_parallel c one_pos finite_empty
    obtain ⟨h, hh, hmove⟩ :=
      exists_isIsotopicToIdIn_parallel o (z.isOpen_complExcept j) he heU 0 r
    obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
    refine ⟨z.map φ, hz.trans (z.isIsotopyStep_map hh.isCompactlyIsotopicToId), fun l k hk => ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk' | hk'
    · have hne : k ≠ j := fun h => by simp [h, j] at hk'
      have hfix : ∀ t, φ (z.curve k t) = z.curve k t := fun t => hh.apply_of_notMem fun hm' =>
        disjoint_left.1 (subset_complExcept_iff.1 subset_rfl k hne) ⟨t, rfl⟩ hm'
      convert ht l k hk' using 1
      exact SimpleClosedCurve.ext_toFun (funext hfix)
    · obtain rfl : k = j := Fin.ext hk'
      refine ((hr l).of_range_eq (Eq.symm ?_) rfl).symm
      rw [range_map_curve, ← hej, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => (hmove t).symm)

/-- Some isotopy makes the curves of a system transverse to those of another. -/
theorem exists_isTransverse (o : ManifoldOrientation (𝓡 2) F) (x y : CutVertex n F) :
    ∃ z : CutVertex n F, y.IsIsotopyStep z ∧ ∀ l k, (x.curve l).IsTransverse (z.curve k) :=
  exists_isTransverse_family o x.curve y

namespace HasDiscMoves

variable {x : CutVertex n F} {P : SimpleClosedCurve (𝓡 2) F → Prop}
  {R : List (SignedBand F) → Prop} (hD : x.HasDiscMoves P R)
include hD

/-- A system meeting `x` is, up to a word of the class and a isotopy step, one with fewer
crossings with `x`. -/
theorem exists_crossings_lt (o : ManifoldOrientation (𝓡 2) F) {y : CutVertex n F}
    (hy : ∀ k, P (y.curve k)) (ht : ∀ l k, (x.curve l).IsTransverse (y.curve k))
    (hmeet : ∃ l k, ((x.curve l).range ∩ (y.curve k).range).Nonempty) :
    ∃ (s : List (SignedBand F)) (z : CutVertex n F), R s ∧
      (z.map (TwistWord.toDiffeomorph s)).IsIsotopyStep y ∧ (∀ k, P (z.curve k)) ∧
      (∀ l k, (x.curve l).IsTransverse (z.curve k)) ∧ x.crossings z < x.crossings y := by
  obtain ⟨l₀, k, hlk⟩ := hmeet
  obtain ⟨i, φ₀, φ₁, hlt, hφlt, hp, hq, hfree, hpush⟩ :=
    hD.exists_return (hy k) (fun l => ht l k) ⟨l₀, hlk⟩
  set a := x.curve i with ha
  set b := y.curve k with hb
  have hpq : b φ₀ ≠ b φ₁ := fun h => hlt.ne
    (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hlt.le, hφlt⟩ h)
  set U := x.complExcept i with hU
  have hUo : IsOpen U := x.isOpen_complExcept i
  have haU : a.range ⊆ U := x.range_subset_complExcept i
  -- the copy of `a` pushed off the returning arc
  obtain ⟨h₀, hh₀, hda, hab'⟩ := hpush U hUo haU
  obtain ⟨φ, rfl⟩ := hh₀.exists_diffeomorph
  set a' := a.mapDiffeomorph φ with ha'
  have ha'r : a'.range = φ '' a.range := a.range_mapDiffeomorph φ
  have hφfix : ∀ l, l ≠ i → ∀ p ∈ (x.curve l).range, φ p = p := fun l hl p hp =>
    hh₀.apply_of_notMem fun hm => disjoint_left.1 (subset_complExcept_iff.1 subset_rfl l hl) hp hm
  have hφU : φ '' U = U := image_eq_of_eqOn_compl φ.bijective fun p hp => hh₀.apply_of_notMem hp
  have ha'U : a'.range ⊆ U := ha'r ▸ (image_mono haU).trans hφU.subset
  -- a dual of `a`, off the ends of the arc
  obtain ⟨d₀, hd₀, htd, hd1⟩ := exists_dual o hUo haU
    (by rw [hU, ha, complExcept_diff_range]; exact x.isCutSystem.2.isPreconnected)
  obtain ⟨g, hg, hgd, hgU⟩ := exists_annularBand_subset o hUo hd₀
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hg.eventually_ncard_eq o (g := a) (hgd.symm ▸ htd.symm))
  obtain ⟨r, hrI, hrS, hrb⟩ := hg.exists_isTransverse_parallel (fun _ : Unit => b) hδ
    (toFinite ({bandHeight g (b φ₀), bandHeight g (b φ₁)} : Set ℝ))
  obtain ⟨hra, hcard⟩ := hev (show dist r 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
  set d := hg.parallel r
  rw [hgd, inter_comm d.range, inter_comm d₀.range, hd1] at hcard
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hcard
  have hdn : b φ₀ ∉ d.range ∧ b φ₁ ∉ d.range := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hrS
    exact ⟨fun h => hrS.1 (hg.mem_range_parallel_iff.1 h).2.symm,
      fun h => hrS.2 (hg.mem_range_parallel_iff.1 h).2.symm⟩
  have hwd : w ∈ d.range := (hw ▸ mem_singleton w : w ∈ a.range ∩ d.range).2
  have hdU : d.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : d.range ⊆ range g).trans hgU
  obtain ⟨x₀, x₁, hx, hx', hends, hodd⟩ := exists_arc_odd hw hp hq hpq
    (fun h => hdn.1 (h ▸ hwd)) (fun h => hdn.2 (h ▸ hwd)) (S := b.toFun '' Ioo φ₀ φ₁)
    ((finite_inter_range o (hrb ()).symm).subset
      (inter_subset_inter_left _ (image_subset_range _ _)))
    (disjoint_left.2 fun z ⟨t, htI, hz⟩ hza => hfree t htI i (hz ▸ hza))
  have hxb : a x₀ ∈ b.range := by
    rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> exact ⟨_, e.symm⟩
  -- a parallel of `b` which crosses the arc of `a` less
  set V := y.complExcept k with hV
  obtain ⟨f, hf, hfb, hfV⟩ := exists_annularBand_subset o (y.isOpen_complExcept k)
    (y.range_subset_complExcept k)
  rw [← hb] at hfb
  have hta : ∀ l, (hf.parallel 0).IsTransverse (x.curve l) := fun l => hfb.symm ▸ (ht l k).symm
  obtain ⟨ρ, hρ, hevb⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun l => hf.eventually_ncard_eq o (hta l))
  obtain ⟨r', hr', hrρ, -, hrcard⟩ := hf.exists_parallel_arc o (g := a) (hta i) hx hx'
    (hfb.symm ▸ hxb) hρ
  set b' := hf.parallel r'
  have htb' : ∀ l, b'.IsTransverse (x.curve l) ∧
      (b'.range ∩ (x.curve l).range).ncard = (b.range ∩ (x.curve l).range).ncard := fun l => by
    obtain ⟨h₁, h₂⟩ := hevb (show dist r' 0 < ρ by rwa [Real.dist_eq, sub_zero]) l
    exact ⟨h₁, by rw [h₂, hfb]⟩
  have hbd : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr')
  obtain ⟨h₁, hh₁, hmove⟩ :=
    exists_isIsotopicToIdIn_parallel o (y.isOpen_complExcept k) hf hfV 0 r'
  obtain ⟨χ, rfl⟩ := hh₁.exists_diffeomorph
  set y' := y.map χ with hy'
  have hy'k : (y'.curve k).range = b'.range := by
    rw [range_map_curve, ← hb, ← hfb, SimpleClosedCurve.range, SimpleClosedCurve.range,
      ← range_comp]
    exact congrArg range (funext hmove)
  have hy'j : ∀ j, j ≠ k → (y'.curve j).range = (y.curve j).range := fun j hj => by
    rw [range_map_curve]
    refine (image_congr fun p hp => ?_).trans (image_id _)
    exact hh₁.apply_of_notMem fun hm =>
      disjoint_left.1 (subset_complExcept_iff.1 subset_rfl j hj) hp hm
  -- the surgery
  set K := (Uᶜ ∪ a'.range) ∪ (d.range ∪ b'.range) ∪ Vᶜ with hKdef
  have hKc : IsClosed K := ((hUo.isClosed_compl.union a'.isCompact_range.isClosed).union
    (d.isCompact_range.isClosed.union b'.isCompact_range.isClosed)).union
      (y.isOpen_complExcept k).isClosed_compl
  have hnK : ∀ φ ∈ ({φ₀, φ₁} : Set ℝ), b φ ∉ K := fun φ hφ => by
    have hba : b φ ∈ a.range := by rcases hφ with rfl | rfl <;> assumption
    rintro (((h | h) | (h | h)) | h)
    · exact h (haU hba)
    · refine hab' φ ?_ (ha'r ▸ h)
      rcases hφ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases hφ with rfl | rfl
      · exact hdn.1 h
      · exact hdn.2 h
    · exact disjoint_left.1 hbd ⟨φ, rfl⟩ h
    · exact h (y.range_subset_complExcept k ⟨φ, rfl⟩)
  have hend : a x₀ ∉ K ∧ a x₁ ∉ K := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] <;>
      exact ⟨hnK _ (by simp), hnK _ (by simp)⟩
  obtain ⟨γ, -, hγK, hγt⟩ := exists_surgery_inter o isOpen_univ (subset_univ a.range)
    (subset_univ b.range) (ht i k) hx hx' hlt hφlt hends (fun t ht => hfree t ht i) hKc hend.1
    hend.2
  have hres : ∀ S ⊆ K, γ.range ∩ S = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S :=
    fun S hS => by
      have hk := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using hk
  have hsub : a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁ ⊆ U := by
    refine union_subset ((image_subset_range _ _).trans haU) ?_
    rintro _ ⟨t, htI, rfl⟩ hm
    obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hm
    exact hfree t htI l hl
  have hKU : Uᶜ ⊆ K := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hKd : d.range ⊆ K :=
    subset_union_left.trans (subset_union_right.trans subset_union_left)
  have hKb : b'.range ⊆ K :=
    subset_union_right.trans (subset_union_right.trans subset_union_left)
  have hγU : γ.range ⊆ U := fun p hp => by_contra fun hn =>
    hn (hsub ((hres _ hKU).subset ⟨hp, hn⟩).1)
  have hγa' : Disjoint a'.range γ.range := disjoint_left.2 fun p hpa hp => by
    obtain ⟨h | ⟨t, htI, rfl⟩, -⟩ :=
      (hres a'.range (subset_union_right.trans (subset_union_left.trans subset_union_left))).subset
        ⟨hp, hpa⟩
    · exact disjoint_left.1 hda (ha'r ▸ hpa) (image_subset_range _ _ h)
    · exact hab' t (Ioo_subset_Icc_self htI) (ha'r ▸ hpa)
  have hnγ : IsPreconnected (U \ γ.range) := by
    refine isPreconnected_diff_of_odd o hUo (x.isPreconnected_complExcept i) hγU hdU
      (hγt d hKd hra.symm (hrb ()).symm) ?_
    rwa [hres _ hKd]
  -- the replacement, pulled back to a curve off `a`
  set γ₀ := γ.mapDiffeomorph φ.symm with hγ₀
  have hγ₀r : φ '' γ₀.range = γ.range := by
    rw [SimpleClosedCurve.range_mapDiffeomorph, image_image]
    exact (image_congr fun p _ => φ.apply_symm_apply p).trans (image_id _)
  have hγ₀x : ∀ l, Disjoint (x.curve l).range γ₀.range := fun l =>
      disjoint_left.2 fun p hpx hp' => by
    have hm : φ p ∈ γ.range := hγ₀r ▸ mem_image_of_mem φ hp'
    rcases eq_or_ne l i with rfl | hli
    · exact disjoint_left.1 hγa' (ha'r ▸ mem_image_of_mem φ hpx) hm
    · rw [hφfix l hli p hpx] at hm
      exact disjoint_left.1 (subset_complExcept_iff.1 subset_rfl l hli) hpx (hγU hm)
  have hnγ₀ : IsPreconnected (U \ γ₀.range) := by
    convert hnγ.image φ.symm φ.symm.contMDiff.continuous.continuousOn using 1
    rw [image_sdiff (f := ⇑φ.symm) φ.symm.injective, ← hγ₀r]
    nth_rw 2 [← hφU]
    simp only [image_image, Diffeomorph.symm_apply_apply, image_id']
  obtain ⟨s, hs, hsP, h, hh, hhi, hhl⟩ := hD.exists_slide i γ₀ hγ₀x hnγ₀
  obtain ⟨ψ, hψ, hyψ⟩ := hD.exists_composite hsP
    (hh₀.isCompactlyIsotopicToId.isIsotopicToIdIn_univ.comp
      hh.isIsotopicToIdIn_univ).isCompactlyIsotopicToId
  have hψi : ψ '' a.range = γ.range := by rw [hψ, image_comp, hhi, hγ₀r]
  have hψl : ∀ l, l ≠ i → ψ '' (x.curve l).range = (x.curve l).range := fun l hl => by
    rw [hψ, image_comp, hhl l hl]
    exact (image_congr (hφfix l hl)).trans (image_id _)
  have hy'n : y.IsIsotopyStep y' := y.isIsotopyStep_map hh₁.isCompactlyIsotopicToId
  refine ⟨s, y'.map ψ.symm, hs, (hyψ y').1.trans hy'n.symm,
    (hyψ y').2 (hD.of_isIsotopyStep hy'n hy), ?_, ?_⟩
  · -- transversality
    have htγ : ∀ j, γ.IsTransverse (y'.curve j) := fun j => by
      rcases eq_or_ne j k with rfl | hj
      · exact ((hγt b' hKb (htb' i).1.symm
          (SimpleClosedCurve.isTransverse_of_disjoint hbd)).symm.of_range_eq hy'k rfl).symm
      · refine ((hγt (y.curve j) (fun p hp => .inr fun hm =>
          disjoint_left.1 (subset_complExcept_iff.1 subset_rfl j hj) hp hm) (ht i j)
          (SimpleClosedCurve.isTransverse_of_disjoint (y.isCutSystem.1 hj.symm))).symm.of_range_eq
            (hy'j j hj) rfl).symm
    have hty' : ∀ l j, (x.curve l).IsTransverse (y'.curve j) := fun l j => by
      rcases eq_or_ne j k with rfl | hj
      · exact ((htb' l).1.of_range_eq hy'k rfl).symm
      · exact ((ht l j).symm.of_range_eq (hy'j j hj) rfl).symm
    intro l j
    have hlj : ((x.curve l).mapDiffeomorph ψ).IsTransverse (y'.curve j) := by
      rcases eq_or_ne l i with rfl | hl
      · exact (htγ j).of_range_eq (by rw [SimpleClosedCurve.range_mapDiffeomorph, ← ha, hψi]) rfl
      · exact (hty' l j).of_range_eq (by rw [SimpleClosedCurve.range_mapDiffeomorph, hψl l hl]) rfl
    convert hlj.mapDiffeomorph ψ.symm using 1
    · exact SimpleClosedCurve.ext_toFun (funext fun t => (ψ.symm_apply_apply _).symm)
    · rfl
  · -- fewer crossings
    have hval : ∀ l j, ((x.curve l).range ∩ ((y'.map ψ.symm).curve j).range).ncard =
        (ψ '' (x.curve l).range ∩ (y'.curve j).range).ncard := fun l j => by
      rw [← ncard_image_of_injective _ ψ.injective, image_inter ψ.injective, range_map_curve,
        image_image]
      congr 2
      exact (image_congr fun p _ => ψ.apply_symm_apply p).trans (image_id _)
    have hk : (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard := by
      have hfin := finite_inter_range o (ht i k)
      have heq : γ.range ∩ b'.range = b'.range ∩ a.toFun '' Ioo x₀ x₁ := by
        rw [hres _ hKb, union_inter_distrib_right, inter_comm,
          (hbd.mono_left (image_subset_range _ _)).inter_eq, union_empty]
      rw [heq]
      refine lt_of_le_of_lt hrcard ?_
      rw [hfb]
      refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
      obtain ⟨t, htI, hta'⟩ := (h ⟨⟨x₀, rfl⟩, hxb⟩).2
      obtain ⟨m, hm⟩ := a.injective_mod x₀ t hta'.symm
      rw [int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith [htI.1], by linarith [htI.2]⟩),
        Int.cast_zero, add_zero] at hm
      linarith [htI.1]
    have hle : ∀ l j, ((x.curve l).range ∩ ((y'.map ψ.symm).curve j).range).ncard ≤
        ((x.curve l).range ∩ (y.curve j).range).ncard := fun l j => by
      rw [hval]
      rcases eq_or_ne l i with rfl | hl <;> rcases eq_or_ne j k with rfl | hj
      · rw [← ha, hψi, hy'k]
        exact hk.le
      · rw [← ha, hψi, hy'j j hj,
          hres _ fun p hp => .inr fun hm =>
            disjoint_left.1 (subset_complExcept_iff.1 subset_rfl j hj) hp hm,
          union_inter_distrib_right,
          ((y.isCutSystem.1 hj.symm).mono_left (image_subset_range _ _)).inter_eq, union_empty]
        exact ncard_le_ncard (inter_subset_inter_left _ (image_subset_range _ _))
          (finite_inter_range o (ht _ j))
      · rw [hψl l hl, hy'k, inter_comm, (htb' l).2, inter_comm]
      · rw [hψl l hl, hy'j j hj]
    unfold crossings
    refine Finset.sum_lt_sum (fun l _ => Finset.sum_le_sum fun j _ => hle l j)
      ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun j _ => hle i j) ⟨k, Finset.mem_univ k, ?_⟩⟩
    rw [hval, ← ha, hψi, hy'k]
    exact hk

/-- Systems of curves with the property are reached from `x` by words of the class, up to a
isotopy step. -/
theorem exists_word (o : ManifoldOrientation (𝓡 2) F) (y : CutVertex n F)
    (hy : ∀ k, P (y.curve k)) :
    ∃ s, R s ∧ (x.map (TwistWord.toDiffeomorph s)).IsIsotopyStep y := by
  suffices h : ∀ m, ∀ z : CutVertex n F, (∀ k, P (z.curve k)) →
      (∀ l k, (x.curve l).IsTransverse (z.curve k)) → x.crossings z = m →
      ∃ s, R s ∧ (x.map (TwistWord.toDiffeomorph s)).IsIsotopyStep z by
    obtain ⟨z, hz, ht⟩ := exists_isTransverse o x y
    obtain ⟨s, hs, hsz⟩ := h _ z (hD.of_isIsotopyStep hz hy) ht rfl
    exact ⟨s, hs, hsz.trans hz.symm⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro z hz ht hm
    by_cases hmeet : ∃ l k, ((x.curve l).range ∩ (z.curve k).range).Nonempty
    · obtain ⟨s, w, hs, hws, hw, hwt, hlt⟩ := hD.exists_crossings_lt o hz ht hmeet
      obtain ⟨t, ht', htw⟩ := ih _ (hm ▸ hlt) w hw hwt rfl
      refine ⟨t ++ s, hD.append ht' hs, ?_⟩
      refine (IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => ?_).trans
        ((htw.map (TwistWord.toDiffeomorph s)).trans hws)
      simp only [range_map_curve, image_image, Equiv.refl_apply]
      exact image_congr fun p _ => TwistWord.toDiffeomorph_append t s p
    · push Not at hmeet
      exact hD.exists_word_of_disjoint o z fun l k =>
        .inr (disjoint_iff_inter_eq_empty.2 (hmeet l k))

/-- Any two systems of curves with the property are carried to one another by words of the
class, up to a isotopy step, when the class is closed under reversing. -/
theorem exists_word_between (o : ManifoldOrientation (𝓡 2) F)
    (hinv : ∀ {s}, R s → R (s.reverse.map SignedBand.inverse)) (y z : CutVertex n F)
    (hy : ∀ k, P (y.curve k)) (hz : ∀ k, P (z.curve k)) :
    ∃ s, R s ∧ (y.map (TwistWord.toDiffeomorph s)).IsIsotopyStep z := by
  obtain ⟨s, hs, hsy⟩ := hD.exists_word o y hy
  obtain ⟨t, ht, htz⟩ := hD.exists_word o z hz
  refine ⟨s.reverse.map SignedBand.inverse ++ t, hD.append (hinv hs) ht, ?_⟩
  have h := ((hsy.symm.map (TwistWord.toDiffeomorph s).symm).map
    (TwistWord.toDiffeomorph t))
  refine (IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => ?_).trans
    (h.trans ((IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => ?_).trans htz))
  · simp only [range_map_curve, image_image, Equiv.refl_apply]
    exact image_congr fun p _ => by
      rw [TwistWord.toDiffeomorph_append, TwistWord.toDiffeomorph_reverse]
  · simp only [range_map_curve, image_image, Equiv.refl_apply, Diffeomorph.symm_apply_apply]

end HasDiscMoves

end CutVertex

end Canon
