/-
The Euler characteristic of a branched cover of a convex set in the plane.
-/
import Canon.Lemmas.Covering.StarDeformation
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.SingularHomology.EulerFlowCollar
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Complex.Basic

/-!
# The Euler characteristic of a branched cover

A map of a compact space to a convex set in the plane which has `d` points over every point off a
finite set `B` and is a local homeomorphism there is a branched cover: its source has Euler
characteristic `d` less, for each point of `B`, the number of points missing over it.

Cut the set by parallel lines into slabs holding one point of `B` each; the part over a slab
deforms onto the fibre over the marked point, and the parts over two slabs meet in `d` cells.

## Main result

* `AlgebraicTopology.eulerCharacteristic_of_branchedCover`: the Riemann–Hurwitz count.
-/

open Set Metric Filter Topology CategoryTheory AlgebraicTopology
open scoped unitInterval Classical

noncomputable section

namespace AlgebraicTopology

/-- A space homotopy equivalent to a finite discrete one has homology of finite type and as Euler
characteristic the number of points. -/
theorem isHomologyFinite_of_homotopyEquiv_discrete {W : Type} [TopologicalSpace W] {D : Type}
    [TopologicalSpace D] [DiscreteTopology D] [Finite D] (e : ContinuousMap.HomotopyEquiv W D) :
    IsHomologyFinite W 1 ∧ eulerCharacteristic W = Nat.card D := by
  obtain ⟨h0, hfin, -, hrank⟩ := homology_of_homotopyEquiv_discrete e
  have hsub : ∀ n, 1 ≤ n → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) := fun n hn => h0 n (by omega)
  refine ⟨⟨fun n => ?_, hsub⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hfin
    · have := hsub n hn
      infer_instance
  · rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
      have := hsub n hn
      bettiNumber_eq_zero_of_subsingleton n W]
    simp [hrank]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {K : Set ℂ} {G : Y → K}

/-- The part over a convex open slab of a branched cover. -/
theorem isHomologyFinite_branchedCover_slab (hK : Convex ℝ K) (hG : Continuous G) {B : Finset ℂ}
    (hBK : ↑B ⊆ K) (hloc : IsLocalHomeomorphOn G {y | (G y : ℂ) ∉ B})
    (hfin : ∀ w : ℂ, {y | (G y : ℂ) = w}.Finite) {d : ℕ}
    (hd : ∀ w ∈ K, w ∉ B → {y | (G y : ℂ) = w}.ncard = d) {U : Set ℂ} (hU : IsOpen U)
    (hUc : Convex ℝ U) (hne : (K ∩ U).Nonempty) :
    ∃ N, IsHomologyFinite {y | (G y : ℂ) ∈ U} N ∧ eulerCharacteristic {y | (G y : ℂ) ∈ U} =
      d + ∑ b ∈ B with b ∈ U, (({y | (G y : ℂ) = b}.ncard : ℤ) - d) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ p ∈ B, ∀ q ∈ B, p ≠ q → p.re + s * p.im ≠ q.re + s * q.im := by
    obtain ⟨s, hs⟩ := ((B ×ˢ B).image fun x : ℂ × ℂ =>
      -(x.1.re - x.2.re) / (x.1.im - x.2.im)).exists_notMem
    refine ⟨s, fun p hp q hq hne h => ?_⟩
    by_cases hi : p.im = q.im
    · exact hne (Complex.ext (by rw [hi] at h; linarith) hi)
    · refine hs (Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩)
      show -(p.re - q.re) / (p.im - q.im) = s
      rw [div_eq_iff (sub_ne_zero.2 hi)]
      linarith
  let φ : ℂ → ℝ := fun w => w.re + s * w.im
  have hφc : Continuous φ := by fun_prop
  have hφl : IsLinearMap ℝ φ := ⟨fun a b => by simp only [φ, Complex.add_re, Complex.add_im]; ring,
    fun c a => by simp only [φ, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      smul_eq_mul]; ring⟩
  generalize hn : (B.filter (· ∈ U)).card = n
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  set S := B.filter (· ∈ U) with hS
  rcases le_or_gt n 1 with h1 | h1
  · -- one marked point
    obtain ⟨b, hb, hbS⟩ : ∃ b ∈ K ∩ U, ∀ c ∈ S, c = b := by
      rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
      · exact ⟨hne.choose, hne.choose_spec, fun c hc => by simp [h] at hc⟩
      · obtain ⟨hcB, hcU⟩ := Finset.mem_filter.1 hc
        exact ⟨c, ⟨hBK hcB, hcU⟩, fun c' hc' =>
          Finset.card_le_one.1 (hn.le.trans h1) c' hc' c hc⟩
    have hcov : IsCoveringMapOn G (Subtype.val ⁻¹' ((K ∩ U) \ {b})) :=
      IsCoveringMapOn.of_isLocalHomeomorphOn hG (hloc.mono fun y hy hyB =>
        hy.2 (hbS _ (Finset.mem_filter.2 ⟨hyB, hy.1.2⟩)))
    obtain ⟨H, h0, h1', hfix⟩ := BranchedCover.exists_deformation_onto_fibre hG inter_subset_left
      (hK.inter hUc) hb hcov (hfin b)
    have hA : {y | (G y : ℂ) ∈ K ∩ U} = {y | (G y : ℂ) ∈ U} :=
      ext fun y => ⟨fun h => h.2, fun h => ⟨(G y).2, h⟩⟩
    have hsub : {y | (G y : ℂ) = b} ⊆ {y | (G y : ℂ) ∈ K ∩ U} := fun y hy => by
      show (G y : ℂ) ∈ K ∩ U
      rw [show (G y : ℂ) = b from hy]
      exact hb
    have := (hfin b).to_subtype
    have e := homotopyEquivOfDeformation hsub H h0 h1' hfix
    obtain ⟨hf, hχ⟩ := isHomologyFinite_of_homotopyEquiv_discrete e.symm
    rw [hA, Nat.card_coe_set_eq] at hχ
    rw [hA] at hf
    refine ⟨1, hf, ?_⟩
    rw [hχ]
    by_cases hbS' : b ∈ S
    · rw [show S = {b} from Finset.eq_singleton_iff_unique_mem.2 ⟨hbS', hbS⟩,
        Finset.sum_singleton]
      ring
    · rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun c hc => hbS' (hbS c hc ▸ hc),
        Finset.sum_empty, add_zero, hd b hb.1 fun h => hbS' (Finset.mem_filter.2 ⟨h, hb.2⟩)]
  · -- cut between the last two heights
    have hne' : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨M, hMS, hM⟩ := S.exists_max_image φ hne'
    have hne'' : (S.erase M).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hMS]; omega)
    obtain ⟨m, hmS, hm⟩ := (S.erase M).exists_max_image φ hne''
    obtain ⟨hmM, hmS⟩ := Finset.mem_erase.1 hmS
    obtain ⟨hMB, hMU⟩ := Finset.mem_filter.1 hMS
    obtain ⟨hmB, hmU⟩ := Finset.mem_filter.1 hmS
    have hlt : φ m < φ M := (hM m hmS).lt_of_ne (hs m hmB M hMB hmM)
    have hother : ∀ c ∈ S, c = M ∨ φ c ≤ φ m := fun c hc =>
      or_iff_not_imp_left.2 fun h => hm c (Finset.mem_erase.2 ⟨h, hc⟩)
    obtain ⟨α, hα, hαM⟩ := exists_between hlt
    obtain ⟨β, hβ, hβM⟩ := exists_between hαM
    set U₁ := U ∩ {w | φ w < β}
    set U₂ := U ∩ {w | α < φ w}
    have h₁o : IsOpen U₁ := hU.inter (isOpen_lt hφc continuous_const)
    have h₂o : IsOpen U₂ := hU.inter (isOpen_lt continuous_const hφc)
    have h₁c : Convex ℝ U₁ := hUc.inter (convex_halfSpace_lt hφl β)
    have h₂c : Convex ℝ U₂ := hUc.inter (convex_halfSpace_gt hφl α)
    obtain ⟨w, hw, hwα, hwβ⟩ : ∃ w ∈ K ∩ U, α < φ w ∧ φ w < β := by
      obtain ⟨γ, hγ, hγβ⟩ := exists_between hβ
      have hz : φ M - φ m ≠ 0 := sub_ne_zero.2 hlt.ne'
      set θ := (γ - φ m) / (φ M - φ m)
      have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
      refine ⟨(1 - θ) • m + θ • M, (hK.inter hUc) ⟨hBK hmB, hmU⟩ ⟨hBK hMB, hMU⟩
        (by linarith [hθ.2]) hθ.1 (by ring), ?_⟩
      have : φ ((1 - θ) • m + θ • M) = γ := by
        rw [hφl.map_add, hφl.map_smul, hφl.map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination div_mul_cancel₀ (γ - φ m) hz
      exact ⟨this.symm ▸ hγ, this.symm ▸ hγβ⟩
    have hS12 : (∀ c, c ∈ B ∧ c ∈ U₁ ↔ c ∈ S.erase M) ∧ (∀ c, c ∈ B ∧ c ∈ U₂ ↔ c = M) ∧
        ∀ c, ¬ (c ∈ B ∧ c ∈ U₁ ∩ U₂) := by
      refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
        simp only [Finset.mem_filter, Finset.mem_erase, mem_inter_iff, mem_ofPred_eq, U₁, U₂, hS]
      · refine ⟨fun h => ⟨fun h' => ?_, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, ?_⟩⟩
        · subst h'
          linarith [h.2.2]
        · rcases hother c (Finset.mem_filter.2 h.2) with h' | h'
          · exact absurd h' h.1
          · linarith
      · refine ⟨fun h => ?_, fun h => ⟨h ▸ hMB, h ▸ hMU, h ▸ by linarith⟩⟩
        rcases hother c (Finset.mem_filter.2 ⟨h.1, h.2.1⟩) with h' | h'
        · exact h'
        · linarith [h.2.2]
      · rintro ⟨hcB, ⟨hcU, hcβ⟩, -, hcα⟩
        rcases hother c (Finset.mem_filter.2 ⟨hcB, hcU⟩) with h' | h'
        · rw [h'] at hcβ
          linarith
        · linarith
    have hfilter : ∀ (V : Set ℂ) (T : Finset ℂ), (∀ c, c ∈ B ∧ c ∈ V ↔ c ∈ T) →
        B.filter (· ∈ V) = T := fun V T h => Finset.ext fun c => Finset.mem_filter.trans (h c)
    have e₁ := hfilter U₁ _ hS12.1
    have e₂ := hfilter U₂ {M} fun c => (hS12.2.1 c).trans Finset.mem_singleton.symm
    have e₃ := hfilter (U₁ ∩ U₂) ∅ fun c =>
      iff_of_false (hS12.2.2 c) (Finset.notMem_empty c)
    obtain ⟨N₁, f₁, χ₁⟩ := ih _ (by rw [Finset.card_erase_of_mem hMS]; omega) h₁o h₁c
      ⟨w, hw.1, hw.2, hwβ⟩ (congrArg Finset.card e₁)
    obtain ⟨N₂, f₂, χ₂⟩ := ih 1 h1 h₂o h₂c ⟨w, hw.1, hw.2, hwα⟩
      ((congrArg Finset.card e₂).trans (Finset.card_singleton M))
    obtain ⟨N₃, f₃, χ₃⟩ := ih 0 (by omega) (h₁o.inter h₂o) (h₁c.inter h₂c)
      ⟨w, hw.1, ⟨hw.2, hwβ⟩, hw.2, hwα⟩ ((congrArg Finset.card e₃).trans Finset.card_empty)
    have hg : Continuous fun y => (G y : ℂ) := continuous_subtype_val.comp hG
    have hun : {y | (G y : ℂ) ∈ U₁} ∪ {y | (G y : ℂ) ∈ U₂} = {y | (G y : ℂ) ∈ U} := by
      ext y
      refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => ?_⟩
      rcases lt_or_ge (φ (G y)) β with h' | h'
      · exact .inl ⟨h, h'⟩
      · exact .inr ⟨h, lt_of_lt_of_le (show α < β from hwα.trans hwβ) h'⟩
    obtain ⟨f, χ⟩ := IsHomologyFinite.union_of_isOpen (h₁o.preimage hg) (h₂o.preimage hg)
      (f₁.mono (le_max_left N₁ (max N₂ N₃)))
      (f₂.mono ((le_max_left N₂ N₃).trans (le_max_right N₁ _)))
      (f₃.mono ((le_max_right N₂ N₃).trans (le_max_right N₁ _)))
    change IsHomologyFinite ↥({y | (G y : ℂ) ∈ U₁} ∪ {y | (G y : ℂ) ∈ U₂}) _ at f
    change eulerCharacteristic ↥({y | (G y : ℂ) ∈ U₁} ∪ {y | (G y : ℂ) ∈ U₂}) =
      eulerCharacteristic {y | (G y : ℂ) ∈ U₁} + eulerCharacteristic {y | (G y : ℂ) ∈ U₂} -
        eulerCharacteristic {y | (G y : ℂ) ∈ U₁ ∩ U₂} at χ
    rw [hun] at f χ
    refine ⟨_, f, χ.trans ?_⟩
    rw [χ₁, χ₂, χ₃, ← Finset.sum_erase_add S _ hMS, e₁, e₂, e₃, Finset.sum_singleton,
      Finset.sum_empty]
    ring

/-- **Riemann–Hurwitz.** A map of a compact space to a nonempty convex set in the plane, a local
homeomorphism with `d` points in each fibre off finitely many values, has Euler characteristic
`d` less the points missing over these values. -/
theorem eulerCharacteristic_of_branchedCover (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hG : Continuous G) {B : Finset ℂ} (hBK : ↑B ⊆ K)
    (hloc : IsLocalHomeomorphOn G {y | (G y : ℂ) ∉ B})
    (hfin : ∀ w : ℂ, {y | (G y : ℂ) = w}.Finite) {d : ℕ}
    (hd : ∀ w ∈ K, w ∉ B → {y | (G y : ℂ) = w}.ncard = d) :
    eulerCharacteristic Y = d - ∑ b ∈ B, ((d : ℤ) - {y | (G y : ℂ) = b}.ncard) := by
  obtain ⟨N, -, hχ⟩ := isHomologyFinite_branchedCover_slab hK hG hBK hloc hfin hd isOpen_univ
    convex_univ (by simpa using hKne)
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ Y)]
  refine (show eulerCharacteristic (univ : Set Y) = _ from hχ).trans ?_
  simp only [Finset.sum_sub_distrib, mem_univ, Finset.filter_true]
  ring

end AlgebraicTopology
