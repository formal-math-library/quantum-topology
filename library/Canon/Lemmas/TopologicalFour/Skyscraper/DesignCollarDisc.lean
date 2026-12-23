/-
A closed gap with its disc is recursively starlike-equivalent.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.DiscCollapse
import Mathlib.Analysis.Complex.Basic

/-!
# A closed gap with its disc

In a straight collar, let the model contain a body of revolution `ψ '' {(z, h) | (‖z‖, h) ∈ C}`
spanned by the flat disc `ψ '' {(z, 0) | ‖z‖ ≤ 1}`, in a chart `ψ` off the boundary.  Times a
closed interval inside the whole one, with the disc at the upper end, it is recursively
starlike-equivalent.

* `TopologicalFour.Skyscraper.exists_strictMono_bend`: the change of the height coordinate.
* `TopologicalFour.Skyscraper.isRecursivelyStarlikeEquivalent_collar_disc`: the closed gap with
  its disc.
-/

open Set Metric Topology TopologicalFour.Decomposition

namespace TopologicalFour.Skyscraper

/-- An increasing change of coordinate which is affine from `[-1, 0]` onto `[l, r]` and keeps
`(-2, 2)` inside `(a, b)`. -/
theorem exists_strictMono_bend {a b l r : ℝ} (hal : a < l) (hlr : l < r) (hrb : r < b) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ φ (-1) = l ∧ φ 0 = r ∧
      a < φ (-2) ∧ φ 2 < b := by
  set e := min (r - l) (min ((l - a) / 2) ((b - r) / 3)) with he
  have he0 : 0 < e :=
    lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have he₁ : e ≤ r - l := min_le_left _ _
  have he₂ : e ≤ (l - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : e ≤ (b - r) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun t => r + e * t + (r - l - e) * max (-1) (min t 0), by fun_prop, fun s t hst => ?_,
    ?_, ?_, ?_, ?_⟩
  · have h : max (-1) (min s 0) ≤ max (-1) (min t 0) := max_le_max le_rfl (min_le_min hst.le le_rfl)
    nlinarith
  all_goals norm_num
  · ring
  all_goals linarith

/-- In a straight collar a body of revolution times a closed interval, with the disc which spans
it at the upper end, is recursively starlike-equivalent. -/
theorem isRecursivelyStarlikeEquivalent_collar_disc {V : Type*} [TopologicalSpace V] {H : Type*}
    [TopologicalSpace H] [CompactSpace H] [T2Space H] {a b l r : ℝ} {B : Set V}
    {chart : V × ℝ → H} (hcont : ContinuousOn chart (univ ×ˢ Icc a b))
    (hinj : InjOn chart (univ ×ˢ Icc a b))
    (hopen : ∀ W : Set V, IsOpen W → W ⊆ Bᶜ → ∀ s t, a ≤ s → t ≤ b →
      IsOpen (chart '' (W ×ˢ Ioo s t)))
    (hal : a < l) (hlr : l < r) (hrb : r < b) {ψ : ℂ × ℝ → V} (hψc : Continuous ψ)
    (hψi : Function.Injective ψ) (hψo : IsOpenMap ψ) (hψB : ∀ z, ψ z ∉ B) {C : Set (ℝ × ℝ)}
    (hCc : IsClosed C) (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ |p.2| ≤ 1)
    (hstar : StarConvex ℝ ((1 : ℝ), (0 : ℝ)) C) :
    IsRecursivelyStarlikeEquivalent (ℂ × ℝ × ℝ)
      (chart '' ((ψ '' {z | (‖z.1‖, z.2) ∈ C}) ×ˢ Icc l r) ∪
        chart '' ((ψ '' {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0}) ×ˢ {r})) := by
  obtain ⟨φ, hφc, hφm, hφl, hφr, hφa, hφb⟩ := exists_strictMono_bend hal hlr hrb
  have hφI : ∀ t ∈ Icc (-2 : ℝ) 2, φ t ∈ Icc a b := fun t ht =>
    ⟨hφa.le.trans (hφm.monotone ht.1), (hφm.monotone ht.2).trans hφb.le⟩
  set Φ : ℂ × ℝ × ℝ → H := fun z => chart (ψ (z.1, z.2.1), φ z.2.2) with hΦ
  set O : Set (ℂ × ℝ × ℝ) := {z | z.2.2 ∈ Ioo (-2 : ℝ) 2}
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop)
  have hmem : ∀ z ∈ O, (ψ (z.1, z.2.1), φ z.2.2) ∈ univ ×ˢ Icc a b := fun z hz =>
    ⟨mem_univ _, hφI _ (Ioo_subset_Icc_self hz)⟩
  have hΦc : ContinuousOn Φ O :=
    hcont.comp (by fun_prop : Continuous fun z : ℂ × ℝ × ℝ =>
      (ψ (z.1, z.2.1), φ z.2.2)).continuousOn hmem
  have hΦi : InjOn Φ O := fun z hz w hw he => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hinj (hmem z hz) (hmem w hw) he)
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj (hψi h₁)
    exact Prod.ext h₃ (Prod.ext h₄ (hφm.injective h₂))
  have hΦo : ∀ U ⊆ O, IsOpen U → IsOpen (Φ '' U) := fun U hUO hU => by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hU' : IsOpen ((fun p : (ℂ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) ⁻¹' U) :=
      hU.preimage (by fun_prop)
    obtain ⟨W, J, hW, hJ, hzW, hzJ, hWJ⟩ :=
      isOpen_prod_iff.1 hU' (z.1, z.2.1) z.2.2 (by exact hz)
    obtain ⟨s, t, hst, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((hJ.inter isOpen_Ioo).mem_nhds ⟨hzJ, hUO hz⟩)
    have hts : s < t := hst.1.trans hst.2
    have hIcc : Ioo s t ⊆ Ioo (-2) 2 := fun x hx => (hsub hx).2
    obtain ⟨hs2, ht2⟩ := (Ioo_subset_Ioo_iff hts).1 hIcc
    refine ⟨chart '' ((ψ '' W) ×ˢ Ioo (φ s) (φ t)), ?_, ?_, ?_⟩
    · rintro _ ⟨⟨_, u⟩, ⟨⟨p, hp, rfl⟩, hu⟩, rfl⟩
      obtain ⟨x, hx, hxu⟩ := intermediate_value_Ioo hts.le hφc.continuousOn hu
      exact ⟨(p.1, p.2, x), hWJ (show (p, x) ∈ W ×ˢ J from ⟨hp, (hsub hx).1⟩),
        show chart (ψ p, φ x) = chart (ψ p, u) by rw [hxu]⟩
    · refine hopen _ (hψo W hW) ?_ _ _ (hφI s ⟨hs2, hts.le.trans ht2⟩).1
        (hφI t ⟨hs2.trans hts.le, ht2⟩).2
      rintro _ ⟨p, -, rfl⟩
      exact hψB p
    · exact mem_image_of_mem _ ⟨mem_image_of_mem _ hzW, hφm hst.1, hφm hst.2⟩
  have hopenmap : IsOpenMap (O.domRestrict Φ) := fun U hU => by
    rw [show O.domRestrict Φ '' U = Φ '' (Subtype.val '' U) from (image_image Φ Subtype.val U).symm]
    exact hΦo _ (Subtype.coe_image_subset O U) (hO.isOpenMap_subtype_val U hU)
  let e : OpenPartialHomeomorph H (ℂ × ℝ × ℝ) :=
    (OpenPartialHomeomorph.ofContinuousOpenRestrict hΦi.toPartialEquiv hΦc hopenmap hO).symm
  have he : ∀ z, e.symm z = Φ z := fun z => rfl
  have hbox : closedBall (0 : ℂ) 4 ×ˢ closedBall (0 : ℝ × ℝ) 1 ⊆ e.target := by
    rintro z ⟨-, hz⟩
    show z.2.2 ∈ Ioo (-2 : ℝ) 2
    have := (abs_le.1 ((norm_snd_le z.2).trans (mem_closedBall_zero_iff.1 hz)))
    constructor <;> linarith
  set C' : Set (ℝ × ℝ × ℝ) := {p | (p.1, p.2.1) ∈ C ∧ p.2.2 ∈ Icc (-1 : ℝ) 0}
  have hC'c : IsClosed C' :=
    (hCc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))
  have hC' : ∀ p ∈ C', 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ ‖p.2‖ ≤ 1 := by
    rintro ⟨ρ, h, τ⟩ ⟨hp, hτ⟩
    obtain ⟨h₁, h₃, hh⟩ := hC _ hp
    refine ⟨h₁, h₃, max_le hh ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hτ.1, hτ.2.trans zero_le_one⟩
  have hstar' : StarConvex ℝ ((1 : ℝ), (0 : ℝ × ℝ)) C' := by
    rintro ⟨ρ, h, τ⟩ ⟨hp, hτ⟩ x y hx hy hxy
    refine ⟨hstar hp hx hy hxy, ?_⟩
    show x * 0 + y * τ ∈ Icc (-1 : ℝ) 0
    constructor <;> nlinarith [hτ.1, hτ.2]
  convert isRecursivelyStarlikeEquivalent_body_disc hC'c hC' hstar' e hbox using 1
  rw [image_union]
  congr 1
  · ext x
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
      rw [← hφl, ← hφr] at ht
      obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hφc.continuousOn ht
      exact ⟨(z.1, z.2, τ), ⟨hz, hτ⟩, he _⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(ψ (z.1, z.2.1), φ z.2.2), ⟨mem_image_of_mem _ hz.1, ?_⟩, (he z).symm⟩
      rw [← hφl, ← hφr]
      exact ⟨hφm.monotone hz.2.1, hφm.monotone hz.2.2⟩
  · ext x
    constructor
    · rintro ⟨⟨_, t⟩, ⟨⟨z, ⟨hz₁, hz₂⟩, rfl⟩, ht⟩, rfl⟩
      refine ⟨(z.1, z.2, 0), ⟨hz₁, Prod.ext hz₂ rfl⟩, ?_⟩
      rw [he]
      show chart (ψ (z.1, z.2), φ 0) = chart (ψ z, t)
      rw [hφr, show t = r from ht]
    · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      refine ⟨(ψ (z.1, z.2.1), φ z.2.2), ⟨mem_image_of_mem _ ⟨hz₁, congrArg Prod.fst hz₂⟩, ?_⟩,
        (he z).symm⟩
      rw [show z.2.2 = 0 from congrArg Prod.snd hz₂, hφr]
      rfl

end TopologicalFour.Skyscraper
