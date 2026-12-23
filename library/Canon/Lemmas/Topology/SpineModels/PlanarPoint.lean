/-
Points with a neighbourhood that embeds in the plane.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar points

A plane with a further wing has no neighbourhood that injects continuously into the plane, by
invariance of domain; in particular an inner point of the axis of three half squares has none.
-/

noncomputable section

open Topology Set Filter

namespace SpineWitness

/-- A point with a neighbourhood that injects continuously into the plane. -/
def IsPlanarAt {Y : Type*} [TopologicalSpace Y] (y : Y) : Prop :=
  ∃ U ∈ 𝓝 y, ∃ f : Y → ℝ × ℝ, ContinuousOn f U ∧ InjOn f U

variable {X : Type*} [TopologicalSpace X]

/-- A closed neighbourhood sees whether its points are planar. -/
theorem isPlanarAt_iff {N : Set X} {Y : Type*} [TopologicalSpace Y] (h : N ≃ₜ Y) {y : N}
    (hy : N ∈ 𝓝 (y : X)) : IsPlanarAt (y : X) ↔ IsPlanarAt (h y) := by
  classical
  constructor
  · rintro ⟨U, hU, f, hf, hinj⟩
    refine ⟨(fun z => ((h.symm z : N) : X)) ⁻¹' U, ?_, fun z => f (h.symm z), ?_, ?_⟩
    · exact (continuous_subtype_val.comp h.symm.continuous).continuousAt.preimage_mem_nhds
        (by simpa using hU)
    · exact hf.comp (continuous_subtype_val.comp h.symm.continuous).continuousOn fun _ hz => hz
    · exact fun a ha b hb hab => h.symm.injective (Subtype.ext (hinj ha hb hab))
  · rintro ⟨V, hV, f, hf, hinj⟩
    let g : X → ℝ × ℝ := fun z => if hz : z ∈ N then f (h ⟨z, hz⟩) else 0
    have hW : Subtype.val '' (h ⁻¹' V) ∈ 𝓝 (y : X) := by
      rw [← map_nhds_subtype_coe_eq_nhds y.2 hy]
      exact image_mem_map (h.continuous.continuousAt.preimage_mem_nhds hV)
    have hg : ∀ z : N, g (z : X) = f (h z) := fun z => by simp [g, z.2]
    refine ⟨_, hW, g, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hc : ContinuousWithinAt (fun w : N => f (h w)) (h ⁻¹' V) z :=
        (hf (h z) hz).comp h.continuous.continuousAt.continuousWithinAt fun _ hw => hw
      have hmap : 𝓝[Subtype.val '' (h ⁻¹' V)] (z : X) =
          map Subtype.val (𝓝[h ⁻¹' V] z) :=
        (IsInducing.subtypeVal.map_nhdsWithin_eq (h ⁻¹' V) z).symm
      unfold ContinuousWithinAt
      rw [hmap, tendsto_map'_iff, hg z]
      exact Tendsto.congr (fun w => (hg w).symm) hc
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [hg, hg] at hab
      rw [h.injective (hinj ha hb hab)]

/-- **A plane with a further wing is not planar.**  `g` embeds a neighbourhood of the origin of the
plane in `Y` and `c` is a path from the same point off the image of `g`. -/
theorem not_isPlanarAt {Y : Type*} [TopologicalSpace Y] {y : Y} (g : ℝ × ℝ → Y) (c : ℝ → Y)
    {S : Set (ℝ × ℝ)} (hS : S ∈ 𝓝 (0 : ℝ × ℝ)) (hg : ContinuousOn g S) (hgi : InjOn g S)
    (hg0 : g 0 = y) (hc : ContinuousAt c 0) (hc0 : c 0 = y) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ s : ℝ, 0 < s → s < δ → ∀ p ∈ S, g p ≠ c s) : ¬ IsPlanarAt y := by
  rintro ⟨U, hU, f, hf, hinj⟩
  have hpre : g ⁻¹' U ∈ 𝓝 (0 : ℝ × ℝ) :=
    (hg.continuousAt hS).preimage_mem_nhds (hg0.symm ▸ hU)
  obtain ⟨V, hVsub, hVo, hV0⟩ := mem_nhds_iff.mp (inter_mem hS hpre)
  have hopen : IsOpen ((fun p => f (g p)) '' V) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hVo ?_ ?_
    · exact hf.comp (hg.mono fun p hp => (hVsub hp).1) fun p hp => (hVsub hp).2
    · exact fun a ha b hb hab => hgi (hVsub ha).1 (hVsub hb).1
        (hinj (hVsub ha).2 (hVsub hb).2 hab)
  have hfc : ContinuousAt (fun s => f (c s)) 0 :=
    ContinuousAt.comp_of_eq (hf.continuousAt hU) hc hc0
  have hmem : (fun p => f (g p)) '' V ∈ 𝓝 (f (c 0)) :=
    hopen.mem_nhds ⟨0, hV0, by simp [hg0, hc0]⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), f (c s) ∈ (fun p => f (g p)) '' V ∧ c s ∈ U :=
    Filter.Eventually.and (hfc.preimage_mem_nhds hmem) (hc.preimage_mem_nhds (hc0.symm ▸ hU))
  have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), (f (c s) ∈ (fun p => f (g p)) '' V ∧ c s ∈ U) ∧
      s ∈ Ioo (0 : ℝ) δ :=
    (hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hδ)
  obtain ⟨s, ⟨⟨p, hp, hps⟩, hsU⟩, hs⟩ := hev'.exists
  exact hne s hs.1 hs.2 p (hVsub hp).1 (hinj (hVsub hp).2 hsU hps)

/-- In a set that holds three half squares along an interval, the inner points of the interval are
not planar. -/
theorem not_isPlanarAt_wings {m : Set (Fin 3 → ℝ)}
    (hm : ∀ x : Fin 3 → ℝ, |x 0| ≤ 1 ∧ ((x 2 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
      (x 1 = 0 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ∨ (x 1 = x 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 0)) → x ∈ m) {y : m}
    (h0 : |(y : Fin 3 → ℝ) 0| < 1) (h1 : (y : Fin 3 → ℝ) 1 = 0) (h2 : (y : Fin 3 → ℝ) 2 = 0) :
    ¬ IsPlanarAt y := by
  classical
  set t := (y : Fin 3 → ℝ) 0 with ht
  obtain ⟨ha, hb⟩ := abs_lt.mp h0
  let S : Set (ℝ × ℝ) := Ioo (-1 - t) (1 - t) ×ˢ Ioo (-1) 1
  let G : ℝ × ℝ → Fin 3 → ℝ := fun p => ![t + p.1, max p.2 0, max (-p.2) 0]
  let C : ℝ → Fin 3 → ℝ := fun s => ![t, -min (max s 0) 1, -min (max s 0) 1]
  have hG : ∀ p ∈ S, G p ∈ m := by
    rintro ⟨a, b⟩ ⟨⟨a1, a2⟩, b1, b2⟩
    refine hm _ ⟨abs_le.mpr ⟨by simp [G]; linarith, by simp [G]; linarith⟩, ?_⟩
    rcases le_total b 0 with hb' | hb'
    · refine .inr (.inl ?_)
      simp [G, hb']
      linarith
    · refine .inl ?_
      simp [G, hb']
      linarith
  have hC : ∀ s, C s ∈ m := fun s =>
    hm _ ⟨by simpa [C] using h0.le,
      .inr (.inr ⟨by simp [C], by simp [C], by simp [C]⟩)⟩
  let g : ℝ × ℝ → m := fun p => if hp : p ∈ S then ⟨G p, hG p hp⟩ else y
  have hgv : ∀ p ∈ S, (g p : Fin 3 → ℝ) = G p := fun p hp => by simp [g, hp]
  have hy : (y : Fin 3 → ℝ) = ![t, 0, 0] := by
    ext i
    fin_cases i <;> simp [← ht, h1, h2]
  have h0S : (0 : ℝ × ℝ) ∈ S := ⟨⟨by simp; linarith, by simp; linarith⟩, by simp, by simp⟩
  refine not_isPlanarAt g (fun s => ⟨C s, hC s⟩) (S := S)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h0S) ?_ ?_ ?_ ?_ ?_ one_pos ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ContinuousOn.congr (by fun_prop) hgv
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
    have h' := congrArg Subtype.val h
    rw [hgv _ hp, hgv _ hq] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    have e2 := congrFun h' 2
    simp [G] at e0 e1 e2
    refine Prod.ext e0 ?_
    rcases le_total b 0 with hb' | hb' <;> rcases le_total b' 0 with hb'' | hb'' <;>
      simp [hb', hb''] at e1 e2 ⊢ <;> linarith
  · exact Subtype.ext (by rw [hgv 0 h0S, hy]; ext i; fin_cases i <;> simp [G])
  · refine Continuous.continuousAt ?_
    fun_prop
  · exact Subtype.ext (by rw [hy]; ext i; fin_cases i <;> simp [C])
  · intro s hs hs1 p hp h
    have h' := congrArg Subtype.val h
    rw [hgv p hp] at h'
    have e1 := congrFun h' 1
    simp [G, C, hs.le, hs1.le] at e1
    linarith [le_max_right p.2 (0 : ℝ)]

end SpineWitness

end
