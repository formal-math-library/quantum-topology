/-
Isotopy of sets in the disc, seen in the half plane.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Skein.Spider.RankTwo
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Isotopy of sets in the disc and in the half plane

By the Alexander trick two sets in the closed disc are isotopic relative to the rim when a
homeomorphism of the disc that fixes the rim carries one onto the other.  The closed half plane is
the closed disc less one point of the rim, so this is the same as a homeomorphism of the plane that
does not move the points above the real line.

## Main results

* `Kuperberg.isIsotopicRelBoundary_iff`: isotopy relative to the rim by homeomorphisms of the disc.
* `Kuperberg.isIsotopicRelBoundary_image_iff`: isotopy relative to the rim by homeomorphisms of the
  plane.
-/

open Set Metric Topology

namespace Kuperberg

/-- Isotopy relative to the boundary of the disc: some homeomorphism of the disc that fixes the rim
carries one set onto the other. -/
theorem isIsotopicRelBoundary_iff {G G' : Set ℂ} : IsIsotopicRelBoundary G G' ↔
    ∃ h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → h x = x) ∧
      G' = (fun x => (h x : ℂ)) '' {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ G} := by
  constructor
  · rintro ⟨H, hH, -, hr, e⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH 1))
      (H.continuous.comp (by fun_prop)), hr 1, e⟩
  · rintro ⟨h, hr, e⟩
    obtain ⟨F, h₀, h₁, hF, hr'⟩ := h.exists_isotopy_of_forall_norm_eq_one hr
    exact ⟨F, fun t => (hF t).bijective, h₀, hr', by simpa only [h₁] using e⟩

variable {Φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}

/-- The closed disc is the closed half plane with a point at infinity. -/
theorem exists_homeomorph_onePoint (hs : {z : ℂ | z.im ≤ 0} ⊆ Φ.source) (hp : ‖p‖ = 1)
    (hi : Φ '' {z : ℂ | z.im ≤ 0} = closedBall 0 1 \ {p}) :
    ∃ e : OnePoint {z : ℂ // z.im ≤ 0} ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : {z : ℂ // z.im ≤ 0}, (e z : ℂ) = Φ z) ∧ (e .infty : ℂ) = p := by
  have hf : ∀ z : {z : ℂ // z.im ≤ 0}, Φ z ∈ closedBall (0 : ℂ) 1 \ {p} := fun z =>
    hi ▸ mem_image_of_mem Φ z.2
  let f : {z : ℂ // z.im ≤ 0} → closedBall (0 : ℂ) 1 := fun z => ⟨Φ z, (hf z).1⟩
  have hΦ : IsEmbedding fun z : {z : ℂ // z.im ≤ 0} => Φ z :=
    Φ.isOpenEmbedding_restrict.isEmbedding.comp (.inclusion hs)
  have hf' : IsEmbedding f :=
    .of_comp (hΦ.continuous.subtype_mk _) continuous_subtype_val hΦ
  let q : closedBall (0 : ℂ) 1 := ⟨p, by simp [hp]⟩
  have hq : range f = {q}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ h
      exact (hf z).2 (congrArg Subtype.val h)
    · intro hx
      obtain ⟨z, hz, e⟩ := hi.ge ⟨x.2, fun h => hx (Subtype.ext h)⟩
      exact ⟨⟨z, hz⟩, Subtype.ext e⟩
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq q f hf' hq, fun z => rfl, rfl⟩

/-- A homeomorphism of the closed half plane that fixes the line extends by the identity. -/
theorem exists_homeomorph_of_halfPlane (g : {z : ℂ // z.im ≤ 0} ≃ₜ {z : ℂ // z.im ≤ 0})
    (hg : ∀ z : {z : ℂ // z.im ≤ 0}, (z : ℂ).im = 0 → g z = z) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ ∀ z : {z : ℂ // z.im ≤ 0}, φ z = g z := by
  let ρ : ℂ → {z : ℂ // z.im ≤ 0} := fun z => ⟨⟨z.re, min z.im 0⟩, min_le_right _ _⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : ℂ => (_, _)) (by fun_prop)
  let F : ({z : ℂ // z.im ≤ 0} ≃ₜ {z : ℂ // z.im ≤ 0}) → ℂ → ℂ := fun k z => z + (k (ρ z) - ρ z)
  have hF : ∀ k, Continuous (F k) := fun k => by fun_prop
  have h₁ : ∀ k (z : {z : ℂ // z.im ≤ 0}), F k z = k z := fun k z => by
    have : ρ z = z := Subtype.ext (Complex.ext rfl (min_eq_left z.2))
    simp [F, this]
  have h₂ : ∀ k : {z : ℂ // z.im ≤ 0} ≃ₜ {z : ℂ // z.im ≤ 0},
      (∀ z : {z : ℂ // z.im ≤ 0}, (z : ℂ).im = 0 → k z = z) → ∀ z : ℂ, 0 ≤ z.im → F k z = z :=
    fun k hk z hz => by
      have : k (ρ z) = ρ z := hk _ (min_eq_right hz)
      simp [F, this]
  have hg' : ∀ z : {z : ℂ // z.im ≤ 0}, (z : ℂ).im = 0 → g.symm z = z := fun z hz =>
    g.symm_apply_eq.2 (hg z hz).symm
  refine ⟨⟨⟨F g, F g.symm, fun z => ?_, fun z => ?_⟩, hF g, hF g.symm⟩, h₂ g hg, h₁ g⟩
  · rcases le_total z.im 0 with hz | hz
    · rw [h₁ g ⟨z, hz⟩, h₁ g.symm, g.symm_apply_apply]
    · rw [h₂ g hg z hz, h₂ g.symm hg' z hz]
  · rcases le_total z.im 0 with hz | hz
    · rw [h₁ g.symm ⟨z, hz⟩, h₁ g, g.apply_symm_apply]
    · rw [h₂ g.symm hg' z hz, h₂ g hg z hz]

/-- Isotopy of sets in the disc and in the half plane. -/
theorem isIsotopicRelBoundary_image_iff {G G' : Set ℂ} (hs : {z : ℂ | z.im ≤ 0} ⊆ Φ.source)
    (hp : ‖p‖ = 1) (hi : Φ '' {z : ℂ | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z : ℂ, z.im ≤ 0 → (‖Φ z‖ = 1 ↔ z.im = 0)) (hG : G ⊆ {z | z.im ≤ 0})
    (hG' : G' ⊆ {z | z.im ≤ 0}) : IsIsotopicRelBoundary (Φ '' G) (Φ '' G') ↔
      ∃ h : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → h z = z) ∧ h '' G = G' := by
  obtain ⟨e, he, he'⟩ := exists_homeomorph_onePoint hs hp hi
  rw [isIsotopicRelBoundary_iff]
  constructor
  · rintro ⟨h, hr', hh⟩
    let k : OnePoint {z : ℂ // z.im ≤ 0} ≃ₜ OnePoint {z : ℂ // z.im ≤ 0} :=
      e.trans (h.trans e.symm)
    have hk : ∀ y, y ∈ range ((↑) : {z : ℂ // z.im ≤ 0} → OnePoint _) ↔
        k y ∈ range ((↑) : {z : ℂ // z.im ≤ 0} → OnePoint _) := fun y => by
      have hk' : k .infty = .infty := e.symm_apply_eq.2 (hr' (e .infty) (by rw [he', hp]))
      rw [← OnePoint.compl_infty, mem_compl_singleton_iff, mem_compl_singleton_iff,
        k.injective.ne_iff' hk']
    let c := (OnePoint.isOpenEmbedding_coe (X := {z : ℂ // z.im ≤ 0})).isEmbedding.toHomeomorph
    let g := c.trans ((k.subtype hk).trans c.symm)
    have hg : ∀ z, (g z : OnePoint _) = k z := fun z =>
      congrArg Subtype.val (c.apply_symm_apply (k.subtype hk (c z)))
    have hg' : ∀ z, Φ (g z) = h (e z) := fun z => by
      rw [← he, hg]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hΦ : ∀ z w : {z : ℂ // z.im ≤ 0}, Φ z = Φ w → z = w := fun z w hzw =>
      Subtype.ext (Φ.injOn (hs z.2) (hs w.2) hzw)
    obtain ⟨φ, h₀, h₁⟩ := exists_homeomorph_of_halfPlane g fun z hz => hΦ _ _ (by
      rw [hg', hr' _ (by rw [he, hr z z.2, hz]), he])
    refine ⟨φ, h₀, Subset.antisymm ?_ fun w hw => ?_⟩
    · rintro - ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hw'⟩ := hh.ge ⟨e (⟨z, hG hz⟩ : {z : ℂ // z.im ≤ 0}),
        ⟨z, hz, (he ⟨z, hG hz⟩).symm⟩, (hg' ⟨z, hG hz⟩).symm⟩
      obtain rfl : w = g ⟨z, hG hz⟩ := congrArg Subtype.val (hΦ ⟨w, hG' hw⟩ _ hw')
      rwa [h₁ ⟨z, hG hz⟩]
    · obtain ⟨x, ⟨z, hz, hx⟩, hw'⟩ := hh.le ⟨w, hw, rfl⟩
      obtain rfl : x = e (⟨z, hG hz⟩ : {z : ℂ // z.im ≤ 0}) := Subtype.ext (by rw [he, hx])
      refine ⟨z, hz, ?_⟩
      rw [h₁ ⟨z, hG hz⟩]
      exact congrArg Subtype.val (hΦ _ ⟨w, hG' hw⟩ ((hg' _).trans hw'))
  · rintro ⟨h, h₀, rfl⟩
    have h₁ : ∀ z, z.im ≤ 0 ↔ (h z).im ≤ 0 := fun z => by
      refine not_iff_not.1 ⟨fun hz => ?_, fun hz => ?_⟩
      · rwa [h₀ z (not_le.1 hz).le]
      · rwa [h.injective (h₀ _ (not_le.1 hz).le)] at hz
    let k : {z : ℂ // z.im ≤ 0} ≃ₜ {z : ℂ // z.im ≤ 0} := h.subtype h₁
    refine ⟨(e.symm.trans k.onePointCongr).trans e, fun x hx => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := e.surjective x
      have hy : k.onePointCongr y = y := by
        induction y using OnePoint.rec with
        | infty => rfl
        | coe z =>
          rw [he, hr z z.2] at hx
          exact congrArg OnePoint.some (Subtype.ext (h₀ z hx.ge))
      simp [hy]
    · ext x
      constructor
      · rintro ⟨-, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨e (⟨z, hG hz⟩ : {z : ℂ // z.im ≤ 0}), ⟨z, hz, (he ⟨z, hG hz⟩).symm⟩, ?_⟩
        simp [k, he]
      · rintro ⟨x, ⟨z, hz, hx⟩, rfl⟩
        obtain rfl : x = e (⟨z, hG hz⟩ : {z : ℂ // z.im ≤ 0}) := Subtype.ext (by rw [he, hx])
        refine ⟨h z, ⟨z, hz, rfl⟩, ?_⟩
        simp [k, he]

end Kuperberg
