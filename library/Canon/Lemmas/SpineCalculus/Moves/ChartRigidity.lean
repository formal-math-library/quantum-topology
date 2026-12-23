/-
Changes inside a chart that fix its boundary.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.UnitInterval

/-!
# Rigidity of a chart

A chart of a space is a continuous map of a ball which is injective off the boundary sphere, with
open image there; on the sphere it may identify points. A homeomorphism of the ball that fixes the
sphere is carried by such a chart to a homeomorphism of the space that is isotopic to the
identity. So two subdivisions of the ball that agree on the sphere and have the same pattern of
identifications give isotopic subdivisions of the space.

## Main results

* `SpineCalculus.exists_isotopy_of_family`: a family of bijections of a compact space, carried
  through a map that is injective where they move points.
* `SpineCalculus.exists_isotopy_of_chart`: a change of the ball rel boundary, carried to the space.
* `SpineCalculus.exists_isotopy_of_subdivisions`: two subdivisions of one chart.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace SpineCalculus

variable {M X E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A continuous family of bijections of a compact space that starts at the identity and fixes
every point off `V`, read through a map that is injective and open on `V`, is an isotopy of the
space that moves no point off the image of `V`. -/
theorem exists_isotopy_of_family [CompactSpace X] {φ : X → M} (hφ : Continuous φ) {V : Set X}
    (hinj : ∀ x y, x ∈ V → φ y = φ x → y = x) (hopen : IsOpen (φ '' V)) {G : I × X → X}
    (hG : Continuous G) (hG0 : ∀ x, G (0, x) = x)
    (hGb : ∀ s, Function.Bijective fun x => G (s, x)) (hGfix : ∀ s, ∀ x ∉ V, G (s, x) = x) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ s x, H s (φ x) = φ (G (s, x))) ∧ ∀ s p, p ∉ φ '' V → H s p = p := by
  classical
  set U := φ '' V with hU
  let Φ : I × M → M := fun p => if h : p.2 ∈ U then φ (G (p.1, h.choose)) else p.2
  have hΦU : ∀ s x, Φ (s, φ x) = φ (G (s, x)) := fun s x => by
    by_cases h : φ x ∈ U
    · simp only [Φ, dif_pos h]
      exact congrArg (fun z => φ (G (s, z)))
        (hinj _ x (Exists.choose_spec h).1 (Exists.choose_spec h).2.symm).symm
    · simp only [Φ, dif_neg h]
      rw [hGfix s x fun hx => h (mem_image_of_mem φ hx)]
  have hΦout : ∀ s, ∀ p ∉ U, Φ (s, p) = p := fun s p h => by simp only [Φ, dif_neg h]
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, ← univ_prod_univ, ← union_compl_self (range φ),
      show range φ ∪ (range φ)ᶜ = range φ ∪ Uᶜ from Subset.antisymm
        (union_subset_union_right _ (compl_subset_compl.2 (image_subset_range _ _)))
        (fun p _ => (em (p ∈ range φ))), prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (isCompact_range hφ).isClosed) (isClosed_univ.prod hopen.isClosed_compl)
    · let π : I × X → ↥((univ : Set I) ×ˢ range φ) := fun p =>
        ⟨(p.1, φ p.2), trivial, mem_range_self p.2⟩
      have hπ : Continuous π := (continuous_fst.prodMk (hφ.comp continuous_snd)).subtype_mk _
      have hπs : Function.Surjective π := fun ⟨⟨s, p⟩, _, x, hx⟩ =>
        ⟨(s, x), Subtype.ext (Prod.ext rfl hx)⟩
      rw [continuousOn_iff_continuous_domRestrict,
        (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff]
      exact (hφ.comp hG).congr fun p => (hΦU p.1 p.2).symm
    · exact continuous_snd.continuousOn.congr fun p hp => hΦout p.1 p.2 hp.2
  have hmem : ∀ s x, x ∈ V → G (s, x) ∈ V := fun s x hx => by
    by_contra h
    have e : G (s, x) = x := (hGb s).1 (hGfix s _ h)
    exact h (by rwa [e])
  have hΦb : ∀ s, Function.Bijective fun p => Φ (s, p) := by
    intro s
    constructor
    · intro p q hpq
      simp only at hpq
      by_cases hp : p ∈ U <;> by_cases hq : q ∈ U
      · obtain ⟨x, hx, rfl⟩ := hp
        obtain ⟨y, hy, rfl⟩ := hq
        rw [hΦU, hΦU] at hpq
        exact congrArg φ ((hGb s).1 (hinj _ _ (hmem s y hy) hpq))
      · obtain ⟨x, hx, rfl⟩ := hp
        rw [hΦU, hΦout s q hq] at hpq
        exact absurd ⟨_, hmem s x hx, hpq⟩ hq
      · obtain ⟨y, hy, rfl⟩ := hq
        rw [hΦU, hΦout s p hp] at hpq
        exact absurd ⟨_, hmem s y hy, hpq.symm⟩ hp
      · rwa [hΦout s p hp, hΦout s q hq] at hpq
    · intro q
      by_cases hq : q ∈ range φ
      · obtain ⟨y, rfl⟩ := hq
        obtain ⟨x, rfl⟩ := (hGb s).2 y
        exact ⟨φ x, hΦU s x⟩
      · exact ⟨q, hΦout s q fun h => hq (image_subset_range _ _ h)⟩
  have hinv : ∀ s, Continuous (Equiv.ofBijective _ (hΦb s)).symm := fun s => by
    have hc : Continuous fun p => Φ (s, p) := hΦc.comp (Continuous.prodMk_right s)
    rw [← continuousOn_univ, show (univ : Set M) = range φ ∪ Uᶜ from
      (eq_univ_of_forall fun p => (em (p ∈ range φ)).imp_right
        fun h hU => h (image_subset_range _ _ hU)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range hφ).isClosed hopen.isClosed_compl
    · have : CompactSpace ↥(range φ) := isCompact_iff_compactSpace.1 (isCompact_range hφ)
      have hmaps : ∀ p : range φ, Φ (s, p) ∈ range φ := fun ⟨_, x, hx⟩ =>
        ⟨G (s, x), by subst hx; exact (hΦU s x).symm⟩
      let ψ : range φ → range φ := fun p => ⟨_, hmaps p⟩
      have hψ : Function.Bijective ψ := ⟨fun p q h =>
          Subtype.ext ((hΦb s).1 (congrArg Subtype.val h)), fun ⟨q, y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hGb s).2 y
        exact ⟨⟨φ x, mem_range_self x⟩, Subtype.ext ((hΦU s x).trans hy)⟩⟩
      let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ)
        ((hc.comp continuous_subtype_val).subtype_mk _)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp e.symm.continuous).congr fun q => ?_
      refine ((Equiv.symm_apply_eq _).2 ?_).symm
      exact congrArg Subtype.val (e.apply_symm_apply q).symm
    · exact continuousOn_id.congr fun p hp => (Equiv.symm_apply_eq _).2 (hΦout s p hp).symm
  let H : I → M ≃ₜ M := fun s =>
    { toEquiv := Equiv.ofBijective _ (hΦb s)
      continuous_toFun := hΦc.comp (Continuous.prodMk_right s)
      continuous_invFun := hinv s }
  refine ⟨H, hΦc, Homeomorph.ext fun p => ?_, hΦU, fun s p hp => hΦout s p hp⟩
  show Φ (0, p) = p
  by_cases h : p ∈ U
  · obtain ⟨x, hx, rfl⟩ := h
    rw [hΦU, hG0]
  · exact hΦout 0 p h

/-- A homeomorphism `k` of a ball that fixes the boundary sphere, read through a chart `φ`, is
the end of an isotopy of the space that moves no point off the inside of the chart. -/
theorem exists_isotopy_of_chart (Θ : X ≃ₜ closedBall (0 : E) 1) {φ : X → M} (hφ : Continuous φ)
    (hinj : ∀ x y, ‖(Θ x : E)‖ < 1 → φ y = φ x → y = x)
    (hopen : IsOpen (φ '' {x | ‖(Θ x : E)‖ < 1})) (k : X ≃ₜ X)
    (hk : ∀ x, ‖(Θ x : E)‖ = 1 → k x = x) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ x, H 1 (φ x) = φ (k x)) ∧ ∀ s p, p ∉ φ '' {x | ‖(Θ x : E)‖ < 1} → H s p = p := by
  have : CompactSpace X := Θ.symm.compactSpace
  obtain ⟨F, hF0, hF1, hFh, hFfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one
    (Θ.symm.trans (k.trans Θ)) fun z hz => by
      have := hk (Θ.symm z) (by rwa [Θ.apply_symm_apply])
      simp [this]
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_family hφ hinj hopen
    (G := fun p => Θ.symm (F (p.1, Θ p.2)))
    (Θ.symm.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd))))
    (fun x => by simp [hF0]) (fun s => Θ.symm.bijective.comp ((hFh s).bijective.comp Θ.bijective))
    fun s x hx => by
      rw [hFfix s (Θ x) ((mem_closedBall_zero_iff.1 (Θ x).2).eq_or_lt.resolve_right hx),
        Θ.symm_apply_apply]
  exact ⟨H, hH, hH0, fun x => (hH1 1 x).trans (by simp [hF1]), hHfix⟩

omit [TopologicalSpace M] [T2Space M] in
/-- Two maps of a compact space onto a compact Hausdorff space with the same pattern of
identifications differ by a homeomorphism. -/
theorem exists_homeomorph_comp_eq [CompactSpace X] [T2Space X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {g g' : Y → X} (hg : Continuous g) (hg' : Continuous g')
    (hgs : Function.Surjective g) (hgs' : Function.Surjective g')
    (hiff : ∀ y z, g y = g z ↔ g' y = g' z) : ∃ k : X ≃ₜ X, ∀ y, k (g y) = g' y := by
  let f : X → X := fun x => g' (hgs x).choose
  have hf : ∀ y, f (g y) = g' y := fun y => (hiff _ _).1 (hgs (g y)).choose_spec
  have hfb : Function.Bijective f := ⟨fun x x' h => by
      have := (hiff _ _).2 h
      rwa [(hgs x).choose_spec, (hgs x').choose_spec] at this,
    fun x => let ⟨y, hy⟩ := hgs' x; ⟨g y, (hf y).trans hy⟩⟩
  have hfc : Continuous f :=
    (hg.isClosedMap.isQuotientMap hg hgs).continuous_iff.2 (hg'.congr fun y => (hf y).symm)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf⟩

/-- **Two subdivisions of one chart.** If `g` and `g'` cover the ball with the same pattern of
identifications and agree where `g` reaches the sphere, then some isotopy of the space, moving no
point off the inside of the chart, ends in a map carrying `φ ∘ g` to `φ ∘ g'`. -/
theorem exists_isotopy_of_subdivisions {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (Θ : X ≃ₜ closedBall (0 : E) 1) {φ : X → M} (hφ : Continuous φ)
    (hinj : ∀ x y, ‖(Θ x : E)‖ < 1 → φ y = φ x → y = x)
    (hopen : IsOpen (φ '' {x | ‖(Θ x : E)‖ < 1})) {g g' : Y → X} (hg : Continuous g)
    (hg' : Continuous g') (hgs : Function.Surjective g) (hgs' : Function.Surjective g')
    (hiff : ∀ y z, g y = g z ↔ g' y = g' z) (hbd : ∀ y, ‖(Θ (g y) : E)‖ = 1 → g' y = g y) :
    ∃ H : I → M ≃ₜ M, Continuous (fun p : I × M => H p.1 p.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ y, H 1 (φ (g y)) = φ (g' y)) ∧
      ∀ s p, p ∉ φ '' {x | ‖(Θ x : E)‖ < 1} → H s p = p := by
  have : CompactSpace X := Θ.symm.compactSpace
  have : T2Space X := Θ.symm.t2Space
  obtain ⟨k, hk⟩ := exists_homeomorph_comp_eq hg hg' hgs hgs' hiff
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_of_chart Θ hφ hinj hopen k fun x hx => by
    obtain ⟨y, rfl⟩ := hgs x
    exact (hk y).trans (hbd y hx)
  exact ⟨H, hH, hH0, fun y => (hH1 (g y)).trans (congrArg φ (hk y)), hHfix⟩

end SpineCalculus

end
