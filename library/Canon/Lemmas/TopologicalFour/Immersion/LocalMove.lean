/-
Moves of a map through a lift into the domain of a local diffeomorphism, and the immersed Whitney
move.
-/
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local moves through lifts

Let `Φ` be a local diffeomorphism on an open set `O` of a vector space into a manifold, not
necessarily injective, and let a map `F` lift through `Φ` by `l` on an open part `U` of its source,
every compact subset of `O` having closed preimage.  A family supported in `O` then changes `F`
to `Φ ∘ Θ t ∘ l` on `U` and leaves it alone elsewhere: the change is smooth in the time and the
point, stationary outside a closed subset of `U`, and keeps injectivity of the differentials.
A point outside `Φ '' O` has the same preimages before and after.

With `Φ` the map of an immersed Whitney disc this is the immersed Whitney move: if the moved
sheet lifts into the sheet of the model and the kept map meets `Φ '' O` in the bowl only, exactly
the meetings on the lifted part disappear.

## Main results

* `TopologicalFour.exists_moveThroughLift`: the change.
* `TopologicalFour.Whitney.exists_immersedWhitneyMove`: the immersed Whitney move.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : E → M} {O : Set E} {f : A → M} {U : Set A} {l : A → E}

/-- **A move through a lift.**  The family `Θ`, read through `Φ` on the lifted part of `f`, is a
smooth motion `G` of `f`, stationary outside a closed part of `U`; it keeps injective
differentials and the preimages of the points outside `Φ '' O`. -/
theorem exists_moveThroughLift
    (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ Φ z) (hf : ContMDiff IA I ∞ f)
    (hU : IsOpen U) (hl : ContMDiffOn IA 𝓘(ℝ, E) ∞ l U) (hlO : MapsTo l U O)
    (hfl : EqOn f (Φ ∘ l) U) (hclosed : ∀ K ⊆ O, IsCompact K → IsClosed (U ∩ l ⁻¹' K))
    {Θ : ℝ → E → E} (hΘ : IsSupportedFamily O Θ) :
    ∃ G : ℝ → A → M, ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∈ U, G t a = Φ (Θ t (l a))) ∧
      (∀ t, ∀ a ∉ U, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      ∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x) := by
  classical
  obtain ⟨hΘs, hΘ0, -, K, hK, hKO, hid⟩ := id hΘ
  let G : ℝ → A → M := fun t a => if a ∈ U then Φ (Θ t (l a)) else f a
  have hin : ∀ t, ∀ a ∈ U, G t a = Φ (Θ t (l a)) := fun t a ha => if_pos ha
  have hout : ∀ t, ∀ a ∉ U, G t a = f a := fun t a ha => if_neg ha
  have hC : ∀ t, ∀ a ∉ U ∩ l ⁻¹' K, G t a = f a := fun t a ha => by
    by_cases haU : a ∈ U
    · rw [hin t a haU, hid t (l a) fun h => ha ⟨haU, h⟩]
      exact (hfl haU).symm
    · exact hout t a haU
  have hΦd : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, E) I Φ z := fun z hz =>
    (hΦ z hz).mdifferentiableAt (by simp)
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ fun p : ℝ × A => G p.1 p.2 := fun p => by
    by_cases hp : p.2 ∈ U
    · have hΘl : ContMDiffAt (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, E) ∞ (fun q : ℝ × A => Θ q.1 (l q.2)) p :=
        hΘs.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space
          ((hl.contMDiffAt (hU.mem_nhds hp)).comp p contMDiffAt_snd))
      refine (((hΦ _ (hΘ.mapsTo p.1 (hlO hp))).contMDiffAt).comp p hΘl).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage continuous_snd).mem_nhds hp] with q hq
      exact hin q.1 q.2 hq
    · refine (hf.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [((hclosed K hKO hK).isOpen_compl.preimage continuous_snd).mem_nhds
        (x := p) fun h => hp h.1] with q hq
      exact hC q.1 q.2 hq
  refine ⟨G, hsmooth, fun a => ?_, hin, hout, ⟨_, hclosed K hKO hK, inter_subset_left, hC⟩,
    fun t a hinj => ?_, fun t a x hx => ?_⟩
  · by_cases ha : a ∈ U
    · rw [hin 0 a ha, hΘ0]
      exact (hfl ha).symm
    · exact hout 0 a ha
  · by_cases ha : a ∈ U
    · have hld : MDifferentiableAt IA 𝓘(ℝ, E) l a :=
        (hl.contMDiffAt (hU.mem_nhds ha)).mdifferentiableAt (by simp)
      have hf' : f =ᶠ[𝓝 a] Φ ∘ l := mem_of_superset (hU.mem_nhds ha) hfl
      rw [hf'.mfderiv_eq, mfderiv_comp a (hΦd _ (hlO ha)) hld] at hinj
      have hG' : G t =ᶠ[𝓝 a] Φ ∘ (Θ t ∘ l) := mem_of_superset (hU.mem_nhds ha) (hin t)
      have hΘd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Θ t) (l a) :=
        ((hΘ.contDiff t).differentiable (by simp) _).mdifferentiableAt
      rw [hG'.mfderiv_eq, mfderiv_comp a (hΦd _ (hΘ.mapsTo t (hlO ha))) (hΘd.comp a hld),
        mfderiv_comp a hΘd hld, mfderiv_eq_fderiv]
      have h1 : Injective (mfderiv IA 𝓘(ℝ, E) l a) := fun v w h =>
        hinj (congrArg (mfderiv 𝓘(ℝ, E) I Φ (l a)) h)
      exact (((hΦ _ (hΘ.mapsTo t (hlO ha))).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).injective).comp ((hΘ.bijective_fderiv t _).injective.comp h1)
    · have hG' : G t =ᶠ[𝓝 a] f :=
        mem_of_superset ((hclosed K hKO hK).isOpen_compl.mem_nhds fun h => ha h.1) (hC t)
      rw [hG'.mfderiv_eq]
      exact hinj
  · by_cases ha : a ∈ U
    · rw [hin t a ha, hfl ha]
      exact ⟨fun h => absurd ⟨_, hΘ.mapsTo t (hlO ha), h⟩ hx,
        fun h => absurd ⟨_, hlO ha, h⟩ hx⟩
    · rw [hout t a ha]

namespace Whitney

variable {B : Type*} {k : B → M} {Φ : Space → M} {O : Set Space} {l : A → Space}

omit [TopologicalSpace M] [TopologicalSpace A] in
/-- On the part lifted into the sheet, meetings with a map that lies in the bowl lift to the
corners of the bigon. -/
theorem eq_corner_of_lift (hlO : MapsTo l U O) (hfl : EqOn f (Φ ∘ l) U)
    (hsheet : ∀ a ∈ U, l a ∈ range sheet)
    (hk : ∀ z ∈ O, ∀ b, k b = Φ z → z ∈ range (bowl (-1))) {a : A} {b : B} (ha : a ∈ U)
    (hab : f a = k b) : l a = sheet (1, 0) ∨ l a = sheet (-1, 0) := by
  obtain ⟨s, hs⟩ := hsheet a ha
  obtain ⟨t, ht⟩ := hk _ (hlO ha) b (hab.symm.trans (hfl ha))
  rw [← hs]
  rcases sheet_eq_bowl_iff.1 (hs.trans ht.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The immersed Whitney move.**  Let `Φ` be a local diffeomorphism near the bigon, let `f` lift
on `U` into the sheet, and let `k` meet `Φ '' O` in the bowl at level `-1` only.  A motion of `f`,
stationary outside a closed part of `U`, removes exactly the meetings with `k` on `U` and makes no
new one; it keeps injective differentials and the preimages of the points outside `Φ '' O`. -/
theorem exists_immersedWhitneyMove (hO : IsOpen O) (hbigon : bigon ⊆ O)
    (hΦ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Space) I ∞ Φ z) (hf : ContMDiff IA I ∞ f)
    (hU : IsOpen U) (hl : ContMDiffOn IA 𝓘(ℝ, Space) ∞ l U) (hlO : MapsTo l U O)
    (hfl : EqOn f (Φ ∘ l) U) (hclosed : ∀ K ⊆ O, IsCompact K → IsClosed (U ∩ l ⁻¹' K))
    (hsheet : ∀ a ∈ U, l a ∈ range sheet)
    (hk : ∀ z ∈ O, ∀ b, k b = Φ z → z ∈ range (bowl (-1))) :
    ∃ G : ℝ → A → M, ContMDiff (𝓘(ℝ, ℝ).prod IA) I ∞ (fun p : ℝ × A => G p.1 p.2) ∧
      (∀ a, G 0 a = f a) ∧ (∀ t, ∀ a ∉ U, G t a = f a) ∧
      (∃ C, IsClosed C ∧ C ⊆ U ∧ ∀ t, ∀ a ∉ C, G t a = f a) ∧
      (∀ t a, Injective (mfderiv IA I f a) → Injective (mfderiv IA I (G t) a)) ∧
      (∀ t a, ∀ x ∉ Φ '' O, (G t a = x ↔ f a = x)) ∧
      ∀ a b, G 1 a = k b ↔ f a = k b ∧ a ∉ U := by
  obtain ⟨Θ, hΘ, hoff⟩ := exists_whitneyPush hO hbigon
  obtain ⟨G, hsmooth, h0, hin, hout, hstat, hinj, hpre⟩ :=
    exists_moveThroughLift hΦ hf hU hl hlO hfl hclosed hΘ
  refine ⟨G, hsmooth, h0, hout, hstat, hinj, hpre, fun a b => ?_⟩
  by_cases ha : a ∈ U
  · refine ⟨fun h => ?_, fun h => absurd ha h.2⟩
    rw [hin 1 a ha] at h
    obtain ⟨t, ht⟩ := hk _ (hΘ.mapsTo 1 (hlO ha)) b h.symm
    obtain ⟨s, hs⟩ := hsheet a ha
    exact absurd (by rw [hs, ht]) (hoff s t)
  · rw [hout 1 a ha]
    exact ⟨fun h => ⟨h, ha⟩, fun h => h.1⟩

end Whitney

end TopologicalFour
