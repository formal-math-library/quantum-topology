import Canon.Other.Proofs.Lemmas.Knot.Alexander.Inversion
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Slicing
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# Circles on topological spheres in space

By the Jordan curve theorem, read by stereographic projection, every embedded circle on a set that
is a continuous injective image of the round sphere separates it.

## Main results

* `Canon.Alexander.separatedByCircles_image`
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Manifold ContDiff

namespace Canon.Alexander

/-- A horizontal point is not the south pole. -/
lemma horizontal_ne_south (z : ℂ) : ((z, 0) : ℂ × ℝ) ≠ south := fun e => by
  simpa [south] using congrArg Prod.snd e

/-- A point of the sphere is the image of its projection to the horizontal plane. -/
lemma southInversion_projection {p : ℂ × ℝ} (hp : p ≠ south) (h : sqNorm p = 1) :
    southInversion ((southInversion p).1, 0) = p := by
  rw [show ((southInversion p).1, (0 : ℝ)) = southInversion p from
    Prod.ext rfl ((southInversion_snd_eq_zero_iff hp).2 h).symm, southInversion_southInversion]

/-- The horizontal plane goes to the sphere. -/
lemma sqNorm_southInversion_horizontal (z : ℂ) : sqNorm (southInversion (z, 0)) = 1 := by
  rw [← southInversion_snd_eq_zero_iff (southInversion_ne_south (horizontal_ne_south z)),
    southInversion_southInversion]

/-- No circle fills the round sphere. -/
lemma exists_not_mem_range_circle {a : Circle → ℂ × ℝ} (ha : Continuous a) (hinj : Injective a) :
    ∃ q ∈ roundSphere, q ∉ range a := by
  by_contra! hall
  let e := (ha.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have hmem : ∀ z : Circle, (((z : ℂ), 0) : ℂ × ℝ) ∈ range a := fun z => hall _ (by
    show sqNorm ((z : ℂ), 0) = 1
    simp [sqNorm, Circle.norm_coe])
  let h : Circle → Circle := fun z => e.symm ⟨((z : ℂ), 0), hmem z⟩
  have hh : ∀ z, a (h z) = ((z : ℂ), 0) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem z⟩)
  have hsurj := surjective_of_injective_circle
    (h := h) (e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
    fun z w hzw => Subtype.ext (congrArg Prod.fst ((hh z).symm.trans (hzw ▸ hh w)))
  obtain ⟨u, hu⟩ := hall ((0 : ℂ), 1) (show sqNorm _ = 1 by simp [sqNorm])
  obtain ⟨z, hz⟩ := hsurj u
  rw [← hz, hh] at hu
  simpa using congrArg Prod.snd hu

/-- Every embedded circle on a continuous injective image of the round sphere separates it. -/
theorem separatedByCircles_image {f : ℂ × ℝ → ℂ × ℝ} (hf : ContinuousOn f roundSphere)
    (hinj : InjOn f roundSphere) : SeparatedByCircles (f '' roundSphere) := by
  intro γ hγ hγi hsub hpre
  have : CompactSpace roundSphere := isCompact_iff_compactSpace.1 isCompact_roundSphere
  have hF : Topology.IsClosedEmbedding fun p : roundSphere => f p :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding
      fun p p' e => Subtype.ext (hinj p.2 p'.2 e)
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  choose a ha hfa using fun z : Circle => hsub (mem_image_of_mem γ (hcirc z))
  have hac : Continuous a := by
    have hγc : Continuous fun z : Circle => γ z := hγ.comp_continuous continuous_subtype_val hcirc
    have : Continuous fun z => (⟨a z, ha z⟩ : roundSphere) := hF.isEmbedding.continuous_iff.2 <| by
      simpa only [comp_def, hfa] using hγc
    exact continuous_subtype_val.comp this
  have hai : Injective a := fun z w e =>
    Subtype.ext (hγi (hcirc z) (hcirc w) (by rw [← hfa, ← hfa, e]))
  have hrange : ∀ p ∈ roundSphere, f p ∈ γ '' sphere 0 1 ↔ p ∈ range a := fun p hp =>
    ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, hinj (ha _) hp ((hfa _).trans e)⟩,
      fun ⟨z, e⟩ => ⟨z, hcirc z, e ▸ (hfa z).symm⟩⟩
  obtain ⟨q, hq, hqa⟩ := exists_not_mem_range_circle hac hai
  obtain ⟨T, hT, hTq⟩ := exists_turn_to_south (show sqNorm q = 1 from hq)
  -- the circle in the plane and its inner disc
  have hne : ∀ p : ℂ × ℝ, p ≠ q → T p ≠ south := fun p h e => h (T.injective (e.trans hTq.symm))
  set π : ℂ × ℝ → ℂ := fun p => (southInversion (T p)).1
  set ψ : ℂ → ℂ × ℝ := fun z => T.symm (southInversion (z, 0))
  have hψπ : ∀ p ∈ roundSphere, p ≠ q → ψ (π p) = p := fun p hp h => by
    simp only [π, ψ, southInversion_projection (hne p h) ((hT p).trans hp), T.symm_apply_apply]
  have hπψ : ∀ z, π (ψ z) = z := fun z => by
    simp [π, ψ, southInversion_southInversion]
  have hψS : ∀ z, ψ z ∈ roundSphere ∧ ψ z ≠ q := fun z => by
    refine ⟨?_, fun e => southInversion_ne_south (horizontal_ne_south z) ?_⟩
    · show sqNorm (T.symm (southInversion (z, 0))) = 1
      rw [← hT, T.apply_symm_apply, sqNorm_southInversion_horizontal]
    · rw [← hTq, ← e, T.apply_symm_apply]
  have hψc : Continuous ψ := T.symm.continuous.comp (continuous_iff_continuousAt.2 fun z =>
    (contDiffAt_southInversion (horizontal_ne_south z)).continuousAt.comp
      (f := fun z => ((z, 0) : ℂ × ℝ)) (by fun_prop))
  have hπc : ∀ p, p ≠ q → ContinuousAt π p := fun p h => continuous_fst.continuousAt.comp
    ((contDiffAt_southInversion (hne p h)).continuousAt.comp T.continuous.continuousAt)
  have haq : ∀ z, a z ≠ q := fun z e => hqa ⟨z, e⟩
  have hcc : Continuous fun z => π (a z) := continuous_iff_continuousAt.2 fun z =>
    (hπc _ (haq z)).comp hac.continuousAt
  have hci : Injective fun z => π (a z) := fun z w e => hai (by
    rw [← hψπ _ (ha z) (haq z), ← hψπ _ (ha w) (haq w)]
    exact congrArg ψ e)
  obtain ⟨F, -, -, -, hΩo, hΩb, -, hfr⟩ := exists_jordan_disc hcc hci
  set Ω : Set ℂ := F '' ball 0 1
  -- the image of the inner disc is cut out by an open set
  set W : Set (ℂ × ℝ) := {q}ᶜ ∩ π ⁻¹' Ω
  have hW : IsOpen W := ContinuousOn.isOpen_inter_preimage
    (continuousOn_of_forall_continuousAt fun p hp => hπc p hp) isOpen_compl_singleton hΩo
  set U : Set (ℂ × ℝ) := (f '' (roundSphere \ W))ᶜ
  have hU : IsOpen U := ((isCompact_roundSphere.diff hW).image_of_continuousOn
    (hf.mono sdiff_subset)).isClosed.isOpen_compl
  set A : Set (ℂ × ℝ) := f '' (ψ '' closure Ω)
  have hA : IsClosed A := ((hΩb.isCompact_closure.image hψc).image_of_continuousOn
    (hf.mono fun p ⟨z, _, e⟩ => e ▸ (hψS z).1)).isClosed
  have hUA : ∀ p ∈ roundSphere, f p ∈ U → f p ∈ A := fun p hp hpU => by
    have hpW : p ∈ W := by_contra fun h => hpU ⟨p, ⟨hp, h⟩, rfl⟩
    exact ⟨p, ⟨π p, subset_closure hpW.2, hψπ p hp hpW.1⟩, rfl⟩
  have hfrc : ∀ z ∈ Ω, z ∉ range fun w => π (a w) := fun z hz hz' => by
    rw [← hfr, hΩo.frontier_eq] at hz'
    exact hz'.2 hz
  obtain ⟨z₀, hz₀⟩ : Ω.Nonempty := ⟨F 0, 0, mem_ball_self one_pos, rfl⟩
  obtain ⟨x, ⟨⟨p, hp, rfl⟩, -⟩, hxU, hxA⟩ := hpre U Aᶜ hU hA.isOpen_compl (by
    rintro _ ⟨⟨p, hp, rfl⟩, hpγ⟩
    refine (em (f p ∈ A)).imp (fun hpA => ?_) id
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hpA
    obtain rfl := hinj (hψS z).1 hp e
    rintro ⟨p', ⟨hp', hW'⟩, e'⟩
    obtain rfl := hinj hp' hp e'
    refine hW' ⟨(hψS z).2, ?_⟩
    rw [mem_preimage, hπψ]
    by_contra hzΩ
    obtain ⟨w, hw⟩ : z ∈ range fun w => π (a w) := hfr ▸ ⟨hz, fun h => hzΩ (interior_subset h)⟩
    refine hpγ ((hrange _ hp).2 ⟨w, ?_⟩)
    rw [← hw, hψπ _ (ha w) (haq w)])
    ⟨f (ψ z₀), ⟨mem_image_of_mem f (hψS z₀).1, fun h => by
        obtain ⟨w, hw⟩ := (hrange _ (hψS z₀).1).1 h
        exact hfrc z₀ hz₀ ⟨w, (congrArg π hw).trans (hπψ z₀)⟩⟩, fun ⟨p, ⟨hp, hpW⟩, e⟩ => hpW (by
        rw [hinj hp (hψS z₀).1 e]
        exact ⟨(hψS z₀).2, by rwa [mem_preimage, hπψ]⟩)⟩
    ⟨f q, ⟨mem_image_of_mem f hq, fun h => hqa ((hrange q hq).1 h)⟩,
      fun ⟨_, ⟨z, _, rfl⟩, e⟩ => (hψS z).2 (hinj (hψS z).1 hq e)⟩
  exact hxA (hUA p hp hxU)

end Canon.Alexander

end
