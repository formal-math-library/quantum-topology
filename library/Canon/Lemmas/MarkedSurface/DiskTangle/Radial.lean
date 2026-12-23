/-
Radial parametrisations of a disc with a star of arcs.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.StarSchoenflies

/-!
# Radial parametrisation of a disc with a star

Let `B` be a closed disc of a Hausdorff space, with boundary circle `C`, and let finitely many
arcs run in `B` from a point `p` of the interior of `B` to points of `C`, each meeting `C` only
in its end point and any two meeting only in `p`.  Then `B` has a parametrisation by the closed
unit disc, with `p` as the image of the centre, in which the arcs are radii.  The statement is
carried to the closed unit disc by a parametrisation of `B`, where it is the Schoenflies theorem
for a star, `MarkedSurface.exists_homeomorph_closedBall_radial`.

## Main results

* `MarkedSurface.IsDisk.exists_radial`: the radial parametrisation, in the form used for a
  diagram `K₀` that meets the disc in the star.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **Radial parametrisation.**  A disc `B` with a point `p` in its interior that `K₀` meets in
finitely many arcs from `p` to the boundary circle `C`, each meeting `C` only in its end point
and disjoint except at `p`, has a parametrisation by the closed unit disc, centred at `p`, in
which `K₀` is a star of radii. -/
theorem IsDisk.exists_radial {B C K₀ : Set S} {p : S} (hB : IsDisk B C) (hp : p ∈ B \ C)
    (n : ℕ) (ρ : Fin n → Set S) (y : Fin n → S) (hρ : ∀ i, Jordan.IsArc (ρ i) p (y i))
    (hρC : ∀ i, ρ i ∩ C = {y i}) (hρB : ∀ i, ρ i ⊆ B)
    (hdisj : ∀ i j, i ≠ j → ρ i ∩ ρ j = {p}) (hK₀B : K₀ ∩ B = ⋃ i, ρ i) :
    ∃ (f : closedBall (0 : ℂ) 1 → S) (dirs : Finset ℂ), IsEmbedding f ∧ Set.range f = B ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = C ∧ f ⟨0, mem_closedBall_self zero_le_one⟩ = p ∧
      (∀ u ∈ dirs, ‖u‖ = 1) ∧
      f ⁻¹' K₀ = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ MarkedSurface.star dirs} := by
  classical
  obtain ⟨f₀, hf₀, rfl, rfl⟩ := hB
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, h0⟩⟩
  -- the inverse of the parametrisation
  set ψ : S → ℂ := fun x => (Function.invFun f₀ x : closedBall (0 : ℂ) 1) with hψ
  have hψf : ∀ z : closedBall (0 : ℂ) 1, ψ (f₀ z) = z := fun z => by
    simp only [hψ, Function.leftInverse_invFun hf₀.injective z]
  have hψmem : ∀ x, ψ x ∈ closedBall (0 : ℂ) 1 := fun x => (Function.invFun f₀ x).2
  have hψc : ContinuousOn ψ (range f₀) := by
    have h1 : ContinuousOn (Function.invFun f₀) (range f₀) := by
      rw [hf₀.isInducing.continuousOn_iff]
      exact continuousOn_id.congr fun x hx => Function.invFun_eq hx
    exact continuous_subtype_val.comp_continuousOn h1
  have hψi : InjOn ψ (range f₀) := by
    rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ h
    rw [hψf, hψf] at h
    rw [Subtype.ext h]
  -- the star in the closed unit disc
  have hpball : ψ p ∈ ball (0 : ℂ) 1 := by
    obtain ⟨⟨z, rfl⟩, hpC⟩ := hp
    rw [hψf, mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hpC ⟨z, h, rfl⟩
  have harc : ∀ i, Jordan.IsArc (ψ '' ρ i) (ψ p) (ψ (y i)) := fun i =>
    (hρ i).image (hψc.mono (hρB i)) (hψi.mono (hρB i))
  have hsphere : ∀ i, ψ '' ρ i ∩ sphere 0 1 = {ψ (y i)} := by
    intro i
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      obtain ⟨z', rfl⟩ := hρB i hx
      rw [hψf] at hz
      have hxC : f₀ z' ∈ ρ i ∩ f₀ '' {z | ‖(z : ℂ)‖ = 1} :=
        ⟨hx, z', mem_sphere_zero_iff_norm.1 hz, rfl⟩
      rw [hρC i, mem_singleton_iff] at hxC
      rw [hxC]
      exact rfl
    · rintro rfl
      have hy : y i ∈ ρ i ∩ f₀ '' {z | ‖(z : ℂ)‖ = 1} := (hρC i).symm ▸ mem_singleton _
      obtain ⟨hyρ, z', hz', hzy⟩ := hy
      refine ⟨mem_image_of_mem ψ hyρ, ?_⟩
      rw [← hzy, hψf]
      exact mem_sphere_zero_iff_norm.2 hz'
  have hw : ∀ i, ‖ψ (y i)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1
    ((hsphere i).symm ▸ mem_singleton _ : ψ (y i) ∈ ψ '' ρ i ∩ sphere 0 1).2
  have hball : ∀ i, ψ '' ρ i ⊆ closedBall 0 1 := by
    rintro i _ ⟨x, -, rfl⟩
    exact hψmem x
  have hdisj' : ∀ i j, i ≠ j → ψ '' ρ i ∩ ψ '' ρ j = {ψ p} := by
    intro i j hij
    rw [← hψi.image_inter (hρB i) (hρB j), hdisj i j hij, image_singleton]
  obtain ⟨H, hHc, hHinj, hHimg, hHeq, hH0, hHa⟩ :=
    exists_homeomorph_closedBall_radial hpball harc hsphere hball hdisj'
  have hHmem : ∀ z : closedBall (0 : ℂ) 1, H z ∈ closedBall (0 : ℂ) 1 := fun z => by
    have h := mem_image_of_mem H z.2
    rwa [hHimg] at h
  -- the new parametrisation
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => f₀ ⟨H z, hHmem z⟩ :=
    hf₀.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hHc).subtype_mk _)
  have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 => f₀ ⟨H z, hHmem z⟩ := by
    intro z z' h
    exact Subtype.ext (hHinj z.2 z'.2 (congrArg Subtype.val (hf₀.injective h)))
  refine ⟨fun z => f₀ ⟨H z, hHmem z⟩, Finset.univ.image fun i => ψ (y i),
    (hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_, ?_, ?_, ?_⟩
  · -- the image is the disc
    refine Subset.antisymm (range_subset_iff.2 fun z => mem_range_self _) ?_
    rintro _ ⟨z, rfl⟩
    have hz : (z : ℂ) ∈ H '' closedBall 0 1 := hHimg.symm ▸ z.2
    obtain ⟨z', hz', hzz⟩ := hz
    exact ⟨⟨z', hz'⟩, congrArg f₀ (Subtype.ext hzz)⟩
  · -- the unit circle is mapped as before
    have key : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f₀ ⟨H z, hHmem z⟩ = f₀ z :=
      fun z hz => congrArg f₀ (Subtype.ext (hHeq (mem_sphere_zero_iff_norm.2 hz)))
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (key z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, key z hz⟩
  · -- the centre is mapped to `p`
    have h : (⟨H 0, hHmem ⟨0, h0⟩⟩ : closedBall (0 : ℂ) 1) = Function.invFun f₀ p :=
      Subtype.ext hH0
    show f₀ ⟨H 0, hHmem ⟨0, h0⟩⟩ = p
    rw [h]
    exact Function.invFun_eq hp.1
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact hw i
  · -- the preimage of `K₀` is the star of radii
    ext z
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hψH : ψ (f₀ ⟨H z, hHmem z⟩) = H z := hψf _
    have hstep : f₀ ⟨H z, hHmem z⟩ ∈ K₀ ↔ ∃ i, H z ∈ ψ '' ρ i := by
      have h1 : f₀ ⟨H z, hHmem z⟩ ∈ K₀ ↔ f₀ ⟨H z, hHmem z⟩ ∈ K₀ ∩ range f₀ :=
        ⟨fun h => ⟨h, mem_range_self _⟩, fun h => h.1⟩
      rw [h1, hK₀B, mem_iUnion]
      refine exists_congr fun i => ⟨fun h => ⟨_, h, hψH⟩, ?_⟩
      rintro ⟨x, hx, hxz⟩
      have hxe : x = f₀ ⟨H z, hHmem z⟩ :=
        hψi (hρB i hx) (mem_range_self _) (hxz.trans hψH.symm)
      exact hxe ▸ hx
    refine hstep.trans ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      rw [← hHa i] at hi
      obtain ⟨_, ⟨t, ht, rfl⟩, hzz⟩ := hi
      have hz' : (t : ℂ) * ψ (y i) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, hw i, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
        exact ht.2
      exact ⟨ψ (y i), Finset.mem_image_of_mem _ (Finset.mem_univ i), t, ht.1,
        (hHinj hz' z.2 hzz).symm⟩
    · rintro ⟨u, hu, t, ht, hzt⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      have ht1 : t ≤ 1 := by
        rwa [hzt, norm_mul, hw i, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hz1
      refine ⟨i, ?_⟩
      rw [← hHa i, hzt]
      exact mem_image_of_mem H ⟨t, ⟨ht, ht1⟩, rfl⟩

end MarkedSurface
