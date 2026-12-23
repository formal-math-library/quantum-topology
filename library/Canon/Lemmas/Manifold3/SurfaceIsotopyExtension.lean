/-
Isotopies of a Heegaard surface extended to the space.
-/
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.NormalSurfaces.SeifertBase.PointMoves
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Bicollar

/-!
# Isotopies of a Heegaard surface extended to the space

An isotopy of a surface to the identity is run on the surfaces parallel to it, less and less far as
they move away from it. So a homeomorphism of the surface of a Heegaard splitting which is isotopic
to the identity extends to one of the space which keeps both pieces, and attaching circles moved by
it stay attaching circles.

## Main results

* `Manifold3.exists_homeomorph_of_collar`;
* `Manifold3.IsHeegaardSplitting.exists_homeomorph_of_isotopy`;
* `Manifold3.IsAttachingCircles.map_isotopy`.
-/

open Set Topology Function

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The end at `0` of an isotopy of a surface with a collar on both sides extends to a homeomorphism
of the space that keeps the parallel surfaces and moves them below a given height only. -/
theorem exists_homeomorph_of_collar {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {u : S × ℝ → M} (hu : IsOpenEmbedding u) {Ψ : unitInterval × S → S} (hΨ : Continuous Ψ)
    (hbij : ∀ t, Bijective fun y => Ψ (t, y)) (h1 : ∀ y, Ψ (1, y) = y) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : M ≃ₜ M, (∀ y t, ∃ y', e (u (y, t)) = u (y', t)) ∧
      (∀ y, e (u (y, 0)) = u (Ψ (0, y), 0)) ∧ ∀ x, (∀ y t, |t| < ε → u (y, t) ≠ x) → e x = x := by
  let Φ₀ : unitInterval × S ≃ unitInterval × S :=
    Equiv.ofBijective (fun p => (p.1, Ψ p))
      ⟨fun p q hpq => by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
        obtain ⟨s, y⟩ := p
        obtain ⟨s', y'⟩ := q
        obtain rfl : s = s' := h₁
        exact Prod.ext rfl ((hbij s).1 h₂),
      fun p => by
        obtain ⟨y, hy⟩ := (hbij p.1).2 p.2
        exact ⟨(p.1, y), Prod.ext rfl hy⟩⟩
  let Φ := Continuous.homeoOfEquivCompactToT2 (f := Φ₀) (continuous_fst.prodMk hΨ)
  let τ : ℝ → unitInterval := fun t => Set.projIcc 0 1 zero_le_one (|t| / ε)
  have hτ : Continuous τ := continuous_projIcc.comp (continuous_abs.div_const ε)
  have hinv : ∀ s y, (Φ.symm (s, y)).1 = s := fun s y =>
    (congrArg Prod.fst (Φ.apply_symm_apply (s, y)) :)
  let Θ : S × ℝ ≃ₜ S × ℝ :=
    { toFun := fun q => (Ψ (τ q.2, q.1), q.2)
      invFun := fun q => ((Φ.symm (τ q.2, q.1)).2, q.2)
      left_inv := fun q => Prod.ext (congrArg Prod.snd (Φ.symm_apply_apply (τ q.2, q.1))) rfl
      right_inv := fun q => by
        refine Prod.ext ?_ rfl
        show Ψ (τ q.2, (Φ.symm (τ q.2, q.1)).2) = q.1
        rw [show (τ q.2, (Φ.symm (τ q.2, q.1)).2) = Φ.symm (τ q.2, q.1) from
          Prod.ext (hinv _ _).symm rfl]
        exact congrArg Prod.snd (Φ.apply_symm_apply (τ q.2, q.1))
      continuous_toFun := (hΨ.comp ((hτ.comp continuous_snd).prodMk continuous_fst)).prodMk
        continuous_snd
      continuous_invFun := (continuous_snd.comp (Φ.symm.continuous.comp
        ((hτ.comp continuous_snd).prodMk continuous_fst))).prodMk continuous_snd }
  have hΘ : ∀ q : S × ℝ, ε ≤ |q.2| → Θ q = q := fun q hq => by
    refine Prod.ext ?_ rfl
    show Ψ (τ q.2, q.1) = q.1
    rw [show τ q.2 = 1 from Set.projIcc_of_right_le zero_le_one ((one_le_div hε).2 hq), h1]
  let κ : S × ℝ ≃ₜ range u := hu.isEmbedding.toHomeomorph
  obtain ⟨e, he, hid⟩ := NormalSurfaces.SeifertBase.exists_homeomorph_extend hu.isOpen_range
    (K := κ '' (univ ×ˢ Icc (-ε) ε)) ((isCompact_univ.prod isCompact_Icc).image κ.continuous)
    (κ.symm.trans (Θ.trans κ)) fun y hy => by
      obtain ⟨q, rfl⟩ := κ.surjective y
      show κ (Θ (κ.symm (κ q))) = κ q
      rw [κ.symm_apply_apply, hΘ q (not_lt.1 fun hle => hy (mem_image_of_mem κ ⟨mem_univ _,
        abs_le.1 hle.le⟩))]
  have heu : ∀ q, e (u q) = u (Θ q) := fun q => by
    rw [show e (u q) = e (κ q : M) from rfl, he (κ q)]
    show (κ (Θ (κ.symm (κ q))) : M) = _
    rw [κ.symm_apply_apply]
    rfl
  refine ⟨e, fun y t => ⟨_, heu (y, t)⟩, fun y => (heu (y, 0)).trans ?_, fun x hx => ?_⟩
  · show u (Ψ (τ 0, y), 0) = _
    rw [show τ 0 = 0 from Set.projIcc_of_le_left zero_le_one (by simp)]
  · by_cases hxu : x ∈ range u
    · obtain ⟨q, rfl⟩ := hxu
      rw [heu, hΘ q (not_lt.1 fun h => hx q.1 q.2 h rfl)]
    · exact hid hxu

variable {g : ℕ} {H₁ H₂ : Set M} {Ψ : unitInterval × ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}

/-- The end at `0` of an isotopy of the surface to the identity extends to a homeomorphism of the
space that keeps both pieces. -/
theorem IsHeegaardSplitting.exists_homeomorph_of_isotopy (h : IsHeegaardSplitting g H₁ H₂)
    (hΨ : Continuous Ψ) (hbij : ∀ t, Bijective fun y => Ψ (t, y)) (h1 : ∀ y, Ψ (1, y) = y) :
    ∃ e : M ≃ₜ M, e '' H₁ = H₁ ∧ e '' H₂ = H₂ ∧ ∀ y : ↥(H₁ ∩ H₂), e y = Ψ (0, y) := by
  have := h.compactSpace
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (h.isClosed_fst.inter h.isClosed_snd).isCompact
  obtain ⟨u, hu, hu0, hu₁, hu₂⟩ := StableMappingClass.BirmanCraggs.exists_bicollar h
  obtain ⟨e, heu, he0, hid⟩ := exists_homeomorph_of_collar hu hΨ hbij h1 one_pos
  have himage : ∀ H : Set M, (∀ y y' t, u (y, t) ∈ H ↔ u (y', t) ∈ H) → e '' H = H := fun H hH => by
    have hmem : ∀ x, e x ∈ H ↔ x ∈ H := fun x => by
      by_cases hx : x ∈ range u
      · obtain ⟨⟨y, t⟩, rfl⟩ := hx
        obtain ⟨y', hy'⟩ := heu y t
        rw [hy']
        exact hH y' y t
      · rw [hid x fun y t _ h => hx ⟨_, h⟩]
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ (hmem y).2 hy,
      fun hx => ⟨e.symm x, (hmem _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply x⟩⟩
  refine ⟨e, himage H₁ fun y y' t => (hu₁ _ _).trans (hu₁ _ _).symm,
    himage H₂ fun y y' t => (hu₂ _ _).trans (hu₂ _ _).symm, fun y => ?_⟩
  rw [← hu0 y, he0, hu0]

/-- Attaching circles moved by the end at `0` of an isotopy of the surface to the identity are
attaching circles. -/
theorem IsAttachingCircles.map_isotopy {γ γ' : Fin g → Circle → M}
    (hγ : IsAttachingCircles H₁ H₂ γ) (h : IsHeegaardSplitting g H₁ H₂) (hΨ : Continuous Ψ)
    (hbij : ∀ t, Bijective fun y => Ψ (t, y)) (h1 : ∀ y, Ψ (1, y) = y)
    (hγ' : ∀ i u (y : ↥(H₁ ∩ H₂)), γ i u = y → γ' i u = Ψ (0, y)) :
    IsAttachingCircles H₁ H₂ γ' := by
  obtain ⟨e, h₁, h₂, he⟩ := h.exists_homeomorph_of_isotopy hΨ hbij h1
  have := hγ.image e
  rw [h₁, h₂] at this
  convert this using 1
  funext i u
  exact (hγ' i u ⟨γ i u, hγ.2.1 i (mem_range_self u)⟩ rfl).trans (he _).symm

end Manifold3
