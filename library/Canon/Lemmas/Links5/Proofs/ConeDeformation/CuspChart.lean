import Canon.Lemmas.Links5.Proofs.ConeDeformation.TubeSection

/-!
# Charts of an end developed onto a horoball

A chart of a cusp of a structure is a map of a horoball to hyperbolic space that the developing map
inverts and that is equivariant for the group of the end, which acts on the horoball by
translations.

## Main definitions

* `IsCuspChart`: charts of a cusp.

## Main results

* `IsCuspChart.isCuspEnd`: a chart whose deep parts are neighbourhoods of the cusp gives a cusp of
  the structure.
-/

noncomputable section

open Hyperbolic Set Topology Filter
open scoped MatrixGroups

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SL(2, ℂ)} {u v : ℂ} {d : ℝ}
  {ψ : UpperHalfSpace → UpperHalfSpace} {g₀ : SL(2, ℂ)} {a b : ℂ}

/-- The map `ψ` of the points higher than `d` is a chart of an end of the structure `P`: in the
frame `g` it is inverted by the developing map, and the translations by `u` and `v` are the action
of `m` and `l`. -/
structure IsCuspChart (P : DevelopingPair S.homeomorph) (m l : S.Γ) (g : SL(2, ℂ)) (u v : ℂ)
    (d : ℝ) (ψ : UpperHalfSpace → UpperHalfSpace) : Prop where
  pos : 0 < d
  continuousOn : ContinuousOn ψ {p | d < p.t}
  dev_apply : ∀ p, d < p.t → P.dev (ψ p) = g • p
  left : ∀ p, d < p.t → ψ (UpperHalfSpace.shift u p) = (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)
  right : ∀ p, d < p.t → ψ (UpperHalfSpace.shift v p) = (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)

/-- The points above a height form an open set. -/
theorem isOpen_setOf_lt_t (d : ℝ) : IsOpen {p : UpperHalfSpace | d < p.t} :=
  isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords)

/-- There are points above every height. -/
theorem nonempty_setOf_lt_t (d : ℝ) : {p : UpperHalfSpace | d < p.t}.Nonempty :=
  ⟨UpperHalfSpace.mk 0 (max d 0 + 1) (by positivity), by
    show d < max d 0 + 1
    linarith [le_max_left d 0]⟩

/-- If translation of the coordinates by `w` is the action of `γ`, then the holonomy of `γ` is the
translation by `w`. -/
theorem hol_apply_of_forall_shift {γ : S.Γ} {w : ℂ}
    (hdev : ∀ p, d < p.t → P.dev (ψ p) = g • p)
    (hγ : ∀ p, d < p.t →
      ψ (UpperHalfSpace.shift w p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p))
    (p : UpperHalfSpace) : P.hol γ (g • p) = g • UpperHalfSpace.shift w p := by
  have e := UpperHalfSpace.isometryEquiv_eq_of_eqOn
    ((moebius g).toHomeomorph.isOpenMap _ (isOpen_setOf_lt_t d)) ((nonempty_setOf_lt_t d).image _)
    (g := P.hol γ) (h := moebius g * translation w * (moebius g)⁻¹) (by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : P.dev (ψ (UpperHalfSpace.shift w p)) = P.hol γ (P.dev (ψ p)) := by
        rw [hγ p hp]
        exact P.dev_apply γ (ψ p)
      rw [hdev p hp, hdev (UpperHalfSpace.shift w p) hp] at h1
      refine h1.symm.trans ?_
      show _ = g • translation w ((moebius g)⁻¹ (moebius g p))
      rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
      rfl)
  rw [e]
  show g • translation w ((moebius g)⁻¹ (moebius g p)) = _
  rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
  rfl

/-- Covering transformations whose holonomies are translations in the frame `g` keep the height of
the developed point. -/
theorem height_dev_zpow_mul_zpow (hm : ∀ p, P.hol m (g • p) = g • UpperHalfSpace.shift u p)
    (hl : ∀ p, P.hol l (g • p) = g • UpperHalfSpace.shift v p) (i j : ℤ) (p : UpperHalfSpace) :
    height g (P.dev (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) =
      height g (P.dev p) := by
  have h1 : P.dev (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
      P.hol (m ^ i * l ^ j) (P.dev p) := P.dev_apply _ p
  have h2 := Hyperbolic.zpow_mul_zpow_apply_smul hm hl i j (g⁻¹ • P.dev p)
  rw [smul_inv_smul] at h2
  rw [h1, map_mul, map_zpow, map_zpow, h2, height_smul]
  rfl

/-- If translation of the coordinates by `w` is the action of `γ`, then `γ` keeps the image. -/
theorem image_of_forall_shift {γ : S.Γ} {w : ℂ}
    (hγ : ∀ p, d < p.t →
      ψ (UpperHalfSpace.shift w p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) :
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' (ψ '' {p | d < p.t}) = ψ '' {p | d < p.t} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨UpperHalfSpace.shift w p, hp, hγ p hp⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : d < (UpperHalfSpace.shift (-w) p).t := hp
    refine ⟨_, ⟨UpperHalfSpace.shift (-w) p, hp', rfl⟩, ?_⟩
    rw [← hγ _ hp']
    exact congrArg ψ (UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl)

namespace IsCuspChart

variable (h : IsCuspChart P m l g u v d ψ)

include h

/-- A chart of a smaller horoball. -/
theorem mono {d' : ℝ} (hd : d ≤ d') : IsCuspChart P m l g u v d' ψ where
  pos := h.pos.trans_le hd
  continuousOn := h.continuousOn.mono fun _ hp => hd.trans_lt hp
  dev_apply p hp := h.dev_apply p (hd.trans_lt hp)
  left p hp := h.left p (hd.trans_lt hp)
  right p hp := h.right p (hd.trans_lt hp)

/-- The holonomy of the first generator. -/
theorem hol_left (p : UpperHalfSpace) : P.hol m (g • p) = g • UpperHalfSpace.shift u p :=
  hol_apply_of_forall_shift h.dev_apply h.left p

/-- The holonomy of the second generator. -/
theorem hol_right (p : UpperHalfSpace) : P.hol l (g • p) = g • UpperHalfSpace.shift v p :=
  hol_apply_of_forall_shift h.dev_apply h.right p

/-- The image of a chart is developed onto a horoball. -/
theorem image_dev : P.dev '' (ψ '' {p | d < p.t}) = {p | d < height g p} := by
  rw [← image_smul_setOf_lt, image_image]
  exact image_congr h.dev_apply

/-- The developing map is injective on the image of a chart. -/
theorem injOn_dev : InjOn P.dev (ψ '' {p | d < p.t}) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
  rw [h.dev_apply p hp, h.dev_apply q hq] at hpq
  rw [smul_left_cancel g hpq]

/-- A chart is equivariant for the group of the end. -/
theorem zpow_mul_zpow {p : UpperHalfSpace} (hp : d < p.t) (i j : ℤ) :
    ψ (UpperHalfSpace.shift (i * u + j * v) p) =
      ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) := by
  have hl := apply_add_intCast_mul (f := fun w => ψ (UpperHalfSpace.mk w p.t p.t_pos))
    (fun w => h.right (UpperHalfSpace.mk w p.t p.t_pos) hp) j p.z
  have hm := apply_add_intCast_mul (f := fun w => ψ (UpperHalfSpace.mk w p.t p.t_pos))
    (fun w => h.left (UpperHalfSpace.mk w p.t p.t_pos) hp) i (p.z + j * v)
  have e : UpperHalfSpace.shift (i * u + j * v) p =
      UpperHalfSpace.mk (p.z + j * v + i * u) p.t p.t_pos :=
    UpperHalfSpace.ext (by
      show p.z + (i * u + j * v) = p.z + j * v + i * u
      ring) rfl
  rw [e]
  refine hm.trans ?_
  simp only [hl]
  rfl

/-- The image of a chart is open. -/
theorem isOpen_image : IsOpen (ψ '' {p | d < p.t}) := by
  have hc : Continuous ({p | d < p.t}.domRestrict ψ) :=
    continuousOn_iff_continuous_domRestrict.1 h.continuousOn
  have e : P.dev ∘ {p | d < p.t}.domRestrict ψ = moebius g ∘ Subtype.val :=
    funext fun x => h.dev_apply x.1 x.2
  have hcomp : IsLocalHomeomorph (P.dev ∘ {p | d < p.t}.domRestrict ψ) := by
    rw [e]
    exact (moebius g).toHomeomorph.isLocalHomeomorph.comp
      (isOpen_setOf_lt_t d).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [← range_domRestrict]
  exact (hcomp.of_comp (isLocalHomeomorph_dev P) hc).isOpenMap.isOpen_range

/-- **A chart whose deep parts are neighbourhoods of the cusp gives a cusp of the structure.** -/
theorem isCuspEnd (hc : IsCuspFrame S m l g₀ a b)
    (hH : ∀ t ≥ d, ∃ T, {p | T < height g₀ p} ⊆ ψ '' {p | t < p.t}) : P.IsCuspEnd m l := by
  obtain ⟨C, hC⟩ := hc.exists_bound (f := fun p => height g (P.dev p)) (d := 1) one_pos
    ((continuous_height g).comp P.continuous_dev).continuousOn
    (height_dev_zpow_mul_zpow h.hol_left h.hol_right)
  have h' := h.mono (le_max_left d C)
  obtain ⟨T, hT⟩ := hH (max d C) (le_max_left _ _)
  have hlow : ψ '' {p | max d C < p.t} ⊆ {p | 1 < height g₀ p} := by
    have hp : g₀ • UpperHalfSpace.mk 0 (max T 1 + 1) (by positivity) ∈
        {p | max T 1 < height g₀ p} := by
      show _ < height g₀ _
      rw [height_smul]
      exact lt_add_one _
    refine subset_of_disjoint_horosphere (IsPreconnected.image ?_ _ h'.continuousOn) ?_
      (hT (setOf_lt_height_subset g₀ (le_max_left _ _) hp))
      (setOf_lt_height_subset g₀ (le_max_right _ _) hp)
    · simpa using isPreconnected_image_smul_setOf_lt_t 1 h'.pos.le
    · rintro _ ⟨p, hp, rfl⟩ hp1
      have h1 := hC (ψ p) ⟨hp1.ge, hp1.le⟩
      beta_reduce at h1
      rw [h'.dev_apply p hp, height_smul] at h1
      exact ((le_max_right _ _).trans_lt hp).not_ge h1
  have hT' : 0 < max T 1 := by positivity
  refine ⟨g₀, g₀ * dilationMatrix _ hT', g * dilationMatrix _ h'.pos, ψ '' {p | max d C < p.t}, ?_,
    ?_, ?_, ?_, h'.injOn_dev, ?_⟩
  · rw [horoball_eq_setOf_lt]
    exact (setOf_lt_height_subset g₀ (le_max_left _ _)).trans hT
  · rwa [horoball_eq_setOf_one_lt]
  · exact image_of_forall_shift h'.left
  · exact image_of_forall_shift h'.right
  · rw [h'.image_dev, horoball_eq_setOf_lt]

end IsCuspChart

end Links5.ConeDeformation

end
