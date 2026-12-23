/-
Pushing some ends of a piece into their inner parts.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic

/-!
# Pushing ends inwards

The part of an end over a ray bounded below has closed image for each closed set in it.  A piece
is diffeomorphic to the open set left when closed outer parts of some ends are removed, by a map
which is the identity off these ends and moves each along its line.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.isClosed_image_torusEnd_of_le`
* `SeibergWitten.TorsionSide.TorusManifold.exists_endPush`
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

variable (E : TorusManifold)

/-- A closed set of an end bounded below in the coordinate of the line has closed image. -/
theorem isClosed_image_torusEnd_of_le (i : Fin E.numEnds) {S : Set (Torus × ℝ)} (hS : IsClosed S)
    {c : ℝ} (hc : ∀ p ∈ S, c ≤ p.2) : IsClosed (E.torusEnd i '' S) := by
  have h1 : IsClosed (E.torusEnd i '' (S ∩ univ ×ˢ Icc c 0)) :=
    (((isCompact_univ.prod isCompact_Icc).inter_left hS).image (E.torusEnd i).continuous).isClosed
  have h2 : IsClosed (E.torusEnd i '' ({p | 0 ≤ p.2} \ Sᶜ)) := by
    rw [image_sdiff (E.isOpenEmbedding_torusEnd i).injective]
    exact (E.isClosed_image_torusEnd i).sdiff
      ((E.isOpenEmbedding_torusEnd i).isOpenMap _ hS.isOpen_compl)
  have h3 : S = S ∩ univ ×ˢ Icc c 0 ∪ ({p | 0 ≤ p.2} \ Sᶜ) := by
    ext p
    refine ⟨fun hp => ?_, ?_⟩
    · rcases le_total 0 p.2 with h | h
      · exact Or.inr ⟨h, fun h' => h' hp⟩
      · exact Or.inl ⟨hp, mem_univ _, hc p hp, h⟩
    · rintro (⟨hp, -⟩ | ⟨-, hp⟩)
      · exact hp
      · exact not_not.1 hp
  rw [h3, image_union]
  exact h1.union h2

/-- **Pushing ends inwards**: the chosen ends are moved along their lines below the height `0`,
by the identity low down, and everything else is fixed. -/
theorem exists_endPush {k : ℕ} (slot : Fin k ↪ Fin E.numEnds) :
    ∃ (f : C(ℝ, ℝ)) (push : E.carrier → E.carrier),
      ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, f s < 0) ∧
        (∀ y ≤ f 0, ∃ s ≤ 0, f s = y) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ push ∧ Function.Injective push ∧
        (∀ x, E.orientation.PreservesAt E.orientation push x) ∧
        (∀ j p, push (E.torusEnd (slot j) p) = E.torusEnd (slot j) (p.1, f p.2)) ∧
        ∀ x, (∀ j, x ∉ range (E.torusEnd (slot j))) → push x = x := by
  classical
  obtain ⟨f, hf, hf', hfid, hflt⟩ := Real.exists_squash (show (-1 : ℝ) < 0 by norm_num)
  have hmono := strictMono_of_deriv_pos hf'
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hf.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact show Function.Bijective fun u : ℝ => u * deriv f t from
      ⟨fun u v h => mul_right_cancel₀ (hf' t).ne' h,
        fun v => ⟨v / deriv f t, div_mul_cancel₀ v (hf' t).ne'⟩⟩
  let move : Torus × ℝ → Torus × ℝ := fun p => (p.1, f p.2)
  have hmove : IsLocalDiffeomorph endModel endModel ∞ move :=
    (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph.prodMap hl
  let push : E.carrier → E.carrier := fun x =>
    if h : ∃ jp : Fin k × (Torus × ℝ), E.torusEnd (slot jp.1) jp.2 = x then
      E.torusEnd (slot h.choose.1) (move h.choose.2) else x
  have hidx : ∀ {i j : Fin k} {p q : Torus × ℝ},
      E.torusEnd (slot i) p = E.torusEnd (slot j) q → i = j ∧ p = q := by
    intro i j p q h
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (E.disjoint_torusEnd fun e => hne (slot.injective e)) ⟨p, rfl⟩
        ⟨q, h.symm⟩
    exact ⟨rfl, (E.isOpenEmbedding_torusEnd _).injective h⟩
  have happly : ∀ j p, push (E.torusEnd (slot j) p) = E.torusEnd (slot j) (p.1, f p.2) := by
    intro j p
    have h : ∃ jp : Fin k × (Torus × ℝ),
        E.torusEnd (slot jp.1) jp.2 = E.torusEnd (slot j) p := ⟨(j, p), rfl⟩
    simp only [push, dif_pos h]
    obtain ⟨h1, h2⟩ := hidx h.choose_spec
    rw [h1, h2]
  have hoff : ∀ x, (∀ j, x ∉ range (E.torusEnd (slot j))) → push x = x := fun x hx => by
    simp only [push]
    rw [dif_neg]
    rintro ⟨⟨j, p⟩, h⟩
    exact hx j ⟨p, h⟩
  set W : Set E.carrier := (⋃ j, E.torusEnd (slot j) '' {p | -1 ≤ p.2})ᶜ with hW
  have hWo : IsOpen W := (isClosed_iUnion_of_finite fun j => E.isClosed_image_torusEnd_of_le _
    (isClosed_le continuous_const continuous_snd) fun _ hp => hp).isOpen_compl
  have hWid : ∀ x ∈ W, push x = x := fun x hx => by
    by_cases h : ∃ j, x ∈ range (E.torusEnd (slot j))
    · obtain ⟨j, p, rfl⟩ := h
      rw [happly, hfid p.2 (not_le.1 fun hp => hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)).le]
    · exact hoff x fun j hj => h ⟨j, hj⟩
  have hWev : ∀ x ∈ W, (id : E.carrier → E.carrier) =ᶠ[𝓝 x] push := fun x hx => by
    filter_upwards [hWo.mem_nhds hx] with y hy using (hWid y hy).symm
  have hcase : ∀ x : E.carrier, x ∈ W ∨ ∃ j p, E.torusEnd (slot j) p = x := fun x => by
    by_cases hx : x ∈ W
    · exact Or.inl hx
    · obtain ⟨j, p, -, hp⟩ := mem_iUnion.1 (not_not.1 hx)
      exact Or.inr ⟨j, p, hp⟩
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ push := fun x => by
    rcases hcase x with hx | ⟨j, p, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) E.carrier ∞).isLocalDiffeomorph x) (hWev x hx)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (E.isLocalDiffeomorph_torusEnd _ p) ?_
      rw [show push ∘ E.torusEnd (slot j) = E.torusEnd (slot j) ∘ move from funext (happly j)]
      exact IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier (hmove p)
        (E.isLocalDiffeomorph_torusEnd _ _)
  have hinj : Function.Injective push := fun x y h => by
    by_cases hx : ∃ j p, E.torusEnd (slot j) p = x <;> by_cases hy : ∃ j p, E.torusEnd (slot j) p = y
    · obtain ⟨i, p, rfl⟩ := hx
      obtain ⟨j, q, rfl⟩ := hy
      rw [happly, happly] at h
      obtain ⟨rfl, h'⟩ := hidx h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      exact congrArg _ (Prod.ext h1 (hmono.injective h2))
    · obtain ⟨i, p, rfl⟩ := hx
      rw [happly, hoff y fun j ⟨q, hq⟩ => hy ⟨j, q, hq⟩] at h
      exact absurd ⟨i, _, h⟩ hy
    · obtain ⟨j, q, rfl⟩ := hy
      rw [happly, hoff x fun i ⟨p, hp⟩ => hx ⟨i, p, hp⟩] at h
      exact absurd ⟨j, _, h.symm⟩ hx
    · rwa [hoff x fun i ⟨p, hp⟩ => hx ⟨i, p, hp⟩, hoff y fun j ⟨q, hq⟩ => hy ⟨j, q, hq⟩] at h
  have hor : ∀ x, E.orientation.PreservesAt E.orientation push x := fun x => by
    have hid : ∀ y ∈ W, E.orientation.PreservesAt E.orientation push y := fun y hy =>
      (Manifold.Orientation.preservesAt_id E.orientation y).congr_of_eventuallyEq (hWev y hy)
    rcases hcase x with hx | ⟨j, p, rfl⟩
    · exact hid x hx
    have hc : IsPreconnected (range (E.torusEnd (slot j))) :=
      isPreconnected_range (E.torusEnd (slot j)).continuous
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg E.orientation E.orientation
      (n := ∞) (by simp) hc fun y _ => hlocal y with h | h
    · exact h _ (mem_range_self p)
    · have hmem : E.torusEnd (slot j) (p.1, -2) ∈ W := fun hm => by
        obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hm
        obtain ⟨rfl, rfl⟩ := hidx he
        exact absurd (show (-1 : ℝ) ≤ -2 from hq) (by norm_num)
      exact absurd (h _ (mem_range_self _)) (hid _ hmem).not_neg
  refine ⟨⟨f, hf.continuous⟩, push, hf, hf', hflt, fun y hy => ?_, hlocal, hinj, hor, happly, hoff⟩
  change y ≤ f 0 at hy
  have hlo : min y (-1) ≤ 0 := (min_le_right _ _).trans (by norm_num)
  have hb : f (min y (-1)) ≤ y := by
    rw [hfid _ (min_le_right _ _)]
    exact min_le_left _ _
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hlo hf.continuous.continuousOn ⟨hb, hy⟩
  exact ⟨s, hs.2, hs'⟩

end SeibergWitten.TorsionSide.TorusManifold

end
