/-
The collar action on framed links below a level of the collar.
-/
import Canon.Lemmas.Skein.MeridianOperator.CollarLevel

/-!
# The collar action at a high level

An end collar raised by `c ≥ 1` gives the same action of the skein algebra of the surface.  So on
the class of a framed link `L₂` of the manifold below the level `c` the class of `L₁` acts by the
union of `L₂` with the copy of `L₁` above that level, with nothing shrunk.

## Main results

* `Skein.IsCollarOfEnd.collarAction_raise`: the raised collar has the same action.
* `Skein.IsCollarOfEnd.exists_collarAction_mk_level`: the values on links below the level `c`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

omit [TopologicalSpace F] [TopologicalSpace M] in
/-- The shrinking along the raised collar fixes the points below the level `c`. -/
theorem Collar.shrink_raise_image (hinj : Injective e) {c : ℝ} {S : Set M}
    (hS : Disjoint (e '' {p | c ≤ p.2}) S) :
    Collar.shrink (fun p : F × ℝ => e (p.1, p.2 + c)) '' S = S := by
  have hinj' : Injective fun p : F × ℝ => e (p.1, p.2 + c) := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj hpq)
    exact Prod.ext h1 (add_right_cancel h2)
  have hfix : ∀ w ∈ S, Collar.shrink (fun p : F × ℝ => e (p.1, p.2 + c)) w = w := by
    intro w hw
    by_cases hr : w ∈ range fun p : F × ℝ => e (p.1, p.2 + c)
    · obtain ⟨p, rfl⟩ := hr
      have hp : p.2 ≤ 0 := by
        by_contra hp
        rw [not_le] at hp
        exact disjoint_left.1 hS ⟨(p.1, p.2 + c), show c ≤ p.2 + c by linarith, rfl⟩ hw
      rw [Collar.shrink, Collar.push_apply hinj', Collar.squeeze_of_nonpos hp]
    · exact Collar.push_of_notMem_range hr _
  exact (image_congr hfix).trans (image_id' S)

namespace IsCollarOfEnd

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space F] [T2Space M]

/-- The raised collar has the action of the collar. -/
theorem collarAction_raise (h : IsCollarOfEnd oF o e) {c : ℝ} (hc : 1 ≤ c)
    (h' : IsCollarOfEnd oF o (fun p : F × ℝ => e (p.1, p.2 + c))) :
    collarAction h' R A = collarAction h R A := by
  refine AlgHom.toLinearMap_injective (h.eq_collarAction R A fun L₁ L₂ L hL => ?_)
  have hsm := Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2
  have hsi := Collar.injective_shrink (e := e) h.2.1
  have hsp := Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2
  have hL' : ((L₂.map (Collar.shrink e) : FramedLink I' M) : Set M) =
      Collar.shrink e '' (L₂ : Set M) := FramedLink.coe_map hsm hsi hsp L₂
  have hmk : SkeinModule.mk o R A (L₂.map (Collar.shrink e)) = SkeinModule.mk o R A L₂ := by
    rw [← SkeinModule.map_mk hsm hsi hsp, Collar.map_shrink R A h.1 h.2.1 h.2.2.1 h.2.2.2]
    rfl
  have hoff : ∀ {S : Set ℝ}, (∀ s ∈ S, (1 : ℝ) ≤ s) →
      Disjoint (e '' {p | p.2 ∈ S}) ((L₂.map (Collar.shrink e) : FramedLink I' M) : Set M) :=
    fun hS => by
      rw [hL']
      exact Collar.disjoint_image_push h.2.1 Collar.squeeze_lt_one hS _
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h'.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h'.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h'.1.contMDiff h'.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h'.1 h'.2.1 h'.2.2.2) (Collar.injective_shrink h'.2.1)
    (Collar.preserves_shrink h'.1 h'.2.1 h'.2.2.1 h'.2.2.2)
    (Collar.disjoint_range_outer_shrink h'.2.1) L₁ (L₂.map (Collar.shrink e))
  show collarAction h' R A _ _ = _
  rw [← hmk, h'.collarAction_mk_mk R A hK]
  rw [Collar.shrink_raise_image h.2.1 (hoff (S := Ici c) fun s hs => hc.trans hs)] at hK
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (Collar.contDiff_lift_add c) Collar.contDiff_lift (Collar.deriv_lift_add_pos c)
    Collar.deriv_lift_pos (S := Ioi 1) (fun u t => ?_)
    (hoff fun s hs => (show (1 : ℝ) < s from hs).le) L₁ hK ?_
  · have := Collar.one_lt_lift t
    have hlt := Height.lt_mix (h₀ := fun t => Collar.lift t + c) (h₁ := Collar.lift)
      (show (1 : ℝ) < Collar.lift t + c by linarith) this u
    show (1 : ℝ) < _
    linarith
  · rw [hL, hL']
    rfl

/-- On a framed link `L₂` below the level `c ≥ 1` the class of `L₁` acts by the union of `L₂`
with the copy of `L₁` above that level. -/
theorem exists_collarAction_mk_level (h : IsCollarOfEnd oF o e) {c : ℝ} (hc : 1 ≤ c)
    (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) {L₂ : FramedLink I' M}
    (hL₂ : Disjoint (e '' {p | c ≤ p.2}) (L₂ : Set M)) :
    ∃ L : FramedLink I' M,
      (L : Set M) = (fun p : F × ℝ => e (p.1, Collar.lift p.2 + c)) '' (L₁ : Set (F × ℝ)) ∪
        (L₂ : Set M) ∧
      collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L₁)
        (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A L := by
  have h' := h.raise (zero_le_one.trans hc)
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h'.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h'.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h'.1.contMDiff h'.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h'.1 h'.2.1 h'.2.2.2) (Collar.injective_shrink h'.2.1)
    (Collar.preserves_shrink h'.1 h'.2.1 h'.2.2.1 h'.2.2.2)
    (Collar.disjoint_range_outer_shrink h'.2.1) L₁ L₂
  refine ⟨K, ?_, by rw [← h.collarAction_raise R A hc h', h'.collarAction_mk_mk R A hK]⟩
  rw [hK, Collar.shrink_raise_image h.2.1 hL₂]

end IsCollarOfEnd

end Skein
