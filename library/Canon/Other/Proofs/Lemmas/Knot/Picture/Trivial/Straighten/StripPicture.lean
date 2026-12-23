import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.FinalArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialStrips

/-!
# Descending arcs as iterated strips

Descending arcs over a disc move, resting at the rim, to a picture whose code comes from a
crossingless one by attaching strips with one crossing each. The strips depend on a table of legs
only, so two sets of arcs with the same table share them.

## Main results

* `Canon.LegTable.IsSimple.exists_stripPicture`.
-/

noncomputable section

open Set Real

namespace Canon

namespace VirtualTangleDiagram

variable {m : ℕ}

/-- A chain ends at every renumbering of its last code. -/
theorem IsStripChain.of_isIso {D D' D'' : VirtualTangleDiagram m}
    {Bs : List (VirtualTangleDiagram (m + m))} (h : IsStripChain D Bs D')
    (h' : D''.IsIso D') : IsStripChain D Bs D'' := by
  induction h with
  | nil h => exact .nil (h'.trans h)
  | cons h hD₁ _ ih => exact .cons h hD₁ (ih h')

end VirtualTangleDiagram

/-- Only the heights where two legs meet count. -/
theorem Link.IsLegPicture.of_below {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {n : ℕ} {T : LegTable n}
    {comp : Fin n → Fin L.numComponents} {τ : Fin n → ℝ → ℝ} {below : Fin n → Fin n → Bool}
    (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k l, k ≠ l → T.angle u k = T.angle u l →
      below k l = T.below k l) :
    L.IsLegPicture c α ρ₀ ρ₁ { T with below := below } comp τ :=
  { H with
    higher := fun k l hkl u hu he => by
      have := H.higher k l hkl u hu he
      rwa [← h u hu k l hkl he] at this }

namespace Link.DescendingArcs.IsShapeMotion

variable {L : Link} {c : ℝ × ℝ} {r r₁ : ℝ} {m : ℕ} {A : L.DescendingArcs c r m}
  {a b : Fin m → ℝ} {q : Fin m → ℝ → ℝ × ℝ} {F : CurveFamily}
  {e : Fin L.numComponents ≃ Fin F.numComponents}

/-- The ends at the rim stay where they were. -/
theorem outerEnds_finalArcs (h : A.IsShapeMotion r₁ a b q F e) {n : ℕ}
    (σ : Fin n ≃ Fin m × Bool) (ψ φ : Fin m × Bool → ℝ) :
    h.finalArcs.outerEnds σ ψ φ = A.outerEnds σ ψ φ := by
  funext i
  refine Prod.ext ?_ rfl
  show h.finalLink.curve (e (A.comp (σ ((A.legTable σ ψ φ).order 1 i)).1))
      (A.endParam (σ ((A.legTable σ ψ φ).order 1 i))) =
    L.curve (A.comp (σ ((A.legTable σ ψ φ).order 1 i)).1)
      (A.endParam (σ ((A.legTable σ ψ φ).order 1 i)))
  generalize σ ((A.legTable σ ψ φ).order 1 i) = k
  have hs : L.shadow (A.comp k.1) (A.endParam k) ∉ openRoundDisc c r₁ := fun hm => by
    have hm' : L.sqDist c (A.comp k.1) (A.endParam k) < r ^ 2 := h.openRoundDisc_subset hm
    rcases k with ⟨j, _ | _⟩
    exacts [hm'.ne (A.sqDist_lo j), hm'.ne (A.sqDist_hi j)]
  obtain ⟨hp, hz⟩ := h.final_eq hs
  ext x
  fin_cases x
  exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]

end Link.DescendingArcs.IsShapeMotion

namespace LegTable

open VirtualTangleDiagram

/-- **Descending arcs as iterated strips.** A simple table has a list of strips with one crossing
each such that all descending arcs whose ends get its slots, in their order round the rim, and
which lie below one another as it says move to a generic picture, with no point over the middle,
whose code comes by these strips from the crossingless code that pairs the two ends of each arc. -/
theorem IsSimple.exists_stripPicture {n : ℕ} {T : LegTable n} (hT : T.IsSimple) :
    ∃ Bs : List (VirtualTangleDiagram (n + n)), (∀ B ∈ Bs, B.IsBlockStrip) ∧
      ∀ {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : L.DescendingArcs c r m)
        {σ : Fin n ≃ Fin m × Bool} {α : ℝ} {ψ φ : Fin m × Bool → ℝ}, L.IsGeneric →
      T.inner = φ ∘ σ → T.outer = ψ ∘ σ → (T.out = fun k => (σ k).2) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k l, k ≠ l → T.angle u k = T.angle u l →
        T.below k l = (A.legTable σ ψ φ).below k l) →
      (∀ e, IsOffRay c α (L.shadow (A.comp e.1) (A.endParam e))) →
      (∀ e, ψ e ∈ Ioo α (α + 2 * π)) →
      (∀ e e', ψ e < ψ e' → rayAngle c α (L.shadow (A.comp e.1) (A.endParam e)) <
        rayAngle c α (L.shadow (A.comp e'.1) (A.endParam e'))) →
      (∀ e, φ e ∈ Ioo α (α + 2 * π)) → Link.DescendingArcs.IsUnlinked φ →
      ∃ (r₁ : ℝ) (a b : Fin m → ℝ) (q : Fin m → ℝ → ℝ × ℝ) (F : CurveFamily)
        (e : Fin L.numComponents ≃ Fin F.numComponents) (h : A.IsShapeMotion r₁ a b q F e),
        h.finalLink.IsGeneric ∧ (∀ i s, h.finalLink.shadow i s ≠ c) ∧
        ∃ (D₀ D : VirtualTangleDiagram n) (point : Fin D.numCrossings → ℝ × ℝ)
          (ends : Fin D.numCrossings → Fin 4 → PictureEnd)
          (circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
          IsStripChain D₀ Bs D ∧ D.IsPlanar ∧
          h.finalLink.IsTangleIn c r D point ends (A.outerEnds σ ψ φ) circle ∧
          D₀.IsPlanar ∧ D₀.numCrossings = 0 ∧ D₀.numFreeCircles = 0 ∧
          (∀ i, D₀.isInward i = !(σ (T.order 0 i)).2) ∧
          ∀ i i', σ (T.order 0 i) = ((σ (T.order 0 i')).1, false) →
            (σ (T.order 0 i')).2 = true → D₀.edge (Sum.inr i) = Sum.inr i' := by
  obtain ⟨Bs, hBs, hchain⟩ := hT.exists_isStripChain
  refine ⟨Bs, hBs, ?_⟩
  intro L c r m A σ α ψ φ hL hin hout hdir hbelow hray hψ hord hφm hlink
  obtain ⟨inner, outer, out, below⟩ := T
  dsimp only at hin hout hdir
  subst hin hout hdir
  have hψi : Function.Injective ψ :=
    Function.Injective.of_comp_right (f := ψ) hT.outer_injective σ.surjective
  have hφi : Function.Injective φ :=
    Function.Injective.of_comp_right (f := φ) hT.inner_injective σ.surjective
  obtain ⟨a, b, R, Θ, t, r₁, ρ₀, ρ₁, F, e, h, hρ, hS, hshadow⟩ :=
    A.exists_radialMotion hray hψ hord hφm hφi hlink
  have hsimple : (h.finalArcs.legTable σ ψ φ).IsSimple :=
    ⟨hT.inner_injective, hT.outer_injective, hT.unique⟩
  have hgen := h.isGeneric_final hL hS hshadow hsimple
  have hshadow' : ∀ j, ∀ s ∈ Icc (h.finalArcs.lo j) (h.finalArcs.hi j),
      h.finalLink.shadow (h.finalArcs.comp j) s = radialCurve c R Θ j s := fun j s hs =>
    (h.shadow_finalLink _ _).trans (hshadow j s hs)
  obtain ⟨τ, H, hτ⟩ := h.finalArcs.exists_isLegPicture hS hρ.le hψ hφm hshadow'
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρ₀ : 0 < ρ₀ := hS.inner_pos
  have hr₀ : Link.IsLegPicture.radiusAt ρ₀ ρ₁ 0 = ρ₀ := by simp [Link.IsLegPicture.radiusAt]
  have hr₁ : Link.IsLegPicture.radiusAt ρ₀ ρ₁ 1 = ρ₁ := by simp [Link.IsLegPicture.radiusAt]
  have hl₀ := H.isRimList h₀ hsimple.not_isMeetingLevel_zero
  have hl₁ := H.isRimList h₁ hsimple.not_isMeetingLevel_one
  rw [hr₀] at hl₀
  rw [hr₁] at hl₁
  obtain ⟨D₀, point₀, ends₀, circle₀, hD₀, hin₀⟩ := Link.exists_isTangleIn hgen hρ₀ hl₀
  obtain ⟨D₁, point₁, ends₁, circle₁, hD₁, hin₁⟩ :=
    Link.exists_isTangleIn hgen (hρ₀.trans hS.inner_lt) hl₁
  obtain ⟨D, point, ends, circle, hD, hinD⟩ := Link.exists_isTangleIn hgen A.radius_pos
    (h.finalArcs.isRimList_outerEnds (φ := φ) (σ := σ) hS hshadow' hρ.le hψi)
  have hc := hchain (H.of_below hbelow) hgen hD₀ hin₀ hin₁
  have hiso := h.finalArcs.isIso_outer hS hshadow' hgen hρ hψi H hτ hD₁ hin₁ hinD
  rw [h.outerEnds_finalArcs σ ψ φ] at hinD
  obtain ⟨hn, hf, hedge⟩ :=
    h.finalArcs.crossingless_inner hS hρ.le hshadow' H hτ hin₀
  have hcentre : ∀ i s, h.finalLink.shadow i s ≠ c := fun i s he => by
    have hmem : h.finalLink.shadow i s ∈ roundDisc c r := by
      show _ ≤ r ^ 2
      simp [he, sq_nonneg]
    obtain ⟨j, rfl, N, hN⟩ := h.finalArcs.cover i s hmem
    have hd := Link.DescendingArcs.sqDist_eq_of_radial hshadow' hN
    rw [Link.sqDist, h.finalLink.shadow_add_int, he] at hd
    simp only [sub_self] at hd
    nlinarith [hS.radius_pos j _ hN]
  exact ⟨r₁, a, b, _, F, e, h, hgen, hcentre, D₀, D, point, ends, circle, hc.of_isIso hiso, hD,
    hinD, hD₀, hn, hf, fun i => hin₀.isInward_eq i, hedge⟩

end LegTable

end Canon

end
