import Canon.Lemmas.SatakeTheory.Existence.Middle.LiftedTransports

/-!
# Sections that are constant along a homotopy

A section of a space over `W` is constant along a homotopy into `W` when the pullback of the space
along the homotopy is a product with the interval in which the section is constant.  Transports of
operations on `W` then lift to the space so that the section carries those of `W` to those of the
space.

## Main definitions and results

* `SatakeTheory.IsConstantSectionAlong`: the notion.
* `SatakeTheory.IsConstantSectionAlong.of_isPullback`: base change.
* `SatakeTheory.IsConstantSectionAlong.exists_transportOver`: transports.
* `SatakeTheory.IsConstantSectionOver`: sections that are constant along all paths over a map of
  operations.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {K M N W V : SSet.{u}}

/-- A section `e` of `g : M ⟶ W` is *constant along* a homotopy into `W` when the pullback of `M`
along the homotopy is a product with the interval in which `e` is constant. -/
def IsConstantSectionAlong (g : M ⟶ W) (e : W ⟶ M) (L : K ⊗ Δ[1] ⟶ W) : Prop :=
  ∃ (P : SSet.{u}) (d : P ⟶ K) (J : P ⊗ Δ[1] ⟶ M) (s : K ⟶ P),
    IsPullback J (d ▷ Δ[1]) g L ∧ s ≫ d = 𝟙 K ∧ s ▷ Δ[1] ≫ J = L ≫ e

/-- A base change of a section that is constant along the image of a homotopy. -/
theorem IsConstantSectionAlong.of_isPullback {g : M ⟶ W} {n : N ⟶ V} {m : M ⟶ N} {w : W ⟶ V}
    (sq : IsPullback m g n w) {e : W ⟶ M} (he : e ≫ g = 𝟙 W) {t : V ⟶ N} (ht : e ≫ m = w ≫ t)
    {L : K ⊗ Δ[1] ⟶ W} (h : IsConstantSectionAlong n t (L ≫ w)) :
    IsConstantSectionAlong g e L := by
  obtain ⟨P, d, J, s, hJ, hs, hsJ⟩ := h
  have w' : J ≫ n = (d ▷ Δ[1] ≫ L) ≫ w := by rw [hJ.w, Category.assoc]
  refine ⟨P, d, sq.lift J (d ▷ Δ[1] ≫ L) w', s, ?_, hs, sq.hom_ext ?_ ?_⟩
  · refine IsPullback.of_right (h₁₂ := m) (v₁₃ := n) (h₂₂ := w) ?_ (sq.lift_snd _ _ _) sq
    rw [sq.lift_fst]
    exact hJ
  · rw [Category.assoc, sq.lift_fst, hsJ, Category.assoc, Category.assoc, ht]
  · rw [Category.assoc, sq.lift_snd, ← comp_whiskerRight_assoc, hs, id_whiskerRight,
      Category.id_comp, Category.assoc, he, Category.comp_id]

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {n : ℕ} {σ : ComposableArrows O n}
  {B : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : M ⟶ nerve (Operation π)}
  {β' : M ⟶ B} {g : M ⟶ W} (hω : g ≫ ω = ω') (hβ : g ≫ β = β') {e : W ⟶ M} (he : e ≫ g = 𝟙 W)
  (heω : e ≫ ω' = ω) {x y : SubOperation π σ} {f : x ⟶ y}

include he in
/-- A section gives one on the points over each operation. -/
theorem operationPointsMap_section (ρ : Operation π) :
    operationPointsMap heω ρ ≫ operationPointsMap hω ρ = 𝟙 _ := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, operationPointsMap_snd, operationPointsMap_snd_assoc, he,
    Category.comp_id, Category.id_comp]

include hβ he in
/-- **Transports lift along a constant section**, as strict base changes. -/
theorem IsConstantSectionAlong.exists_transportOver {T : PartTransport ω β f}
    (hT : IsConstantSectionAlong g e T.path) :
    ∃ T' : PartTransport ω' β' f, IsTransportOver hω T' T ∧ IsTransportOver heω T T' ∧
      IsPullback (operationPointsMap hω _) T'.target T.target (operationPointsMap hω _) := by
  obtain ⟨P, d, J, s, hJ, hs, hsJ⟩ := hT
  obtain ⟨i, h', hi, hi₀, hi₁, sq⟩ := exists_transport_of_isPullback hω hJ T.ι₀_path T.ι₁_path
  obtain ⟨T', hT', hTT'⟩ := SatakeTheory.exists_transportOver (hω := hω) hβ T (i.hom ▷ Δ[1] ≫ J)
    (by rw [Category.assoc, hJ.w, ← comp_whiskerRight_assoc, hi]) hi₀
  obtain rfl : T'.target = h' := pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (T'.ι₁_path.symm.trans ((congrArg (ι₁ ≫ ·) hT').trans hi₁))
  refine ⟨T', hTT', ?_, sq⟩
  have sq₀ : IsPullback (ι₀ ≫ J) d g (ι₀ ≫ T.path) :=
    (isPullback_lift_const_right d _).paste_horiz hJ
  have hes : operationPointsMap heω _ ≫ i.hom = s := by
    refine sq₀.hom_ext ?_ ?_
    · rw [Category.assoc, hi₀, operationPointsMap_snd, ← T.ι₀_path, Category.assoc, ← hsJ,
        ι₀_comp_assoc]
    · rw [Category.assoc, hi, hs, operationPointsMap_section hω he heω]
  rw [IsTransportOver, hT', ← comp_whiskerRight_assoc, hes, hsJ]

/-- A section of a space over `W` is *constant over* a map of operations when it is constant along
all homotopies over this map that are constant in the base. -/
def IsConstantSectionOver (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (g : M ⟶ W) (e : W ⟶ M)
    {ρ τ : Operation π} (h : ρ ⟶ τ) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ (L : K ⊗ Δ[1] ⟶ W) (b : K ⟶ B),
    L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk h).edge → L ≫ β = fst _ _ ≫ b →
      IsConstantSectionAlong g e L

end SatakeTheory

end
