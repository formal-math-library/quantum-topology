/-
Transverse representatives of isotopy classes of stated tangles, and the wall presentation of
the isotopy classes, from their inputs.
-/
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.Presentation
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.StepsLemmas
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy
import Canon.Lemmas.Skein.Wall.WallEquiv

/-!
# Transverse representatives and the wall presentation

Let `W` be a wall of the surface `S`.

* A vertical realisation of a germ of a tangle is a stated tangle transverse to the wall
  (`Skein.KRel.IsVerticalRealisation.isWallTransverse`) and it is isotopic to the thin bands of
  the germ (`Skein.KRel.IsVerticalRealisation.quot_mk_eq`).
* **Transverse representatives** (`Skein.KRel.exists_isWallTransverse_class_of`).  If every
  germ of a tangle is joined by a family of germs to one whose cores are in good position with
  respect to the wall and every germ with cores in good position has a vertical realisation,
  then every isotopy class of stated tangles has a representative transverse to the
  wall.  The isotopy: the tangle, the thin bands of its germ, the thin bands along the family,
  the thin bands along the homotopy of the framing, the realisation.
* **The wall presentation** (`Skein.StatedTangle.exists_unique_class_fun_of_wall_moves_of`).
  If moreover isotopy is an equivalence relation and isotopic tangles transverse to the wall
  are equivalent under the moves of the wall presentation, a function on stated tangles which,
  on the tangles transverse to the wall, does not change under wall isotopy, the cup move and
  the height exchange descends in exactly one way to the isotopy classes.

The inputs are hypotheses of the statements.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KRel

section Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The stated tangle of a parametrisation depends only on the maps. -/
theorem ofParam_congr {X : Set S} {L : Type*} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a a' : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hc : c = c') (ha : a = a') (σ : Fin m → Bool → L) :
    StatedTangle.ofParam h σ = StatedTangle.ofParam h' σ := by
  subst hc ha
  rfl

/-- Thin bands of thin bands are thin bands: the widths multiply. -/
theorem thinBand_thinBand {M : Type*} {n : ℕ} (w w' : ℝ) (b : Fin n → ℝ × ℝ → M) :
    thinBand w' (thinBand w b) = thinBand (w * w') b := by
  funext i p
  obtain ⟨s, t⟩ := p
  rw [thinBand_apply, thinBand_apply, thinBand_apply, mul_assoc]

end Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {σ : Fin m → Bool → ℤˣ} {T : StatedSurfaceTangle I S}

omit [FiniteDimensional ℝ E] in
/-- A vertical realisation of a germ of a tangle is isotopic to the thin bands of the germ: for
every small width, they have the same isotopy class. -/
theorem IsVerticalRealisation.quot_mk_eq [T2Space S] (h : IsVerticalRealisation I W c a σ T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∀ hp : IsTangleParam I (I.boundary S) (thinBand w c) (thinBand w a),
        (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) =
          Quot.mk _ (StatedTangle.ofParam hp σ) := by
  obtain ⟨c', a', w₀, hw₀, ⟨C, A, hF, hC0, hA0, hC1, hA1, -⟩, hpar, hT, -, -, -⟩ := h
  obtain ⟨ε, hε, hεpar⟩ := hF.exists_pos_forall_isTangleParam_thinBand
  refine ⟨min ε w₀, lt_min hε hw₀, fun w hw hwle hp => ?_⟩
  have hwε : w ≤ ε := hwle.trans (min_le_left _ _)
  have hww₀ : w ≤ w₀ := hwle.trans (min_le_right _ _)
  -- along the homotopy of the framing
  have e₁ := hF.isotopicB_thinBand (w := w) (fun u hu => hεpar u hu w hw hwε) σ
  -- from the width `w₀` to the width `w`
  have e₂ : T.IsotopicB (StatedTangle.ofParam
      (hεpar 1 (right_mem_Icc.2 zero_le_one) w hw hwε) σ) := by
    refine hpar.isotopicB_thinBand σ (w := w / w₀) (div_pos hw hw₀)
      ((div_le_one hw₀).2 hww₀) hT ?_
    rw [StatedTangle.ofParam_val, thinBand_thinBand, thinBand_thinBand,
      mul_div_cancel₀ w hw₀.ne', hC1, hA1]
  rw [Quot.sound e₂, ← Quot.sound e₁]
  exact congrArg _ (ofParam_congr _ hp (congrArg (thinBand w) hC0) (congrArg (thinBand w) hA0) σ)

/-- **Transverse representatives.**  Suppose that every germ of a tangle is joined by a
family of germs of tangles to one whose cores are in good position with respect to the wall `W`,
and that every germ of a tangle with cores in good position has a vertical realisation.  Then
every isotopy class of stated tangles is the class of a stated tangle transverse to the wall. -/
theorem exists_isWallTransverse_class_of [T2Space S] (o : Manifold.Orientation I S)
    (hjunc : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a →
      ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I (I.boundary S) C A ∧ C 0 = c ∧ A 0 = a ∧
          IsCoreGood o W (C 1) (A 1))
    (hfrm : ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
      IsTangleGerm I (I.boundary S) c a → IsCoreGood o W c a → ∀ σ : Fin m → Bool → ℤˣ,
      ∃ T : StatedSurfaceTangle I S, IsVerticalRealisation I W c a σ T)
    (x : StatedTangle.Class I (I.boundary S) ℤˣ) :
    ∃ T : StatedSurfaceTangle I S, T.IsWallTransverse W ∧
      (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = x := by
  obtain ⟨T, rfl⟩ := Quot.exists_rep x
  -- a germ of `T`
  obtain ⟨n, m, c, a, σ, hg, hthin⟩ := T.exists_isTangleGerm
  -- a family of germs from it to a germ with cores in good position
  obtain ⟨C, A, hF, hC0, hA0, hgood⟩ := hjunc hg
  -- a vertical realisation of that germ
  obtain ⟨T', hT'⟩ := hfrm (hF.isTangleGerm (right_mem_Icc.2 zero_le_one)) hgood σ
  refine ⟨T', hT'.isWallTransverse, ?_⟩
  obtain ⟨ε', hε', hT'eq⟩ := hT'.quot_mk_eq
  obtain ⟨ε, hε, hεpar⟩ := hF.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w, hw, hw2, hwε, hwε'⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ ε ∧ w ≤ ε' :=
    ⟨min (1 / 2) (min ε ε'), lt_min (by norm_num) (lt_min hε hε'), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  -- `T` and the thin bands of its germ
  obtain ⟨h₁, e₁⟩ := hthin w hw hw2
  -- along the family
  have e₂ := hF.isotopicB_thinBand (w := w) (fun u hu => hεpar u hu w hw hwε) σ
  rw [hT'eq w hw hwε' (hεpar 1 (right_mem_Icc.2 zero_le_one) w hw hwε), ← Quot.sound e₂,
    Quot.sound e₁]
  exact congrArg _ (ofParam_congr _ h₁ (congrArg (thinBand w) hC0) (congrArg (thinBand w) hA0) σ)

end Skein.KRel

namespace Skein.StatedTangle

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The wall presentation of isotopy classes, from its three inputs.**  Let `o` be an
orientation of the surface `S` and `c` a subset of `S`.  Suppose that isotopy of stated tangles
is an equivalence relation, that every isotopy class has a representative transverse to
`c`, and that two isotopic stated tangles transverse to `c` are equivalent under the moves
of the wall presentation.  Then a function `Φ` on stated tangles whose values on the
tangles transverse to `c` do not change under wall isotopy, the cup move through the wall and
the height exchange on the wall descends in exactly one way to the isotopy classes. -/
theorem exists_unique_class_fun_of_wall_moves_of (o : Manifold.Orientation I S) {c : Set S}
    (heqv : Equivalence (IsotopicB (I := I) (X := I.boundary S) (L := ℤˣ)))
    (hrep : ∀ x : StatedTangle.Class I (I.boundary S) ℤˣ,
      ∃ T : StatedSurfaceTangle I S, T.IsWallTransverse c ∧
        (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = x)
    (hasm : ∀ T T' : StatedSurfaceTangle I S, T.IsWallTransverse c → T'.IsWallTransverse c →
      T.IsotopicB T' → WallEquiv o c T T')
    {α : Type*} (Φ : StatedSurfaceTangle I S → α)
    (h₀ : ∀ T T' : StatedSurfaceTangle I S, IsWallIsotopic c T T' → Φ T = Φ T')
    (h₁ : ∀ T T' : StatedSurfaceTangle I S, T.IsWallTransverse c →
      T'.IsWallTransverse c → IsWallCupMove o c T T' → Φ T = Φ T')
    (h₂ : ∀ T T' : StatedSurfaceTangle I S, T.IsWallTransverse c →
      T'.IsWallTransverse c → IsWallHeightExchange o c T T' → Φ T = Φ T') :
    ∃! Ψ : StatedTangle.Class I (I.boundary S) ℤˣ → α,
      ∀ T : StatedSurfaceTangle I S, T.IsWallTransverse c → Ψ (Quot.mk _ T) = Φ T :=
  existsUnique_class_fun (P := fun T => T.IsWallTransverse c) (r := WallEquiv o c) Φ heqv hrep
    hasm fun _ _ h => WallEquiv.apply_eq h₀ h₁ h₂ h

end Skein.StatedTangle
