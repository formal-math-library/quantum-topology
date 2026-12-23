/-
Irreducible shaded annular representations: lowest weight lines and their scalars.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Corners
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Classification

/-!
# Classification of irreducible shaded annular representations

The morphisms are handled as pairs of a scalar and a shaded diagram. The two closure properties
of shaded diagrams under composition and reflection are arguments.

## Main results

* `AnnularTL.HilbertRep.exists_omega`, `AnnularTL.HilbertRep.exists_loop_scalar`: the invariants.
* `AnnularTL.HilbertRep.unitarilyEquivalent_iff_omega`,
  `AnnularTL.HilbertRep.unitarilyEquivalent_iff_loop`: the invariants classify.
-/

universe u v

open scoped InnerProductSpace
open Polynomial

namespace AnnularTL.HilbertRep

variable {δ : ℝ}

/-- The morphisms used: a scalar times a shaded diagram. -/
abbrev ScaledDiagram (x y : ShadedObj) : Type :=
  ℂ × ShadedDiagram x y

/-- The operator of a scaled diagram. -/
noncomputable def act (V : ShadedRep.{u} δ) (x y : ShadedObj) (f : ScaledDiagram x y) :
    V.space x →L[ℂ] V.space y :=
  f.1 • V.map f.2

/-- The scaled radial diagram. -/
def scaledId (x : ShadedObj) : ScaledDiagram x x :=
  (1, ⟨Diagram.id _, Diagram.isShaded_id x⟩)

/-- The scaled radial diagram acts as the identity. -/
theorem act_scaledId (V : ShadedRep.{u} δ) (x : ShadedObj) (v : V.space x) :
    act V x x (scaledId x) v = v := by
  simp [act, scaledId, V.map_id]

variable
  (hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
    Diagram.IsShaded x z (E.1.comp D.1))
  (ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint)

variable (δ) in
/-- The composite of scaled diagrams at loop value `δ`. -/
noncomputable def scaledComp {x y z : ShadedObj} (g : ScaledDiagram y z) (f : ScaledDiagram x y) :
    ScaledDiagram x z :=
  (g.1 * f.1 * (δ : ℂ) ^ g.2.1.circles f.2.1, ⟨g.2.1.comp f.2.1, hc g.2 f.2⟩)

/-- The reflection of a scaled diagram. -/
noncomputable def scaledAdjoint {x y : ShadedObj} (f : ScaledDiagram x y) : ScaledDiagram y x :=
  ((starRingEnd ℂ) f.1, ⟨f.2.1.adjoint, ha f.2⟩)

/-- The operators respect composites. -/
theorem act_scaledComp (V : ShadedRep.{u} δ) {x y z : ShadedObj} (g : ScaledDiagram y z)
    (f : ScaledDiagram x y) (v : V.space x) :
    act V x z (scaledComp δ @hc g f) v = act V y z g (act V x y f v) := by
  have h := congr($(V.map_comp g.2 f.2 (hc g.2 f.2)) v)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at h
  simp only [act, scaledComp, smul_apply, map_smul, h, smul_smul]
  congr 1
  ring

/-- The operators respect reflection. -/
theorem inner_act (V : ShadedRep.{u} δ) {x y : ShadedObj} (f : ScaledDiagram x y)
    (v : V.space x) (w : V.space y) :
    ⟪act V x y f v, w⟫_ℂ = ⟪v, act V y x (scaledAdjoint @ha f) w⟫_ℂ := by
  simp only [act, scaledAdjoint, smul_apply, inner_smul_left, inner_smul_right]
  rw [V.inner_map f.2 (ha f.2)]

/-- Irreducibility in the form used by the general lemmas. -/
theorem closedIrreducible {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) :
    StarFamily.ClosedIrreducible (act V) := by
  intro W hW hinv
  have hD : ∀ x y (D : ShadedDiagram x y), ∀ v ∈ W x, V.map D v ∈ W y := fun x y D v hv => by
    simpa [act] using hinv ((1, D) : ScaledDiagram x y) v hv
  rcases hV.2 W ⟨hW, hD⟩ with h | h
  · exact Or.inl (funext h)
  · exact Or.inr (funext h)

/-- Unitary equivalence in the form used by the general lemmas. -/
theorem unitarilyEquivalent_iff (V : ShadedRep.{u} δ) (W : ShadedRep.{v} δ) :
    V.UnitarilyEquivalent W ↔ ∃ U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x,
      ∀ x y (f : ScaledDiagram x y) a, U y (act V x y f a) = act W x y f (U x a) := by
  refine exists_congr fun U => ⟨fun h x y f a => ?_, fun h x y D a => ?_⟩
  · simp [act, h x y f.2 a]
  · simpa [act] using h x y (1, D) a

/-- Boundaries smaller than a marked one at the lowest weight have zero spaces. -/
theorem subsingleton_of_size_lt {V : ShadedRep.{u} δ} {k : ℕ+} (hk : V.HasLowestWeight k)
    (z : ShadedObj) (hz : z.size < (ShadedObj.marked k).size) : Subsingleton (V.space z) :=
  hk.2 z hz

/-- The space at the lowest weight is nonzero. -/
theorem nontrivial_marked {V : ShadedRep.{u} δ} {k : ℕ+} (hk : V.HasLowestWeight k) :
    Nontrivial (V.space (.marked k)) := by
  obtain ⟨x, hx, hn⟩ := hk.1
  rcases x with s | j
  · simp [ShadedObj.size, ShadedObj.weight] at hx
  · obtain rfl : j = k := PNat.coe_injective (by simpa [ShadedObj.size, ShadedObj.weight] using hx)
    exact hn

/-- One of the empty boundaries has a nonzero space at lowest weight zero. -/
theorem exists_nontrivial_empty {V : ShadedRep.{u} δ} (hk : V.HasLowestWeight 0) :
    ∃ s, Nontrivial (V.space (.empty s)) := by
  obtain ⟨x, hx, hn⟩ := hk.1
  rcases x with s | j
  · exact ⟨s, hn⟩
  · simp [ShadedObj.size, ShadedObj.weight] at hx

/-- Every lowest weight operator is one polynomial in the rotation, the same for all
representations of that lowest weight. -/
theorem exists_polynomial_marked {k : ℕ+}
    (f : ScaledDiagram (.marked k) (.marked k)) :
    ∃ P : ℂ[X], ∀ V : ShadedRep.{u} δ, V.HasLowestWeight k →
      act V _ _ f = aeval (V.map (ShadedDiagram.rho k)) P := by
  by_cases h : f.2.1.throughCount = 2 * (k : ℕ)
  · obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation f.2 h
    refine ⟨C f.1 * X ^ j, fun V _ => ?_⟩
    rw [act, V.map_marked_eq f.2 hj, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
  · exact ⟨0, fun V hV => by
      rw [act, V.map_eq_zero_of_throughCount_ne (subsingleton_of_size_lt hV) f.2 h, smul_zero,
        map_zero]⟩

/-- Every lowest weight operator is one polynomial in the rotation for two representations in
different universes. -/
theorem exists_polynomial_marked₂ {k : ℕ+} (f : ScaledDiagram (.marked k) (.marked k))
    {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ} (hV : V.HasLowestWeight k)
    (hW : W.HasLowestWeight k) :
    ∃ P : ℂ[X], act V _ _ f = aeval (V.map (ShadedDiagram.rho k)) P ∧
      act W _ _ f = aeval (W.map (ShadedDiagram.rho k)) P := by
  by_cases h : f.2.1.throughCount = 2 * (k : ℕ)
  · obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation f.2 h
    refine ⟨C f.1 * X ^ j, ?_, ?_⟩
    · rw [act, V.map_marked_eq f.2 hj, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
    · rw [act, W.map_marked_eq f.2 hj, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
  · refine ⟨0, ?_, ?_⟩
    · rw [act, V.map_eq_zero_of_throughCount_ne (subsingleton_of_size_lt hV) f.2 h, smul_zero,
        map_zero]
    · rw [act, W.map_eq_zero_of_throughCount_ne (subsingleton_of_size_lt hW) f.2 h, smul_zero,
        map_zero]

/-- Every operator at an empty boundary is a polynomial in its double loop. -/
theorem act_empty_eq_aeval (V : ShadedRep.{u} δ) {s : Bool}
    (f : ScaledDiagram (.empty s) (.empty s)) :
    act V _ _ f = aeval (V.map (ShadedDiagram.doubleLoop s)) (C f.1 * X ^ (f.2.1.loops / 2)) := by
  rw [act, V.map_empty_eq_pow f.2, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]

include hc ha in
/-- **Lowest weight `k ≥ 1`:** the space at `[k]` is a line on which the rotation is a `k`-th root
of unity. -/
theorem exists_omega {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {k : ℕ+}
    (hk : V.HasLowestWeight k) :
    Module.finrank ℂ (V.space (.marked k)) = 1 ∧
      ∃ ω : ℂ, ω ^ (k : ℕ) = 1 ∧
        V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _ := by
  have := nontrivial_marked hk
  obtain ⟨h1, ω, hω⟩ := StarFamily.exists_scalar_of_generator (H := ScaledDiagram) (V := V.space) (act := act V) (scaledComp δ @hc)
    (act_scaledComp @hc V) scaledId (act_scaledId V) (scaledAdjoint @ha) (inner_act @ha V)
    (closedIrreducible hV) (x := .marked k) (A := V.map (ShadedDiagram.rho k))
    fun f => (exists_polynomial_marked f).imp fun P hP => hP V hk
  refine ⟨h1, ω, ?_, ContinuousLinearMap.ext fun v => by simpa using hω v⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
  have hpow : ∀ j : ℕ, (V.map (ShadedDiagram.rho k) ^ j) v = ω ^ j • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hω, smul_smul, pow_succ]
  have h := hpow k
  rw [V.map_rho_pow_eq_one k, one_apply_eq_self] at h
  exact smul_left_injective ℂ hv (show ω ^ (k : ℕ) • v = (1 : ℂ) • v by rw [← h, one_smul])

include hc ha in
/-- **Lowest weight zero:** both empty boundaries have at most lines, the double loops act as one
`t ≥ 0`, both spaces are nonzero if `t > 0` and exactly one if `t = 0`. -/
theorem exists_loop_scalar {V : ShadedRep.{u} δ} (hV : V.IsIrreducible)
    (hk : V.HasLowestWeight 0) :
    (∀ s, Module.rank ℂ (V.space (.empty s)) ≤ 1) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        (∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _) ∧
        (0 < t → ∀ s, Nontrivial (V.space (.empty s))) ∧
        (t = 0 → ∃! s, Nontrivial (V.space (.empty s))) := by
  let τ : ScaledDiagram (.empty false) (.empty true) := (1, ShadedDiagram.singleLoop false)
  have hT : act V _ _ τ = V.map (ShadedDiagram.singleLoop false) := by simp [act, τ]
  have hS : act V _ _ (scaledAdjoint @ha τ) = V.map (ShadedDiagram.singleLoop true) := by
    have e : (⟨(ShadedDiagram.singleLoop false).1.adjoint, ha (ShadedDiagram.singleLoop false)⟩ :
        ShadedDiagram (.empty true) (.empty false)) = ShadedDiagram.singleLoop true :=
      Subtype.ext (Diagram.eq_concentric _)
    simp only [act, scaledAdjoint, τ, map_one, one_smul]
    rw [e]
  have h₁ := (V.map_singleLoop_comp).1
  have h₂ := (V.map_singleLoop_comp).2
  have hpp : ∀ f, ∃ P : ℂ[X], act V (.empty false) (.empty false) f =
      aeval ((act V _ _ (scaledAdjoint @ha τ)).comp (act V _ _ τ)) P := fun f =>
    ⟨C f.1 * X ^ (f.2.1.loops / 2), by rw [hT, hS, h₁]; exact act_empty_eq_aeval V f⟩
  have hqq : ∀ f, ∃ P : ℂ[X], act V (.empty true) (.empty true) f =
      aeval ((act V _ _ τ).comp (act V _ _ (scaledAdjoint @ha τ))) P := fun f =>
    ⟨C f.1 * X ^ (f.2.1.loops / 2), by rw [hT, hS, h₂]; exact act_empty_eq_aeval V f⟩
  have hrank : ∀ s, Module.rank ℂ (V.space (.empty s)) ≤ 1 := by
    intro s
    obtain ⟨hfd, hle⟩ : FiniteDimensional ℂ (V.space (.empty s)) ∧
        Module.finrank ℂ (V.space (.empty s)) ≤ 1 := by
      cases s
      · exact StarFamily.finrank_le_one_source (H := ScaledDiagram) (V := V.space) (act := act V) (scaledComp δ @hc) (act_scaledComp @hc V) scaledId
          (act_scaledId V) (closedIrreducible hV) (scaledAdjoint @ha) (inner_act @ha V) τ hpp
      · exact StarFamily.finrank_le_one_target (H := ScaledDiagram) (V := V.space) (act := act V) (scaledComp δ @hc) (act_scaledComp @hc V) scaledId
          (act_scaledId V) (closedIrreducible hV) (scaledAdjoint @ha) (inner_act @ha V) τ hqq
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hle
  obtain ⟨t, ht, hp, hq⟩ := StarFamily.exists_nonneg_scalar (H := ScaledDiagram) (V := V.space) (act := act V) (scaledComp δ @hc)
    (act_scaledComp @hc V) scaledId (act_scaledId V) (closedIrreducible hV) (scaledAdjoint @ha)
    (inner_act @ha V) τ hpp hqq
  rw [hT, hS] at hp hq
  have hd : ∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _ := by
    intro s
    cases s
    · exact ContinuousLinearMap.ext fun v => by rw [← h₁]; simpa using hp v
    · exact ContinuousLinearMap.ext fun v => by rw [← h₂]; simpa using hq v
  obtain ⟨s₀, hs₀⟩ := exists_nontrivial_empty hk
  refine ⟨hrank, t, ht, hd, fun hpos => ?_, fun h0 => ?_⟩
  · have hiff := StarFamily.nontrivial_iff_of_scalar_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      hp hq
    intro s
    cases s <;> cases s₀
    · exact hs₀
    · exact hiff.2 hs₀
    · exact hiff.1 hs₀
    · exact hs₀
  · have hnot := StarFamily.not_nontrivial_and_of_scalar_zero (H := ScaledDiagram) (V := V.space) (act := act V) (scaledComp δ @hc)
      (act_scaledComp @hc V) scaledId (act_scaledId V) (closedIrreducible hV) (scaledAdjoint @ha)
      (inner_act @ha V) τ
      (fun f => ⟨C f.1 * X ^ (f.2.1.loops / 2), by
        rw [hS, hT, h₁, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def,
          ContinuousLinearMap.comp_smul, act, V.map_empty_eq_loop_comp_pow f.2]⟩)
      (fun v => by rw [hS, hT, hp v, h0]; simp)
    refine ⟨s₀, hs₀, fun s hs => ?_⟩
    cases s <;> cases s₀
    · rfl
    · exact absurd ⟨hs, hs₀⟩ hnot
    · exact absurd ⟨hs₀, hs⟩ hnot
    · rfl

include hc ha in
/-- Irreducible representations of lowest weight `k ≥ 1` are unitarily equivalent exactly when
the rotations act by the same scalar. -/
theorem unitarilyEquivalent_iff_omega {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ}
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) {k : ℕ+} {ω ω' : ℂ}
    (hVk : V.HasLowestWeight k) (hWk : W.HasLowestWeight k)
    (hω : V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _)
    (hω' : W.map (ShadedDiagram.rho k) = ω' • ContinuousLinearMap.id ℂ _) :
    V.UnitarilyEquivalent W ↔ ω = ω' := by
  have := nontrivial_marked hVk
  have := nontrivial_marked hWk
  rw [unitarilyEquivalent_iff]
  exact StarFamily.exists_intertwiner_iff_scalar_eq (H := ScaledDiagram) (V := V.space) (W := W.space)
      (act := act V) (act' := act W) (scaledComp δ @hc) (act_scaledComp @hc V)
    (act_scaledComp @hc W) scaledId (act_scaledId V) (act_scaledId W) (scaledAdjoint @ha)
    (inner_act @ha V) (inner_act @ha W) (closedIrreducible hV) (closedIrreducible hW)
    (x := .marked k) (fun f => exists_polynomial_marked₂ f hVk hWk)
    (fun v => by rw [hω]; rfl) (fun w => by rw [hω']; rfl)
    ⟨(1, ShadedDiagram.rho k), by simp [act], by simp [act]⟩

include hc ha in
/-- Irreducible representations of lowest weight zero are unitarily equivalent exactly when the
double loops act by the same number and, if it is zero, the same empty boundaries have nonzero
spaces. -/
theorem unitarilyEquivalent_iff_loop {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ}
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) {t t' : ℝ}
    (hV0 : V.HasLowestWeight 0) (hW0 : W.HasLowestWeight 0)
    (ht : ∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _)
    (ht' : ∀ s, W.map (ShadedDiagram.doubleLoop s) = (t' : ℂ) • ContinuousLinearMap.id ℂ _) :
    V.UnitarilyEquivalent W ↔ t = t' ∧
      (t = 0 → ∀ s, Nontrivial (V.space (.empty s)) ↔ Nontrivial (W.space (.empty s))) := by
  have key : ∀ s, Nontrivial (V.space (.empty s)) → Nontrivial (W.space (.empty s)) →
      (V.UnitarilyEquivalent W ↔ (t : ℂ) = t') := by
    intro s _ _
    rw [unitarilyEquivalent_iff]
    exact StarFamily.exists_intertwiner_iff_scalar_eq (H := ScaledDiagram) (V := V.space) (W := W.space)
      (act := act V) (act' := act W) (scaledComp δ @hc) (act_scaledComp @hc V)
      (act_scaledComp @hc W) scaledId (act_scaledId V) (act_scaledId W) (scaledAdjoint @ha)
      (inner_act @ha V) (inner_act @ha W) (closedIrreducible hV) (closedIrreducible hW)
      (x := .empty s) (fun f => ⟨_, act_empty_eq_aeval V f, act_empty_eq_aeval W f⟩)
      (fun v => by rw [ht s]; rfl) (fun w => by rw [ht' s]; rfl)
      ⟨(1, ShadedDiagram.doubleLoop s), by simp [act], by simp [act]⟩
  constructor
  · intro h
    obtain ⟨U, hU⟩ := h
    have hiff : ∀ s, Nontrivial (V.space (.empty s)) ↔ Nontrivial (W.space (.empty s)) :=
      fun s => (U _).toLinearEquiv.toEquiv.nontrivial_congr
    obtain ⟨s, hs⟩ := exists_nontrivial_empty hV0
    exact ⟨Complex.ofReal_injective ((key s hs ((hiff s).1 hs)).1 ⟨U, hU⟩), fun _ => hiff⟩
  · rintro ⟨rfl, h0⟩
    obtain ⟨s, hs⟩ := exists_nontrivial_empty hV0
    refine (key s hs ?_).2 rfl
    by_cases h : t = 0
    · exact (h0 h s).1 hs
    · obtain ⟨-, t₁, ht₁, hd₁, hpos, -⟩ := exists_loop_scalar @hc @ha hW hW0
      obtain ⟨r, hr⟩ := exists_nontrivial_empty hW0
      obtain ⟨w, hw⟩ := exists_ne (0 : W.space (.empty r))
      have e : (t : ℂ) • w = (t₁ : ℂ) • w :=
        congr($((ht' r).symm.trans (hd₁ r)) w)
      obtain rfl : t = t₁ := Complex.ofReal_injective (smul_left_injective ℂ hw e)
      exact hpos (lt_of_le_of_ne ht₁ (Ne.symm h)) s

end AnnularTL.HilbertRep
