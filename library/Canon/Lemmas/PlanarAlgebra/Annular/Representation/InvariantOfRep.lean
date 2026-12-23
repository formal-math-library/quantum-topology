/-
The invariant of an irreducible shaded annular representation and the form it puts on the lowest
weight module.
-/
import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Classification

/-!
# The invariant and the form of an irreducible representation

## Main results

* `AnnularTL.HilbertRep.existsUnique_invariant`: exactly one valid invariant.
* `AnnularTL.HilbertRep.unitarilyEquivalent_iff_invariant`: it classifies.
* `AnnularTL.HilbertRep.carriesPositiveForm`: its lowest weight module carries a positive form.
-/

universe u v

open scoped InnerProductSpace

namespace AnnularTL.HilbertRep

variable {δ : ℝ}

/-- Two operators acting as multiples of the identity on a nonzero space have the same factor. -/
theorem eq_of_smul_id_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    {a b : ℂ} (h : a • ContinuousLinearMap.id ℂ E = b • ContinuousLinearMap.id ℂ E) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact smul_left_injective ℂ hv congr($h v)

/-- The lowest weight of a representation is unique. -/
theorem lowestWeight_unique {V : ShadedRep.{u} δ} {k k' : ℕ} (h : V.HasLowestWeight k)
    (h' : V.HasLowestWeight k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx, hn⟩ := h.1
    exact not_subsingleton _ (h'.2 x (by omega))
  · obtain ⟨x, hx, hn⟩ := h'.1
    exact not_subsingleton _ (h.2 x (by omega))

/-- A nonzero representation has a lowest weight. -/
theorem exists_lowestWeight {V : ShadedRep.{u} δ} (h : ∃ x, Nontrivial (V.space x)) :
    ∃ k, V.HasLowestWeight k := by
  classical
  have hex : ∃ k, ∃ x : ShadedObj, x.size = 2 * k ∧ Nontrivial (V.space x) := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x.weight, x, rfl, hx⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun x hx => ?_⟩
  rw [← not_nontrivial_iff_subsingleton]
  intro hn
  exact Nat.find_min hex (show x.weight < Nat.find hex from Nat.lt_of_mul_lt_mul_left hx)
    ⟨x, rfl, hn⟩

/-- At the lowest weight every vector is a lowest weight vector. -/
theorem mem_lowestWeightVectors {V : ShadedRep.{u} δ} {k : ℕ+} (hk : V.HasLowestWeight k)
    (v : V.space (.marked k)) : v ∈ V.lowestWeightVectors (.marked k) := by
  simp only [lowestWeightVectors, Submodule.mem_iInf]
  intro y hy D
  have := hk.2 y hy
  exact LinearMap.mem_ker.2 (Subsingleton.elim _ _)

/-- An invariant passes to a unitarily equivalent representation. -/
theorem HasInvariant.of_unitarilyEquivalent {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ}
    (h : V.UnitarilyEquivalent W) {inv : Invariant} (hinv : V.HasInvariant inv) :
    W.HasInvariant inv := by
  obtain ⟨U, hU⟩ := h
  have hn : ∀ x, Nontrivial (V.space x) ↔ Nontrivial (W.space x) :=
    fun x => (U x).toLinearEquiv.toEquiv.nontrivial_congr
  have hlw : ∀ k, V.HasLowestWeight k → W.HasLowestWeight k := fun k hk => by
    refine ⟨?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, hxn⟩ := hk.1
      exact ⟨x, hx, (hn x).1 hxn⟩
    · rw [← not_nontrivial_iff_subsingleton, ← hn, not_nontrivial_iff_subsingleton]
      exact hk.2 x hx
  have hloop : ∀ {c : ℂ} (s : Bool),
      V.map (ShadedDiagram.doubleLoop s) = c • ContinuousLinearMap.id ℂ _ →
      W.map (ShadedDiagram.doubleLoop s) = c • ContinuousLinearMap.id ℂ _ := fun {c} s hc => by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (U (.empty s)).surjective w
    rw [← hU, hc]
    simp
  match inv, hinv with
  | .rotation k ω, ⟨hk, hv⟩ =>
    refine ⟨hlw _ hk, fun w _ => ?_⟩
    obtain ⟨v, rfl⟩ := (U (.marked k)).surjective w
    rw [← hU, hv v (mem_lowestWeightVectors hk v), map_smul]
  | .loop t, ⟨hk, ht, hl⟩ => exact ⟨hlw _ hk, ht, fun s => hloop s (hl s)⟩
  | .shading s, ⟨hk, hl, hs, hs'⟩ =>
    refine ⟨hlw _ hk, fun s' => ?_, (hn _).1 hs,
      (U _).toLinearEquiv.toEquiv.subsingleton_congr.1 hs'⟩
    have := hloop (c := 0) s' (by rw [hl s', zero_smul])
    rw [this, zero_smul]

/-- A relation between two diagrams is killed by evaluation at a vector that satisfies it. -/
theorem linearCombination_sub_smul_single {V : ShadedRep.{u} δ} {b x : ShadedObj}
    {ξ : V.space b} {D D' : ShadedDiagram b x} {c : ℂ} (h : V.map D' ξ = c • V.map D ξ) :
    Finsupp.linearCombination ℂ (fun D : ShadedDiagram b x => V.map D ξ)
      (Finsupp.single D' 1 - c • Finsupp.single D 1) = 0 := by
  simp [h]

/-- The difference of two diagrams that agree at a vector is killed by evaluation at it. -/
theorem linearCombination_sub_eq_zero {V : ShadedRep.{u} δ} {b x : ShadedObj}
    {ξ : V.space b} {D D' : ShadedDiagram b x} (h : V.map D' ξ = V.map D ξ) :
    Finsupp.linearCombination ℂ (fun D : ShadedDiagram b x => V.map D ξ)
      (Finsupp.single D' 1 - Finsupp.single D 1) = 0 := by
  simp [h]

/-- A diagram that kills a vector is killed by evaluation at it. -/
theorem linearCombination_single_eq_zero {V : ShadedRep.{u} δ} {b x : ShadedObj}
    {ξ : V.space b} {D : ShadedDiagram b x} (h : V.map D ξ = 0) :
    Finsupp.linearCombination ℂ (fun D : ShadedDiagram b x => V.map D ξ)
      (Finsupp.single D 1) = 0 := by
  simp [h]

variable
  (hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
    Diagram.IsShaded x z (E.1.comp D.1))
  (ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint)

include hc ha in
/-- An irreducible representation has exactly one valid invariant. -/
theorem existsUnique_invariant {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) :
    ∃! inv : Invariant, inv.IsValid ∧ V.HasInvariant inv := by
  have hex : ∃ inv : Invariant, inv.IsValid ∧ V.HasInvariant inv := by
    obtain ⟨k, hk⟩ := exists_lowestWeight hV.1
    rcases k with _ | j
    · obtain ⟨-, t, ht, hd, -, hzero⟩ := exists_loop_scalar @hc @ha hV hk
      rcases eq_or_lt_of_le ht with rfl | hpos
      · obtain ⟨s, hs, huniq⟩ := hzero rfl
        exact ⟨.shading s, trivial, hk,
          fun s' => by rw [hd s', Complex.ofReal_zero, zero_smul], hs,
          not_nontrivial_iff_subsingleton.1 fun h => by simpa using huniq _ h⟩
      · exact ⟨.loop t, hpos, hk, hpos, hd⟩
    · obtain ⟨-, ω, hω, hmap⟩ := exists_omega @hc @ha hV (k := ⟨j + 1, Nat.succ_pos j⟩) hk
      exact ⟨.rotation ⟨j + 1, Nat.succ_pos j⟩ ω, hω, hk, fun v _ => by rw [hmap]; rfl⟩
  obtain ⟨inv, hinv⟩ := hex
  refine ⟨inv, hinv, fun inv' hinv' => ?_⟩
  have hpair : ∀ {i i' : Invariant}, V.HasInvariant i → V.HasInvariant i' → i = i' := by
    intro i i' h h'
    match i, h, i', h' with
    | .rotation k ω, h, .rotation k' ω', h' =>
      obtain rfl : k = k' := PNat.coe_injective (lowestWeight_unique h.1 h'.1)
      have := nontrivial_marked h.1
      obtain ⟨v, hv⟩ := exists_ne (0 : V.space (.marked k))
      have e : ω • v = ω' • v :=
        (h.2 v (mem_lowestWeightVectors h.1 v)).symm.trans (h'.2 v (mem_lowestWeightVectors h.1 v))
      rw [smul_left_injective ℂ hv e]
    | .rotation k _, h, .loop _, h' => exact absurd (lowestWeight_unique h.1 h'.1) k.pos.ne'
    | .rotation k _, h, .shading _, h' => exact absurd (lowestWeight_unique h.1 h'.1) k.pos.ne'
    | .loop _, h, .rotation k _, h' => exact absurd (lowestWeight_unique h'.1 h.1) k.pos.ne'
    | .shading _, h, .rotation k _, h' => exact absurd (lowestWeight_unique h'.1 h.1) k.pos.ne'
    | .loop t, h, .loop t', h' =>
      obtain ⟨s, hs⟩ := exists_nontrivial_empty h.1
      rw [Complex.ofReal_injective (eq_of_smul_id_eq ((h.2.2 s).symm.trans (h'.2.2 s)))]
    | .loop t, h, .shading s, h' =>
      have := h'.2.2.1
      have e : (t : ℂ) = 0 := eq_of_smul_id_eq (E := V.space (.empty s))
        (by rw [← h.2.2 s, h'.2.1 s, zero_smul])
      exact absurd (Complex.ofReal_eq_zero.1 e) h.2.1.ne'
    | .shading s, h, .loop t, h' =>
      have := h.2.2.1
      have e : (t : ℂ) = 0 := eq_of_smul_id_eq (E := V.space (.empty s))
        (by rw [← h'.2.2 s, h.2.1 s, zero_smul])
      exact absurd (Complex.ofReal_eq_zero.1 e) h'.2.1.ne'
    | .shading s, h, .shading s', h' =>
      by_contra hne
      have e : s' = !s := Bool.eq_not.2 fun h0 => hne (by rw [h0])
      exact not_nontrivial_iff_subsingleton.2 h.2.2.2 (e ▸ h'.2.2.1)
  exact hpair hinv'.2 hinv.2

include hc ha in
/-- Irreducible representations are unitarily equivalent exactly when their invariants agree. -/
theorem unitarilyEquivalent_iff_invariant {V : ShadedRep.{u} δ} {W : ShadedRep.{v} δ}
    (hV : V.IsIrreducible) (hW : W.IsIrreducible) {inv inv' : Invariant} (hvi : inv.IsValid)
    (hVi : V.HasInvariant inv) (hvi' : inv'.IsValid) (hWi : W.HasInvariant inv') :
    V.UnitarilyEquivalent W ↔ inv = inv' := by
  constructor
  · intro h
    exact (existsUnique_invariant @hc @ha hW).unique
      ⟨hvi, hVi.of_unitarilyEquivalent h⟩ ⟨hvi', hWi⟩
  · rintro rfl
    match inv, hVi, hWi with
    | .rotation k ω, hVi, hWi =>
      exact (unitarilyEquivalent_iff_omega @hc @ha hV hW (ω := ω) (ω' := ω) hVi.1 hWi.1
        (ContinuousLinearMap.ext fun v => hVi.2 v (mem_lowestWeightVectors hVi.1 v))
        (ContinuousLinearMap.ext fun v => hWi.2 v (mem_lowestWeightVectors hWi.1 v))).2 rfl
    | .loop t, hVi, hWi =>
      exact (unitarilyEquivalent_iff_loop @hc @ha hV hW hVi.1 hWi.1 hVi.2.2 hWi.2.2).2
        ⟨rfl, fun h => absurd h hVi.2.1.ne'⟩
    | .shading s, hVi, hWi =>
      refine (unitarilyEquivalent_iff_loop @hc @ha hV hW (t := 0) (t' := 0) hVi.1 hWi.1
        (fun s' => by rw [hVi.2.1 s']; simp) (fun s' => by rw [hWi.2.1 s']; simp)).2
        ⟨rfl, fun _ s' => ?_⟩
      by_cases h : s' = s
      · subst h
        exact iff_of_true hVi.2.2.1 hWi.2.2.1
      · obtain rfl : s' = !s := Bool.eq_not.2 h
        exact iff_of_false (not_nontrivial_iff_subsingleton.2 hVi.2.2.2)
          (not_nontrivial_iff_subsingleton.2 hWi.2.2.2)

include hc ha in
/-- The images of a lowest weight vector satisfy the relations of the lowest weight module. -/
theorem relations_le_ker {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {inv : Invariant}
    (hi : V.HasInvariant inv) (x : ShadedObj) (ξ : V.space inv.base) :
    inv.relations x ≤ LinearMap.ker (Finsupp.linearCombination ℂ fun D => V.map D ξ) := by
  match inv, hi, ξ with
  | .rotation k ω, hi, ξ =>
    obtain ⟨ξ, rfl⟩ : ∃ ξ' : V.space (.marked k), ξ' = ξ := ⟨ξ, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · refine linearCombination_single_eq_zero (b := .marked k) (ξ := ξ) ?_
      rw [V.map_eq_zero_of_throughCount_ne (subsingleton_of_size_lt hi.1) D h.ne, zero_apply]
    · refine linearCombination_sub_smul_single (b := .marked k) (ξ := ξ) ?_
      rw [← V.map_comp_map h.symm (Diagram.comp_rotation D.1 2).2, ContinuousLinearMap.comp_apply,
        hi.2 ξ (mem_lowestWeightVectors hi.1 ξ), map_smul]
  | .loop t, hi, ξ =>
    obtain ⟨ξ, rfl⟩ : ∃ ξ' : V.space (.empty false), ξ' = ξ := ⟨ξ, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · refine linearCombination_sub_smul_single (b := .empty false) (ξ := ξ) ?_
      rw [← V.map_comp_map h.symm rfl, ContinuousLinearMap.comp_apply, hi.2.2 false,
        smul_apply, map_smul]
      rfl
  | .shading s, hi, ξ =>
    obtain ⟨ξ, rfl⟩ : ∃ ξ' : V.space (.empty s), ξ' = ξ := ⟨ξ, rfl⟩
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩)
    · exact linearCombination_sub_eq_zero
        (congrArg (fun T : V.space _ →L[ℂ] V.space x => T ξ)
          (V.map_eq_of_looselyEquivalent D D' h).symm)
    · obtain ⟨E, -, hE, hcirc⟩ := ShadedDiagram.exists_factor_singleLoop D h
      have := hi.2.2.2
      refine linearCombination_single_eq_zero (b := .empty s) (ξ := ξ) ?_
      rw [← V.map_comp_map hE hcirc, ContinuousLinearMap.comp_apply,
        Subsingleton.elim (V.map (ShadedDiagram.singleLoop s) ξ) 0, map_zero]

include hc ha in
/-- An irreducible representation with an invariant has vectors at its base. -/
theorem nontrivial_base {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {inv : Invariant}
    (hi : V.HasInvariant inv) : Nontrivial (V.space inv.base) := by
  match inv, hi with
  | .rotation k ω, hi => exact nontrivial_marked hi.1
  | .shading s, hi => exact hi.2.2.1
  | .loop t, hi =>
    obtain ⟨-, t', ht', hd, hpos, -⟩ := exists_loop_scalar @hc @ha hV hi.1
    obtain ⟨s, hs⟩ := exists_nontrivial_empty hi.1
    have e : t = t' := Complex.ofReal_injective
      (eq_of_smul_id_eq ((hi.2.2 s).symm.trans (hd s)))
    exact hpos (e ▸ hi.2.1) false

include hc ha in
/-- The lowest weight module of the invariant of an irreducible representation carries a positive
semidefinite invariant form: the inner products of the images of a unit lowest weight vector. -/
theorem carriesPositiveForm {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {inv : Invariant}
    (hi : V.HasInvariant inv) : inv.CarriesPositiveForm δ := by
  have hb := nontrivial_base @hc @ha hV hi
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : V.space inv.base)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : V.space inv.base, ‖ξ‖ = 1 := by
    refine ⟨((‖ξ₀‖⁻¹ : ℝ) : ℂ) • ξ₀, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ₀)]
  let Φ : ∀ x, (ShadedDiagram inv.base x →₀ ℂ) →ₗ[ℂ] V.space x :=
    fun x => Finsupp.linearCombination ℂ fun D => V.map D ξ
  have hker : ∀ x, inv.relations x ≤ LinearMap.ker (Φ x) :=
    fun x => relations_le_ker @hc @ha hV hi x ξ
  let Ψ : ∀ x, inv.LowestWeightModule x →ₗ[ℂ] V.space x :=
    fun x => (inv.relations x).liftQ (Φ x) (hker x)
  have hΨ : ∀ {x} (D : ShadedDiagram inv.base x), Ψ x (inv.classOf D) = V.map D ξ := fun D => by
    simp [Ψ, Φ, Invariant.classOf]
  refine ⟨fun x => ((innerₛₗ ℂ).comp (Ψ x)).compl₂ (Ψ x), ?_, fun x v => ?_, ?_⟩
  · intro x y T D D' TD T'D' hTD hT'D'
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    have h₁ : V.map T (V.map D ξ) = (δ : ℂ) ^ T.1.circles D.1 • V.map TD ξ := by
      have := congr($(V.map_comp T D (hTD ▸ TD.2)) ξ)
      rw [show (⟨T.1.comp D.1, hTD ▸ TD.2⟩ : ShadedDiagram inv.base y) = TD from
        Subtype.ext hTD.symm] at this
      exact this
    have h₂ : V.map (⟨T.1.adjoint, ha T⟩ : ShadedDiagram y x) (V.map D' ξ) =
        (δ : ℂ) ^ T.1.adjoint.circles D'.1 • V.map T'D' ξ := by
      have := congr($(V.map_comp (⟨T.1.adjoint, ha T⟩ : ShadedDiagram y x) D'
        (hT'D' ▸ T'D'.2)) ξ)
      rw [show (⟨T.1.adjoint.comp D'.1, hT'D' ▸ T'D'.2⟩ : ShadedDiagram inv.base x) = T'D' from
        Subtype.ext hT'D'.symm] at this
      exact this
    have h := V.inner_map T (ha T) (V.map D ξ) (V.map D' ξ)
    rw [h₁, h₂, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal] at h
    exact h
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
  · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, innerₛₗ_apply_apply, hΨ]
    rw [V.map_id]
    simp [inner_self_eq_norm_sq_to_K, hξ]

end AnnularTL.HilbertRep
