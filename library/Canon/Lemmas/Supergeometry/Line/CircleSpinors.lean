import Canon.Lemmas.Supergeometry.Line.CircleMaps
import Canon.Lemmas.Supergeometry.Line.ClosedFamily
import Canon.Lemmas.Supergeometry.Line.ClosedSpinors
import Canon.Lemmas.Supergeometry.Line.CoreSpinor
import Canon.Lemmas.Supergeometry.Line.DiracOperator
import Canon.Lemmas.Supergeometry.Line.Spin

/-!
# Harmonic spinors on closed super Euclidean manifolds

On a connected super Euclidean manifold of dimension `1|1` over the point the harmonic spinors have
dimension one if the odd coordinate can be chosen globally, and vanish otherwise.

## Main results

* `Supermanifold.LineFamily.finrank_harmonicSpinors`: if there is a global odd coordinate, the
  harmonic spinors are its multiples.
* `Supermanifold.LineFamily.harmonicSpinors_eq_bot`: otherwise there are none.
-/

open TopologicalSpace Set Module

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LineIsometry)

variable {S M : Supermanifold.{0}}

namespace LineFamily

theorem IsOddCoordinate.exists_isMultipleAt {Y : LineFamily S} {b : Y.total.functions ⊤}
    (hb : Y.IsOddCoordinate b) {c : LineChart Y.total} (hc : c ∈ Y.atlas) {y : Y.total.space}
    (hy : y ∈ c.domain) : ∃ ε : ℝ, ε * ε = 1 ∧ IsMultipleAt b c.coords.odd y ε := by
  obtain ⟨W, hW, hW', hyW, e | e⟩ := hb c hc y hy
  · exact ⟨1, by norm_num, W, hW, hW', hyW, by rw [e, one_smul]⟩
  · exact ⟨-1, by norm_num, W, hW, hW', hyW, by rw [e, neg_one_smul]⟩

variable {Y : LineFamily S} [Subsingleton S.space] (hS : S.oddDim = 0)

include hS in
/-- On a connected super Euclidean manifold the coefficient of a harmonic spinor is, up to sign, the
same at all points. -/
theorem exists_abs_eq [PreconnectedSpace Y.total.space] {a : Y.total.functions ⊤}
    (ha : a ∈ harmonicSpinors Y ⊤) : ∃ s : ℝ, ∀ c ∈ Y.atlas, ∀ y ∈ c.domain, ∀ r,
      IsMultipleAt a c.coords.odd y r → |r| = s := by
  have key (y : Y.total.space) : ∃ s : ℝ, ∀ c ∈ Y.atlas, y ∈ c.domain → ∀ r,
      IsMultipleAt a c.coords.odd y r → |r| = s := by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y
    obtain ⟨r, hr⟩ := exists_isMultipleAt hS ha hc hy trivial
    refine ⟨|r|, fun c' hc' hy' r' hr' => ?_⟩
    obtain ⟨ε, hε, h⟩ := (Y.isometricAt c hc c' hc' y hy hy').exists_isMultipleAt hS
    rw [(Y.isOpenEmbedding c hc).eq_of_isMultipleAt hr (hr'.trans h), abs_mul]
    rcases hε with rfl | rfl <;> simp
  choose F hF using key
  have hF' : IsLocallyConstant F := (IsLocallyConstant.iff_exists_open F).2 fun y => by
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y
    obtain ⟨r, W, hW, hW', hyW, e⟩ := exists_isMultipleAt hS ha hc hy trivial
    exact ⟨W, W.2, hyW, fun z hz => (hF z c hc (hW' hz) r ⟨W, hW, hW', hz, e⟩).symm.trans
      (hF y c hc hy r ⟨W, hW, hW', hyW, e⟩)⟩
  by_cases h : Nonempty Y.total.space
  · obtain ⟨y₀⟩ := h
    exact ⟨F y₀, fun c hc y hy r hr => (hF y c hc hy r hr).trans
      (hF'.apply_eq_of_preconnectedSpace y y₀)⟩
  · exact ⟨0, fun _ _ y => (h ⟨y⟩).elim⟩

section

variable [PreconnectedSpace Y.total.space] {a b : Y.total.functions ⊤}

include hS

/-- A harmonic spinor on a connected super Euclidean manifold that vanishes at a point is zero. -/
theorem eq_zero_of_isMultipleAt (ha : a ∈ harmonicSpinors Y ⊤) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) {y : Y.total.space} (hy : y ∈ c.domain)
    (h : IsMultipleAt a c.coords.odd y 0) : a = 0 := by
  obtain ⟨s, hs⟩ := exists_abs_eq hS ha
  obtain rfl : 0 = s := abs_zero.symm.trans (hs c hc y hy 0 h)
  refine eq_of_locally_eq fun z _ => ?_
  obtain ⟨d, hd, hz⟩ := Y.exists_chart z
  obtain ⟨r, hr⟩ := exists_isMultipleAt hS ha hd hz trivial
  obtain rfl := abs_eq_zero.1 (hs d hd z hz r hr)
  obtain ⟨W, hW, hW', hzW, e⟩ := hr
  exact ⟨W, hW, hzW, by rw [e, zero_smul, map_zero]⟩

/-- The multiples of a global odd coordinate are the harmonic spinors. -/
theorem harmonicSpinors_eq_span_of_isOddCoordinate (hb : Y.IsOddCoordinate b) :
    harmonicSpinors Y ⊤ = Submodule.span ℝ {b} := by
  have h : b ∈ harmonicSpinors Y ⊤ := mem_harmonicSpinors_of_forall fun c hc y hy _ =>
    (hb.exists_isMultipleAt hc hy).imp fun _ h => h.2
  refine le_antisymm (fun a ha => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 h)
  by_cases hne : Nonempty Y.total.space
  · obtain ⟨y⟩ := hne
    obtain ⟨c, hc, hy⟩ := Y.exists_chart y
    obtain ⟨r, hr⟩ := exists_isMultipleAt hS ha hc hy trivial
    obtain ⟨ε, hε, h'⟩ := hb.exists_isMultipleAt hc hy
    refine Submodule.mem_span_singleton.2 ⟨r * ε, (eq_of_sub_eq_zero ?_).symm⟩
    refine eq_zero_of_isMultipleAt hS (sub_mem ha (Submodule.smul_mem _ _ h)) hc hy ?_
    have k := hr.add (h'.smul (-(r * ε)))
    rw [neg_smul, ← sub_eq_add_neg] at k
    convert k using 1
    linear_combination r * hε
  · have : a = 0 := eq_of_locally_eq fun y _ => (hne ⟨y⟩).elim
    exact this ▸ zero_mem _

/-- If the odd coordinate can be chosen globally, the harmonic spinors have dimension one. -/
theorem finrank_harmonicSpinors [Nonempty Y.total.space] (hb : Y.IsOddCoordinate b) :
    finrank ℝ (harmonicSpinors Y ⊤) = 1 := by
  rw [harmonicSpinors_eq_span_of_isOddCoordinate hS hb]
  refine finrank_span_singleton ?_
  rintro rfl
  obtain ⟨y⟩ := ‹Nonempty Y.total.space›
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  obtain ⟨ε, hε, h⟩ := hb.exists_isMultipleAt hc hy
  have h' := h.smul 0
  rw [zero_smul, zero_mul] at h'
  rw [(Y.isOpenEmbedding c hc).eq_of_isMultipleAt h h', zero_mul] at hε
  exact zero_ne_one hε

/-- If the odd coordinate cannot be chosen globally, there are no harmonic spinors. -/
theorem harmonicSpinors_eq_bot (h : ∀ b, ¬ Y.IsOddCoordinate b) : harmonicSpinors Y ⊤ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
  obtain ⟨s, hs⟩ := exists_abs_eq hS ha
  by_contra hne
  refine h (s⁻¹ • a) fun c hc y hy => ?_
  obtain ⟨r, hr⟩ := exists_isMultipleAt hS ha hc hy trivial
  have hs₀ : s ≠ 0 := by
    rintro rfl
    exact hne (eq_zero_of_isMultipleAt hS ha hc hy (abs_eq_zero.1 (hs c hc y hy r hr) ▸ hr))
  obtain ⟨W, hW, hW', hyW, e⟩ := hr.smul s⁻¹
  refine ⟨W, hW, hW', hyW, (eq_or_eq_neg_of_abs_eq (hs c hc y hy r hr)).imp ?_ ?_⟩ <;> rintro rfl
  · rw [e, inv_mul_cancel₀ hs₀, one_smul]
  · rw [e, mul_neg, inv_mul_cancel₀ hs₀, neg_one_smul]

end

/-- The harmonic spinors on the closed components of a closed bordism are all harmonic spinors. -/
theorem closedSpinors_closedBordism {S : Supermanifold.{u}} (Y : LineFamily S)
    (h : IsProperMap Y.proj) : (closedBordism Y h).closedSpinors = harmonicSpinors Y ⊤ := by
  refine le_antisymm (fun a ha => ha.1) fun a ha => ⟨ha, fun W hW => ?_⟩
  rw [core_closedBordism, disjoint_univ] at hW
  exact (Y.total.subsingleton_functions fun y hy => hW.subset hy).elim _ _

namespace GlobalCoords

variable (c : GlobalCoords Y) {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem connectedSpace_circle [Nonempty S.space] (g : LineIsometry (S.functions ⊤))
    (hg : ∀ s, 0 < length g s) : ConnectedSpace (c.circle g hg).total.space :=
  have : PreconnectedSpace S.space := ⟨subsingleton_univ.isPreconnected⟩
  have : ConnectedSpace S.space := ⟨inferInstance⟩
  have := c.connectedSpace
  (c.circleCovering g hg).surjective_proj.connectedSpace (c.circleCovering g hg).proj.continuous

include hS in
/-- On a circle on which the odd coordinate can be chosen globally the harmonic spinors have
dimension one. -/
theorem finrank_harmonicSpinors_spinCircle [Nonempty S.space] :
    finrank ℝ (harmonicSpinors (c.spinCircle hℓ 1) ⊤) = 1 := by
  have : ConnectedSpace (c.spinCircle hℓ 1).total.space := c.connectedSpace_circle _ _
  obtain ⟨b, hb⟩ := c.exists_isOddCoordinate_spinCircle hS hℓ
  exact finrank_harmonicSpinors hS hb

include hS in
/-- On a circle on which the odd coordinate changes its sign there are no harmonic spinors. -/
theorem harmonicSpinors_spinCircle [Nonempty S.space] :
    harmonicSpinors (c.spinCircle hℓ (-1)) ⊤ = ⊥ :=
  have : PreconnectedSpace S.space := ⟨subsingleton_univ.isPreconnected⟩
  have : ConnectedSpace S.space := ⟨inferInstance⟩
  have : ConnectedSpace (c.spinCircle hℓ (-1)).total.space := c.connectedSpace_circle _ _
  harmonicSpinors_eq_bot hS (c.not_isOddCoordinate_spinCircle hS hℓ)

omit [Subsingleton S.space] in
theorem isProperMap_spinCircle (ε : ℤˣ) : IsProperMap (c.spinCircle hℓ ε).proj :=
  c.isProperMap_circle _

/-- The circles of length `ℓ` as a bordism. -/
abbrev spinCircleBordism (ε : ℤˣ) : LineBordism (emptyObject S) (emptyObject S) :=
  closedBordism _ (c.isProperMap_spinCircle hℓ ε)

include hS in
/-- The dimension of the harmonic spinors on a circle over a point. -/
theorem rank_closedSpinors_spinCircleBordism [Nonempty S.space] (ε : ℤˣ) :
    Module.rank ℝ (c.spinCircleBordism hℓ ε).closedSpinors = (if ε = 1 then 1 else 0 : ℕ) := by
  rw [spinCircleBordism, closedSpinors_closedBordism]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · exact (rank_eq_one_iff_finrank_eq_one.2
      (c.finrank_harmonicSpinors_spinCircle hS hℓ)).trans Nat.cast_one.symm
  · exact (congrArg (fun P : Submodule ℝ _ => Module.rank ℝ P)
      (c.harmonicSpinors_spinCircle hS hℓ)).trans ((rank_bot _ _).trans Nat.cast_zero.symm)

end GlobalCoords

end LineFamily

end Supermanifold

end
