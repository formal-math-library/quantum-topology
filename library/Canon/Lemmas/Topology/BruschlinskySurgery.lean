/-
The Bruschlinsky group under a surgery and on a relatively clopen piece.
-/
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The Bruschlinsky group under a surgery

The Bruschlinsky group `Bruschlinsky.H1` of a compact set does not grow when a piece of the set
is removed and the wound is closed by two caps, and it does not grow on passing to a relatively
open and closed part.  These are the two rank estimates behind the cut and paste of a spanning
surface along a plane: compressing the surface along a disc replaces an annulus by two discs.

## Main results

* `Bruschlinsky.isNull_of_isNull_inter_of_caps`: a map to the circle on the new set which is null
  on the common part of the old and the new set is null.
* `Bruschlinsky.exists_eq_of_surgery`: every map to the circle on the new set agrees on the
  common part with a map on the old set.
* `Bruschlinsky.finite_and_finrank_le_of_surgery`: the Bruschlinsky group of the new set is
  finitely generated of rank at most the rank of the old one.
* `Bruschlinsky.finite_and_finrank_le_of_isClopen_inter`: the same for a relatively open and
  closed part of a set.
-/

open Set Module Topology

noncomputable section

namespace Bruschlinsky

variable {Y : Type*} [TopologicalSpace Y]

/-- A continuous map on a subset is the restriction of a function of the whole space which is
continuous on the subset. -/
theorem exists_continuousOn_eq {Z : Type*} [TopologicalSpace Z] [Nonempty Z] {S : Set Y}
    (u : C(↥S, Z)) : ∃ U : Y → Z, ContinuousOn U S ∧ ∀ (y : Y) (hy : y ∈ S), U y = u ⟨y, hy⟩ := by
  classical
  refine ⟨fun y => if h : y ∈ S then u ⟨y, h⟩ else Classical.arbitrary Z, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun y => if h : y ∈ S then u ⟨y, h⟩ else Classical.arbitrary Z) = u := by
      funext x
      simp [Set.domRestrict, x.2]
    rw [this]
    exact u.continuous
  · simp [hy]

/-- A map from a subset to the circle is null as soon as it has a logarithm which is continuous
on the subset. -/
theorem isNull_of_continuousOn {S : Set Y} {u : C(↥S, Circle)} {F : Y → ℝ}
    (hF : ContinuousOn F S) (h : ∀ (y : Y) (hy : y ∈ S), u ⟨y, hy⟩ = Circle.exp (F y)) :
    IsNull u :=
  ⟨⟨S.domRestrict F, continuousOn_iff_continuous_domRestrict.1 hF⟩, fun x => h x.1 x.2⟩

/-- A null map from a subset to the circle has a logarithm defined on the whole space and
continuous on the subset. -/
theorem IsNull.exists_continuousOn {S : Set Y} {u : C(↥S, Circle)} (hu : IsNull u) :
    ∃ F : Y → ℝ, ContinuousOn F S ∧ ∀ (y : Y) (hy : y ∈ S), u ⟨y, hy⟩ = Circle.exp (F y) := by
  obtain ⟨F, hF⟩ := hu
  obtain ⟨F', hF', hFF'⟩ := exists_continuousOn_eq F
  exact ⟨F', hF', fun y hy => by rw [hF, hFF' y hy]⟩

/-- Two logarithms of the same map on a preconnected set differ by a constant, which is a period
of the exponential. -/
theorem exists_sub_eq_of_isPreconnected {S : Set Y} (hS : IsPreconnected S) {F G : Y → ℝ}
    (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (h : ∀ y ∈ S, Circle.exp (F y) = Circle.exp (G y)) :
    ∃ c : ℝ, Circle.exp c = 1 ∧ ∀ y ∈ S, F y - G y = c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, Circle.exp_zero, fun y hy => absurd hy (Set.notMem_empty y)⟩
  · have : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.1 hS
    let D : C(↥S, ℝ) := ⟨fun x => F x - G x,
      (continuousOn_iff_continuous_domRestrict.1 hF).sub (continuousOn_iff_continuous_domRestrict.1 hG)⟩
    have hD : ∀ x, Circle.exp (D x) = 1 := fun x => by
      show Circle.exp (F x - G x) = 1
      rw [Circle.exp_sub, h x x.2, div_self']
    obtain ⟨g, hg, hgD⟩ := exists_isLocallyConstant_of_exp_eq_one D hD
    refine ⟨F y₀ - G y₀, hD ⟨y₀, hy₀⟩, fun y hy => ?_⟩
    have e1 := hgD ⟨y, hy⟩
    have e2 := hgD ⟨y₀, hy₀⟩
    have e3 : g ⟨y, hy⟩ = g ⟨y₀, hy₀⟩ := hg.apply_eq_of_preconnectedSpace _ _
    show D ⟨y, hy⟩ = D ⟨y₀, hy₀⟩
    rw [e1, e2, e3]

variable [T2Space Y]

/-- **Restriction to the common part is injective.**  Let the compact set `X'` be covered by the
compact set `X` and two disjoint compact caps `D₁`, `D₂ ⊆ X'` on which every map to the circle is
null and which meet `X` in preconnected sets.  Then a map from `X'` to the circle which is null
on `X ∩ X'` is null: its logarithm on the common part extends over each cap, the logarithm on a
cap being fixed up to one constant. -/
theorem isNull_of_isNull_inter_of_caps {X X' D₁ D₂ : Set Y} (hX : IsCompact X)
    (hX' : IsCompact X') (hD₁ : IsCompact D₁) (hD₂ : IsCompact D₂) (hX'D : X' ⊆ X ∪ (D₁ ∪ D₂))
    (hDX' : D₁ ∪ D₂ ⊆ X') (hdisj : Disjoint D₁ D₂)
    (h₁ : ∀ u : C(↥D₁, Circle), IsNull u) (h₂ : ∀ u : C(↥D₂, Circle), IsNull u)
    (hc₁ : IsPreconnected (D₁ ∩ X)) (hc₂ : IsPreconnected (D₂ ∩ X)) (u : C(↥X', Circle))
    (hu : IsNull (u.comp (⟨Set.inclusion (Set.inter_subset_right : X ∩ X' ⊆ X'),
      continuous_inclusion _⟩ : C(↥(X ∩ X'), ↥X')))) : IsNull u := by
  classical
  have hD₁X' : D₁ ⊆ X' := subset_union_left.trans hDX'
  have hD₂X' : D₂ ⊆ X' := subset_union_right.trans hDX'
  obtain ⟨G, hG, hGu⟩ := hu.exists_continuousOn
  obtain ⟨F₁, hF₁, hF₁u⟩ := (h₁ (u.comp (⟨Set.inclusion hD₁X', continuous_inclusion _⟩ :
    C(↥D₁, ↥X')))).exists_continuousOn
  obtain ⟨F₂, hF₂, hF₂u⟩ := (h₂ (u.comp (⟨Set.inclusion hD₂X', continuous_inclusion _⟩ :
    C(↥D₂, ↥X')))).exists_continuousOn
  have hGu' : ∀ (y : Y) (hy : y ∈ X) (hy' : y ∈ X'), u ⟨y, hy'⟩ = Circle.exp (G y) :=
    fun y hy hy' => hGu y ⟨hy, hy'⟩
  have hF₁u' : ∀ (y : Y) (hy : y ∈ D₁), u ⟨y, hD₁X' hy⟩ = Circle.exp (F₁ y) :=
    fun y hy => hF₁u y hy
  have hF₂u' : ∀ (y : Y) (hy : y ∈ D₂), u ⟨y, hD₂X' hy⟩ = Circle.exp (F₂ y) :=
    fun y hy => hF₂u y hy
  obtain ⟨c₁, hc₁e, hc₁c⟩ := exists_sub_eq_of_isPreconnected hc₁
    (hF₁.mono inter_subset_left) (hG.mono fun y hy => ⟨hy.2, hD₁X' hy.1⟩)
    (fun y hy => by rw [← hF₁u' y hy.1, ← hGu' y hy.2 (hD₁X' hy.1)])
  obtain ⟨c₂, hc₂e, hc₂c⟩ := exists_sub_eq_of_isPreconnected hc₂
    (hF₂.mono inter_subset_left) (hG.mono fun y hy => ⟨hy.2, hD₂X' hy.1⟩)
    (fun y hy => by rw [← hF₂u' y hy.1, ← hGu' y hy.2 (hD₂X' hy.1)])
  set L : Y → ℝ := fun y => if y ∈ X then G y else if y ∈ D₁ then F₁ y - c₁ else F₂ y - c₂
    with hLdef
  have hL0 : ∀ y ∈ X, L y = G y := fun y hy => by simp [hLdef, hy]
  have hL1 : ∀ y ∈ D₁, L y = F₁ y - c₁ := fun y hy => by
    by_cases hyX : y ∈ X
    · rw [hL0 y hyX, ← hc₁c y ⟨hy, hyX⟩]
      ring
    · simp [hLdef, hyX, hy]
  have hL2 : ∀ y ∈ D₂, L y = F₂ y - c₂ := fun y hy => by
    have hy1 : y ∉ D₁ := fun h => (Set.disjoint_left.1 hdisj h) hy
    by_cases hyX : y ∈ X
    · rw [hL0 y hyX, ← hc₂c y ⟨hy, hyX⟩]
      ring
    · simp [hLdef, hyX, hy1]
  have hLc0 : ContinuousOn L (X ∩ X') := hG.congr fun y hy => hL0 y hy.1
  have hLc1 : ContinuousOn L D₁ := (hF₁.sub continuousOn_const).congr hL1
  have hLc2 : ContinuousOn L D₂ := (hF₂.sub continuousOn_const).congr hL2
  have hLc : ContinuousOn L (X ∩ X' ∪ (D₁ ∪ D₂)) :=
    hLc0.union_of_isClosed (hLc1.union_of_isClosed hLc2 hD₁.isClosed hD₂.isClosed)
      (hX.inter hX').isClosed (hD₁.union hD₂).isClosed
  have hcov : X' ⊆ X ∩ X' ∪ (D₁ ∪ D₂) := fun y hy => by
    rcases hX'D hy with h | h
    · exact Or.inl ⟨h, hy⟩
    · exact Or.inr h
  refine isNull_of_continuousOn (hLc.mono hcov) fun y hy => ?_
  by_cases hyX : y ∈ X
  · rw [hL0 y hyX, hGu' y hyX hy]
  · rcases (hX'D hy).resolve_left hyX with h | h
    · rw [hL1 y h, Circle.exp_sub, hc₁e, div_one, ← hF₁u' y h]
    · rw [hL2 y h, Circle.exp_sub, hc₂e, div_one, ← hF₂u' y h]

/-- **Maps on the new set come from the old set.**  Let the compact set `X` be covered by the
compact sets `X'` and `A`, the part of `A` in `X'` lying in two disjoint compact sets `D₁`,
`D₂ ⊆ X'` on which every map to the circle is null.  Then every map from `X'` to the circle
agrees on `X ∩ X'` with a map from `X` to the circle: on `X ∩ A` take the exponential of an
extension of the logarithm on the caps. -/
theorem exists_eq_of_surgery {X X' A D₁ D₂ : Set Y} (hX : IsCompact X) (hX' : IsCompact X')
    (hA : IsCompact A) (hD₁ : IsCompact D₁) (hD₂ : IsCompact D₂) (hXA : X ⊆ X' ∪ A)
    (hDX' : D₁ ∪ D₂ ⊆ X') (hAD : A ∩ X' ⊆ D₁ ∪ D₂) (hdisj : Disjoint D₁ D₂)
    (h₁ : ∀ u : C(↥D₁, Circle), IsNull u) (h₂ : ∀ u : C(↥D₂, Circle), IsNull u)
    (u : C(↥X', Circle)) :
    ∃ v : C(↥X, Circle), ∀ (y : Y) (hy : y ∈ X) (hy' : y ∈ X'), v ⟨y, hy⟩ = u ⟨y, hy'⟩ := by
  classical
  have hD₁X' : D₁ ⊆ X' := subset_union_left.trans hDX'
  have hD₂X' : D₂ ⊆ X' := subset_union_right.trans hDX'
  obtain ⟨U, hU, hUu⟩ := exists_continuousOn_eq u
  obtain ⟨F₁, hF₁, hF₁u⟩ := (h₁ (u.comp (⟨Set.inclusion hD₁X', continuous_inclusion _⟩ :
    C(↥D₁, ↥X')))).exists_continuousOn
  obtain ⟨F₂, hF₂, hF₂u⟩ := (h₂ (u.comp (⟨Set.inclusion hD₂X', continuous_inclusion _⟩ :
    C(↥D₂, ↥X')))).exists_continuousOn
  have hF₁u' : ∀ y ∈ D₁, U y = Circle.exp (F₁ y) := fun y hy => by
    rw [hUu y (hD₁X' hy)]
    exact hF₁u y hy
  have hF₂u' : ∀ y ∈ D₂, U y = Circle.exp (F₂ y) := fun y hy => by
    rw [hUu y (hD₂X' hy)]
    exact hF₂u y hy
  -- the logarithm on the two caps
  set F : Y → ℝ := fun y => if y ∈ D₁ then F₁ y else F₂ y with hFdef
  have hFa : ∀ y ∈ D₁, F y = F₁ y := fun y hy => by simp [hFdef, hy]
  have hFb : ∀ y ∈ D₂, F y = F₂ y := fun y hy => by
    have hy1 : y ∉ D₁ := fun h => (Set.disjoint_left.1 hdisj h) hy
    simp [hFdef, hy1]
  have hFc : ContinuousOn F (D₁ ∪ D₂) :=
    (hF₁.congr hFa).union_of_isClosed (hF₂.congr hFb) hD₁.isClosed hD₂.isClosed
  have hFU : ∀ y ∈ D₁ ∪ D₂, U y = Circle.exp (F y) := by
    rintro y (hy | hy)
    · rw [hFa y hy, hF₁u' y hy]
    · rw [hFb y hy, hF₂u' y hy]
  -- its extension over `X ∩ A`
  have hK : CompactSpace ↥(X ∩ A) := isCompact_iff_compactSpace.1 (hX.inter hA)
  set s : Set ↥(X ∩ A) := {k | (k : Y) ∈ X'} with hsdef
  have hs : IsClosed s := hX'.isClosed.preimage continuous_subtype_val
  have hsD : ∀ k : ↥s, ((k : ↥(X ∩ A)) : Y) ∈ D₁ ∪ D₂ := fun k => hAD ⟨k.1.2.2, k.2⟩
  let f : C(↥s, ℝ) := ⟨fun k => F ((k : ↥(X ∩ A)) : Y),
    hFc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) hsD⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hs f
  obtain ⟨F', hF', hF'g⟩ := exists_continuousOn_eq g
  have hF'F : ∀ y ∈ X ∩ A, y ∈ X' → F' y = F y := fun y hy hy' => by
    rw [hF'g y hy]
    exact congrArg (fun φ : C(↥s, ℝ) => φ ⟨⟨y, hy⟩, hy'⟩) hg
  -- the map on `X`
  set V : Y → Circle := fun y => if y ∈ X' then U y else Circle.exp (F' y) with hVdef
  have hV0 : ∀ y ∈ X', V y = U y := fun y hy => by simp [hVdef, hy]
  have hV1 : ∀ y ∈ X ∩ A, V y = Circle.exp (F' y) := fun y hy => by
    by_cases hy' : y ∈ X'
    · rw [hV0 y hy', hF'F y hy hy', hFU y (hAD ⟨hy.2, hy'⟩)]
    · simp [hVdef, hy']
  have hVc0 : ContinuousOn V (X ∩ X') := (hU.mono inter_subset_right).congr fun y hy => hV0 y hy.2
  have hVc1 : ContinuousOn V (X ∩ A) :=
    (Circle.exp.continuous.comp_continuousOn hF').congr hV1
  have hVc : ContinuousOn V (X ∩ X' ∪ X ∩ A) :=
    hVc0.union_of_isClosed hVc1 (hX.inter hX').isClosed (hX.inter hA).isClosed
  have hcov : X ⊆ X ∩ X' ∪ X ∩ A := fun y hy => by
    rcases hXA hy with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  refine ⟨⟨X.domRestrict V, continuousOn_iff_continuous_domRestrict.1 (hVc.mono hcov)⟩,
    fun y hy hy' => ?_⟩
  show V y = u ⟨y, hy'⟩
  rw [hV0 y hy', hUu y hy']

/-- **Surgery does not raise the rank.**  Let `X` and `X'` be compact sets that differ by a
surgery: `X` is covered by `X'` and a compact piece `A`, the part that is removed; `X'` is
covered by `X` and two disjoint compact caps `D₁`, `D₂ ⊆ X'`; the part of `A` in `X'` lies in the
caps; every map from a cap to the circle is null, and each cap meets `X` in a preconnected set.
Then the Bruschlinsky group of `X'` is finitely generated of rank at most that of `X`: the
restriction to `X ∩ X'` is injective on the classes of `X'`, and its image lies in the image of
the classes of `X`. -/
theorem finite_and_finrank_le_of_surgery {X X' A D₁ D₂ : Set Y} (hX : IsCompact X)
    (hX' : IsCompact X') (hA : IsCompact A) (hD₁ : IsCompact D₁) (hD₂ : IsCompact D₂)
    (hXA : X ⊆ X' ∪ A) (hX'D : X' ⊆ X ∪ (D₁ ∪ D₂)) (hDX' : D₁ ∪ D₂ ⊆ X')
    (hAD : A ∩ X' ⊆ D₁ ∪ D₂) (hdisj : Disjoint D₁ D₂)
    (h₁ : ∀ u : C(↥D₁, Circle), IsNull u) (h₂ : ∀ u : C(↥D₂, Circle), IsNull u)
    (hc₁ : IsPreconnected (D₁ ∩ X)) (hc₂ : IsPreconnected (D₂ ∩ X))
    [Module.Finite ℤ (H1 ↥X)] :
    Module.Finite ℤ (H1 ↥X') ∧ finrank ℤ (H1 ↥X') ≤ finrank ℤ (H1 ↥X) := by
  set iR' : C(↥(X ∩ X'), ↥X') := ⟨Set.inclusion (Set.inter_subset_right : X ∩ X' ⊆ X'),
    continuous_inclusion _⟩ with hiR'
  set iR : C(↥(X ∩ X'), ↥X) := ⟨Set.inclusion (Set.inter_subset_left : X ∩ X' ⊆ X),
    continuous_inclusion _⟩ with hiR
  have hinj : Function.Injective (pullback iR') := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨u, rfl⟩ := cls_surjective α
    rw [pullback_cls, cls_eq_zero_iff] at hα
    exact cls_eq_zero_iff.2
      (isNull_of_isNull_inter_of_caps hX hX' hD₁ hD₂ hX'D hDX' hdisj h₁ h₂ hc₁ hc₂ u hα)
  have hle : LinearMap.range (pullback iR') ≤ LinearMap.range (pullback iR) := by
    rintro _ ⟨α, rfl⟩
    obtain ⟨u, rfl⟩ := cls_surjective α
    obtain ⟨v, hv⟩ := exists_eq_of_surgery hX hX' hA hD₁ hD₂ hXA hDX' hAD hdisj h₁ h₂ u
    refine ⟨cls v, ?_⟩
    rw [pullback_cls, pullback_cls]
    congr 1
    ext x
    exact congrArg _ (hv x.1 x.2.1 x.2.2)
  have hfin : Module.Finite ℤ (LinearMap.range (pullback iR')) :=
    Submodule.finite_of_le_of_finite hle
  let e : H1 ↥X' ≃ₗ[ℤ] LinearMap.range (pullback iR') := LinearEquiv.ofInjective _ hinj
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  calc finrank ℤ (H1 ↥X') = finrank ℤ (LinearMap.range (pullback iR')) := e.finrank_eq
    _ ≤ finrank ℤ (LinearMap.range (pullback iR)) := Submodule.finrank_mono hle
    _ ≤ finrank ℤ (H1 ↥X) := LinearMap.finrank_range_le _

omit [T2Space Y] in
/-- **A relatively clopen piece has smaller rank.**  If `C ⊆ X'` is both relatively open and
relatively closed in `X'`, every map from `C` to the circle extends to `X'`, by the constant `1`
outside `C`; so the Bruschlinsky group of `C` is a quotient of that of `X'`: it is finitely
generated of rank at most the rank of the group of `X'`. -/
theorem finite_and_finrank_le_of_isClopen_inter {X' C U V : Set Y} (hU : IsOpen U)
    (hV : IsClosed V) (hCU : C = X' ∩ U) (hCV : C = X' ∩ V) [Module.Finite ℤ (H1 ↥X')] :
    Module.Finite ℤ (H1 ↥C) ∧ finrank ℤ (H1 ↥C) ≤ finrank ℤ (H1 ↥X') := by
  classical
  have hCX' : C ⊆ X' := by
    rw [hCU]
    exact inter_subset_left
  set iC : C(↥C, ↥X') := ⟨Set.inclusion hCX', continuous_inclusion _⟩ with hiC
  set S : Set ↥X' := {x | (x : Y) ∈ C} with hSdef
  have hSo : IsOpen S := by
    have : S = Subtype.val ⁻¹' U := by
      ext x
      simp only [hSdef, mem_ofPred_eq, mem_preimage]
      rw [hCU]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [this]
    exact hU.preimage continuous_subtype_val
  have hSc : IsClosed S := by
    have : S = Subtype.val ⁻¹' V := by
      ext x
      simp only [hSdef, mem_ofPred_eq, mem_preimage]
      rw [hCV]
      exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [this]
    exact hV.preimage continuous_subtype_val
  have hsurj : Function.Surjective (pullback iC) := by
    intro β
    obtain ⟨u, rfl⟩ := cls_surjective β
    set w : ↥X' → Circle := fun x => if h : (x : Y) ∈ C then u ⟨x, h⟩ else 1 with hwdef
    have hw1 : ContinuousOn w S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : S.domRestrict w = fun x : ↥S => u ⟨((x : ↥X') : Y), x.2⟩ := by
        funext x
        have hx : ((x : ↥X') : Y) ∈ C := x.2
        simp [Set.domRestrict, hwdef, hx]
      rw [this]
      exact u.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hw2 : ContinuousOn w Sᶜ :=
      (continuousOn_const (c := (1 : Circle))).congr fun x hx => by
        have hx' : (x : Y) ∉ C := hx
        simp [hwdef, hx']
    have hw : Continuous w := by
      rw [← continuousOn_univ, ← union_compl_self S]
      exact hw1.union_of_isClosed hw2 hSc hSo.isClosed_compl
    refine ⟨cls ⟨w, hw⟩, ?_⟩
    rw [pullback_cls]
    congr 1
    ext x
    show ((w (iC x) : Circle) : ℂ) = u x
    simp [hwdef, hiC]
  refine ⟨Module.Finite.of_surjective _ hsurj, ?_⟩
  have h := LinearMap.finrank_range_le (pullback iC)
  rwa [LinearMap.range_eq_top.2 hsurj, finrank_top] at h

end Bruschlinsky
