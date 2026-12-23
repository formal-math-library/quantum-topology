import Canon.Lemmas.Supergeometry.Line.Circle
import Canon.Lemmas.Supergeometry.Line.Flat
import Canon.Lemmas.Supergeometry.Line.Rigidity

/-!
# Odd coordinates of a whole family

Over parameters without odd coordinates the odd coordinate of a family of super Euclidean lines is
determined up to sign.  A family on which it can be chosen globally has the trivial spin structure.

## Main definitions

* `Supermanifold.LineFamily.IsOddCoordinate Y a`: the function `a` on all of `Y` is, near each point
  and up to sign, the odd coordinate of every chart.
* `Supermanifold.LineFamily.GlobalCoords.spinCircle`: the circles with both spin structures.

## Main results

* `Supermanifold.LineFamily.GlobalCoords.not_isOddCoordinate_quotient`: the odd coordinate does not
  descend to a quotient by isometries one of which changes its sign.
* `Supermanifold.LineFamily.GlobalCoords.isEmpty_globalCoords_flat`: a family whose monodromy
  changes the sign of the odd coordinate is no product.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

/-- The exterior algebra of zero is even. -/
theorem involute_of_eq_zero {n : ℕ} (hn : n = 0) (w : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    CliffordAlgebra.involute w = w := by
  subst hn
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => exact AlgHom.commutes _ r
  | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero]
  | mul a b ha hb => rw [map_mul, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]

/-- Odd functions vanish if there are no odd coordinates. -/
theorem eq_zero_of_odd {S : Supermanifold.{u}} (hS : S.oddDim = 0) {U : Opens S.space}
    {a : S.functions U} (ha : (S.functions U).parity a = -a) : a = 0 := by
  refine S.ext_chartEval fun x₀ x hx hxU => ?_
  have h := S.chartEval_parity x₀ hx hxU a
  rw [ha, map_neg, involute_of_eq_zero hS, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  rw [map_zero]
  exact (smul_eq_zero_iff_right two_ne_zero).1 h

/-- Near the point `y` the functions `a` and `b` are equal up to sign. -/
def EqUpToSignAt {M : Supermanifold.{u}} {U V : Opens M.space} (a : M.functions U)
    (b : M.functions V) (y : M.space) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ U) (h' : W ≤ V), y ∈ W ∧
    (M.restrict h a = M.restrict h' b ∨ M.restrict h a = -M.restrict h' b)

namespace EqUpToSignAt

variable {M N : Supermanifold.{u}} {U V V' : Opens M.space} {a : M.functions U} {b : M.functions V}
  {c : M.functions V'} {y : M.space}

theorem symm (h : EqUpToSignAt a b y) : EqUpToSignAt b a y := by
  obtain ⟨W, h, h', hy, e⟩ := h
  exact ⟨W, h', h, hy, e.imp Eq.symm fun e => (neg_eq_iff_eq_neg.2 e).symm⟩

theorem trans (h : EqUpToSignAt a b y) (k : EqUpToSignAt b c y) : EqUpToSignAt a c y := by
  obtain ⟨W, h, h', hy, e⟩ := h
  obtain ⟨W', k, k', hy', e'⟩ := k
  have hW : W ⊓ W' ≤ W := inf_le_left
  have hW' : W ⊓ W' ≤ W' := inf_le_right
  refine ⟨W ⊓ W', hW.trans h, hW'.trans k', ⟨hy, hy'⟩, ?_⟩
  rw [← M.restrict_restrict hW h, ← M.restrict_restrict hW' k']
  have e₁ : M.restrict hW (M.restrict h' b) = M.restrict hW' (M.restrict k b) :=
    (M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm
  rcases e with e | e <;> rcases e' with e' | e' <;> rw [e] <;>
    simp only [map_neg, e₁, e', neg_neg, true_or, or_true]

theorem restrict (hV : V ≤ U) (hy : y ∈ V) : EqUpToSignAt (M.restrict hV a) a y :=
  ⟨V, le_rfl, hV, hy, .inl (M.restrict_refl _ _)⟩

theorem pullback (f : Hom N M) {y : N.space} (h : EqUpToSignAt a b (f y)) :
    EqUpToSignAt (f.pullback U a) (f.pullback V b) y := by
  obtain ⟨W, h, h', hy, e⟩ := h
  refine ⟨Opens.comap f.toContinuousMap W, fun _ hx => h hx, fun _ hx => h' hx, hy, ?_⟩
  have e₁ := f.pullback_restrict h a
  have e₂ := f.pullback_restrict h' b
  exact e.imp (fun e => e₁.symm.trans ((congrArg (f.pullback W) e).trans e₂)) fun e =>
    e₁.symm.trans ((congrArg (f.pullback W) e).trans ((map_neg _ _).trans (congrArg _ e₂)))

end EqUpToSignAt

/-- Over parameters without odd coordinates, the odd coordinates of charts that are isometric at a
point agree near it up to sign. -/
theorem LineChart.IsometricAt.eqUpToSignAt {S M : Supermanifold.{u}} (hS : S.oddDim = 0)
    {p : Hom M S} {c c' : LineChart M} {y : M.space} (h : c.IsometricAt p c' y) :
    EqUpToSignAt c'.coords.odd c.coords.odd y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  obtain ⟨V', hV', hyV', hs⟩ := exists_restrict_eq_or g.oddIsometry.sign_mul_sign (hV hy)
  have hW : W ⊓ Opens.comap p.toContinuousMap V' ≤ W := inf_le_left
  have hW' : W ⊓ Opens.comap p.toContinuousMap V' ≤ Opens.comap p.toContinuousMap V' := inf_le_right
  have e₁ : M.restrict (hW.trans hc') c'.coords.odd =
      p.pullTo (hW.trans hV) g.sign * M.restrict (hW.trans hc) c.coords.odd := by
    have h : M.restrict hc' c'.coords.odd =
        p.pullTo hV g.translation + p.pullTo hV g.sign * M.restrict hc c.coords.odd :=
      congrArg LinePoint.odd e
    rw [show g.translation = 0 from eq_zero_of_odd hS g.oddIsometry.parity_translation, map_zero,
      zero_add] at h
    rw [← M.restrict_restrict hW hc', h, map_mul, M.restrict_restrict]
    exact congrArg (· * _) (M.restrict_restrict _ _ _)
  have e₂ : p.pullTo (hW.trans hV) g.sign = p.pullTo hW' (S.restrict hV' g.sign) :=
    congrArg (fun k : SuperCommAlgebra.Hom _ _ => k g.sign) (p.pullTo_comp_restrict hW' hV').symm
  refine ⟨_, hW.trans hc', hW.trans hc, ⟨hy, hyV'⟩, hs.imp (fun hs => ?_) fun hs => ?_⟩
  · rw [e₁, e₂, hs, map_one, one_mul]
  · rw [e₁, e₂, hs, map_neg, map_one, neg_one_mul]

namespace LineFamily

/-- The function `a` on all of the family is, near each point and up to sign, the odd coordinate of
every chart. -/
def IsOddCoordinate {S : Supermanifold.{u}} (Y : LineFamily S) (a : Y.total.functions ⊤) : Prop :=
  ∀ c ∈ Y.atlas, ∀ y ∈ c.domain, EqUpToSignAt a c.coords.odd y

section

variable {S S' : Supermanifold.{u}} {Y : LineFamily S} {Y' : LineFamily S'}

theorem GlobalCoords.isOddCoordinate (hS : S.oddDim = 0) (c : GlobalCoords Y) :
    Y.IsOddCoordinate c.coords.odd := fun d hd y hy =>
  (Y.isometricAt d hd _ c.mem_atlas y hy trivial).eqUpToSignAt hS

/-- Isometries pull odd coordinates back. -/
theorem IsOddCoordinate.pullback (hS : S'.oddDim = 0) {a : Y.total.functions ⊤}
    (ha : Y.IsOddCoordinate a) {f : Hom S' S} (φ : Isometry f Y' Y) :
    Y'.IsOddCoordinate (φ.map.onGlobal a) := fun c' hc' y hy => by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  have h₁ := (ha c hc _ hyc).pullback φ.map
  have h₂ := (φ.isometricAt c' hc' c hc y hy hyc).eqUpToSignAt hS
  exact (EqUpToSignAt.restrict (V := ⊤) _ trivial).trans (h₁.trans h₂)

end

variable {S S' : Supermanifold.{0}} {Y : LineFamily S'}

/-- On a connected family with global coordinates the odd coordinate is unique up to sign. -/
theorem GlobalCoords.eq_or_eq_neg [PreconnectedSpace Y.total.space] (c : GlobalCoords Y)
    {a : Y.total.functions ⊤} (ha : Y.IsOddCoordinate a) :
    a = c.coords.odd ∨ a = -c.coords.odd := by
  let U (b : Y.total.functions ⊤) : Set Y.total.space := {y | ∃ W : Opens Y.total.space,
    y ∈ W ∧ Y.total.restrict le_top a = Y.total.restrict (le_top : W ≤ ⊤) b}
  have hU (b) : IsOpen (U b) := isOpen_iff_forall_mem_open.2 fun y ⟨W, hy, e⟩ =>
    ⟨W, fun z hz => ⟨W, hz, e⟩, W.2, hy⟩
  have key (b) (h : univ ⊆ U b) : a = b := eq_of_locally_eq fun y _ => by
    obtain ⟨W, hy, e⟩ := h (mem_univ y)
    exact ⟨W, le_top, hy, e⟩
  refine (isPreconnected_univ.subset_or_subset (hU c.coords.odd) (hU (-c.coords.odd)) ?_ ?_).imp
    (key _) (key _)
  · refine disjoint_left.2 fun y ⟨W, hy, e⟩ ⟨W', hy', e'⟩ => ?_
    refine (Y.isOpenEmbedding _ c.mem_atlas).restrict_odd_ne_zero (le_top : W ⊓ W' ≤ ⊤) ⟨hy, hy'⟩ ?_
    have h₁ := congrArg (Y.total.restrict (inf_le_left : W ⊓ W' ≤ W)) e
    have h₂ := congrArg (Y.total.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
    rw [Y.total.restrict_restrict, Y.total.restrict_restrict] at h₁ h₂
    have h₃ := h₁.symm.trans h₂
    rw [map_neg, eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h₃
    exact (smul_eq_zero_iff_right two_ne_zero).1 h₃
  · intro y _
    obtain ⟨W, h, h', hy, e | e⟩ := ha _ c.mem_atlas y trivial
    · exact .inl ⟨W, hy, e⟩
    · exact .inr ⟨W, hy, e.trans (map_neg _ _).symm⟩

section Quotient

variable {G X : Type} [Group G] [TopologicalSpace X] [T2Space X] {d : Covering Y.total G X}
  {r : Hom S' S} {hr : ∀ s, ∃ V : Opens S'.space, s ∈ V ∧ r.IsOpenEmbeddingOn V}
  {hY : ∀ g, ∃ (b : Hom S' S') (φ : Isometry b Y Y), r.comp b = r ∧ φ.map = d.act g}

/-- An invariant odd coordinate descends to the quotient. -/
theorem exists_isOddCoordinate_quotient (hS : S'.oddDim = 0) {a : Y.total.functions ⊤}
    (ha : Y.IsOddCoordinate a) (h : ∀ g, (d.act g).onGlobal a = a) :
    ∃ b, (Y.quotient d r hr hY).IsOddCoordinate b := by
  obtain ⟨b, rfl⟩ := d.exists_onGlobal_eq h
  refine ⟨b, fun e he x hx => ?_⟩
  obtain ⟨y, rfl⟩ := d.surjective_proj x
  obtain ⟨e', he', hy⟩ := Y.exists_chart y
  obtain ⟨W, h, h', hyW, h₁⟩ : EqUpToSignAt (d.toQuotient.pullback ⊤ b)
      (d.toQuotient.pullback e.domain e.coords.odd) y :=
    (EqUpToSignAt.restrict (V := ⊤) _ trivial).symm.trans ((ha e' he' y hy).trans
      (((Y.toQuotient d r hr hY).isometricAt e' he' e he y hy hx).eqUpToSignAt hS).symm)
  rcases h₁ with h₁ | h₁
  · obtain ⟨V, k, k', hV, h₂⟩ := d.exists_restrict_eq h h' h₁ hyW
    exact ⟨V, k, k', hV, .inl h₂⟩
  · obtain ⟨V, k, k', hV, h₂⟩ := d.exists_restrict_eq (b := -e.coords.odd) h h' (h₁.trans
      ((map_neg _ _).symm.trans (congrArg _ (map_neg _ _).symm))) hyW
    exact ⟨V, k, k', hV, .inr (h₂.trans (map_neg _ _))⟩

/-- The odd coordinate does not descend to a quotient by isometries one of which changes its
sign. -/
theorem GlobalCoords.not_isOddCoordinate_quotient (hS : S'.oddDim = 0)
    [PreconnectedSpace Y.total.space] [Nonempty Y.total.space] (c : GlobalCoords Y) {g : G}
    (hg : (d.act g).onGlobal c.coords.odd = -c.coords.odd)
    (a : (Y.quotient d r hr hY).total.functions ⊤) :
    ¬ (Y.quotient d r hr hY).IsOddCoordinate a := by
  intro ha
  obtain ⟨b, h₁, h₂⟩ : ∃ b, (b = c.coords.odd ∨ b = -c.coords.odd) ∧ (d.act g).onGlobal b = b :=
    ⟨_, c.eq_or_eq_neg (ha.pullback hS (Y.toQuotient d r hr hY)), (onGlobal_comp _ _ _).symm.trans
      (congrArg (fun f : Hom _ _ => f.onGlobal a) (d.toQuotient_comp_act g))⟩
  have h₃ : c.coords.odd = 0 := by
    have h₃ : -c.coords.odd = c.coords.odd := by
      rcases h₁ with rfl | rfl
      · exact hg.symm.trans h₂
      · rw [map_neg, hg, neg_neg] at h₂
        exact h₂.symm
    rw [neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h₃
    exact (smul_eq_zero_iff_right two_ne_zero).1 h₃
  obtain ⟨y⟩ := ‹Nonempty Y.total.space›
  exact (Y.isOpenEmbedding _ c.mem_atlas).restrict_odd_ne_zero le_rfl (y := y) trivial
    ((congrArg _ h₃).trans (map_zero _))

end Quotient

namespace GlobalCoords

theorem connectedSpace [ConnectedSpace S'.space] (c : GlobalCoords Y) :
    ConnectedSpace Y.total.space :=
  c.homeomorph.symm.surjective.connectedSpace c.homeomorph.symm.continuous

theorem onGlobal_move_odd (c : GlobalCoords Y) (f : Hom S' S') (x : Multiplicative ℝ × ℤˣ) :
    (c.move c f (constantIsometry _ x)).onGlobal c.coords.odd =
      ((x.2 : ℤ) : Y.total.functions ⊤) * c.coords.odd := by
  have h := congrArg LinePoint.odd (c.coords_move c f (constantIsometry _ x))
  rw [constantIsometry_map] at h
  exact h.trans (zero_add _)

theorem length_constantIsometry_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) (s : S'.space) :
    0 < length (constantIsometry _ (.ofAdd ℓ, ε)) s :=
  hℓ.trans_eq ((S'.evalAt (⟨s, trivial⟩ : (⊤ : Opens S'.space))).commutes ℓ).symm

/-- The circles of length `ℓ`, with the odd coordinate multiplied by `ε` after one turn. -/
def spinCircle (c : GlobalCoords Y) {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) : LineFamily S' :=
  c.circle _ (length_constantIsometry_pos hℓ ε)

/-- Translations without sign do not change the odd coordinate. -/
theorem onGlobal_act_odd (c : GlobalCoords Y) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Multiplicative ℤ) :
    ((c.circleCovering _ (length_constantIsometry_pos hℓ 1)).act n).onGlobal c.coords.odd =
      c.coords.odd := by
  have h : constantIsometry (S'.functions ⊤) (.ofAdd ℓ, 1) ^ n.toAdd =
      constantIsometry _ (.ofAdd ℓ ^ n.toAdd, 1) :=
    (map_zpow _ _ _).symm.trans (congrArg _ (Prod.ext rfl (one_zpow _)))
  refine (congrArg (fun g => (c.move c (.id S') g).onGlobal c.coords.odd) h).trans ?_
  exact (c.onGlobal_move_odd _ _).trans ((congrArg (· * _) Int.cast_one).trans (one_mul _))

/-- The odd coordinate descends to the circles without sign. -/
theorem exists_isOddCoordinate_spinCircle (hS : S'.oddDim = 0) (c : GlobalCoords Y) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : ∃ a, (c.spinCircle hℓ 1).IsOddCoordinate a :=
  exists_isOddCoordinate_quotient (hr := fun _ => ⟨⊤, trivial, isOpenEmbeddingOn_id ⊤⟩)
    (d := c.circleCovering _ (length_constantIsometry_pos hℓ 1)) hS (c.isOddCoordinate hS)
    (c.onGlobal_act_odd hℓ)

/-- The odd coordinate does not descend to the circles with a sign. -/
theorem not_isOddCoordinate_spinCircle (hS : S'.oddDim = 0) [ConnectedSpace S'.space]
    (c : GlobalCoords Y) {ℓ : ℝ} (hℓ : 0 < ℓ) (a) : ¬ (c.spinCircle hℓ (-1)).IsOddCoordinate a := by
  have := c.connectedSpace
  refine c.not_isOddCoordinate_quotient (d := c.circleCovering _ (length_constantIsometry_pos hℓ _))
    (hr := fun _ => ⟨⊤, trivial, isOpenEmbeddingOn_id ⊤⟩) hS (g := .ofAdd 1) ?_ a
  refine (congrArg (fun g => (c.move c (.id S') g).onGlobal c.coords.odd) (zpow_one _)).trans ?_
  refine (c.onGlobal_move_odd _ _).trans ?_
  simp

/-- A family whose monodromy changes the sign of the odd coordinate is no product. -/
theorem isEmpty_globalCoords_flat (hS : S'.oddDim = 0) [ConnectedSpace S'.space]
    (c : GlobalCoords Y) {G X : Type} [Group G] [TopologicalSpace X] [T2Space X]
    (d : Covering S' G X) {χ : G →* ℤˣ} {g : G} (hg : χ g = -1) :
    IsEmpty (GlobalCoords (c.flat d χ)) := by
  have := c.connectedSpace
  refine ⟨fun k => c.not_isOddCoordinate_quotient (d := c.flatCovering d χ) (r := d.toQuotient)
    (hr := fun s => ?_) hS (g := g) ?_ _ (isOddCoordinate (S := d.quotient) hS k)⟩
  · obtain ⟨U, hs, hU⟩ := d.exists_small s
    exact ⟨U, hs, d.isOpenEmbeddingOn hU⟩
  · refine (c.onGlobal_move_odd _ _).trans ?_
    simp [hg]

end GlobalCoords

end LineFamily

end Supermanifold

end
