import Canon.Lemmas.Supergeometry.Line.CoreGerm
import Canon.Lemmas.Supergeometry.Line.DiracOperator
import Canon.Lemmas.Supergeometry.Line.PartOfLine
import Canon.Lemmas.Supergeometry.Line.PointSpinor
import Canon.Lemmas.Supergeometry.Line.Spin

/-!
# Harmonic spinors on an interval

## Main definitions

* `Supermanifold.pointInterval`: the intervals over the point.

## Main results

* `Supermanifold.exists_coefficient`: harmonic spinors on an interval have a constant coefficient.
* `Supermanifold.isPullback_outgoing_pointInterval`, `isPullback_incoming_pointInterval`: the values
  of a spinor at the ends.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

open LineFamily (productCoords)

variable {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ)

/-- The interval of length `ℓ` over the point, with the odd coordinate multiplied by `ε` at the
incoming end. -/
def pointInterval : LineBordism pointObject pointObject :=
  interval (p := 0) (q := 0) (W := ⊤) (g := constantIsometry _ (.ofAdd ℓ, ε)) fun _ =>
    hℓ.trans_eq (AlgHom.commutes _ ℓ).symm

/-- The point of the line with time `t`. -/
def timePoint (t : ℝ) : pointObject.total.space :=
  (⟨(initialLast 0).symm (0, t), trivial⟩ : overOpens (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))

theorem continuous_timePoint : Continuous timePoint :=
  ((initialLast 0).symm.continuous.comp (by fun_prop)).subtype_mk _

theorem timePoint_lineTime (y : overOpens (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) :
    timePoint (lineTime y) = y :=
  Subtype.ext ((initialLast 0).symm_apply_eq.2 (Prod.ext
    (WithLp.ofLp_injective 2 (funext fun i : Fin 0 => i.elim0)) rfl))

theorem lineTime_timePoint (t : ℝ) :
    lineTime (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) (timePoint t) = t :=
  congrArg Prod.snd ((initialLast 0).apply_symm_apply (0, t))

theorem timePoint_mem_core {t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    timePoint t ∈ (pointInterval hℓ ε).core := by
  refine (mem_core_interval (q := 0) (W := ⊤) _).2 ?_
  rw [lineTime_timePoint]
  exact ⟨ht.1, ht.2.trans_eq (AlgHom.commutes _ ℓ).symm⟩

include hℓ in
/-- The coefficient of a harmonic spinor is the same at all points of an interval. -/
theorem exists_coefficient {U : Opens pointObject.total.space}
    (hU : ∀ t ∈ Icc 0 ℓ, timePoint t ∈ U)
    {b : pointObject.total.functions U} (hb : b ∈ harmonicSpinors pointObject.toLineFamily U) :
    ∃ r, ∀ t ∈ Icc 0 ℓ, IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd (timePoint t) r := by
  have hc := (productCoords (p := 0) 0 ⊤).mem_atlas
  choose F hF using fun t : Icc 0 ℓ => exists_isMultipleAt rfl hb hc trivial (hU t t.2)
  have hF' : IsLocallyConstant F := (IsLocallyConstant.iff_exists_open F).2 fun t => by
    obtain ⟨W, h₁, h₂, hW, e⟩ := hF t
    refine ⟨_, W.2.preimage (continuous_timePoint.comp continuous_subtype_val), hW,
      fun t' ht' => ?_⟩
    exact (pointObject.isOpenEmbedding _ hc).eq_of_isMultipleAt (hF t') ⟨W, h₁, h₂, ht', e⟩
  have : PreconnectedSpace (Icc 0 ℓ) := Subtype.preconnectedSpace isPreconnected_Icc
  exact ⟨F ⟨0, le_rfl, hℓ⟩, fun t ht => hF'.apply_eq_of_preconnectedSpace ⟨t, ht⟩ _ ▸ hF ⟨t, ht⟩⟩

/-- On a space with one point functions with the same coefficient are equal. -/
theorem IsMultipleAt.eq_of_subsingleton {M : Supermanifold.{0}} [Subsingleton M.space]
    {a b : M.functions ⊤} {V : Opens M.space} {θ : M.functions V} {x : M.space} {r : ℝ}
    (h : IsMultipleAt a θ x r) (h' : IsMultipleAt b θ x r) : a = b := by
  obtain ⟨W, hW, hV, hx, e⟩ := h
  obtain ⟨W', hW', hV', hx', e'⟩ := h'
  obtain rfl : W = ⊤ := top_unique fun y _ => Subsingleton.elim x y ▸ hx
  obtain rfl : W' = ⊤ := top_unique fun y _ => Subsingleton.elim x y ▸ hx'
  rw [← M.restrict_refl ⊤ a, e, ← e', M.restrict_refl]

/-- The value of a harmonic spinor at an end of an interval. -/
theorem isPullback_pointSpinor {U : Opens pointObject.total.space}
    {b : pointObject.total.functions U} {f : Hom pointObject.total pointObject.total} {δ r : ℝ}
    (hf : f.onGlobal (productCoords (p := 0) 0 ⊤).coords.odd =
      δ • (productCoords (p := 0) 0 ⊤).coords.odd)
    (hr : IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd (f (pointObject.incl default)) r)
    {B : Set pointObject.total.space} {h} :
    Germ.IsPullback (Quot.mk _ ⟨.ofHom (f.comp pointObject.incl), h⟩ : Germ univ B) b
      (pointSpinor (r * δ)).1 := by
  have hU' : ⊤ ≤ Opens.comap (f.comp pointObject.incl).toContinuousMap U := fun y _ => by
    obtain ⟨_, hU, _, hW, _⟩ := hr
    obtain rfl := Subsingleton.elim default y
    exact hU hW
  let θ := (productCoords (p := 0) 0 ⊤).coords.odd
  have e : pointObject.core.restrict hU' ((f.comp pointObject.incl).pullback U b) =
      (pointSpinor (r * δ)).1 := by
    refine IsMultipleAt.eq_of_subsingleton (θ := pointObject.incl.pullback ⊤ θ) (x := default)
      (r := r * δ) ?_ ((isMultipleAt_pointSpinor_iff (productCoords (p := 0) 0 ⊤).mem_atlas
        trivial).2 rfl)
    have hθ : IsMultipleAt (f.pullback ⊤ θ) θ (pointObject.incl default) δ :=
      ⟨⊤, fun _ _ => trivial, le_rfl, trivial, hf.trans
        (congrArg (δ • ·) (pointObject.total.restrict_refl ⊤ θ).symm)⟩
    obtain ⟨W, h₁, h₂, hW, e⟩ := ((hr.pullback f).trans hθ).pullback pointObject.incl
    exact ⟨W, le_top, h₂, hW, (pointObject.core.restrict_restrict _ _ _).trans e⟩
  exact e ▸ Germ.isPullback_ofHom hU' b

theorem incl_default : pointObject.incl default = timePoint 0 :=
  Subtype.ext (zeroIncl_apply (q := 0) (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    (mem_overOpens 0) _)

variable {U : Opens pointObject.total.space} {b : pointObject.total.functions U} {r : ℝ}

/-- The value of a spinor at the outgoing end of an interval. -/
theorem isPullback_outgoing_pointInterval
    (hr : IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd (timePoint 0) r) :
    ((pointInterval hℓ ε).outgoing.comp pointObject.inclGerm).IsPullback b (pointSpinor r).1 := by
  have hsub : range pointObject.incl ⊆ (pointInterval hℓ ε).core := by
    rintro _ ⟨y, rfl⟩
    exact Subsingleton.elim default y ▸ incl_default ▸ timePoint_mem_core hℓ ε ⟨le_rfl, hℓ⟩
  refine (Germ.isPullback_ofSubset_comp hsub).2 ?_
  have h := isPullback_pointSpinor (f := .id pointObject.total) (δ := 1)
    (B := range pointObject.incl)
    (h := ⟨fun _ _ => trivial, by rintro _ ⟨x, -, rfl⟩; exact ⟨x.1, rfl⟩⟩) (b := b) (r := r)
    ((pointObject.total.restrict_refl _ _).trans (one_smul ℝ _).symm) (incl_default ▸ hr)
  rwa [mul_one] at h

/-- The value of a spinor at the incoming end of an interval. -/
theorem isPullback_incoming_pointInterval
    (hr : IsMultipleAt b (productCoords (p := 0) 0 ⊤).coords.odd (timePoint ℓ) r) :
    ((pointInterval hℓ ε).incoming.comp pointObject.inclGerm).IsPullback b
      (pointSpinor (r * (ε : ℤ))).1 := by
  let g := constantIsometry ((superDomain 0 0 ⊤).functions ⊤) (.ofAdd ℓ, ε)
  have hg : move g (pointObject.incl default) = timePoint ℓ := by
    refine (timePoint_lineTime _).symm.trans (congrArg timePoint ?_)
    refine (lineTime_move g _).trans ((congrArg₂ (· + ·) (AlgHom.commutes _ ℓ) ?_).trans
      (add_zero ℓ))
    exact (congrArg (lineTime (W := ⊤)) incl_default).trans (lineTime_timePoint 0)
  let φ := LocalHom.ofHom ((move g).comp pointObject.incl)
  have hφ : univ ⊆ (φ.domain : Set pointObject.core.space) ∧
      φ.image univ ⊆ (pointInterval hℓ ε).core := by
    refine ⟨fun _ _ => trivial, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    have hx : move g (pointObject.incl x.1) = timePoint ℓ := Subsingleton.elim default x.1 ▸ hg
    exact hx ▸ timePoint_mem_core hℓ ε ⟨hℓ, le_rfl⟩
  refine (congrArg (fun φ => Germ.IsPullback φ b _) (Quot.sound (b := ⟨φ, hφ⟩)
    (agreeNear_ofHom_comp (g := move g) rfl univ))).mpr (isPullback_pointSpinor ?_ (hg ▸ hr))
  exact (LineFamily.GlobalCoords.onGlobal_move_odd (productCoords (p := 0) 0 ⊤) (.id _)
    (.ofAdd ℓ, ε)).trans ((Int.cast_smul_eq_zsmul ℝ _ _).trans (zsmul_eq_mul _ _)).symm

/-- The multiples of the odd coordinate are harmonic spinors on an interval. -/
theorem exists_mem_harmonicSpinors_pointInterval (r : ℝ) :
    ∃ b ∈ harmonicSpinors (pointInterval hℓ ε).family ⊤,
      ((pointInterval hℓ ε).outgoing.comp pointObject.inclGerm).IsPullback b (pointSpinor r).1 ∧
      ((pointInterval hℓ ε).incoming.comp pointObject.inclGerm).IsPullback b
        (pointSpinor (r * (ε : ℤ))).1 := by
  have hr (y : pointObject.total.space) : IsMultipleAt
      (r • (productCoords (p := 0) 0 ⊤).coords.odd) (productCoords (p := 0) 0 ⊤).coords.odd y r :=
    ⟨⊤, le_rfl, le_rfl, trivial, map_smul _ _ _⟩
  refine ⟨_, ?_, isPullback_outgoing_pointInterval hℓ ε (hr _),
    isPullback_incoming_pointInterval hℓ ε (hr _)⟩
  refine mem_harmonicSpinors_of_forall ?_
  rintro _ rfl y - -
  exact ⟨_, hr y⟩

end Supermanifold

end
