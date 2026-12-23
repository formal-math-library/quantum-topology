import Canon.Lemmas.Supergeometry.Fock.Bordism
import Canon.Lemmas.Supergeometry.Line.CoreComponents
import Canon.Lemmas.Supergeometry.Line.SpinFibre

/-!
# The components of the spin double cover of a bordism

## Main definitions

* `Supermanifold.LineObject.points`, `Supermanifold.LineBordism.pieces`: the components of the spin
  double covers of objects and bordisms over a parameter.

## Main results

* `Supermanifold.LineBordism.isEnds`: a component that has an end has exactly two.
-/

open TopologicalSpace Set Filter Topology FurtherTheory

noncomputable section

theorem Fock.isEnds_of_surjective {X E P : Type*} [InvolutiveNeg X] [InvolutiveNeg E] {x : E → X}
    {τ : E → ℝ} {m : P → E} {z : P → X} {u : P → ℤˣ} (hm : Function.Surjective m)
    (hx : ∀ a, x (m a) = z a) (hτ : ∀ a, τ (m a) = (u a : ℤ)) (hx' : ∀ e, x (-e) = -x e)
    (hτ' : ∀ e, τ (-e) = τ e) (h : ∀ a, (∀ a', z a' = z a → a' = a ∨ u a' = -u a) ∧
      ∃ a', z a' = z a ∧ u a' = -u a) : IsEnds x τ := by
  refine ⟨hx', hτ', hm.forall.2 fun a => ?_, hm.forall.2 fun a => hm.forall.2 fun a' e => ?_,
    hm.forall.2 fun a => ?_⟩
  · rw [hτ, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · rw [hx, hx] at e
    refine ((h a).1 a' e.symm).imp (congrArg m ·.symm) fun e => ?_
    rw [hτ, hτ, e, Units.val_neg, Int.cast_neg]
  · obtain ⟨a', e, e'⟩ := (h a).2
    exact ⟨m a', by rw [hx, hx, e], by rw [hτ, hτ, e', Units.val_neg, Int.cast_neg]⟩

namespace Supermanifold

attribute [local instance] Fock.sumNeg

variable {S S' S'' : Supermanifold.{0}}

namespace LineFamily

variable {Y'' : LineFamily S''} {Y' : LineFamily S'} {Y : LineFamily S} {A'' : Set Y''.total.space}
  {A' : Set Y'.total.space} {A : Set Y.total.space} {f : Hom S' S} {φ : Germ A' A}

variable (Y A) in
/-- The components of the spin double cover over a parameter. -/
abbrev SpinComponents (s : S.space) : Type := FibreComponents (Y.spinProj A) s

/-- The exchange of the sheets. -/
instance (s : S.space) : InvolutiveNeg (Y.SpinComponents A s) where
  neg := mapFibre (p' := Y.spinProj A) (p := Y.spinProj A) (f := id) continuous_neg (fun _ => rfl) s
  neg_neg c := by
    obtain ⟨a, ha, rfl⟩ := exists_fibreComponent_eq c
    exact congrArg ConnectedComponents.mk (Subtype.ext (neg_neg a))

/-- The map of the components that belongs to the germ of an isometry. -/
def spinMap (hφ : IsIsometricGerm f Y' Y φ) (t : S'.space) :
    Y'.SpinComponents A' t → Y.SpinComponents A (f t) :=
  mapFibre (Spin.continuous_map hφ) (fun a => hφ.proj_toFun a.point) t

end LineFamily

open LineFamily

theorem LineObject.isFibrewiseConnected_core (Y : LineObject S) :
    IsFibrewiseConnected fun y : range Y.incl => Y.proj y.1 :=
  LineBordism.core_refl Y ▸ Y.refl.isFibrewiseConnected

theorem LineObject.isProperMap_proj_core (Y : LineObject S) :
    IsProperMap fun y : range Y.incl => Y.proj y.1 :=
  LineBordism.core_refl Y ▸ Y.refl.isProperMap_core

/-- The components of the spin double cover of the core of an object over a parameter, with the
direction of the time. -/
def LineObject.points (Y : LineObject S) (s : S.space) : Fock.Points.{0} where
  Point := Y.SpinComponents (range Y.incl) s
  finitePoint := finite_fibreComponents (Spin.isFibrewiseConnected Y.isFibrewiseConnected_core)
    (Spin.isProperMap_proj Y.isProperMap_proj_core) s
  sign p := ((Continuous.connectedComponentsLift (f := fun a : Y.spinProj (range Y.incl) ⁻¹' {s} =>
    Y.direction a.1.point) (Y.continuous_direction.comp
      (Spin.continuous_point.comp continuous_subtype_val)) p : ℤˣ) : ℤ)

namespace LineBordism

variable {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁)

theorem isIsometric_incoming : IsIsometricGerm (.id S) Y₀.toLineFamily B.family B.incoming :=
  ⟨_, rfl, B.isIsometry_source⟩

theorem isIsometric_outgoing : IsIsometricGerm (.id S) Y₁.toLineFamily B.family B.outgoing :=
  ⟨_, rfl, B.isIsometry_target⟩

/-- The points of the spin double covers of the ends of a bordism over a parameter. -/
abbrev SpinEnds (Y₀ Y₁ : LineObject S) (s : S.space) : Type :=
  (Y₀.spinProj (range Y₀.incl) ⁻¹' {s}) ⊕ (Y₁.spinProj (range Y₁.incl) ⁻¹' {s})

/-- The point below, of one of the ends. -/
def SpinEnds.point {s : S.space} : SpinEnds Y₀ Y₁ s → range Y₀.incl ⊕ range Y₁.incl :=
  Sum.map (fun a => a.1.point) fun a => a.1.point

/-- The point of the spin double cover of a bordism at a point of that of one of its ends. -/
def spinEnd {s : S.space} : SpinEnds Y₀ Y₁ s → B.family.spinProj B.core ⁻¹' {s} :=
  Sum.elim (fun a => ⟨Spin.map B.isIsometric_incoming a.1,
      (B.isIsometric_incoming.proj_toFun a.1.point).trans a.2⟩)
    fun a => ⟨Spin.map B.isIsometric_outgoing a.1,
      (B.isIsometric_outgoing.proj_toFun a.1.point).trans a.2⟩

variable {s : S.space}

theorem point_spinEnd (a : SpinEnds Y₀ Y₁ s) : (B.spinEnd a).1.point = B.endPoint a.point := by
  rcases a with a | a <;> rfl

theorem exists_spinEnd_eq {b : B.family.spinProj B.core ⁻¹' {s}}
    {e : range Y₀.incl ⊕ range Y₁.incl} (h : b.1.point = B.endPoint e) :
    ∃ a : SpinEnds Y₀ Y₁ s, a.point = e ∧ B.spinEnd a = b := by
  rcases e with y | y
  · obtain ⟨a, rfl, e⟩ := Spin.exists_map_eq B.isIsometric_incoming h
    exact ⟨.inl ⟨a, (B.isIsometric_incoming.proj_toFun a.point).symm.trans
      ((congrArg (B.family.spinProj B.core) e).trans b.2)⟩, rfl, Subtype.ext e⟩
  · obtain ⟨a, rfl, e⟩ := Spin.exists_map_eq B.isIsometric_outgoing h
    exact ⟨.inr ⟨a, (B.isIsometric_outgoing.proj_toFun a.point).symm.trans
      ((congrArg (B.family.spinProj B.core) e).trans b.2)⟩, rfl, Subtype.ext e⟩

theorem spinEnd_injective {a a' : SpinEnds Y₀ Y₁ s} (h : a.point = a'.point)
    (h' : B.spinEnd a = B.spinEnd a') : a = a' := by
  have key : ∀ {Y : LineObject S} {φ : Germ (range Y.incl) B.core}
      (hφ : IsIsometricGerm (.id S) Y.toLineFamily B.family φ) {b b' : Y.Spin (range Y.incl)},
      b.point = b'.point → Spin.map hφ b = Spin.map hφ b' → b = b' := by
    intro Y φ hφ b b' h e
    refine (Spin.point_eq_iff.1 h).resolve_right ?_
    rintro rfl
    exact Spin.neg_ne_self _ ((Spin.map_neg hφ b').symm.trans e)
  rcases a with a | a <;> rcases a' with a' | a'
  · exact congrArg _ (Subtype.ext (key B.isIsometric_incoming (Sum.inl_injective h)
      (congrArg Subtype.val h')))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · exact congrArg _ (Subtype.ext (key B.isIsometric_outgoing (Sum.inr_injective h)
      (congrArg Subtype.val h')))

/-- A component of the spin double cover of a bordism over a parameter that has an end has exactly
two, and these have opposite signs. -/
theorem exists_other_spinEnd (a : SpinEnds Y₀ Y₁ s) :
    (∀ a' : SpinEnds Y₀ Y₁ s, ConnectedComponents.mk (B.spinEnd a') =
      ConnectedComponents.mk (B.spinEnd a) →
        a' = a ∨ endSign Y₀ Y₁ a'.point = -endSign Y₀ Y₁ a.point) ∧
      ∃ a' : SpinEnds Y₀ Y₁ s, ConnectedComponents.mk (B.spinEnd a') =
        ConnectedComponents.mk (B.spinEnd a) ∧
          endSign Y₀ Y₁ a'.point = -endSign Y₀ Y₁ a.point := by
  have hj := isEmbedding_spinIncl (Y := B.family) B.isClosed_core s
  simp only [hj.isInducing.connectedComponents_mk_eq_iff]
  have : CompactSpace (B.family.spinProj B.core ⁻¹' {s}) := isCompact_iff_compactSpace.1
    ((Spin.isProperMap_proj B.isProperMap_core).isCompact_preimage isCompact_singleton)
  have hp (a : B.family.spinProj univ ⁻¹' {s}) := (B.family.continuous_spin.comp
    continuous_subtype_val).continuousAt (x := a)
  refine (B.family.timeAtlas s).exists_other_end (x := fun a => spinIncl B.core s (B.spinEnd a))
    (τ := fun a => endSign Y₀ Y₁ a.point) (isCompact_range hj.continuous) (fun a => ⟨_, rfl⟩)
    (fun a => ?_) ?_ (fun a a' e h => ?_) a
  · obtain ⟨e, ⟨c, hc, he⟩, ha⟩ :=
      (B.family.timeAtlas s).exists_mem (spinIncl B.core s (B.spinEnd a))
    have hx : (spinIncl B.core s (B.spinEnd a)).1.point.1 = (B.endPoint a.point).1 :=
      congrArg Subtype.val (B.point_spinEnd a)
    have h := B.eventually_le a.point hc (hx ▸ (he _ ha).1)
    rw [← hx] at h
    refine ⟨e, ⟨c, hc, he⟩, ha, ?_⟩
    filter_upwards [(hp _).eventually h, e.open_source.mem_nhds ha] with z hz hz' hzK
    rw [(he z hz').2, (he _ ha).2]
    exact hz (z.2.trans (B.spinEnd a).2.symm) (mem_range_spinIncl.1 hzK)
  · rintro _ ⟨b, rfl⟩ ε hε
    obtain ⟨e, ⟨c, hc, he⟩, hb⟩ := (B.family.timeAtlas s).exists_mem (spinIncl B.core s b)
    have h := B.eventually_mem_core b.1.point.2 hc (he _ hb).1 ε fun e he => by
      obtain ⟨a, rfl, h⟩ := B.exists_spinEnd_eq (b := b) (Subtype.ext he.symm)
      exact hε a (congrArg _ h)
    refine ⟨e, ⟨c, hc, he⟩, hb, ?_⟩
    filter_upwards [(hp _).eventually h, e.open_source.mem_nhds hb] with z hz hz' hzε
    rw [(he z hz').2, (he _ hb).2] at hzε
    exact mem_range_spinIncl.2 (hz (z.2.trans b.2.symm) hzε)
  · have e' := hj.injective e
    exact B.spinEnd_injective (B.eq_of_endPoint_eq ((B.point_spinEnd a).symm.trans
      ((congrArg (fun b => b.1.point) e').trans (B.point_spinEnd a'))) h) e'

/-- Each component of the spin double cover of a bordism over a parameter either has no end or
exactly two, at one of which the time begins while it stops at the other. -/
theorem isEnds (s : S.space) : Fock.IsEnds
    (Sum.elim (spinMap B.isIsometric_incoming s : (Y₀.points s).Point → _)
      (spinMap B.isIsometric_outgoing s : (Y₁.points s).Point → B.family.SpinComponents B.core s))
    (Sum.elim (fun p => -(Y₀.points s).sign p) (Y₁.points s).sign) := by
  refine Fock.isEnds_of_surjective (m := Sum.map ConnectedComponents.mk ConnectedComponents.mk)
    (z := fun a : SpinEnds Y₀ Y₁ s => ConnectedComponents.mk (B.spinEnd a))
    (u := fun a => endSign Y₀ Y₁ (SpinEnds.point a))
    (ConnectedComponents.surjective_coe.sumMap ConnectedComponents.surjective_coe)
    ?_ ?_ ?_ ?_ B.exists_other_spinEnd
  · rintro (a | a) <;> rfl
  · rintro (a | a)
    exacts [(Int.cast_neg _).symm, rfl]
  · rintro (p | p) <;> obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe p
    exacts [congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_neg B.isIsometric_incoming a.1)),
      congrArg ConnectedComponents.mk (Subtype.ext (Spin.map_neg B.isIsometric_outgoing a.1))]
  · rintro (p | p) <;> obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe p <;> rfl

/-- The components of the spin double cover of a bordism over a parameter. -/
def pieces (s : S.space) : Fock.Bordism (Y₀.points s) (Y₁.points s) where
  Piece := B.family.SpinComponents B.core s
  finitePiece := finite_fibreComponents (Spin.isFibrewiseConnected B.isFibrewiseConnected)
    (Spin.isProperMap_proj B.isProperMap_core) s
  source := spinMap B.isIsometric_incoming s
  target := spinMap B.isIsometric_outgoing s
  isEnds := B.isEnds s

end LineBordism

end Supermanifold

end
