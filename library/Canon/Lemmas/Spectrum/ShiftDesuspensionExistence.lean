import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Mathlib.Topology.CompactOpen

/-!
# Shift desuspensions exist

For every indexing set, in particular on an infinite-dimensional universe, every indexing space `V`
and every based space `X`, the shift desuspension `Σ_V X` exists: it is the spectrification of the
prespectrum whose level at `W` is `S^{W - V} ∧ X` when `V ≤ W` and a point otherwise.

## Main results

* `CoordinateFree.FreeShift.freePrespectrum`: the prespectrum `W ↦ S^{W - V} ∧ X`.
* `CoordinateFree.ShiftDesuspension.ofSpectrification`: a shift desuspension of `X` at `V`.
* `CoordinateFree.nonempty_shiftDesuspension`: the shift desuspension exists.
* `CoordinateFree.ShiftDesuspension.unit_ne_base`: over every `W ≥ V` the points of
  `S^{W - V} ∧ X` other than the base point are not sent to the base point of `(Σ_V X)_W`.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U} (V : A)
  {X : Type u} [TopologicalSpace X] (x₀ : X)

namespace FreeShift

/-- The points of the level at `W` of the free prespectrum, before the wedge is collapsed. -/
abbrev FreeLevelCover (W : A) (X : Type u) : Type u :=
  {_p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X // V.1 ≤ W.1} ⊕ PUnit.{u + 1}

/-- A point of the cover is sent to the base point. -/
def IsWedge (W : A) : FreeLevelCover V W X → Prop
  | .inl p => p.1.1 = ∞ ∨ p.1.2 = x₀
  | .inr _ => True

/-- The wedge is one class. -/
def freeLevelSetoid (W : A) : Setoid (FreeLevelCover V W X) where
  r a b := a = b ∨ (IsWedge V x₀ W a ∧ IsWedge V x₀ W b)
  iseqv :=
    ⟨fun _ => .inl rfl,
      fun {_ _} h => h.elim (fun e => .inl e.symm) fun h => .inr h.symm,
      fun {_ _ _} h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact .inr h
          · exact .inr ⟨h.1, h'.2⟩⟩

/-- The level `S^{W - V} ∧ X` at `W` of the free prespectrum: a point unless `V ≤ W`. -/
abbrev FreeLevel (W : A) : Type u := Quotient (freeLevelSetoid V x₀ W)

/-- The structure map on the cover. -/
def freePushCover {W W' : A} (h : W.1 ≤ W'.1) :
    FreeLevelCover V W X × OnePoint ↥(W'.1 ⊓ W.1ᗮ) → FreeLevelCover V W' X
  | (.inl p, a) => .inl ⟨(join (complementAdd p.2 h) (p.1.1, a), p.1.2), p.2.trans h⟩
  | (.inr _, _) => .inr PUnit.unit

omit [TopologicalSpace X] in
theorem isWedge_freePushCover {W W' : A} (h : W.1 ≤ W'.1) {c : FreeLevelCover V W X}
    (hc : IsWedge V x₀ W c) (a : OnePoint ↥(W'.1 ⊓ W.1ᗮ)) :
    IsWedge V x₀ W' (freePushCover V h (c, a)) := by
  rcases c with ⟨⟨p, x⟩, hp⟩ | _
  · rcases hc with hp' | hx
    · obtain rfl : p = ∞ := hp'
      exact .inl (join_infty_left _ a)
    · exact .inr hx
  · trivial

theorem continuous_freePushCover {W W' : A} (h : W.1 ≤ W'.1) :
    Continuous (freePushCover (X := X) V h) := by
  by_cases hVW : V.1 ≤ W.1
  · have hl : Continuous fun q : {_p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X // V.1 ≤ W.1} ×
        OnePoint ↥(W'.1 ⊓ W.1ᗮ) =>
        (Sum.inl ⟨(join (complementAdd hVW h) (q.1.1.1, q.2), q.1.1.2), hVW.trans h⟩ :
          FreeLevelCover V W' X) :=
      continuous_inl.comp ((((join (complementAdd hVW h)).continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _)
    refine ((hl.sumElim (continuous_const (y := Sum.inr PUnit.unit))).comp
      Homeomorph.sumProdDistrib.continuous).congr fun q => ?_
    obtain ⟨p | _, a⟩ := q <;> rfl
  · have : IsEmpty {_p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X // V.1 ≤ W.1} := ⟨fun p => hVW p.2⟩
    refine (continuous_const (y := Sum.inr PUnit.unit)).congr fun q => ?_
    obtain ⟨p | _, a⟩ := q
    · exact isEmptyElim p
    · rfl

/-- The structure map of the free prespectrum. -/
def freePush {W W' : A} (h : W.1 ≤ W'.1)
    (q : FreeLevel V x₀ W × OnePoint ↥(W'.1 ⊓ W.1ᗮ)) : FreeLevel V x₀ W' :=
  Quotient.liftOn q.1 (fun c => Quotient.mk _ (freePushCover V h (c, q.2))) fun _ _ hc => by
    rcases hc with rfl | ⟨ha, hb⟩
    · rfl
    · exact Quotient.sound (.inr ⟨isWedge_freePushCover V x₀ h ha _,
        isWedge_freePushCover V x₀ h hb _⟩)

theorem continuous_freePush {W W' : A} (h : W.1 ≤ W'.1) :
    Continuous (freePush V x₀ h) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_left
    (continuous_quotient_mk'.comp (continuous_freePushCover V h))

/-- The free prespectrum on `X` at `V`: `W ↦ S^{W - V} ∧ X` for `V ≤ W`, and a point otherwise. -/
def freePrespectrum : Prespectrum.{u, u} A where
  space := FreeLevel V x₀
  base _ := Quotient.mk _ (.inr PUnit.unit)
  structureMap W W' h := ⟨freePush V x₀ h, continuous_freePush V x₀ h⟩
  structureMap_base W W' h a := rfl
  structureMap_infty W W' h q := by
    induction q using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨⟨p, x⟩, hp⟩ | _
      · exact Quotient.sound (.inr ⟨.inl (join_infty_right _ p), trivial⟩)
      · rfl
  structureMap_self W q := by
    induction q using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨⟨p, x⟩, hp⟩ | _
      · refine congrArg (fun p' => Quotient.mk (freeLevelSetoid V x₀ W) (.inl ⟨(p', x), hp⟩)) ?_
        induction p using OnePoint.rec with
        | infty => exact join_infty_left _ _
        | coe p => exact congrArg OnePoint.some (Subtype.ext (add_zero p.1))
      · rfl
  structureMap_trans W₁ W₂ W₃ h₁₂ h₂₃ q a b := by
    induction q using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨⟨p, x⟩, hp⟩ | _
      · refine congrArg (fun p' => Quotient.mk (freeLevelSetoid V x₀ W₃)
          (.inl ⟨(p', x), hp.trans (h₁₂.trans h₂₃)⟩)) ?_
        induction p using OnePoint.rec with
        | infty => simp
        | coe p => exact congrArg OnePoint.some (Subtype.ext (add_assoc p.1 a.1 b.1))
      · rfl

variable {V x₀}

/-- The map of prespectra out of the free prespectrum given by a map `(Σ_V X)_pre → Y`. -/
def freeDesc {Y : Prespectrum.{u, u} A} (g : ShiftDesuspensionHom V x₀ Y) :
    freePrespectrum V x₀ ⟶ Y where
  map W := ⟨Quotient.lift (Sum.elim (fun p => g.map W p.2 p.1) fun _ => Y.base W) fun a b hab => by
      have key : ∀ c, IsWedge V x₀ W c →
          Sum.elim (fun p : {_p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X // V.1 ≤ W.1} => g.map W p.2 p.1)
            (fun _ => Y.base W) c = Y.base W := by
        rintro (⟨⟨p, x⟩, hp⟩ | _) hc
        · rcases hc with h | h
          · obtain rfl : p = ∞ := h
            exact g.map_infty W hp x
          · obtain rfl : x = x₀ := h
            exact g.map_base W hp p
        · rfl
      rcases hab with rfl | ⟨ha, hb⟩
      · rfl
      · rw [key a ha, key b hb],
    by
      refine Continuous.quotient_lift (Continuous.sumElim ?_ continuous_const) _
      by_cases hVW : V.1 ≤ W.1
      · exact ((g.map W hVW).continuous.comp continuous_subtype_val).congr fun p => rfl
      · have : IsEmpty {_p : OnePoint ↥(W.1 ⊓ V.1ᗮ) × X // V.1 ≤ W.1} := ⟨fun p => hVW p.2⟩
        exact continuous_of_discreteTopology⟩
  map_base _ := rfl
  map_structureMap W W' h q := by
    obtain ⟨q, a⟩ := q
    induction q using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨⟨p, x⟩, hp⟩ | _
      · show g.map W' (hp.trans h) (join (complementAdd hp h) (p, a), x) =
          Y.structureMap W W' h (g.map W hp (p, x), a)
        induction a using OnePoint.rec with
        | infty => rw [join_infty_right, g.map_infty, Y.structureMap_infty]
        | coe a =>
          induction p using OnePoint.rec with
          | infty => rw [join_infty_left, g.map_infty, g.map_infty, Y.structureMap_base]
          | coe p => exact g.map_structureMap W W' hp h p a x
      · exact (Y.structureMap_base W W' h a).symm

variable (V x₀)

/-- The universal map `(Σ_V X)_pre → freePrespectrum V x₀`. -/
def freeUnit : ShiftDesuspensionHom V x₀ (freePrespectrum V x₀) where
  map _ h := ⟨fun p => Quotient.mk _ (.inl ⟨p, h⟩),
    continuous_quotient_mk'.comp (continuous_inl.comp (continuous_id.subtype_mk fun _ => h))⟩
  map_infty _ _ _ := Quotient.sound (.inr ⟨.inl rfl, trivial⟩)
  map_base _ _ _ := Quotient.sound (.inr ⟨.inr rfl, trivial⟩)
  map_structureMap _ _ _ _ _ _ _ := rfl

end FreeShift

open FreeShift

/-- The shift desuspension `Σ_V X`: the spectrification of the free prespectrum. -/
def ShiftDesuspension.ofSpectrification : ShiftDesuspension.{u, u, u} V x₀ where
  spectrum := Prespectrum.spectrification (freePrespectrum V x₀)
  unit :=
    { map := fun W h =>
        ((freePrespectrum V x₀).toSpectrification.map W).comp ((freeUnit V x₀).map W h)
      map_infty := fun W h x =>
        (congrArg ((freePrespectrum V x₀).toSpectrification.map W)
          ((freeUnit V x₀).map_infty W h x)).trans
          ((freePrespectrum V x₀).toSpectrification.map_base W)
      map_base := fun W h p =>
        (congrArg ((freePrespectrum V x₀).toSpectrification.map W)
          ((freeUnit V x₀).map_base W h p)).trans
          ((freePrespectrum V x₀).toSpectrification.map_base W)
      map_structureMap := fun W W' h h' p a x =>
        (congrArg ((freePrespectrum V x₀).toSpectrification.map W')
          ((freeUnit V x₀).map_structureMap W W' h h' p a x)).trans
          ((freePrespectrum V x₀).toSpectrification.map_structureMap W W' h' _) }
  universal Y g := by
    refine ⟨Prespectrum.descend (freeDesc g), fun W h => ContinuousMap.ext fun p => ?_,
      fun f hf => ?_⟩
    · exact congrArg (fun F : freePrespectrum V x₀ ⟶ Y.obj =>
        F.map W ((freeUnit V x₀).map W h p))
        (Prespectrum.toSpectrification_descend (freeDesc g))
    · refine Prespectrum.spectrification_hom_ext ?_
      rw [Prespectrum.toSpectrification_descend]
      refine Prespectrum.Hom.ext (funext fun W => ContinuousMap.ext fun q => ?_)
      induction q using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨p, hp⟩ | _
        · exact DFunLike.congr_fun (hf W hp) p
        · exact (congrArg (f.hom.map W)
            ((freePrespectrum V x₀).toSpectrification.map_base W)).trans (f.hom.map_base W)

/-- Shift desuspensions exist over every indexing set. -/
theorem nonempty_shiftDesuspension : Nonempty (ShiftDesuspension.{u, u, u} V x₀) :=
  ⟨.ofSpectrification V x₀⟩

variable {V x₀}

open scoped Classical in
/-- The unit of a shift desuspension collapses nothing beyond the wedge: at every level `W ≥ V` a
pair of a finite point of `S^{W - V}` and a point of `X` other than the base point does not go to
the base point, whatever the topology of `X`. -/
theorem ShiftDesuspension.unit_ne_base (E : ShiftDesuspension.{u, u, u} V x₀) {x : X} (hx : x ≠ x₀)
    {W : A} (h : V.1 ≤ W.1) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    E.unit.map W h (OnePoint.some a, x) ≠ E.spectrum.obj.base W := by
  let φ : X → (Models.cofreeSpectrum A).obj.space V := fun y c =>
    decide (y = x) && decide (c = (⟨a.1, a.2.2⟩ : ↥V.1ᗮ))
  let g : ShiftDesuspensionHom V x₀ (Models.cofreeSpectrum A).obj :=
    { map := fun W' h' => ⟨fun p => (Models.cofreeSpectrum A).obj.structureMap V W' h' (φ p.2, p.1),
        continuous_top⟩
      map_infty := fun W' h' y => (Models.cofreeSpectrum A).obj.structureMap_infty V W' h' (φ y)
      map_base := fun W' h' p => by
        have h₀ : φ x₀ = (Models.cofreeSpectrum A).obj.base V := funext fun c => by
          simp [φ, Ne.symm hx, Models.cofreeSpectrum, Models.cofreePrespectrum]
        exact (congrArg (fun y => (Models.cofreeSpectrum A).obj.structureMap V W' h' (y, p)) h₀).trans
          ((Models.cofreeSpectrum A).obj.structureMap_base V W' h' p)
      map_structureMap := fun W₁ W₂ h₁ h₂ p b y =>
        ((Models.cofreeSpectrum A).obj.structureMap_trans V W₁ W₂ h₁ h₂ (φ y) p b).symm }
  obtain ⟨f, hf, -⟩ := E.universal (Models.cofreeSpectrum A) g
  intro he
  have h₁ := DFunLike.congr_fun (hf W h) (OnePoint.some a, x)
  have h₂ : (Models.cofreeSpectrum A).obj.base W = g.map W h (OnePoint.some a, x) :=
    (f.hom.map_base W).symm.trans ((congrArg (f.hom.map W) he.symm).trans h₁)
  have h₃ := congrFun h₂ (0 : ↥W.1ᗮ)
  change false = φ x (Models.addPerp h (a, 0)) at h₃
  have ha : Models.addPerp h (a, (0 : ↥W.1ᗮ)) = (⟨a.1, a.2.2⟩ : ↥V.1ᗮ) :=
    Subtype.ext (add_zero a.1)
  simp [φ, ha] at h₃

end CoordinateFree
