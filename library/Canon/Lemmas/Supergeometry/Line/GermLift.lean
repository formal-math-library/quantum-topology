import Canon.Lemmas.Supergeometry.Line.ObjectMaps
import Canon.Lemmas.Supergeometry.Line.ObjectPullback

/-!
# Maps to pullbacks

## Main results

* `Supermanifold.LineFamily.IsIsometricGerm.exists_comp_eq`: the germ of an isometry over a
  composite factors through the pullback.
* `Supermanifold.LineObject.IsPullback.existsUnique_comp_eq`: the same for maps of objects.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

variable {S'' S' S : Supermanifold.{0}} {f : Hom S' S} {g : Hom S'' S'}

/-- The germ of a morphism that sends the subset `A` to `B`. -/
def Hom.germ {M N : Supermanifold.{0}} (φ : Hom M N) {A : Set M.space} {B : Set N.space}
    (h : MapsTo φ A B) : Germ A B :=
  Quot.mk _ ⟨.ofHom φ, fun _ _ => trivial, by rintro _ ⟨x, hx, rfl⟩; exact h hx⟩

namespace LineFamily

variable {Y'' : LineFamily S''} {Y' : LineFamily S'} {Y : LineFamily S} {φ : Isometry f Y' Y}
  (h : IsProductOn f Y.proj ⊤ Y'.proj φ.map)

include h

/-- An isometry over a composite factors through the pullback. -/
theorem exists_isometry_comp_eq {κ : LocalHom Y''.total Y.total}
    (hκ : IsIsometry (f.comp g) Y'' Y κ) : ∃ l : Hom (Y''.total.sub κ.domain) Y'.total,
      φ.map.comp l = κ.map ∧ IsIsometry g Y'' Y' ⟨κ.domain, l⟩ := by
  let i := Y''.total.incl κ.domain
  obtain ⟨l, ⟨h₁, h₂⟩, -⟩ := h.existsUnique _ (g.comp (Y''.proj.comp i)) κ.map hκ.1.symm
    fun _ => trivial
  have hl (y) : φ.map (l y) = κ.map y := congrArg (fun k : Hom _ Y.total => k y) h₂
  refine ⟨l, h₂, h₁, fun c'' hc'' c' hc' y hy hy' => ?_⟩
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (κ.map y)
  have h₃ := (φ.isometricAt c' hc' c hc (l y) hy' ((hl y).symm ▸ hyc)).map (f := g) h₁
  refine (hκ.2 c'' hc'' c hc y hy hyc).trans (LineChart.IsometricAt.symm ?_)
  exact (congrArg (fun k => (c'.pullback l).IsometricAt (Y''.proj.comp i) (c.pullback k) y)
    h₂).mp h₃

variable {A' : Set Y'.total.space} {A : Set Y.total.space} (hA : MapsTo φ.map A' A)
  {C : Set Y''.total.space}

/-- The germ of an isometry over a composite factors through the pullback. -/
theorem IsIsometricGerm.exists_comp_eq (hA' : ∀ x, φ.map x ∈ A → x ∈ A') {χ : Germ C A}
    (hχ : IsIsometricGerm (f.comp g) Y'' Y χ) :
    ∃ ψ : Germ C A', IsIsometricGerm g Y'' Y' ψ ∧ (φ.map.germ hA).comp ψ = χ := by
  obtain ⟨κ, rfl, hκ⟩ := hχ
  obtain ⟨l, hl, hl'⟩ := exists_isometry_comp_eq h hκ
  refine ⟨Quot.mk _ ⟨⟨κ.1.domain, l⟩, κ.2.1, ?_⟩, ⟨_, rfl, hl'⟩, Quot.sound ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hA' _ ((congrArg (fun k : Hom _ Y.total => k x ∈ A) hl).mpr (κ.2.2 ⟨x, hx, rfl⟩))
  · exact (LocalHom.ofHom_comp_agreeNear φ.map ⟨κ.1.domain, l⟩ κ.2.1).trans
      (hl ▸ .refl κ.1 κ.2.1)

/-- Germs of isometries to a pullback are equal if their composites with the projection are. -/
theorem IsIsometricGerm.ext {ψ ψ' : Germ C A'} (hψ : IsIsometricGerm g Y'' Y' ψ)
    (hψ' : IsIsometricGerm g Y'' Y' ψ') (e : (φ.map.germ hA).comp ψ = (φ.map.germ hA).comp ψ') :
    ψ = ψ' := by
  obtain ⟨κ, rfl, hκ⟩ := hψ
  obtain ⟨κ', rfl, hκ'⟩ := hψ'
  obtain ⟨U, hU, hU', hC, e⟩ := (LocalHom.ofHom_comp_agreeNear φ.map κ.1 κ.2.1).symm.trans
    ((Germ.mk_eq_mk_iff.1 e).trans (LocalHom.ofHom_comp_agreeNear φ.map κ'.1 κ'.2.1))
  refine Quot.sound ⟨U, hU, hU', hC, h.ext ?_ e⟩
  exact (congrArg (Hom.comp · (Y''.total.inclusion hU)) hκ.1).trans ((congrArg (g.comp <|
    Y''.proj.comp ·) ((incl_comp_inclusion hU).trans (incl_comp_inclusion hU').symm)).trans
      (congrArg (Hom.comp · (Y''.total.inclusion hU')) hκ'.1).symm)

end LineFamily

namespace LineObject.IsPullback

variable {Y'' : LineObject S''} {Y' : LineObject S'} {Y : LineObject S}
  {φ : LineFamily.Isometry f Y'.toLineFamily Y.toLineFamily} {j : Hom Y'.core Y.core}
  (h : IsPullback φ j)

include h

theorem isMap : IsMap f Y' Y (.ofHom φ.map) :=
  ⟨φ.isIsometry, ⟨fun _ => trivial, j, (congrArg φ.map.comp (incl_comp_lift _ _)).trans
    h.comp_incl⟩, by rintro _ ⟨x, hx, rfl⟩; exact (h.mem_plus _).1 hx,
      by rintro _ ⟨x, hx, rfl⟩; exact (h.mem_minus _).1 hx⟩

theorem mapsTo : MapsTo φ.map (range Y'.incl) (range Y.incl) := fun x hx => (h.mem_core x).1 hx

/-- The map from a pullback. -/
def map : Map f Y' Y :=
  ⟨φ.map.germ h.mapsTo, _, rfl, h.isMap⟩

/-- A map of objects over a composite factors through the pullback, in exactly one way. -/
theorem existsUnique_comp_eq (χ : Map (f.comp g) Y'' Y) :
    ∃! ψ : Map g Y'' Y', h.map.comp ψ = χ := by
  obtain ⟨κ, e, hκ, ⟨hd, k, hk⟩, hp, hm⟩ := χ.exists_isMap
  obtain ⟨l, hl, hl'⟩ := LineFamily.exists_isometry_comp_eq h.isProductOn hκ
  have hlκ (x) : κ.1.map x = φ.map (l x) := congrArg (fun k : Hom _ Y.total => k x) hl.symm
  let i := l.comp (Y''.incl.lift hd)
  have hi : φ.map.comp i = Y.incl.comp k := (congrArg (Hom.comp · (Y''.incl.lift hd)) hl).trans hk
  obtain ⟨m, ⟨hm₁, hm₂⟩, -⟩ := h.isProductOn_core.existsUnique _ (Y'.proj.comp i) k
    ((congrArg (Hom.comp · i) φ.proj_comp).symm.trans (congrArg Y.proj.comp hi)) fun _ => trivial
  have hψ : IsMap g Y'' Y' ⟨κ.1.domain, l⟩ := by
    refine ⟨hl', ⟨hd, m, h.isProductOn.ext hm₁.symm (hi.trans ?_)⟩, ?_, ?_⟩
    · exact (congrArg Y.incl.comp hm₂).symm.trans (congrArg (Hom.comp · m) h.comp_incl).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.mem_plus _).2 (hlκ x ▸ hp ⟨x, hx, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.mem_minus _).2 (hlκ x ▸ hm ⟨x, hx, rfl⟩)
  have h' : h.map.comp ⟨Quot.mk _ ⟨_, hψ.mapsTo⟩, _, rfl, hψ⟩ = χ := Map.ext (Eq.trans (Quot.sound
    ((LocalHom.ofHom_comp_agreeNear φ.map ⟨κ.1.domain, l⟩ κ.2.1).trans (hl ▸ .refl κ.1 κ.2.1)))
      e.symm)
  exact ⟨_, h', fun ψ e' => Map.ext (LineFamily.IsIsometricGerm.ext h.isProductOn h.mapsTo
    ψ.isIsometric ⟨_, rfl, hl'⟩ (congrArg Map.germ (e'.trans h'.symm)))⟩

end LineObject.IsPullback

end Supermanifold

end
