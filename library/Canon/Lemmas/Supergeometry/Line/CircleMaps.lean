import Canon.Lemmas.Supergeometry.Line.Circle

/-!
# Isometries of circles

An isometry of the line depending on the parameters that carries one rotation to another gives an
isometry of the families of circles.

## Main definitions

* `Supermanifold.LineFamily.quotientMap`: an isometry of families as one of their quotients.
* `Supermanifold.LineFamily.GlobalCoords.circleIsometry`: isometries of circles.

## Main results

* `Supermanifold.LineFamily.GlobalCoords.isProperMap_circle`: circles are compact.
* `Supermanifold.LineFamily.GlobalCoords.bijOn_circleIsometry`: the isometries are bijective on the
  fibres.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.LineFamily

open SuperCommAlgebra (LinePoint LineIsometry)

section Quotient

variable {S S' : Supermanifold.{u}} {G X G' X' : Type u} [Group G] [TopologicalSpace X] [T2Space X]
  [Group G'] [TopologicalSpace X'] [T2Space X'] {Y : LineFamily S} {Y' : LineFamily S'}
  {c : Covering Y.total G X} {c' : Covering Y'.total G' X'}
  {hr : ∀ s, ∃ V : Opens S.space, s ∈ V ∧ (Hom.id S).IsOpenEmbeddingOn V}
  {hr' : ∀ s, ∃ V : Opens S'.space, s ∈ V ∧ (Hom.id S').IsOpenEmbeddingOn V}
  {hY : ∀ g, ∃ (b : Hom S S) (φ : Isometry b Y Y), (Hom.id S).comp b = .id S ∧ φ.map = c.act g}
  {hY' : ∀ g, ∃ (b : Hom S' S') (φ : Isometry b Y' Y'),
    (Hom.id S').comp b = .id S' ∧ φ.map = c'.act g}

/-- An isometry of families as an isometry of their quotients. -/
def quotientMap {f : Hom S' S} (φ : Isometry f Y' Y)
    (h : ∀ g, (c.toQuotient.comp φ.map).comp (c'.act g) = c.toQuotient.comp φ.map) :
    Isometry f (Y'.quotient c' (.id S') hr' hY') (Y.quotient c (.id S) hr hY) where
  map := c'.desc (c.toQuotient.comp φ.map) h
  proj_comp := c'.hom_ext <| by
    have h₁ := congrArg (Y.quotientProj c (.id S) hY).comp (c'.desc_comp _ h)
    have h₂ := congrArg (Hom.comp · φ.map) (Y.quotientProj_comp c (.id S) hY)
    have h₃ := congrArg f.comp (Y'.quotientProj_comp c' (.id S') hY')
    exact h₁.trans (h₂.trans (φ.proj_comp.trans h₃.symm))
  isometricAt d' hd' d hd x hx hx' := by
    obtain ⟨y, rfl⟩ := c'.surjective_proj x
    obtain ⟨a, ha, hy⟩ := Y'.exists_chart y
    obtain ⟨b, hb, hy'⟩ := Y.exists_chart (φ.map y)
    obtain ⟨U, hyU, hU⟩ := c'.exists_small y
    have e := c'.desc_comp _ h
    have he : c'.desc (c.toQuotient.comp φ.map) h (c'.proj y) = c.toQuotient (φ.map y) :=
      congrArg (fun k : Hom Y'.total c.quotient => k y) e
    refine LineChart.IsometricAt.descend (Y'.quotientProj_comp c' (.id S') hY')
      (c'.isOpenEmbeddingOn hU) (isOpenEmbeddingOn_id ⊤) hyU trivial ?_
    refine (hd'.2 a ha y hy hx).symm.trans ((φ.isometricAt a ha b hb y hy hy').trans ?_)
    have h₁ := (hd.2 b hb (φ.map y) hy' (he ▸ hx')).map φ.proj_comp
    exact (congrArg (LineChart.IsometricAt Y'.proj _ · y) (congrArg d.pullback e).symm).mp h₁

end Quotient

namespace GlobalCoords

variable {S S' : Supermanifold.{0}} {Y : LineFamily S} {Y' : LineFamily S'} (c : GlobalCoords Y)
  (c' : GlobalCoords Y') {g : LineIsometry (S.functions ⊤)} {g' : LineIsometry (S'.functions ⊤)}
  (hg : ∀ s, 0 < length g s) (hg' : ∀ s, 0 < length g' s)

theorem proj_circle_comp :
    (c.circle g hg).proj.comp (c.circleCovering g hg).toQuotient = (Hom.id S).comp Y.proj :=
  Y.quotientProj_comp _ _ fun n => ⟨.id S, c.isometry c (.id S) (g ^ n.toAdd), rfl, rfl⟩

theorem proj_circle (x : S.space × AddCircle (1 : ℝ)) : (c.circle g hg).proj x = x.1 := by
  obtain ⟨y, rfl⟩ := (c.circleCovering g hg).surjective_proj x
  exact congrArg (fun k : Hom Y.total S => k y) (c.proj_circle_comp hg)

/-- Circles are compact. -/
theorem isProperMap_circle : IsProperMap (c.circle g hg).proj :=
  (funext (c.proj_circle hg) : ⇑(c.circle g hg).proj = Prod.fst) ▸ isProperMap_fst_of_compactSpace

variable (f : Hom S' S) (h : LineIsometry (S'.functions ⊤)) (e : g.map f.onGlobal * h = h * g')

include e in
theorem move_comp_zpow (n : ℤ) : (c.move c' f h).comp (c'.move c' (.id S') (g' ^ n)) =
    (c.move c (.id S) (g ^ n)).comp (c.move c' f h) := by
  have e₁ : g.map f.onGlobal ^ n * h = h * g' ^ n :=
    (SemiconjBy.zpow_right (show SemiconjBy h g' (g.map f.onGlobal) from e.symm) n).eq.symm
  rw [move_comp_move, move_comp_move]
  refine congrArg (c.move c' f) (Eq.trans (congrArg (· * g' ^ n) ?_) (e₁.symm.trans
    (congrArg (· * h) (map_zpow (LineIsometry.mapHom f.onGlobal) g n).symm)))
  exact LineIsometry.ext (S'.restrict_refl _ _) (SuperCommAlgebra.OddIsometry.ext
    (S'.restrict_refl _ _) (S'.restrict_refl _ _))

include e in
theorem toQuotient_comp_move (n : ℤ) :
    ((c.circleCovering g hg).toQuotient.comp (c.move c' f h)).comp (c'.move c' (.id S') (g' ^ n)) =
      (c.circleCovering g hg).toQuotient.comp (c.move c' f h) :=
  (congrArg (c.circleCovering g hg).toQuotient.comp (c.move_comp_zpow c' f h e n)).trans
    (congrArg (Hom.comp · (c.move c' f h))
      ((c.circleCovering g hg).toQuotient_comp_act (.ofAdd n)))

/-- The isometry of families of circles that is given by the isometry `h` of the line. -/
def circleIsometry : Isometry f (c'.circle g' hg') (c.circle g hg) :=
  quotientMap (c.isometry c' f h) fun n => c.toQuotient_comp_move c' hg f h e n.toAdd

theorem circleIsometry_comp :
    (c.circleIsometry c' hg hg' f h e).map.comp (c'.circleCovering g' hg').toQuotient =
      (c.circleCovering g hg).toQuotient.comp (c.move c' f h) :=
  (c'.circleCovering g' hg').desc_comp _ fun n => c.toQuotient_comp_move c' hg f h e n.toAdd

/-- The isometry is bijective on the fibres. -/
theorem bijOn_circleIsometry (s : S'.space) : BijOn (c.circleIsometry c' hg hg' f h e).map
    ((c'.circle g' hg').proj ⁻¹' {s}) ((c.circle g hg).proj ⁻¹' {f s}) := by
  have hc (y : Y'.total.space) : (c.circleIsometry c' hg hg' f h e).map (c'.circleMap g' y) =
      c.circleMap g (c.move c' f h y) :=
    congrArg (fun k : Hom Y'.total (c.circle g hg).total => k y)
      (c.circleIsometry_comp c' hg hg' f h e)
  have hs := (c'.circleCovering g' hg').surjective_proj
  have hp (y : Y'.total.space) : (c'.circle g' hg').proj (c'.circleMap g' y) = Y'.proj y :=
    c'.proj_circle hg' _
  refine ⟨fun x hx => ?_, fun x hx x' hx' k => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hs x
    refine ((congrArg (c.circle g hg).proj (hc y)).trans (c.proj_circle hg _)).trans ?_
    exact (c.proj_move c' f h y).trans (congrArg f ((hp y).symm.trans hx))
  · obtain ⟨y, rfl⟩ := hs x
    obtain ⟨y', rfl⟩ := hs x'
    have hy : Y'.proj y = s := (hp y).symm.trans hx
    have hy' : Y'.proj y' = s := (hp y').symm.trans hx'
    obtain ⟨n, hn⟩ := (c.circleMap_eq_iff g hg).1 ((hc y).symm.trans (k.trans (hc y')))
    have hn' : c.move c' f h (c'.move c' (.id S') (g' ^ n) y) = c.move c' f h y' :=
      (congrArg (fun k : Hom Y'.total Y.total => k y) (c.move_comp_zpow c' f h e n)).trans hn
    have hy'' : Y'.proj (c'.move c' (.id S') (g' ^ n) y) = Y'.proj y' :=
      (c'.proj_move c' _ _ y).trans (hy.trans hy'.symm)
    refine (c'.circleMap_eq_iff g' hg').2 ⟨n, c'.ext hy'' ?_⟩
    have ht := congrArg c.time hn'
    rw [c.time_move, c.time_move, hy''] at ht
    exact add_left_cancel ht
  · obtain ⟨z, rfl⟩ := (c.circleCovering g hg).surjective_proj x
    have hz : Y.proj z = f s := (c.proj_circle hg _).symm.trans hx
    let r : ℝ := S'.evalAt (⟨s, trivial⟩ : (⊤ : Opens S'.space)) h.shift
    let y := c'.homeomorph.symm (s, c.time z - r)
    have hy : (Y'.proj y, c'.time y) = (s, c.time z - r) := c'.homeomorph.apply_symm_apply _
    have hy₁ : Y'.proj y = s := congrArg Prod.fst hy
    have hm : c.move c' f h y = z := by
      refine c.ext ((c.proj_move c' f h y).trans ((congrArg f hy₁).trans hz.symm)) ?_
      rw [c.time_move, hy₁, show c'.time y = c.time z - r from congrArg Prod.snd hy]
      exact add_sub_cancel _ _
    exact ⟨c'.circleMap g' y, (hp y).trans hy₁, (hc y).trans (congrArg (c.circleMap g) hm)⟩

end GlobalCoords

end Supermanifold.LineFamily

end
