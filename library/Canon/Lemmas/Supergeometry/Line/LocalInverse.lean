import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Lemmas.Supergeometry.OpenUnion

/-!
# Isometries of super Euclidean lines over the identity are locally invertible

## Main results

* `Supermanifold.LineFamily.Isometry.isOpenEmbeddingOn`: an injective isometry over the identity of
  the parameters is an open embedding.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

theorem evalAt_congr {M : Supermanifold.{u}} {U : Opens M.space} (a : M.functions U)
    {x y : M.space} (h : x = y) (hx : x ∈ U) :
    M.evalAt ⟨x, hx⟩ a = M.evalAt ⟨y, h ▸ hx⟩ a := by
  subst h
  rfl

variable {S : Supermanifold.{0}} {Y' Y : LineFamily S}

/-- Near each point an isometry over the identity of the parameters is an open embedding. -/
theorem LineFamily.Isometry.exists_isOpenEmbeddingOn (φ : LineFamily.Isometry (.id S) Y' Y)
    (y : Y'.total.space) :
    ∃ W : Opens Y'.total.space, y ∈ W ∧ φ.map.IsOpenEmbeddingOn W := by
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (φ.map y)
  obtain ⟨V, g, W, h₁, h₂, hV, hy, e⟩ := φ.isometricAt c' hc' c hc y hyc' hyc
  have hp (x : Y'.total.space) : Y.proj (φ.map x) = Y'.proj x :=
    congrArg (fun k : Hom Y'.total S => k x) φ.proj_comp
  -- the coordinates of a morphism to `W` and of its composite with the isometry
  have key {T : Supermanifold.{0}} (k : Hom T Y'.total) (hk : ∀ t, k t ∈ W) :
      c.coords.map ((φ.map.comp k).pullTo (W := ⊤) fun t _ => h₂ (hk t)) =
        (g.map ((Y'.proj.comp k).pullTo (W := ⊤) fun t _ => hV (hk t))).apply
          (c'.coords.map (k.pullTo (W := ⊤) fun t _ => h₁ (hk t))) := by
    have hk' : (⊤ : Opens T.space) ≤ Opens.comap k.toContinuousMap W := fun t _ => hk t
    have e' := congrArg (LinePoint.map (k.pullTo hk')) e
    rw [LineIsometry.map_apply, LineIsometry.map_map] at e'
    refine Eq.trans ?_ (e'.trans ?_)
    · exact congrArg (LinePoint.map · c.coords) (φ.map.pullTo_comp_pullTo k h₂ hk').symm
    · exact congrArg₂ (fun a b => LineIsometry.apply (LineIsometry.map a g) (LinePoint.map b
        c'.coords)) (Y'.proj.pullTo_comp_pullTo k hV hk') (k.pullTo_comp_restrict hk' h₁)
  have ht (x : W) : Y.total.evalAt ⟨φ.map x, h₂ x.2⟩ c.coords.time =
      S.evalAt ⟨Y'.proj x, hV x.2⟩ g.shift + (c'.position Y'.proj ⟨x.1, h₁ x.2⟩).2 := by
    have e₁ := congrArg (fun m => Y'.total.evalAt x (LinePoint.time m)) e
    refine (evalAt_pullback φ.map c.coords.time ⟨x.1, h₂ x.2⟩).symm.trans
      ((evalAt_restrict h₂ x _).symm.trans (e₁.trans ((evalAt_time_apply _ _ x).trans ?_)))
    exact congrArg₂ (· + ·) (Y'.proj.evalAt_pullTo hV g.shift x) (evalAt_restrict h₁ x _)
  have hinj {x x' : Y'.total.space} (hx : x ∈ W) (hx' : x' ∈ W) (h : φ.map x = φ.map x') :
      x = x' := by
    have hxx : Y'.proj x = Y'.proj x' := (hp x).symm.trans ((congrArg Y.proj h).trans (hp x'))
    have := (ht ⟨x, hx⟩).symm.trans ((evalAt_congr c.coords.time h (h₂ hx)).trans (ht ⟨x', hx'⟩))
    rw [evalAt_congr g.shift hxx (hV hx)] at this
    exact congrArg Subtype.val ((Y'.isOpenEmbedding c' hc').1.injective (a₁ := ⟨x, h₁ hx⟩)
      (a₂ := ⟨x', h₁ hx'⟩) (Prod.ext hxx (add_left_cancel this)))
  refine ⟨W, hy, .of_continuous_injective_isOpenMap
    (φ.map.toContinuousMap.continuous.comp continuous_subtype_val)
    (fun x x' h => Subtype.ext (hinj x.2 x'.2 h)) (φ.isIsometry.isOpenMap.comp
      (Opens.isOpenEmbedding_of_le (le_top : W ≤ ⊤)).isOpenMap), fun T f hf => ?_⟩
  have hfc (t : T.space) : f t ∈ c.domain := by
    obtain ⟨x, hx, e⟩ := hf t
    exact e ▸ h₂ hx
  have hfV (t : T.space) : Y.proj (f t) ∈ V := by
    obtain ⟨x, hx, e⟩ := hf t
    exact e ▸ (hp x).symm ▸ hV hx
  let m₀ : LinePoint (T.functions ⊤) := c.coords.map (f.pullTo (W := ⊤) fun t _ => hfc t)
  let k : LineIsometry (T.functions ⊤) := g.map ((Y.proj.comp f).pullTo (W := ⊤) fun t _ => hfV t)
  -- morphisms to `W` over `f` have the coordinates `k⁻¹ m₀`
  have hcoord (l : Hom T Y'.total) (hl : ∀ t, l t ∈ W) (hlp : Y'.proj.comp l = Y.proj.comp f) :
      φ.map.comp l = f ↔ c'.coords.map (l.pullTo (W := ⊤) fun t _ => h₁ (hl t)) =
        k⁻¹.apply m₀ := by
    have hk : k = g.map ((Y'.proj.comp l).pullTo (W := ⊤) fun t _ => hV (hl t)) :=
      congrArg (LineIsometry.map · g) (Hom.pullTo_congr hlp.symm _ _)
    have hm := (key l hl).trans (congrArg (LineIsometry.apply · _) hk.symm)
    refine ⟨fun h => ?_, fun h => (Y.isOpenEmbedding c hc).hom_ext (fun t => h₂ (hl t)) hfc ?_ ?_⟩
    · have h₀ : m₀ = _ :=
        (congrArg (LinePoint.map · c.coords) (Hom.pullTo_congr h.symm _ _)).trans hm
      rw [h₀, ← LineIsometry.apply_mul, inv_mul_cancel, LineIsometry.apply_one]
    · exact (congrArg (Hom.comp · l) φ.proj_comp).trans hlp
    · rw [hm, h, ← LineIsometry.apply_mul, mul_inv_cancel, LineIsometry.apply_one]
  have hpos (t : T.space) : ∃ x, ∃ hx : x ∈ W, c'.position Y'.proj ⟨x, h₁ hx⟩ =
      (Y.proj (f t), T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space)) (k⁻¹.apply m₀).time) := by
    obtain ⟨x, hx, ex⟩ := hf t
    have hx' : Y'.proj x = Y.proj (f t) := (hp x).symm.trans (congrArg Y.proj ex)
    refine ⟨x, hx, Prod.ext hx' ?_⟩
    have e₁ : m₀ = k.apply (k⁻¹.apply m₀) := by
      rw [← LineIsometry.apply_mul, mul_inv_cancel, LineIsometry.apply_one]
    have e₂ := congrArg
      (fun m => T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space)) (LinePoint.time m)) e₁
    have e₃ := (f.evalAt_pullTo (W := ⊤) (fun t _ => hfc t) c.coords.time ⟨t, trivial⟩).symm.trans
      (e₂.trans ((evalAt_time_apply _ _ _).trans (congrArg (· + _)
        ((Y.proj.comp f).evalAt_pullTo (W := ⊤) (fun t _ => hfV t) g.shift ⟨t, trivial⟩))))
    have e₄ := ht ⟨x, hx⟩
    rw [evalAt_congr g.shift hx' (hV hx), evalAt_congr c.coords.time ex (h₂ hx)] at e₄
    exact add_left_cancel (e₄.symm.trans e₃)
  obtain ⟨l, ⟨hl, hlp, hlm⟩, -⟩ := (Y'.isOpenEmbedding c' hc').2 T (Y.proj.comp f) (k⁻¹.apply m₀)
    fun t => let ⟨_, _, e⟩ := hpos t.1; ⟨_, e⟩
  have hlW (t : T.space) : l t ∈ W := by
    obtain ⟨x, hx, ex⟩ := hpos t
    have := (Y'.isOpenEmbedding c' hc').1.injective
      (ex.trans (LineChart.position_of_coords_eq hl hlp hlm t).symm)
    exact (congrArg (fun z : c'.domain => z.1 ∈ W) this).mp hx
  refine ⟨l, ⟨hlW, (hcoord l hlW hlp).2 ((LineChart.coords_pullback_eq_iff hl).1 hlm)⟩,
    fun l' ⟨hl', e⟩ => ?_⟩
  have hlp' : Y'.proj.comp l' = Y.proj.comp f :=
    (congrArg (Hom.comp · l') φ.proj_comp).symm.trans (congrArg Y.proj.comp e)
  exact (Y'.isOpenEmbedding c' hc').hom_ext (fun t => h₁ (hl' t)) hl (hlp'.trans hlp.symm)
    (((hcoord l' hl' hlp').1 e).trans ((LineChart.coords_pullback_eq_iff hl).1 hlm).symm)

theorem LineFamily.Isometry.isLocalHomeomorph (φ : LineFamily.Isometry (.id S) Y' Y) :
    IsLocalHomeomorph φ.map :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y =>
    let ⟨W, hy, hW⟩ := φ.exists_isOpenEmbeddingOn y
    ⟨W, W.2.mem_nhds hy, hW.1⟩

/-- An injective isometry over the identity of the parameters is an open embedding. -/
theorem LineFamily.Isometry.isOpenEmbeddingOn (φ : LineFamily.Isometry (.id S) Y' Y)
    (hφ : Function.Injective φ.map) : φ.map.IsOpenEmbeddingOn ⊤ :=
  .of_injective hφ φ.exists_isOpenEmbeddingOn

end Supermanifold

end
