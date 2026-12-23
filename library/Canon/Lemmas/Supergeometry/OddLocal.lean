import Canon.Lemmas.Supergeometry.OddCharts
import Canon.Lemmas.Supergeometry.OpenUnion

/-!
# Isometries of families of odd lines are local isomorphisms

## Main results

* `Supermanifold.OddFamily.Isometry.isOpenEmbeddingOn`: an injective isometry over an open embedding
  of the parameters is an open embedding.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {M N S S' T : Supermanifold.{u}}

namespace OddChart

variable {p : Hom M S} {c c' : OddChart M}

theorem IsometricAt.symm {y : M.space} (h : IsometricAt p c c' y) : IsometricAt p c' c y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  refine ⟨V, g⁻¹, W, hc', hc, hV, hy, ?_⟩
  let r := ((M.restrict hV).comp (p.pullback V)).toAlgHom
  have h₁ := congrArg r (congrArg OddIsometry.sign (inv_mul_cancel g))
  have h₂ := congrArg r (congrArg OddIsometry.translation (inv_mul_cancel g))
  rw [OddIsometry.sign_mul, OddIsometry.sign_one, map_mul, map_one] at h₁
  rw [OddIsometry.translation_mul, OddIsometry.translation_one, map_add, map_mul, map_zero] at h₂
  refine Eq.trans ?_ (congrArg (r _ + r _ * ·) e).symm
  change _ = r _ + r _ * (r _ + r _ * _)
  rw [mul_add, ← mul_assoc, h₁, one_mul, ← add_assoc, h₂, zero_add]

/-- The coordinate of a morphism to the domain of a chart. -/
def value (c : OddChart M) (k : Hom T M) (hk : ∀ t, k t ∈ c.domain) : T.functions ⊤ :=
  k.pullTo (fun t _ => hk t) c.coord

theorem coord_pullback_eq_iff {k : Hom T M} (hk : ∀ t, k t ∈ c.domain) {η : T.functions ⊤} :
    (c.pullback k).coord = T.restrict le_top η ↔ c.value k hk = η := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg (T.restrict _) h).trans
      ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _))
  · exact (T.restrict_refl _ _).symm.trans
      ((T.restrict_restrict _ _ _).symm.trans (congrArg (T.restrict le_top) h))

theorem value_mem (c : OddChart M) (k : Hom T M) (hk : ∀ t, k t ∈ c.domain) :
    c.value k hk ∈ (T.functions ⊤).oddPart :=
  ((k.pullTo (W := ⊤) fun t _ => hk t).map_parity _).symm.trans ((congrArg _ c.2.2).trans
    (map_neg (k.pullTo (W := ⊤) fun t _ => hk t).toAlgHom _))

theorem value_eq_add_mul {V : Opens S.space} {W : Opens M.space} {h : W ≤ c.domain}
    {h' : W ≤ c'.domain} {hV : W ≤ Opens.comap p.toContinuousMap V} {s t : S.functions V}
    (e : M.restrict h' c'.coord = M.restrict hV (p.pullback V t) +
      M.restrict hV (p.pullback V s) * M.restrict h c.coord) {k : Hom T M} (hk : ∀ t, k t ∈ W) :
    c'.value k (fun t => h' (hk t)) = (p.comp k).pullTo (W := ⊤) (fun t _ => hV (hk t)) t +
      (p.comp k).pullTo (W := ⊤) (fun t _ => hV (hk t)) s * c.value k fun t => h (hk t) := by
  have hW : (⊤ : Opens T.space) ≤ Opens.comap k.toContinuousMap W := fun t _ => hk t
  have k₁ (a : S.functions V) : k.pullTo hW (M.restrict hV (p.pullback V a)) =
      (p.comp k).pullTo (W := ⊤) (fun t _ => hV (hk t)) a :=
    congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a) (p.pullTo_comp_pullTo k hV hW)
  have k₂ {U : Opens M.space} (h : W ≤ U) (a : M.functions U) :
      k.pullTo hW (M.restrict h a) = k.pullTo (W := ⊤) (fun t _ => h (hk t)) a :=
    congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a) (k.pullTo_comp_restrict hW h)
  refine (k₂ h' c'.coord).symm.trans ((congrArg (k.pullTo hW) e).trans ?_)
  refine (map_add (k.pullTo hW).toAlgHom _ _).trans (congrArg₂ (· + ·) (k₁ t) ?_)
  exact (map_mul (k.pullTo hW).toAlgHom _ _).trans (congrArg₂ (· * ·) (k₁ s) (k₂ h c.coord))

end OddChart

namespace OddFamily.Isometry

variable {Y' : OddFamily S'} {Y : OddFamily S} {f : Hom S' S} (e : Isometry f Y' Y)

include e

/-- Near each point the source of an isometry is the pullback of the target: morphisms to it are
pairs of a morphism to the parameters and one to the target. -/
theorem exists_pullbackOn (y : Y'.total.space) : ∃ W : Opens Y'.total.space, y ∈ W ∧
    (∃ c' ∈ Y'.atlas, W ≤ c'.domain) ∧ (∃ c ∈ Y.atlas, ∀ x ∈ W, e.map x ∈ c.domain) ∧
      ∀ (T : Supermanifold.{u}) (l : Hom T S') (k : Hom T Y.total), f.comp l = Y.proj.comp k →
        (∀ t, ∃ x ∈ W, Y'.proj x = l t ∧ e.map x = k t) →
          ∃! m : Hom T Y'.total, (∀ t, m t ∈ W) ∧ Y'.proj.comp m = l ∧ e.map.comp m = k := by
  obtain ⟨c', hc', hyc'⟩ := Y'.exists_chart y
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (e.map y)
  obtain ⟨V, g, W, h₁, h₂, hV, hy, eq⟩ := e.isometricAt c' hc' c hc y hyc' hyc
  have hC := Y.isOpenEmbedding c hc
  have hC' := Y'.isOpenEmbedding c' hc'
  refine ⟨W, hy, ⟨c', hc', h₁⟩, ⟨c, hc, fun x hx => h₂ hx⟩, fun T l k hl hk => ?_⟩
  have hkc (t : T.space) : k t ∈ c.domain := by
    obtain ⟨x, hx, -, ex⟩ := hk t
    exact ex ▸ h₂ hx
  have hlV (t : T.space) : l t ∈ V := by
    obtain ⟨x, hx, ex, -⟩ := hk t
    exact ex ▸ hV hx
  let r := l.pullTo (V := V) (W := ⊤) fun t _ => hlV t
  let κ := c.value k hkc
  have hs : r g.sign * r g.sign = 1 := (map_mul r.toAlgHom _ _).symm.trans
    ((congrArg r g.sign_mul_sign).trans (map_one r.toAlgHom))
  have hη : r g.sign * (κ - r g.translation) ∈ (T.functions ⊤).oddPart := by
    have e₁ : (T.functions ⊤).parity (r g.sign) = r g.sign :=
      (r.map_parity _).symm.trans (congrArg r g.parity_sign)
    have e₂ : r g.translation ∈ (T.functions ⊤).oddPart :=
      (r.map_parity _).symm.trans ((congrArg r g.parity_translation).trans (map_neg r.toAlgHom _))
    have e₃ : (T.functions ⊤).parity (κ - r g.translation) = -(κ - r g.translation) :=
      sub_mem (c.value_mem k hkc) e₂
    change (T.functions ⊤).parity _ = -_
    rw [map_mul, e₁, e₃, mul_neg]
  -- morphisms to `W` over `l` that are sent to `k`
  have key (m : Hom T Y'.total) (hm : ∀ t, m t ∈ W) (hml : Y'.proj.comp m = l) :
      e.map.comp m = k ↔ c'.value m (fun t => h₁ (hm t)) = r g.sign * (κ - r g.translation) := by
    have e₁ : c.value (e.map.comp m) (fun t => h₂ (hm t)) =
        r g.translation + r g.sign * c'.value m fun t => h₁ (hm t) :=
      (OddChart.value_eq_add_mul (c := c') (c' := c.pullback e.map) eq hm).trans
        (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r g.translation + r g.sign * _)
          (Hom.pullTo_congr hml _ _))
    refine ⟨?_, fun h => ?_⟩
    · rintro rfl
      rw [show κ = _ from e₁, add_sub_cancel_left, ← mul_assoc, hs, one_mul]
    · rw [h, ← mul_assoc, hs, one_mul, add_sub_cancel] at e₁
      refine (hC.2 T (Y.proj.comp k) ⟨κ, c.value_mem k hkc⟩ fun t => ⟨_, hkc t, rfl⟩).unique
        ⟨fun t => h₂ (hm t), ?_, (OddChart.coord_pullback_eq_iff _).2 e₁⟩
        ⟨hkc, rfl, (OddChart.coord_pullback_eq_iff hkc).2 rfl⟩
      exact (congrArg (Hom.comp · m) e.proj_comp).trans ((congrArg f.comp hml).trans hl)
  obtain ⟨m, ⟨hm, hml, hmη⟩, hu⟩ := hC'.2 T l ⟨_, hη⟩ fun t =>
    (hk t).imp fun x hx => ⟨h₁ hx.1, hx.2.1⟩
  have hmW (t : T.space) : m t ∈ W := by
    obtain ⟨x, hx, ex, -⟩ := hk t
    have := hC'.1.injective (a₁ := ⟨x, h₁ hx⟩) (a₂ := ⟨m t, hm t⟩)
      (ex.trans (congrArg (fun m : Hom T S' => m t) hml).symm)
    exact (congrArg (fun z : c'.domain => z.1 ∈ W) this).mp hx
  exact ⟨m, ⟨hmW, hml, (key m hmW hml).2 ((OddChart.coord_pullback_eq_iff hm).1 hmη)⟩,
    fun m' ⟨hm', hml', e'⟩ => hu m' ⟨fun t => h₁ (hm' t), hml',
      (OddChart.coord_pullback_eq_iff _).2 ((key m' hm' hml').1 e')⟩⟩

/-- Near each point an isometry over an open embedding of the parameters is an open embedding. -/
theorem exists_isOpenEmbeddingOn (hf : f.IsOpenEmbeddingOn ⊤) (y : Y'.total.space) :
    ∃ W : Opens Y'.total.space, y ∈ W ∧ e.map.IsOpenEmbeddingOn W := by
  obtain ⟨W, hy, ⟨c', hc', h₁⟩, ⟨c, hc, h₂⟩, hW⟩ := e.exists_pullbackOn y
  have hp (x : Y'.total.space) : Y.proj (e.map x) = f (Y'.proj x) :=
    congrArg (fun k : Hom Y'.total S => k x) e.proj_comp
  refine ⟨W, hy, ?_, fun T k hk => ?_⟩
  · let j : W → c.domain := fun x => ⟨e.map x, h₂ x x.2⟩
    have hj : IsOpenEmbedding ((fun x : c.domain => Y.proj x.1) ∘ j) := by
      have : (fun x : c.domain => Y.proj x.1) ∘ j = f ∘ (fun x : c'.domain => Y'.proj x.1) ∘
          Set.inclusion h₁ := funext fun x => hp x
      rw [this]
      exact hf.isOpenEmbedding.comp
        ((Y'.isOpenEmbedding c' hc').1.comp (Opens.isOpenEmbedding_of_le h₁))
    exact c.domain.isOpenEmbedding'.comp (.of_comp _ (Y.isOpenEmbedding c hc).1 hj)
  obtain ⟨l, hl, -⟩ := hf.existsUnique (Y.proj.comp k) fun t => by
    obtain ⟨x, hx, ex⟩ := hk t
    exact ⟨Y'.proj x, (hp x).symm.trans (congrArg Y.proj ex)⟩
  have hk' (t : T.space) : ∃ x ∈ W, Y'.proj x = l t ∧ e.map x = k t := by
    obtain ⟨x, hx, ex⟩ := hk t
    exact ⟨x, hx, hf.isOpenEmbedding.injective ((hp x).symm.trans ((congrArg Y.proj ex).trans
      (congrArg (fun m : Hom T S => m t) hl).symm)), ex⟩
  refine (existsUnique_congr fun m => ?_).1 (hW T l k hl hk')
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hf.cancel ((congrArg (Hom.comp · m)
    e.proj_comp).symm.trans ((congrArg Y.proj.comp h.2).trans hl.symm)), h.2⟩⟩

/-- An injective isometry over an open embedding of the parameters is an open embedding. -/
theorem isOpenEmbeddingOn (hf : f.IsOpenEmbeddingOn ⊤) (he : Function.Injective e.map) :
    e.map.IsOpenEmbeddingOn ⊤ :=
  .of_injective he (e.exists_isOpenEmbeddingOn hf)

end OddFamily.Isometry

/-- A bijective isometry over the identity has an inverse. -/
theorem OddFamily.Isometry.exists_inverse {Y Y' : OddFamily S} (e : Isometry (.id S) Y' Y)
    (he : Function.Bijective e.map) : ∃ e' : Isometry (.id S) Y Y',
      e.map.comp e'.map = .id Y.total ∧ e'.map.comp e.map = .id Y'.total := by
  have h := e.isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤) he.1
  obtain ⟨σ, hσ, -⟩ := h.existsUnique (.id Y.total) fun y => he.2 y
  have hp : Y'.proj.comp σ = Y.proj :=
    (congrArg (Hom.comp · σ) e.proj_comp).symm.trans (congrArg Y.proj.comp hσ)
  refine ⟨⟨σ, hp, fun c hc c' hc' y hy hy' => ?_⟩, hσ, h.cancel (congrArg (Hom.comp · e.map) hσ)⟩
  have hy'' : e.map (σ y) = y := congrArg (fun k : Hom Y.total Y.total => k y) hσ
  have k := ((e.isometricAt c' hc' c hc (σ y) hy' (hy''.symm ▸ hy)).symm.map (f := .id S) hp)
  exact (congrArg (fun k => (c.pullback k).IsometricAt Y.proj (c'.pullback σ) y) hσ).mp k

end Supermanifold

end
