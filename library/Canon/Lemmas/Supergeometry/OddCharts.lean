import Canon.Supergeometry.EuclideanFieldTheory.Family

/-!
# Isometric charts of the odd line

## Main results

* `Supermanifold.OddChart.IsometricAt.trans`, `map`: charts that are isometric near a point stay so
  under composition and under morphisms.
* `Supermanifold.OddFamily.Isometry.comp`: isometries of families of odd lines compose.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {M N S S' S'' T : Supermanifold.{u}}

theorem Hom.id_comp (f : Hom M N) : (Hom.id N).comp f = f := rfl

theorem Hom.comp_id (f : Hom M N) : f.comp (Hom.id M) = f := rfl

/-- Equal morphisms pull functions back to the same functions. -/
theorem Hom.restrict_pullback_congr {f g : Hom M N} (e : f = g) {V : Opens N.space}
    {W : Opens M.space} (h : W ≤ Opens.comap f.toContinuousMap V)
    (h' : W ≤ Opens.comap g.toContinuousMap V) (a : N.functions V) :
    M.restrict h (f.pullback V a) = M.restrict h' (g.pullback V a) := by
  subst e
  rfl

namespace OddChart

variable {p : Hom M S} {c c' c'' : OddChart M} {y : M.space}

/-- The relation between isometric coordinates on a smaller set, for parameters in a smaller set. -/
theorem restrict_coord_eq {V V' : Opens S.space} {W W' : Opens M.space} {h : W ≤ c.domain}
    {h' : W ≤ c'.domain} {hV : W ≤ Opens.comap p.toContinuousMap V} {s t : S.functions V}
    (e : M.restrict h' c'.coord = M.restrict hV (p.pullback V t) +
      M.restrict hV (p.pullback V s) * M.restrict h c.coord) (i : V' ≤ V) (j : W' ≤ W)
    (hV' : W' ≤ Opens.comap p.toContinuousMap V') :
    M.restrict (j.trans h') c'.coord = M.restrict hV' (p.pullback V' (S.restrict i t)) +
      M.restrict hV' (p.pullback V' (S.restrict i s)) * M.restrict (j.trans h) c.coord := by
  have k (a : S.functions V) : M.restrict hV' (p.pullback V' (S.restrict i a)) =
      M.restrict j (M.restrict hV (p.pullback V a)) :=
    (congrArg (M.restrict hV') (p.pullback_restrict i a)).trans
      ((M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm)
  rw [k, k, ← M.restrict_restrict j h', e, ← M.restrict_restrict j h]
  exact (map_add (M.restrict j).toAlgHom _ _).trans
    (congrArg (_ + ·) (map_mul (M.restrict j).toAlgHom _ _))

theorem IsometricAt.trans (h : IsometricAt p c c' y) (h' : IsometricAt p c' c'' y) :
    IsometricAt p c c'' y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  obtain ⟨V', g', W', hd, hd', hV', hy', e'⟩ := h'
  have hW : W ⊓ W' ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV hx.1, hV' hx.2⟩
  refine ⟨V ⊓ V', g'.map (S.restrict inf_le_right) * g.map (S.restrict inf_le_left), W ⊓ W',
    inf_le_left.trans hc, inf_le_right.trans hd', hW, ⟨hy, hy'⟩, ?_⟩
  let r := ((M.restrict hW).comp (p.pullback (V ⊓ V'))).toAlgHom
  refine ((restrict_coord_eq e' inf_le_right inf_le_right hW).trans (congrArg (_ + _ * ·)
    (restrict_coord_eq e inf_le_left inf_le_left hW))).trans ?_
  change r _ + r _ * (r _ + r _ * _) = r (_ + _ * _) + r (_ * _) * _
  rw [map_add, map_mul, map_mul, mul_add, mul_assoc, add_assoc]
  rfl

/-- Charts that are isometric remain so after pullback along a morphism. -/
theorem IsometricAt.map {p' : Hom N S'} {f : Hom S' S} {φ : Hom N M} (hφ : p.comp φ = f.comp p')
    {y : N.space} (h : IsometricAt p c c' (φ.toContinuousMap y)) :
    IsometricAt p' (c.pullback φ) (c'.pullback φ) y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hp : Opens.comap φ.toContinuousMap W ≤ Opens.comap p'.toContinuousMap
      (Opens.comap f.toContinuousMap V) := fun x hx =>
    (congrArg (fun k : Hom N S => k.toContinuousMap x ∈ V) hφ).mp (hV hx)
  refine ⟨Opens.comap f.toContinuousMap V, g.map (f.pullback V), Opens.comap φ.toContinuousMap W,
    fun x hx => hc hx, fun x hx => hc' hx, hp, hy, ?_⟩
  have k (a : S.functions V) : N.restrict hp (p'.pullback _ (f.pullback V a)) =
      φ.pullback W (M.restrict hV (p.pullback V a)) := by
    refine Eq.trans ?_ (φ.pullback_restrict hV _).symm
    exact (Hom.restrict_pullback_congr hφ (fun x hx => hV hx) hp a).symm
  have k' {U : Opens M.space} (h : W ≤ U) (a : M.functions U) :
      N.restrict (fun x hx => h hx) (φ.pullback U a) = φ.pullback W (M.restrict h a) :=
    (φ.pullback_restrict h a).symm
  refine (k' hc' c'.coord).trans ((congrArg (φ.pullback W) e).trans ?_)
  refine ((map_add (φ.pullback W).toAlgHom _ _).trans
    (congrArg (_ + ·) (map_mul (φ.pullback W).toAlgHom _ _))).trans ?_
  exact congrArg₂ (· + ·) (k _).symm (congrArg₂ (· * ·) (k _).symm (k' hc c.coord).symm)

end OddChart

namespace OddFamily

variable {Y'' : OddFamily S''} {Y' : OddFamily S'} {Y : OddFamily S}

/-- The identity of a family. -/
def Isometry.id (Y : OddFamily S) : Isometry (.id S) Y Y where
  map := .id Y.total
  proj_comp := rfl
  isometricAt := Y.isometricAt

/-- The composite of two isometries. -/
def Isometry.comp {f : Hom S' S} {g : Hom S'' S'} (h : Isometry f Y' Y) (k : Isometry g Y'' Y') :
    Isometry (f.comp g) Y'' Y where
  map := h.map.comp k.map
  proj_comp := (congrArg (Hom.comp · k.map) h.proj_comp).trans (congrArg f.comp k.proj_comp)
  isometricAt c'' hc'' c hc y hy hy' := by
    obtain ⟨c', hc', hyc⟩ := Y'.exists_chart (k.map.toContinuousMap y)
    exact (k.isometricAt c'' hc'' c' hc' y hy hyc).trans
      ((h.isometricAt c' hc' c hc _ hyc hy').map k.proj_comp)

end OddFamily

end Supermanifold

end
