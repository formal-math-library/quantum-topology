import Canon.Lemmas.Supergeometry.LineSubfamily

/-!
# Isometric charts of the super Euclidean line

## Main results

* `Supermanifold.LineChart.IsometricAt.symm`, `trans`, `map`: charts that are isometric near a point
  form an equivalence class, which morphisms preserve.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace SuperCommAlgebra

variable {A B C : SuperCommAlgebra.{u}}

/-- The transport of isometries of the line along a homomorphism of superalgebras, as a
homomorphism of groups. -/
def LineIsometry.mapHom (f : Hom A B) : LineIsometry A →* LineIsometry B where
  toFun := LineIsometry.map f
  map_one' := LineIsometry.ext (map_zero f.toAlgHom) (OddIsometry.map_identity f)
  map_mul' g h := by
    refine LineIsometry.ext ?_ (OddIsometry.ext ?_ ?_) <;>
      simp [LineIsometry.map, OddIsometry.map, LineIsometry.translation, LineIsometry.sign]

theorem LineIsometry.map_map (f : Hom A B) (g : Hom B C) (k : LineIsometry A) :
    (k.map f).map g = k.map (g.comp f) :=
  LineIsometry.ext rfl (OddIsometry.ext rfl rfl)

theorem LineIsometry.map_mul (f : Hom A B) (g h : LineIsometry A) :
    (g * h).map f = g.map f * h.map f :=
  (mapHom f).map_mul g h

end SuperCommAlgebra

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {L M N S S' S'' : Supermanifold.{u}}

/-- The pullback of functions on `V` along a morphism, restricted to an open set that is sent
to `V`. -/
def Hom.pullTo (f : Hom M N) {V : Opens N.space} {W : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap V) :
    SuperCommAlgebra.Hom (N.functions V) (M.functions W) :=
  (M.restrict h).comp (f.pullback V)

theorem Hom.restrict_comp_pullTo (f : Hom M N) {V : Opens N.space} {W W' : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap V) (h' : W' ≤ W) :
    (M.restrict h').comp (f.pullTo h) = f.pullTo (h'.trans h) :=
  SuperCommAlgebra.Hom.ext (funext fun _ => M.restrict_restrict _ _ _)

theorem Hom.pullTo_comp_restrict (f : Hom M N) {V V' : Opens N.space} {W : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap V) (h' : V ≤ V') :
    (f.pullTo h).comp (N.restrict h') = f.pullTo fun _ hx => h' (h hx) :=
  SuperCommAlgebra.Hom.ext (funext fun a =>
    (congrArg (M.restrict h) (f.pullback_restrict h' a)).trans (M.restrict_restrict _ _ _))

theorem Hom.pullTo_comp_pullTo (f : Hom M N) (g : Hom L M) {V : Opens N.space} {W : Opens M.space}
    {W' : Opens L.space} (h : W ≤ Opens.comap f.toContinuousMap V)
    (h' : W' ≤ Opens.comap g.toContinuousMap W) :
    (g.pullTo h').comp (f.pullTo h) = (f.comp g).pullTo fun _ hx => h (h' hx) :=
  SuperCommAlgebra.Hom.ext (funext fun _ =>
    (congrArg (L.restrict h') (g.pullback_restrict h _)).trans (L.restrict_restrict _ _ _))

theorem Hom.pullTo_congr {f g : Hom M N} (e : f = g) {V : Opens N.space} {W : Opens M.space}
    (h : W ≤ Opens.comap f.toContinuousMap V) (h' : W ≤ Opens.comap g.toContinuousMap V) :
    f.pullTo h = g.pullTo h' := by
  subst e
  rfl

namespace LineChart

variable {p : Hom M S} {c c' c'' : LineChart M} {y : M.space}

theorem IsometricAt.symm (h : IsometricAt p c c' y) : IsometricAt p c' c y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  refine ⟨V, g⁻¹, W, hc', hc, hV, hy, ?_⟩
  rw [e, ← LineIsometry.apply_mul, ← LineIsometry.map_mul, inv_mul_cancel]
  exact ((congrArg (LineIsometry.apply · _) (LineIsometry.mapHom _).map_one).trans
    (LineIsometry.apply_one _)).symm

theorem IsometricAt.trans (h : IsometricAt p c c' y) (h' : IsometricAt p c' c'' y) :
    IsometricAt p c c'' y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  obtain ⟨V', g', W', hd, hd', hV', hy', e'⟩ := h'
  have hW : W ⊓ W' ≤ Opens.comap p.toContinuousMap (V ⊓ V') := fun x hx => ⟨hV hx.1, hV' hx.2⟩
  refine ⟨V ⊓ V', g'.map (S.restrict inf_le_right) * g.map (S.restrict inf_le_left), W ⊓ W',
    inf_le_left.trans hc, inf_le_right.trans hd', hW, ⟨hy, hy'⟩, ?_⟩
  have k {U U' U'' : Opens M.space} (h : U ≤ U') (h' : U' ≤ U'') (m : LinePoint (M.functions U'')) :
      (m.map (M.restrict h')).map (M.restrict h) = m.map (M.restrict (h.trans h')) :=
    LinePoint.ext (M.restrict_restrict _ _ _) (M.restrict_restrict _ _ _)
  have h₁ := congrArg (LinePoint.map (M.restrict (inf_le_left : W ⊓ W' ≤ W))) e
  have h₂ := congrArg (LinePoint.map (M.restrict (inf_le_right : W ⊓ W' ≤ W'))) e'
  rw [LineIsometry.map_apply, k, k, LineIsometry.map_map] at h₁ h₂
  rw [LineIsometry.map_mul, LineIsometry.apply_mul, LineIsometry.map_map, LineIsometry.map_map, h₂,
    h₁]
  exact congrArg₂ (fun a b => LineIsometry.apply (LineIsometry.map a g')
    (LineIsometry.apply (LineIsometry.map b g) _))
      ((p.restrict_comp_pullTo hV' _).trans (p.pullTo_comp_restrict hW _).symm)
      ((p.restrict_comp_pullTo hV _).trans (p.pullTo_comp_restrict hW _).symm)

/-- Charts that are isometric remain so after pullback along a morphism. -/
theorem IsometricAt.map {p' : Hom N S'} {f : Hom S' S} {φ : Hom N M} (hφ : p.comp φ = f.comp p')
    {y : N.space} (h : IsometricAt p c c' (φ y)) :
    IsometricAt p' (c.pullback φ) (c'.pullback φ) y := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hp : Opens.comap φ.toContinuousMap W ≤ Opens.comap p'.toContinuousMap
      (Opens.comap f.toContinuousMap V) := fun x hx =>
    (congrArg (fun k : Hom N S => k x ∈ V) hφ).mp (hV hx)
  refine ⟨Opens.comap f.toContinuousMap V, g.map (f.pullTo le_rfl), Opens.comap φ.toContinuousMap W,
    fun x hx => hc hx, fun x hx => hc' hx, hp, hy, ?_⟩
  have k (c : LineChart M) (hc : W ≤ c.domain) :
      (c.coords.map (M.restrict hc)).map (φ.pullTo le_rfl) =
      (c.pullback φ).coords.map (N.restrict fun x hx => hc hx) :=
    LinePoint.ext (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time)
      (φ.pullTo_comp_restrict le_rfl hc)) (congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
        r c.coords.odd) (φ.pullTo_comp_restrict le_rfl hc))
  have h₁ := congrArg (LinePoint.map (φ.pullTo (W := Opens.comap φ.toContinuousMap W) le_rfl)) e
  rw [LineIsometry.map_apply, k, k, LineIsometry.map_map] at h₁
  rw [h₁, LineIsometry.map_map]
  refine congrArg (fun r => LineIsometry.apply (LineIsometry.map r g) _) ?_
  exact (p.pullTo_comp_pullTo φ hV le_rfl).trans ((Hom.pullTo_congr hφ _ hp).trans
    (f.pullTo_comp_pullTo p' le_rfl hp).symm)

end LineChart

end Supermanifold

end
