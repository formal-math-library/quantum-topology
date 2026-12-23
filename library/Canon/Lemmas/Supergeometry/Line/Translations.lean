import Canon.Lemmas.Supergeometry.Line.Global
import Canon.Lemmas.Supergeometry.Line.ZeroTime

/-!
# Isometries of the super Euclidean line over a superdomain

## Main definitions

* `Supermanifold.move g`: the isometry of the product `S × ℝ^{1|1}` that is given by the isometry
  `g` of the line over `S`.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)
open LineFamily (productLine productCoords)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- The points of `ℝ^{p+1}` over an open set of `ℝ^p`. -/
abbrev overOpens (W : Opens (EuclideanSpace ℝ (Fin p))) : Opens (EuclideanSpace ℝ (Fin (p + 1))) :=
  Opens.comap ⟨initial, continuous_fst.comp (initialLast p).continuous⟩ W

theorem mem_overOpens (t : ℝ) (s : EuclideanSpace ℝ (Fin p)) (h : s ∈ W) :
    (initialLast p).symm (s, t) ∈ overOpens W :=
  (congrArg (fun x : EuclideanSpace ℝ (Fin p) × ℝ => x.1 ∈ W)
    ((initialLast p).apply_symm_apply (s, t))).mpr h

/-- The coordinates of the product. -/
abbrev lineCoords : LinePoint ((productLine q W).total.functions ⊤) :=
  (productCoords q W).coords

/-- The isometry of the product that is given by an isometry of the line over the superdomain. -/
def move (g : LineIsometry ((superDomain p q W).functions ⊤)) :
    Hom (productLine q W).total (productLine q W).total :=
  (productCoords q W).move (productCoords q W) (.id _) g

/-- The isometry of the family. -/
def moveIsometry (g : LineIsometry ((superDomain p q W).functions ⊤)) :
    LineFamily.Isometry (.id _) (productLine q W) (productLine q W) :=
  (productCoords q W).isometry (productCoords q W) (.id _) g

theorem isometry_map_id {S : Supermanifold.{0}} (g : LineIsometry (S.functions ⊤)) :
    g.map (Hom.id S).onGlobal = g :=
  LineIsometry.ext (S.restrict_refl _ _) (SuperCommAlgebra.OddIsometry.ext (S.restrict_refl _ _)
    (S.restrict_refl _ _))

theorem move_mul (g h : LineIsometry ((superDomain p q W).functions ⊤)) :
    (move g).comp (move h) = move (g * h) := by
  refine ((productCoords q W).move_comp_move _ _ _ _ _ _).trans ?_
  rw [isometry_map_id]
  rfl

theorem move_move_inv (g : LineIsometry ((superDomain p q W).functions ⊤)) (x : overOpens W) :
    move g (move g⁻¹ x) = x := by
  refine (congrArg (fun k : Hom (productLine q W).total (productLine q W).total => k x)
    (move_mul g g⁻¹)).trans ?_
  rw [mul_inv_cancel]
  exact congrArg (fun k : Hom (productLine q W).total (productLine q W).total => k x)
    (productCoords q W).move_one

theorem move_inv_move (g : LineIsometry ((superDomain p q W).functions ⊤)) (x : overOpens W) :
    move g⁻¹ (move g x) = x := by
  simpa using move_move_inv g⁻¹ x

/-- The time of a point of the product. -/
abbrev lineTime (x : overOpens W) : ℝ :=
  x.1 (Fin.last p)

/-- The parameter of a point of the product. -/
abbrev lineParam (x : overOpens W) : W :=
  ⟨initial x.1, x.2⟩

theorem proj_productLine (x : overOpens W) : (productLine q W).proj x = lineParam x :=
  Subtype.ext (domainProj_apply (fun _ h => h) x)

/-- The value of a function on a superdomain. -/
abbrev domainValue (a : (superDomain p q W).functions ⊤) (s : W) : ℝ :=
  (superDomain p q W).evalAt (⟨s, trivial⟩ : (⊤ : Opens W)) a

theorem lineParam_move (g : LineIsometry ((superDomain p q W).functions ⊤)) (x : overOpens W) :
    lineParam (move g x) = lineParam x :=
  (proj_productLine (q := q) _).symm.trans
    (((productCoords q W).proj_move (productCoords q W) (.id _) g x).trans (proj_productLine x))

theorem time_productCoords (x : overOpens W) : (productCoords q W).time x = lineTime x :=
  evalAt_evenCoordinate (⟨x, trivial⟩ : (⊤ : Opens (overOpens W))) _

theorem lineTime_move (g : LineIsometry ((superDomain p q W).functions ⊤)) (x : overOpens W) :
    lineTime (move g x) = domainValue g.shift (lineParam x) + lineTime x :=
  (time_productCoords (q := q) _).symm.trans
    (((productCoords q W).time_move (productCoords q W) (.id _) g x).trans
      (congrArg₂ (· + ·) (congrArg (domainValue g.shift) (proj_productLine x))
        (time_productCoords x)))

theorem continuous_lineTime : Continuous (lineTime (W := W)) :=
  continuous_last

theorem continuous_lineParam : Continuous (lineParam (W := W)) :=
  (continuous_fst.comp ((initialLast p).continuous.comp continuous_subtype_val)).subtype_mk _

theorem continuous_domainValue (a : (superDomain p q W).functions ⊤) :
    Continuous (domainValue a) :=
  (continuous_evalAt a).comp (continuous_id.subtype_mk _)

theorem isProperMap_band {h : W → ℝ} (hh : Continuous h) (h0 : ∀ s, 0 ≤ h s)
    {C : Set (overOpens W)} (hC : ∀ y, y ∈ C ↔ 0 ≤ lineTime y ∧ lineTime y ≤ h (lineParam y)) :
    IsProperMap fun y : C => lineParam y.1 := by
  have e (s : W) (t : ℝ) := (initialLast p).apply_symm_apply (s.1, t)
  let k (s : W) (t : ℝ) : overOpens W := ⟨(initialLast p).symm (s.1, t), mem_overOpens t s.1 s.2⟩
  have hk (s : W) (t : ℝ) : lineTime (k s t) = t ∧ lineParam (k s t) = s :=
    ⟨congrArg Prod.snd (e s t), Subtype.ext (congrArg Prod.fst (e s t))⟩
  let F : W × Icc (0 : ℝ) 1 → C := fun x => ⟨k x.1 (x.2 * h x.1), (hC _).2 (by
      rw [(hk _ _).1, (hk _ _).2]
      exact ⟨mul_nonneg x.2.2.1 (h0 _), mul_le_of_le_one_left (h0 _) x.2.2.2⟩)⟩
  have hF : Continuous F := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ((initialLast p).symm.continuous.comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_)) _) _
    exact (continuous_subtype_val.comp continuous_snd).mul (hh.comp continuous_fst)
  have hp : (fun y : C => lineParam y.1) ∘ F = Prod.fst := funext fun x => (hk _ _).2
  refine isProperMap_of_comp_of_surj hF (continuous_lineParam.comp continuous_subtype_val)
    (hp ▸ isProperMap_fst_of_compactSpace) fun ⟨y, hy⟩ => ?_
  have hy' := (hC y).1 hy
  refine ⟨(lineParam y, ⟨lineTime y / h (lineParam y), div_nonneg hy'.1 (h0 _),
    div_le_one_of_le₀ hy'.2 (h0 _)⟩), Subtype.ext (Subtype.ext ((initialLast p).symm_apply_eq.2
      (Prod.ext rfl ?_)))⟩
  exact div_mul_cancel_of_imp fun h' => (hy'.2.trans h'.le).antisymm hy'.1

end Supermanifold

end
