import Canon.Lemmas.Topology.HomotopyAutAction
import Mathlib.Topology.UnitInterval

/-!
# Self-maps of the unit interval

The unit interval is contractible, so every continuous self-map of it is a homotopy
equivalence (`unitInterval.autOfMap`), and the monoid of its self-homotopy-equivalences is
path-connected: a self-map is joined to the identity by the straight-line homotopy. In
particular the flip `r ↦ 1 - r` (`unitInterval.flipAut`), a homeomorphism that is not isotopic
to the identity, is joined to the identity by a path of self-homotopy-equivalences.
-/

noncomputable section

open unitInterval

namespace unitInterval

/-- A convex combination of two points of the unit interval lies in the unit interval. -/
theorem combo_mem (s a b : I) : (1 - (s : ℝ)) * a + s * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) a.2.1) (mul_nonneg s.2.1 b.2.1), by
    have h1 := mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.2 s.2.2)
    have h2 := mul_le_mul_of_nonneg_left b.2.2 s.2.1
    linarith⟩

/-- Any two continuous maps into the unit interval are homotopic, by the straight-line
homotopy. -/
theorem homotopic_of_target {X : Type*} [TopologicalSpace X] (f g : C(X, I)) : f.Homotopic g :=
  ⟨{  toFun := fun p => ⟨(1 - (p.1 : ℝ)) * f p.2 + p.1 * g p.2, combo_mem p.1 (f p.2) (g p.2)⟩
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))) _
      map_zero_left := fun x => Subtype.ext (by
        show (1 - ((0 : I) : ℝ)) * (f x : ℝ) + ((0 : I) : ℝ) * g x = f x
        rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero])
      map_one_left := fun x => Subtype.ext (by
        show (1 - ((1 : I) : ℝ)) * (f x : ℝ) + ((1 : I) : ℝ) * g x = g x
        rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]) }⟩

/-- A continuous self-map of the unit interval, as a self-homotopy-equivalence. -/
def autOfMap (f : C(I, I)) : ContinuousMap.HomotopyAut I :=
  ⟨f, ⟨⟨f, ContinuousMap.id I, homotopic_of_target _ _, homotopic_of_target _ _⟩, rfl⟩⟩

/-- The map `autOfMap` is continuous. -/
theorem continuous_autOfMap : Continuous autOfMap :=
  Continuous.subtype_mk continuous_id _

/-- The straight-line homotopy from a self-map of the interval to the identity, as a map to the
space of self-maps. -/
def toIdCurve (f : C(I, I)) : C(I, C(I, I)) :=
  ContinuousMap.curry
    ⟨fun p : I × I => ⟨(1 - (p.1 : ℝ)) * f p.2 + p.1 * p.2, combo_mem p.1 (f p.2) p.2⟩,
      Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))) _⟩

/-- Every self-homotopy-equivalence of the unit interval is joined to the identity by a path
of self-homotopy-equivalences. -/
theorem joined_one (f : ContinuousMap.HomotopyAut I) : Joined f 1 :=
  ⟨{  toFun := fun s => autOfMap (toIdCurve f.1 s)
      continuous_toFun := continuous_autOfMap.comp (toIdCurve f.1).continuous
      source' := Subtype.ext (ContinuousMap.ext fun r => Subtype.ext (by
        show (1 - ((0 : I) : ℝ)) * (f.1 r : ℝ) + ((0 : I) : ℝ) * r = f.1 r
        rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]))
      target' := Subtype.ext (ContinuousMap.ext fun r => Subtype.ext (by
        show (1 - ((1 : I) : ℝ)) * (f.1 r : ℝ) + ((1 : I) : ℝ) * r = r
        rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul])) }⟩

/-- The monoid of self-homotopy-equivalences of the unit interval is path-connected. -/
instance : PathConnectedSpace (ContinuousMap.HomotopyAut I) :=
  ⟨⟨1⟩, fun f g => (joined_one f).trans (joined_one g).symm⟩

/-- The flip `r ↦ 1 - r` of the unit interval, as a self-homotopy-equivalence. -/
def flipAut : ContinuousMap.HomotopyAut I :=
  autOfMap ⟨unitInterval.symm, continuous_symm⟩

/-- The self-homotopy-equivalence `flipAut` is the map `r ↦ 1 - r`. -/
theorem flipAut_apply (r : I) : flipAut.1 r = σ r :=
  rfl

/-- The flip is its own inverse in the monoid of self-homotopy-equivalences of the unit interval. -/
theorem flipAut_mul_self : flipAut * flipAut = 1 :=
  Subtype.ext (ContinuousMap.ext fun r => symm_symm r)

end unitInterval

end
