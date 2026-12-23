import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.Interval

/-!
# Pullbacks of the line

A morphism `f` of superdomains gives a map of their products with `ℝ^{1|1}`, which sends the fibre
over each parameter `s` to the fibre over `f s`.

## Main definitions

* `FurtherNotions.PulledLine.map f`: this map, as a map of objects of the bordism category.
* `FurtherNotions.PulledLine.mapOver f u`: the same over a manifold.
-/

open TopologicalSpace Set Supermanifold Supermanifold.LineFamily
open SuperCommAlgebra (LinePoint LineIsometry)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PulledLine

section Core

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {V : Opens (EuclideanSpace ℝ (Fin (p + 1)))}

/-- A morphism to `S × ℝ^{1|1}` with time zero factors through the part where the time is zero. -/
theorem exists_eq_zeroIncl_comp (h : ∀ x ∈ V, initial x ∈ W)
    (h₀ : ∀ s ∈ W, (initialLast p).symm (s, 0) ∈ V) {T : Supermanifold.{0}}
    {g : Hom T (superDomain (p + 1) (q + 1) V)}
    (hg : g.onGlobal (evenCoordinate (Fin.last p)) = 0) : ∃ k, g = (zeroIncl q h₀).comp k := by
  let r : Hom (superDomain (p + 1) (q + 1) V) (superDomain p (q + 1) W) :=
    toDomain (fun i => evenCoordinate i.castSucc) oddCoordinate (fun _ => parity_evenCoordinate _)
      (fun _ => parity_oddCoordinate _)
      fun x => ⟨initial x.1.1, h _ x.1.2, fun i => evalAt_evenCoordinate x i.castSucc⟩
  refine ⟨r.comp g, hom_ext_coordinates (Fin.lastCases ?_ fun i => ?_) fun j => ?_⟩
  · rw [onGlobal_comp, zeroIncl_odd, onGlobal_comp, toDomain_oddCoordinate]
  · rw [onGlobal_comp, zeroIncl_last, map_zero, hg]
  · rw [onGlobal_comp, zeroIncl_castSucc, onGlobal_comp, toDomain_evenCoordinate]

end Core

variable {p p' q q' : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {W' : Opens (EuclideanSpace ℝ (Fin p'))} (f : Hom (superDomain p' q' W') (superDomain p q W))

/-- The isometry `(s, t, θ) ↦ (f s, t, θ)` of the products with `ℝ^{1|1}`. -/
def isometry : Isometry f (line q' W').toLineFamily (line q W).toLineFamily :=
  (productCoords q W).isometry (productCoords q' W') f 1

/-- The isometry keeps the time. -/
theorem onGlobal_isometry :
    (isometry f).map.onGlobal (evenCoordinate (Fin.last p)) = evenCoordinate (Fin.last p') := by
  have h : (LineIsometry.map (line q' W').proj.onGlobal 1).apply lineCoords = lineCoords :=
    (congrArg (LineIsometry.apply · _) (LineIsometry.mapHom _).map_one).trans
      (LineIsometry.apply_one _)
  exact congrArg LinePoint.time
    (((productCoords q W).coords_move (productCoords q' W') f 1).trans h)

/-- The isometry keeps the time of points. -/
theorem lineTime_isometry (x : overOpens W') : lineTime ((isometry f).map x) = lineTime x := by
  refine (time_productCoords (q := q) _).symm.trans
    (((productCoords q W).time_move (productCoords q' W') f 1 x).trans ?_)
  rw [time_productCoords]
  exact (congrArg (· + _) (map_zero _)).trans (zero_add _)

/-- The map `(s, t, θ) ↦ (f s, t, θ)` of the lines as objects. -/
def map : LineObject.Map f (line q' W') (line q W) where
  germ := Quot.mk _ ⟨.ofHom (isometry f).map, fun _ _ => trivial, by
    rintro _ ⟨x, hx, rfl⟩
    exact range_incl_line.superset ((lineTime_isometry f x.1).trans (range_incl_line.subset hx))⟩
  exists_isMap := by
    refine ⟨_, rfl, (isometry f).isIsometry, ⟨fun _ => trivial, ?_⟩, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := exists_eq_zeroIncl_comp (W := W) (fun _ h => h) (mem_overOpens 0) (q := q)
        (g := (isometry f).map.comp (line q' W').incl) ((onGlobal_comp _ _ _).trans
          ((congrArg (line q' W').incl.onGlobal (onGlobal_isometry f)).trans
            (zeroIncl_last (mem_overOpens 0))))
      exact ⟨k, (congrArg (isometry f).map.comp (incl_comp_lift (line q' W').incl (U := ⊤)
        fun _ => trivial)).trans hk⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.trans_eq (lineTime_isometry f x.1).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact (lineTime_isometry f x.1).trans_lt hx

/-- The map is bijective on the fibres of the cores. -/
theorem isFibrewise_map : (map f).IsFibrewise := by
  have hp (x : overOpens W') : (line q W).proj ((isometry f).map x) = f ((line q' W').proj x) :=
    (productCoords q W).proj_move (productCoords q' W') f 1 x
  have ht {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} {x : overOpens W}
      (hx : x ∈ range (line q W).incl) : (productCoords q W).time x = 0 :=
    (time_productCoords x).trans (range_incl_line.subset hx)
  refine fun s => ⟨fun x hx => (hp x.1).trans (congrArg f hx), fun x hx y hy _ => ?_,
    fun y hy => ?_⟩
  · exact Subtype.ext ((productCoords q' W').ext (hx.trans hy.symm) ((ht x.2).trans (ht y.2).symm))
  · have hs : (line q' W').proj ((line q' W').incl s) = s :=
      proj_zeroIncl (fun _ h => h) (mem_overOpens 0) s
    refine ⟨⟨(line q' W').incl s, mem_range_self s⟩, hs, Subtype.ext ((productCoords q W).ext
      ((hp _).trans ((congrArg f hs).trans hy.symm)) (Eq.trans ?_ (ht y.2).symm))⟩
    exact ht ((map f).germ.toFun ⟨_, mem_range_self s⟩).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

/-- The map of the lines over a manifold `X`. -/
def mapOver (u : MapToManifold I X (line q W).total) :
    LineBordism.Over.Map f (.refl ⟨line q' W', u.comp (isometry f).map⟩) (.refl ⟨line q W, u⟩) :=
  .ofObject (map f) (isFibrewise_map f) ⟨_, rfl, (u.comp_comp _ _).symm⟩

end FurtherNotions.PulledLine

end
