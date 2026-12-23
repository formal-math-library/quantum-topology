import Canon.Lemmas.Supergeometry.Line.Domain
import Canon.Lemmas.Supergeometry.LineLocalIsometry
import Canon.Lemmas.Supergeometry.LocalIso

/-!
# Families with global coordinates

## Main definitions

* `Supermanifold.LineFamily.GlobalCoords Y`: coordinates that identify the family `Y` over `S` with
  `S × ℝ^{1|1}`.
* `Supermanifold.LineFamily.GlobalCoords.isometry`: isometries of the line that depend on the
  parameters, as isometries of such families.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

/-- The isometries that move the time by a real number and multiply the odd coordinate by a sign. -/
def constantIsometry (A : SuperCommAlgebra.{u}) : Multiplicative ℝ × ℤˣ →* LineIsometry A where
  toFun x := ⟨algebraMap ℝ A x.1.toAdd, .ofParts ((x.2 : ℤ) : A) 0 (map_intCast _ _)
    (by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]) (by rw [map_zero, neg_zero]),
    A.parity.commutes _⟩
  map_one' := LineIsometry.ext (map_zero _) (SuperCommAlgebra.OddIsometry.ext Int.cast_one rfl)
  map_mul' x y := by
    refine LineIsometry.ext ?_ (SuperCommAlgebra.OddIsometry.ext ?_ ?_) <;>
      simp [LineIsometry.translation]

theorem constantIsometry_map {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B)
    (x : Multiplicative ℝ × ℤˣ) : (constantIsometry A x).map f = constantIsometry B x :=
  LineIsometry.ext (f.toAlgHom.commutes _)
    (SuperCommAlgebra.OddIsometry.ext (map_intCast f.toAlgHom _) (map_zero f.toAlgHom))

namespace LineFamily

variable {S S' S'' T : Supermanifold.{u}} {Y : LineFamily S} {Y' : LineFamily S'}
  {Y'' : LineFamily S''}

/-- Coordinates on all of a family over `S` that identify it with `S × ℝ^{1|1}`. -/
structure GlobalCoords (Y : LineFamily S) where
  /-- The coordinates. -/
  coords : LinePoint (Y.total.functions ⊤)
  mem_atlas : (⟨⊤, coords⟩ : LineChart Y.total) ∈ Y.atlas
  surjective : Function.Surjective (LineChart.position Y.proj ⟨⊤, coords⟩)

namespace GlobalCoords

variable (c : GlobalCoords Y) (c' : GlobalCoords Y') (c'' : GlobalCoords Y'')

/-- The chart. -/
abbrev chart : LineChart Y.total := ⟨⊤, c.coords⟩

/-- Morphisms to the family are given by a morphism to the parameter space and a point of the
line. -/
theorem existsUnique_hom (f : Hom T S) (m : LinePoint (T.functions ⊤)) :
    ∃! g : Hom T Y.total, Y.proj.comp g = f ∧ c.coords.map g.onGlobal = m := by
  obtain ⟨g, ⟨-, hg, hm⟩, hu⟩ := (Y.isOpenEmbedding _ c.mem_atlas).2 T f m fun _ => c.surjective _
  exact ⟨g, ⟨hg, (LineChart.coords_pullback_eq_iff (c := c.chart) fun _ => trivial).1 hm⟩,
    fun k hk => hu k ⟨fun _ => trivial, hk.1,
      (LineChart.coords_pullback_eq_iff (c := c.chart) fun _ => trivial).2 hk.2⟩⟩

theorem hom_ext {g k : Hom T Y.total} (h : Y.proj.comp g = Y.proj.comp k)
    (h' : c.coords.map g.onGlobal = c.coords.map k.onGlobal) : g = k :=
  (c.existsUnique_hom (Y.proj.comp k) (c.coords.map k.onGlobal)).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- The morphism over `f` that is given in coordinates by an isometry of the line depending on the
parameters. -/
def move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) : Hom Y'.total Y.total :=
  (c.existsUnique_hom (f.comp Y'.proj) ((g.map Y'.proj.onGlobal).apply c'.coords)).choose

theorem proj_comp_move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) :
    Y.proj.comp (c.move c' f g) = f.comp Y'.proj :=
  (c.existsUnique_hom _ _).choose_spec.1.1

theorem coords_move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) :
    c.coords.map (c.move c' f g).onGlobal = (g.map Y'.proj.onGlobal).apply c'.coords :=
  (c.existsUnique_hom _ _).choose_spec.1.2

theorem onGlobal_comp_hom {L M N : Supermanifold.{u}} (g : Hom M N) (f : Hom L M) :
    (g.comp f).onGlobal = f.onGlobal.comp g.onGlobal :=
  SuperCommAlgebra.Hom.ext (funext (onGlobal_comp g f))

theorem move_one : c.move c (.id S) 1 = .id Y.total := by
  refine c.hom_ext (c.proj_comp_move c _ _) ((c.coords_move c _ _).trans ?_)
  refine (congrArg (LineIsometry.apply · c.coords) (LineIsometry.mapHom _).map_one).trans ?_
  exact (LineIsometry.apply_one _).trans
    (LinePoint.ext (Y.total.restrict_refl _ _) (Y.total.restrict_refl _ _)).symm

theorem move_comp_move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) (f' : Hom S'' S')
    (g' : LineIsometry (S''.functions ⊤)) : (c.move c' f g).comp (c'.move c'' f' g') =
      c.move c'' (f.comp f') (g.map f'.onGlobal * g') := by
  refine c.hom_ext ?_ ?_
  · rw [proj_comp_move]
    exact (congrArg (Hom.comp · _) (c.proj_comp_move c' f g)).trans
      (congrArg f.comp (c'.proj_comp_move c'' f' g'))
  · have h := congrArg (LineIsometry.map · g) ((onGlobal_comp_hom Y'.proj _).symm.trans
      ((congrArg Hom.onGlobal (c'.proj_comp_move c'' f' g')).trans (onGlobal_comp_hom f' Y''.proj)))
    rw [coords_move, onGlobal_comp_hom, LineIsometry.map_mul, LineIsometry.apply_mul,
      LineIsometry.map_map, ← h, ← coords_move, ← LineIsometry.map_map, ← LineIsometry.map_apply,
      ← coords_move]
    rfl

/-- The morphism is an isometry of families. -/
def isometry (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) : Isometry f Y' Y where
  map := c.move c' f g
  proj_comp := c.proj_comp_move c' f g
  isometricAt d' hd' d hd y hy hy' := by
    refine (Y'.isometricAt d' hd' _ c'.mem_atlas y hy trivial).trans (LineChart.IsometricAt.trans ?_
      ((Y.isometricAt _ c.mem_atlas d hd _ trivial hy').map (c.proj_comp_move c' f g)))
    refine ⟨⊤, g, ⊤, le_rfl, fun _ _ => trivial, fun _ _ => trivial, trivial, ?_⟩
    refine (c.coords_move c' f g).trans (congrArg (LineIsometry.apply _) ?_)
    exact (LinePoint.ext (Y'.total.restrict_refl _ _) (Y'.total.restrict_refl _ _)).symm

/-- The time of a point. -/
def time (y : Y.total.space) : ℝ :=
  Y.total.evalAt (⟨y, trivial⟩ : (⊤ : Opens Y.total.space)) c.coords.time

/-- The points of the family are those of `S × ℝ`. -/
def homeomorph : Y.total.space ≃ₜ S.space × ℝ :=
  have h : IsHomeomorph fun y => (Y.proj y, c.time y) :=
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨((Y.isOpenEmbedding _ c.mem_atlas).1.comp
      (Homeomorph.Set.univ Y.total.space).symm.isOpenEmbedding).isEmbedding, fun x => by
        obtain ⟨y, rfl⟩ := c.surjective x
        exact ⟨y.1, rfl⟩⟩
  h.homeomorph

theorem homeomorph_apply (y : Y.total.space) : c.homeomorph y = (Y.proj y, c.time y) :=
  rfl

theorem ext {y z : Y.total.space} (h : Y.proj y = Y.proj z) (h' : c.time y = c.time z) : y = z :=
  c.homeomorph.injective (Prod.ext h h')

theorem proj_move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) (y : Y'.total.space) :
    Y.proj (c.move c' f g y) = f (Y'.proj y) :=
  congrArg (fun k : Hom Y'.total S => k y) (c.proj_comp_move c' f g)

theorem time_move (f : Hom S' S) (g : LineIsometry (S'.functions ⊤)) (y : Y'.total.space) :
    c.time (c.move c' f g y) =
      S'.evalAt (⟨Y'.proj y, trivial⟩ : (⊤ : Opens S'.space)) g.shift + c'.time y := by
  refine (evalAt_onGlobal (c.move c' f g) c.coords.time y).symm.trans ?_
  refine (congrArg (fun m => Y'.total.evalAt _ (LinePoint.time m)) (c.coords_move c' f g)).trans ?_
  refine (evalAt_time_apply (g.map Y'.proj.onGlobal) c'.coords _).trans ?_
  exact congrArg (· + _) (evalAt_onGlobal Y'.proj g.shift y)

end GlobalCoords

variable {p : ℕ}

/-- The product of a superdomain `W` with `ℝ^{1|1}`. -/
def productLine (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) : LineFamily (superDomain p q W) :=
  .ofDomain q (V := Opens.comap ⟨initial, continuous_fst.comp (initialLast p).continuous⟩ W)
    fun _ h => h

/-- The coordinates of the line on this product. -/
def productCoords (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    GlobalCoords (productLine q W) where
  coords := (domainChart q _).coords
  mem_atlas := rfl
  surjective x := by
    have e := (initialLast p).apply_symm_apply (x.1.1, x.2)
    have h : initial ((initialLast p).symm (x.1.1, x.2)) = x.1.1 := congrArg Prod.fst e
    have h' : (initialLast p).symm (x.1.1, x.2) (Fin.last p) = x.2 := congrArg Prod.snd e
    refine ⟨⟨⟨_, (congrArg (· ∈ W) h).mpr x.1.2⟩, trivial⟩, ?_⟩
    exact (position_domainChart (fun _ h => h) _).trans
      (Prod.ext (Subtype.ext ((domainProj_apply (fun _ h => h) _).trans h)) h')

end LineFamily

end Supermanifold

end
