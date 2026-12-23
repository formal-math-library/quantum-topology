import Canon.Lemmas.CategoryTheory.CellComplexClass
import Canon.Lemmas.Topology.BallExtension
import Canon.Lemmas.Topology.GSpace.ActionCells
import Canon.Topology.GSpace.FreeCellComplex
import Mathlib.Topology.CompactOpen

/-!
# Maps from free `G`-cell complexes to contractible `G`-spaces

A free `G`-cell complex has an equivariant map to every `G`-space with contractible underlying
space, and any two such maps are equivariantly homotopic: the free cells `G × ∂Dⁿ ⟶ G × Dⁿ` lift
against the map to a point of such a `G`-space and against the map from its space of paths to
its square, because every map of a sphere to a contractible space extends to the ball.

* `TopGSpace.IsFreeCellComplex.nonempty_hom`: the existence of a map.
* `TopGSpace.IsFreeCellComplex.exists_homotopy`: the homotopy between two maps.
-/

universe u

open CategoryTheory HomotopicalAlgebra MorphismProperty TopCat unitInterval Metric

namespace TopGSpace

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The square `Y × Y` of a `G`-space, with the diagonal action. -/
def square (Y : TopGSpace G) : TopGSpace G :=
  ⟨{  V := TopCat.of (Y.obj.V × Y.obj.V)
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun p => ((Y.obj.ρ g).hom p.1, (Y.obj.ρ g).hom p.2), by fun_prop⟩
          map_one' := TopCat.ext fun p =>
            Prod.ext (ConcreteCategory.congr_hom Y.obj.ρ.map_one p.1)
              (ConcreteCategory.congr_hom Y.obj.ρ.map_one p.2)
          map_mul' g h := TopCat.ext fun p =>
            Prod.ext (ConcreteCategory.congr_hom (Y.obj.ρ.map_mul g h) p.1)
              (ConcreteCategory.congr_hom (Y.obj.ρ.map_mul g h) p.2) } },
    show Continuous fun q : G × (Y.obj.V × Y.obj.V) =>
        ((Y.obj.ρ q.1).hom q.2.1, (Y.obj.ρ q.1).hom q.2.2) from
      (Y.property.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (Y.property.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- The space of paths `I → Y` of a `G`-space, `G` acting pointwise. -/
def pathsObj (Y : TopGSpace G) : TopGSpace G :=
  ⟨{  V := TopCat.of C(I, Y.obj.V)
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun γ => (Y.obj.ρ g).hom.comp γ,
            ContinuousMap.continuous_postcomp _⟩
          map_one' := TopCat.ext fun γ => ContinuousMap.ext fun t =>
            ConcreteCategory.congr_hom Y.obj.ρ.map_one (γ t)
          map_mul' g h := TopCat.ext fun γ => ContinuousMap.ext fun t =>
            ConcreteCategory.congr_hom (Y.obj.ρ.map_mul g h) (γ t) } },
    show Continuous fun q : G × C(I, Y.obj.V) => (Y.obj.ρ q.1).hom.comp q.2 from
      ContinuousMap.continuous_of_continuous_uncurry _
        (show Continuous fun r : (G × C(I, Y.obj.V)) × I => (Y.obj.ρ r.1.1).hom (r.1.2 r.2) from
          Y.property.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).eval continuous_snd)))⟩

/-- The two ends of a path, an equivariant map from the paths to the square. -/
def endsHom (Y : TopGSpace G) : pathsObj Y ⟶ square Y :=
  ObjectProperty.homMk
    ⟨TopCat.ofHom (X := TopCat.of C(I, Y.obj.V)) (Y := TopCat.of (Y.obj.V × Y.obj.V))
      ⟨fun γ => (γ 0, γ 1), by fun_prop⟩, fun _ => rfl⟩

/-- The pair of two equivariant maps, an equivariant map to the square. -/
def pairHom {X Y : TopGSpace G} (f₀ f₁ : X ⟶ Y) : X ⟶ square Y :=
  ObjectProperty.homMk
    ⟨TopCat.ofHom (Y := TopCat.of (Y.obj.V × Y.obj.V))
      ⟨fun x => (f₀.hom.hom x, f₁.hom.hom x), by fun_prop⟩,
      fun g => TopCat.ext fun x => Prod.ext (Action.hom_apply_smul f₀ g x)
        (Action.hom_apply_smul f₁ g x)⟩

/-- The one-point `G`-space. -/
def point (G : Type u) [Group G] [TopologicalSpace G] : TopGSpace G :=
  ⟨Action.trivial G (TopCat.of PUnit.{u + 1}), continuous_snd⟩

variable [IsTopologicalGroup G]

/-- The equivariant extension `(g, b) ↦ g • k b` to `G × B` of a map `k` of spaces. -/
def translationDesc {B : TopCat.{u}} (Z : TopGSpace G) (k : C(B, Z.obj.V)) :
    (translation G).obj B ⟶ Z :=
  ObjectProperty.homMk
    ⟨TopCat.ofHom (X := TopCat.of (G × B))
      ⟨fun p => (Z.obj.ρ p.1).hom (k p.2),
        Z.property.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd))⟩,
      fun g => TopCat.ext fun p =>
        ConcreteCategory.congr_hom (Z.obj.ρ.map_mul g p.1) (k p.2)⟩

/-- An equivariant map out of `G × B` is the translate of its values on `{1} × B`. -/
theorem translation_hom_apply {B : TopCat.{u}} {Z : TopGSpace G}
    (f : (translation G).obj B ⟶ Z) (g : G) (b : B) :
    f.hom.hom ((g, b) : G × B) = (Z.obj.ρ g).hom (f.hom.hom ((1, b) : G × B)) := by
  have h := Action.hom_apply_smul f g ((1, b) : G × B)
  change f.hom.hom ((g * 1, b) : G × B) = _ at h
  rwa [mul_one] at h

/-- A free cell lifts against a map `p` once every square of spaces over it does. -/
theorem hasLiftingProperty_cell {Z W : TopGSpace G} (p : Z ⟶ W) (n : ℕ)
    (hp : ∀ (h : C(diskBoundary.{u} n, Z.obj.V)) (k : C(disk.{u} n, W.obj.V)),
      (∀ a, p.hom.hom (h a) = k (diskBoundaryInclusion n a)) →
      ∃ l : C(disk.{u} n, Z.obj.V),
        (∀ a, l (diskBoundaryInclusion n a) = h a) ∧ ∀ b, p.hom.hom (l b) = k b) :
    HasLiftingProperty ((translation G).map (diskBoundaryInclusion.{u} n)) p :=
  ⟨fun {t b} sq => by
    obtain ⟨l, hl, hl'⟩ := hp
      ⟨fun a => t.hom.hom ((1, a) : G × _), t.hom.hom.hom.continuous.comp
        (continuous_const.prodMk continuous_id : Continuous fun a => ((1, a) : G × _))⟩
      ⟨fun a => b.hom.hom ((1, a) : G × _), b.hom.hom.hom.continuous.comp
        (continuous_const.prodMk continuous_id : Continuous fun a => ((1, a) : G × _))⟩
      fun a => congrArg (fun f : _ ⟶ W => f.hom.hom ((1, a) : G × _)) sq.w
    exact ⟨⟨{
      l := translationDesc Z l
      fac_left := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun q => by
        obtain ⟨g, a⟩ := q
        exact (congrArg (Z.obj.ρ g).hom (hl a)).trans (translation_hom_apply t g a).symm))
      fac_right := ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun q => by
        obtain ⟨g, a⟩ := q
        exact (Action.hom_apply_smul p g (l a)).trans
          ((congrArg (W.obj.ρ g).hom (hl' a)).trans (translation_hom_apply b g a).symm))) }⟩⟩⟩

/-- A map of the boundary of a disk to a contractible space extends to the disk. -/
theorem exists_extend_disk (n : ℕ) {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y]
    (h : C(diskBoundary.{u} n, Y)) :
    ∃ l : C(disk.{u} n, Y), ∀ a, l (diskBoundaryInclusion n a) = h a := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_sphere
    (V := EuclideanSpace ℝ (Fin n)) (h.comp ⟨ULift.up, continuous_uliftUp⟩)
  exact ⟨g.comp ⟨ULift.down, continuous_uliftDown⟩, fun a => hg a.down⟩

/-- If every map to `Y` of the unit sphere of `ℝⁿ × ℝ` extends to the unit ball, then two maps of
a disk to `Y`, and a homotopy between their restrictions to the boundary, extend to a homotopy
between them. -/
theorem exists_extend_cylinder_of_sphere (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (hY : ∀ φ : C(sphere (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1, Y),
      ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1, Y),
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1,
          g ⟨x.1, sphere_subset_closedBall x.2⟩ = φ x)
    (f₀ f₁ : C(disk.{u} n, Y)) (h : C(diskBoundary.{u} n, C(I, Y)))
    (h₀ : ∀ a, h a 0 = f₀ (diskBoundaryInclusion n a))
    (h₁ : ∀ a, h a 1 = f₁ (diskBoundaryInclusion n a)) :
    ∃ l : C(disk.{u} n, C(I, Y)), (∀ a, l (diskBoundaryInclusion n a) = h a) ∧
      (∀ b, l b 0 = f₀ b) ∧ ∀ b, l b 1 = f₁ b := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1
  -- the three pieces of the boundary of the cylinder
  have hS : ∀ x : S, ‖x.1.1‖ ≤ 1 ∧ |x.1.2| ≤ 1 ∧ (|x.1.2| = 1 ∨ ‖x.1.1‖ = 1) := fun x => by
    have h := norm_eq_of_mem_sphere x
    rw [Prod.norm_def, Real.norm_eq_abs] at h
    refine ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le, ?_⟩
    rcases max_choice ‖x.1.1‖ |x.1.2| with e | e <;> rw [e] at h
    · exact Or.inr h
    · exact Or.inl h
  let toDisk : S → disk.{u} n := fun x => ⟨⟨x.1.1, mem_closedBall_zero_iff.2 (hS x).1⟩⟩
  have htoDisk : Continuous toDisk := by fun_prop
  let time : S → I := fun x => ⟨(x.1.2 + 1) / 2, by
    have := abs_le.1 (hS x).2.1
    constructor <;> linarith⟩
  have htime : Continuous time := by fun_prop
  let A : Set S := {x | x.1.2 = -1}
  let B : Set S := {x | x.1.2 = 1}
  let C' : Set S := {x | ‖x.1.1‖ = 1}
  let φA : S → Y := fun x => f₀ (toDisk x)
  let φB : S → Y := fun x => f₁ (toDisk x)
  open Classical in
  let φ : S → Y := fun x =>
    if hC : ‖x.1.1‖ = 1 then h ⟨⟨x.1.1, mem_sphere_zero_iff_norm.2 hC⟩⟩ (time x)
    else if x.1.2 = -1 then φA x else φB x
  have hφA : ∀ x ∈ A, φ x = φA x := fun x hx => by
    by_cases hC : ‖x.1.1‖ = 1
    · rw [show φ x = h ⟨⟨x.1.1, mem_sphere_zero_iff_norm.2 hC⟩⟩ (time x) from dif_pos hC,
        show time x = 0 from Subtype.ext (by simp [time, show x.1.2 = -1 from hx])]
      exact h₀ _
    · exact (dif_neg hC).trans (if_pos hx)
  have hφB : ∀ x ∈ B, φ x = φB x := fun x hx => by
    by_cases hC : ‖x.1.1‖ = 1
    · rw [show φ x = h ⟨⟨x.1.1, mem_sphere_zero_iff_norm.2 hC⟩⟩ (time x) from dif_pos hC,
        show time x = 1 from Subtype.ext (by simp [time, show x.1.2 = 1 from hx])]
      exact h₁ _
    · refine (dif_neg hC).trans (if_neg ?_)
      rw [show x.1.2 = 1 from hx]
      norm_num
  have hcA : ContinuousOn φ A :=
    (f₀.continuous.comp htoDisk).continuousOn.congr hφA
  have hcB : ContinuousOn φ B :=
    (f₁.continuous.comp htoDisk).continuousOn.congr hφB
  have hcC : ContinuousOn φ C' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : C'.domRestrict φ =
        fun x : C' => h ⟨⟨x.1.1.1, mem_sphere_zero_iff_norm.2 x.2⟩⟩ (time x.1) :=
      funext fun x => dif_pos x.2
    rw [e]
    have hb : Continuous fun x : C' =>
        (⟨⟨x.1.1.1, mem_sphere_zero_iff_norm.2 x.2⟩⟩ : diskBoundary.{u} n) := by
      exact continuous_uliftUp.comp ((continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    exact (h.continuous.comp hb).eval (htime.comp continuous_subtype_val)
  have hcov : A ∪ B ∪ C' = Set.univ := Set.eq_univ_of_forall fun x => by
    rcases (hS x).2.2 with e | e
    · rcases (abs_eq zero_le_one).1 e with e | e
      · exact Or.inl (Or.inr e)
      · exact Or.inl (Or.inl e)
    · exact Or.inr e
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  have hC : IsClosed C' := isClosed_eq (by fun_prop) continuous_const
  have hcont : Continuous φ := by
    rw [← continuousOn_univ, ← hcov]
    exact (hcA.union_of_isClosed hcB hA hB).union_of_isClosed hcC (hA.union hB) hC
  obtain ⟨g, hg⟩ := hY ⟨φ, hcont⟩
  let point : disk.{u} n × I → closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1 := fun p =>
    ⟨((p.1.down : EuclideanSpace ℝ (Fin n)), 2 * (p.2 : ℝ) - 1), by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨mem_closedBall_zero_iff.1 p.1.down.2, ?_⟩
      rw [Real.norm_eq_abs, abs_le]
      have := p.2.2.1; have := p.2.2.2
      constructor <;> linarith⟩
  let L : C(disk.{u} n × I, Y) := g.comp ⟨point, by fun_prop⟩
  have hL : ∀ (p : disk.{u} n × I) (hp : (point p).1 ∈ S), L p = φ ⟨(point p).1, hp⟩ :=
    fun p hp => hg ⟨(point p).1, hp⟩
  have hmem : ∀ p : disk.{u} n × I,
      ‖(p.1.down : EuclideanSpace ℝ (Fin n))‖ = 1 ∨ (p.2 = 0 ∨ p.2 = 1) → (point p).1 ∈ S := by
    intro p hp
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 (point p).2) ?_
    rcases hp with e | e | e
    · exact e.ge.trans (le_max_left _ _)
    all_goals refine le_trans ?_ (le_max_right _ _); simp [point, e] <;> norm_num
  refine ⟨L.curry, fun a => ContinuousMap.ext fun t => ?_, fun b => ?_, fun b => ?_⟩
  · have ha : ‖(a.down : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere a.down
    refine (hL (diskBoundaryInclusion n a, t) (hmem _ (Or.inl ha))).trans ((dif_pos ha).trans ?_)
    exact congrArg (h a) (Subtype.ext (by change (2 * (t : ℝ) - 1 + 1) / 2 = t; ring))
  · refine (hL (b, 0) (hmem _ (Or.inr (Or.inl rfl)))).trans ((hφA _ ?_).trans rfl)
    change 2 * ((0 : I) : ℝ) - 1 = -1
    simp
  · refine (hL (b, 1) (hmem _ (Or.inr (Or.inr rfl)))).trans ((hφB _ ?_).trans rfl)
    change 2 * ((1 : I) : ℝ) - 1 = 1
    norm_num

/-- Two maps of a disk to a contractible space, and a homotopy between their restrictions to
the boundary, extend to a homotopy between them. -/
theorem exists_extend_cylinder (n : ℕ) {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y]
    (f₀ f₁ : C(disk.{u} n, Y)) (h : C(diskBoundary.{u} n, C(I, Y)))
    (h₀ : ∀ a, h a 0 = f₀ (diskBoundaryInclusion n a))
    (h₁ : ∀ a, h a 1 = f₁ (diskBoundaryInclusion n a)) :
    ∃ l : C(disk.{u} n, C(I, Y)), (∀ a, l (diskBoundaryInclusion n a) = h a) ∧
      (∀ b, l b 0 = f₀ b) ∧ ∀ b, l b 1 = f₁ b :=
  exists_extend_cylinder_of_sphere n (fun φ => φ.exists_extend_sphere) f₀ f₁ h h₀ h₁

/-- A free `G`-cell complex has an equivariant map to every `G`-space whose underlying space is
contractible. -/
theorem IsFreeCellComplex.nonempty_hom {X : TopGSpace G} (hX : IsFreeCellComplex G X)
    (Y : TopGSpace G) [ContractibleSpace Y.obj.V] : Nonempty (X ⟶ Y) := by
  have : IsEmpty (empty G).obj.V := inferInstanceAs (IsEmpty PEmpty)
  let p : Y ⟶ point G := Action.toTrivialPoint Y continuous_snd
  have : HasLiftingProperty (emptyHom G X) p := hasLiftingProperty_of_transfiniteCompositions _
    ((exists_relativeCellComplex_iff _ _).1 hX) p fun n => hasLiftingProperty_cell p n
      fun h _ _ => by
        obtain ⟨l, hl⟩ := exists_extend_disk n h
        exact ⟨l, hl, fun _ => rfl⟩
  have sq : CommSq (Action.homOfIsEmpty (empty G) Y) (emptyHom G X) p
      (Action.toTrivialPoint X continuous_snd : X ⟶ point G) := ⟨Action.hom_ext_of_isEmpty _ _⟩
  have := HasLiftingProperty.sq_hasLift sq
  exact ⟨sq.lift⟩

/-- Two equivariant maps from a free `G`-cell complex to a `G`-space whose underlying space is
contractible are equivariantly homotopic. -/
theorem IsFreeCellComplex.exists_homotopy {X Y : TopGSpace G} (hX : IsFreeCellComplex G X)
    [ContractibleSpace Y.obj.V] (f₀ f₁ : X ⟶ Y) :
    ∃ H : C(I × X.obj.V, Y.obj.V),
      (∀ x, H (0, x) = f₀.hom.hom x) ∧ (∀ x, H (1, x) = f₁.hom.hom x) ∧
        ∀ (g : G) t x, H (t, (X.obj.ρ g).hom x) = (Y.obj.ρ g).hom (H (t, x)) := by
  have : IsEmpty (empty G).obj.V := inferInstanceAs (IsEmpty PEmpty)
  have := hasLiftingProperty_of_transfiniteCompositions _
    ((exists_relativeCellComplex_iff _ _).1 hX) (endsHom Y) fun n =>
      hasLiftingProperty_cell (endsHom Y) n fun h k hk => by
        obtain ⟨l, hl, hl₀, hl₁⟩ := exists_extend_cylinder n
          ⟨fun b => (k b).1, by fun_prop⟩ ⟨fun b => (k b).2, by fun_prop⟩ h
          (fun a => congrArg Prod.fst (hk a)) fun a => congrArg Prod.snd (hk a)
        exact ⟨l, hl, fun b => Prod.ext (hl₀ b) (hl₁ b)⟩
  have sq : CommSq (Action.homOfIsEmpty (empty G) (pathsObj Y)) (emptyHom G X) (endsHom Y)
      (pairHom f₀ f₁) := ⟨Action.hom_ext_of_isEmpty _ _⟩
  let l : C(X.obj.V, C(I, Y.obj.V)) := sq.lift.hom.hom.hom
  refine ⟨l.uncurry.comp ⟨Prod.swap, continuous_swap⟩, fun x => ?_, fun x => ?_, fun g t x => ?_⟩
  · exact congrArg (fun φ : X ⟶ square Y => (φ.hom.hom x).1) sq.fac_right
  · exact congrArg (fun φ : X ⟶ square Y => (φ.hom.hom x).2) sq.fac_right
  · exact congrArg (fun γ : C(I, Y.obj.V) => γ t) (Action.hom_apply_smul sq.lift g x)

end TopGSpace
