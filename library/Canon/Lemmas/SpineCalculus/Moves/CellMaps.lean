/-
Glued tetrahedra and maps of glued tetrahedra given cell by cell.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Sides
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions

/-!
# Maps given on each tetrahedron

A triangulation of a space without ideal vertices can be given by a gluing pattern and a map of
each tetrahedron into the space, and a map out of a triangulated space by a map of each
tetrahedron that respects the gluing.

## Main definitions

* `SpineCalculus.gluedOfMaps`: the triangulation with given maps of its tetrahedra.
* `SpineCalculus.renamePoint`: a point with the vertices of its tetrahedron renamed.
* `SpineCalculus.descend`: the map out of a triangulated space with given maps on the tetrahedra.

## Main results

* `SpineCalculus.continuous_descend_family`: a continuous family of maps on the tetrahedra gives
  a continuous family of maps of the space.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

variable {M Y : Type*} [TopologicalSpace M]

/-- A point of the tetrahedron with its vertices renamed by a permutation. -/
def renamePoint (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun a => x.1 (π.symm a), fun _ => x.2.1 _, (Equiv.sum_comp π.symm x.1).trans x.2.2⟩

/-- Renaming by the identity changes nothing. -/
@[simp] theorem renamePoint_one (x : stdSimplex ℝ (Fin 4)) : renamePoint 1 x = x :=
  rfl

/-- Renaming twice is renaming by the composite. -/
theorem renamePoint_renamePoint (π ρ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    renamePoint ρ (renamePoint π x) = renamePoint (ρ * π) x :=
  rfl

/-- Renaming carries a vertex to the renamed vertex. -/
theorem renamePoint_vertex (π : Equiv.Perm (Fin 4)) (a : Fin 4) :
    renamePoint π ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ =
      ⟨Pi.single (π a) 1, single_mem_stdSimplex ℝ (π a)⟩ :=
  Subtype.ext (funext fun b => by simp [renamePoint, Pi.single_apply, Equiv.symm_apply_eq])

/-- The coordinate of a renamed point at the new name of a vertex is the old one. -/
@[simp] theorem renamePoint_apply_apply (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4))
    (a : Fin 4) : (renamePoint π x : Fin 4 → ℝ) (π a) = (x : Fin 4 → ℝ) a :=
  congrArg (x : Fin 4 → ℝ) (π.symm_apply_apply a)

/-- A point with the coordinates of another at the new names of the vertices is the renamed one. -/
theorem eq_renamePoint {π : Equiv.Perm (Fin 4)} {x y : stdSimplex ℝ (Fin 4)}
    (h : ∀ a, (y : Fin 4 → ℝ) (π a) = (x : Fin 4 → ℝ) a) : y = renamePoint π x := by
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨a, rfl⟩ := π.surjective c
  exact (h a).trans (renamePoint_apply_apply π x a).symm

/-- The tetrahedra without cut corners are compact. -/
instance compactSpace_stdSimplexFour : CompactSpace (stdSimplex ℝ (Fin 4)) :=
  isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))

/-- A tetrahedron with no ideal vertex is compact. -/
theorem isCompact_truncatedTetrahedron (I : Fin 4 → Prop) :
    IsCompact (TuraevViro.truncatedTetrahedron I) := by
  refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_ fun x hx => hx.1
  have h : TuraevViro.truncatedTetrahedron I =
      stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ (_ : I a), {x : Fin 4 → ℝ | x a ≤ 2 / 3} := by
    ext x
    simp [TuraevViro.truncatedTetrahedron]
  rw [h]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply a) continuous_const)

/-- A glued space is compact. -/
theorem compactSpace_gluedSpace {Tet Face : Type} [Finite Tet] (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4)) (ideal : Tet → Fin 4 → Prop) :
    CompactSpace (GluedSpace side perm ideal) := by
  have : ∀ t, CompactSpace (TuraevViro.truncatedTetrahedron (ideal t)) := fun t =>
    isCompact_iff_compactSpace.1 (isCompact_truncatedTetrahedron _)
  exact inferInstanceAs (CompactSpace (Quot (GlueStep side perm ideal)))

section OfMaps

variable {Tet Face : Type} [Fintype Tet] [Fintype Face] (side : Face × Bool ≃ Tet × Fin 4)
  (perm : Face → Equiv.Perm (Fin 4))

/-- The point with given coordinates of a glued space without ideal vertices. -/
def gluedMk (t : Tet) (x : stdSimplex ℝ (Fin 4)) : GluedSpace side perm fun _ _ => False :=
  Quot.mk _ ⟨t, x.1, x.2, fun _ h => h.elim⟩

omit [Fintype Tet] [Fintype Face] in
/-- Corresponding points of the two sides of a face are one point of the glued space. -/
theorem gluedMk_perm (f : Face) {x y : stdSimplex ℝ (Fin 4)}
    (hx : (x : Fin 4 → ℝ) (side (f, false)).2 = 0) (hy : (y : Fin 4 → ℝ) = x ∘ (perm f).symm) :
    gluedMk side perm (side (f, true)).1 y = gluedMk side perm (side (f, false)).1 x :=
  (Quot.sound ⟨f, rfl, hx, rfl, hy⟩).symm

variable [T2Space M]

/-- The triangulation with a given gluing pattern and given maps of its tetrahedra, which agree on
glued points, cover the space and separate the points that are not glued. -/
@[reducible]
def gluedOfMaps (hapex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    (φ : Tet → stdSimplex ℝ (Fin 4) → M) (hφ : ∀ t, Continuous (φ t))
    (hglue : ∀ (f : Face) (x y : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) (side (f, false)).2 = 0 →
      (y : Fin 4 → ℝ) = x ∘ (perm f).symm → φ (side (f, false)).1 x = φ (side (f, true)).1 y)
    (hsurj : ∀ p, ∃ t x, φ t x = p)
    (hinj : ∀ t u x y, φ t x = φ u y → gluedMk side perm t x = gluedMk side perm u y) :
    GluedTetrahedra M where
  Tet := Tet
  Face := Face
  side := side
  perm := perm
  perm_apex := hapex
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    have : CompactSpace (GluedSpace side perm fun _ _ => False) := compactSpace_gluedSpace _ _ _
    let q : GluedSpace side perm (fun _ _ => False) → M :=
      Quot.lift (fun p => φ p.1 ⟨p.2.1, p.2.2.1⟩) fun p q hpq => by
        obtain ⟨t, x⟩ := p
        obtain ⟨u, y⟩ := q
        obtain ⟨f, h1, h0, h2, hy⟩ := hpq
        dsimp only at h1 h0 h2 hy
        subst h1 h2
        exact hglue f _ _ h0 hy
    have hc : Continuous q := continuous_quot_lift _ (continuous_sigma fun t =>
      (hφ t).comp (continuous_subtype_val.subtype_mk _))
    have hb : Function.Bijective q := ⟨fun p p' h => by
      induction p using Quot.ind with | mk z =>
      induction p' using Quot.ind with | mk z' =>
      exact hinj z.1 z'.1 _ _ h, fun p =>
        let ⟨t, x, h⟩ := hsurj p
        ⟨gluedMk side perm t x, h⟩⟩
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hb) hc

end OfMaps

variable {T : GluedTetrahedra M}

/-- The point with given coordinates of a quasi-regular triangulation. -/
def tetMap (hT : T.IsQuasiRegular) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : M :=
  T.tetrahedronMap t (simplexPoint hT t x)

/-- Every point has coordinates in some tetrahedron. -/
theorem exists_tetMap_eq (hT : T.IsQuasiRegular) (p : M) : ∃ t x, tetMap hT t x = p := by
  obtain ⟨z, rfl⟩ := T.homeo.surjective p
  induction z using Quot.ind with | mk z =>
  exact ⟨z.1, ⟨z.2.1, z.2.2.1⟩, rfl⟩

/-- The maps of the tetrahedra are continuous. -/
theorem continuous_tetMap (hT : T.IsQuasiRegular) (t : T.Tet) : Continuous (tetMap hT t) :=
  T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_subtype_val.subtype_mk _)))

/-- The maps of the tetrahedra are injective. -/
theorem tetMap_injective (hT : T.IsQuasiRegular) (t : T.Tet) : Function.Injective (tetMap hT t) :=
  fun _ _ h => Subtype.ext (congrArg
    (fun w : TuraevViro.truncatedTetrahedron (T.ideal t) => (w : Fin 4 → ℝ)) (hT.2 t h))

/-- Corresponding points of glued sides are one point. -/
theorem tetMap_perm (hT : T.IsQuasiRegular) (f : T.Face) {x y : stdSimplex ℝ (Fin 4)}
    (hx : (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0)
    (hy : (y : Fin 4 → ℝ) = x ∘ (T.perm f).symm) :
    tetMap hT (T.side (f, true)).1 y = tetMap hT (T.side (f, false)).1 x :=
  congrArg T.homeo (Quot.sound ⟨f, rfl, hx, rfl, hy⟩).symm

/-- An inner point has coordinates in one tetrahedron only. -/
theorem eq_of_tetMap_eq_of_forall_ne_zero (hT : T.IsQuasiRegular) {t u : T.Tet}
    {x y : stdSimplex ℝ (Fin 4)} (hx : ∀ b, (x : Fin 4 → ℝ) b ≠ 0)
    (h : tetMap hT t x = tetMap hT u y) : t = u ∧ x = y :=
  (eq_of_tetrahedronMap_eq_of_ne_zero T (x := simplexPoint hT t x) (y := simplexPoint hT u y) hx
    h).imp_right Subtype.ext

open Classical in
/-- A map out of the space given on each tetrahedron, the glued points having one value. -/
def descend (hT : T.IsQuasiRegular) (g : T.Tet → stdSimplex ℝ (Fin 4) → Y) (p : M) : Y :=
  let h := exists_tetMap_eq hT p
  g h.choose h.choose_spec.choose

/-- The value of a map given on each tetrahedron at a point with given coordinates. -/
theorem descend_tetMap (hT : T.IsQuasiRegular) {g : T.Tet → stdSimplex ℝ (Fin 4) → Y}
    (hg : ∀ (f : T.Face) (x y : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      (y : Fin 4 → ℝ) = x ∘ (T.perm f).symm →
        g (T.side (f, false)).1 x = g (T.side (f, true)).1 y)
    (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : descend hT g (tetMap hT t x) = g t x := by
  set h := exists_tetMap_eq hT (tetMap hT t x)
  refine QuotInvariant.apply_eq_of_mk_eq (r := GlueStep T.side T.perm T.ideal)
    (f := fun p => g p.1 ⟨p.2.1, p.2.2.1⟩) ?_
    (a := ⟨h.choose, simplexPoint hT _ h.choose_spec.choose⟩) (b := ⟨t, simplexPoint hT t x⟩)
    (T.homeo.injective h.choose_spec.choose_spec)
  rintro ⟨t, x⟩ ⟨u, y⟩ ⟨f, h1, h0, h2, hy⟩
  dsimp only at h1 h0 h2 hy
  subst h1 h2
  exact hg f _ _ h0 hy

/-- A continuous family of maps given on each tetrahedron is continuous in both arguments. -/
theorem continuous_descend_family [T2Space M] {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [T2Space P] [TopologicalSpace Y] (hT : T.IsQuasiRegular)
    {g : P → T.Tet → stdSimplex ℝ (Fin 4) → Y}
    (hg : ∀ r (f : T.Face) (x y : stdSimplex ℝ (Fin 4)),
      (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 → (y : Fin 4 → ℝ) = x ∘ (T.perm f).symm →
        g r (T.side (f, false)).1 x = g r (T.side (f, true)).1 y)
    (hc : ∀ t, Continuous fun p : P × stdSimplex ℝ (Fin 4) => g p.1 t p.2) :
    Continuous fun p : P × M => descend hT (g p.1) p.2 := by
  let q : (Σ _ : T.Tet, P × stdSimplex ℝ (Fin 4)) → P × M :=
    fun p => (p.2.1, tetMap hT p.1 p.2.2)
  have hq : Continuous q := continuous_sigma fun t =>
    continuous_fst.prodMk ((continuous_tetMap hT t).comp continuous_snd)
  have hs : Function.Surjective q := fun ⟨r, p⟩ =>
    let ⟨t, x, h⟩ := exists_tetMap_eq hT p
    ⟨⟨t, r, x⟩, Prod.ext rfl h⟩
  have hquot := hq.isClosedMap.isQuotientMap hq hs
  rw [hquot.continuous_iff]
  exact (continuous_sigma hc).congr fun p => (descend_tetMap hT (hg p.2.1) p.1 p.2.2).symm

end SpineCalculus

end
