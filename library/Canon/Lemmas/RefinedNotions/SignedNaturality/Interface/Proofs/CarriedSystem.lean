/-
Diffeomorphisms of surfaces and transitive systems of a theory of surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedSystem

/-!
# Diffeomorphisms and transitive systems

A diffeomorphism between the surfaces of two diagrams carries the circles, settings and tuples of
one transitive system to those of another one.  In a theory of surfaces its morphisms commute with
the identifications of the two systems.  So there is one morphism from the object of each vertex of
the first system to that of each vertex of the second one.

## Main definitions

* `RefinedNotions.SignedNaturality.SurfaceTheory.carryHom`: the morphism.

## Main results

* `RefinedNotions.SignedNaturality.SurfaceTheory.vertexIso_comp_carryHom`: the morphisms are natural.
* `RefinedNotions.SignedNaturality.SurfaceTheory.carryHom_comp`: they compose.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} {m : Fin P.k}
  {m' : Fin Q.k} {f : Flavour} {S : TupleSystem P}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily P} {S' : TupleSystem Q}
  {R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀' b₀' : CircleFamily Q} {κ : H1 P.Surface} {κ' : H1 Q.Surface} {C : Type u} [Category.{v} C]
  [Fact (1 ≤ (3 : ℝ≥0∞))] (T : SurfaceTheory f C)
  (hκ : AgreeOn Φ (circleSpan a₀ ⊓ circleSpan b₀) κ κ')

namespace SurfaceTheory

/-- The morphism from the object of a vertex to that of its image. -/
def carryVertex {v : CircleVertex m f S R a₀ b₀} {w : CircleVertex m' f S' R' a₀' b₀'}
    (hv : IsCarried Φ v.path w.path) : (T.on P m κ).complex v ⟶ (T.on Q m' κ').complex w :=
  T.carry m m' hv (hκ.of_areEquivalentFamilies v.related_lower v.related_upper)

variable (hR : IsSidedClass m S R) (hE : HasReferences m R a₀ b₀) (hR' : IsSidedClass m' S' R')
  (hE' : HasReferences m' R' a₀' b₀')

/-- **The identifications with the object of a reference vertex** are carried along. -/
theorem vertexIso_comp_carryVertex_reference {v u : CircleVertex m f S R a₀ b₀}
    {w x : CircleVertex m' f S' R' a₀' b₀'} (hv : IsCarried Φ v.path w.path)
    (hu : IsCarried Φ u.path x.path) (h₁ : R f ![v.lower, v.upper, u.upper] {0} {1, 2})
    (h₂ : R .minus ![u.lower, v.lower, u.upper] {0, 1} {2})
    (h₁' : R' f ![w.lower, w.upper, x.upper] {0} {1, 2})
    (h₂' : R' .minus ![x.lower, w.lower, x.upper] {0, 1} {2})
    (hmem : ∀ {y z}, y ∈ torus (range ∘ v.lower) ∩ torus (range ∘ u.upper) →
      y ∈ S v.lower u.upper → Carries Φ y z → z ∈ S' w.lower x.upper) :
    ((T.on P m κ).vertexIso hR hE v u).hom ≫ T.carryVertex hκ hu =
      T.carryVertex hκ hv ≫ ((T.on Q m' κ').vertexIso hR' hE' w x).hom := by
  have hy : CurveFamily.Crosses v.lower u.upper := (hR.isSided h₂).choose.crosses 1 2 (by decide)
  have hy' : CurveFamily.Crosses w.lower x.upper := (hR'.isSided h₂').choose.crosses 1 2 (by decide)
  have D : IsCarriedDiagram (withCircles v.isLower u.isUpper hy)
      (withCircles w.isLower x.isUpper hy') Φ :=
    ⟨hv.diagram.one, hv.diagram.one', hv.diagram.orientation, hv.diagram.basepoint,
      hv.diagram.lower, hu.diagram.upper⟩
  have hD : ∀ y ∈ {y | y.1 ∈ S v.lower u.upper},
      D.generatorEquiv y ∈ {y | y.1 ∈ S' w.lower x.upper} :=
    fun y hy => hmem y.2 hy (D.carries_iff.2 rfl)
  have hs₁ : R .minus ![v.lower, u.upper] {0} {1} :=
    hR.pair h₂ (i := 1) (j := 2) (by decide) (by simp) (by simp)
  have hs₁' : R' .minus ![w.lower, x.upper] {0} {1} :=
    hR'.pair h₂' (i := 1) (j := 2) (by decide) (by simp) (by simp)
  have hs : R .minus ![u.lower, u.upper] {0} {1} :=
    hR.pair h₂ (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have hs' : R' .minus ![x.lower, x.upper] {0} {1} :=
    hR'.pair h₂' (i := 0) (j := 2) (by decide) (by simp) (by simp)
  have hc := (hR.isSided hs).isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper)
    (hx := u.crosses) (by simp) (by simp)
  have hc' := (hR'.isSided hs').isStrong (i := 0) (j := 1) (ha := x.isLower) (hb := x.isUpper)
    (hx := x.crosses) (by simp) (by simp)
  obtain ⟨q'⟩ : Nonempty (CirclePath S' w.isLower x.isUpper hy' w.surface) := nonempty_pathDatum _ _
  obtain ⟨t'⟩ : Nonempty (CirclePath S' x.isLower x.isUpper x.crosses w.surface) :=
    nonempty_pathDatum _ _
  obtain ⟨q, hq⟩ := hv.exists_isCarried D hD ((hR.isSided hs₁).isStrong (i := 0) (j := 1)
    (ha := v.isLower) (hb := u.isUpper) (hx := hy) (by simp) (by simp)).1 q'
  obtain ⟨t, ht⟩ := hv.exists_isCarried hu.diagram hu.mem hc.1 t'
  let v₁ : CircleVertex m f S R a₀ b₀ := ⟨v.lower, u.upper, v.isLower, u.isUpper, hy,
    v.related_lower, u.related_upper, hR.of_minus hs₁, v.surface, q⟩
  let w₁ : CircleVertex m' f S' R' a₀' b₀' := ⟨w.lower, x.upper, w.isLower, x.isUpper, hy',
    w.related_lower, x.related_upper, hR'.of_minus hs₁', w.surface, q'⟩
  let u₁ : CircleVertex m f S R a₀ b₀ := { u with surface := v.surface, path := t }
  let x₁ : CircleVertex m' f S' R' a₀' b₀' := { x with surface := w.surface, path := t' }
  have s₁ : CommSq ((T.on P m κ).vertexIso hR hE v v₁).hom (T.carryVertex hκ hv)
      (T.carryVertex (v := v₁) (w := w₁) hκ hq) ((T.on Q m' κ').vertexIso hR' hE' w w₁).hom := by
    rw [((T.on P m κ).isEdgeRelation_vertexIso hR hE).upper v q (hR.isSided h₁) h₁,
      ((T.on Q m' κ').isEdgeRelation_vertexIso hR' hE').upper w q' (hR'.isSided h₁') h₁']
    exact ⟨T.upperHom_comp_carry hv hq _ _ (hR.isSided h₁) (hR'.isSided h₁')⟩
  have s₂ : CommSq ((T.on P m κ).vertexIso hR hE v₁ u₁).hom
      (T.carryVertex (v := v₁) (w := w₁) hκ hq) (T.carryVertex (v := u₁) (w := x₁) hκ ht)
      ((T.on Q m' κ').vertexIso hR' hE' w₁ x₁).hom := by
    rw [((T.on P m κ).isEdgeRelation_vertexIso hR hE).lower v₁ t (hR.isSided (hR.of_minus h₂))
      (hR.of_minus h₂), ((T.on Q m' κ').isEdgeRelation_vertexIso hR' hE').lower w₁ t'
      (hR'.isSided (hR'.of_minus h₂')) (hR'.of_minus h₂')]
    exact ⟨T.lowerHom_comp_carry hq ht _ _ (hR.isSided (hR.of_minus h₂))
      (hR'.isSided (hR'.of_minus h₂'))⟩
  have s₃ : CommSq ((T.on P m κ).vertexIso hR hE u₁ u).hom
      (T.carryVertex (v := u₁) (w := x₁) hκ ht) (T.carryVertex hκ hu)
      ((T.on Q m' κ').vertexIso hR' hE' x₁ x).hom := by
    rw [((T.on P m κ).isEdgeRelation_vertexIso hR hE).transport u₁ u.path (hk := hu.diagram.one)
      (hS := hc.1) (hord := hc.2) hs, ((T.on Q m' κ').isEdgeRelation_vertexIso hR' hE').transport
      x₁ x.path (hk := hu.diagram.one') (hS := hc'.1) (hord := hc'.2) hs']
    exact ⟨T.transport_comp_carry ht hu _⟩
  have s := (s₁.horiz_comp s₂).horiz_comp s₃
  rw [(T.on P m κ).vertexIso_comp, (T.on P m κ).vertexIso_comp, (T.on Q m' κ').vertexIso_comp,
    (T.on Q m' κ').vertexIso_comp] at s
  exact s.w

variable (H : IsCarriedSystem Φ m S R a₀ b₀ m' S' R' a₀' b₀')
include H

/-- **The morphisms of carried vertices are natural** for the identifications of two transitive
systems. -/
theorem vertexIso_comp_carryVertex {v v' : CircleVertex m f S R a₀ b₀}
    {w w' : CircleVertex m' f S' R' a₀' b₀'} (hv : IsCarried Φ v.path w.path)
    (hv' : IsCarried Φ v'.path w'.path) :
    ((T.on P m κ).vertexIso hR hE v v').hom ≫ T.carryVertex hκ hv' =
      T.carryVertex hκ hv ≫ ((T.on Q m' κ').vertexIso hR' hE' w w').hom := by
  have := hE.choose_spec.1
  have href := fun v : CircleVertex m f S R a₀ b₀ => (hE.choose_spec.2.2 f v.lower v.lower v.upper
    v.upper v.related_lower v.related_upper).1 v.isSetting
  obtain ⟨⟨a, b⟩, ⟨hra, hrb⟩, h, h'⟩ :=
    (hE.choose_spec.2.1.and ((href v).and (href v'))).exists
  have hf := (hR.isSided h.2).choose
  have ha : IsDiagramFamily P a := hf.isDiagramFamily 0
  have hb : IsDiagramFamily P b := hf.isDiagramFamily 2
  have hx : CurveFamily.Crosses a b := hf.crosses 0 2 (by decide)
  -- the images of the reference families
  have one := hv.diagram.one
  have one' := hv.diagram.one'
  have hd : Q.d = P.d := hv.diagram.d_eq
  have hw : Φ (P.w m) = Q.w m' := hv.diagram.basepoint m m'
  have ha' := isDiagramFamily_imageCircles hd one one' hw ha
  have hb' := isDiagramFamily_imageCircles hd one one' hw hb
  have ea := range_imageCircles (Φ := Φ) hd a
  have eb := range_imageCircles (Φ := Φ) hd b
  have hset : ∀ {v : CircleVertex m f S R a₀ b₀} {w : CircleVertex m' f S' R' a₀' b₀'},
      IsCarried Φ v.path w.path → R f ![v.lower, v.upper, b] {0} {1, 2} →
      R .minus ![a, v.lower, b] {0, 1} {2} →
      R' f ![w.lower, w.upper, imageCircles Φ hd b] {0} {1, 2} ∧
        R' .minus ![imageCircles Φ hd a, w.lower, imageCircles Φ hd b] {0, 1} {2} :=
    fun {v w} hv h₁ h₂ => ⟨H.setting h₁ (Fin.forall_fin_succ.2 ⟨w.isLower,
      Fin.forall_fin_two.2 ⟨w.isUpper, hb'⟩⟩) (Fin.forall_fin_succ.2 ⟨hv.diagram.lower,
        Fin.forall_fin_two.2 ⟨hv.diagram.upper, eb⟩⟩), H.setting h₂ (Fin.forall_fin_succ.2 ⟨ha',
      Fin.forall_fin_two.2 ⟨w.isLower, hb'⟩⟩) (Fin.forall_fin_succ.2 ⟨ea,
        Fin.forall_fin_two.2 ⟨hv.diagram.lower, eb⟩⟩)⟩
  obtain ⟨h₁, h₂⟩ := hset hv h.1 h.2
  obtain ⟨h₁', h₂'⟩ := hset hv' h'.1 h'.2
  have hx' : CurveFamily.Crosses (imageCircles Φ hd a) (imageCircles Φ hd b) :=
    (hR'.isSided h₂).choose.crosses 0 2 (by decide)
  have D : IsCarriedDiagram (withCircles ha hb hx) (withCircles ha' hb' hx') Φ :=
    ⟨one, one', hv.diagram.orientation, hv.diagram.basepoint, ea, eb⟩
  have hD : ∀ y ∈ {y | y.1 ∈ S a b},
      D.generatorEquiv y ∈ {y | y.1 ∈ S' (imageCircles Φ hd a) (imageCircles Φ hd b)} :=
    fun y hy => H.mem ha hb hx hra hrb ha' hb' ea eb y.2 hy (D.carries_iff.2 rfl)
  have hs : R f ![a, b] {0} {1} := hR.of_minus (hR.pair h.2 (i := 0) (j := 2) (by decide) (by simp)
    (by simp))
  obtain ⟨t⟩ : Nonempty (CirclePath S' ha' hb' hx' w.surface) := nonempty_pathDatum _ _
  obtain ⟨r, hr⟩ := hv.exists_isCarried D hD ((hR.isSided hs).isDiscSetting (i := 0) (j := 1)
    (ha := ha) (hb := hb) (hx := hx) (by simp) (by simp)).closed t
  let x : CircleVertex m' f S' R' a₀' b₀' := ⟨_, _, ha', hb', hx', H.lower hra ha' ea,
    H.upper hrb hb' eb, hR'.of_minus (hR'.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)), w.surface, t⟩
  let u : CircleVertex m f S R a₀ b₀ := ⟨a, b, ha, hb, hx, hra, hrb, hs, v.surface, r⟩
  have s : CommSq ((T.on P m κ).vertexIso hR hE v u).hom (T.carryVertex hκ hv)
      (T.carryVertex (v := u) (w := x) hκ hr) ((T.on Q m' κ').vertexIso hR' hE' w x).hom :=
    ⟨T.vertexIso_comp_carryVertex_reference hκ hR hE hR' hE' hv (u := u) (x := x) hr h.1 h.2 h₁ h₂
      fun hy hyS => H.mem v.isLower hb ((hR.isSided h.2).choose.crosses 1 2 (by decide))
        v.related_lower hrb w.isLower hb' hv.diagram.lower eb hy hyS⟩
  have s' : CommSq ((T.on P m κ).vertexIso hR hE v' u).hom (T.carryVertex hκ hv')
      (T.carryVertex (v := u) (w := x) hκ hr) ((T.on Q m' κ').vertexIso hR' hE' w' x).hom :=
    ⟨T.vertexIso_comp_carryVertex_reference hκ hR hE hR' hE' hv' (u := u) (x := x) hr h'.1 h'.2 h₁'
      h₂' fun hy hyS => H.mem v'.isLower hb ((hR.isSided h'.2).choose.crosses 1 2 (by decide))
        v'.related_lower hrb w'.isLower hb' hv'.diagram.lower eb hy hyS⟩
  have s'' := s.horiz_comp s'.horiz_inv
  rw [(T.on P m κ).vertexIso_inv, (T.on Q m' κ').vertexIso_inv, (T.on P m κ).vertexIso_comp,
    (T.on Q m' κ').vertexIso_comp] at s''
  exact s''.w

end SurfaceTheory

/-- The diffeomorphism `Φ` carries the circles related to `a₀` and `b₀`, their settings and their
tuples to those for `a₀'` and `b₀'`, and the classes `κ` and `κ'` have the same values on the
windings that `a₀` and `b₀` have in common. -/
structure IsSystemMap {P Q : PointedDiagram} (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface)
    (m : Fin P.k) (κ : H1 P.Surface) (S : TupleSystem P)
    (R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily P) → Set (Fin N) → Set (Fin N) → Prop)
    (a₀ b₀ : CircleFamily P) (m' : Fin Q.k) (κ' : H1 Q.Surface) (S' : TupleSystem Q)
    (R' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop)
    (a₀' b₀' : CircleFamily Q) : Prop extends
    IsCarriedSystem Φ m S R a₀ b₀ m' S' R' a₀' b₀' where
  /-- There is one basepoint. -/
  one : P.k = 1
  /-- There is one basepoint. -/
  one' : Q.k = 1
  /-- The orientation is preserved. -/
  orientation : IsOrientationPreservingOn Φ univ
  /-- The basepoint is carried to the basepoint. -/
  basepoint : Φ (P.w m) = Q.w m'
  /-- The numbers of circles are equal. -/
  d_eq : Q.d = P.d
  /-- The classes agree. -/
  agreeOn : AgreeOn Φ (circleSpan a₀ ⊓ circleSpan b₀) κ κ'

section Carry

variable (M : IsSystemMap Φ m κ S R a₀ b₀ m' κ' S' R' a₀' b₀') (hR : IsSidedClass m S R)
  (hE : HasReferences m R a₀ b₀) (hR' : IsSidedClass m' S' R') (hE' : HasReferences m' R' a₀' b₀')
include M hR hR'

/-- The images of the circles of a vertex, with a path over any marked surface. -/
theorem IsSystemMap.exists_isCarried (v : CircleVertex m f S R a₀ b₀)
    (Y : MarkedSurface Q.Surface) : ∃ (Z : MarkedSurface P.Surface)
      (r : CirclePath S v.isLower v.isUpper v.crosses Z)
      (x : CircleVertex m' f S' R' a₀' b₀'), x.surface = Y ∧ IsCarried Φ r x.path := by
  have ha' := isDiagramFamily_imageCircles M.d_eq M.one M.one' M.basepoint v.isLower
  have hb' := isDiagramFamily_imageCircles M.d_eq M.one M.one' M.basepoint v.isUpper
  have ea := range_imageCircles (Φ := Φ) M.d_eq v.lower
  have eb := range_imageCircles (Φ := Φ) M.d_eq v.upper
  have hs := M.setting (c' := ![_, _]) v.isSetting (Fin.forall_fin_two.2 ⟨ha', hb'⟩)
    (Fin.forall_fin_two.2 ⟨ea, eb⟩)
  have hx' := (hR'.isSided hs).choose.crosses 0 1 (by decide)
  have D : IsCarriedDiagram (withCircles v.isLower v.isUpper v.crosses) (withCircles ha' hb' hx')
      Φ :=
    ⟨M.one, M.one', M.orientation, fun k k' => by
      have : Subsingleton (Fin P.k) := by rw [M.one]; infer_instance
      have : Subsingleton (Fin Q.k) := by rw [M.one']; infer_instance
      rw [Subsingleton.elim k m, Subsingleton.elim k' m']
      exact M.basepoint, ea, eb⟩
  have hD : ∀ y ∈ {y | y.1 ∈ S v.lower v.upper}, D.generatorEquiv y ∈
      {y | y.1 ∈ S' (imageCircles Φ M.d_eq v.lower) (imageCircles Φ M.d_eq v.upper)} :=
    fun y hy => M.mem v.isLower v.isUpper v.crosses v.related_lower v.related_upper ha' hb' ea eb
      y.2 hy (D.carries_iff.2 rfl)
  obtain ⟨t⟩ : Nonempty (CirclePath S' ha' hb' hx' Y) := nonempty_pathDatum _ _
  exact ⟨_, _, ⟨_, _, ha', hb', hx', M.lower v.related_lower ha' ea, M.upper v.related_upper hb' eb,
    hs, Y, t⟩, rfl, isCarried_datum D hD (hR.isClassClosed v) t⟩

namespace SurfaceTheory

/-- **The morphism of a diffeomorphism** from the object of a vertex of the first system to that of
a vertex of the second one. -/
def carryHom (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m' f S' R' a₀' b₀') :
    (T.on P m κ).complex v ⟶ (T.on Q m' κ').complex w :=
  have h := M.exists_isCarried hR hR' v w.surface
  ((T.on P m κ).vertexIso hR hE v
      { v with surface := h.choose, path := h.choose_spec.choose }).hom ≫
    T.carryVertex (v := { v with surface := h.choose, path := h.choose_spec.choose }) M.agreeOn
      h.choose_spec.choose_spec.choose_spec.2 ≫
    ((T.on Q m' κ').vertexIso hR' hE' h.choose_spec.choose_spec.choose w).hom

/-- **The morphism of a diffeomorphism** can be read with every carried vertex. -/
theorem carryHom_eq (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m' f S' R' a₀' b₀')
    {u : CircleVertex m f S R a₀ b₀} {x : CircleVertex m' f S' R' a₀' b₀'}
    (hu : IsCarried Φ u.path x.path) : T.carryHom M hR hE hR' hE' v w =
      ((T.on P m κ).vertexIso hR hE v u).hom ≫ T.carryVertex M.agreeOn hu ≫
        ((T.on Q m' κ').vertexIso hR' hE' x w).hom := by
  have h := M.exists_isCarried hR hR' v w.surface
  have e := T.vertexIso_comp_carryVertex M.agreeOn hR hE hR' hE' M.toIsCarriedSystem
    (v := { v with surface := h.choose, path := h.choose_spec.choose })
    h.choose_spec.choose_spec.choose_spec.2 hu
  unfold carryHom
  rw [← (T.on P m κ).vertexIso_comp hR hE v { v with surface := h.choose
                                                     path := h.choose_spec.choose } u,
    Category.assoc, reassoc_of% e, (T.on Q m' κ').vertexIso_comp]

/-- It depends on the values of the diffeomorphism. -/
theorem carryHom_congr {Φ' : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    (M' : IsSystemMap Φ' m κ S R a₀ b₀ m' κ' S' R' a₀' b₀') (h : ∀ x, Φ x = Φ' x)
    (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m' f S' R' a₀' b₀') :
    T.carryHom M hR hE hR' hE' v w = T.carryHom M' hR hE hR' hE' v w := by
  obtain rfl : Φ = Φ' := Diffeomorph.ext h
  rfl

/-- The morphism of carried vertices. -/
theorem carryHom_eq_carryVertex {v : CircleVertex m f S R a₀ b₀}
    {w : CircleVertex m' f S' R' a₀' b₀'} (hv : IsCarried Φ v.path w.path) :
    T.carryHom M hR hE hR' hE' v w = T.carryVertex M.agreeOn hv := by
  rw [T.carryHom_eq M hR hE hR' hE' v w hv, (T.on P m κ).vertexIso_self,
    (T.on Q m' κ').vertexIso_self]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The morphisms are natural. -/
theorem vertexIso_comp_carryHom (u v : CircleVertex m f S R a₀ b₀)
    (w : CircleVertex m' f S' R' a₀' b₀') :
    ((T.on P m κ).vertexIso hR hE u v).hom ≫ T.carryHom M hR hE hR' hE' v w =
      T.carryHom M hR hE hR' hE' u w := by
  obtain ⟨Z, r, x, -, h⟩ := M.exists_isCarried hR hR' v w.surface
  rw [T.carryHom_eq M hR hE hR' hE' v w (u := { v with surface := Z, path := r }) h,
    T.carryHom_eq M hR hE hR' hE' u w (u := { v with surface := Z, path := r }) h, ← Category.assoc,
    (T.on P m κ).vertexIso_comp]

/-- The morphisms are natural. -/
theorem carryHom_comp_vertexIso (v : CircleVertex m f S R a₀ b₀)
    (w x : CircleVertex m' f S' R' a₀' b₀') :
    T.carryHom M hR hE hR' hE' v w ≫ ((T.on Q m' κ').vertexIso hR' hE' w x).hom =
      T.carryHom M hR hE hR' hE' v x := by
  obtain ⟨Z, r, y, -, h⟩ := M.exists_isCarried hR hR' v w.surface
  rw [T.carryHom_eq M hR hE hR' hE' v w (u := { v with surface := Z, path := r }) h,
    T.carryHom_eq M hR hE hR' hE' v x (u := { v with surface := Z, path := r }) h, Category.assoc,
    Category.assoc, (T.on Q m' κ').vertexIso_comp]

/-- The morphisms are monomorphisms. -/
theorem mono_carryHom (v : CircleVertex m f S R a₀ b₀) (w : CircleVertex m' f S' R' a₀' b₀') :
    Mono (T.carryHom M hR hE hR' hE' v w) := by
  obtain ⟨Z, r, y, -, h⟩ := M.exists_isCarried hR hR' v w.surface
  rw [T.carryHom_eq M hR hE hR' hE' v w (u := { v with surface := Z, path := r }) h]
  have : Mono (T.carryVertex (v := { v with surface := Z, path := r }) M.agreeOn h) :=
    T.mono_carry _ _
  exact mono_comp _ _

end SurfaceTheory

end Carry

section Composites

variable {E : PointedDiagram} {Ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
  {Θ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface} {m'' : Fin E.k} {κ'' : H1 E.Surface}
  {S'' : TupleSystem E}
  {R'' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀'' b₀'' : CircleFamily E} (M : IsSystemMap Φ m κ S R a₀ b₀ m' κ' S' R' a₀' b₀')
  (M' : IsSystemMap Ψ m' κ' S' R' a₀' b₀' m'' κ'' S'' R'' a₀'' b₀'')
  (M'' : IsSystemMap Θ m κ S R a₀ b₀ m'' κ'' S'' R'' a₀'' b₀'') (hR : IsSidedClass m S R)
  (hE : HasReferences m R a₀ b₀) (hR' : IsSidedClass m' S' R') (hE' : HasReferences m' R' a₀' b₀')
  (hR'' : IsSidedClass m'' S'' R'') (hE'' : HasReferences m'' R'' a₀'' b₀'')

/-- **The morphisms of diffeomorphisms compose.** -/
theorem SurfaceTheory.carryHom_comp (hΘ : ∀ x, Θ x = Ψ (Φ x)) (v : CircleVertex m f S R a₀ b₀)
    (w : CircleVertex m' f S' R' a₀' b₀') (x : CircleVertex m'' f S'' R'' a₀'' b₀'') :
    T.carryHom M hR hE hR' hE' v w ≫ T.carryHom M' hR' hE' hR'' hE'' w x =
      T.carryHom M'' hR hE hR'' hE'' v x := by
  obtain rfl : Θ = Φ.trans Ψ := Diffeomorph.ext hΘ
  obtain ⟨W, r, y, -, h⟩ := M.exists_isCarried hR hR' v w.surface
  obtain ⟨Z, q, z, -, h'⟩ := M'.exists_isCarried hR' hR'' y x.surface
  let y₁ : CircleVertex m' f S' R' a₀' b₀' := { y with surface := Z, path := q }
  have h₁ := isCarried_datum h.diagram h.mem h.isClassClosed q
  let u : CircleVertex m f S R a₀ b₀ := { v with surface := _, path := h.diagram.datum h.mem q }
  have e : T.carryVertex (v := u) (w := y₁) M.agreeOn h₁ ≫
      T.carryVertex (v := y₁) (w := z) M'.agreeOn h' =
        T.carryVertex (v := u) (w := z) M''.agreeOn (h₁.trans h') :=
    T.carry_comp h₁ h' (h₁.trans h') _ _ _
  rw [T.carryHom_eq M hR hE hR' hE' v w (u := u) (x := y₁) h₁,
    T.carryHom_eq M' hR' hE' hR'' hE'' w x (u := y₁) (x := z) h',
    T.carryHom_eq M'' hR hE hR'' hE'' v x (u := u) (x := z) (h₁.trans h'), Category.assoc,
    Category.assoc, reassoc_of% ((T.on Q m' κ').vertexIso_comp_vertexIso hR' hE' y₁ w),
    reassoc_of% e]

end Composites

end RefinedNotions.SignedNaturality
