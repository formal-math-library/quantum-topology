import Canon.Lemmas.Links3.Proofs.ThreeDIndex.Development
import Canon.Lemmas.Links3.ThreeDIndex.IdealShapes
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Proofs.LiftShapes
import Canon.Published3.ThreeDIndex.PseudoDevelopingMap
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Developed

/-!
# Systems of lifted tetrahedra

The proofs on the 3D index develop an ideal triangulation by a system of lifts of its tetrahedra
with vertices on the Riemann sphere.  Such a system is an official pseudo-developing map whose
tetrahedra are not positively oriented for the official shape parameters, moved to each lift by a
Möbius transformation.  The labels of the system are these parameters, read with an odd order of the
vertices.

## Main results

* `Published3.Links.LiftSystem.ofDev` and `Published3.Links.LiftSystem.exists_eq_ofDev`: all systems
  of lifts.
* `Published3.Links.LiftSystem.exists_liftSystem_iff`: their vertices.
* `Published3.Links.LiftSystem.shapeParameter_comp`: their labels.
-/

open Function Hyperbolic SpineCalculus TuraevViro TuraevViro.GluedTetrahedra
open FurtherProofs.StokesIntegrality
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint

noncomputable section

namespace Published3.Links.LiftSystem

attribute [local instance] sphereMoebiusAction

/-- The label of four different points in an even order is the inverse of an edge parameter. -/
theorem edgeShape_comp {p : Fin 4 → OnePoint ℂ} (hp : Injective p) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1) : edgeShape (p ∘ π) =
      (edgeParameters (shapeParameter p) (leadingEdge π).parameterIndex)⁻¹ :=
  (edgeShape_comp_eq_typePerm p π hπ).trans (edgeShape_comp_typePerm hp _)

/-- Möbius transformations do not change the label. -/
theorem edgeShape_smul (g : PSL(2, ℂ)) (p : Fin 4 → OnePoint ℂ) :
    edgeShape (fun a => g • p a) = edgeShape p := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  refine Eq.trans (congrArg shapeParameter (funext fun i => ?_)) (shapeParameter_smul A _)
  fin_cases i <;> rfl

/-- The labels in the even orders have non-negative imaginary part exactly when the shape parameter
has no positive one. -/
theorem im_edgeShape_nonneg_iff {p : Fin 4 → OnePoint ℂ} (hp : Injective p) :
    (∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 → 0 ≤ (edgeShape (p ∘ π)).im) ↔
      (shapeParameter p).im ≤ 0 := by
  obtain ⟨h0, h1, -⟩ := exists_moebius_idealVertices hp
  have hn := Complex.normSq_pos.2 h0
  constructor
  · intro h
    have h' := h 1 (by simp)
    rw [edgeShape_comp hp (by simp)] at h'
    have h2 : (leadingEdge 1).parameterIndex = 0 := by decide +kernel
    rw [h2] at h'
    have h3 : 0 ≤ (shapeParameter p)⁻¹.im := h'
    rw [Complex.inv_im] at h3
    by_contra hlt
    exact absurd h3 (not_le.2 (div_neg_of_neg_of_pos (neg_neg_of_pos (not_le.1 hlt)) hn))
  · intro h π hπ
    rw [edgeShape_comp hp hπ]
    generalize (leadingEdge π).parameterIndex = j
    have hn1 := Complex.normSq_pos.2 (sub_ne_zero.2 h1)
    fin_cases j
    · change 0 ≤ (shapeParameter p)⁻¹.im
      rw [Complex.inv_im]
      exact div_nonneg (neg_nonneg.2 h) hn.le
    · simpa [edgeParameters] using h
    · have e : (edgeParameters (shapeParameter p) 2)⁻¹ =
          shapeParameter p / (shapeParameter p - 1) := by
        simp only [edgeParameters, Matrix.cons_val]
        rw [one_sub_div h0, inv_div]
      refine le_of_le_of_eq ?_ (congrArg Complex.im e).symm
      rw [Complex.div_im]
      have : (shapeParameter p).im * (shapeParameter p - 1).re - (shapeParameter p).re *
          (shapeParameter p - 1).im = -(shapeParameter p).im := by
        simp
        ring
      rw [← sub_div, this]
      exact div_nonneg (neg_nonneg.2 h) hn1.le

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)

section Turn

variable {G X : Type*} [Group G] [MulAction G X] (D : Development T G X)
  (x : (G × T.Tet) × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1})

/-- Repeated turning multiplies the group elements of the sides that are crossed. -/
theorem turn_iterate_eq (n : ℕ) :
    (D.turn h)^[n] x = ((x.1.1 * ((List.range n).map fun i =>
        sideHolonomy (Development.faceDeck D) ((turnAtEdge T)^[i] (x.1.2, x.2.1)).1
          (((turnAtEdge T)^[i] (x.1.2, x.2.1)).2 2)).prod, ((nextWedgePerm h ^ n) (x.1.2, x.2)).1),
      ((nextWedgePerm h ^ n) (x.1.2, x.2)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, List.prod_range_succ, pow_succ', ← mul_assoc,
      IdealShapes.turnAtEdge_iterate h (x.1.2, x.2), Development.sideHolonomy_faceDeck]
    rfl

/-- **The lifts close up** around every edge. -/
theorem turn_iterate_fst (hD : ∀ y, deckHolonomy (Development.faceDeck D) y = 1) :
    ((D.turn h)^[wedgePeriod h (x.1.2, x.2)] x).1 = x.1 := by
  have h' := hD (x.1.2, x.2.1)
  rw [deckHolonomy, IdealShapes.minimalPeriod_turnAtEdge h (x.1.2, x.2)] at h'
  rw [turn_iterate_eq, h', mul_one, pow_wedgePeriod]

end Turn

variable {h}

/-- Chosen lifts of the tetrahedra are those of a pseudo-developing map, and its shape parameters
have no positive imaginary part. -/
theorem exists_vertex_eq (D : SpineCalculus.LiftSystem T h) {L : T.Tet → D.Lifted}
    (hL : ∀ t, D.tet (L t) = t) : ∃ P : PseudoDevelopingMap T,
      (P.vertex = fun t => D.vert (L t)) ∧ ∀ t, (shapeParameter (P.vertex t)).im ≤ 0 := by
  have hv : ∀ t, Injective (D.vert (L t)) := fun t => D.injective_vert (L t)
  obtain ⟨deck, hdeck⟩ := IdealShapes.exists_deck T hv
  have hshape : ∀ t j, edgeParameters (shapeParameter (D.vert (L t))) j = (D.shape t j)⁻¹ :=
    fun t j => by
      have e := D.edgeShape_eq (D.baseLift t) (L t)
        ((D.exists_lift t).choose_spec.trans (hL t).symm) (typePerm j)
      rw [SpineCalculus.LiftSystem.shape, e, edgeShape_comp_typePerm (hv t), inv_inv]
  refine ⟨⟨⟨_, deck, hdeck, (IdealShapes.deckHolonomy_eq_one_iff h hv hdeck).2 fun e => ?_⟩, h,
    hv⟩, rfl, fun t => (im_edgeShape_nonneg_iff (hv t)).1 (D.im_nonneg (L t))⟩
  simp only [hshape, inv_pow, Finset.prod_inv_distrib]
  rw [prod_shape_edge D e, inv_one]

/-- The system of lifts with given neighbours in which each lift is the image of its tetrahedron,
as a pseudo-developing map places it, under a Möbius transformation `dev`.  Across each side the
transformation changes by the element of the map. -/
def ofDev (P : PseudoDevelopingMap T) (him : ∀ t, (shapeParameter (P.vertex t)).im ≤ 0)
    {Λ : Type*} (tet : Λ → T.Tet) (nb : Λ → Fin 4 → Λ) (dev : Λ → PSL(2, ℂ))
    (exists_lift : ∀ t, ∃ L, tet L = t)
    (tet_nb : ∀ L b, tet (nb L b) = (T.neighbourSide (tet L) b).1)
    (nb_nb : ∀ L b, nb (nb L b) (T.neighbourSide (tet L) b).2 = L)
    (closing : ∀ L (π : {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}),
      ((fun x : Λ × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1} =>
        (nb x.1 (x.2.1 2), (nextWedge h (tet x.1, x.2)).2))^[wedgePeriod h (tet L, π)] (L, π)).1 =
          L) (dev_nb : ∀ L b, dev (nb L b) = dev L * sideHolonomy P.deck (tet L) b) :
    SpineCalculus.LiftSystem T h where
  Lifted := Λ
  tet := tet
  vert L a := dev L • P.vertex (tet L) a
  nb := nb
  exists_lift := exists_lift
  tet_nb := tet_nb
  nb_nb := nb_nb
  vert_nb L b a ha := by
    rw [dev_nb, tet_nb, mul_smul, IdealShapes.sideHolonomy_smul P.deck_smul_vertex _ ha]
  edgeShape_eq L L' e π := by
    refine (edgeShape_smul _ (P.vertex (tet L) ∘ π)).trans ?_
    rw [e]
    exact (edgeShape_smul _ (P.vertex (tet L') ∘ π)).symm
  injective_vert L := (MulAction.injective (dev L)).comp (P.injective_vertex (tet L))
  im_nonneg L π hπ := le_of_le_of_eq ((im_edgeShape_nonneg_iff (P.injective_vertex _)).2
    (him (tet L)) π hπ) (congrArg Complex.im (edgeShape_smul _ (P.vertex (tet L) ∘ π)).symm)
  closing := closing

/-- **Systems of lifts** are pseudo-developing maps: in every system of lifts each lift is the image
of its tetrahedron, as a pseudo-developing map places it, under a Möbius transformation that changes
across the sides by the elements of the map. -/
theorem exists_eq_ofDev (D : SpineCalculus.LiftSystem T h) :
    ∃ (P : PseudoDevelopingMap T) (him : ∀ t, (shapeParameter (P.vertex t)).im ≤ 0)
      (dev : D.Lifted → PSL(2, ℂ))
      (dev_nb : ∀ L b, dev (D.nb L b) = dev L * sideHolonomy P.deck (D.tet L) b),
      D = ofDev P him D.tet D.nb dev D.exists_lift D.tet_nb D.nb_nb D.closing dev_nb := by
  obtain ⟨P, hP, him⟩ := exists_vertex_eq D fun t => (D.exists_lift t).choose_spec
  have key : ∀ L, ∃ g : PSL(2, ℂ), ∀ a, g • P.vertex (D.tet L) a = D.vert L a := fun L => by
    have e := D.edgeShape_eq _ L (D.exists_lift (D.tet L)).choose_spec (typePerm 0)
    rw [← congrFun hP, edgeShape_comp_typePerm (P.injective_vertex _),
      edgeShape_comp_typePerm (D.injective_vert L), inv_inj] at e
    obtain ⟨-, -, g, hg⟩ := exists_moebius_idealVertices (P.injective_vertex (D.tet L))
    obtain ⟨-, -, g', hg'⟩ := exists_moebius_idealVertices (D.injective_vert L)
    refine ⟨(g' : PSL(2, ℂ)) * (g : PSL(2, ℂ))⁻¹, fun a => ?_⟩
    rw [mul_smul, ← hg' a, ← hg a]
    exact congrArg ((g' : PSL(2, ℂ)) • ·) ((inv_smul_smul (g : PSL(2, ℂ)) _).trans
      (congrArg (fun z => GluedTetrahedra.idealVertices z a) e))
  choose dev hdev using key
  refine ⟨P, him, dev, fun L b => ?_, ?_⟩
  · refine eq_of_smul_eq (a := fun i => P.vertex (T.neighbourSide (D.tet L) b).1
      (T.gluingPerm (D.tet L) b (b.succAbove i)))
      ((P.injective_vertex _).comp
        ((T.gluingPerm (D.tet L) b).injective.comp Fin.succAbove_right_injective)) fun i => ?_
    rw [mul_smul, IdealShapes.sideHolonomy_smul P.deck_smul_vertex _ (Fin.succAbove_ne b i), hdev,
      ← D.tet_nb, hdev, D.vert_nb _ _ _ (Fin.succAbove_ne b i)]
  · have hv : D.vert = fun L a => dev L • P.vertex (D.tet L) a :=
      funext₂ fun L a => (hdev L a).symm
    obtain ⟨Λ, tet, vert, nb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := D
    change Λ → PSL(2, ℂ) at dev
    obtain rfl : vert = fun L a => dev L • P.vertex (tet L) a := hv
    rfl

variable (h) in
/-- The points `v` are the vertices of lifts of the tetrahedra in some system of lifts exactly when
they are those of a pseudo-developing map whose shape parameters have no positive imaginary part. -/
theorem exists_liftSystem_iff (v : T.Tet → Fin 4 → OnePoint ℂ) :
    (∃ (D : SpineCalculus.LiftSystem.{_, 0} T h) (L : T.Tet → D.Lifted),
      ∀ t, D.tet (L t) = t ∧ D.vert (L t) = v t) ↔
        ∃ P : PseudoDevelopingMap T, P.vertex = v ∧ ∀ t, (shapeParameter (v t)).im ≤ 0 := by
  constructor
  · rintro ⟨D, L, hL⟩
    obtain rfl : (fun t => D.vert (L t)) = v := funext fun t => (hL t).2
    obtain ⟨P, hP, him⟩ := exists_vertex_eq D fun t => (hL t).1
    exact ⟨P, hP, hP ▸ him⟩
  · rintro ⟨P, rfl, him⟩
    obtain ⟨⟨D, hc⟩, hD⟩ := Development.bijective_toDevelopingData.2 P.toDevelopingData
    have hd : ∀ t b, D.deck t b = sideHolonomy P.deck t b := fun t b => by
      rw [← Development.sideHolonomy_faceDeck]
      exact congrArg (fun E : DevelopingData T PSL(2, ℂ) (OnePoint ℂ) => sideHolonomy E.deck t b) hD
    exact ⟨ofDev P him (Λ := PSL(2, ℂ) × T.Tet) Prod.snd
      (fun L b => (L.1 * D.deck L.2 b, (T.neighbourSide L.2 b).1)) Prod.fst (fun t => ⟨(1, t), rfl⟩)
      (fun _ _ => rfl) (fun L b => Prod.ext (by rw [D.deck_neighbour, mul_inv_cancel_right])
        (by rw [T.neighbourSide_neighbourSide])) (fun L π => turn_iterate_fst h D (L, π) hc)
      fun L b => congrArg (L.1 * ·) (hd L.2 b), fun t => (1, t), fun t => ⟨rfl, funext fun a =>
        one_smul _ _⟩⟩

/-- **The labels** of a system of lifts are the official shape parameters: the label of a type of
edges of a tetrahedron is the shape parameter of the vertices of each of its lifts, in every odd
order that starts with an edge of this type. -/
theorem shapeParameter_comp (D : SpineCalculus.LiftSystem T h) (L : D.Lifted)
    {π : Equiv.Perm (Fin 4)} (hπ : Equiv.Perm.sign π = -1) :
    shapeParameter (D.vert L ∘ π) = D.shape (D.tet L) (leadingEdge π).parameterIndex := by
  have hs : Equiv.Perm.sign (π * Equiv.swap 2 3) = 1 := by
    rw [Equiv.Perm.sign_mul, hπ, Equiv.Perm.sign_swap (by decide)]
    rfl
  have hl : leadingEdge (π * Equiv.swap 2 3) = leadingEdge π := by
    revert π
    decide +kernel
  have e := D.edgeShape_points (L, ⟨π * Equiv.swap 2 3, hs⟩)
  change edgeShape (D.vert L ∘ (π * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) =
    D.shape (D.tet L) (leadingEdge (π * Equiv.swap 2 3)).parameterIndex at e
  rw [hl] at e
  refine Eq.trans (congrArg shapeParameter (funext fun i => ?_)) e
  fin_cases i <;> simp [show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide,
    show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]

end Published3.Links.LiftSystem
