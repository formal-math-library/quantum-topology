/-
Which piece coordinates are those of spheres.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.GluedLayouts
import Canon.Lemmas.NormalSurface.Gluing.SurfacePolygons
import Canon.Lemmas.NormalSurface.Skeleton.Numbering
import Canon.Lemmas.Surface.PolygonSurface.Sphere

/-!
# The sphere criterion

A surface with piece coordinates is made of polygons: its points on the edges, the arcs in the
faces and the pieces are the cells of the coordinates.  Hence it is a sphere exactly when these
cells are connected with Euler characteristic two.

## Main results

* `TetrahedralGluing.HasPieceCoordinates.surfaceWeight_eq_coordinateWeight`: the number of points.
* `TetrahedralGluing.HasPieceCoordinates.exists_cell_presentation`: the polygons.
* `TetrahedralGluing.HasPieceCoordinates.nonempty_homeomorph_sphere_iff`: the criterion.
-/

open Set Metric

namespace NormalSurface

/-- A piece has as many sides as arcs. -/
theorem sum_arcNumber_eq_pieceSides :
    ∀ k : Fin 10, ∑ a : Fin 4, ∑ b : Fin 4, arcNumber k a b = pieceSides k := by
  decide

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} [Fintype τ] {g : TetrahedralGluing τ} {S : Set g.space}
  {x : τ × Fin 10 → ℕ}

/-- With no edge glued to itself reversed the weight is the number of points of the cells. -/
theorem HasPieceCoordinates.surfaceWeight_eq_coordinateWeight (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) {w : ℕ} (hw : (w : ℕ∞) = g.surfaceWeight S) :
    w = g.coordinateWeight x := by
  classical
  let := Fintype.ofFinite g.EdgeClass
  have hx := g.arcSum_eq_of_hasPieceCoordinates h
  have hne : ∀ C : g.EdgeClass, g.reverseClass C ≠ C := fun C e => by
    obtain ⟨⟨⟨t, i, j⟩, hij⟩, rfl⟩ := g.exists_edgeClass C
    exact hrev t i j hij (Subtype.ext_iff.1 e).symm
  have hm := h.two_mul_surfaceWeight (fun C => edgeCount x (g.exists_edgeClass C).choose)
    fun o => g.edgeCount_eq_of_edgeClass_eq hx (g.exists_edgeClass (g.edgeClass o)).choose_spec
  simp only [hne, if_false, add_zero, ← hw] at hm
  have hm' : 2 * w = ∑ C : g.EdgeClass, edgeCount x (g.exists_edgeClass C).choose := by
    exact_mod_cast hm
  unfold coordinateWeight
  omega

omit [Fintype τ] in
/-- **The cells of the coordinates are polygons that make up the surface.** -/
theorem HasPieceCoordinates.exists_cell_presentation [Finite τ] (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ∃ P : Surface.PolygonPresentation S (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))),
      P.sides = (fun i => pieceSides i.2.1) ∧ (P.vertexSet.ncard : ℕ∞) = g.surfaceWeight S ∧
        ∀ i j, P.Adjacent i j ↔
          g.PiecesAdjacent x (i.1, i.2.1, (i.2.2 : ℕ)) (j.1, j.2.1, (j.2.2 : ℕ)) := by
  have := Fintype.ofFinite τ
  have hc := h.isCompatible g hoct
  have hnum : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        (⋃ p, D p) = g.tetrahedronPart t S ∧
        ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
          layoutUnion (fun b => arcSum x (t, a) b) L = g.tetrahedronPart t S ∩ faceSet a ∧
          ∀ p : Σ k : Fin 10, Fin (x (t, k)), D p ∩ faceSet a =
            ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := fun t => by
    obtain ⟨D, hD, hd, hpart⟩ := h t
    rw [hpart]
    exact exists_layered_numbering hc t (hoct t) D hD hd
  choose D hD hd hU L hL hLU hLp using hnum
  obtain ⟨P, hsides, hV, hadj, -⟩ := exists_presentation_of_pieces (g := g) (S := S)
    (ι := Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) (fun i => i.1) (fun i => i.2.1)
    (fun i => D i.1 i.2) (fun i => hD i.1 i.2)
    (fun ⟨t, p⟩ ⟨t', p'⟩ hne e => by
      obtain rfl : t = t' := e
      exact hd t fun e' => hne (congrArg (Sigma.mk t) e'))
    (fun t y => by
      rw [← hU t, mem_iUnion]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨t, p⟩, rfl, hp⟩, fun ⟨⟨t', p⟩, e, hp⟩ => by
        obtain rfl : t' = t := e
        exact ⟨p, hp⟩⟩)
  refine ⟨P, hsides, hV, fun i j => (hadj i j).trans ?_⟩
  obtain ⟨t, p⟩ := i
  obtain ⟨t', q⟩ := j
  have hglue : ∀ a b i w, i < arcSum x (t, a) b → w ∈ L t a b i →
      relabelPoint (g.vertexMap (t, a))⁻¹ w ∈
        L (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b) i := fun a b i w hi hw =>
    h.mem_glued_layout (hL t a) (hLU t a) (hL _ _) (hLU _ _) hi hw
  constructor
  · rintro ⟨a, w, hw, hwD, ht, hwq⟩
    change t' = (g.partner (t, a)).1 at ht
    subst ht
    obtain ⟨b, hb⟩ := mem_iUnion.1 ((hLp t a p).subset ⟨hwD, (hw a).2 rfl⟩)
    obtain ⟨i, hb⟩ := mem_iUnion.1 hb
    obtain ⟨hp, hwL⟩ := mem_iUnion.1 hb
    have hab := ne_of_arcNumber hp.2.1
    refine ⟨a, b, i, hab, hp, rfl, ?_⟩
    have hR := hglue a b i w hp.lt_arcSum hwL
    have hRa : relabelPoint (g.vertexMap (t, a))⁻¹ w ∈ faceSet (g.partner (t, a)).2 := by
      rw [← g.vertexMap_self (t, a)]
      simpa [faceSet] using (hw a).2 rfl
    obtain ⟨b', hb'⟩ := mem_iUnion.1 ((hLp _ _ q).subset ⟨hwq, hRa⟩)
    obtain ⟨i', hb'⟩ := mem_iUnion.1 hb'
    obtain ⟨hq, hwL'⟩ := mem_iUnion.1 hb'
    have hn : arcSum x (t, a) b = arcSum x (g.partner (t, a)) (g.vertexMap (t, a) b) :=
      g.arcSum_eq_of_hasPieceCoordinates h (t, a) b
    have he : (b', i') = (g.vertexMap (t, a) b, i) := by
      by_contra hne
      exact Set.disjoint_left.1 ((hL _ _).disjoint b' i' hq.lt_arcSum _ i
        (show i < arcSum x (g.partner (t, a)) (g.vertexMap (t, a) b) from hp.lt_arcSum.trans_eq hn)
        hne) hwL' hR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hq
  · rintro ⟨a, b, i, hab, hp, ht, hq⟩
    change t' = (g.partner (t, a)).1 at ht
    subst ht
    obtain ⟨w, hw, hw0⟩ := ((hL t a).isCornerArc b i hp.lt_arcSum).exists_open_point
    refine ⟨a, w, hw0, ((hLp t a p).superset ?_).1, rfl,
      ((hLp _ (g.partner (t, a)).2 q).superset ?_).1⟩
    · exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hp, hw⟩⟩⟩
    · exact mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hq, hglue a b i w hp.lt_arcSum hw⟩⟩⟩

/-- **A surface is a sphere exactly when its cells are connected with Euler characteristic
two.** -/
theorem HasPieceCoordinates.nonempty_homeomorph_sphere_iff (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      g.IsConnectedCoordinates x ∧ g.HasEulerCharacteristic x 2 := by
  have := g.t2Space_space
  obtain ⟨P, hsides, hV, hadj⟩ := h.exists_cell_presentation hoct
  rw [P.nonempty_homeomorph_sphere_iff]
  refine and_congr ?_ ?_
  · let enc : (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) → τ × Fin 10 × ℕ := fun i =>
      (i.1, i.2.1, (i.2.2 : ℕ))
    have hdec : ∀ p : τ × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) → ∃ i, enc i = p := fun p hp =>
      ⟨⟨p.1, p.2.1, p.2.2, hp⟩, rfl⟩
    have henc : ∀ i j, enc i = enc j → i = j := by
      rintro ⟨t, k, i⟩ ⟨t', k', j⟩ e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain rfl : i = j := Fin.ext e
      rfl
    constructor
    · rintro ⟨⟨i⟩, hall⟩
      refine ⟨⟨(i.1, i.2.1), i.2.2.pos⟩, fun p q hp hq => ?_⟩
      obtain ⟨i, rfl⟩ := hdec p hp
      obtain ⟨j, rfl⟩ := hdec q hq
      exact (hall i j).lift enc fun a b hab => (hadj a b).1 hab
    · rintro ⟨⟨⟨t, k⟩, hp⟩, hall⟩
      refine ⟨⟨⟨t, k, ⟨0, hp⟩⟩⟩, fun i j => ?_⟩
      have key : ∀ q, Relation.ReflTransGen (g.PiecesAdjacent x) (enc i) q →
          ∃ j, enc j = q ∧ Relation.ReflTransGen P.Adjacent i j := fun q hq => by
        induction hq with
        | refl => exact ⟨i, rfl, .refl⟩
        | tail _ hst ih =>
          obtain ⟨j, rfl, hij⟩ := ih
          obtain ⟨a, b, l, -, -, -, hl⟩ := id hst
          obtain ⟨k, rfl⟩ := hdec _ hl.1
          exact ⟨k, rfl, hij.tail ((hadj j k).2 hst)⟩
      obtain ⟨j', hj', hij⟩ := key _ (hall (enc i) (enc j) i.2.2.2 j.2.2.2)
      exact henc _ _ hj' ▸ hij
  · have hx := g.arcSum_eq_of_hasPieceCoordinates h
    obtain ⟨m, hm⟩ := g.two_dvd_sum_arcSum hx
    have hA : ∑ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), P.sides i =
        ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
      rw [hsides, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [arcSum, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← Finset.sum_mul, sum_arcNumber_eq_pieceSides]
      rw [mul_comm]
    have hF : Fintype.card (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) = ∑ p, x p := by
      simp [Fintype.card_sigma, Fintype.sum_prod_type]
    have hw := h.surfaceWeight_eq_coordinateWeight hrev hV
    have hm' : (∑ t, ∑ a, ∑ b, (arcSum x (t, a) b : ℤ)) = 2 * m := by exact_mod_cast hm
    rw [Surface.PolygonPresentation.eulerNumber, hA, hF, hm, hw, HasEulerCharacteristic,
      eulerTwice, hm']
    push_cast
    omega

end TetrahedralGluing
