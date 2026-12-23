/-
The contraction of the 6j-symbol of a shadow with one true vertex.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.EdgeVectors
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.ThreeDiscs.Contraction
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.SymbolProduct
import Canon.Lemmas.StatementNotions.ShadowLinks.OneVertex
import Canon.StatementNotions.ShadowWeight

/-!
# The contraction over a shadow with one true vertex

The normalised 6j-symbol of the true vertex is contracted along two loops.  The vertices of valence
two on the loops pass the vectors on, and what remains is the trace of the symbol over bases of the
multiplicity spaces of the loops.

## Main results

* `StatementNotions.ShadowLinks.OneVertex.vertexEdgeFactor_eq_sum_bases`: the contraction.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel SpineModels
  FurtherTheory FurtherTheory.ShadowFrames CategoryTheory MonoidalCategory TensorCat
  TensorCat.Shadow TensorNetwork

namespace StatementNotions.ShadowLinks.OneVertex

universe w v u

/-- The orientation of the regions. -/
abbrev orientation : (listed triangles).RegionOrientation :=
  isOrientationTable.orientation

/-- The frame. -/
abbrev frame : (listed triangles).GermFrame :=
  isFrameTable.frame

/-- The singular edges are the steps of the two loops. -/
theorem isSingularEdge_iff (i j : Fin 15) :
    (listed triangles).IsSingularEdge (corner i) (corner j) ↔
      ∃ m, step m = (i, j) ∨ step m = (j, i) := by
  rw [← nbrs_triangles, (isListed_listed _).isSingularEdge_iff isFrameTable.card_eq]
  simp [corner_injective.eq_iff, nbrs]

/-- The edges of the loops. -/
def edge (m : Fin 6) : FirstEnds frame :=
  ⟨(corner (step m).1, corner (step m).2), (isSingularEdge_iff _ _).2 ⟨m, .inl rfl⟩, by
    simp [IsFrameTable.frame, (isListed_listed triangles).number_apply]⟩

/-- The steps are all singular edges, once each. -/
theorem edge_bijective : Function.Bijective edge := by
  constructor
  · intro m m' h
    have h' := congrArg Subtype.val h
    have h1 := corner_injective (congrArg Prod.fst h')
    have h2 := corner_injective (congrArg Prod.snd h')
    clear h h'
    revert m m'
    decide +kernel
  · rintro ⟨⟨w, x⟩, h, hf⟩
    obtain ⟨i, j, rfl, rfl, -⟩ := ((isListed_listed _).isSingularEdge_iff
      isFrameTable.card_eq w x).1 h
    obtain ⟨m, hm⟩ : ∃ m, step m = (i, j) := by
      simpa [IsFrameTable.frame, (isListed_listed triangles).number_apply] using hf
    exact ⟨m, Subtype.ext (by simp [edge, hm])⟩

variable {ι : Type*} {col : Finset (Fin 15 → ℝ) → ι} {φ : Fin 3 → ι}

/-- The legs along the two loops. -/
def leg (φ : Fin 3 → ι) (m : Fin 6) : Fin 3 → ι × Bool :=
  if m < 3 then ![(φ 0, true), (φ 2, false), (φ 2, true)]
  else ![(φ 2, false), (φ 1, true), (φ 2, true)]

section Legs

variable (hcol : ∀ t ∈ triangles, col (t.image corner) = φ (regionOf t))

include hcol

/-- The legs at the start of a step. -/
theorem germLeg_eq (m : Fin 6) (l : Fin 3) :
    germLeg orientation col (corner (step m).1) (corner (step m).2)
      (frame.side (corner (step m).1) (corner (step m).2) l) = leg φ m l := by
  have h := (by decide +kernel : ∀ m l, (step m).1 ≠ (step m).2 ∧
    (step m).1 ≠ side (step m).1 (step m).2 l ∧ (step m).2 ≠ side (step m).1 (step m).2 l ∧
    {(step m).1, (step m).2, side (step m).1 (step m).2 l} ∈ triangles ∧
    (regionOf {(step m).1, (step m).2, side (step m).1 (step m).2 l},
      decide (((step m).1, (step m).2, side (step m).1 (step m).2 l) ∈ positive)) =
        leg id m l) m l
  rw [isFrameTable.side_frame, isOrientationTable.germLeg_eq hcol h.1 h.2.1 h.2.2.1 h.2.2.2.1]
  have e : leg φ m l = ((φ (leg id m l).1), (leg id m l).2) := by
    unfold leg
    split_ifs <;> fin_cases l <;> rfl
  rw [e, ← h.2.2.2.2]

end Legs

/-- The edges that start at the vertices of valence two. -/
def start : Fin 4 → Fin 6 :=
  ![1, 2, 4, 5]

/-- The valences of the vertices. -/
theorem ncard_branches (i : Fin 15) : ((listed triangles).branches (corner i)).ncard =
    if i = 0 then 4 else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 2 else 0 := by
  rw [(isListed_listed _).ncard_branches isFrameTable.card_eq]
  revert i
  decide +kernel

/-- The vertices of the loops. -/
def node : Fin 4 ⊕ Unit → Nodes (listed triangles)
  | .inl q => .inl ⟨corner (step (start q)).1, by
      rw [ncard_branches]
      revert q
      decide +kernel⟩
  | .inr _ => .inr ⟨corner 0, ncard_branches 0⟩

/-- The vertices of the loops are all singular vertices, once each. -/
theorem node_bijective : Function.Bijective node := by
  constructor
  · rintro (q | _) (q' | _) h
    · have h' := corner_injective (congrArg nodePoint h)
      rw [(by decide +kernel : ∀ q q' : Fin 4, (step (start q)).1 = (step (start q')).1 → q = q')
        q q' h']
    · simp [node] at h
    · simp [node] at h
    · rfl
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩) <;>
      obtain ⟨i, rfl⟩ := (isListed_listed triangles).exists_eq_of_branches isFrameTable.card_eq
        (w := w) (by omega) <;> rw [ncard_branches] at hw
    · obtain ⟨q, rfl⟩ := (by decide +kernel : ∀ i : Fin 15,
        (if i = 0 then 4 else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 2 else 0) = 2 →
          ∃ q, (step (start q)).1 = i) i hw
      exact ⟨.inl q, rfl⟩
    · obtain rfl := (by decide +kernel : ∀ i : Fin 15,
        (if i = 0 then 4 else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 2 else 0) = 4 → 0 = i) i hw
      exact ⟨.inr (), rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} {K : Type*}
  (u : ∀ x y z : ι × Bool, K → multiplicitySpace V x y z)
  (u' : ∀ x y z : ι × Bool, K → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x))

variable (r col) in
/-- The vectors of the germs for a member of each family at each edge. -/
abbrev germs (P : FirstEnds frame → K) (w x : Fin 15 → ℝ) : germSpace V orientation frame col w x :=
  germVectorOf k V r orientation frame col (fun e => u _ _ _ (P e)) (fun e => u' _ _ _ (P e)) w x

/-- The germ at the end of a step is listed opposite to that at its start. -/
theorem side_step (m : Fin 6) :
    frame.side (corner (step m).2) (corner (step m).1) =
      ![frame.side (corner (step m).1) (corner (step m).2) 2,
        frame.side (corner (step m).1) (corner (step m).2) 1,
        frame.side (corner (step m).1) (corner (step m).2) 0] := by
  ext l : 1
  have h := (by decide +kernel : ∀ m l, side (step m).2 (step m).1 l =
    side (step m).1 (step m).2 l.rev) m l
  rw [isFrameTable.side_frame, h]
  simp only [isFrameTable.side_frame]
  fin_cases l <;> rfl

section Values

variable (hcol : ∀ t ∈ triangles, col (t.image corner) = φ (regionOf t))

include hcol

/-- The value at a vertex of valence two: the pairing of the vectors of its two steps. -/
theorem pairValueOf_start (P : FirstEnds frame → K) (q : Fin 4) :
    pairValueOf k θ V orientation frame col (germs (k := k) col r u u' P)
        (corner (step (start q)).1) =
      multiplicityPairing k θ V
        (u (leg φ (start q) 0) (leg φ (start q) 1) (leg φ (start q) 2) (P (edge (start q))))
        (u' (leg φ (start q) 0) (leg φ (start q) 1) (leg φ (start q) 2)
          (P (edge (start q - 1)))) := by
  have ht := (by decide +kernel : ∀ q, (step (start q - 1)).2 = (step (start q)).1 ∧
    pair (step (start q)).1 0 = (step (start q)).2 ∧
    pair (step (start q)).1 1 = (step (start q - 1)).1) q
  have hl : leg φ (start q - 1) = leg φ (start q) := by fin_cases q <;> rfl
  refine (FurtherTheory.ThreeDiscs.pairValueOf_eq _ _ (edge (start q)) (edge (start q - 1))
    (congrArg corner ht.1) ((isFrameTable.pairNumbering_frame _ _).trans (congrArg corner ht.2.1))
    ((isFrameTable.pairNumbering_frame _ _).trans (congrArg corner ht.2.2)) (side_step _)
    fun j => (germLeg_eq hcol _ j).trans (hl ▸ (germLeg_eq hcol _ j).symm)).trans ?_
  have e := germLeg_eq (φ := φ) hcol (start q)
  have e' := germLeg_eq (φ := φ) hcol (start q - 1)
  rw [hl] at e'
  have key : ∀ {x y z x₁ y₁ z₁ x' y' z' : ι × Bool} (_ : x = x') (_ : y = y') (_ : z = z')
      (_ : x₁ = x') (_ : y₁ = y') (_ : z₁ = z') (a b : K),
      multiplicityPairing k θ V (u x y z a) (recast V (u' x₁ y₁ z₁ b)) =
        multiplicityPairing k θ V (u x' y' z' a) (u' x' y' z' b) := by
    rintro x y z _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl a b
    rw [recast_self]
  exact key (e 0) (e 1) (e 2) (e' 0) (e' 1) (e' 2) _ _

/-- The vector at the start of a step. -/
theorem recast_germs_first (P : FirstEnds frame → K) (m : Fin 6) {x y z : ι × Bool}
    (hx : leg φ m 0 = x) (hy : leg φ m 1 = y) (hz : leg φ m 2 = z) :
    (recast V (germs (k := k) col r u u' P (corner (step m).1) (corner (step m).2)) :
      multiplicitySpace V x y z) = u x y z (P (edge m)) := by
  subst hx hy hz
  have key : ∀ {x y z x' y' z' : ι × Bool} (_ : x = x') (_ : y = y') (_ : z = z') (a : K),
      (recast V (u x y z a) : multiplicitySpace V x' y' z') = u x' y' z' a := by
    rintro x y z _ _ _ rfl rfl rfl a
    exact recast_self V _
  exact (congrArg (recast V) (germVectorOf_first _ _ (edge m))).trans
    (key (germLeg_eq hcol m 0) (germLeg_eq hcol m 1) (germLeg_eq hcol m 2) _)

/-- The vector at the end of a step. -/
theorem recast_germs_second (P : FirstEnds frame → K) (m : Fin 6) {x y z : ι × Bool}
    (hx : leg φ m 0 = x) (hy : leg φ m 1 = y) (hz : leg φ m 2 = z) :
    (recast V (germs (k := k) col r u u' P (corner (step m).2) (corner (step m).1)) :
      multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) = u' x y z (P (edge m)) := by
  subst hx hy hz
  have key : ∀ {x y z x' y' z' : ι × Bool} (_ : x = x') (_ : y = y') (_ : z = z') (a : K),
      (recast V (u' x y z a) : multiplicitySpace V (negLeg z') (negLeg y') (negLeg x')) =
        u' x' y' z' a := by
    rintro x y z _ _ _ rfl rfl rfl a
    exact recast_self V _
  exact (recast_germVectorOf_second _ _ (edge m) (side_step m)).trans
    (key (germLeg_eq hcol m 0) (germLeg_eq hcol m 1) (germLeg_eq hcol m 2) _)

/-- The value at the true vertex: the 6j-symbol of the vectors at the ends of the loops. -/
theorem quadValueOf_zero (P : FirstEnds frame → K) :
    quadValueOf k θ V orientation frame col (germs (k := k) col r u u' P) (corner 0) =
      normalisedSixJ k θ V (u (φ 0, true) (φ 2, false) (φ 2, true) (P (edge 0)))
        (u (φ 2, false) (φ 1, true) (φ 2, true) (P (edge 3)))
        (u' (φ 0, true) (φ 2, false) (φ 2, true) (P (edge 2)))
        (u' (φ 2, false) (φ 1, true) (φ 2, true) (P (edge 5))) := by
  have h5 : germLeg orientation col (corner 0) (corner 2) (frame.side (corner 0) (corner 2) 1) =
      (φ 2, true) := by
    have h := germLeg_second (ε := orientation) (col := col) (edge 2) 1
    have e := congrFun (side_step 2) 1
    rw [show frame.side (corner 0) (corner 2) 1 = frame.side (corner 2) (corner 0) 1 from e]
    refine h.trans ((congrArg negLeg (germLeg_eq hcol 2 1)).trans rfl)
  refine (quadValueOf_eq _ (funext fun l => isFrameTable.quadNumbering_frame 0 l)
    (germLeg_eq hcol 0 0) (germLeg_eq hcol 0 1) (germLeg_eq hcol 0 2) (germLeg_eq hcol 3 1)
    (germLeg_eq hcol 3 2) h5).trans ?_
  congr 1
  exacts [recast_germs_first u u' hcol P 0 rfl rfl rfl,
    recast_germs_first u u' hcol P 3 rfl rfl rfl,
    recast_germs_second u u' hcol P 2 rfl rfl rfl, recast_germs_second u u' hcol P 5 rfl rfl rfl]

end Values

/-- Singular vertices have valence two or four. -/
theorem ncard_branches_eq_two_or_four {w x : Fin 15 → ℝ}
    (h : (listed triangles).IsSingularEdge w x) :
    ((listed triangles).branches w).ncard = 2 ∨ ((listed triangles).branches w).ncard = 4 := by
  obtain ⟨i, j, rfl, rfl, -⟩ := ((isListed_listed _).isSingularEdge_iff
    isFrameTable.card_eq w x).1 h
  obtain ⟨m, hm⟩ := (isSingularEdge_iff i j).1 h
  rw [ncard_branches]
  clear h
  revert i j m
  decide +kernel

/-- Every singular edge is joined to the true vertex. -/
theorem not_onCircleEdge (w : Fin 15 → ℝ) : ¬OnCircleEdge (listed triangles) w := by
  intro hw
  have h2 := hw w .refl
  obtain ⟨i, rfl⟩ := (isListed_listed triangles).exists_eq_of_branches isFrameTable.card_eq
    (w := w) (by omega)
  rw [ncard_branches] at h2
  have h0 := hw (corner 0) (.single ((isSingularEdge_iff i 0).2 ((by decide +kernel : ∀ i : Fin 15,
    (if i = 0 then 4 else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 then 2 else 0) = 2 →
      ∃ m, step m = (i, 0) ∨ step m = (0, i)) i h2)))
  rw [ncard_branches] at h0
  exact absurd h0 (by decide)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Fintype K]

/-- Vectors that are passed on along a loop of three edges. -/
theorem sum_loop {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {p : X →ₗ[k] Y →ₗ[k] k} {b : K → X} {b' : K → Y} (h : IsDualPair p b b') {L : K → X → k}
    (hL : ∀ c, IsLinearMap k (L c)) :
    ∑ q : Fin 3 → K, p (b (q 1)) (b' (q 0)) * p (b (q 2)) (b' (q 1)) * L (q 2) (b (q 0)) =
      ∑ c, L c (b c) := by
  let e : K × K × K ≃ (Fin 3 → K) :=
    ⟨fun a => ![a.2.2, a.2.1, a.1], fun q => (q 2, q 1, q 0), fun _ => rfl, fun q => by
      ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    ((FurtherTheory.TetrahedralSymbol.sum_mul_apply h (hL c) 1 (b c)).trans (one_mul _))
  rw [one_mul, ← FurtherTheory.TetrahedralSymbol.sum_mul_apply h (hL c)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * L c (b i)) (mul_comm _ _)

/-- The contraction in dual families of vectors. -/
theorem vertexEdgeFactor_eq (hcol : ∀ t ∈ triangles, col (t.image corner) = φ (regionOf t))
    (hu : ∀ x y z, IsDualPair (pairForm k (tripleCap (legPairing θ V x) (legPairing θ V y)
      (legPairing θ V z))) (u x y z) (u' x y z)) :
    vertexEdgeFactor k θ V r orientation frame col =
      ∑ i, ∑ j, normalisedSixJ k θ V (u (φ 0, true) (φ 2, false) (φ 2, true) i)
        (u (φ 2, false) (φ 1, true) (φ 2, true) j) (u' (φ 0, true) (φ 2, false) (φ 2, true) i)
        (u' (φ 2, false) (φ 1, true) (φ 2, true) j) := by
  classical
  let _ := Fintype.ofBijective _ edge_bijective
  let _ := Fintype.ofBijective _ node_bijective
  let n := (finSumFinEquiv (m := 3) (n := 3)).trans (Equiv.ofBijective _ edge_bijective)
  rw [vertexEdgeFactor_eq_sum (fun _ _ => ncard_branches_eq_two_or_four)
    (fun e => u _ _ _) (fun e => u' _ _ _) fun e => hu _ _ _]
  let A := fun i j => multiplicityPairing k θ V (u (φ 0, true) (φ 2, false) (φ 2, true) i)
    (u' (φ 0, true) (φ 2, false) (φ 2, true) j)
  let B := fun i j => multiplicityPairing k θ V (u (φ 2, false) (φ 1, true) (φ 2, true) i)
    (u' (φ 2, false) (φ 1, true) (φ 2, true) j)
  let G := fun q m : Fin 3 → K => A (q 1) (q 0) * A (q 2) (q 1) * B (m 1) (m 0) * B (m 2) (m 1) *
    normalisedSixJ k θ V (u (φ 0, true) (φ 2, false) (φ 2, true) (q 0))
      (u (φ 2, false) (φ 1, true) (φ 2, true) (m 0)) (u' (φ 0, true) (φ 2, false) (φ 2, true) (q 2))
      (u' (φ 2, false) (φ 1, true) (φ 2, true) (m 2))
  have hP : ∀ P : FirstEnds frame → K,
      ∏ n, nodeValue k θ V orientation frame col (germs (k := k) col r u u' P) n =
        G (fun j => P (n (.inl j))) (fun j => P (n (.inr j))) := by
    intro P
    rw [← node_bijective.prod_comp, Fintype.prod_sum_type, Fin.prod_univ_four]
    simp only [node, nodeValue, pairValueOf_start u u' hcol, Finset.univ_unique,
      Finset.prod_singleton, quadValueOf_zero u u' hcol]
    rfl
  refine (Finset.sum_congr rfl fun P _ => hP P).trans
    ((FurtherTheory.SuspendedTetrahedron.sum_parts n G).trans ?_)
  have hA := fun m : Fin 3 → K => sum_loop (hu (φ 0, true) (φ 2, false) (φ 2, true))
    (L := fun c x => B (m 1) (m 0) * B (m 2) (m 1) * normalisedSixJ k θ V x
      (u (φ 2, false) (φ 1, true) (φ 2, true) (m 0)) (u' (φ 0, true) (φ 2, false) (φ 2, true) c)
      (u' (φ 2, false) (φ 1, true) (φ 2, true) (m 2))) fun c => by
        have h := FurtherTheory.TetrahedralSymbol.isLinearMap_normalisedSixJ_first (k := k) V θ
          (a := (φ 0, true)) (b := (φ 2, false)) (c := (φ 2, true)) (d := (φ 1, true))
          (e := (φ 2, true)) (f := (φ 2, true)) (u (φ 2, false) (φ 1, true) (φ 2, true) (m 0))
          (u' (φ 0, true) (φ 2, false) (φ 2, true) c)
          (u' (φ 2, false) (φ 1, true) (φ 2, true) (m 2))
        exact ⟨fun x y => by rw [h.map_add, mul_add], fun a x => by
          rw [h.map_smul, mul_smul_comm]⟩
  have hB := fun c : K => sum_loop (hu (φ 2, false) (φ 1, true) (φ 2, true))
    (L := fun d x => normalisedSixJ k θ V (u (φ 0, true) (φ 2, false) (φ 2, true) c) x
      (u' (φ 0, true) (φ 2, false) (φ 2, true) c)
      (u' (φ 2, false) (φ 1, true) (φ 2, true) d)) fun d =>
        FurtherTheory.TetrahedralSymbol.isLinearMap_normalisedSixJ_second (k := k) V θ
          (a := (φ 0, true)) (b := (φ 2, false)) (c := (φ 2, true)) (d := (φ 1, true))
          (e := (φ 2, true)) (f := (φ 2, true)) _ _ _
  simp only [← multiplicityPairing_eq_pairForm] at hA hB
  simp only [← hB]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun m _ => Eq.trans ?_ (hA m)
  exact Finset.sum_congr rfl fun q _ => by
    simp only [G, A, mul_assoc]

/-- Dual families of one pairing give the same sum of the values of a bilinear form. -/
theorem sum_eq_of_isDualPair {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] {p : X →ₗ[k] Y →ₗ[k] k} {K' : Type*} [Fintype K'] {b : K → X} {b' : K → Y}
    {c : K' → X} {c' : K' → Y} (hb : IsDualPair p b b') (hc : IsDualPair p c c') {L : X → Y → k}
    (h : ∀ y, IsLinearMap k fun x => L x y) (h' : ∀ x, IsLinearMap k (L x)) :
    ∑ i, L (b i) (b' i) = ∑ j, L (c j) (c' j) := by
  have e : ∀ i, L (b i) (b' i) = ∑ j, p (b i) (c' j) * L (c j) (b' i) := fun i => by
    have e := map_sum ((h (b' i)).mk' _) (fun j => p (b i) (c' j) • c j) Finset.univ
    rw [hc.1] at e
    exact e.trans (Finset.sum_congr rfl fun j _ => (h (b' i)).map_smul _ _)
  have e' : ∀ j, L (c j) (c' j) = ∑ i, p (b i) (c' j) * L (c j) (b' i) := fun j => by
    have e := map_sum ((h' (c j)).mk' _) (fun i => p (b i) (c' j) • b' i) Finset.univ
    rw [hb.2] at e
    exact e.trans (Finset.sum_congr rfl fun i _ => (h' (c j)).map_smul _ _)
  simp only [e, e']
  exact Finset.sum_comm


/-- Dual families of two pairings give the same sum of the values of a form in four variables. -/
theorem sum_sum_eq_of_isDualPair {X Y X' Y' : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    {p : X →ₗ[k] X' →ₗ[k] k} {q : Y →ₗ[k] Y' →ₗ[k] k} {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {u : K → X} {u' : K → X'} {v : K → Y} {v' : K → Y'} {b : κ → X} {b' : κ → X'} {c : κ' → Y}
    {c' : κ' → Y'} (hu : IsDualPair p u u') (hv : IsDualPair q v v') (hb : IsDualPair p b b')
    (hc : IsDualPair q c c') {S : X → Y → X' → Y' → k} (h1 : ∀ y x' y', IsLinearMap k (S · y x' y'))
    (h2 : ∀ x x' y', IsLinearMap k (S x · x' y')) (h3 : ∀ x y y', IsLinearMap k (S x y · y'))
    (h4 : ∀ x y x', IsLinearMap k (S x y x')) :
    ∑ i, ∑ j, S (u i) (v j) (u' i) (v' j) = ∑ i, ∑ j, S (b i) (c j) (b' i) (c' j) := by
  refine (Finset.sum_congr rfl fun i _ => sum_eq_of_isDualPair hv hc
    (L := fun y y' => S (u i) y (u' i) y') (fun _ => h2 _ _ _) fun _ => h4 _ _ _).trans ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
  exact Finset.sum_congr rfl fun j _ => sum_eq_of_isDualPair hu hb
    (L := fun x x' => S x (c j) x' (c' j)) (fun _ => h1 _ _ _) fun _ => h3 _ _ _

/-- **The contraction over the two loops** is the trace of the normalised 6j-symbol of the true
vertex over bases of the multiplicity spaces of the loops. -/
theorem vertexEdgeFactor_eq_sum_bases [Finite ι] (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (hcol : ∀ t ∈ triangles, col (t.image corner) = φ (regionOf t))
    (F : (listed triangles).GermFrame)
    {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : Module.Basis κ k (multiplicitySpace V (φ 0, true) (φ 2, false) (φ 2, true)))
    (c : Module.Basis κ' k (multiplicitySpace V (φ 2, false) (φ 1, true) (φ 2, true))) :
    vertexEdgeFactor k θ V r orientation F col = ∑ i, ∑ j,
      normalisedSixJ k θ V (b i) (c j) (dualGermVector k θ V b i) (dualGermVector k θ V c j) := by
  classical
  rw [vertexEdgeFactor_eq_of_frames hθ h hr (finite_faces_listed _)
    (fun _ _ => ncard_branches_eq_two_or_four)
    (fun _ _ _ => isRegionTable.eq_of_sameCorner hcol) frame F]
  obtain ⟨n, u, u', hu⟩ := FurtherTheory.TetrahedralSymbol.exists_isDualPair_legs (k := k) θ V
  obtain ⟨b', hb, hb'⟩ := exists_dual_multiplicityPairing V k θ b
  obtain ⟨c', hc, hc'⟩ := exists_dual_multiplicityPairing V k θ c
  rw [vertexEdgeFactor_eq u u' hcol hu, funext fun i => dualGermVector_eq V k θ b i (hb' i),
    funext fun i => dualGermVector_eq V k θ c i (hc' i)]
  exact sum_sum_eq_of_isDualPair (hu (φ 0, true) (φ 2, false) (φ 2, true))
    (hu (φ 2, false) (φ 1, true) (φ 2, true)) hb hc
    (S := fun x y x' y' => normalisedSixJ k θ V (a := (φ 0, true)) (b := (φ 2, false))
      (c := (φ 2, true)) (d := (φ 1, true)) (e := (φ 2, true)) (f := (φ 2, true)) x y x' y')
    (fun _ _ _ => TetrahedralSymbol.isLinearMap_normalisedSixJ_first V θ _ _ _)
    (fun _ _ _ => TetrahedralSymbol.isLinearMap_normalisedSixJ_second V θ (c := (φ 2, true)) _ _ _)
    (fun _ _ _ => TetrahedralSymbol.isLinearMap_normalisedSixJ_third V θ _ _ _)
    (fun _ _ _ => TetrahedralSymbol.isLinearMap_normalisedSixJ_fourth V θ _ _ _)

end StatementNotions.ShadowLinks.OneVertex


end
