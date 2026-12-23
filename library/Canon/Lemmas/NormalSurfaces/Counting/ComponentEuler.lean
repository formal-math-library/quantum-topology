/-
The Euler characteristic of a component of a surface in partially glued tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Counting.DoubleLift
import Canon.Lemmas.NormalSurfaces.Surface.PieceFaces
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# The Euler characteristic of a component

In the mirror double the pieces of a surface are polygons, and a component of the surface is the
union of the polygons of a class of pieces in the first copy.  Its border sides are those in free
faces, each glued pair of sides is counted in the face that owns it, and its corners are the points
on the chosen edges.  So its Euler characteristic in singular homology is
`OrbitCount.componentEuler`.

* `NormalSurfaces.eulerCharacteristic_pieceUnion`: the union of a class of pieces.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface AlgebraicTopology

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}

/-- Glued edges stay glued in each copy of the double. -/
theorem endPair_eq_of_eqvGen {e e' : Edge n} (h : Relation.EqvGen (EdgeGlued G) e e') (s : Bool) :
    (mirrorDouble G).endPair ((e.1, s), e.2) = (mirrorDouble G).endPair ((e'.1, s), e'.2) := by
  induction h with
  | rel u v huv =>
    obtain ⟨a, f, σ, hf, hb, hc, rfl⟩ := huv
    exact Quot.sound ⟨a, hb, hc, by simp [mirrorDouble, mirrorPair_of_some G hf]⟩
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Edges glued in the double fold to glued edges. -/
theorem eqvGen_of_endPair_eq {o o' : (Fin n × Bool) × Fin 4 × Fin 4}
    (h : (mirrorDouble G).endPair o = (mirrorDouble G).endPair o') :
    Relation.EqvGen (EdgeGlued G) (o.1.1, o.2) (o'.1.1, o'.2) := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel u v huv =>
    obtain ⟨a, hb, hc, rfl⟩ := huv
    rcases hf : G.pairing (u.1.1, a) with _ | ⟨f, σ⟩
    · simp only [mirrorDouble, mirrorPair_of_none G hf, Equiv.Perm.coe_one, id_eq]
      exact .refl _
    · simp only [mirrorDouble, mirrorPair_of_some G hf]
      exact .rel _ _ ⟨a, f, σ, hf, hb, hc, rfl⟩
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The crossings of a type are the arcs at the ends of an edge in a face at it. -/
theorem exists_crossings_eq (k : Fin 10) (b c : Fin 4) :
    ∃ a, a ≠ b ∧ a ≠ c ∧ crossings k b c = arcNumber k a b + arcNumber k a c := by
  rcases hf : (List.finRange 4).find? fun a => decide (a ≠ b ∧ a ≠ c) with _ | a
  · obtain ⟨a, ha⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
    exact absurd (List.find?_eq_none.1 hf a (List.mem_finRange a)) (by simpa using ha)
  · have ha := List.find?_some hf
    simp only [decide_eq_true_eq] at ha
    exact ⟨a, ha.1, ha.2, by simp only [crossings, hf]⟩

/-- A point of a piece on an edge is not at its ends. -/
theorem coord_mem_Ioo {D : Set (stdSimplex ℝ (Fin 4))} {m : ℕ} [NeZero m]
    {φ : ℂ → stdSimplex ℝ (Fin 4)} {face : Fin m → Fin 4} (hP : IsPolygonPiece D φ face)
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D) {b c : Fin 4} (hbc : b ≠ c) (he : y ∈ edgeOf b c) :
    (y : Fin 4 → ℝ) b ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, d, hab, hac, hdb, hdc, had⟩ := (by decide : ∀ b c : Fin 4, b ≠ c → ∃ a d : Fin 4,
    a ≠ b ∧ a ≠ c ∧ d ≠ b ∧ d ≠ c ∧ a ≠ d) b c hbc
  refine ⟨lt_of_le_of_ne (y.2.1 b) fun h0 => ?_, lt_of_le_of_ne (coord_le_one y b) fun h1 => ?_⟩
  · exact not_three_zeros hP hy had hab hdb (he a hab hac) (he d hdb hdc) h0.symm
  · refine not_three_zeros hP hy had hac hdc (he a hab hac) (he d hdb hdc) ?_
    rw [coord_right_of_mem_edgeOf hbc he, h1, sub_self]

/-- A subset of the sides cut out polygon by polygon. -/
theorem ncard_sigma_eq_sum {ι : Type} [Fintype ι] {m : ι → ℕ} (κ : Set ι)
    [DecidablePred (· ∈ κ)] (Q : (Σ i, Fin (m i)) → Prop) :
    {s : Σ i, Fin (m i) | s.1 ∈ κ ∧ Q s}.ncard =
      ∑ i ∈ Finset.univ.filter (· ∈ κ), {l | Q ⟨i, l⟩}.ncard := by
  classical
  rw [show {s : Σ i, Fin (m i) | s.1 ∈ κ ∧ Q s} = ↑((Finset.univ.filter (· ∈ κ)).sigma fun i =>
      Finset.univ.filter fun l => Q ⟨i, l⟩) by ext s; simp, ncard_coe_finset, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ncard_coe_finset]
  simp

/-- The points on the edges of `E` of the pieces of a set of polygons, each with its polygon and
its edge. -/
def edgePoints (D : Piece n → Set (stdSimplex ℝ (Fin 4)))
    (E : Finset (Edge n)) (κ : Set ({q // q ∈ allPieces x} × Bool)) :
    Set (({q // q ∈ allPieces x} × Bool) × Edge n × stdSimplex ℝ (Fin 4)) :=
  {z | z.1 ∈ κ ∧ z.2.1 ∈ E ∧ z.2.1.1 = z.1.1.1.1 ∧
    z.2.2 ∈ D z.1.1.1 ∩ edgeOf z.2.1.2.1 z.2.1.2.2}

/-- The point of the double that the point of a polygon on an edge gives in the first copy. -/
def doublePoint (G : PartialGluing n)
    (z : ({q // q ∈ allPieces x} × Bool) × Edge n × stdSimplex ℝ (Fin 4)) :
    (mirrorDouble G).space :=
  Quot.mk _ ⟨(z.2.1.1, false), z.2.2⟩

section Lift

variable {S : Set G.space}
  (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
  {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)
  (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
  (hemp : ∀ p ∉ allPieces x, D p = ∅)

  {S' : Set (mirrorDouble G).space}
  {P : PolygonPresentation S' ({q // q ∈ allPieces x} × Bool)}
  {φ : ({q // q ∈ allPieces x} × Bool) → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  (hlift : PresentationLift P (fun i => (i.1.1.1, i.2)) (fun i => D i.1.1) φ face)

open scoped Classical in
include hlift hD in
/-- The sides in given faces of a set of polygons, counted by the arcs of the types. -/
theorem ncard_sides_eq_sum (κ : Set ({q // q ∈ allPieces x} × Bool)) (F : Fin n → Fin 4 → Prop) :
    {s : P.Side | s.1 ∈ κ ∧ F s.1.1.1.1 (face s)}.ncard =
      ∑ i ∈ Finset.univ.filter (· ∈ κ),
        ∑ a, if F i.1.1.1 a then ∑ b, arcNumber i.1.1.2.1 a b else 0 := by
  have : ∀ i, NeZero (P.sides i) := fun i => ⟨by have := P.two_le i; omega⟩
  rw [ncard_sigma_eq_sum κ fun s : P.Side => F s.1.1.1.1 (face s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hA : ∀ a, (∑ b, arcNumber i.1.1.2.1 a b) =
      (Finset.univ.filter fun l => face ⟨i, l⟩ = a).card :=
    fun a => by
      rw [← ncard_coe_finset, Finset.coe_filter]
      simpa using (ncard_face_eq (hD _ i.1.2) (isPolygonPiece_lift hlift i) a).symm
  simp only [hA]
  rw [show {l | F i.1.1.1 (face ⟨i, l⟩)}.ncard =
      (Finset.univ.filter fun l => F i.1.1.1 (face ⟨i, l⟩)).card by
        rw [← ncard_coe_finset]; simp,
    Finset.card_eq_sum_card_fiberwise (f := fun l => face ⟨i, l⟩)
      (t := Finset.univ.filter (F i.1.1.1)) (by intro l hl; simpa using hl)]
  refine Finset.sum_congr rfl fun a ha => congrArg Finset.card ?_
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hl => hl.2, fun hl => ⟨hl ▸ (Finset.mem_filter.1 ha).2, hl⟩⟩

include h hd hU hL hLp hglue hlift in
/-- In the class of `p` in the first copy a side is glued inside the class exactly when its face
is glued. -/
theorem partner_mem_class_iff (p : Piece n) {s : P.Side}
    (hs : s.1.2 = false ∧ SameComponent G x p s.1.1.1) :
    ((P.partner s).1.2 = false ∧ SameComponent G x p (P.partner s).1.1.1) ↔
      G.pairing (s.1.1.1.1, face s) ≠ none := by
  have hpf : (((P.partner s).1.1.1.1, (P.partner s).1.2), face (P.partner s)) =
      (mirrorDouble G).partner ((s.1.1.1.1, s.1.2), face s) :=
    hlift.partner_face s
  rcases hf : G.pairing (s.1.1.1.1, face s) with _ | ⟨f, σ⟩
  · simp only [ne_eq, not_true_eq_false, iff_false]
    intro hp
    simp only [mirrorDouble, mirrorPair_of_none G hf, Prod.mk.injEq] at hpf
    have h2 := hpf.1.2
    rw [hs.1, hp.1] at h2
    simp at h2
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    simp only [mirrorDouble, mirrorPair_of_some G hf, Prod.mk.injEq] at hpf
    refine ⟨hpf.1.2.trans hs.1, ?_⟩
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy : φ s.1 (rim (P.sides s.1) (s.2 + 1 / 2)) ∈ D s.1.1.1 :=
      hlift.image_eq s.1 ▸ mem_image_of_mem _ (rim_mem_closedBall _ _)
    have hy' := (hlift.image_eq (P.partner s).1).subset (mem_image_of_mem (φ (P.partner s).1)
      (rim_mem_closedBall (P.sides (P.partner s).1)
        ((P.partner s).2 + turnParam (P.flipped s) (1 / 2))))
    rw [hlift.partner_point s _ (Ioo_subset_Icc_self ht)] at hy'
    have hv : (mirrorDouble G).vertexMap ((s.1.1.1.1, s.1.2), face s) = σ := by
      simp [mirrorDouble, mirrorPair_of_some G hf]
    rw [hv] at hy'
    refine .trans _ _ _ hs.2 (sameComponent_of_mk_eq h hd hU hL hLp hglue hy hy' (Quot.sound
      ⟨face s, f, σ, hf, (hlift.side s _ ht _).2 rfl, hpf.1.1.symm, fun c => by simp⟩))

include hlift in
/-- In polygons closed under the glued faces, a glued pair of sides is owned once. -/
theorem two_mul_ncard_owned (κ : Set ({q // q ∈ allPieces x} × Bool))
    (hcross : ∀ s : P.Side, s.1 ∈ κ →
      ((P.partner s).1 ∈ κ ↔ G.pairing (s.1.1.1.1, face s) ≠ none)) :
    2 * {s : P.Side | s.1 ∈ κ ∧ ownsFace G s.1.1.1.1 (face s) = true}.ncard =
      {s : P.Side | s.1 ∈ κ}.ncard +
        {s : P.Side | s.1 ∈ κ ∧ G.pairing (s.1.1.1.1, face s) = none}.ncard := by
  set own := fun s : P.Side => ownsFace G s.1.1.1.1 (face s)
  set U := {s : P.Side | s.1 ∈ κ ∧ G.pairing (s.1.1.1.1, face s) = none}
  set T := {s : P.Side | s.1 ∈ κ ∧ G.pairing (s.1.1.1.1, face s) ≠ none}
  have hUown : ∀ s ∈ U, own s = true := fun s hs => by simp [own, ownsFace, hs.2]
  have hswap : ∀ s ∈ T, P.partner s ∈ T ∧ own (P.partner s) = !own s := by
    intro s hs
    have hpk := (hcross s hs.1).2 hs.2
    obtain ⟨⟨f, σ⟩, hf⟩ := Option.ne_none_iff_exists'.1 hs.2
    have hpf : (((P.partner s).1.1.1.1, (P.partner s).1.2), face (P.partner s)) =
        (mirrorDouble G).partner ((s.1.1.1.1, s.1.2), face s) :=
      hlift.partner_face s
    simp only [mirrorDouble, mirrorPair_of_some G hf, Prod.mk.injEq] at hpf
    have hp : G.pairing ((P.partner s).1.1.1.1, face (P.partner s)) =
        some ((s.1.1.1.1, face s), σ⁻¹) := by
      rw [hpf.1.1, hpf.2]
      exact G.pairing_symm _ _ _ hf
    refine ⟨⟨hpk, by simp [hp]⟩, ?_⟩
    have hne' : 4 * f.1.val + f.2.val ≠ 4 * (s.1.1.1.1).val + (face s).val := fun e =>
      G.pairing_ne _ _ _ hf
          (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
    simp only [own, ownsFace, hp, hf]
    rw [hpf.1.1, hpf.2, ← decide_not, decide_eq_decide]
    omega
  set T₁ := {s ∈ T | own s = true}
  set T₂ := {s ∈ T | own s = false}
  have h12 : P.partner '' T₁ = T₂ := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(hswap r hr.1).1, by rw [(hswap r hr.1).2, hr.2]; rfl⟩
    · intro hs
      exact ⟨P.partner s, ⟨(hswap s hs.1).1, by rw [(hswap s hs.1).2, hs.2]; rfl⟩,
        P.partner_partner s⟩
  have hc : T₂.ncard = T₁.ncard := by
    rw [← h12, ncard_image_of_injective _ (Function.Involutive.injective P.partner_partner)]
  have hS : {s : P.Side | s.1 ∈ κ} = U ∪ T₁ ∪ T₂ := by
    ext s
    simp only [U, T, T₁, T₂, mem_ofPred_eq, mem_union]
    cases own s <;> tauto
  have hO : {s : P.Side | s.1 ∈ κ ∧ own s = true} = U ∪ T₁ := by
    ext s
    simp only [U, T, T₁, mem_ofPred_eq, mem_union]
    exact ⟨fun h => by tauto, fun h => h.elim (fun h => ⟨h.1, hUown s h⟩)
      fun h => ⟨h.1.1, h.2⟩⟩
  have hd1 : Disjoint U T₁ := Set.disjoint_left.2 fun s hs hs' => hs'.1.2 hs.2
  have hd2 : Disjoint (U ∪ T₁) T₂ := Set.disjoint_left.2 fun s hs hs' => by
    rcases hs with hs | hs
    · exact hs'.1.2 hs.2
    · exact Bool.false_ne_true (hs'.2.symm.trans hs.2)
  rw [hS, hO, ncard_union_eq hd2, ncard_union_eq hd1, hc]
  ring

include h hd hU hL hLp hglue hemp hlift in
/-- The corners of the polygons of a class are their points on the chosen edges. -/
theorem image_cornerSet_eq {E : Finset (Edge n)} (hE : IsEdgeChoice G E) (p : Piece n) :
    Subtype.val '' cornerSet P {i | i.2 = false ∧ SameComponent G x p i.1.1} =
      doublePoint G '' edgePoints (x := x) D E
        {i | i.2 = false ∧ SameComponent G x p i.1.1} := by
  symm
  set M := mirrorDouble G
  set κ : Set ({q // q ∈ allPieces x} × Bool) := {i | i.2 = false ∧ SameComponent G x p i.1.1}
  have : ∀ i, NeZero (P.sides i) := fun i => ⟨by have := P.two_le i; omega⟩
  have hpiece := fun i => isPolygonPiece_lift hlift i
  have hmem : ∀ {q : Piece n} {y : stdSimplex ℝ (Fin 4)}, y ∈ D q → q ∈ allPieces x :=
    fun {q y} hy => by_contra fun hq => by rw [hemp q hq] at hy; exact hy
  have hpoint0 : ∀ s : P.Side, s.1 ∈ κ → (P.point s 0 : M.space) =
      Quot.mk M.Glued ⟨(s.1.1.1.1, false), φ s.1 (rim (P.sides s.1) (s.2 + (0 : ℝ)))⟩ := by
    intro s hs
    rw [PolygonPresentation.point, hlift.map_eq _ _ (rim_mem_closedBall _ _)]
    simp only [hs.1]
    rfl
  apply Subset.antisymm
  · rintro _ ⟨⟨i, e, y⟩, ⟨hi, he, ht, hy, hye⟩, rfl⟩
    replace ht : e.1 = i.1.1.1 := ht
    replace hye : y ∈ edgeOf e.2.1 e.2.2 := hye
    obtain ⟨a, d, hab, hac, hdb, hdc, had⟩ := (by decide : ∀ b c : Fin 4, b ≠ c →
      ∃ a d : Fin 4, a ≠ b ∧ a ≠ c ∧ d ≠ b ∧ d ≠ c ∧ a ≠ d) _ _ (hE.1 e he)
    obtain ⟨l, rfl⟩ := (hpiece i).exists_corner hy had (hye a hab hac) (hye d hdb hdc)
    refine ⟨P.point ⟨i, l⟩ 0, ⟨⟨i, l⟩, hi, rfl⟩, (hpoint0 ⟨i, l⟩ hi).trans ?_⟩
    simp only [doublePoint, ht]
    rfl
  · rintro _ ⟨_, ⟨⟨i, l⟩, hi, rfl⟩, rfl⟩
    set y := φ i (rim (P.sides i) ((l : ℕ) + (0 : ℝ)))
    rw [hpoint0 ⟨i, l⟩ hi]
    change Quot.mk M.Glued ⟨(i.1.1.1, false), y⟩ ∈ doublePoint G '' edgePoints D E κ
    have hy : y ∈ D i.1.1 := hlift.image_eq i ▸ mem_image_of_mem _ (rim_mem_closedBall _ _)
    obtain ⟨b, c, hbc, hab, hac, hdb, hdc⟩ := (by decide : ∀ a d : Fin 4, a ≠ d →
        ∃ b c : Fin 4, b ≠ c ∧ a ≠ b ∧ a ≠ c ∧ d ≠ b ∧ d ≠ c)
      (face ⟨i, l - 1⟩) (face ⟨i, l⟩) (by simpa using (hpiece i).face_ne (l - 1))
    have hye : y ∈ edgeOf b c := fun j hjb hjc => by
      refine ((hpiece i).start l j).2 ?_
      exact (by decide : ∀ a d b c j : Fin 4, a ≠ d → b ≠ c → a ≠ b → a ≠ c → d ≠ b → d ≠ c →
        j ≠ b → j ≠ c → j = a ∨ j = d) _ _ b c j (by simpa using (hpiece i).face_ne (l - 1))
          hbc hab hac hdb hdc hjb hjc
    obtain ⟨e, he, hse⟩ := hE.2.1 (i.1.1.1, b, c) hbc
    let o : OrientedEdge (Fin n × Bool) := ⟨((i.1.1.1, false), b, c), hbc⟩
    let o' : OrientedEdge (Fin n × Bool) := ⟨((e.1, false), e.2), hE.1 e he⟩
    set s : Ioo (0 : ℝ) 1 := ⟨(y : Fin 4 → ℝ) b, coord_mem_Ioo (hpiece i) hy hbc hye⟩
    have hys : Quot.mk M.Glued ⟨(i.1.1.1, false), y⟩ = M.classPoint (M.edgeClass o) s := by
      rw [classPoint_edgeClass]
      exact congrArg (fun v => Quot.mk M.Glued (⟨(i.1.1.1, false), v⟩ : Σ _, _))
        (eq_edgePoint_of_mem hbc hye)
    obtain ⟨s', hs'⟩ : ∃ s', M.classPoint (M.edgeClass o) s = M.classPoint (M.edgeClass o') s' :=
        by
      rcases hse with hse | hse
      · exact ⟨s, congrArg (fun C => M.classPoint C s)
          (Subtype.ext (endPair_eq_of_eqvGen hse false))⟩
      · have hC : M.edgeClass o = M.edgeClass o'.reverse :=
          Subtype.ext (endPair_eq_of_eqvGen hse false)
        refine ⟨opposite s, ?_⟩
        rw [← M.classPoint_reverse, hC]
        rfl
    rw [hys, hs', classPoint_edgeClass]
    set y' := edgePoint e.2.1 e.2.2 (s' : ℝ) s'.2.1.le s'.2.2.le
    have hfold : Quot.mk G.Glued ⟨i.1.1.1, y⟩ = Quot.mk G.Glued ⟨e.1, y'⟩ := by
      have := congrArg (foldMap G) (hys.trans hs')
      rwa [classPoint_edgeClass, foldMap_mk, foldMap_mk] at this
    obtain ⟨q, hqt, hqy⟩ := (hU e.1 y').1 (hfold ▸ (hU _ y).2 ⟨i.1.1, rfl, hy⟩)
    rw [← hqt] at hfold
    refine ⟨((⟨q, hmem hqy⟩, false), e, y'), ⟨⟨rfl, .trans _ _ _ hi.2
      (sameComponent_of_mk_eq h hd hU hL hLp hglue hy hqy hfold)⟩, he, hqt.symm, hqy,
        edgePoint_mem _ _ (s' : ℝ) s'.2.1.le s'.2.2.le⟩, rfl⟩

include hd hlift in
/-- The points on the chosen edges of polygons in the first copy are different in the double. -/
theorem injOn_doublePoint (hrev : (mirrorDouble G).HasNoReversedEdge) {E : Finset (Edge n)}
    (hE : IsEdgeChoice G E) {κ : Set ({q // q ∈ allPieces x} × Bool)}
    (hκ : ∀ i ∈ κ, i.2 = false) : InjOn (doublePoint G) (edgePoints D E κ) := by
  set M := mirrorDouble G
  have : ∀ i, NeZero (P.sides i) := fun i => ⟨by have := P.two_le i; omega⟩
  have hpiece := fun i => isPolygonPiece_lift hlift i
  rintro ⟨i, e, y⟩ ⟨hi, he, ht, hy, hye⟩ ⟨i', e', y'⟩ ⟨hi', he', ht', hy', hye'⟩ heq
  replace ht : e.1 = i.1.1.1 := ht
  replace ht' : e'.1 = i'.1.1.1 := ht'
  replace hy : y ∈ D i.1.1 := hy
  replace hy' : y' ∈ D i'.1.1 := hy'
  replace hye : y ∈ edgeOf e.2.1 e.2.2 := hye
  replace hye' : y' ∈ edgeOf e'.2.1 e'.2.2 := hye'
  let o : OrientedEdge (Fin n × Bool) := ⟨((e.1, false), e.2), hE.1 e he⟩
  let o' : OrientedEdge (Fin n × Bool) := ⟨((e'.1, false), e'.2), hE.1 e' he'⟩
  set s : Ioo (0 : ℝ) 1 := ⟨(y : Fin 4 → ℝ) e.2.1, coord_mem_Ioo (hpiece i) hy (hE.1 e he) hye⟩
  set s' : Ioo (0 : ℝ) 1 :=
    ⟨(y' : Fin 4 → ℝ) e'.2.1, coord_mem_Ioo (hpiece i') hy' (hE.1 e' he') hye'⟩
  have hpt' : M.classPoint (M.edgeClass o) s = M.classPoint (M.edgeClass o') s' := by
    rw [classPoint_edgeClass, classPoint_edgeClass]
    change Quot.mk M.Glued ⟨(e.1, false), edgePoint e.2.1 e.2.2 _ _ _⟩ =
      Quot.mk M.Glued ⟨(e'.1, false), edgePoint e'.2.1 e'.2.2 _ _ _⟩
    rw [← eq_edgePoint_of_mem (hE.1 e he) hye, ← eq_edgePoint_of_mem (hE.1 e' he') hye']
    exact heq
  have hadd : (M.edgeClass o', s') ∈ M.edgeAddresses (M.classPoint (M.edgeClass o) s) := by
    rw [hpt', edgeAddresses_classPoint]
    exact Or.inl rfl
  rw [edgeAddresses_classPoint] at hadd
  obtain rfl : e = e' := by
    refine hE.2.2 e he e' he' ?_
    rcases hadd with h1 | h1
    · exact Or.inl (eqvGen_of_endPair_eq (o := o.1) (o' := o'.1)
        (congrArg (fun q => (q.1 : M.EdgeClass).1) h1).symm)
    · have h2 : M.reverseClass (M.edgeClass o') = M.edgeClass o :=
        congrArg M.reverseClass (congrArg Prod.fst h1)
      exact Or.inr (eqvGen_of_endPair_eq (o := o.1) (o' := o'.reverse.1)
        (congrArg Subtype.val h2).symm)
  rcases hadd with h1 | h1
  · have hs : (y' : Fin 4 → ℝ) e.2.1 = (y : Fin 4 → ℝ) e.2.1 :=
      congrArg (fun q => ((Prod.snd q : Ioo (0 : ℝ) 1) : ℝ)) h1
    obtain rfl : y' = y := by
      rw [eq_edgePoint_of_mem (hE.1 e he) hye, eq_edgePoint_of_mem (hE.1 e he) hye']
      simp only [hs]
    obtain rfl : i = i' := by
      by_contra hne'
      refine Set.disjoint_left.1 (hd _ _ (ht.symm.trans ht') fun eq => hne' ?_) hy hy'
      exact Prod.ext (Subtype.ext eq) ((hκ _ hi).trans (hκ _ hi').symm)
    rfl
  · exact absurd (congrArg Subtype.val (congrArg Prod.fst h1))
      (hrev (e.1, false) e.2.1 e.2.2 (hE.1 e he))

open scoped Classical in
include h hd hU hL hLp hglue hD hemp hlift in
/-- The corners of the polygons of a class, counted by the crossings of the chosen edges. -/
theorem ncard_cornerSet_eq (hrev : (mirrorDouble G).HasNoReversedEdge) {E : Finset (Edge n)}
    (hE : IsEdgeChoice G E) (p : Piece n) :
    (cornerSet P {i | i.2 = false ∧ SameComponent G x p i.1.1}).ncard =
      ∑ i ∈ Finset.univ.filter (· ∈ ({i | i.2 = false ∧ SameComponent G x p i.1.1} :
          Set ({q // q ∈ allPieces x} × Bool))),
        ∑ e ∈ E.filter (fun e => e.1 = i.1.1.1), crossings i.1.1.2.1 e.2.1 e.2.2 := by
  set κ : Set ({q // q ∈ allPieces x} × Bool) := {i | i.2 = false ∧ SameComponent G x p i.1.1}
  set κf := Finset.univ.filter (· ∈ κ)
  set Z := edgePoints D E κ with hZ
  rw [← ncard_image_of_injective _ Subtype.val_injective,
    image_cornerSet_eq h hd hU hL hLp hglue hemp hlift hE p,
    (injOn_doublePoint hd hlift hrev hE fun i hi => hi.1).ncard_image]
  change Z.ncard = _
  have hfin : ∀ (i : {q // q ∈ allPieces x} × Bool) (e : Edge n), e.2.1 ≠ e.2.2 →
      (D i.1.1 ∩ edgeOf e.2.1 e.2.2).encard = crossings i.1.1.2.1 e.2.1 e.2.2 := fun i e he => by
    obtain ⟨a, hab, hac, hc⟩ := exists_crossings_eq i.1.1.2.1 e.2.1 e.2.2
    rw [encard_inter_edgeOf (hD _ i.1.2) hab hac he, hc]
  let W : ({q // q ∈ allPieces x} × Bool) → Edge n → Finset (stdSimplex ℝ (Fin 4)) := fun i e =>
    if he : e.2.1 ≠ e.2.2 then (finite_of_encard_eq_coe (hfin i e he)).toFinset else ∅
  have hW : ∀ i e, e.2.1 ≠ e.2.2 →
      (W i e).card = crossings i.1.1.2.1 e.2.1 e.2.2 := fun i e he => by
    simp only [W, dif_pos he]
    exact_mod_cast (finite_of_encard_eq_coe (hfin i e he)).encard_eq_coe_toFinset_card.symm.trans
      (hfin i e he)
  let Y := κf.biUnion fun i => (E.filter fun e => e.1 = i.1.1.1).biUnion fun e =>
    (W i e).image fun y => (i, e, y)
  have hY : Z = ↑Y := by
    ext ⟨i, e, y⟩
    simp only [hZ, edgePoints, Y, κf, W, mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, he, ht, hy⟩
      exact ⟨i, hi, e, ⟨he, ht⟩, y, by simpa [dif_pos (hE.1 e he)] using hy, rfl, rfl, rfl⟩
    · rintro ⟨i', hi, e', ⟨he, ht⟩, y', hy, rfl, rfl, rfl⟩
      exact ⟨hi, he, ht, by simpa [dif_pos (hE.1 e' he)] using hy⟩
  rw [hY, ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.card_image_of_injective _ fun a b hab => congrArg (fun z => z.2.2) hab,
        hW i e (hE.1 e (Finset.mem_filter.1 he).1)]
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun z ha hb => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨_, -, e⟩ := Finset.mem_image.1 hb
        exact hab (congrArg (fun z => z.2.1) e).symm
  · intro a _ b _ hab
    exact Finset.disjoint_left.2 fun z ha hb => by
      simp only [Finset.mem_biUnion, Finset.mem_image] at ha hb
      obtain ⟨_, -, _, -, rfl⟩ := ha
      obtain ⟨_, -, _, -, e⟩ := hb
      exact hab (congrArg (fun z => z.1) e).symm

end Lift

variable {S : Set G.space}
  (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
    (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
      {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
  {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)
  (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
  (hemp : ∀ p ∉ allPieces x, D p = ∅)


include h hd hU hL hLp hglue hD hemp in
/-- **The Euler characteristic of the union of a class of pieces.** -/
theorem eulerCharacteristic_pieceUnion (hrev : (mirrorDouble G).HasNoReversedEdge)
    {E : Finset (Edge n)} (hE : IsEdgeChoice G E) (p : Piece n) :
    eulerCharacteristic (pieceUnion G x D p) = componentEuler G x E p := by
  classical
  have := (mirrorDouble G).t2Space_space
  obtain ⟨P, φ, face, hlift⟩ := exists_classLift hd hU hD hemp
  let κ : Set ({q // q ∈ allPieces x} × Bool) := {i | i.2 = false ∧ SameComponent G x p i.1.1}
  let κf := Finset.univ.filter (· ∈ κ)
  have hcross : ∀ s : P.Side, s.1 ∈ κ →
      ((P.partner s).1 ∈ κ ↔ G.pairing (s.1.1.1.1, face s) ≠ none) :=
    fun s hs => partner_mem_class_iff h hd hU hL hLp hglue hlift p hs
  have hall := ncard_sides_eq_sum hD hlift κ fun _ _ => True
  have hfree := ncard_sides_eq_sum hD hlift κ fun t a => G.pairing (t, a) = none
  have hown := ncard_sides_eq_sum hD hlift κ fun t a => ownsFace G t a = true
  have howned := two_mul_ncard_owned hlift κ hcross
  have hV : (cornerSet P κ).ncard = ∑ i ∈ κf, ∑ e ∈ E.filter (fun e => e.1 = i.1.1.1),
      crossings i.1.1.2.1 e.2.1 e.2.2 := by
    convert ncard_cornerSet_eq h hd hU hL hLp hglue hD hemp hlift hrev hE p
  have hborder : {s : P.Side | s.1 ∈ κ ∧ (P.partner s).1 ∉ κ} =
      {s : P.Side | s.1 ∈ κ ∧ G.pairing (s.1.1.1.1, face s) = none} := by
    ext s
    exact and_congr_right fun hs => by rw [hcross s hs, not_not]
  have hχ : eulerCharacteristic (pieceUnion G x D p) = eulerCharacteristic (carrier P κ) :=
    (nonempty_homeomorph_carrier hlift p).elim eulerCharacteristic_eq_of_homeomorph
  have hκc : κ.ncard = κf.card := by rw [← ncard_coe_finset]; congr 1; ext; simp [κf]
  have h2 := two_mul_eulerCharacteristic_carrier (P := P) κ
  rw [hborder, hV, hκc] at h2
  have hsum : componentEuler G x E p = ∑ i ∈ κf, eulerWeight G E i.1.1.1 i.1.1.2.1 := by
    refine (Finset.sum_bij' (fun i _ => i.1.1)
      (fun q hq => (⟨q, (Finset.mem_filter.1 hq).1⟩, false)) ?_ ?_ ?_ ?_ ?_).symm
    · exact fun i hi => Finset.mem_filter.2 ⟨i.1.2, (Finset.mem_filter.1 hi).2.2⟩
    · exact fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.1 hq).2⟩
    · exact fun i hi => Prod.ext rfl (Finset.mem_filter.1 hi).2.1.symm
    · exact fun q _ => rfl
    · exact fun i _ => rfl
  have howncount : ({s : P.Side | s.1 ∈ κ ∧ ownsFace G s.1.1.1.1 (face s) = true}.ncard : ℤ) =
      ∑ i ∈ κf, ∑ a, if ownsFace G i.1.1.1 a then ∑ b, (arcNumber i.1.1.2.1 a b : ℤ) else 0 := by
    rw [hown]
    push_cast
    congr!
  rw [hsum, hχ]
  simp only [eulerWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rw [← howncount]
  have h3 : ((∑ i ∈ κf, ∑ e ∈ E.filter (fun e => e.1 = i.1.1.1),
      crossings i.1.1.2.1 e.2.1 e.2.2 : ℕ) : ℤ) =
      ∑ i ∈ κf, ∑ e ∈ E.filter (fun e => e.1 = i.1.1.1),
        (crossings i.1.1.2.1 e.2.1 e.2.2 : ℤ) := by push_cast; rfl
  omega

end NormalSurfaces
