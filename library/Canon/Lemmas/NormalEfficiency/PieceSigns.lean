/-
Orientability of a surface made of pieces, read in its coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.NormalSurfaces.Counting.OrientationTransport
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.NormalSurfaces.Surface.PieceCorners

/-!
# Orientable surfaces over oriented tetrahedra

A surface with coordinates in a gluing of tetrahedra is made of polygons.  A side of a polygon is a
numbered arc, and its partner is the arc with the same number across the face.  The direction in
which the two polygons are glued there is that of the sides of the two pieces, corrected by the sign
of the gluing.  So over tetrahedra that are oriented coherently, a surface without octagons is
orientable exactly when its pieces have sides that agree across the arcs.

## Main results

* `ComparisonTheorems.NormalEfficiency.nonempty_orientation_iff_exists_sides` and
  `ComparisonTheorems.NormalEfficiency.nonempty_orientation_iff_isCoorientable`
* `ComparisonTheorems.NormalEfficiency.nonempty_orientation_iff`: for normal surfaces in a triangulation.
-/

open Set Metric NormalSurface TetrahedralGluing Surface

namespace ComparisonTheorems.NormalEfficiency

open NormalSurfaces NormalSurfaces.OrbitCount

section Lift

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ} {ι : Type}
  {P : PolygonPresentation S ι} {piece : ι → τ × Fin 10 × ℕ}
  {D : ι → Set (stdSimplex ℝ (Fin 4))} {φ : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  {L : τ → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- The faces of the sides of a polygon. -/
abbrev facesOf (face : P.Side → Fin 4) (i : ι) (l : Fin (P.sides i)) : Fin 4 :=
  face ⟨i, l⟩

/-- The sign of the polygon of a piece of the type `k`, read at its first side. -/
def signOf (k : Fin 10) (face : P.Side → Fin 4) (i : ι) : Bool :=
  have : NeZero (P.sides i) := ⟨sides_ne_zero P i⟩
  sideSign k (facesOf face i) 0

/-- The lift of a polygon reads it as a piece. -/
theorem isPolygonPiece_of_lift {tet : ι → τ} (hlift : PresentationLift P tet D φ face) (i : ι)
    [NeZero (P.sides i)] : IsPolygonPiece (D i) (φ i) (facesOf face i) := by
  have hnext : ∀ l : Fin (P.sides i), P.next ⟨i, l⟩ = ⟨i, l + 1⟩ := fun l =>
    Sigma.ext rfl (heq_of_eq (Fin.ext (by
      simp only [PolygonPresentation.next, Fin.val_add, Fin.val_one', Nat.add_mod_mod])))
  exact
    { continuousOn := hlift.continuousOn i
      injOn := hlift.injOn i
      image_eq := hlift.image_eq i
      interior := hlift.interior i
      side := fun l => hlift.side ⟨i, l⟩
      corner := fun l a => by simp only [facesOf]; rw [← hnext l]; exact hlift.corner ⟨i, l⟩ a
      face_ne := fun l => by simp only [facesOf]; rw [← hnext l]; exact hlift.face_ne ⟨i, l⟩ }

variable (hlift : PresentationLift P (fun i => (piece i).1) D φ face)
  (hmem : ∀ i, (piece i).2.2 < x ((piece i).1, (piece i).2.1))
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ i a, D i ∩ faceSet a =
    ⋃ b, ⋃ n, ⋃ (_ : IsPieceArc x (piece i) a b n), L (piece i).1 a b n)
  (hx : ∀ p b, arcSum x p b = arcSum x (g.partner p) (g.vertexMap p b))
  (hglue : ∀ t a b n, ∀ w : stdSimplex ℝ (Fin 4), n < arcSum x (t, a) b → w ∈ L t a b n →
    relabelPoint (g.vertexMap (t, a))⁻¹ w ∈
      L (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b) n)

include hmem hL hLp in
/-- The numbered arcs of a piece are its trace. -/
theorem isTrace_arcs (i : ι) : IsTrace (piece i).2.1 (D i) fun a b =>
    ⋃ n, ⋃ (_ : IsPieceArc x (piece i) a b n), L (piece i).1 a b n where
  isCornerArc a b hab := by
    have hi : IsPieceArc x (piece i) a b
        (pieceLayer x (piece i).1 (piece i).2.1 (piece i).2.2 b) := ⟨hmem i, hab, rfl⟩
    convert (hL (piece i).1 a).isCornerArc b _ hi.lt_arcSum using 1
    refine subset_antisymm (iUnion_subset fun n => iUnion_subset fun hn => ?_)
      fun y hy => mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hi, hy⟩⟩
    exact hn.2.2 ▸ subset_rfl
  eq_empty a b hab := iUnion_eq_empty.2 fun _ => iUnion_eq_empty.2 fun hi => absurd hi.2.1 hab
  disjoint a b b' hne := by
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun j hj i hi => (hL _ a).disjoint b i hi.lt_arcSum b' j hj.lt_arcSum fun e =>
      hne (congrArg Prod.fst e)
  inter_faceSet a := hLp i a

include hlift hmem hL hLp hx hglue in
/-- **Glued sides.**  A side of a piece is one of its arcs, the partner is the arc with this number
across the face, and it is turned as the signs of the polygons and `flips` say. -/
theorem sides_spec (s : P.Side) [NeZero (P.sides s.1)] :
    ∃ n, IsPieceArc x (piece s.1) (face s) (sideCorner (facesOf face s.1) s.2) n ∧
      (piece (P.partner s).1).1 = (g.partner ((piece s.1).1, face s)).1 ∧
      IsPieceArc x (piece (P.partner s).1) (g.partner ((piece s.1).1, face s)).2
        (g.vertexMap ((piece s.1).1, face s) (sideCorner (facesOf face s.1) s.2)) n ∧
      flips (g.vertexMap ((piece s.1).1, face s)) (piece s.1).2.1 (piece (P.partner s).1).2.1
          (sideCorner (facesOf face s.1) s.2) =
        !(signOf (piece s.1).2.1 face s.1 ^^
          signOf (piece (P.partner s).1).2.1 face (P.partner s).1 ^^ P.flipped s) := by
  set r := P.partner s
  have : NeZero (P.sides r.1) := ⟨sides_ne_zero P r.1⟩
  have hpf := hlift.partner_face s
  have hpt := hlift.partner_point s
  have hσf := g.vertexMap_self ((piece s.1).1, face s)
  have hglue := hglue (piece s.1).1 (face s)
  have hx := hx ((piece s.1).1, face s)
  set σ := g.vertexMap ((piece s.1).1, face s)
  set f := g.partner ((piece s.1).1, face s)
  obtain ⟨hrt, hrf⟩ : (piece r.1).1 = f.1 ∧ facesOf face r.1 r.2 = f.2 := Prod.ext_iff.1 hpf
  have hAs := isTrace_arcs hmem hL hLp s.1
  have hAr := isTrace_arcs hmem hL hLp r.1
  have hPs := isPolygonPiece_of_lift hlift s.1
  have hPr := isPolygonPiece_of_lift hlift r.1
  obtain ⟨hds, -, hins⟩ := hAs.side_spec hPs (P.two_le _) s.2
  obtain ⟨hdr, -, hinr⟩ := hAr.side_spec hPr (P.two_le _) r.2
  set b := sideCorner (facesOf face s.1) s.2
  set b' := sideCorner (facesOf face r.1) r.2
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hins _ ht)
  obtain ⟨hpi, hi⟩ := mem_iUnion.1 hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hinr _ (turnParam_mem_Icc (b := P.flipped s).2 ht))
  obtain ⟨hpj, hj⟩ := mem_iUnion.1 hj
  rw [hpt _ ht] at hj
  obtain ⟨hbb, hji⟩ : b' = σ b ∧ j = i := by
    have hij := hglue _ _ _ hpi.lt_arcSum hi
    rw [hrt, hrf] at hj
    by_contra hne
    refine Set.disjoint_left.1 ((hL f.1 f.2).disjoint b' j ?_ (σ b) i ?_
      fun e => hne (Prod.mk.inj e)) hj hij
    · have := hpj.lt_arcSum
      rwa [hrt, hrf] at this
    · exact hpi.lt_arcSum.trans_eq (hx b)
  refine ⟨i, hpi, hrt, by rw [← hbb, ← hrf, ← hji]; exact hpj, ?_⟩
  have hcase : (P.flipped s = false →
        facesOf face r.1 (r.2 - 1) = σ (facesOf face s.1 (s.2 - 1))) ∧
      (P.flipped s = true →
        facesOf face r.1 (r.2 + 1) = σ (facesOf face s.1 (s.2 - 1))) := by
    have h0 := hpt 0 (left_mem_Icc.2 zero_le_one)
    have hz : (relabelPoint σ⁻¹ (φ s.1 (rim (P.sides s.1) (s.2 + (0 : ℝ)))) : Fin 4 → ℝ)
        (σ (facesOf face s.1 (s.2 - 1))) = 0 := by
      simpa using (hPs.start s.2 _).2 (Or.inl rfl)
    rw [← h0] at hz
    have hne : σ (facesOf face s.1 (s.2 - 1)) ≠ face r := by
      rw [show face r = f.2 from hrf, ← hσf]
      exact fun e => hds.2.1 (σ.injective e).symm
    constructor <;> intro hfl <;> simp only [hfl, turnParam, if_true, Bool.false_eq_true, if_false,
      sub_zero] at hz
    · exact (((hPr.start r.2 _).1 hz).resolve_right hne).symm
    · exact (((hPr.corner r.2 _).1 hz).resolve_left hne).symm
  have es := hAs.sideSign_eq hPs (P.two_le _) s.2
  have er := hAr.sideSign_eq hPr (P.two_le _) r.2
  simp only [signOf]
  rw [← es, ← er]
  simp only [sideSign, flips]
  set a := facesOf face s.1 s.2
  set p := facesOf face s.1 (s.2 - 1)
  set q := facesOf face s.1 (s.2 + 1)
  have hra : facesOf face r.1 r.2 = σ a := hrf.trans hσf.symm
  have hmap := cornerParity_map σ hds
  have hmap' := cornerParity_map σ
    (a := a) (b := b) (p := q) (q := p)
    ⟨hds.1, hds.2.2.1, hds.2.1, hds.2.2.2.2.1, hds.2.2.2.1, hds.2.2.2.2.2.symm⟩
  have hswap : cornerParity a b q p = !cornerParity a b p q :=
    (by decide : ∀ a b p q : Fin 4, p ≠ q → cornerParity a b q p = !cornerParity a b p q)
      a b p q hds.2.2.2.2.2
  have h4 : ∀ u v w, σ a ≠ σ b ∧ σ a ≠ σ u ∧ σ a ≠ σ v ∧ σ b ≠ σ u ∧ σ b ≠ σ v ∧ σ u ≠ σ v →
      (σ a ≠ σ b ∧ σ a ≠ σ u ∧ σ a ≠ w ∧ σ b ≠ σ u ∧ σ b ≠ w ∧ σ u ≠ w) → w = σ v :=
    fun u v w => (by decide : ∀ a b p q w : Fin 4, (a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) →
      (a ≠ b ∧ a ≠ p ∧ a ≠ w ∧ b ≠ p ∧ b ≠ w ∧ p ≠ w) → w = q) (σ a) (σ b) (σ u) (σ v) w
  obtain ⟨hab, hap, haq, hbp, hbq, hpq⟩ := hds
  have hds' : σ a ≠ σ b ∧ σ a ≠ σ p ∧ σ a ≠ σ q ∧ σ b ≠ σ p ∧ σ b ≠ σ q ∧ σ p ≠ σ q :=
    ⟨σ.injective.ne hab, σ.injective.ne hap, σ.injective.ne haq, σ.injective.ne hbp,
      σ.injective.ne hbq, σ.injective.ne hpq⟩
  rw [hra, show b' = σ b from hbb] at hdr
  rw [show sideCorner (facesOf face r.1) r.2 = σ b from hbb, hra,
    show sideCorner (facesOf face s.1) s.2 = b from rfl]
  rcases hfl : P.flipped s with _ | _
  · rw [hcase.1 hfl] at hdr ⊢
    rw [h4 p q _ hds' hdr, hmap]
    cases cornerParity a b p q <;> cases decide (Equiv.Perm.sign σ = 1) <;>
      cases offSide (piece s.1).2.1 b <;> cases offSide (piece r.1).2.1 (σ b) <;> rfl
  · rw [hcase.2 hfl] at hdr ⊢
    obtain ⟨h1, h2, h3, h4', h5, h6⟩ := hdr
    rw [h4 p q _ hds' ⟨h1, h3, h2, h5, h4', h6.symm⟩, hmap', hswap]
    cases cornerParity a b p q <;> cases decide (Equiv.Perm.sign σ = 1) <;>
      cases offSide (piece s.1).2.1 b <;> cases offSide (piece r.1).2.1 (σ b) <;> rfl

include hlift hmem hL hLp in
/-- Every arc of a piece in a face is one of the sides of its polygon. -/
theorem exists_side_of_arc (i : ι) [NeZero (P.sides i)] {a b : Fin 4} {n : ℕ}
    (hp : IsPieceArc x (piece i) a b n) :
    ∃ l : Fin (P.sides i), face ⟨i, l⟩ = a ∧ sideCorner (facesOf face i) l = b := by
  have hA := isTrace_arcs hmem hL hLp i
  have hP := isPolygonPiece_of_lift hlift i
  obtain ⟨w, hwL, hw0⟩ := ((hL (piece i).1 a).isCornerArc b n hp.lt_arcSum).exists_open_point
  have hwA : w ∈ ⋃ n, ⋃ (_ : IsPieceArc x (piece i) a b n), L (piece i).1 a b n :=
    mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hp, hwL⟩⟩
  obtain ⟨l, u, hl, hu, rfl⟩ :=
    hP.exists_side ((hLp i a).superset (mem_iUnion.2 ⟨b, hwA⟩)).1 hw0
  refine ⟨l, hl, ?_⟩
  by_contra hne
  have := (hA.side_spec hP (P.two_le _) l).2.2 u (Ioo_subset_Icc_self hu)
  rw [hl] at this
  exact Set.disjoint_left.1 (hA.disjoint a _ b hne) this hwA

end Lift

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

/-- At the arcs of a triangle or a square the marked side is the one from which the pieces are
numbered. -/
theorem layerReversal_eq_one_iff : ∀ {k : Fin 10} {a b : Fin 4}, k.val < 7 → arcNumber k a b = 1 →
    decide (layerReversal k b = 1) = offSide k b := by
  decide +kernel

/-- **Orientability is read in the coordinates.**  A surface without octagons is orientable exactly
when its pieces have sides that agree across the arcs, except that they are exchanged wherever the
gluing does not fit the orientations of the two tetrahedra. -/
theorem nonempty_orientation_iff_exists_sides [Finite τ] (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) :
    Nonempty (TopManifold.Orientation 2 S) ↔
      ∃ ν : τ × Fin 10 × ℕ → ZMod 2, ∀ p q : τ × Fin 10 × ℕ, ∀ a b i, a ≠ b →
        IsPieceArc x p a b i → q.1 = (g.partner (p.1, a)).1 →
          IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
            ν p + layerReversal p.2.1 b =
              ν q + layerReversal q.2.1 (g.vertexMap (p.1, a) b) +
                if Equiv.Perm.sign (g.vertexMap (p.1, a)) = 1 then 1 else 0 := by
  classical
  have := g.t2Space_space
  have hoct' : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1 := fun t => by
    rw [Finset.sum_eq_zero fun o _ => hoct t _ (by simp)]
    exact zero_le_one
  have hc := h.isCompatible g hoct'
  have hx := g.arcSum_eq_of_hasPieceCoordinates h
  have hnum : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        (⋃ p, D p) = g.tetrahedronPart t S ∧
        ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
          layoutUnion (fun b => arcSum x (t, a) b) L = g.tetrahedronPart t S ∩ faceSet a ∧
          ∀ p : Σ k : Fin 10, Fin (x (t, k)), D p ∩ faceSet a =
            ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := fun t => by
    obtain ⟨D, hD, hd, hpart⟩ := h t
    rw [hpart]
    exact exists_layered_numbering hc t (hoct' t) D hD hd
  choose D hD hd hU L hL hLU hLp using hnum
  let ι := {p : τ × Fin 10 × ℕ // p.2.2 < x (p.1, p.2.1)}
  let E (i : ι) : Set (stdSimplex ℝ (Fin 4)) := D i.1.1 ⟨i.1.2.1, i.1.2.2, i.2⟩
  have : Finite ι := Finite.of_injective
    (fun i : ι => (⟨i.1.1, i.1.2.1, i.1.2.2, i.2⟩ : Σ t : τ, Σ k : Fin 10, Fin (x (t, k))))
    (by
      rintro ⟨⟨t, k, j⟩, hi⟩ ⟨⟨t', k', j'⟩, hi'⟩ e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj (eq_of_heq e)
      obtain rfl : j = j' := congrArg Fin.val (eq_of_heq e)
      rfl)
  have := Fintype.ofFinite ι
  have hdisj : ∀ i j : ι, i ≠ j → i.1.1 = j.1.1 → Disjoint (E i) (E j) := by
    rintro ⟨⟨t, k, j⟩, hi⟩ ⟨⟨t', k', j'⟩, hi'⟩ hne e
    obtain rfl : t = t' := e
    refine hd t fun e' => hne ?_
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj e'
    obtain rfl : j = j' := congrArg Fin.val (eq_of_heq e')
    rfl
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := S) (fun i : ι => i.1.1)
    (fun i => i.1.2.1) E (fun i => hD i.1.1 ⟨i.1.2.1, i.1.2.2, i.2⟩) hdisj (fun t y => by
      rw [← hU t, mem_iUnion]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨(t, p.1, p.2), p.2.2⟩, rfl, hp⟩, fun ⟨⟨⟨t', k, j⟩, hi⟩, e, hp⟩ => by
        obtain rfl : t' = t := e
        exact ⟨_, hp⟩⟩)
  have hcar : carrier P univ = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, w, hw, hy⟩ := P.cover y
    exact ⟨i, mem_univ i, w, hw, hy⟩
  let f : carrier P univ ≃ₜ S := (Homeomorph.setCongr hcar).trans (Homeomorph.Set.univ S)
  rw [← nonempty_orientation_congr f,
    nonempty_orientation_carrier_iff (joinedCorners_univ hlift hdisj)]
  have hmem : ∀ i : ι, i.1.2.2 < x (i.1.1, i.1.2.1) := fun i => i.2
  have hLp' : ∀ (i : ι) a, E i ∩ faceSet a =
      ⋃ b, ⋃ n, ⋃ (_ : IsPieceArc x i.1 a b n), L i.1.1 a b n := fun i a => hLp i.1.1 a _
  have hglue : ∀ t a b n, ∀ w : stdSimplex ℝ (Fin 4), n < arcSum x (t, a) b → w ∈ L t a b n →
      relabelPoint (g.vertexMap (t, a))⁻¹ w ∈
        L (g.partner (t, a)).1 (g.partner (t, a)).2 (g.vertexMap (t, a) b) n :=
    fun t a b n w hn hw => h.mem_glued_layout (hL t a) (hLU t a) (hL _ _) (hLU _ _) hn hw
  have hspec := fun s : P.Side =>
    have : NeZero (P.sides s.1) := ⟨sides_ne_zero P s.1⟩
    sides_spec (piece := fun i : ι => i.1) hlift hmem hL hLp' hx hglue s
  have hadd : ∀ u v : ZMod 2, decide (u + v = 1) = (decide (u = 1) ^^ decide (v = 1)) := by decide
  have hlt : ∀ {p : τ × Fin 10 × ℕ} {a b n}, IsPieceArc x p a b n → p.2.1.val < 7 :=
    fun {p a b n} hp => by
      by_contra hk
      have := hp.1
      rw [hoct _ _ (not_lt.1 hk)] at this
      exact absurd this (Nat.not_lt_zero _)
  -- sides that agree across an arc, read from the marked sides
  have hagree : ∀ {p q : τ × Fin 10 × ℕ} {a b n} (v w : ZMod 2), IsPieceArc x p a b n →
      IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) n →
        (v + layerReversal p.2.1 b = w + layerReversal q.2.1 (g.vertexMap (p.1, a) b) +
            (if Equiv.Perm.sign (g.vertexMap (p.1, a)) = 1 then 1 else 0) ↔
          decide (w = 1) = (decide (v = 1) ^^ flips (g.vertexMap (p.1, a)) p.2.1 q.2.1 b)) :=
    fun {p q a b n} v w hp hq => by
      have hz : ∀ v w : ZMod 2, v = w ↔ decide (v = 1) = decide (w = 1) := by decide
      rw [hz, hadd, hadd, hadd, layerReversal_eq_one_iff (hlt hp) hp.2.1,
        layerReversal_eq_one_iff (hlt hq) hq.2.1, flips]
      by_cases hσ : Equiv.Perm.sign (g.vertexMap (p.1, a)) = 1 <;>
        simp only [hσ, if_true, if_false] <;> cases decide (v = 1) <;> cases decide (w = 1) <;>
          cases offSide p.2.1 b <;> cases offSide q.2.1 (g.vertexMap (p.1, a) b) <;> decide
  constructor
  · rintro ⟨ε, hε⟩
    let ν (p : τ × Fin 10 × ℕ) : ZMod 2 := if hp : p.2.2 < x (p.1, p.2.1) then
      if ε ⟨p, hp⟩ ^^ signOf p.2.1 face ⟨p, hp⟩ then 1 else 0 else 0
    have hν : ∀ i : ι, decide (ν i.1 = 1) = (ε i ^^ signOf i.1.2.1 face i) := fun i => by
      simp only [ν, dif_pos i.2]
      cases ε i ^^ signOf i.1.2.1 face i <;> rfl
    refine ⟨ν, fun p q a b n hab hp hqt hq => (hagree _ _ hp hq).2 ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : ι, i.1 = p := ⟨⟨p, hp.1⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j : ι, j.1 = q := ⟨⟨q, hq.1⟩, rfl⟩
    have : NeZero (P.sides i) := ⟨sides_ne_zero P i⟩
    obtain ⟨l, rfl, rfl⟩ := exists_side_of_arc (piece := fun i : ι => i.1) hlift hmem hL hLp' i hp
    obtain ⟨n', hp', hrt, hr, hflip⟩ := hspec ⟨i, l⟩
    obtain rfl : n' = n := hp'.2.2.symm.trans hp.2.2
    have hrj : (P.partner ⟨i, l⟩).1 = j := by
      obtain ⟨w, hw, -⟩ := ((hL _ _).isCornerArc _ n' hr.lt_arcSum).exists_open_point
      by_contra hne
      refine Set.disjoint_left.1 (hdisj _ _ hne (hrt.trans hqt.symm))
        ((hLp' _ _).superset (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨n', mem_iUnion.2 ⟨hr, hw⟩⟩⟩)).1
        ((hLp' _ _).superset (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨n', mem_iUnion.2 ⟨hq, ?_⟩⟩⟩)).1
      rwa [show j.1.1 = (P.partner ⟨i, l⟩).1.1.1 from hqt.trans hrt.symm]
    have h1 := hε ⟨i, l⟩ (mem_univ _) (mem_univ _)
    rw [hrj] at h1 hflip
    rw [hν, hν, h1]
    refine Eq.trans ?_ (congrArg (ε i ^^ signOf i.1.2.1 face i ^^ ·) hflip.symm)
    cases ε i <;> cases signOf i.1.2.1 face i <;> cases signOf j.1.2.1 face j <;>
      cases P.flipped ⟨i, l⟩ <;> rfl
  · rintro ⟨ν, hν⟩
    refine ⟨fun i => decide (ν i.1 = 1) ^^ signOf i.1.2.1 face i, fun s _ _ => ?_⟩
    obtain ⟨n, hp, hrt, hr, hflip⟩ := hspec s
    have h1 := (hagree _ _ hp hr).1 (hν _ _ _ _ n (ne_of_arcNumber hp.2.1) hp hrt hr)
    dsimp only
    rw [h1, hflip]
    cases decide (ν s.1.1 = 1) <;> cases signOf s.1.1.2.1 face s.1 <;>
      cases signOf (P.partner s).1.1.2.1 face (P.partner s).1 <;> cases P.flipped s <;> rfl

/-- Over tetrahedra that are oriented coherently, a surface without octagons is orientable exactly
when its pieces have sides that agree across the arcs. -/
theorem nonempty_orientation_iff_isCoorientable [Finite τ]
    (hodd : ∀ p, Equiv.Perm.sign (g.vertexMap p) = -1) (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) = 0) :
    Nonempty (TopManifold.Orientation 2 S) ↔ g.IsCoorientable x := by
  rw [nonempty_orientation_iff_exists_sides h hoct]
  simp only [hodd, show (-1 : ℤˣ) ≠ 1 by decide, if_false, add_zero]
  rfl

/-- **Triangles have sides that agree**: each has its corner on one side. -/
theorem isCoorientable_of_triangles (g : TetrahedralGluing τ)
    (hx : ∀ t k, 4 ≤ k.val → x (t, k) = 0) : g.IsCoorientable x := by
  have key : ∀ {p : τ × Fin 10 × ℕ} {a b n}, IsPieceArc x p a b n →
      layerReversal p.2.1 b = 0 := fun {p a b n} hp => by
    refine (by decide : ∀ k a b, k.val < 4 → arcNumber k a b = 1 → layerReversal k b = 0)
      _ a b (not_le.1 fun hk => ?_) hp.2.1
    have := hp.1
    rw [hx _ _ hk] at this
    exact absurd this (Nat.not_lt_zero _)
  exact ⟨0, fun p q a b n _ hp _ hq => by rw [key hp, key hq]; rfl⟩

section Triangulation

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- The gluings of an oriented triangulation are odd. -/
theorem sign_vertexMap (hT : T.IsOrientedIdeal) (hg : T.HasSamePairings g) (p : T.Tet × Fin 4) :
    Equiv.Perm.sign (g.vertexMap p) = -1 := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective p
  · rw [(hg f).2, hT.2]
  · rw [← (hg f).1, g.vertexMap_partner, (hg f).2, Equiv.Perm.sign_inv, hT.2]

/-- A normal surface has no octagons. -/
theorem pieceCoordinates_eq_zero (N : T.NormalSurface) (t : T.Tet) (k : Fin 10) (hk : 7 ≤ k.val) :
    N.pieceCoordinates (t, k) = 0 := by
  obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k := ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
  exact N.pieceCoordinates_octagon t o

/-- **A normal surface in an oriented triangulation is orientable** exactly when its discs have
sides that agree across the arcs. -/
theorem nonempty_orientation_iff (hT : T.IsOrientedIdeal) (hg : T.HasSamePairings g)
    (N : T.NormalSurface) {S : Set g.space} (h : g.HasPieceCoordinates S N.pieceCoordinates) :
    Nonempty (TopManifold.Orientation 2 S) ↔ g.IsCoorientable N.pieceCoordinates :=
  nonempty_orientation_iff_isCoorientable (sign_vertexMap hT hg) h (pieceCoordinates_eq_zero N)

/-- A vertex link has sides that agree across the arcs. -/
theorem isCoorientable_of_isVertexLink (g : TetrahedralGluing T.Tet) {N : T.NormalSurface}
    {c : T.Cusp} (hN : N.IsVertexLink c) : g.IsCoorientable N.pieceCoordinates := by
  refine isCoorientable_of_triangles g fun t k hk => ?_
  by_cases h7 : k.val < 7
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, (j.natAdd 4).castLE (by norm_num) = k :=
      ⟨⟨k.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
    exact (N.pieceCoordinates_quad t j).trans (hN.2 t j)
  · exact pieceCoordinates_eq_zero N t k (not_lt.1 h7)

end Triangulation

end ComparisonTheorems.NormalEfficiency
