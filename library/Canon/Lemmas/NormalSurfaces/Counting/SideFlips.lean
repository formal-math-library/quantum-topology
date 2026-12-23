/-
The turns of glued sides and the changes of the signs of pieces.
-/
import Canon.Lemmas.NormalSurfaces.Counting.DoubleLift
import Canon.Lemmas.NormalSurfaces.Surface.PieceCorners

/-!
# Signs of polygons and signs of pieces

In the lifted presentation of the double a side of a piece is one numbered arc, and the side glued
to it is the arc shared with the next piece.  Corrected by the signs `NormalSurfaces.sideSign` of
the two polygons, such a gluing turns the side exactly when `OrbitCount.flips` is false.  So the
polygons of a class have signs that change across every side glued without a turn exactly when
the class is orientable in the sense of `OrbitCount.IsOrientableComponent`.

* `NormalSurfaces.exists_signs_iff_isOrientableComponent`: the equivalence.
-/

open Set Metric NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}
  {D : Piece n → Set (stdSimplex ℝ (Fin 4))}
  {L : Fin n → Fin 4 → Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- The numbered arcs of a piece are its trace. -/
theorem isTrace_numberedArcs (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
    (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
      ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
    {p : Piece n} (hp : p ∈ allPieces x) :
    IsTrace p.2.1 (D p) fun a b => ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i where
  isCornerArc a b hab := by
    have hi : IsPieceArc x p a b (pieceLayer x p.1 p.2.1 p.2.2 b) :=
      ⟨mem_allPieces.1 hp, hab, rfl⟩
    convert (hL p.1 a).isCornerArc b _ hi.lt_arcSum using 1
    refine subset_antisymm (iUnion_subset fun i => iUnion_subset fun hi' => ?_)
      fun y hy => mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hi, hy⟩⟩
    exact hi'.2.2 ▸ subset_rfl
  eq_empty a b hab := iUnion_eq_empty.2 fun _ => iUnion_eq_empty.2 fun hi => absurd hi.2.1 hab
  disjoint a b b' hne := by
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun j hj i hi => (hL p.1 a).disjoint b i hi.lt_arcSum b' j hj.lt_arcSum fun e =>
      hne (congrArg Prod.fst e)
  inter_faceSet a := hLp p a

variable {S : Set (mirrorDouble G).space}
  {P : PolygonPresentation S ({q // q ∈ allPieces x} × Bool)}
  {φ : ({q // q ∈ allPieces x} × Bool) → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  (hlift : PresentationLift P (fun i => (i.1.1.1, i.2)) (fun i => D i.1.1) φ face)
  (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
  (hL : ∀ t a, IsArcLayout a (fun b => arcSum x (t, a) b) (L t a))
  (hLp : ∀ (p : Piece n) a, D p ∩ faceSet a =
    ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x p a b i), L p.1 a b i)
  (hm : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b, arcSum x (t, a) b = arcSum x f (σ b))
  (hglue : ∀ t a f σ, G.pairing (t, a) = some (f, σ) → ∀ b i (y : stdSimplex ℝ (Fin 4)),
    i < arcSum x (t, a) b → y ∈ L t a b i → relabelPoint σ⁻¹ y ∈ L f.1 f.2 (σ b) i)

/-- The sign of a polygon, read at its first side. -/
def polygonSign (P : PolygonPresentation S ({q // q ∈ allPieces x} × Bool))
    (face : P.Side → Fin 4) (i : {q // q ∈ allPieces x} × Bool) : Bool :=
  have : NeZero (P.sides i) := ⟨by have := P.two_le i; omega⟩
  sideSign i.1.1.2.1 (polygonFace face i) 0

include hlift hL hLp hm hglue in
/-- **Glued sides.**  A side of a piece in a glued face is an arc, its partner is the arc shared
with the next piece, and it is turned as the signs of the polygons and `flips` say. -/
theorem sideFlips_spec (s : P.Side) {f : Fin n × Fin 4} {σ : Equiv.Perm (Fin 4)}
    [NeZero (P.sides s.1)] (hf : G.pairing (s.1.1.1.1, face s) = some (f, σ)) :
    (P.partner s).1.2 = s.1.2 ∧
      ∃ i, SharesArc G x s.1.1.1 (P.partner s).1.1.1 (face s)
          (sideCorner (polygonFace face s.1) s.2) i ∧
        flips σ s.1.1.1.2.1 (P.partner s).1.1.1.2.1 (sideCorner (polygonFace face s.1) s.2) =
          !(polygonSign P face s.1 ^^ polygonSign P face (P.partner s).1 ^^ P.flipped s) := by
  set r := P.partner s
  have : NeZero (P.sides r.1) := ⟨by have := P.two_le r.1; omega⟩
  have hpf := hlift.partner_face s
  have hpp : ((mirrorDouble G).partner ((s.1.1.1.1, s.1.2), face s)) = ((f.1, s.1.2), f.2) := by
    simp [mirrorDouble, mirrorPair_of_some G hf]
  have hv : (mirrorDouble G).vertexMap ((s.1.1.1.1, s.1.2), face s) = σ := by
    simp [mirrorDouble, mirrorPair_of_some G hf]
  simp only [hpp, Prod.mk.injEq] at hpf
  obtain ⟨⟨hrt, hr2⟩, hrf⟩ := hpf
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      φ r.1 (rim (P.sides r.1) (r.2 + turnParam (P.flipped s) t)) =
        relabelPoint σ⁻¹ (φ s.1 (rim (P.sides s.1) (s.2 + t))) := fun t ht => by
    rw [← hv]; exact hlift.partner_point s t ht
  have hAs := isTrace_numberedArcs hL hLp s.1.1.2
  have hAr := isTrace_numberedArcs hL hLp r.1.1.2
  have hPs := isPolygonPiece_lift hlift s.1
  have hPr := isPolygonPiece_lift hlift r.1
  obtain ⟨hds, -, hins⟩ := hAs.side_spec hPs (P.two_le _) s.2
  obtain ⟨hdr, -, hinr⟩ := hAr.side_spec hPr (P.two_le _) r.2
  set b := sideCorner (polygonFace face s.1) s.2
  set b' := sideCorner (polygonFace face r.1) r.2
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hins _ ht)
  obtain ⟨hpi, hi⟩ := mem_iUnion.1 hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hinr _ (turnParam_mem_Icc (b := P.flipped s).2 ht))
  obtain ⟨hpj, hj⟩ := mem_iUnion.1 hj
  rw [hpt _ ht] at hj
  have hσf : σ (face s) = f.2 := G.pairing_opposite _ _ _ hf
  obtain ⟨hbb, hji⟩ : b' = σ b ∧ j = i := by
    have hij := hglue _ _ _ _ hf _ _ _ hpi.lt_arcSum hi
    rw [show r.1.1.1.1 = f.1 from hrt, show polygonFace face r.1 r.2 = f.2 from hrf] at hj
    by_contra hne
    refine Set.disjoint_left.1 ((hL f.1 f.2).disjoint b' j ?_ (σ b) i ?_
      fun e => hne (Prod.mk.inj e)) hj hij
    · have := hpj.lt_arcSum
      rwa [show r.1.1.1.1 = f.1 from hrt, show polygonFace face r.1 r.2 = f.2 from hrf] at this
    · exact hpi.lt_arcSum.trans_eq (hm _ _ _ _ hf b)
  have hs : SharesArc G x s.1.1.1 r.1.1.1 (face s) b i :=
    ⟨f, σ, hf, hds.1.symm, hpi, hrt, by rw [← hbb, ← hrf, ← hji]; exact hpj⟩
  refine ⟨hr2, i, hs, ?_⟩
  have hcase : (P.flipped s = false →
        polygonFace face r.1 (r.2 - 1) = σ (polygonFace face s.1 (s.2 - 1))) ∧
      (P.flipped s = true →
        polygonFace face r.1 (r.2 + 1) = σ (polygonFace face s.1 (s.2 - 1))) := by
    have h0 := hpt 0 (left_mem_Icc.2 zero_le_one)
    have hz : (relabelPoint σ⁻¹ (φ s.1 (rim (P.sides s.1) (s.2 + (0 : ℝ)))) : Fin 4 → ℝ)
        (σ (polygonFace face s.1 (s.2 - 1))) = 0 := by
      simpa using (hPs.start s.2 _).2 (Or.inl rfl)
    rw [← h0] at hz
    have hne : σ (polygonFace face s.1 (s.2 - 1)) ≠ face r := by
      rw [hrf, ← hσf]
      exact fun e => hds.2.1 (σ.injective e).symm
    constructor <;> intro hfl <;> simp only [hfl, turnParam, if_true, Bool.false_eq_true, if_false,
      sub_zero] at hz
    · exact (((hPr.start r.2 _).1 hz).resolve_right hne).symm
    · exact (((hPr.corner r.2 _).1 hz).resolve_left hne).symm
  have es := hAs.sideSign_eq hPs (P.two_le _) s.2
  have er := hAr.sideSign_eq hPr (P.two_le _) r.2
  simp only [polygonSign]
  rw [← es, ← er]
  simp only [sideSign, flips]
  set a := polygonFace face s.1 s.2
  set p := polygonFace face s.1 (s.2 - 1)
  set q := polygonFace face s.1 (s.2 + 1)
  have hra : polygonFace face r.1 r.2 = σ a := hrf.trans hσf.symm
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
  rw [show sideCorner (polygonFace face r.1) r.2 = σ b from hbb, hra,
    show sideCorner (polygonFace face s.1) s.2 = b from rfl]
  rcases hfl : P.flipped s with _ | _
  · rw [hcase.1 hfl] at hdr ⊢
    rw [h4 p q _ hds' hdr, hmap]
    cases cornerParity a b p q <;> cases decide (Equiv.Perm.sign σ = 1) <;>
      cases offSide s.1.1.1.2.1 b <;> cases offSide r.1.1.1.2.1 (σ b) <;> rfl
  · rw [hcase.2 hfl] at hdr ⊢
    obtain ⟨h1, h2, h3, h4', h5, h6⟩ := hdr
    rw [h4 p q _ hds' ⟨h1, h3, h2, h5, h4', h6.symm⟩, hmap', hswap]
    cases cornerParity a b p q <;> cases decide (Equiv.Perm.sign σ = 1) <;>
      cases offSide s.1.1.1.2.1 b <;> cases offSide r.1.1.1.2.1 (σ b) <;> rfl

include hlift hL hLp in
/-- Every arc of a piece in a face is one of the sides of its polygon. -/
theorem exists_side_of_isPieceArc (i : {q // q ∈ allPieces x} × Bool) [NeZero (P.sides i)]
    {a b : Fin 4} {j : ℕ} (hp : IsPieceArc x i.1.1 a b j) :
    ∃ l : Fin (P.sides i), face ⟨i, l⟩ = a ∧ sideCorner (polygonFace face i) l = b := by
  have hA := isTrace_numberedArcs hL hLp i.1.2
  have hP := isPolygonPiece_lift hlift i
  obtain ⟨w, hwL, hw0⟩ := ((hL i.1.1.1 a).isCornerArc b j hp.lt_arcSum).exists_open_point
  have hwA : w ∈ ⋃ j, ⋃ (_ : IsPieceArc x i.1.1 a b j), L i.1.1.1 a b j :=
    mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hp, hwL⟩⟩
  obtain ⟨l, u, hl, hu, rfl⟩ :=
    hP.exists_side ((hLp i.1.1 a).superset (mem_iUnion.2 ⟨b, hwA⟩)).1 hw0
  refine ⟨l, hl, ?_⟩
  by_contra hne
  have := (hA.side_spec hP (P.two_le _) l).2.2 u (Ioo_subset_Icc_self hu)
  rw [hl] at this
  exact Set.disjoint_left.1 (hA.disjoint a _ b hne) this hwA

include hlift hd hL hLp hm hglue in
/-- **Signs of the polygons of a class and signs of its pieces.** -/
theorem exists_signs_iff_isOrientableComponent (p : Piece n) :
    (∃ η : {q // q ∈ allPieces x} × Bool → Bool, ∀ s : P.Side,
      (s.1.2 = false ∧ SameComponent G x p s.1.1.1) →
      ((P.partner s).1.2 = false ∧ SameComponent G x p (P.partner s).1.1.1) →
        η (P.partner s).1 = (η s.1 ^^ !P.flipped s)) ↔
      IsOrientableComponent G x p := by
  constructor
  · rintro ⟨η, hη⟩
    let ε : Piece n → Bool := fun q =>
      if hq : q ∈ allPieces x then η (⟨q, hq⟩, false) ^^ polygonSign P face (⟨q, hq⟩, false)
      else false
    refine ⟨ε, fun q r a b j hpq hs f σ hf => ?_⟩
    obtain ⟨f', σ', hf', hba, hpa, hrt, hqa⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hf'.symm.trans hf))
    set i : {q // q ∈ allPieces x} × Bool := (⟨q, mem_allPieces.2 hpa.1⟩, false) with hi
    have : NeZero (P.sides i) := ⟨by have := P.two_le i; omega⟩
    obtain ⟨l, hla, hlb⟩ := exists_side_of_isPieceArc hlift hL hLp i hpa
    have hfs : G.pairing ((⟨i, l⟩ : P.Side).1.1.1.1, face ⟨i, l⟩) = some (f', σ') := by
      rw [hla]; exact hf
    obtain ⟨hcopy, j', hs', hflip⟩ := sideFlips_spec hlift hL hLp hm hglue ⟨i, l⟩ hfs
    simp only [hla, hlb] at hs' hflip
    obtain ⟨g, τ, hg, -, hpa', hrt', hra⟩ := hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hg.symm.trans hf))
    obtain rfl : j' = j := hpa'.2.2.symm.trans hpa.2.2
    have hr : (P.partner ⟨i, l⟩).1.1.1 = r := by
      obtain ⟨w, hw, -⟩ := ((hL g.1 g.2).isCornerArc (τ b) j' (by
        have := hqa.lt_arcSum; rwa [hrt] at this)).exists_open_point
      by_contra hne
      have hmem : ∀ q' : Piece n, q'.1 = g.1 → IsPieceArc x q' g.2 (τ b) j' → w ∈ D q' :=
        fun q' hq ha' => ((hLp q' g.2).superset
          (mem_iUnion.2 ⟨τ b, mem_iUnion.2 ⟨j', mem_iUnion.2 ⟨ha', hq.symm ▸ hw⟩⟩⟩)).1
      exact Set.disjoint_left.1 (hd _ _ (hrt'.trans hrt.symm) hne) (hmem _ hrt' hra)
        (hmem _ hrt hqa)
    have hpr : SameComponent G x p r :=
      .trans _ _ _ hpq (.rel _ _ ⟨a, b, j', g, τ, hf, hba, hpa, hrt, hqa⟩)
    have h := hη ⟨i, l⟩ ⟨rfl, hpq⟩ ⟨hcopy, by rw [hr]; exact hpr⟩
    have he : (P.partner ⟨i, l⟩).1 = (⟨r, mem_allPieces.2 hqa.1⟩, false) :=
      Prod.ext (Subtype.ext hr) hcopy
    simp only [hr] at hflip
    rw [he] at h hflip
    simp only [ε, dif_pos (mem_allPieces.2 hqa.1), dif_pos (mem_allPieces.2 hpa.1)]
    rw [h, hflip]
    cases η i <;> cases polygonSign P face i <;> cases P.flipped ⟨i, l⟩ <;>
      cases polygonSign P face (⟨r, mem_allPieces.2 hqa.1⟩, false) <;> rfl
  · rintro ⟨ε, hε⟩
    refine ⟨fun i => ε i.1.1 ^^ polygonSign P face i, fun s hs ht => ?_⟩
    have : NeZero (P.sides s.1) := ⟨by have := P.two_le s.1; omega⟩
    have hpf : _ = (mirrorDouble G).partner _ := hlift.partner_face s
    rcases hf : G.pairing (s.1.1.1.1, face s) with _ | ⟨f, σ⟩
    · simp only [mirrorDouble, mirrorPair_of_none G hf, Prod.mk.injEq] at hpf
      have h2 := hpf.1.2
      rw [hs.1, ht.1] at h2
      simp at h2
    · obtain ⟨-, j, hs', hflip⟩ := sideFlips_spec hlift hL hLp hm hglue s hf
      simp only
      rw [hε _ _ _ _ _ hs.2 hs' f σ hf, hflip]
      cases ε s.1.1.1 <;> cases polygonSign P face s.1 <;> cases P.flipped s <;>
        cases polygonSign P face (P.partner s).1 <;> rfl

end NormalSurfaces
