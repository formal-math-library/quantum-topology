/-
An almost normal sphere with a tube, in coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Surface.LiftedPresentation
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.NormalSurfaces.Tube.Ends
import Canon.Lemmas.NormalSurfaces.Tube.Filled
import Canon.Lemmas.NormalSurfaces.Tube.Presentation

/-!
# A sphere with a tube

When a surface with a tube is a sphere, its filled surface has Euler characteristic four and each
of its pieces is joined to one of the two discs that fill the tube.

## Main results

* `NormalSurfaces.FilledSurface.sphere_dictionary`: these two facts.
-/

open Set Metric NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {T : TubeFamily g S}
  (F : FilledSurface T)

/-- The index of a piece. -/
abbrev PieceIndex (T : TubeFamily g S) : Type :=
  Σ t : τ, Σ k : Fin 10, Fin (T.num (t, k))

/-- The piece as a member of the coordinates. -/
def pieceCode (i : PieceIndex T) : τ × Fin 10 × ℕ :=
  (i.1, i.2.1, (i.2.2 : ℕ))

/-- A piece of a type is its polygon's trace on the boundary. -/
theorem PresentationLift.image_sphere {X : Set g.space} {ι : Type}
    {P : PolygonPresentation X ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
    {h : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
    (hP : PresentationLift P tet D h face) (i : ι) :
    h i '' sphere 0 1 = D i ∩ simplexBoundary := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hP.image_eq i ▸ mem_image_of_mem _ (sphere_subset_closedBall hz), ?_⟩
    have hn : P.sides i ≠ 0 := by have := P.two_le i; omega
    obtain ⟨t, ht, rfl⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 hz)
    let s : P.Side := ⟨i, ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩⟩
    have hclosed : IsClosed {u : ℝ | (h i (rim (P.sides i) ((⌊t⌋₊ : ℕ) + u)) : Fin 4 → ℝ)
        (face s) = 0} :=
      isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp
        ((hP.continuousOn i).comp_continuous ((continuous_rim _).comp (by fun_prop))
          fun _ => rim_mem_closedBall _ _))) continuous_const
    have := hclosed.closure_subset_iff.2 (fun u hu => (hP.side s u hu _).2 rfl)
      (show t - ⌊t⌋₊ ∈ closure (Ioo (0 : ℝ) 1) by
        rw [closure_Ioo zero_ne_one]
        exact ⟨by linarith [Nat.floor_le ht.1], by linarith [Nat.lt_floor_add_one t]⟩)
    simp only [mem_ofPred_eq, add_sub_cancel] at this
    exact ⟨_, this⟩
  · rintro y ⟨hy, a, ha⟩
    rw [← hP.image_eq i] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun hlt => hP.interior i z (mem_ball_zero_iff.2 hlt) a ha)), rfl⟩

/-- A point of a polygon on an edge is a corner. -/
theorem PresentationLift.exists_corner {X : Set g.space} {ι : Type}
    {P : PolygonPresentation X ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
    {h : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
    (hP : PresentationLift P tet D h face) {i : ι} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ D i ∩ simplexBoundary) {a b : Fin 4} (hab : a ≠ b) (hye : y ∈ edgeOf a b) :
    ∃ l : Fin (P.sides i), h i (rim (P.sides i) (l : ℕ)) = y := by
  rw [← hP.image_sphere] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hn : P.sides i ≠ 0 := by have := P.two_le i; omega
  obtain ⟨t, ht, rfl⟩ := exists_rim_eq hn (mem_sphere_zero_iff_norm.1 hz)
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩, ?_⟩
  rcases eq_or_lt_of_le (Nat.floor_le ht.1) with e | hlt
  · simp [e]
  exfalso
  obtain ⟨c, d, hcd, hca, hcb, hda, hdb⟩ :=
    (by decide : ∀ a b : Fin 4, a ≠ b → ∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) a b hab
  let s : P.Side := ⟨i, ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩⟩
  have key : ∀ e : Fin 4,
      (h i (rim (P.sides i) t) : Fin 4 → ℝ) e = 0 → e = face s := fun e he => by
    refine (hP.side s (t - ⌊t⌋₊) ⟨sub_pos.2 hlt, by linarith [Nat.lt_floor_add_one t]⟩ e).1 ?_
    simpa [s] using he
  exact hcd ((key c (hye c hca hcb)).trans (key d (hye d hda hdb)).symm)

variable [Fintype τ]

omit [Fintype τ] in
/-- Adjacent polygons are pieces that share an arc. -/
theorem FilledSurface.piecesAdjacent_of_adjacent {P : PolygonPresentation F.carrier (PieceIndex T)}
    {h : PieceIndex T → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
    (hP : PresentationLift P Sigma.fst (fun i => F.piece i.1 i.2) h face) {i j : PieceIndex T}
    (hadj : P.Adjacent i j) : g.PiecesAdjacent T.num (pieceCode i) (pieceCode j) := by
  obtain ⟨⟨⟨t, p⟩, l⟩, rfl, rfl⟩ := hadj
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let s : P.Side := ⟨⟨t, p⟩, l⟩
  set a := face s
  set w := h s.1 (rim (P.sides s.1) (s.2 + 1 / 2)) with hw
  have hwD : w ∈ F.piece t p :=
    (hP.image_eq s.1).subset (mem_image_of_mem _ (rim_mem_closedBall _ _))
  have hwa : w ∈ faceSet a := (hP.side s _ hhalf a).2 rfl
  have htet : (P.partner s).1.1 = (g.partner (t, a)).1 :=
    congrArg Prod.fst (hP.partner_face s)
  have hmate : relabelPoint (g.vertexMap (t, a))⁻¹ w ∈
      F.piece (P.partner s).1.1 (P.partner s).1.2 := by
    rw [← hP.partner_point s _ (Ioo_subset_Icc_self hhalf)]
    exact (hP.image_eq _).subset (mem_image_of_mem _ (rim_mem_closedBall _ _))
  change g.PiecesAdjacent T.num (pieceCode s.1) (pieceCode (P.partner s).1)
  generalize (P.partner s).1 = j at htet hmate ⊢
  obtain ⟨t', q⟩ := j
  dsimp only at htet hmate
  subst htet
  obtain ⟨L, hL, hLU, hLp⟩ := F.layered t a
  obtain ⟨L', hL', hLU', hLp'⟩ := F.layered (g.partner (t, a)).1 (g.partner (t, a)).2
  obtain ⟨b, hb⟩ := mem_iUnion.1 ((hLp p).subset ⟨hwD, hwa⟩)
  obtain ⟨i, hb⟩ := mem_iUnion.1 hb
  obtain ⟨hp, hwL⟩ := mem_iUnion.1 hb
  refine ⟨a, b, i, ne_of_arcNumber hp.2.1, hp, rfl, ?_⟩
  have hR := F.hasPieceCoordinates.mem_glued_layout hL hLU hL' hLU' hp.lt_arcSum hwL
  have hRa : relabelPoint (g.vertexMap (t, a))⁻¹ w ∈ faceSet (g.partner (t, a)).2 := by
    rw [← g.vertexMap_self (t, a)]
    simpa [faceSet] using (show (w : Fin 4 → ℝ) a = 0 from hwa)
  obtain ⟨b', hb'⟩ := mem_iUnion.1 ((hLp' q).subset ⟨hmate, hRa⟩)
  obtain ⟨i', hb'⟩ := mem_iUnion.1 hb'
  obtain ⟨hq, hwL'⟩ := mem_iUnion.1 hb'
  have hn := T.arcSum_eq (t, a) b
  have he : (b', i') = (g.vertexMap (t, a) b, i) := by
    by_contra hne
    exact Set.disjoint_left.1 (hL'.disjoint b' i' hq.lt_arcSum _ i
      (show i < arcSum T.num (g.partner (t, a)) (g.vertexMap (t, a) b) from
        hp.lt_arcSum.trans_eq hn) hne) hwL' hR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact hq

/-- The Euler characteristic of the coordinates is the Euler number of the polygons. -/
theorem FilledSurface.hasEulerCharacteristic (hrev : g.HasNoReversedEdge)
    (P : PolygonPresentation F.carrier (PieceIndex T)) :
    g.HasEulerCharacteristic T.num P.eulerNumber := by
  classical
  have hoct : ∀ t, ∑ o : Fin 3, T.num (t, o.natAdd 7) ≤ 1 := fun t => by
    rw [Finset.sum_eq_zero fun o _ => ?_]
    · exact zero_le_one
    · by_contra h
      exact absurd (T.no_octagon t _ h) (by simp)
  have := g.t2Space_space
  obtain ⟨P₀, hsides, hV, -⟩ := F.hasPieceCoordinates.exists_cell_presentation hoct
  have hcarrier : ∀ Q : PolygonPresentation F.carrier (PieceIndex T),
      NormalSurfaces.carrier Q univ = univ :=
    fun Q => eq_univ_of_forall fun x => by
      obtain ⟨i, z, hz, e⟩ := Q.cover x
      exact ⟨i, mem_univ i, z, hz, e⟩
  have hcount : ∀ Q : PolygonPresentation F.carrier (PieceIndex T),
      (cornerSet Q univ).ncard = Q.vertexSet.ncard ∧
      ({s : Q.Side | s.1 ∈ univ}.ncard = ∑ i, Q.sides i) ∧
      {s : Q.Side | s.1 ∈ univ ∧ (Q.partner s).1 ∉ univ}.ncard = 0 := fun Q => by
    refine ⟨congrArg ncard ?_, ?_, by simp⟩
    · ext x
      simp [cornerSet, PolygonPresentation.vertexSet]
    · simp [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h₁ := two_mul_eulerCharacteristic_carrier (P := P) (univ : Set (PieceIndex T))
  have h₀ := two_mul_eulerCharacteristic_carrier (P := P₀) (univ : Set (PieceIndex T))
  rw [(hcount P).1, (hcount P).2.1, (hcount P).2.2, hcarrier P] at h₁
  rw [(hcount P₀).1, (hcount P₀).2.1, (hcount P₀).2.2, hcarrier P₀, h₁] at h₀
  have hA : ∑ i : PieceIndex T, P₀.sides i = ∑ t, ∑ a, ∑ b, arcSum T.num (t, a) b := by
    rw [hsides, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [arcSum, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_mul, sum_arcNumber_eq_pieceSides]
    rw [mul_comm]
  have hcard : Fintype.card (PieceIndex T) = ∑ p, T.num p := by
    simp [Fintype.card_sigma, Fintype.sum_prod_type]
  have hw := F.hasPieceCoordinates.surfaceWeight_eq_coordinateWeight hrev hV
  obtain ⟨m, hm⟩ := g.two_dvd_sum_arcSum T.arcSum_eq
  have hm' : (∑ t, ∑ a, ∑ b, (arcSum T.num (t, a) b : ℤ)) = 2 * m := by exact_mod_cast hm
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, hA, hm, hw, hcard] at h₀
  push_cast at h₀
  rw [HasEulerCharacteristic, eulerTwice, hm', PolygonPresentation.eulerNumber, hcard]
  push_cast
  omega

/-- A closed arc onto the rim of a polygon, from the place of a corner on, follows the polygon
round from that corner, one way or the other. -/
private theorem exists_rim_follow {Y : Type*} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
    {h : ℂ → Y} (hc : ContinuousOn h (closedBall 0 1)) (hi : InjOn h (closedBall 0 1)) (l : Fin n)
    {a : ℝ → Y} (ha : ContinuousOn a (Icc 0 1)) (hai : InjOn a (Ico 0 1)) (ha1 : a 1 = a 0)
    (hl : h (rim n (l : ℕ)) = a 0) (himg : a '' Icc 0 1 = h '' sphere 0 1) :
    ∃ (e : Bool) (v : ℝ → ℝ), ContinuousOn v (Icc 0 1) ∧ v 0 = 0 ∧ v 1 = 1 ∧
      StrictMonoOn v (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a (v t) = h (rim n ((l : ℕ) + n * turnParam e t)) := by
  have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.1 l.pos
  have hn : (0 : ℝ) < n := by exact_mod_cast l.pos
  let b : ℝ → Y := fun t => h (rim n ((l : ℕ) + n * t))
  have hb : ContinuousOn b (Icc 0 1) := (hc.comp_continuous
    ((continuous_rim _).comp (by fun_prop)) fun _ => rim_mem_closedBall _ _).continuousOn
  have hbimg : b '' Icc 0 1 = h '' sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨t, -, rfl⟩
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_rim _ _))
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_rim_eq hn' (mem_sphere_zero_iff_norm.1 hz)
      have hl' : ((l : ℕ) : ℝ) < n := by exact_mod_cast l.2
      rcases le_or_gt ((l : ℕ) : ℝ) t with hle | hgt
      · refine ⟨(t - (l : ℕ)) / n, ⟨div_nonneg (sub_nonneg.2 hle) hn.le,
          (div_le_one hn).2 (by linarith [ht.2, (Nat.cast_nonneg (l : ℕ) : (0 : ℝ) ≤ _)])⟩, ?_⟩
        simp only [b, mul_div_cancel₀ _ hn.ne', add_sub_cancel]
      · refine ⟨(t - (l : ℕ) + n) / n, ⟨div_nonneg (by linarith [ht.1]) hn.le,
          (div_le_one hn).2 (by linarith)⟩, ?_⟩
        simp only [b, mul_div_cancel₀ _ hn.ne']
        rw [show ((l : ℕ) : ℝ) + (t - (l : ℕ) + n) = t + (1 : ℤ) * n by
          push_cast; ring, rim_add_int_mul hn']
  have hbi : InjOn b (Ico 0 1) := fun s hs t ht e => by
    obtain ⟨m, hm⟩ := (rim_eq_rim_iff hn').1
      (hi (rim_mem_closedBall _ _) (rim_mem_closedBall _ _) e)
    have hst : s = t + m := mul_left_cancel₀ hn.ne' (by linear_combination hm)
    obtain rfl : m = 0 := by
      have hlo : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
      have hhi : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
      norm_cast at hlo hhi
      omega
    simpa using hst
  exact exists_follow ha hb hai hbi ha1 (by
    simp only [b, mul_one, mul_zero, add_zero]
    rw [show ((l : ℕ) : ℝ) + n = (l : ℕ) + (1 : ℤ) * n by push_cast; ring, rim_add_int_mul hn'])
    (by simpa [b] using hl) (himg.trans hbimg.symm)

omit [Fintype τ] in
/-- A surface with a tube is made up of its tube and the pieces that are left. -/
private theorem FilledSurface.eq_union_tubeImage {X : Set g.space}
    {P : PolygonPresentation X (PieceIndex T)} {h : PieceIndex T → ℂ → stdSimplex ℝ (Fin 4)}
    {face : P.Side → Fin 4}
    (hP : PresentationLift P Sigma.fst (fun i => F.piece i.1 i.2) h face)
    (hT : IsTube (T.fst ∘ T.order) (T.snd ∘ T.order) T.radius) :
    S = (⋃ (k : PieceIndex T) (_ : k ≠ ⟨T.tet, F.fst⟩ ∧ k ≠ ⟨T.tet, F.snd⟩),
        (fun x => (P.map k x : g.space)) '' closedBall 0 1) ∪
      (fun z => Quot.mk g.Glued ⟨T.tet, T.chart (tubePoint (π := T.order) hT z)⟩) '' tubeStrip := by
  set i : PieceIndex T := ⟨T.tet, F.fst⟩
  set j : PieceIndex T := ⟨T.tet, F.snd⟩
  have hGA : ∀ z ∈ tubeStrip, T.chart (tubePoint (π := T.order) hT z) ∈
      T.chart '' tubedModel T.order T.fst T.snd T.radius := fun z hz =>
    mem_image_of_mem _ (image_tubeStrip T.isTubeData ▸ mem_image_of_mem _ hz)
  ext y
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep y
  constructor
  · intro hy
    have hyt : x ∈ g.tetrahedronPart t S := hy
    have hpoly : ∀ k : PieceIndex T, k ≠ i ∧ k ≠ j → k.1 = t → x ∈ F.piece k.1 k.2 →
        Quot.mk g.Glued ⟨t, x⟩ ∈ ⋃ (k) (_ : k ≠ i ∧ k ≠ j),
          (fun z => (P.map k z : g.space)) '' closedBall 0 1 := by
      rintro k hk rfl hx
      rw [← hP.image_eq k] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact mem_iUnion₂.2 ⟨k, hk, z, hz, hP.map_eq k z hz⟩
    by_cases ht : t = T.tet
    · subst ht
      rw [F.part_tet] at hyt
      rcases hyt with ⟨w, hw', rfl⟩ | hyt
      · rw [← image_tubeStrip T.isTubeData] at hw'
        obtain ⟨z, hz, rfl⟩ := hw'
        exact Or.inr ⟨z, hz, rfl⟩
      · obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hyt
        exact Or.inl (hpoly ⟨T.tet, p⟩ ⟨fun e => hp.1 (eq_of_heq (Sigma.mk.inj e).2),
          fun e => hp.2 (eq_of_heq (Sigma.mk.inj e).2)⟩ rfl hx)
    · rw [F.part_away t ht, F.part_eq] at hyt
      obtain ⟨p, hx⟩ := mem_iUnion.1 hyt
      exact Or.inl (hpoly ⟨t, p⟩ ⟨fun e => ht (congrArg Sigma.fst e),
        fun e => ht (congrArg Sigma.fst e)⟩ rfl hx)
  · rintro (hy | ⟨z, hz, e⟩)
    · obtain ⟨⟨t', p⟩, hk, z, hz, e⟩ := mem_iUnion₂.1 hy
      have hx : h ⟨t', p⟩ z ∈ F.piece t' p :=
        (hP.image_eq (⟨t', p⟩ : PieceIndex T)).subset (mem_image_of_mem _ hz)
      dsimp only at e
      rw [← e, hP.map_eq _ z hz]
      show h ⟨t', p⟩ z ∈ g.tetrahedronPart t' S
      by_cases ht : t' = T.tet
      · subst ht
        rw [F.part_tet]
        exact Or.inr (mem_iUnion₂.2 ⟨p, ⟨fun e => hk.1 (by rw [e]), fun e => hk.2 (by rw [e])⟩,
          hx⟩)
      · rw [F.part_away t' ht, F.part_eq]
        exact mem_iUnion.2 ⟨p, hx⟩
    · rw [← e]
      show T.chart (tubePoint (π := T.order) hT z) ∈ g.tetrahedronPart T.tet S
      rw [F.part_tet]
      exact Or.inl (hGA z hz)

/-- **A sphere with a tube: its filled surface has Euler characteristic four, and each piece of
it is joined to one of the two discs that fill the tube.** -/
theorem FilledSurface.sphere_dictionary (hrev : g.HasNoReversedEdge)
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    g.HasEulerCharacteristic T.num 4 ∧
      ∀ p : τ × Fin 10 × ℕ, p.2.2 < T.num (p.1, p.2.1) →
        Relation.ReflTransGen (g.PiecesAdjacent T.num) (T.tet, F.fst.1, (F.fst.2 : ℕ)) p ∨
          Relation.ReflTransGen (g.PiecesAdjacent T.num) (T.tet, F.snd.1, (F.snd.2 : ℕ)) p := by
  classical
  have := g.t2Space_space
  obtain ⟨P, h, face, hP, -⟩ := exists_presentationLift (g := g) (S := F.carrier)
    (ι := PieceIndex T) Sigma.fst (fun i => i.2.1) (fun i => F.piece i.1 i.2)
    (fun i => F.isPiece i.1 i.2)
    (fun ⟨t, p⟩ ⟨t', p'⟩ hne e => by
      obtain rfl : t = t' := e
      exact F.disjoint t fun e' => hne (congrArg (Sigma.mk t) e'))
    (fun t y => by
      rw [F.part_eq, mem_iUnion]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨t, p⟩, rfl, hp⟩, fun ⟨⟨t', p⟩, e, hp⟩ => by
        obtain rfl : t' = t := e
        exact ⟨p, hp⟩⟩)
  set hT := isTube_of_isTubeData T.isTubeData
  set i : PieceIndex T := ⟨T.tet, F.fst⟩
  set j : PieceIndex T := ⟨T.tet, F.snd⟩
  have hij : i ≠ j := fun e => F.fst_ne_snd (eq_of_heq (Sigma.mk.inj e).2)
  let loop : ℝ → ℝ → stdSimplex ℝ (Fin 4) := fun U s => T.chart (tubePoint (π := T.order) hT ⟨s, U⟩)
  -- one end of the tube against one filling disc
  have hend : ∀ (k : PieceIndex T) (U : ℝ), U = 0 ∨ U = 3 →
      loop U '' Icc 0 1 = F.piece k.1 k.2 ∩ simplexBoundary →
      ∃ (v : ℝ → ℝ) (l : Fin (P.sides k)) (e : Bool), ContinuousOn v (Icc 0 1) ∧ v 0 = 0 ∧
        v 1 = 1 ∧ StrictMonoOn v (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          loop U (v t) = h k (rim (P.sides k) ((l : ℕ) + P.sides k * turnParam e t)) := by
    intro k U hU himg
    have hUI : U ∈ Icc (0 : ℝ) 3 := by rcases hU with rfl | rfl <;> norm_num
    have hy : loop U 0 ∈ F.piece k.1 k.2 ∩ simplexBoundary :=
      himg ▸ mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)
    have hedge : loop U 0 ∈ edgeOf (T.order 0) (T.order 1) :=
      (T.facePreserving.mem_edgeOf_iff _ _ _).2 (tubePoint_seam_mem_edge T.isTubeData hU)
    obtain ⟨l, hl⟩ := hP.exists_corner hy (T.order.injective.ne (by decide)) hedge
    have hline : Continuous fun s : ℝ => (⟨s, U⟩ : ℂ) := by
      convert (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + U * Complex.I) using 2 with s
      simp [Complex.ext_iff]
    obtain ⟨e, v, hvc, hv0, hv1, hvm, hv⟩ := exists_rim_follow (hP.continuousOn k) (hP.injOn k) l
      (a := loop U)
      (T.chart.continuous.comp ((continuous_tubePoint (π := T.order) hT).comp hline)).continuousOn
      (T.chart.injective.comp_injOn (injOn_tubePoint_loop hT hUI))
      (congrArg T.chart (tubePoint_one (π := T.order) hT hUI)) hl
      (himg.trans (hP.image_sphere k).symm)
    exact ⟨v, l, e, hvc, hv0, hv1, hvm, hv⟩
  obtain ⟨v, li, ei, hvc, hv0, hv1, hvm, hv⟩ := hend i 0 (Or.inl rfl) (by
    rw [F.fst_trace, show loop 0 = T.chart ∘ fun s => tubePoint (π := T.order) hT ⟨s, 0⟩ from rfl,
      image_comp,
      image_tubeEnd_start T.isTubeData, image_inter T.chart.injective,
      T.facePreserving.image_simplexBoundary])
  obtain ⟨w, lj, ej, hwc, hw0, hw1, hwm, hw⟩ := hend j 3 (Or.inr rfl) (by
    rw [F.snd_trace, show loop 3 = T.chart ∘ fun s => tubePoint (π := T.order) hT ⟨s, 3⟩ from rfl,
      image_comp,
      image_tubeEnd_finish T.isTubeData, image_inter T.chart.injective,
      T.facePreserving.image_simplexBoundary])
  let G : ℂ → g.space := fun z => Quot.mk g.Glued ⟨T.tet, T.chart (tubePoint (π := T.order) hT z)⟩
  have hGA : ∀ z ∈ tubeStrip,
      T.chart (tubePoint (π := T.order) hT z) ∈
        T.chart '' tubedModel T.order T.fst T.snd T.radius :=
    fun z hz =>
    mem_image_of_mem _ (image_tubeStrip T.isTubeData ▸ mem_image_of_mem _ hz)
  obtain ⟨κ, _, Q, hQe, hQc⟩ := exists_presentation_tube (X := g.space) (U := F.carrier) (V := S) P
    hij (F := G)
    ((continuous_quot_mk (r := g.Glued)).comp ((continuous_sigmaMk (i := T.tet)).comp
      (T.chart.continuous.comp (continuous_tubePoint (π := T.order) hT)))).continuousOn
    hvc hv0 hv1 hvm hwc hw0 hw1 hwm (li := li) (lj := lj) (ei := ei) (ej := ej)
    (fun t ht => by
      rw [hP.map_eq i _ (rim_mem_closedBall _ _)]
      exact congrArg (fun y => Quot.mk g.Glued (⟨T.tet, y⟩ : Σ _ : τ, _)) (hv t ht))
    (fun t ht => by
      rw [hP.map_eq j _ (rim_mem_closedBall _ _)]
      exact congrArg (fun y => Quot.mk g.Glued (⟨T.tet, y⟩ : Σ _ : τ, _)) (hw t ht))
    (fun u hu => congrArg (fun y => Quot.mk g.Glued (⟨T.tet, T.chart y⟩ : Σ _ : τ, _))
      (tubePoint_one (π := T.order) hT hu))
    (fun z hz hint => by
      have hz0 : ∀ c, (T.chart (tubePoint (π := T.order) hT z) : Fin 4 → ℝ) c ≠ 0 := fun c hc => by
        rcases (tubePoint_mem_simplexBoundary_iff hT hz.2).1
          ⟨c, (T.facePreserving _ c).1 hc⟩ with e | e <;> linarith [hint.1, hint.2]
      refine ⟨fun z' hz' e => ?_, fun k hki hkj x hx e => ?_⟩
      · have e1 := eq_of_mk_eq_of_interior
          (p := ⟨T.tet, T.chart (tubePoint (π := T.order) hT z)⟩) hz0 e.symm
        have e2 : tubePoint (π := T.order) hT z = tubePoint (π := T.order) hT z' :=
          T.chart.injective (eq_of_heq (Sigma.mk.inj e1).2)
        have e3 : tubeCoords (T.fst ∘ T.order) (T.snd ∘ T.order) T.radius z'.re z'.im =
            tubeCoords (T.fst ∘ T.order) (T.snd ∘ T.order) T.radius z.re z.im := funext fun k => by
          rw [← tubePoint_apply (π := T.order) hT hz'.2, ← tubePoint_apply (π := T.order) hT hz.2,
            e2]
        obtain ⟨⟨m, hm⟩, him⟩ := hT.tubeCoords_inj hz'.2 hz.2 e3
        refine ⟨him, ?_⟩
        rcases lt_trichotomy m 0 with hm0 | rfl | hm0
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
          exact Or.inr ⟨Or.inr (by linarith [hz.1.2, hz'.1.1]),
            Or.inl (by linarith [hz.1.2, hz'.1.1])⟩
        · exact Or.inl (by simpa using hm)
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
          exact Or.inr ⟨Or.inl (by linarith [hz.1.1, hz'.1.2]),
            Or.inr (by linarith [hz.1.1, hz'.1.2])⟩
      · rw [hP.map_eq k x hx] at e
        have e1 := eq_of_mk_eq_of_interior
          (p := ⟨T.tet, T.chart (tubePoint (π := T.order) hT z)⟩) hz0 e.symm
        obtain ⟨t, p⟩ := k
        obtain ⟨rfl, e2⟩ := Sigma.mk.inj e1
        exact Set.disjoint_left.1 (F.disjoint_tube p (fun e => hki (by rw [e]))
          (fun e => hkj (by rw [e]))) (hGA z hz) (by
            rw [eq_of_heq e2]
            exact (hP.image_eq (⟨T.tet, p⟩ : PieceIndex T)).subset (mem_image_of_mem _ hx)))
    (F.eq_union_tubeImage hP hT)
  obtain ⟨hconn, heuler⟩ := Q.nonempty_homeomorph_sphere_iff.1 hS
  refine ⟨?_, fun p hp => ?_⟩
  · have := F.hasEulerCharacteristic hrev P
    rwa [show P.eulerNumber = 4 by omega] at this
  · obtain ⟨t, k, m⟩ := p
    have key : ∀ a b : PieceIndex T, Relation.ReflTransGen P.Adjacent a b →
        Relation.ReflTransGen (g.PiecesAdjacent T.num) (pieceCode a) (pieceCode b) := fun a b hab =>
      hab.lift pieceCode fun _ _ hadj => F.piecesAdjacent_of_adjacent hP hadj
    exact (hQc hconn ⟨t, k, ⟨m, hp⟩⟩).imp (key i _) (key j _)

end NormalSurfaces
