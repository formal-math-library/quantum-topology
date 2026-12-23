/-
The discs of an almost normal surface with a tube.
-/
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurfaces.Tube.Piece
import Canon.Lemmas.NormalSurfaces.Tube.Separation
import Canon.Lemmas.NormalSurfaces.Tube.Traces

/-!
# The normal coordinates of a surface with a tube

An almost normal surface with a tube between discs of different types has the same trace on the
boundary of each tetrahedron as a family of normal discs: its own and the two flat discs of the
tube.  These two are of different types, and on the edge of the tube no other point of the surface lies between them.  The numbers
of the discs of each type are compatible and solve the matching equations.

## Main results

* `NormalSurfaces.exists_tubeFamily`: the family of discs.
* `NormalSurfaces.TubeFamily.isCompatible`, `NormalSurfaces.TubeFamily.arcSum_eq`: its numbers
  are compatible and solve the equations.
* `NormalSurfaces.TubeFamily.not_between`: the two special discs are neighbours on the edge.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The discs of a surface with a tube, counted by type, the two discs of the tube included. -/
structure TubeFamily (S : Set g.space) where
  /-- The tetrahedron of the tube. -/
  tet : τ
  /-- The map onto the tube from its model. -/
  chart : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)
  /-- The ordering of the vertices: the tube runs along the edge of the first two. -/
  order : Equiv.Perm (Fin 4)
  /-- The affine function of the first flat disc. -/
  fst : Fin 4 → ℝ
  /-- The affine function of the second flat disc. -/
  snd : Fin 4 → ℝ
  /-- The radius of the tube. -/
  radius : ℝ
  /-- The numbers of discs of each type. -/
  num : τ × Fin 10 → ℕ
  /-- The discs. -/
  disc : ∀ t, (Σ k : Fin 10, Fin (num (t, k))) → Set (stdSimplex ℝ (Fin 4))
  /-- The number of the first disc of the tube. -/
  fstPiece : Σ k : Fin 10, Fin (num (tet, k))
  /-- The number of the second disc of the tube. -/
  sndPiece : Σ k : Fin 10, Fin (num (tet, k))
  /-- The chart keeps the faces. -/
  facePreserving : IsFacePreserving chart
  /-- The data are those of a tube. -/
  isTubeData : IsTubeData order fst snd radius
  /-- All the discs are triangles and squares. -/
  no_octagon : ∀ t k, num (t, k) ≠ 0 → k.val < 7
  /-- The two discs of the tube are of different types. -/
  kind_ne : fstPiece.1 ≠ sndPiece.1
  /-- Each disc is of its type. -/
  isPiece : ∀ t p, IsPieceOfType p.1 (disc t p)
  /-- The first disc of the tube. -/
  disc_fst : disc tet fstPiece = chart '' {x | affineValue fst x = 0}
  /-- The second disc of the tube. -/
  disc_snd : disc tet sndPiece = chart '' {x | affineValue snd x = 0}
  /-- The traces of different discs do not meet. -/
  disjoint_traces : ∀ t, Pairwise fun p q =>
    Disjoint (disc t p ∩ simplexBoundary) (disc t q ∩ simplexBoundary)
  /-- Away from the tube different discs do not meet. -/
  disjoint_away : ∀ t, t ≠ tet → Pairwise fun p q => Disjoint (disc t p) (disc t q)
  /-- In the tetrahedron of the tube different discs do not meet, if neither is a disc of it. -/
  disjoint_others : ∀ p q, p ≠ q → p ≠ fstPiece → p ≠ sndPiece → q ≠ fstPiece → q ≠ sndPiece →
    Disjoint (disc tet p) (disc tet q)
  /-- Other discs miss the tube. -/
  disjoint_tube : ∀ p, p ≠ fstPiece → p ≠ sndPiece →
    Disjoint (chart '' tubedModel order fst snd radius) (disc tet p)
  /-- Away from the tube the surface consists of the discs. -/
  part_eq : ∀ t, t ≠ tet → g.tetrahedronPart t S = ⋃ p, disc t p
  /-- In its tetrahedron the surface consists of the tube and the other discs. -/
  part_tet : g.tetrahedronPart tet S = chart '' tubedModel order fst snd radius ∪
    ⋃ (p) (_ : p ≠ fstPiece ∧ p ≠ sndPiece), disc tet p

variable {g} {S : Set g.space}

/-- Pieces along flat discs whose coefficients differ in a sign have different types. -/
theorem kind_ne_of_tube {π : Equiv.Perm (Fin 4)} {c d : Fin 4 → ℝ}
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ)
    (hcd : ∀ i, c i ≠ 0 ∧ d i ≠ 0) (h0 : c (π 0) < 0 ∧ d (π 0) < 0)
    (hne : ∃ i, ¬(0 < c i ↔ 0 < d i)) {k l : Fin 10}
    (hk : IsPieceOfType k (φ '' {x | affineValue c x = 0}))
    (hl : IsPieceOfType l (φ '' {x | affineValue d x = 0})) : k ≠ l := by
  obtain ⟨i, hi⟩ := hne
  rintro rfl
  have h0i : π 0 ≠ i := fun e =>
    hi (e ▸ ⟨fun h => absurd h h0.1.le.not_gt, fun h => absurd h h0.2.le.not_gt⟩)
  obtain ⟨a, ha0, hai⟩ := (by decide : ∀ b i : Fin 4, ∃ a, a ≠ b ∧ a ≠ i) (π 0) i
  have key : ∀ (v : Fin 4 → ℝ), (∀ j, v j ≠ 0) → v (π 0) < 0 →
      IsPieceOfType k (φ '' {x | affineValue v x = 0}) →
        (0 < v i ↔ arcNumber k a (π 0) + arcNumber k a i ≠ 0) := fun v hv hv0 hkv => by
    have h := encard_inter_edgeOf hkv ha0 hai h0i
    rw [hφ.image_inter_edgeOf] at h
    have hiff : v (π 0) * v i < 0 ↔ 0 < v i :=
      ⟨fun h => by nlinarith, mul_neg_of_neg_of_pos hv0⟩
    rw [← hiff, ← zero_inter_edgeOf_nonempty_iff hv h0i, ← image_nonempty (f := φ),
      ← encard_ne_zero, h]
    norm_cast
  exact hi ((key c (fun j => (hcd j).1) h0.1 hk).trans (key d (fun j => (hcd j).2) h0.2 hl).symm)

omit g in
/-- Finitely many discs in each tetrahedron are counted by type. -/
theorem exists_discs_by_type (G : τ → Finset (Set (stdSimplex ℝ (Fin 4))))
    (hGnd : ∀ t, ∀ D ∈ G t, IsNormalDisc D) :
    ∃ (num : τ × Fin 10 → ℕ)
      (disc : ∀ t, (Σ k : Fin 10, Fin (num (t, k))) → Set (stdSimplex ℝ (Fin 4))),
      (∀ t p, disc t p ∈ G t ∧ IsPieceOfType p.1 (disc t p)) ∧
      (∀ t, Function.Injective (disc t)) ∧ (∀ t, ∀ D ∈ G t, ∃ p, disc t p = D) ∧
      ∀ t k, num (t, k) ≠ 0 → k.val < 7 := by
  classical
  let ty (D : Set (stdSimplex ℝ (Fin 4))) : Fin 10 :=
    if hD : IsNormalDisc D then hD.exists_isPieceOfType.choose.castLE (by norm_num) else 0
  have hty : ∀ D, IsNormalDisc D → IsPieceOfType (ty D) D ∧ (ty D).val < 7 := fun D hD => by
    simp only [ty, dif_pos hD]
    exact ⟨hD.exists_isPieceOfType.choose_spec, hD.exists_isPieceOfType.choose.isLt⟩
  let H (t : τ) (k : Fin 10) := (G t).filter fun D => ty D = k
  let num : τ × Fin 10 → ℕ := fun p => (H p.1 p.2).card
  let disc (t : τ) (p : Σ k : Fin 10, Fin (num (t, k))) : Set (stdSimplex ℝ (Fin 4)) :=
    ((H t p.1).equivFin.symm p.2 : Set _)
  have hdiscG : ∀ t p, disc t p ∈ G t ∧ ty (disc t p) = p.1 := fun t p =>
    Finset.mem_filter.1 ((H t p.1).equivFin.symm p.2).2
  refine ⟨num, disc, fun t p => ⟨(hdiscG t p).1, (hdiscG t p).2 ▸
    (hty _ (hGnd _ _ (hdiscG t p).1)).1⟩, ?_, fun t D hD =>
      ⟨⟨ty D, (H t (ty D)).equivFin ⟨D, Finset.mem_filter.2 ⟨hD, rfl⟩⟩⟩, by simp [disc]⟩,
    fun t k hk => ?_⟩
  · rintro t ⟨k, i⟩ ⟨l, j⟩ e
    obtain rfl : k = l :=
      (hdiscG t ⟨k, i⟩).2.symm.trans ((congrArg ty e).trans (hdiscG t ⟨l, j⟩).2)
    exact congrArg (Sigma.mk k) ((H t k).equivFin.symm.injective (Subtype.ext e))
  · obtain ⟨D, hD⟩ := Finset.card_ne_zero.1 hk
    obtain ⟨hD, rfl⟩ := Finset.mem_filter.1 hD
    exact (hty D (hGnd t D hD)).2

omit g in
/-- Discs that are two given ones with disjoint traces or of a family away from both have disjoint
traces. -/
private theorem disjoint_trace_of_cases {F : Set (Set (stdSimplex ℝ (Fin 4)))}
    (hdisj : F.PairwiseDisjoint id) {C D E E' : Set (stdSimplex ℝ (Fin 4))} (hCD : Disjoint C D)
    (hout : ∀ G ∈ F, ∀ K, K = C ∨ K = D →
      Disjoint (K ∩ simplexBoundary) (G ∩ simplexBoundary))
    (hE : E = C ∨ E = D ∨ E ∈ F) (hE' : E' = C ∨ E' = D ∨ E' ∈ F) (hne : E ≠ E') :
    Disjoint (E ∩ simplexBoundary) (E' ∩ simplexBoundary) := by
  have hCD' : Disjoint (C ∩ simplexBoundary) (D ∩ simplexBoundary) :=
    hCD.mono inter_subset_left inter_subset_left
  rcases hE with e | e | h <;> rcases hE' with e' | e' | h'
  · exact absurd (e.trans e'.symm) hne
  · exact e.symm ▸ e'.symm ▸ hCD'
  · exact hout _ h' _ (Or.inl e)
  · exact e.symm ▸ e'.symm ▸ hCD'.symm
  · exact absurd (e.trans e'.symm) hne
  · exact hout _ h' _ (Or.inr e)
  · exact (hout _ h _ (Or.inl e')).symm
  · exact (hout _ h _ (Or.inr e')).symm
  · exact (hdisj h h' hne).mono inter_subset_left inter_subset_left

/-- **An almost normal surface with a tube has a family of discs.** -/
theorem exists_tubeFamily {t₀ : τ} {A B : Set (stdSimplex ℝ (Fin 4))} (hA : IsTubedPiece A)
    (hpar : ¬ IsParallelTubedPiece A) (hB : IsNormalPieces B) (hAB : Disjoint A B) (hpart₀ : g.tetrahedronPart t₀ S = A ∪ B)
    (hrest : ∀ t, t ≠ t₀ → IsNormalPieces (g.tetrahedronPart t S)) :
    Nonempty (TubeFamily g S) := by
  classical
  obtain ⟨φ, π, c, d, r, hφ, hdata, rfl⟩ := hA
  have hdiff := not_forall.1 fun e => hpar ⟨φ, π, c, d, r, hφ, hdata, e, rfl⟩
  obtain ⟨F₀, hF₀, hdisj₀, hnd₀, rfl⟩ := hB
  obtain ⟨hcd, hc0, hc1, hd0, hd1, hapart, -⟩ := id hdata
  set Dc := φ '' {x | affineValue c x = 0} with hDc
  set Dd := φ '' {x | affineValue d x = 0} with hDd
  have hnDc : IsNormalDisc Dc := ⟨φ, c, hφ, fun i => (hcd i).1, ⟨_, hc0⟩, ⟨_, hc1⟩, rfl⟩
  have hnDd : IsNormalDisc Dd := ⟨φ, d, hφ, fun i => (hcd i).2, ⟨_, hd0⟩, ⟨_, hd1⟩, rfl⟩
  have hsubA : ∀ D, D = Dc ∨ D = Dd → D ∩ simplexBoundary ⊆ φ '' tubedModel π c d r := by
    rintro D hD y ⟨hyD, hy⟩
    rw [← hφ.image_simplexBoundary] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine mem_image_of_mem φ ((tubedModel_inter_simplexBoundary hdata).superset ⟨?_, hx⟩).1
    rcases hD with rfl | rfl <;> obtain ⟨z, hz, e⟩ := hyD
    · exact Or.inl (φ.injective e ▸ hz)
    · exact Or.inr (φ.injective e ▸ hz)
  have hcdd : Disjoint Dc Dd :=
    disjoint_image_of_injective φ.injective (disjoint_left.2 fun x hx hx' => hapart x hx hx')
  have hF : ∀ t, ∃ F : Set (Set (stdSimplex ℝ (Fin 4))), F.Finite ∧ F.PairwiseDisjoint id ∧
      (∀ D ∈ F, IsNormalDisc D) ∧ (t ≠ t₀ → ⋃₀ F = g.tetrahedronPart t S) ∧
        (t = t₀ → F = F₀) := fun t => by
    by_cases ht : t = t₀
    · exact ⟨F₀, hF₀, hdisj₀, hnd₀, fun h => absurd ht h, fun _ => rfl⟩
    · obtain ⟨F, h1, h2, h3, h4⟩ := hrest t ht
      exact ⟨F, h1, h2, h3, fun _ => h4, fun h => absurd h ht⟩
  choose F hfin hFdisj hnd hU hF0 using hF
  have hBout : ∀ D ∈ F₀, ∀ E, E = Dc ∨ E = Dd →
      Disjoint (E ∩ simplexBoundary) (D ∩ simplexBoundary) := fun D hD E hE =>
    hAB.mono (hsubA E hE) (inter_subset_left.trans (subset_sUnion_of_mem hD))
  have hnotin : ∀ E, E = Dc ∨ E = Dd → E ∉ F₀ := fun E hE hm => by
    have hconn := isConnected_inter_simplexBoundary (P := E) (Or.inl (hnd₀ E hm))
    exact hconn.nonempty.ne_empty (disjoint_self.1 (hBout E hm E hE))
  let G (t : τ) : Finset (Set (stdSimplex ℝ (Fin 4))) :=
    if t = t₀ then insert Dc (insert Dd (hfin t).toFinset) else (hfin t).toFinset
  have hGmem : ∀ t D, D ∈ G t ↔ (t = t₀ ∧ (D = Dc ∨ D = Dd)) ∨ D ∈ F t := fun t D => by
    simp only [G]
    split_ifs with ht <;> simp [ht, or_assoc]
  have hGnd : ∀ t, ∀ D ∈ G t, IsNormalDisc D := fun t D hD => by
    rcases (hGmem t D).1 hD with ⟨-, rfl | rfl⟩ | h
    exacts [hnDc, hnDd, hnd t D h]
  obtain ⟨num, disc, hdiscG, hinj, hsurj, hseven⟩ := exists_discs_by_type G hGnd
  obtain ⟨p₀, hp₀⟩ := hsurj t₀ Dc ((hGmem _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩))
  obtain ⟨q₀, hq₀⟩ := hsurj t₀ Dd ((hGmem _ _).2 (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hcase : ∀ p, disc t₀ p = Dc ∨ disc t₀ p = Dd ∨ disc t₀ p ∈ F₀ := fun p => by
    rcases (hGmem t₀ _).1 (hdiscG t₀ p).1 with ⟨-, e | e⟩ | h
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (hF0 t₀ rfl ▸ h))]
  have haway : ∀ t, t ≠ t₀ → ∀ p, disc t p ∈ F t := fun t ht p =>
    ((hGmem t _).1 (hdiscG t p).1).resolve_left fun h => ht h.1
  have hBdisc : ∀ p, p ≠ p₀ → p ≠ q₀ → disc t₀ p ∈ F₀ := fun p hp hq => by
    rcases hcase p with e | e | h
    · exact absurd (hinj _ (e.trans hp₀.symm)) hp
    · exact absurd (hinj _ (e.trans hq₀.symm)) hq
    · exact h
  refine ⟨{
    tet := t₀, chart := φ, order := π, fst := c, snd := d, radius := r, num := num, disc := disc
    fstPiece := p₀, sndPiece := q₀, facePreserving := hφ, isTubeData := hdata
    no_octagon := hseven
    kind_ne := kind_ne_of_tube (k := p₀.1) (l := q₀.1) hφ hcd ⟨hc0, hd0⟩ hdiff
      (by rw [← hDc, ← hp₀]; exact (hdiscG t₀ p₀).2) (by rw [← hDd, ← hq₀]; exact (hdiscG t₀ q₀).2)
    isPiece := fun t p => (hdiscG t p).2
    disc_fst := hp₀, disc_snd := hq₀
    disjoint_traces := fun t p q hpq => ?_
    disjoint_away := fun t ht p q hpq =>
      hFdisj t (haway t ht p) (haway t ht q) fun e => hpq (hinj t e)
    disjoint_others := fun p q hpq hp hp' hq hq' =>
      hdisj₀ (hBdisc p hp hp') (hBdisc q hq hq') fun e => hpq (hinj t₀ e)
    disjoint_tube := fun p hp hq => hAB.mono_right (subset_sUnion_of_mem (hBdisc p hp hq))
    part_eq := fun t ht => ?_
    part_tet := ?_ }⟩
  · by_cases ht : t = t₀
    · subst ht
      have hne' : disc t p ≠ disc t q := fun e => hpq (hinj t e)
      exact disjoint_trace_of_cases hdisj₀ hcdd hBout (hcase p) (hcase q) hne'
    · exact (hFdisj t (haway t ht p) (haway t ht q) fun e => hpq (hinj t e)).mono
        inter_subset_left inter_subset_left
  · rw [← hU t ht]
    ext y
    simp only [mem_sUnion, mem_iUnion]
    refine ⟨fun ⟨D, hD, hy⟩ => ?_, fun ⟨p, hy⟩ => ?_⟩
    · obtain ⟨p, rfl⟩ := hsurj t D ((hGmem _ _).2 (Or.inr hD))
      exact ⟨p, hy⟩
    · exact ⟨_, haway t ht p, hy⟩
  · rw [hpart₀]
    refine congrArg (φ '' tubedModel π c d r ∪ ·) (Subset.antisymm ?_ ?_)
    · rintro y ⟨D, hD, hy⟩
      obtain ⟨p, rfl⟩ := hsurj t₀ D ((hGmem _ _).2 (Or.inr ((hF0 t₀ rfl).symm ▸ hD)))
      refine mem_iUnion₂.2 ⟨p, ⟨?_, ?_⟩, hy⟩
      · rintro rfl
        exact hnotin _ (Or.inl hp₀) hD
      · rintro rfl
        exact hnotin _ (Or.inr hq₀) hD
    · exact iUnion₂_subset fun p hp => subset_sUnion_of_mem (hBdisc p hp.1 hp.2)

namespace TubeFamily

variable (T : TubeFamily g S)

/-- The trace of a disc of the tube is part of the tube. -/
theorem trace_subset_tube {p : Σ k : Fin 10, Fin (T.num (T.tet, k))}
    (hp : p = T.fstPiece ∨ p = T.sndPiece) :
    T.disc T.tet p ∩ simplexBoundary ⊆
      T.chart '' tubedModel T.order T.fst T.snd T.radius := by
  rintro y ⟨hy, hyb⟩
  rw [← T.facePreserving.image_simplexBoundary] at hyb
  obtain ⟨x, hx, rfl⟩ := hyb
  refine mem_image_of_mem _ ((tubedModel_inter_simplexBoundary T.isTubeData).superset ⟨?_, hx⟩).1
  rcases hp with rfl | rfl
  · rw [T.disc_fst] at hy
    obtain ⟨z, hz, e⟩ := hy
    exact Or.inl (T.chart.injective e ▸ hz)
  · rw [T.disc_snd] at hy
    obtain ⟨z, hz, e⟩ := hy
    exact Or.inr (T.chart.injective e ▸ hz)

/-- The two discs of the tube do not meet. -/
theorem disjoint_special : Disjoint (T.disc T.tet T.fstPiece) (T.disc T.tet T.sndPiece) := by
  rw [T.disc_fst, T.disc_snd]
  exact disjoint_image_of_injective T.chart.injective
    (disjoint_left.2 fun x hx hx' => T.isTubeData.2.2.2.2.2.1 x hx hx')

/-- On the boundary of each tetrahedron the surface consists of the traces of the discs. -/
theorem part_inter_simplexBoundary (t : τ) :
    g.tetrahedronPart t S ∩ simplexBoundary = ⋃ p, T.disc t p ∩ simplexBoundary := by
  by_cases ht : t = T.tet
  · subst ht
    refine Subset.antisymm ?_ (iUnion_subset fun p y hy => ⟨?_, hy.2⟩)
    · rintro y ⟨hy, hyb⟩
      rw [T.part_tet] at hy
      rcases hy with ⟨x, hx, rfl⟩ | hy
      · have hxb : x ∈ simplexBoundary := by
          rw [← T.facePreserving.image_simplexBoundary] at hyb
          exact T.chart.injective.mem_set_image.1 hyb
        rcases ((tubedModel_inter_simplexBoundary T.isTubeData).subset ⟨hx, hxb⟩).1 with h | h
        · exact mem_iUnion.2 ⟨_, T.disc_fst.superset (mem_image_of_mem _ h), hyb⟩
        · exact mem_iUnion.2 ⟨_, T.disc_snd.superset (mem_image_of_mem _ h), hyb⟩
      · obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 hy
        exact mem_iUnion.2 ⟨p, hp, hyb⟩
    · rw [T.part_tet]
      by_cases hp : p = T.fstPiece ∨ p = T.sndPiece
      · exact Or.inl (T.trace_subset_tube hp hy)
      · exact Or.inr (mem_iUnion₂.2 ⟨p, not_or.1 hp, hy.1⟩)
  · rw [T.part_eq t ht, iUnion_inter]

/-- Squares of two types are not both present in a tetrahedron. -/
theorem isCompatible : IsCompatible T.num := by
  classical
  intro t k l hk hl hkl
  by_contra hne
  push Not at hne
  obtain ⟨s, rfl⟩ : ∃ s : Fin 7, s.castLE (by norm_num) = k :=
    ⟨⟨k.val, T.no_octagon t k hne.1⟩, rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r : Fin 7, r.castLE (by norm_num) = l :=
    ⟨⟨l.val, T.no_octagon t l hne.2⟩, rfl⟩
  have hsr : s ≠ r := fun e => hkl (congrArg _ e)
  let p : Σ k : Fin 10, Fin (T.num (t, k)) := ⟨_, ⟨0, Nat.pos_of_ne_zero hne.1⟩⟩
  let q : Σ k : Fin 10, Fin (T.num (t, k)) := ⟨_, ⟨0, Nat.pos_of_ne_zero hne.2⟩⟩
  have hpq : p ≠ q := fun e => hkl (congrArg Sigma.fst e)
  -- disjoint discs
  have plain : Disjoint (T.disc t p) (T.disc t q) → False := fun hd =>
    false_of_disjoint_squares hk hl hsr.symm (T.isPiece t p) (T.isPiece t q)
      (isPieceOfType_topology (T.isPiece t q)).2.2 hd.symm fun a b => inter_subset_left
  by_cases ht : t = T.tet
  swap
  · exact plain (T.disjoint_away t ht hpq)
  subst ht
  have hA := (isPreconnected_tubedModel T.isTubeData).image _ T.chart.continuous.continuousOn
  have htr : ∀ p, p = T.fstPiece ∨ p = T.sndPiece → ∀ a b, T.disc T.tet p ∩ edgeOf a b ⊆
      T.chart '' tubedModel T.order T.fst T.snd T.radius := fun p hp a b =>
    (inter_subset_inter_right _ (edgeOf_subset_simplexBoundary a b)).trans (T.trace_subset_tube hp)
  by_cases hp : p = T.fstPiece ∨ p = T.sndPiece
  · by_cases hq : q = T.fstPiece ∨ q = T.sndPiece
    · refine plain ?_
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact absurd (hp.trans hq.symm) hpq
      · exact hp.symm ▸ hq.symm ▸ T.disjoint_special
      · exact hp.symm ▸ hq.symm ▸ T.disjoint_special.symm
      · exact absurd (hp.trans hq.symm) hpq
    · exact false_of_disjoint_squares hl hk hsr (T.isPiece _ q) (T.isPiece _ p) hA
        (T.disjoint_tube q (not_or.1 hq).1 (not_or.1 hq).2) (htr p hp)
  · obtain ⟨hp₁, hp₂⟩ := not_or.1 hp
    by_cases hq : q = T.fstPiece ∨ q = T.sndPiece
    · exact false_of_disjoint_squares hk hl hsr.symm (T.isPiece _ p) (T.isPiece _ q) hA
        (T.disjoint_tube p hp₁ hp₂) (htr q hq)
    · exact plain (T.disjoint_others p q hpq hp₁ hp₂ (not_or.1 hq).1 (not_or.1 hq).2)

/-- The surface crosses an edge in as many points as the discs leave arcs round its ends. -/
theorem encard_part_inter_edgeOf (t : τ) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (g.tetrahedronPart t S ∩ edgeOf b c).encard =
      ((arcSum T.num (t, a) b + arcSum T.num (t, a) c : ℕ) : ℕ∞) := by
  classical
  have hsub : simplexBoundary ∩ edgeOf b c = edgeOf b c :=
    inter_eq_self_of_subset_right (edgeOf_subset_simplexBoundary b c)
  rw [← hsub, ← inter_assoc, T.part_inter_simplexBoundary, iUnion_inter,
    encard_iUnion_of_finite fun p q hpq =>
      (T.disjoint_traces t hpq).mono inter_subset_left inter_subset_left,
    finsum_eq_sum_of_fintype]
  simp only [inter_assoc, hsub, encard_inter_edgeOf (T.isPiece t _) hab hac hbc,
    Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, arcSum,
    ← Finset.sum_add_distrib]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The numbers solve the matching equations.** -/
theorem arcSum_eq (f : τ × Fin 4) (b : Fin 4) :
    arcSum T.num f b = arcSum T.num (g.partner f) (g.vertexMap f b) := by
  obtain ⟨t, a⟩ := f
  have hσa : g.vertexMap (t, a) a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  have hedge : ∀ b c, a ≠ b → a ≠ c → b ≠ c → arcSum T.num (t, a) b + arcSum T.num (t, a) c =
      arcSum T.num (g.partner (t, a)) (g.vertexMap (t, a) b) +
        arcSum T.num (g.partner (t, a)) (g.vertexMap (t, a) c) := fun b c hab hac hbc => by
    have h1 := T.encard_part_inter_edgeOf t hab hac hbc
    have h2 := T.encard_part_inter_edgeOf (g.partner (t, a)).1 (a := (g.partner (t, a)).2)
      (hσa ▸ (g.vertexMap (t, a)).injective.ne hab)
      (hσa ▸ (g.vertexMap (t, a)).injective.ne hac) ((g.vertexMap (t, a)).injective.ne hbc)
    rw [g.encard_tetrahedronPart_inter_edgeOf_partner S t hab hac, h1] at h2
    exact_mod_cast h2
  rcases eq_or_ne a b with rfl | hab
  · simp [arcSum, arcNumber, hσa]
  obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ :=
    (by decide : ∀ a b : Fin 4, a ≠ b → ∃ c d, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) a b hab
  have h1 := hedge b c hab hac hbc
  have h2 := hedge b d hab had hbd
  have h3 := hedge c d hac had hcd
  omega

/-- Either disc of the tube crosses its edge. -/
theorem exists_mem_edge {p : Σ k : Fin 10, Fin (T.num (T.tet, k))}
    (hp : p = T.fstPiece ∨ p = T.sndPiece) :
    (T.disc T.tet p ∩ edgeOf (T.order 0) (T.order 1)).Nonempty := by
  obtain ⟨hcd, hc0, hc1, hd0, hd1, -⟩ := id T.isTubeData
  have h01 : T.order 0 ≠ T.order 1 := T.order.injective.ne (by decide)
  rcases hp with rfl | rfl
  · rw [T.disc_fst, T.facePreserving.image_inter_edgeOf, image_nonempty,
      zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).1) h01]
    exact mul_neg_of_neg_of_pos hc0 hc1
  · rw [T.disc_snd, T.facePreserving.image_inter_edgeOf, image_nonempty,
      zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).2) h01]
    exact mul_neg_of_neg_of_pos hd0 hd1

/-- **The two discs of the tube are neighbours on its edge.** -/
theorem not_between {u v e : stdSimplex ℝ (Fin 4)}
    (hu : u ∈ T.disc T.tet T.fstPiece ∩ edgeOf (T.order 0) (T.order 1))
    (hv : v ∈ T.disc T.tet T.sndPiece ∩ edgeOf (T.order 0) (T.order 1))
    (he : e ∈ g.tetrahedronPart T.tet S ∩ edgeOf (T.order 0) (T.order 1))
    (hlt : min ((u : Fin 4 → ℝ) (T.order 0)) ((v : Fin 4 → ℝ) (T.order 0)) <
      (e : Fin 4 → ℝ) (T.order 0)) :
    max ((u : Fin 4 → ℝ) (T.order 0)) ((v : Fin 4 → ℝ) (T.order 0)) ≤
      (e : Fin 4 → ℝ) (T.order 0) := by
  have h01 : T.order 0 ≠ T.order 1 := T.order.injective.ne (by decide)
  have hsub : ∀ p, IsNormalDisc (T.disc T.tet p) := fun p =>
    isNormalDisc_of_isPieceOfType (T.no_octagon _ _ (Fin.pos p.2).ne') (T.isPiece _ p)
  have hmem : e ∈ ⋃ p, T.disc T.tet p ∩ simplexBoundary :=
    (T.part_inter_simplexBoundary _).subset ⟨he.1, edgeOf_subset_simplexBoundary _ _ he.2⟩
  obtain ⟨p, hpe, -⟩ := mem_iUnion.1 hmem
  by_cases hp : p = T.fstPiece ∨ p = T.sndPiece
  · rcases hp with rfl | rfl
    · obtain rfl := (hsub _).inter_edgeOf_subsingleton h01 ⟨hpe, he.2⟩ hu
      rcases min_lt_iff.1 hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact max_le le_rfl h.le
    · obtain rfl := (hsub _).inter_edgeOf_subsingleton h01 ⟨hpe, he.2⟩ hv
      rcases min_lt_iff.1 hlt with h | h
      · exact max_le h.le le_rfl
      · exact absurd h (lt_irrefl _)
  obtain ⟨hp₁, hp₂⟩ := not_or.1 hp
  have huA := T.trace_subset_tube (Or.inl rfl) ⟨hu.1, edgeOf_subset_simplexBoundary _ _ hu.2⟩
  have hvA := T.trace_subset_tube (Or.inr rfl) ⟨hv.1, edgeOf_subset_simplexBoundary _ _ hv.2⟩
  have hA := (isPreconnected_tubedModel T.isTubeData).image _ T.chart.continuous.continuousOn
  have h1 := not_between_of_disjoint (hsub p) hA (T.disjoint_tube p hp₁ hp₂) h01 ⟨huA, hu.2⟩
    ⟨hvA, hv.2⟩ ⟨hpe, he.2⟩
  have h2 := not_between_of_disjoint (hsub p) hA (T.disjoint_tube p hp₁ hp₂) h01 ⟨hvA, hv.2⟩
    ⟨huA, hu.2⟩ ⟨hpe, he.2⟩
  push Not at h1 h2
  rcases min_lt_iff.1 hlt with h | h
  · exact max_le h.le (h1 h)
  · exact max_le (h2 h) h.le

end TubeFamily

end NormalSurfaces
