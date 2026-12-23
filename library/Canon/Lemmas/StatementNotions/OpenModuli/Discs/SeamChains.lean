/-
Chains that begin with a filling system with one seam.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StartChains
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscContraction

/-!
# The first filling systems of closed discs

The closed disc of a path is a chain of filling systems of a polygon, and all of its simplices begin
with the least one. The terms of its boundary are discs that feed discs: their simplices begin with
the filling system that has one seam.

## Main definitions

* `StatementNotions.OpenModuli.Universal.BeginsWithSeam`: chains of discs whose simplices begin with
  a filling system with one seam.

## Main results

* `StatementNotions.OpenModuli.FlaggedFamily.HasSeam.exists_startChains_le`,
  `StatementNotions.OpenModuli.Universal.BeginsWithSeam.exists_fillings`: such chains on thick
  surfaces.
* `StatementNotions.OpenModuli.Universal.closedDisc_mem_startChains`: the closed disc of a path.
* `StatementNotions.OpenModuli.Universal.closing_relationTerm_mem_startChains`: the terms of its
  boundary.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold ChainFactorization.DerivedExtension

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet OrientedCategory SurfaceFamily

namespace OrientedSimplicialSet

variable {K : Type u} [CommRing K] {d : ℤ} {X : OrientedSimplicialSet.{u}} (v : X.simplices _⦋0⦌)

/-- Reversing the orientation does not change the chains with a given first vertex. -/
theorem startChains_reverse_le : startChains K d (X.reverse v) ≤ startChains K d v := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, σ, hσ, rfl⟩
  have h : firstVertex (X.reverse σ) = v :=
    (X.map_reverse _ σ).trans ((congrArg X.reverse hσ).trans (X.reverse_reverse v))
  rw [SetLike.mem_coe, ← X.reverse_reverse σ, chain_reverse]
  exact Submodule.smul_mem _ _ (h ▸ chain_mem_startChains _)

/-- The chain of a vertex begins with this vertex. -/
theorem chain_mem_startChains_self : chain K d v ∈ startChains K d v := by
  have h : firstVertex v = v := by
    rw [firstVertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      X.simplices.map_id]
    rfl
  exact (congrArg (startChains K d) h).le (chain_mem_startChains v)

end OrientedSimplicialSet

section Seams

variable {L : Type u} {T : OrientationTheory L} {m n : ℕ} {P V : Type} [Preorder P]

namespace SurfaceFamily

variable {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β n}

/-- The arc that cuts off an open boundary belongs to the least filling system. -/
theorem seamArcs_side [SimplyConnectedSpace X.carrier] (e : Fin α.numOpen ⊕ Fin β.numOpen)
    (s : Bool) : X.seamArcs (X.side e s) (X.side e !s) = X.leastArcs := by
  let c : ArcClass ((𝓡∂ 2).boundary X.carrier) :=
    .mk (X.collarStrip ((ExtendedSimplex.chart n).symm 0) e).arc
  have h : c ∈ X.leastArcs := .inr (mem_iUnion.2 ⟨e, .inl rfl⟩)
  have h1 : ∀ a, a.parts = (X.side e true, X.side e false) → a ∈ X.leastArcs := fun a ha =>
    injective_parts (a₁ := a) (a₂ := c) ha ▸ h
  have h2 : ∀ a, a.parts = (X.side e false, X.side e true) → a ∈ X.leastArcs := fun a ha =>
    a.reverse_reverse ▸ reverse_mem_leastArcs (h1 _ (by rw [ArcClass.parts_reverse, ha]; rfl))
  refine union_eq_left.2 ?_
  rintro a (ha | ha) <;> cases s
  exacts [h2 a ha, h1 a ha, h1 a ha, h2 a ha]

theorem seamArcs_comm (p q : ConnectedComponents ((𝓡∂ 2).boundary X.carrier)) :
    X.seamArcs p q = X.seamArcs q p :=
  congrArg _ (ext fun _ => or_comm)

/-- Pulling back a family does not change filling systems with one seam. -/
theorem seamArcs_comap (θ : Fin (m + 1) → Fin (n + 1)) (e e' : Fin α.numOpen ⊕ Fin β.numOpen)
    (s s' : Bool) : (X.comap θ).seamArcs ((X.comap θ).side e s) ((X.comap θ).side e' s') =
      X.seamArcs (X.side e s) (X.side e' s') := by
  rw [side_comap, side_comap]
  exact congrArg (· ∪ _) (leastArcs_comap θ)

/-- Isomorphisms respect filling systems with one seam. -/
theorem IsSmoothIso.image_seamArcs [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsSmoothIso X Y φ) (e e' : Fin α.numOpen ⊕ Fin β.numOpen) (s s' : Bool) :
    h.isEmbeddingFamily.arcs '' X.seamArcs (X.side e s) (X.side e' s') =
      Y.seamArcs (Y.side e s) (Y.side e' s') := by
  rw [SurfaceFamily.image_seamArcs h.isEmbeddingFamily h.surjective (f := id)
    Function.surjective_id, h.mapParts_side, h.mapParts_side]
  rintro (k | k) b z
  exacts [(h.incoming k b z).symm, (h.outgoing k b z).symm]

end SurfaceFamily

namespace FlaggedFamily

variable {α β : OpenBoundary L} {x : FlaggedFamily T α.1 β.1 0 P} {k : P}
  {v : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → V} {a a' : V}

/-- All surfaces of a component have a seam between the same sides. -/
theorem HasSeam.of_joined {y : FlaggedFamily T α.1 β.1 0 P} (hx : x.HasSeam k v a a')
    (h : (flagSystem T).joined α β (.of P) x y) :
    y.HasSeam k v a a' ∧ y.surface.next = x.surface.next := by
  refine (iff_of_joined (Q := fun y => y.HasSeam k v a a' ∧ y.surface.next = x.surface.next)
    (fun {n y z φ} h hy => ?_) (fun y θ => and_congr
      ⟨fun h => ⟨h.1, fun hl hl' => (h.flag_eq hl hl').trans (seamArcs_comap θ _ _ _ _)⟩,
        fun h => ⟨h.1, fun hl hl' => (h.flag_eq hl hl').trans (seamArcs_comap θ _ _ _ _).symm⟩⟩
      (by rw [show (y.pull θ .id).surface.next = _ from next_comap y.surface θ])) h).1 ⟨hx, rfl⟩
  obtain ⟨h, -, hf⟩ := h
  have := hy.1.simplyConnectedSpace
  have hz : SimplyConnectedSpace z.surface.carrier := by
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    exact ((h.isEmbeddingFamily.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
      (h.surjective b)).symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨⟨hz, fun hl hl' => ?_⟩, h.isSmoothIso.next_eq.trans hy.2⟩
  rw [hf, hy.1.flag_eq hl hl']
  exact h.isSmoothIso.image_seamArcs _ _ _ _

variable {K : Type u} [CommRing K] {d : ℤ}

/-- Chains that begin with a filling system with one seam are chains of such filling systems on
every thick surface with the same order of the open boundaries. -/
theorem HasSeam.exists_startChains_le (hT : T.IsSmooth)
    {x : FlaggedFamily T α.1 β.1 0 (Fin (0 + 1))} (hx : x.HasSeam 0 v a a')
    {S : SurfaceFamily α.1 β.1 0} (hS : S.IsThick) [SimplyConnectedSpace S.carrier] (o : T.Or S)
    (h : x.surface.next = S.next) {e e' s s'} (he : v e s = a) (he' : v e' s' = a') :
    ∃ A : S.Fillings, A.1 = S.seamArcs (S.side e s) (S.side e' s') ∧ startChains K d (flagClass x) ≤
      startChains K d ((S.allFillings o).simplex (ComposableArrows.mk₀ ⟨A⟩)) := by
  obtain ⟨y, ty, j⟩ := exists_joined_isThick hT x
  obtain ⟨hy, ny⟩ := hx.of_joined j
  have := hy.simplyConnectedSpace
  have : Nonempty (Fin α.1.numOpen ⊕ Fin β.1.numOpen) := ⟨e⟩
  obtain ⟨φ, hφ⟩ := ty.exists_isSmoothIso hS (ny.trans h)
  obtain ⟨b, hb⟩ := hT.exists_carries hφ y.orientation
  let A := hφ.fillings ⟨y.flag 0, y.isFilling_flag 0⟩
  refine ⟨A, ((congrArg _ (hy.flag_eq he he')).trans (hφ.image_seamArcs _ _ _ _) :), ?_⟩
  let z : T.Or S → FlaggedFamily T α.1 β.1 0 (Fin (0 + 1)) := fun o =>
    ⟨S, o, fun _ => A.1, fun _ => A.2, fun _ _ _ => le_rfl⟩
  have hz : (S.allFillings o).simplex (α := α) (β := β) (ComposableArrows.mk₀ ⟨A⟩) =
    flagClass (z o) := flagClass_eq_of_isIso (z o).exists_isIso_pull_id.choose_spec
  have hy : flagClass y = flagClass (z b) :=
    flagClass_eq.2 (joined_of_isSmoothIso hT hφ hb fun k => by
      rw [Subsingleton.elim (α := Fin 1) k 0]
      rfl)
  rw [flagClass_eq.2 j, hy, hz]
  obtain rfl | rfl := hT.eq_or_eq_neg b o
  · exact le_rfl
  · exact (congrArg (startChains K d) (reverse_flagClass (z o)).symm).trans_le
      (startChains_reverse_le _)

end FlaggedFamily

end Seams

namespace Universal

section Feeding

variable {L : Type u} {T : OrientationTheory L} {K : Type u} [CommRing K] {d : ℤ}
  {a b c e : List (L × L)} {m m' : ℕ}

/-- The simplices of a chain of discs begin with the filling system whose seam joins the sides with
the marks `m` and `m'`. -/
def BeginsWithSeam (m m' : ℕ)
    (f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b) : Prop :=
  ∃ x : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1)),
    x.surface.IsPolygon sideMark ∧ x.HasSeam 0 sideMark m m' ∧
      f ∈ startChains K d (flagClass (α := seqBoundary a) (β := seqBoundary b) x)

namespace BeginsWithSeam

theorem of_agree {a' b' : List (L × L)}
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    {g : (sequence a' : ChainCategory (fillingFlags T) K d) ⟶ sequence b'} (h : Agree f g)
    (hg : BeginsWithSeam m m' g) : BeginsWithSeam m m' f := by
  obtain ⟨rfl, rfl, h⟩ := h
  rwa [Agree.eq ⟨rfl, rfl, h⟩]

/-- The least filling system has a seam along every open boundary. -/
theorem of_isLeastAt {x : FlaggedFamily T (openBoundary a) (openBoundary b) 0 (Fin (0 + 1))}
    (hl : x.IsLeastAt 0) (hx : x.surface.IsPolygon sideMark)
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    (hf : f ∈ startChains K d (flagClass (α := seqBoundary a) (β := seqBoundary b) x))
    (k : Fin (openBoundary a).numOpen ⊕ Fin (openBoundary b).numOpen) (s : Bool) :
    BeginsWithSeam (sideMark k s) (sideMark k !s) f :=
  have := hl.simplyConnectedSpace
  ⟨x, hx, ⟨this, fun h h' => by
    rw [hl.flag_eq, hx.side_eq h, hx.side_eq h', seamArcs_side]⟩, hf⟩

/-- Chains of discs that begin with the least filling system feed others: the composite begins with
the filling system with one seam. -/
theorem between_comp {p : L × L} (ha : a ≠ []) (h : e ≠ [] ∨ b ≠ [])
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence [p]}
    {g : (sequence ((c ++ [p]) ++ e) : ChainCategory (fillingFlags T) K d) ⟶ sequence b}
    {k : Fin (openBoundary a).numOpen ⊕ Fin (openBoundary [p]).numOpen}
    {k' : Fin (openBoundary ((c ++ [p]) ++ e)).numOpen ⊕ Fin (openBoundary b).numOpen} {s s' : Bool}
    (hf : BeginsWithSeam (sideMark k s) (sideMark k !s) f)
    (hg : BeginsWithSeam (sideMark k' s') (sideMark k' !s') g) :
    BeginsWithSeam (c.length + a.length) c.length (between c f e ≫ g) := by
  obtain ⟨x, px, hx, hf⟩ := hf
  obtain ⟨y, py, hy, hg⟩ := hg
  obtain ⟨z, hz, -, h', -⟩ := exists_feeding (n := 0) c a e b p x y
  obtain ⟨h₁, h₂⟩ := h' ha h px py
  have := hx.simplyConnectedSpace
  have := hy.simplyConnectedSpace
  refine ⟨z, h₁, h₂ 0 ⟨‹_›, (hx.flag_eq rfl rfl).trans (seamArcs_side _ _)⟩
    ⟨‹_›, (hy.flag_eq rfl rfl).trans (seamArcs_side _ _)⟩, ?_⟩
  rw [between_comp_eq]
  exact hz ▸ OrientedPairing.cross_mem_startChains _ hg hf

/-- On a thick polygon these are chains that begin with the filling system with one seam. -/
theorem exists_fillings (hT : T.IsSmooth) (hb : b.length ≤ 1)
    {f : (sequence a : ChainCategory (fillingFlags T) K d) ⟶ sequence b} {k k' s s'}
    {S : SurfaceFamily (openBoundary a) (openBoundary b) 0}
    (hf : BeginsWithSeam (sideMark k s) (sideMark k' s') f) (hS : S.IsThick)
    (hS' : S.IsPolygon sideMark) (o : T.Or S) :
    ∃ A : S.Fillings, A.1 = S.seamArcs (S.side k s) (S.side k' s') ∧ f ∈ startChains K d
      ((S.allFillings o).simplex (α := seqBoundary a) (β := seqBoundary b)
        (ComposableArrows.mk₀ ⟨A⟩)) := by
  obtain ⟨x, px, hx, hf⟩ := hf
  have := hS'.simplyConnectedSpace
  obtain ⟨A, hA, h⟩ := hx.exists_startChains_le (K := K) (d := d) (α := seqBoundary a)
    (β := seqBoundary b) hT hS o (px.next_eq_of_marks hS' (exists_sideMark_eq hb)) rfl rfl
  exact ⟨A, hA, h hf⟩

end BeginsWithSeam

end Feeding

section Discs

variable {L K : Type u} [CommRing K] {d : ℤ}

/-- The surfaces of the discs of paths exist. -/
theorem exists_isPolygon_path (P : List L) (hP : 3 ≤ P.length) :
    ∃ X : SurfaceFamily (openBoundary (Disc.mult P hP).source)
      (openBoundary (Disc.mult P hP).target) 0, X.IsPolygon sideMark := by
  have hk : (ChainFactorization.arcs P).length + 1 = P.length := by
    rw [ChainFactorization.length_arcs]
    omega
  have hl : ∀ e s, sideLabel (openBoundary (Disc.mult P hP).source)
      (openBoundary (Disc.mult P hP).target) e s =
        P[(halfDiscMarks (ChainFactorization.arcs P).length e s).1]'(hk ▸ Fin.is_lt _) := by
    have h : ∀ i : Fin (ChainFactorization.arcs P).length, (ChainFactorization.arcs P).get i =
        (P[i.1]'(by omega), P[i.1 + 1]'(by omega)) := fun i =>
      List.getElem_zip.trans (congrArg (Prod.mk _) (List.getElem_tail _))
    rintro (i | i) (_ | _)
    · exact congrArg Prod.fst (h i)
    · exact congrArg Prod.snd (h i)
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact List.head_eq_getElem _
    · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      refine (List.getLast_eq_getElem _).trans (getElem_congr_idx ?_)
      exact Nat.sub_eq_of_eq_add hk.symm
  obtain ⟨X, hX⟩ := exists_isPolygon (α := openBoundary (Disc.mult P hP).source)
    (β := openBoundary (Disc.mult P hP).target) (n := 0) (k := (ChainFactorization.arcs P).length)
    rfl rfl (Equiv.refl _) (fun i => P[i.1]'(i.2.trans_eq hk)) (v := halfDiscMarks _)
    (fun e s => by rcases e with e | e <;> cases s <;> rfl) hl
  refine ⟨X, hX.congr ?_⟩
  have key : ∀ (e : Fin (ChainFactorization.arcs P).length ⊕ Fin 1) s,
      sideMark e s = (halfDiscMarks _ e s).1 := by
    rintro (i | i) (_ | _) <;> simp [sideMark, halfDiscMarks]
  exact fun e s e' s' h => Fin.ext ((key e s).symm.trans (h.trans (key e' s')))

/-- The simplices of the disc of a path begin with the least filling system. -/
theorem beginsWithSeam_mult (P : List L) (hP : 3 ≤ P.length) :
    BeginsWithSeam (ChainFactorization.arcs P).length 0 ((contraction L K d).mult P hP) := by
  rcases hP.eq_or_lt with h | h
  · obtain ⟨x, hl, hx, e⟩ := exists_isPolygon_mult (K := K) (d := d) h.symm
    rw [(contraction L K d).mult_of_length_eq h.symm]
    exact .of_isLeastAt hl hx ((congrArg (· ∈ startChains K d _) e).mpr
      (chain_mem_startChains_self _)) (.inr (0 : Fin 1)) true
  · obtain ⟨X, hX⟩ := exists_isPolygon_path P hP
    have := hX.simplyConnectedSpace
    obtain ⟨o, ho⟩ := exists_isStandard (X := X) le_rfl
    let x : FlaggedFamily (orientationTheory L) (openBoundary (Disc.mult P hP).source)
      (openBoundary (Disc.mult P hP).target) 0 (Fin (0 + 1)) :=
      ⟨X, o, fun _ => X.leastArcs, fun _ => isFilling_leastArcs, fun _ _ _ => le_rfl⟩
    refine .of_isLeastAt (x := x) ⟨this, rfl⟩ hX ?_ (.inr (0 : Fin 1)) true
    rw [(contraction L K d).mult_eq h]
    exact neg_mem (discCone_mem_startChains (.inr (List.cons_ne_nil _ _)) le_rfl ⟨hX, ho⟩
      ⟨this, rfl⟩ ((contraction L K d).relationSum_mem P hP fun Q hQ _ =>
        (contraction L K d).mult_mem Q hQ))

/-- The simplices of the closed disc of a path begin with the least filling system. -/
theorem beginsWithSeam_closedDisc (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ []) :
    BeginsWithSeam (ChainFactorization.arcs P).length 0
      (closedDisc (contraction L K d).disc P hP hP') := by
  obtain ⟨y, hl, hy, e⟩ := exists_isPolygon_pairing (K := K) (d := d) (P.head hP') (P.getLast hP')
  have h := (beginsWithSeam_mult (K := K) (d := d) P hP).between_comp (c := [])
    (e := [(P.getLast hP', P.head hP')]) (k := .inr (0 : Fin 1)) (s := true)
    (Contraction.arcs_ne_nil hP) (.inl (List.cons_ne_nil _ _)) (.of_isLeastAt hl hy
      ((congrArg (· ∈ startChains K d _) e).mpr (chain_mem_startChains_self _))
        (.inl (0 : Fin 2)) true)
  rw [List.length_nil, zero_add] at h
  exact (congrArg (BeginsWithSeam _ _) (closing_eq _)).mpr h

/-- The simplices of a closed term of the A∞ relation begin with a filling system with one seam. -/
theorem beginsWithSeam_relationTerm (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ []) {r s : ℕ}
    (h : r + s < P.length) (hs : 2 ≤ s) (hs' : s + 2 ≤ P.length) :
    BeginsWithSeam (r + s) r (closing (contraction L K d).disc (p := P.head hP')
      (q := P.getLast hP') (relationTerm (contraction L K d).disc P hP r s h hs hs')) := by
  have h₁ := length_outer_eq P h (by omega)
  have h₂ := length_block_eq P h
  have hO : outer P r s ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine .of_agree (closing_relationTerm _ P hP hP' h hs hs' hO) ?_
  have h₃ := (beginsWithSeam_closedDisc (K := K) (d := d) (outer P r s) (length_outer P r s h hs')
    hO).of_agree (agree_same_comp (arcs_outer_close P h hO hP') _)
  have h₄ := congrArg List.length (arcs_outer_close P h hO hP')
  rw [List.length_append (as := ChainFactorization.arcs (outer P r s)), List.length_singleton] at h₄
  let k : Fin (openBoundary ((ChainFactorization.arcs (P.take (r + 1)) ++ [span (block P r s)
    (block_ne_nil P r s h)]) ++ (ChainFactorization.arcs (P.drop (r + s)) ++
      [(P.getLast hP', P.head hP')]))).numOpen ⊕ Fin (openBoundary ([] : List (L × L))).numOpen :=
    .inl ⟨_, (Nat.lt_succ_self _).trans_eq h₄.symm⟩
  have hk : sideMark k true = 0 := if_pos ⟨rfl, h₄.symm⟩
  have h₅ := (beginsWithSeam_mult (K := K) (d := d) (block P r s)
    (length_block P r s h hs)).between_comp (k := .inr (0 : Fin 1)) (s := true)
      (Contraction.arcs_ne_nil (length_block P r s h hs)) (.inl (by simp)) (k' := k) (s' := false)
        ((congrArg (BeginsWithSeam _ · _) hk).mpr h₃)
  have h₆ : (ChainFactorization.arcs (P.take (r + 1))).length = r := by
    rw [ChainFactorization.length_arcs, List.length_take]
    omega
  have h₇ : (ChainFactorization.arcs (block P r s)).length = s := by
    rw [ChainFactorization.length_arcs, h₂, Nat.add_sub_cancel]
  rwa [h₆, h₇] at h₅

variable (P : List L) (hP : 3 ≤ P.length) (hP' : P ≠ [])
  {S : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP', P.head hP')]))
    (openBoundary []) 0} (hS : S.IsThick) (hS' : S.IsPolygon sideMark)
  (o : (orientationTheory L).Or S)

include hS hS'

/-- The simplices of a closed disc begin with the least filling system. -/
theorem closedDisc_mem_startChains : ∃ A : S.Fillings, A.1 = S.leastArcs ∧
    Universal.closedDisc (contraction L K d).disc P hP hP' ∈ startChains K d
      ((S.allFillings o).simplex (α := seqBoundary _) (β := seqBoundary _)
        (ComposableArrows.mk₀ ⟨A⟩)) := by
  have hl : (ChainFactorization.arcs P ++ [(P.getLast hP', P.head hP')]).length =
    (ChainFactorization.arcs P).length + 1 := List.length_append
  let k : Fin (openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP', P.head hP')])).numOpen ⊕
      Fin (openBoundary ([] : List (L × L))).numOpen :=
    .inl ⟨(ChainFactorization.arcs P).length, (Nat.lt_succ_self _).trans_eq hl.symm⟩
  have hk : sideMark k true = 0 := if_pos ⟨rfl, hl.symm⟩
  have := hS'.simplyConnectedSpace
  obtain ⟨A, hA, h⟩ := BeginsWithSeam.exists_fillings (k := k) (k' := k) (s := false) (s' := true)
    (isSmooth_orientationTheory L) zero_le_one ((congrArg (BeginsWithSeam _ · _) hk).mpr
      (beginsWithSeam_closedDisc (K := K) (d := d) P hP hP')) hS hS' o
  exact ⟨A, hA.trans (seamArcs_side _ _), h⟩

/-- The simplices of a closed term of the A∞ relation begin with the filling system with one seam.
-/
theorem closing_relationTerm_mem_startChains {r s : ℕ} (h : r + s < P.length) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ P.length) : ∃ A : S.Fillings,
      (∀ i j, i.1 = r → j.1 = r + s →
        A.1 = S.seamArcs (S.side (.inl i) false) (S.side (.inl j) false)) ∧
      closing (contraction L K d).disc (p := P.head hP') (q := P.getLast hP')
        (relationTerm (contraction L K d).disc P hP r s h hs hs') ∈ startChains K d
          ((S.allFillings o).simplex (α := seqBoundary _) (β := seqBoundary _)
            (ComposableArrows.mk₀ ⟨A⟩)) := by
  have hl : (ChainFactorization.arcs P ++ [(P.getLast hP', P.head hP')]).length = P.length := by
    rw [List.length_append, ChainFactorization.length_arcs, List.length_singleton]
    omega
  replace hl : r + s < _ := h.trans_eq hl.symm
  obtain ⟨A, hA, h'⟩ := BeginsWithSeam.exists_fillings (k := .inl ⟨r + s, hl⟩)
    (k' := .inl ⟨r, (Nat.le_add_right r s).trans_lt hl⟩) (s := false) (s' := false)
      (isSmooth_orientationTheory L) zero_le_one
        (beginsWithSeam_relationTerm (K := K) (d := d) P hP hP' h hs hs') hS hS' o
  refine ⟨A, ?_, h'⟩
  rintro ⟨i, hi⟩ ⟨j, hj⟩ rfl rfl
  exact hA.trans (seamArcs_comm _ _)

end Discs

end Universal

end StatementNotions.OpenModuli
