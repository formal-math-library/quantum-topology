/-
Disjoint unions of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedCategory
import Canon.Lemmas.StatementNotions.OpenModuli.Renumber

/-!
# Unions of families of surfaces

The disjoint union of two families of surfaces is unique up to isomorphism, and unions of composites
are composites of unions.  Unions are associative, can be exchanged and have the empty surface as a
unit, up to the strips that renumber the boundaries.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.exists_isIso`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.interchange`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.assoc`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.swap`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.empty`
-/

open ChainFactorization Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' γ γ' : OpenClosedBoundary L} {n : ℕ}

section Fin

variable {P : Type*} {a b c : ℕ}

theorem apply_eq_assoc {v : Fin (a + b + c) → P} {q : Fin (a + (b + c)) → P}
    (h1 : ∀ i, v (Fin.castAdd c (Fin.castAdd b i)) = q (Fin.castAdd (b + c) i))
    (h2 : ∀ i, v (Fin.castAdd c (Fin.natAdd a i)) = q (Fin.natAdd a (Fin.castAdd c i)))
    (h3 : ∀ i, v (Fin.natAdd (a + b) i) = q (Fin.natAdd a (Fin.natAdd b i)))
    (k : Fin (a + b + c)) : v k = q (finCongr (Nat.add_assoc a b c) k) := by
  induction k using Fin.addCases with
  | left k =>
    induction k using Fin.addCases with
    | left k => exact h1 k
    | right k => exact h2 k
  | right k => exact (h3 k).trans (congrArg q (Fin.ext (Nat.add_assoc a b k).symm))

theorem apply_eq_swap {v : Fin (a + b) → P} {q : Fin (b + a) → P}
    (h1 : ∀ i, v (Fin.castAdd b i) = q (Fin.natAdd b i))
    (h2 : ∀ i, v (Fin.natAdd a i) = q (Fin.castAdd a i)) (k : Fin (a + b)) :
    v k = q (finAddFlip k) := by
  induction k using Fin.addCases with
  | left k => rw [h1, finAddFlip_apply_castAdd]
  | right k => rw [h2, finAddFlip_apply_natAdd]

end Fin

namespace IsUnion

variable {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
  {Z : SurfaceFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem left (h : IsUnion X Y Z i j) : IsEmbedding X Z i := h.1

theorem right (h : IsUnion X Y Z i j) : IsEmbedding Y Z j := h.2.1

theorem mem_range (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (z : Z.carrier) :
    z ∈ range (i b) ∨ z ∈ range (j b) := h.2.2.1 b z

theorem ne (h : IsUnion X Y Z i j) (b : ExtendedSimplex n) (x : X.carrier) (y : Y.carrier) :
    i b x ≠ j b y := h.2.2.2.1 b x y

theorem incoming_left (h : IsUnion X Y Z i j) (k : Fin α.numOpen) (b : ExtendedSimplex n)
    (z : halfAnnulus) : Z.incoming (Fin.castAdd β.numOpen k) b z = i b (X.incoming k b z) :=
  (congrFun (h.2.2.2.2.1 b z) _).trans (Fin.append_left _ _ k)

theorem incoming_right (h : IsUnion X Y Z i j) (k : Fin β.numOpen) (b : ExtendedSimplex n)
    (z : halfAnnulus) : Z.incoming (Fin.natAdd α.numOpen k) b z = j b (Y.incoming k b z) :=
  (congrFun (h.2.2.2.2.1 b z) _).trans (Fin.append_right _ _ k)

theorem outgoing_left (h : IsUnion X Y Z i j) (k : Fin α'.numOpen) (b : ExtendedSimplex n)
    (z : halfAnnulus) : Z.outgoing (Fin.castAdd β'.numOpen k) b z = i b (X.outgoing k b z) :=
  (congrFun (h.2.2.2.2.2 b z) _).trans (Fin.append_left _ _ k)

theorem outgoing_right (h : IsUnion X Y Z i j) (k : Fin β'.numOpen) (b : ExtendedSimplex n)
    (z : halfAnnulus) : Z.outgoing (Fin.natAdd α'.numOpen k) b z = j b (Y.outgoing k b z) :=
  (congrFun (h.2.2.2.2.2 b z) _).trans (Fin.append_right _ _ k)

/-- The unions of isomorphic surfaces are isomorphic. -/
theorem exists_isIso (h : IsUnion X Y Z i j) {X' : SurfaceFamily α α' n}
    {Y' : SurfaceFamily β β' n} {Z' : SurfaceFamily (α.union β) (α'.union β') n}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier} (h' : IsUnion X' Y' Z' i' j')
    {φ : ExtendedSimplex n → X.carrier → X'.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Y'.carrier} (hφ : IsIso X X' φ) (hψ : IsIso Y Y' ψ) :
    ∃ χ, IsIso Z Z' χ ∧ (∀ b x, χ b (i b x) = i' b (φ b x)) ∧
      ∀ b y, χ b (j b y) = j' b (ψ b y) := by
  refine hφ.exists_desc hψ h.left h.right h.mem_range h'.left h'.right h'.mem_range
    (fun b x y => iff_of_false (h.ne b x y) (h'.ne b _ _)) (fun k b z => ?_) fun k b z => ?_
  · induction k using Fin.addCases with
    | left k => exact .inl ⟨_, (h.incoming_left k b z).symm,
        (by rw [hφ.incoming, ← h'.incoming_left])⟩
    | right k => exact .inr ⟨_, (h.incoming_right k b z).symm,
        (by rw [hψ.incoming, ← h'.incoming_right])⟩
  · induction k using Fin.addCases with
    | left k => exact .inl ⟨_, (h.outgoing_left k b z).symm,
        (by rw [hφ.outgoing, ← h'.outgoing_left])⟩
    | right k => exact .inr ⟨_, (h.outgoing_right k b z).symm,
        (by rw [hψ.outgoing, ← h'.outgoing_right])⟩

/-- A surface covered by disjoint images of `X` and `Y` that has their collars is their union. -/
theorem of_collars (hi : IsEmbedding X Z i) (hj : IsEmbedding Y Z j)
    (hij : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) (hne : ∀ b x y, i b x ≠ j b y)
    (h1 : ∀ k b z, Z.incoming (Fin.castAdd β.numOpen k) b z = i b (X.incoming k b z))
    (h2 : ∀ k b z, Z.incoming (Fin.natAdd α.numOpen k) b z = j b (Y.incoming k b z))
    (h3 : ∀ k b z, Z.outgoing (Fin.castAdd β'.numOpen k) b z = i b (X.outgoing k b z))
    (h4 : ∀ k b z, Z.outgoing (Fin.natAdd α'.numOpen k) b z = j b (Y.outgoing k b z)) :
    IsUnion X Y Z i j := by
  refine ⟨hi, hj, hij, hne, fun b z => funext fun k => ?_, fun b z => funext fun k => ?_⟩
  · induction k using Fin.addCases with
    | left k => exact (h1 k b z).trans (Fin.append_left (fun k => i b (X.incoming k b z)) _ k).symm
    | right k =>
      exact (h2 k b z).trans (Fin.append_right _ (fun k => j b (Y.incoming k b z)) k).symm
  · induction k using Fin.addCases with
    | left k => exact (h3 k b z).trans (Fin.append_left (fun k => i b (X.outgoing k b z)) _ k).symm
    | right k =>
      exact (h4 k b z).trans (Fin.append_right _ (fun k => j b (Y.outgoing k b z)) k).symm

/-- The points of the first surface in the outgoing collars of a union. -/
theorem outgoing_eq_left_iff (h : IsUnion X Y Z i j) {k : Fin (α'.union β').numOpen}
    {b : ExtendedSimplex n} {z : halfAnnulus} {x : X.carrier} : Z.outgoing k b z = i b x ↔
      ∃ l : Fin α'.numOpen, k = Fin.castAdd β'.numOpen l ∧ X.outgoing l b z = x := by
  constructor
  · intro hx
    induction k using Fin.addCases with
    | left k => exact ⟨k, rfl, h.left.injective b ((h.outgoing_left k b z).symm.trans hx)⟩
    | right k => exact (h.ne b _ _ (hx.symm.trans (h.outgoing_right k b z))).elim
  · rintro ⟨l, rfl, rfl⟩
    exact h.outgoing_left l b z

/-- The points of the second surface in the outgoing collars of a union. -/
theorem outgoing_eq_right_iff (h : IsUnion X Y Z i j) {k : Fin (α'.union β').numOpen}
    {b : ExtendedSimplex n} {z : halfAnnulus} {y : Y.carrier} : Z.outgoing k b z = j b y ↔
      ∃ l : Fin β'.numOpen, k = Fin.natAdd α'.numOpen l ∧ Y.outgoing l b z = y := by
  constructor
  · intro hy
    induction k using Fin.addCases with
    | left k => exact (h.ne b _ _ ((h.outgoing_left k b z).symm.trans hy)).elim
    | right k => exact ⟨k, rfl, h.right.injective b ((h.outgoing_right k b z).symm.trans hy)⟩
  · rintro ⟨l, rfl, rfl⟩
    exact h.outgoing_right l b z

/-- Unions of composites are composites of unions: a surface glued from the union of `X` and `Y` and
the one of `X'` and `Y'` is the union of a surface glued from `X` and `X'` and one glued from `Y`
and `Y'`. -/
theorem interchange {X' : SurfaceFamily α' α'' n} {Y' : SurfaceFamily β' β'' n}
    {Z' : SurfaceFamily (α'.union β') (α''.union β'') n}
    {i' : ExtendedSimplex n → X'.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y'.carrier → Z'.carrier}
    {T : SurfaceFamily (α.union β) (α''.union β'') n}
    {k : ExtendedSimplex n → Z.carrier → T.carrier}
    {k' : ExtendedSimplex n → Z'.carrier → T.carrier} {V : SurfaceFamily α α'' n}
    {p : ExtendedSimplex n → X.carrier → V.carrier}
    {p' : ExtendedSimplex n → X'.carrier → V.carrier} {W : SurfaceFamily β β'' n}
    {q : ExtendedSimplex n → Y.carrier → W.carrier}
    {q' : ExtendedSimplex n → Y'.carrier → W.carrier} (h : IsUnion X Y Z i j)
    (h' : IsUnion X' Y' Z' i' j') (hT : IsComposite Z Z' T k k') (hV : IsComposite X X' V p p')
    (hW : IsComposite Y Y' W q q') :
    ∃ r s, IsUnion V W T r s ∧ (∀ b x, r b (p b x) = k b (i b x)) ∧
      (∀ b x, r b (p' b x) = k' b (i' b x)) ∧ (∀ b y, s b (q b y) = k b (j b y)) ∧
      ∀ b y, s b (q' b y) = k' b (j' b y) := by
  obtain ⟨r, hr, r1, r2⟩ := hV.left.exists_desc hV.right hV.mem_range (hT.left.comp h.left)
    (hT.right.comp h'.left) fun b x y => by
      rw [hV.eq_iff, comp_apply, comp_apply, hT.eq_iff]
      constructor
      · rintro ⟨c, z, rfl, rfl⟩
        exact ⟨_, z, h.outgoing_left c b z, h'.incoming_left c b z⟩
      · rintro ⟨c, z, hx, hy⟩
        obtain ⟨c, rfl, rfl⟩ := h.outgoing_eq_left_iff.1 hx
        exact ⟨c, z, rfl, h'.left.injective b ((h'.incoming_left c b z).symm.trans hy)⟩
  obtain ⟨s, hs, s1, s2⟩ := hW.left.exists_desc hW.right hW.mem_range (hT.left.comp h.right)
    (hT.right.comp h'.right) fun b x y => by
      rw [hW.eq_iff, comp_apply, comp_apply, hT.eq_iff]
      constructor
      · rintro ⟨c, z, rfl, rfl⟩
        exact ⟨_, z, h.outgoing_right c b z, h'.incoming_right c b z⟩
      · rintro ⟨c, z, hx, hy⟩
        obtain ⟨c, rfl, rfl⟩ := h.outgoing_eq_right_iff.1 hx
        exact ⟨c, z, rfl, h'.right.injective b ((h'.incoming_right c b z).symm.trans hy)⟩
  refine ⟨r, s, of_collars hr hs (fun b t => ?_) (fun b v w => ?_) (fun c b z => ?_)
    (fun c b z => ?_) (fun c b z => ?_) fun c b z => ?_, r1, r2, s1, s2⟩
  · rcases hT.mem_range b t with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨_, r1 b x⟩
      · exact .inr ⟨_, s1 b y⟩
    · rcases h'.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨_, r2 b x⟩
      · exact .inr ⟨_, s2 b y⟩
  · rcases hV.mem_range b v with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [r1, s1]
      exact (hT.left.injective b).ne (h.ne b x y)
    · rw [r1, s2]
      intro e
      obtain ⟨c, z, hx, hy⟩ := (hT.eq_iff b _ _).1 e
      obtain ⟨c, rfl, -⟩ := h.outgoing_eq_left_iff.1 hx
      exact h'.ne b _ y ((h'.incoming_left c b z).symm.trans hy)
    · rw [r2, s1]
      intro e
      obtain ⟨c, z, hx, hy⟩ := (hT.eq_iff b _ _).1 e.symm
      obtain ⟨c, rfl, -⟩ := h.outgoing_eq_right_iff.1 hx
      exact h'.ne b x _ (hy.symm.trans (h'.incoming_right c b z))
    · rw [r2, s2]
      exact (hT.right.injective b).ne (h'.ne b x y)
  · refine (hT.incoming _ b z).trans ((congrArg (k b) (h.incoming_left c b z)).trans ?_)
    rw [hV.incoming, r1, comp_apply]
  · refine (hT.incoming _ b z).trans ((congrArg (k b) (h.incoming_right c b z)).trans ?_)
    rw [hW.incoming, s1, comp_apply]
  · refine (hT.outgoing _ b z).trans ((congrArg (k' b) (h'.outgoing_left c b z)).trans ?_)
    rw [hV.outgoing, r2, comp_apply]
  · refine (hT.outgoing _ b z).trans ((congrArg (k' b) (h'.outgoing_right c b z)).trans ?_)
    rw [hW.outgoing, s2, comp_apply]

/-- Unions are associative up to strips that rebracket the boundaries. -/
theorem assoc {U : SurfaceFamily γ γ' n}
    {V : SurfaceFamily ((α.union β).union γ) ((α'.union β').union γ') n}
    {k : ExtendedSimplex n → Z.carrier → V.carrier} {l : ExtendedSimplex n → U.carrier → V.carrier}
    {A : SurfaceFamily ((α'.union β').union γ') (α'.union (β'.union γ')) n}
    {T : SurfaceFamily ((α.union β).union γ) (α'.union (β'.union γ')) n}
    {p : ExtendedSimplex n → V.carrier → T.carrier} {q : ExtendedSimplex n → A.carrier → T.carrier}
    {W : SurfaceFamily (β.union γ) (β'.union γ') n}
    {r : ExtendedSimplex n → Y.carrier → W.carrier} {s : ExtendedSimplex n → U.carrier → W.carrier}
    {Q : SurfaceFamily (α.union (β.union γ)) (α'.union (β'.union γ')) n}
    {f : ExtendedSimplex n → X.carrier → Q.carrier} {g : ExtendedSimplex n → W.carrier → Q.carrier}
    {B : SurfaceFamily ((α.union β).union γ) (α.union (β.union γ)) n} (h : IsUnion X Y Z i j)
    (hV : IsUnion Z U V k l) (hA : IsStrip (BoundaryIso.assoc α' β' γ') A)
    (hT : IsComposite V A T p q) (hW : IsUnion Y U W r s) (hQ : IsUnion X W Q f g)
    (hB : IsStrip (BoundaryIso.assoc α β γ) B) :
    ∃ v m, IsComposite B Q T v m ∧ (∀ b x, m b (f b x) = p b (k b (i b x))) ∧
      (∀ b y, m b (g b (r b y)) = p b (k b (j b y))) ∧
      ∀ b u, m b (g b (s b u)) = p b (l b u) := by
  obtain ⟨g', hg', g1, g2⟩ := hW.left.exists_desc hW.right hW.mem_range
    (hT.left.comp (hV.left.comp h.right)) (hT.left.comp hV.right) fun b y u =>
      iff_of_false (hW.ne b y u) ((hT.left.injective b).ne (hV.ne b _ u))
  obtain ⟨m, hm, m1, m2⟩ := hQ.left.exists_desc hQ.right hQ.mem_range
    (hT.left.comp (hV.left.comp h.left)) hg' fun b x w => by
      refine iff_of_false (hQ.ne b x w) fun e => ?_
      rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨u, rfl⟩
      · rw [g1] at e
        exact h.ne b x y (hV.left.injective b (hT.left.injective b e))
      · rw [g2] at e
        exact hV.ne b _ u (hT.left.injective b e)
  have hs : ∀ b, Surjective (m b) := fun b t => by
    obtain ⟨v, rfl⟩ := hA.surjective_left hT b t
    rcases hV.mem_range b v with ⟨z, rfl⟩ | ⟨u, rfl⟩
    · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨_, m1 b x⟩
      · exact ⟨_, (m2 b _).trans (g1 b y)⟩
    · exact ⟨_, (m2 b _).trans (g2 b u)⟩
  suffices h' : ∃ v, IsComposite B Q T v m by
    obtain ⟨v, hv⟩ := h'
    exact ⟨v, m, hv, m1, fun b y => (m2 b _).trans (g1 b y), fun b u => (m2 b _).trans (g2 b u)⟩
  refine hB.exists_isComposite_left hm hs (fun c b z => (hT.incoming c b z).trans ?_)
    fun c b z => ?_
  · refine apply_eq_assoc (v := fun c => p b (V.incoming c b z))
      (q := fun c => m b (Q.incoming c b z)) (fun c => ?_) (fun c => ?_) (fun c => ?_) c
    · exact (congrArg (p b) ((hV.incoming_left _ b z).trans (congrArg (k b)
        (h.incoming_left c b z)))).trans ((m1 b _).symm.trans
          (congrArg (m b) (hQ.incoming_left c b z).symm))
    · exact (congrArg (p b) ((hV.incoming_left _ b z).trans (congrArg (k b)
        (h.incoming_right c b z)))).trans (((m2 b _).trans (g1 b _)).symm.trans (congrArg (m b)
          ((hQ.incoming_right _ b z).trans (congrArg (g b) (hW.incoming_left c b z))).symm))
    · exact (congrArg (p b) (hV.incoming_right c b z)).trans (((m2 b _).trans (g2 b _)).symm.trans
        (congrArg (m b) ((hQ.incoming_right _ b z).trans
          (congrArg (g b) (hW.incoming_right c b z))).symm))
  · obtain ⟨c, rfl⟩ := (BoundaryIso.assoc α' β' γ').intervals.surjective c
    refine (hA.outgoing_eq hT c b z).trans ?_
    refine apply_eq_assoc (v := fun c => p b (V.outgoing c b z))
      (q := fun c => m b (Q.outgoing c b z)) (fun c => ?_) (fun c => ?_) (fun c => ?_) c
    · exact (congrArg (p b) ((hV.outgoing_left _ b z).trans (congrArg (k b)
        (h.outgoing_left c b z)))).trans ((m1 b _).symm.trans
          (congrArg (m b) (hQ.outgoing_left c b z).symm))
    · exact (congrArg (p b) ((hV.outgoing_left _ b z).trans (congrArg (k b)
        (h.outgoing_right c b z)))).trans (((m2 b _).trans (g1 b _)).symm.trans (congrArg (m b)
          ((hQ.outgoing_right _ b z).trans (congrArg (g b) (hW.outgoing_left c b z))).symm))
    · exact (congrArg (p b) (hV.outgoing_right c b z)).trans (((m2 b _).trans (g2 b _)).symm.trans
        (congrArg (m b) ((hQ.outgoing_right _ b z).trans
          (congrArg (g b) (hW.outgoing_right c b z))).symm))

/-- Unions can be exchanged up to strips that exchange the boundaries. -/
theorem swap {A : SurfaceFamily (α'.union β') (β'.union α') n}
    {T : SurfaceFamily (α.union β) (β'.union α') n} {p : ExtendedSimplex n → Z.carrier → T.carrier}
    {q : ExtendedSimplex n → A.carrier → T.carrier} {Q : SurfaceFamily (β.union α) (β'.union α') n}
    {f : ExtendedSimplex n → Y.carrier → Q.carrier} {g : ExtendedSimplex n → X.carrier → Q.carrier}
    {B : SurfaceFamily (α.union β) (β.union α) n} (h : IsUnion X Y Z i j)
    (hA : IsStrip (BoundaryIso.swap α' β') A) (hT : IsComposite Z A T p q) (hQ : IsUnion Y X Q f g)
    (hB : IsStrip (BoundaryIso.swap α β) B) :
    ∃ v m, IsComposite B Q T v m ∧ (∀ b y, m b (f b y) = p b (j b y)) ∧
      ∀ b x, m b (g b x) = p b (i b x) := by
  obtain ⟨m, hm, m1, m2⟩ := hQ.left.exists_desc hQ.right hQ.mem_range (hT.left.comp h.right)
    (hT.left.comp h.left) fun b y x =>
      iff_of_false (hQ.ne b y x) ((hT.left.injective b).ne (h.ne b x y).symm)
  have hs : ∀ b, Surjective (m b) := fun b t => by
    obtain ⟨z, rfl⟩ := hA.surjective_left hT b t
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, m2 b x⟩
    · exact ⟨_, m1 b y⟩
  suffices h' : ∃ v, IsComposite B Q T v m by
    obtain ⟨v, hv⟩ := h'
    exact ⟨v, m, hv, m1, m2⟩
  refine hB.exists_isComposite_left hm hs (fun c b z => (hT.incoming c b z).trans ?_)
    fun c b z => ?_
  · refine apply_eq_swap (v := fun c => p b (Z.incoming c b z))
      (q := fun c => m b (Q.incoming c b z)) (fun c => ?_) (fun c => ?_) c
    · exact (congrArg (p b) (h.incoming_left c b z)).trans ((m2 b _).symm.trans
        (congrArg (m b) (hQ.incoming_right c b z).symm))
    · exact (congrArg (p b) (h.incoming_right c b z)).trans ((m1 b _).symm.trans
        (congrArg (m b) (hQ.incoming_left c b z).symm))
  · obtain ⟨c, rfl⟩ := (BoundaryIso.swap α' β').intervals.surjective c
    refine (hA.outgoing_eq hT c b z).trans ?_
    refine apply_eq_swap (v := fun c => p b (Z.outgoing c b z))
      (q := fun c => m b (Q.outgoing c b z)) (fun c => ?_) (fun c => ?_) c
    · exact (congrArg (p b) (h.outgoing_left c b z)).trans ((m2 b _).symm.trans
        (congrArg (m b) (hQ.outgoing_right c b z).symm))
    · exact (congrArg (p b) (h.outgoing_right c b z)).trans ((m1 b _).symm.trans
        (congrArg (m b) (hQ.outgoing_left c b z).symm))

/-- The union with the empty surface is the surface, up to strips that renumber the boundaries. -/
theorem empty {α β : OpenBoundary L}
    {O : SurfaceFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 n}
    {X : SurfaceFamily α.1 β.1 n}
    {Z : SurfaceFamily ((OpenBoundary.empty L).union α).1 ((OpenBoundary.empty L).union β).1 n}
    {i : ExtendedSimplex n → O.carrier → Z.carrier} {j : ExtendedSimplex n → X.carrier → Z.carrier}
    {A : SurfaceFamily ((OpenBoundary.empty L).union β).1 β.1 n}
    {T : SurfaceFamily ((OpenBoundary.empty L).union α).1 β.1 n}
    {p : ExtendedSimplex n → Z.carrier → T.carrier} {q : ExtendedSimplex n → A.carrier → T.carrier}
    {B : SurfaceFamily ((OpenBoundary.empty L).union α).1 α.1 n}
    {e : BoundaryIso (OpenBoundary.empty L).1 (OpenBoundary.empty L).1} (hO : IsStrip e O)
    (h : IsUnion O X Z i j) (hA : IsStrip β.emptyUnion A) (hT : IsComposite Z A T p q)
    (hB : IsStrip α.emptyUnion B) : ∃ v, IsComposite B X T v fun b => p b ∘ j b := by
  refine hB.exists_isComposite_left (hT.left.comp h.right) (fun b t => ?_) (fun c b z => ?_)
    fun c b z => ?_
  · obtain ⟨z, rfl⟩ := hA.surjective_left hT b t
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (hO.exists_eq b x).choose.elim0
    · exact ⟨y, rfl⟩
  · refine (hT.incoming c b z).trans (congrArg (p b) ?_)
    induction c using Fin.addCases with
    | left c => exact c.elim0
    | right c =>
      refine (h.incoming_right c b z).trans
        (congrArg (fun c => j b (X.incoming c b z)) (Fin.ext ?_))
      exact (Nat.zero_add _).symm
  · obtain ⟨c, rfl⟩ := β.emptyUnion.intervals.surjective c
    refine (hA.outgoing_eq hT c b z).trans (congrArg (p b) ?_)
    induction c using Fin.addCases with
    | left c => exact c.elim0
    | right c =>
      refine (h.outgoing_right c b z).trans
        (congrArg (fun c => j b (X.outgoing c b z)) (Fin.ext ?_))
      exact (Nat.zero_add _).symm

/-- Unions of strips are strips. -/
theorem isStrip {e : BoundaryIso α α'} {f : BoundaryIso β β'} (h : IsUnion X Y Z i j)
    (hX : IsStrip e X) (hY : IsStrip f Y) : IsStrip (e.union f) Z := by
  refine ⟨fun k b z => ?_, fun b z => ?_⟩
  · induction k using Fin.addCases with
    | left k =>
      rw [BoundaryIso.union_intervals_castAdd, h.outgoing_left, hX.outgoing, ← h.incoming_left]
    | right k =>
      rw [BoundaryIso.union_intervals_natAdd, h.outgoing_right, hY.outgoing, ← h.incoming_right]
  · rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨k, w, rfl⟩ := hX.exists_eq b x
      exact ⟨_, w, h.incoming_left k b w⟩
    · obtain ⟨k, w, rfl⟩ := hY.exists_eq b y
      exact ⟨_, w, h.incoming_right k b w⟩

end IsUnion

end StatementNotions.OpenModuli.SurfaceFamily
