/-
Surfaces glued along one open boundary in composites.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Polygon
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Theory

/-!
# Gluing along one open boundary

Strips glued to a polygon renumber its sides. A surface with one outgoing boundary that is fed into
another one is glued to it along one open boundary, and so are a surface without incoming and one
without outgoing boundaries in a zigzag.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.isGluedAt`: feeding a surface into another one.
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.isGluedAt_zigzag`: the zigzag.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' γ δ : OpenClosedBoundary L} {n : ℕ} {V : Type*}

section Strips

variable {S : SurfaceFamily α α' n}

/-- A thin strip is a polygon with two sides. -/
theorem IsStrip.isPolygon {e : BoundaryIso α α'} (h : IsStrip e S) (k : Fin α.numOpen)
    (hk : ∀ l, l = k) : S.IsPolygon fun _ s => s := by
  refine ⟨?_, fun {i j s s'} hs => ?_⟩
  · let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    refine (((S.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding
      b).isEmbedding.toHomeomorphOfSurjective fun x => ?_).symm.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨l, hl⟩ := h.2 b x
    exact hk l ▸ hl
  · have h1 : ∀ i, S.side i s = S.side (.inl k) s := fun i => by
      rcases i with l | l
      · rw [hk l]
      · obtain ⟨l, rfl⟩ := e.intervals.surjective l
        rw [h.side_eq, hk l]
    obtain rfl : s = s' := hs
    rw [h1 i, h1 j]

/-- Gluing strips to the incoming boundaries of a polygon renumbers its sides. -/
theorem IsComposite.isPolygon_right {X : SurfaceFamily α' β n} {Z : SurfaceFamily α β n} {i j}
    {e : BoundaryIso α α'} (h : IsComposite S X Z i j) (hS : IsStrip e S)
    {v : Fin α'.numOpen ⊕ Fin β.numOpen → Bool → V} (hX : X.IsPolygon v) :
    Z.IsPolygon fun k => v (k.map e.intervals id) :=
  hX.of_surjective (h.isPairIso_right hS).isEmbeddingFamily (h.isPairIso_right hS).surjective
    fun k b z => by
      rcases k with k | k
      · exact (h.incoming k b z).trans ((congrArg (i b) (hS.1 k b z)).symm.trans (h.glue _ b z))
      · exact h.outgoing k b z

end Strips

/-- Parts of two surfaces that make up a composite are glued along one open boundary if no other
one connects them. -/
theorem IsComposite.isGluedAt {U : SurfaceFamily α β n} {W : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i j} (h : IsComposite U W Z i j) {X : SurfaceFamily α' β' n}
    {Y : SurfaceFamily α'' β'' n} {p : ExtendedSimplex n → X.carrier → U.carrier}
    {q : ExtendedSimplex n → Y.carrier → W.carrier} (hp : IsEmbeddingFamily p)
    (hq : IsEmbeddingFamily q) {x₀ : Fin α'.numOpen ⊕ Fin β'.numOpen}
    {y₀ : Fin α''.numOpen ⊕ Fin β''.numOpen} {f : Fin α.numOpen ⊕ Fin γ.numOpen →
      (Fin α'.numOpen ⊕ Fin β'.numOpen) ⊕ (Fin α''.numOpen ⊕ Fin β''.numOpen)}
    (hU : ∀ b u, u ∈ range (p b) ∨ ∃ k z, U.outgoing k b z = u ∧ W.incoming k b z ∈ range (q b))
    (hW : ∀ b w, w ∈ range (q b) ∨ ∃ k z, W.incoming k b z = w ∧ U.outgoing k b z ∈ range (p b))
    (k₀ : Fin β.numOpen) (hX : ∀ b z, U.outgoing k₀ b z = p b ((X.collarStrip b x₀).toFun z))
    (hY : ∀ b z, W.incoming k₀ b z = q b ((Y.collarStrip b y₀).toFun z))
    (h₀ : ∀ k b z, U.outgoing k b z ∈ range (p b) → W.incoming k b z ∈ range (q b) → k = k₀)
    (hf : ∀ e b z, (Z.collarStrip b e).toFun z = (f e).elim
      (fun k => i b (p b ((X.collarStrip b k).toFun z)))
        fun k => j b (q b ((Y.collarStrip b k).toFun z)))
    (hf' : ∀ k, k ≠ .inl x₀ → k ≠ .inr y₀ → ∃ e, f e = k) :
    IsGluedAt X Y Z (fun b x => i b (p b x)) (fun b y => j b (q b y)) x₀ y₀ f where
  left := h.left.isEmbeddingFamily.comp hp
  right := h.right.isEmbeddingFamily.comp hq
  mem_range b z := by
    rcases h.mem_range b z with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases hU b u with ⟨x, rfl⟩ | ⟨k, z, rfl, y, hy⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨y, (congrArg (j b) hy).trans (h.glue k b z).symm⟩
    · rcases hW b w with ⟨y, rfl⟩ | ⟨k, z, rfl, x, hx⟩
      · exact .inr ⟨y, rfl⟩
      · exact .inl ⟨x, (congrArg (i b) hx).trans (h.glue k b z)⟩
  eq_iff b x y := by
    rw [h.eq_iff]
    constructor
    · rintro ⟨k, z, hx, hy⟩
      obtain rfl := h₀ k b z ⟨x, hx.symm⟩ ⟨y, hy.symm⟩
      exact ⟨z, hp.injective b ((hX b z).symm.trans hx), hq.injective b ((hY b z).symm.trans hy)⟩
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨k₀, z, hX b z, hY b z⟩
  collarStrip b e z := hf e b z
  exists_eq := hf'

section Union

variable {S : SurfaceFamily γ γ n} {X : SurfaceFamily α β n}
  {U : SurfaceFamily (γ.union α) (γ.union β) n} {i₁ j₁}

/-- The points of the strips beside a surface. -/
theorem IsUnion.mem_range_or_strip (h : IsUnion S X U i₁ j₁) (hS : IsStrip (.refl γ) S)
    (b : ExtendedSimplex n) (u : U.carrier) : u ∈ range (j₁ b) ∨ ∃ (k : Fin γ.numOpen) (z : _),
      U.outgoing (Fin.castAdd β.numOpen k) b z = u ∧
        U.incoming (Fin.castAdd α.numOpen k) b z = u := by
  rcases h.mem_range b u with ⟨s, rfl⟩ | hu
  · obtain ⟨k, z, rfl⟩ := hS.2 b s
    exact .inr ⟨k, z, (h.outgoing_left k b z).trans (congrArg (i₁ b) (hS.1 k b z)),
      h.incoming_left k b z⟩
  · exact .inl hu

variable (α β γ δ) in
/-- The open boundaries of a surface glued from one from `α` to `β` and one from `γ ∪ β` to `δ`. -/
def fedEnds : Fin (γ.union α).numOpen ⊕ Fin δ.numOpen →
    (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin (γ.union β).numOpen ⊕ Fin δ.numOpen)
  | .inl k => if h : k.val < γ.numOpen then .inr (.inl ⟨k, h.trans_le (Nat.le_add_right _ _)⟩)
    else .inl (.inl ⟨k - γ.numOpen, by have : k.val < γ.numOpen + α.numOpen := k.2; omega⟩)
  | .inr k => .inr (.inr k)

/-- The boundaries beside the surface that is fed in. -/
theorem fedEnds_castAdd (k : Fin γ.numOpen) : fedEnds α β γ δ (.inl (Fin.castAdd α.numOpen k)) =
    .inr (.inl (Fin.castAdd β.numOpen k)) :=
  dif_pos k.2

/-- The incoming boundaries of the surface that is fed in. -/
theorem fedEnds_natAdd (k : Fin α.numOpen) :
    fedEnds α β γ δ (.inl (Fin.natAdd γ.numOpen k)) = .inl (.inl k) :=
  (dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans
    (congrArg _ (congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))))

/-- A surface with one outgoing boundary, fed into the last incoming boundary of another one. -/
theorem IsUnion.isGluedAt (h : IsUnion S X U i₁ j₁) (hS : IsStrip (.refl γ) S)
    {Y : SurfaceFamily (γ.union β) δ n} {Z : SurfaceFamily (γ.union α) δ n} {i j}
    (h' : IsComposite U Y Z i j) (o : Fin β.numOpen) (ho : ∀ k, k = o) :
    IsGluedAt X Y Z (fun b x => i b (j₁ b x)) j (.inr o) (.inl (Fin.natAdd γ.numOpen o))
      (fedEnds α β γ δ) := by
  refine h'.isGluedAt h.right.isEmbeddingFamily (.refl Y.carrier) (fun b u => ?_)
    (fun b w => .inl ⟨w, rfl⟩) (Fin.natAdd γ.numOpen o) (h.outgoing_right o) (fun _ _ => rfl)
    (fun k b z hk _ => ?_) (fun e b z => ?_) fun k hk hk' => ?_
  · exact (h.mem_range_or_strip hS b u).imp_right fun ⟨k, z, hk, _⟩ => ⟨_, z, hk, _, rfl⟩
  · obtain ⟨x, hx⟩ := hk
    obtain ⟨l, rfl, -⟩ := h.outgoing_eq_right_iff.1 hx.symm
    rw [ho l]
  · rcases e with e | e
    · refine (h'.incoming e b z).trans ?_
      induction e using Fin.addCases with
      | left k =>
        have h1 := (h.outgoing_left k b z).trans (congrArg (i₁ b) (hS.1 k b z))
        rw [fedEnds_castAdd, h.incoming_left]
        exact (congrArg (i b) h1).symm.trans (h'.glue _ b z)
      | right k =>
        rw [fedEnds_natAdd, h.incoming_right]
        rfl
    · exact h'.outgoing e b z
  · rcases k with (k | k) | (k | k)
    · exact ⟨_, fedEnds_natAdd k⟩
    · exact absurd (by rw [ho k]) hk
    · induction k using Fin.addCases with
      | left k => exact ⟨_, fedEnds_castAdd k⟩
      | right k => exact absurd (by rw [ho k]) hk'
    · exact ⟨.inr k, rfl⟩

/-- A surface without incoming boundaries and one without outgoing boundaries, beside strips and
glued along one open boundary, while the strips lengthen the two other ones. -/
theorem IsUnion.isGluedAt_zigzag (h : IsUnion S X U i₁ j₁) (hS : IsStrip (.refl γ) S)
    {S' : SurfaceFamily δ δ n} {Y : SurfaceFamily α' β' n}
    {U' : SurfaceFamily (δ.union α') (δ.union β') n} {i₂ j₂} (h' : IsUnion S' Y U' i₂ j₂)
    (hS' : IsStrip (.refl δ) S') {e : BoundaryIso (γ.union β) (δ.union α')}
    {R : SurfaceFamily (γ.union β) (δ.union α') n} (hR : IsStrip e R)
    {W : SurfaceFamily (γ.union β) (δ.union β') n} {i₃ j₃} (h₃ : IsComposite R U' W i₃ j₃)
    {Z : SurfaceFamily (γ.union α) (δ.union β') n} {i j} (h₄ : IsComposite U W Z i j)
    {c : Fin γ.numOpen} {d : Fin δ.numOpen} {o p : Fin β.numOpen} {o' p' : Fin α'.numOpen}
    (hc : ∀ k : Fin (γ.union α).numOpen, k = Fin.castAdd α.numOpen c)
    (hd : ∀ k : Fin (δ.union β').numOpen, k = Fin.castAdd β'.numOpen d)
    (hβ : ∀ k, k = o ∨ k = p) (hα' : ∀ k, k = o' ∨ k = p')
    (hcp : e.intervals (Fin.castAdd β.numOpen c) = Fin.natAdd δ.numOpen p')
    (hdp : e.intervals (Fin.natAdd γ.numOpen p) = Fin.castAdd α'.numOpen d)
    (ho : e.intervals (Fin.natAdd γ.numOpen o) = Fin.natAdd δ.numOpen o') :
    IsGluedAt X Y Z (fun b x => i b (j₁ b x)) (fun b y => j b (j₃ b (j₂ b y))) (.inr o) (.inl o')
      (Sum.elim (fun _ => .inr (.inl p')) fun _ => .inl (.inr p)) := by
  have h5 : ∀ k b z, W.incoming k b z = j₃ b (U'.incoming (e.intervals k) b z) := fun k b z =>
    (h₃.incoming k b z).trans ((congrArg (i₃ b) (hR.1 k b z)).symm.trans (h₃.glue _ b z))
  have h6 : ∀ k l b z, e.intervals k = Fin.natAdd δ.numOpen l →
      W.incoming k b z = j₃ b (j₂ b (Y.incoming l b z)) := fun k l b z hk =>
    (h5 k b z).trans (congrArg (j₃ b) (hk ▸ h'.incoming_right l b z))
  have h7 : ∀ b z, W.incoming (Fin.natAdd γ.numOpen p) b z =
      j₃ b (U'.incoming (Fin.castAdd α'.numOpen d) b z) := fun b z => (h5 _ b z).trans (hdp ▸ rfl)
  have hc' : ∀ k, k = c := fun k => Fin.ext (congrArg Fin.val (hc (Fin.castAdd α.numOpen k)) :)
  have hd' : ∀ k, k = d := fun k => Fin.ext (congrArg Fin.val (hd (Fin.castAdd β'.numOpen k)) :)
  refine h₄.isGluedAt h.right.isEmbeddingFamily
    (h₃.right.isEmbeddingFamily.comp h'.right.isEmbeddingFamily) (fun b u => ?_) (fun b w => ?_)
    (Fin.natAdd γ.numOpen o) (h.outgoing_right o) (fun b z => h6 _ _ b z ho)
    (fun k b z hk hk' => ?_) (fun k b z => ?_) fun k hk hk' => ?_
  · exact (h.mem_range_or_strip hS b u).imp_right fun ⟨k, z, hk, _⟩ =>
      ⟨_, z, hk, _, (h6 _ _ b z (hc' k ▸ hcp)).symm⟩
  · obtain ⟨u, rfl⟩ := (h₃.isPairIso_right hR).surjective b w
    rcases h'.mem_range_or_strip hS' b u with ⟨y, rfl⟩ | ⟨k, z, _, hk⟩
    · exact .inl ⟨y, rfl⟩
    · obtain rfl := hd' k
      exact .inr ⟨_, z, (h7 b z).trans (congrArg (j₃ b) hk), _, (h.outgoing_right p b z).symm⟩
  · obtain ⟨x, hx⟩ := hk
    obtain ⟨y, hy⟩ := hk'
    obtain ⟨l, rfl, -⟩ := h.outgoing_eq_right_iff.1 hx.symm
    rcases hβ l with rfl | rfl
    · rfl
    · exact (h'.ne b _ _ ((h'.incoming_left d b z).symm.trans
        (h₃.right.injective b (hy.trans (h7 b z))).symm)).elim
  · rcases k with k | k
    · obtain rfl := hc k
      have h1 := (h.incoming_left c b z).trans
        ((congrArg (i₁ b) (hS.1 c b z)).symm.trans (h.outgoing_left c b z).symm)
      exact (h₄.incoming _ b z).trans ((congrArg (i b) h1).trans ((h₄.glue _ b z).trans
        (congrArg (j b) (h6 _ _ b z hcp))))
    · obtain rfl := hd k
      have h1 := (h'.outgoing_left d b z).trans
        ((congrArg (i₂ b) (hS'.1 d b z)).trans (h'.incoming_left d b z).symm)
      exact (h₄.outgoing _ b z).trans ((congrArg (j b) ((h₃.outgoing _ b z).trans
        ((congrArg (j₃ b) h1).trans (h7 b z).symm))).trans ((h₄.glue _ b z).symm.trans
          (congrArg (i b) (h.outgoing_right p b z))))
  · rcases k with (k | k) | (k | k)
    · have h1 : γ.numOpen + k = c := congrArg Fin.val (hc (Fin.natAdd _ k))
      omega
    · obtain rfl := (hβ k).resolve_left (by rintro rfl; exact hk rfl)
      exact ⟨.inr (Fin.castAdd β'.numOpen d), rfl⟩
    · obtain rfl := (hα' k).resolve_left (by rintro rfl; exact hk' rfl)
      exact ⟨.inl (Fin.castAdd α.numOpen c), rfl⟩
    · have h1 : δ.numOpen + k = d := congrArg Fin.val (hd (Fin.natAdd _ k))
      omega

end Union

end StatementNotions.OpenModuli.SurfaceFamily
