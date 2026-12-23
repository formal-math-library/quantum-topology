/-
Surfaces with open and closed boundaries that consist of two pieces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Isomorphisms
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.UnionExists

/-!
# Surfaces that consist of two pieces

A surface that is glued from two pieces, or their disjoint union, is determined by them up to
isomorphism.

## Main results

* `StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.exists_isIso`
* `StatementNotions.OpenModuli.OpenClosedFamily.IsComposite.assoc`
* `StatementNotions.OpenModuli.OpenClosedFamily.IsUnion.exists_isIso`
-/

open ChainFactorization Set Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OpenClosedFamily

variable {L : Type u} {α α' β β' γ γ' δ δ' : OpenClosedBoundary L} {n : ℕ}

/-- A map is holomorphic on a piece if it is so after restriction to the piece. -/
theorem IsEmbedding.isHolomorphicAt_of_comp {X : OpenClosedFamily α α' n}
    {Z : OpenClosedFamily β β' n} {Z' : OpenClosedFamily γ γ' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {F : ExtendedSimplex n → Z.carrier → Z'.carrier} (hi : IsEmbedding X Z i)
    (hi' : IsEmbedding X Z' i') (hF : IsEmbeddingFamily F) (h : ∀ b x, F b (i b x) = i' b x)
    (b : ExtendedSimplex n) (x : X.carrier) : IsHolomorphicAt Z Z' F b (i b x) := fun v => by
  obtain rfl : i' = fun b => F b ∘ i b := funext fun b => funext fun x => (h b x).symm
  obtain ⟨v, rfl⟩ := hi.1.1.surjective_mfderiv b x v
  have h1 := mfderiv_comp x (hF.mdifferentiableAt b (i b x)) (hi.1.1.mdifferentiableAt b x)
  have h2 := hi'.2 b x v
  rw [h1] at h2
  exact (congrArg _ (hi.2 b x v)).symm.trans h2

namespace IsEmbedding

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily γ γ' n}

/-- A holomorphic family of open embeddings that keeps labels is an embedding. -/
theorem of_holomorphic {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsEmbeddingFamily φ)
    (hh : ∀ b x, IsHolomorphicAt X Y φ b x)
    (hl : ∀ b (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
      φ b x = y → Y.label y = X.label x) : IsEmbedding X Y φ :=
  ⟨⟨h, fun b x v => ⟨0, 1, one_pos, by rw [zero_smul, zero_add, one_smul]; exact hh b x v⟩, hl⟩, hh⟩

theorem comp {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    {ψ : ExtendedSimplex n → Y.carrier → Z.carrier} (hψ : IsEmbedding Y Z ψ)
    (hφ : IsEmbedding X Y φ) : IsEmbedding X Z fun b => ψ b ∘ φ b := by
  refine of_holomorphic (hψ.1.1.comp hφ.1.1) (fun b x v => ?_) fun b x z h => ?_
  · rw [mfderiv_comp x (hψ.1.1.mdifferentiableAt b _) (hφ.1.1.mdifferentiableAt b x)]
    exact (congrArg _ (hφ.2 b x v)).trans (hψ.2 b _ _)
  · exact (hψ.1.2.2 b ⟨φ b x, (hφ.1.1.mem_boundary_iff b).2 x.2⟩ z h).trans (hφ.1.2.2 b x _ rfl)

/-- Embeddings of the two pieces of a surface that agree on the overlap are the restrictions of one
embedding. -/
theorem exists_desc {Z' : OpenClosedFamily δ δ' n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (hi : IsEmbedding X Z i)
    (hj : IsEmbedding Y Z j) (hij : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b))
    (hi' : IsEmbedding X Z' i') (hj' : IsEmbedding Y Z' j')
    (h : ∀ b x y, i b x = j b y ↔ i' b x = j' b y) :
    ∃ F : ExtendedSimplex n → Z.carrier → Z'.carrier, IsEmbedding Z Z' F ∧
      (∀ b x, F b (i b x) = i' b x) ∧ ∀ b y, F b (j b y) = j' b y := by
  obtain ⟨F, hF, h1, h2⟩ := hi.1.1.exists_desc hj.1.1 hij hi'.1.1 hj'.1.1 h
  refine ⟨F, of_holomorphic hF (fun b z => ?_) fun b ⟨z, hz⟩ w hw => ?_, h1, h2⟩
  · rcases hij b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hi.isHolomorphicAt_of_comp hi' hF h1 b x
    · exact hj.isHolomorphicAt_of_comp hj' hF h2 b y
  · rcases hij b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := (hi.1.1.mem_boundary_iff b).1 hz
      exact (hi'.1.2.2 b ⟨x, hx⟩ w ((h1 b x).symm.trans hw)).trans
        (hi.1.2.2 b ⟨x, hx⟩ ⟨_, hz⟩ rfl).symm
    · have hy := (hj.1.1.mem_boundary_iff b).1 hz
      exact (hj'.1.2.2 b ⟨y, hy⟩ w ((h2 b y).symm.trans hw)).trans
        (hj.1.2.2 b ⟨y, hy⟩ ⟨_, hz⟩ rfl).symm

end IsEmbedding

/-- Surfaces with the same pieces are isomorphic. -/
theorem exists_isIso_of_pieces {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
    {Z Z' : OpenClosedFamily γ γ' n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (hi : IsEmbedding X Z i)
    (hj : IsEmbedding Y Z j) (hij : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b))
    (hi' : IsEmbedding X Z' i') (hj' : IsEmbedding Y Z' j')
    (hij' : ∀ b z, z ∈ range (i' b) ∨ z ∈ range (j' b))
    (h : ∀ b x y, i b x = j b y ↔ i' b x = j' b y)
    (hin : ∀ k b z, (∃ x, i b x = Z.incoming k b z ∧ i' b x = Z'.incoming k b z) ∨
      ∃ y, j b y = Z.incoming k b z ∧ j' b y = Z'.incoming k b z)
    (hout : ∀ k b z, (∃ x, i b x = Z.outgoing k b z ∧ i' b x = Z'.outgoing k b z) ∨
      ∃ y, j b y = Z.outgoing k b z ∧ j' b y = Z'.outgoing k b z) :
    ∃ φ, IsIso Z Z' φ := by
  obtain ⟨F, hF, h1, h2⟩ := hi.exists_desc hj hij hi' hj' h
  refine ⟨F, hF.1, fun b z' => ?_, fun b z _ => hF.2 b z, fun k b z => ?_, fun k b z => ?_⟩
  · rcases hij' b z' with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, h1 b x⟩
    · exact ⟨_, h2 b y⟩
  · obtain ⟨x, hx, hx'⟩ | ⟨y, hy, hy'⟩ := hin k b z
    · rw [← hx, ← hx', h1]
    · rw [← hy, ← hy', h2]
  · obtain ⟨x, hx, hx'⟩ | ⟨y, hy, hy'⟩ := hout k b z
    · rw [← hx, ← hx', h1]
    · rw [← hy, ← hy', h2]

/-- The surfaces glued from two given ones are isomorphic. -/
theorem IsComposite.exists_isIso {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z Z' : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (h : IsComposite X Y Z i j)
    (h' : IsComposite X Y Z' i' j') : ∃ φ, IsIso Z Z' φ :=
  exists_isIso_of_pieces h.left h.right h.mem_range h'.left h'.right h'.mem_range
    (fun b x y => (h.eq_iff b x y).trans (h'.eq_iff b x y).symm)
    (fun k b z => .inl ⟨_, (h.incoming k b z).symm, (h'.incoming k b z).symm⟩)
    fun k b z => .inr ⟨_, (h.outgoing k b z).symm, (h'.outgoing k b z).symm⟩

/-- Gluing is associative: a surface glued from `X` and `Y` first and then `Z` is glued from `X` and
a surface `W` glued from `Y` and `Z`. -/
theorem IsComposite.assoc {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily γ δ n} {V : OpenClosedFamily α γ n} {W : OpenClosedFamily β δ n}
    {T : OpenClosedFamily α δ n} {i : ExtendedSimplex n → X.carrier → V.carrier}
    {j : ExtendedSimplex n → Y.carrier → V.carrier} {k : ExtendedSimplex n → V.carrier → T.carrier}
    {l : ExtendedSimplex n → Z.carrier → T.carrier} {p : ExtendedSimplex n → Y.carrier → W.carrier}
    {q : ExtendedSimplex n → Z.carrier → W.carrier} (h : IsComposite X Y V i j)
    (hT : IsComposite V Z T k l) (hW : IsComposite Y Z W p q) :
    ∃ m, IsComposite X W T (fun b => k b ∘ i b) m ∧ (∀ b y, m b (p b y) = k b (j b y)) ∧
      ∀ b z, m b (q b z) = l b z := by
  have hV (c b u) : i b (X.outgoing c b u) = j b (Y.incoming c b u) :=
    (h.eq_iff b _ _).2 ⟨c, u, rfl, rfl⟩
  have hW' (c b u) : p b (Y.outgoing c b u) = q b (Z.incoming c b u) :=
    (hW.eq_iff b _ _).2 ⟨c, u, rfl, rfl⟩
  obtain ⟨m, hm, h1, h2⟩ := hW.left.exists_desc hW.right hW.mem_range (hT.left.comp h.right)
    hT.right fun b y z => by
      rw [hW.eq_iff, comp_apply, hT.eq_iff]
      refine exists_congr fun c => exists_congr fun u => ?_
      rw [h.outgoing, (h.right.1.1.injective b).eq_iff]
  refine ⟨m, ⟨hT.left.comp h.left, hm, fun b t => ?_, fun b x w => ⟨fun e => ?_, ?_⟩,
    fun _ _ _ => ?_, fun _ _ _ => ?_⟩, h1, h2⟩
  · rcases hT.mem_range b t with ⟨v, rfl⟩ | ⟨z, rfl⟩
    · rcases h.mem_range b v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨p b y, h1 b y⟩
    · exact .inr ⟨q b z, h2 b z⟩
  · rcases hW.mem_range b w with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [h1] at e
      obtain ⟨c, u, hx, hy⟩ := (h.eq_iff b x y).1 (hT.left.1.1.injective b e)
      exact ⟨c, u, hx, by rw [hW.incoming, hy]⟩
    · rw [h2] at e
      obtain ⟨c, u, hx, hz⟩ := (hT.eq_iff b (i b x) z).1 e
      rw [h.outgoing] at hx
      obtain ⟨c', u', hx', hy⟩ := (h.eq_iff b x _).1 hx.symm
      exact ⟨c', u', hx', by rw [hW.incoming, hy, hW', hz]⟩
  · rintro ⟨c, u, rfl, rfl⟩
    rw [hW.incoming, h1, comp_apply, comp_apply, hV]
  · rw [hT.incoming, h.incoming]
    rfl
  · rw [hT.outgoing, hW.outgoing, h2]

/-- The disjoint unions of two given surfaces are isomorphic. -/
theorem IsUnion.exists_isIso {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n}
    {Z Z' : OpenClosedFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    {i' : ExtendedSimplex n → X.carrier → Z'.carrier}
    {j' : ExtendedSimplex n → Y.carrier → Z'.carrier} (h : IsUnion X Y Z i j)
    (h' : IsUnion X Y Z' i' j') : ∃ φ, IsIso Z Z' φ := by
  refine exists_isIso_of_pieces h.left h.right h.mem_range h'.left h'.right h'.mem_range
    (fun b x y => iff_of_false (h.ne b x y) (h'.ne b x y)) (fun k b z => ?_) fun k b z => ?_
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
    · exact .inl ⟨_, (h.incoming_left k b ⟨z.1, collar_map _ _ k ▸ z.2⟩ z rfl).symm,
        (h'.incoming_left k b _ z rfl).symm⟩
    · exact .inr ⟨_, (h.incoming_right k b ⟨z.1, collar_map _ _ k ▸ z.2⟩ z rfl).symm,
        (h'.incoming_right k b _ z rfl).symm⟩
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := exists_union_index k
    · exact .inl ⟨_, (h.outgoing_left k b ⟨z.1, collar_map _ _ k ▸ z.2⟩ z rfl).symm,
        (h'.outgoing_left k b _ z rfl).symm⟩
    · exact .inr ⟨_, (h.outgoing_right k b ⟨z.1, collar_map _ _ k ▸ z.2⟩ z rfl).symm,
        (h'.outgoing_right k b _ z rfl).symm⟩

end StatementNotions.OpenModuli.OpenClosedFamily
