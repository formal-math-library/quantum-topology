import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Branches
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The click at a fork of depth four through the cells

Both rows of the square are chains up to depth three and have three vertices at depth four, each
joined to the end of the chain by one edge. Between the branches of the two graphs of a λ-lattice
matched with such a square the click pairs by the weights and the conjugate of the corner of the
cells at the fork, up to one factor.

## Main definitions

* `FarTopology.Subfactor.Fork`: the chains and the branches, with their edges.
* `FarTopology.Subfactor.Fork.corner`: the corner, freed from the phases of the edges below.

## Main results

* `FarTopology.Subfactor.Fork.exists_tr_asc_eq_corner`: the pairing.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

/-- A fork with three branches at depth four in both rows of a square, and the edges at it. -/
structure Fork (S : GradedSquare X Y Z U) where
  /-- The vertex of depth two in the row `0`. -/
  x₁ : X
  /-- The vertex of depth one in the row `0`. -/
  y₀ : Y
  /-- The vertex of depth three in the row `0`. -/
  y₁ : Y
  /-- The vertex of depth two in the row `1`. -/
  u₁ : U
  /-- The vertex of depth one in the row `1`. -/
  z₀ : Z
  /-- The vertex of depth three in the row `1`. -/
  z₁ : Z
  /-- The branches of the row `0`. -/
  br : Fin 3 → X
  /-- The branches of the row `1`. -/
  br' : Fin 3 → U
  eq_x₀ : ∀ x, S.dX x = 0 → x = S.x₀
  depth_x₁ : ∀ x, S.dX x = 2 ↔ x = x₁
  depth_y₀ : ∀ y, S.dY y = 1 ↔ y = y₀
  depth_y₁ : ∀ y, S.dY y = 3 ↔ y = y₁
  depth_br : ∀ x, S.dX x = 4 ↔ ∃ i, br i = x
  br_injective : Function.Injective br
  top_x₀ : S.top S.x₀ y₀
  top_y₀ : S.top x₁ y₀
  top_x₁ : S.top x₁ y₁
  top_br : ∀ i, S.top (br i) y₁
  eq_u₀ : ∀ u, S.dU u = 0 → u = S.u₀
  depth_u₁ : ∀ u, S.dU u = 2 ↔ u = u₁
  depth_z₀ : ∀ z, S.dZ z = 1 ↔ z = z₀
  depth_z₁ : ∀ z, S.dZ z = 3 ↔ z = z₁
  depth_br' : ∀ u, S.dU u = 4 ↔ ∃ i, br' i = u
  br'_injective : Function.Injective br'
  bottom_u₀ : S.bottom z₀ S.u₀
  bottom_z₀ : S.bottom z₀ u₁
  bottom_u₁ : S.bottom z₁ u₁
  bottom_br : ∀ i, S.bottom z₁ (br' i)
  left_x₁ : S.left x₁ z₁
  left_br : ∀ i, S.left (br i) z₁
  right_u₁ : S.right y₁ u₁
  right_br : ∀ i, S.right y₁ (br' i)

namespace Fork

variable {S : GradedSquare X Y Z U} (K : Fork S)

/-- The chain of the row `0`. -/
def chain : ℕ → X ⊕ Y
  | 0 => .inl S.x₀
  | 1 => .inr K.y₀
  | 2 => .inl K.x₁
  | _ => .inr K.y₁

/-- The chain of the row `1`. -/
def chain' : ℕ → U ⊕ Z
  | 0 => .inl S.u₀
  | 1 => .inr K.z₀
  | 2 => .inl K.u₁
  | _ => .inr K.z₁

/-- The corner at the fork, freed from the phases of the edges below it. -/
def corner (W : Cells X Y Z U) (a b : Fin 3) : ℂ :=
  conj (W (K.br a) K.u₁ K.z₁ K.y₁) * W (K.br a) (K.br' b) K.z₁ K.y₁ *
    conj (W K.x₁ (K.br' b) K.z₁ K.y₁)

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [DecidableEq U] in
/-- The cells at the fork. -/
theorem isCell {x : X} (hl : S.left x K.z₁) (ht : S.top x K.y₁) (b : Fin 3) :
    S.IsCell x (K.br' b) K.z₁ K.y₁ := by
  simp [Square.IsCell, ht, hl, K.bottom_br b, K.right_br b]

/-- The vertices of the row `0` below the vertex of depth two of the row `1` and next to a
branch. -/
theorem eq_y₁_of_right {a : Fin 3} {x : X ⊕ Y} (h : S.sideShape.vadj x (.inl K.u₁))
    (h' : S.topShape.adj x (.inl (K.br a))) : x = .inr K.y₁ := by
  rcases x with x | y
  · exact (Bool.false_ne_true h).elim
  · have h₁ := S.dist_right _ _ h
    have h₂ := S.dist_top _ _ h'
    rw [(K.depth_u₁ _).2 rfl] at h₁
    rw [(K.depth_br _).2 ⟨a, rfl⟩] at h₂
    exact congrArg Sum.inr ((K.depth_y₁ y).1 (by omega))

/-- The vertices of the row `0` above the end of the chain of the row `1` and next to its own
end. -/
theorem eq_of_top_left {x : X ⊕ Y} (h : S.sideShape.vadj x (.inr K.z₁))
    (h' : S.topShape.adj x (.inr K.y₁)) :
    x = .inl K.x₁ ∨ ∃ c, x = .inl (K.br c) := by
  rcases x with x | y
  · have h₁ := S.dist_left _ _ h
    have h₂ := S.dist_top _ _ h'
    rw [(K.depth_z₁ _).2 rfl] at h₁
    rw [(K.depth_y₁ _).2 rfl] at h₂
    rcases h₂ with h₂ | h₂
    · exact .inl (congrArg Sum.inl ((K.depth_x₁ x).1 (by omega)))
    · obtain ⟨i, rfl⟩ := (K.depth_br x).1 h₂
      exact .inr ⟨i, rfl⟩
  · exact (Bool.false_ne_true h).elim

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {f : S.topShape.V ≃ L.PrincipalVertex} {g : S.bottomShape.V ≃ L.dual.PrincipalVertex}

omit [Fintype Z] [Fintype U] [DecidableEq Z] [DecidableEq U] in
/-- Consecutive vertices of the chain of the row `0` are joined. -/
theorem top_adj_chain {k : ℕ} (hk : k + 1 < 4) :
    S.topShape.adj (K.chain k) (K.chain (k + 1)) := by
  have : k < 3 := by omega
  interval_cases k
  exacts [K.top_x₀, K.top_y₀, K.top_x₁]

/-- The principal graph is a chain up to depth `4`. -/
theorem isChainOf (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g) :
    L.wgraph.IsChainOf 4 (fun k => f (K.chain k)) := by
  refine ⟨fun k hk => ⟨(h.depth_left _).trans ?_, fun w hw => ?_⟩, fun k hk => ?_⟩
  · interval_cases k
    exacts [S.dX_base, (K.depth_y₀ _).2 rfl, (K.depth_x₁ _).2 rfl, (K.depth_y₁ _).2 rfl]
  · obtain ⟨a, rfl⟩ := f.surjective w
    have ha : S.topShape.depth a = k := (h.depth_left a).symm.trans hw
    congr 1
    rcases a with x | y <;> interval_cases k <;> simp only [Sum.elim_inl, Sum.elim_inr] at ha
    all_goals first
      | (have := S.even_dX x; omega)
      | (have := S.odd_dY y; omega)
      | exact congrArg Sum.inl (K.eq_x₀ x ha)
      | exact congrArg Sum.inl ((K.depth_x₁ x).1 ha)
      | exact congrArg Sum.inr ((K.depth_y₀ y).1 ha)
      | exact congrArg Sum.inr ((K.depth_y₁ y).1 ha)
  · rw [h.adj_left, if_pos (K.top_adj_chain hk)]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Consecutive vertices of the chain of the row `1` are joined. -/
theorem bottom_adj_chain {k : ℕ} (hk : k + 1 < 4) :
    S.bottomShape.adj (K.chain' k) (K.chain' (k + 1)) := by
  have : k < 3 := by omega
  interval_cases k
  exacts [K.bottom_u₀, K.bottom_z₀, K.bottom_u₁]

/-- The dual principal graph is a chain up to depth `4`. -/
theorem isChainOf_dual (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g) :
    L.dual.wgraph.IsChainOf 4 (fun k => g (K.chain' k)) := by
  refine ⟨fun k hk => ⟨(h.depth_right _).trans ?_, fun w hw => ?_⟩, fun k hk => ?_⟩
  · interval_cases k
    exacts [S.dU_base, (K.depth_z₀ _).2 rfl, (K.depth_u₁ _).2 rfl, (K.depth_z₁ _).2 rfl]
  · obtain ⟨a, rfl⟩ := g.surjective w
    have ha : S.bottomShape.depth a = k := (h.depth_right a).symm.trans hw
    congr 1
    rcases a with u | z <;> interval_cases k <;> simp only [Sum.elim_inl, Sum.elim_inr] at ha
    all_goals first
      | (have := S.even_dU u; omega)
      | (have := S.odd_dZ z; omega)
      | exact congrArg Sum.inl (K.eq_u₀ u ha)
      | exact congrArg Sum.inl ((K.depth_u₁ u).1 ha)
      | exact congrArg Sum.inr ((K.depth_z₀ z).1 ha)
      | exact congrArg Sum.inr ((K.depth_z₁ z).1 ha)
  · rw [h.adj_right, if_pos (K.bottom_adj_chain hk)]

/-- The branches of the principal graph. -/
theorem isBranchFamily
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g)
    {F : RowFrame L 0 S.topShape}
    (hF : ∀ a, F.proj a (S.topShape.depth a) = (f a).2.out.1) :
    IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (K.br a)) 4 := by
  have h4 : ∀ a, S.topShape.depth (.inl (K.br a)) = 4 := fun a => (K.depth_br _).2 ⟨a, rfl⟩
  have hfam := isBranchFamily_out (k := 3) (K.isChainOf h)
    (P := fun a : Fin 3 => f (.inl (K.br a)))
    (f.injective.comp (Sum.inl_injective.comp K.br_injective)) (fun w => ?_) (fun a => ?_)
  · have : (fun a => F.proj (.inl (K.br a)) 4) =
        fun a => (f (.inl (K.br a))).2.out.1 := funext fun a => by rw [← hF, h4]
    rwa [this]
  · obtain ⟨b, rfl⟩ := f.surjective w
    change (f b).1 = 4 ↔ _
    rw [h.depth_left]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rcases b with x | y
    · simpa using K.depth_br x
    · have := S.odd_dY y
      simp only [Sum.elim_inr, reduceCtorEq, exists_false, iff_false]
      omega
  · rw [h.adj_left, if_pos]
    exact K.top_br a

/-- The branches of the dual principal graph. -/
theorem isBranchFamily_dual
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g)
    {E : RowFrame L 1 S.bottomShape}
    (hE : ∀ c, E.proj c (S.bottomShape.depth c) =
      (((g c).2.out.1 : L.dualCarrier) : 𝔄)) :
    IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) fun b => E.proj (.inl (K.br' b)) 4 := by
  have h4 : ∀ b, S.bottomShape.depth (.inl (K.br' b)) = 4 := fun b => (K.depth_br' _).2 ⟨b, rfl⟩
  have hfam := isBranchFamily_coe_out (k := 3) (K.isChainOf_dual h)
    (Q := fun b : Fin 3 => g (.inl (K.br' b)))
    (g.injective.comp (Sum.inl_injective.comp K.br'_injective)) (fun w => ?_) (fun b => ?_)
  · have : (fun b => E.proj (.inl (K.br' b)) 4) =
        fun b => ((((g (.inl (K.br' b))).2.out.1 : L.dualCarrier)) : 𝔄) :=
      funext fun b => by rw [← hE, h4]
    rwa [this]
  · obtain ⟨c, rfl⟩ := g.surjective w
    change (g c).1 = 4 ↔ _
    rw [h.depth_right]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rcases c with u | z
    · simpa using K.depth_br' u
    · have := S.odd_dZ z
      simp only [Sum.elim_inr, reduceCtorEq, exists_false, iff_false]
      omega
  · rw [h.adj_right, if_pos]
    exact K.bottom_br b

variable {F : RowFrame L 0 S.topShape} {E : RowFrame L 1 S.bottomShape}

/-- The levels of the vertices at the end of the chains and of the branches. -/
private theorem levels : S.topShape.At (.inr K.y₁) 5 ∧ S.topShape.At (.inl K.x₁) 4 ∧
    S.topShape.At (.inr K.y₁) 3 ∧ S.bottomShape.At (.inr K.z₁) 3 ∧
    S.bottomShape.At (.inl K.u₁) 2 ∧
    ∀ a, S.topShape.At (.inl (K.br a)) 4 ∧ S.bottomShape.At (.inl (K.br' a)) 4 := by
  have h := fun a => (K.depth_br _).2 ⟨a, rfl⟩
  have h' := fun a => (K.depth_br' _).2 ⟨a, rfl⟩
  simp [GradedShape.At, (K.depth_y₁ _).2 rfl, (K.depth_x₁ _).2 rfl, (K.depth_z₁ _).2 rfl,
    (K.depth_u₁ _).2 rfl, h, h']

/-- The edges of a branch of the row `0` are multiples of its projection, and so is the vertical
edge to the end of the chain of the row `1`; the first of the two multiples is not zero. -/
private theorem branch_edges (V : VertFrame F E S.sideShape)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (K.br a)) 4)
    (a : Fin 3) :
    ∃ s κ : ℂ, s ≠ 0 ∧ κ ≠ 0 ∧
      F.hop (.inr K.y₁) (.inl (K.br a)) 3 = s • F.proj (.inl (K.br a)) 4 ∧
      V.vert (.inl (K.br a)) (.inr K.z₁) 3 = κ • F.proj (.inl (K.br a)) 4 := by
  have hy := K.levels.2.2.1
  have hz := K.levels.2.2.2.1
  have hab : S.topShape.adj (.inr K.y₁) (.inl (K.br a)) := K.top_br a
  have hva : S.sideShape.vadj (.inl (K.br a)) (.inr K.z₁) := K.left_br a
  have hat := (K.levels.2.2.2.2.2 a).1
  obtain ⟨s, hs⟩ := hP.absorb a _ (F.hop_mem _ _ 3 hab hy)
  obtain ⟨κ, hκ⟩ := hP.absorb a _ (V.vert_mem _ _ 3 hva hz)
  rw [F.hop_mul_proj hab hy] at hs
  rw [V.vert_mul_proj hva hz] at hκ
  have h0 := F.tr_proj_ne_zero hat
  refine ⟨s, κ, fun hs0 => h0 ?_, fun hκ0 => h0 ?_, hs, hκ⟩
  · rw [← F.star_hop_mul_hop _ _ 3 hab hy, hs, hs0, zero_smul, mul_zero, map_zero]
  · rw [← V.star_vert_mul_vert _ _ 3 hva hz, hκ, hκ0, zero_smul, mul_zero, map_zero]

/-- The two multiples on a branch differ by the cell below it and a factor common to the
branches. -/
private theorem exists_branch_ratio (V : VertFrame F E S.sideShape)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf 4 c₁) (hc₂ : L.dual.wgraph.IsChainOf 4 c₂)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (K.br a)) 4) :
    ∃ ρ : ℂ, ∀ a s κ,
      F.hop (.inr K.y₁) (.inl (K.br a)) 3 = s • F.proj (.inl (K.br a)) 4 →
      V.vert (.inl (K.br a)) (.inr K.z₁) 3 = κ • F.proj (.inl (K.br a)) 4 → κ ≠ 0 →
      κ = S.values V (K.br a) K.u₁ K.z₁ K.y₁ * s * ρ := by
  have hu := K.levels.2.2.2.2.1
  have hzu : S.bottomShape.adj (.inl K.u₁) (.inr K.z₁) := K.bottom_u₁
  have hyu : S.sideShape.vadj (.inr K.y₁) (.inl K.u₁) := K.right_u₁
  have hm₁ : E.hop (.inl K.u₁) (.inr K.z₁) 2 ∈ L.alg 1 4 := E.hop_mem _ _ 2 hzu hu
  have hm₂ : V.vert (.inr K.y₁) (.inl K.u₁) 2 ∈ L.alg 0 3 := V.vert_mem _ _ 2 hyu hu
  obtain ⟨y, hy, hyE⟩ := L.exists_dualCarrier_eq (i := 0) (j := 3) hm₁
  obtain ⟨r, hr⟩ :=
    L.dual.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₂ (by omega : 3 < 4) hy
  obtain ⟨r', hr'⟩ := L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₁ (by omega : 3 < 4) hm₂
  refine ⟨r' / r, fun a s κ hs hκ hκ0 => ?_⟩
  set P := F.proj (.inl (K.br a)) 4 with hPdef
  have hk : ∀ k, 1 ≤ k → k < 4 → L.e k * P = 0 := fun k h1 h4 =>
    hP.ideal_mul a _ (e_mem_basicIdeal h1 h4)
  have e₁ : E.hop (.inl K.u₁) (.inr K.z₁) 2 * P = r • P := by
    have h0 := L.coe_mem_dualIdeal_iff.2 hr
    have h := dualIdeal_mul_eq_zero hc₂ (by omega : 3 ≤ 4)
      (fun k h2 h3 => hk k (by omega) (by omega)) h0
    rw [← hyE]
    simpa [sub_mul, sub_eq_zero] using h
  have e₂ : V.vert (.inr K.y₁) (.inl K.u₁) 2 * P = r' • P := by
    have h := basicIdeal_mul_eq_zero hc₁ (by omega : 3 ≤ 4)
      (fun k h1 h3 => hk k h1 (by omega)) hr'
    simpa [sub_mul, sub_eq_zero] using h
  have hP0 : P ≠ 0 := (hP.minimal a).2.2.1
  have hvx : S.sideShape.vadj (.inl (K.br a)) (.inr K.z₁) := K.left_br a
  have hr0 : r ≠ 0 := by
    intro hr0
    have h1 : E.proj (.inr K.z₁) 3 * P = 0 := by
      rw [← E.star_hop_mul_hop _ _ 2 hzu hu, mul_assoc, e₁, hr0, zero_smul, mul_zero]
    have h2 := V.proj_mul_vert _ _ 3 hvx K.levels.2.2.2.1
    rw [hκ, mul_smul_comm, h1, smul_zero] at h2
    exact hP0 ((smul_eq_zero.1 h2.symm).resolve_left hκ0)
  have hsq := V.hop_mul_vert_eq_sum hu hzu hvx
  rw [Finset.sum_eq_single (Sum.inr K.y₁) (fun x _ hx => if_neg fun h => hx
      (K.eq_y₁_of_right h.1 h.2)) (fun h => absurd (Finset.mem_univ _) h),
    if_pos ⟨hyu, K.top_br a⟩] at hsq
  change E.hop (.inl K.u₁) (.inr K.z₁) 2 * V.vert (.inl (K.br a)) (.inr K.z₁) 3 =
    V.cellAt (.inr K.y₁) (.inl (K.br a)) (.inl K.u₁) (.inr K.z₁) 2 •
      (V.vert (.inr K.y₁) (.inl K.u₁) 2 * F.hop (.inr K.y₁) (.inl (K.br a)) 3) at hsq
  rw [V.cellAt_eq_cell (show S.sideShape.IsSquare (.inr K.y₁) (.inl (K.br a)) (.inl K.u₁)
    (.inr K.z₁) from
    ⟨K.top_br a, K.bottom_u₁, K.right_u₁, K.left_br a⟩) hu, hκ, hs, mul_smul_comm, e₁,
    mul_smul_comm, e₂, smul_smul, smul_smul, smul_smul] at hsq
  have := smul_left_injective ℂ hP0 hsq
  simp only [GradedSquare.values]
  field_simp
  linear_combination this

/-- The cell on top of a branch through the values. -/
private theorem top_cell_eq (V : VertFrame F E S.sideShape) {x : X} {u : U}
    (hc : S.IsCell x u K.z₁ K.y₁) :
    V.cell (.inl x) (.inr K.y₁) (.inr K.z₁) (.inl u) = conj (S.values V x u K.z₁ K.y₁) *
      (S.topShape.foldRatio L.modulus (.inl x) (.inr K.y₁) /
        S.bottomShape.foldRatio L.modulus (.inr K.z₁) (.inl u)) := by
  have hG := GradedShape.foldRatio_ne_zero (G := S.topShape) L.modulus_pos
    (.inl x) (.inr K.y₁)
  have hH := GradedShape.foldRatio_ne_zero (G := S.bottomShape) L.modulus_pos
    (.inr K.z₁) (.inl u)
  rw [S.values_eq V hc, map_mul, map_div₀, Complex.conj_conj,
    show conj (S.bottomShape.foldRatio L.modulus (.inr K.z₁) (.inl u)) = _ from
      GradedShape.star_foldRatio L.modulus _ _,
    show conj (S.topShape.foldRatio L.modulus (.inl x) (.inr K.y₁)) = _ from
      GradedShape.star_foldRatio L.modulus _ _]
  field_simp

/-- The pairing of the word between a branch of each row, in cells. -/
private theorem tr_asc_eq_cells (V : VertFrame F E S.sideShape)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (K.br a)) 4)
    (hQ : IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) fun b => E.proj (.inl (K.br' b)) 4)
    (a b : Fin 3) {s κ : ℂ} (hs0 : s ≠ 0)
    (hs : F.hop (.inr K.y₁) (.inl (K.br a)) 3 = s • F.proj (.inl (K.br a)) 4)
    (hκ : V.vert (.inl (K.br a)) (.inr K.z₁) 3 = κ • F.proj (.inl (K.br a)) 4) :
    L.tr (E.proj (.inl (K.br' b)) 4 * L.asc 0 4 * F.proj (.inl (K.br a)) 4) =
      (S.topShape.foldRatio L.modulus (.inr K.y₁) (.inl (K.br a)) * s)⁻¹ *
        (κ * V.cell (.inl (K.br a)) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)) *
          conj (V.cell (.inl K.x₁) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b))) *
          L.tr (star (F.hop (.inl K.x₁) (.inr K.y₁) 4) *
            star (V.vert (.inl K.x₁) (.inr K.z₁) 3) * L.asc 0 3)) := by
  set P : Fin 3 → 𝔄 := fun a => F.proj (.inl (K.br a)) 4 with hPdef
  set Q := E.proj (.inl (K.br' b)) 4 with hQdef
  set fr := S.topShape.foldRatio L.modulus (.inr K.y₁) (.inl (K.br a)) with hfr
  have hat := K.levels
  have hy := K.levels.2.2.1
  have hz := K.levels.2.2.2.1
  have hzb : S.bottomShape.adj (.inr K.z₁) (.inl (K.br' b)) :=
    K.bottom_br b
  have hay : ∀ c, S.topShape.adj (.inl (K.br c)) (.inr K.y₁) := K.top_br
  have hya : S.topShape.adj (.inr K.y₁) (.inl (K.br a)) := K.top_br a
  have hyb : S.sideShape.vadj (.inr K.y₁) (.inl (K.br' b)) := K.right_br b
  have hPZ : ∀ c, P c * L.asc 0 3 = 0 := fun c => by
    have hc : ∀ k, 1 ≤ k → k < 4 → P c * L.e k = 0 := fun k h1 h4 => by
      have := congrArg star (hP.ideal_mul c _ (e_mem_basicIdeal h1 h4))
      rwa [star_mul, (F.star_proj (hat.2.2.2.2.2 c).1), star_zero,
        (L.e_isStarProjection k h1).isSelfAdjoint.star_eq] at this
    rw [show L.asc 0 3 = L.e 1 * L.e 2 * L.e 3 by simp [LambdaLattice.asc_succ], ← mul_assoc,
      ← mul_assoc, hc 1 le_rfl (by omega), zero_mul, zero_mul]
  -- the reflected edge at the branch
  have hg : star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) = (fr * s) • (L.e 4 * P a) := by
    rw [show F.hop (.inl (K.br a)) (.inr K.y₁) 4 =
      fr • (star (F.hop (.inr K.y₁) (.inl (K.br a)) 3) * L.e 4) from
        F.hop_down _ _ 3 hya hy, hs]
    simp only [star_smul, star_mul, smul_mul_assoc, smul_smul, star_star, hfr,
      GradedShape.star_foldRatio, (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq,
      F.star_proj (hat.2.2.2.2.2 a).1, hPdef]
    rw [mul_comm s]
  have hfs : fr * s ≠ 0 := mul_ne_zero (GradedShape.foldRatio_ne_zero L.modulus_pos _ _) hs0
  -- the edge of the row `1` into its branch
  obtain ⟨t, ht⟩ := hQ.absorb b _ (E.hop_mem (.inr K.z₁) (.inl (K.br' b)) 3 hzb hz)
  rw [E.hop_mul_proj hzb hz] at ht
  have htt : conj t * t = 1 := by
    have h := E.star_hop_mul_hop _ _ 3 hzb hz
    rw [ht, star_smul, smul_mul_smul_comm, E.star_proj (hat.2.2.2.2.2 b).2,
      E.proj_mul_proj (hat.2.2.2.2.2 b).2] at h
    exact smul_left_injective ℂ (hQ.minimal b).2.2.1 (h.trans (one_smul ℂ Q).symm)
  set v := V.vert (.inr K.y₁) (.inl (K.br' b)) 4 with hv
  -- the square on top
  have hsq : t • v = ∑ x, (if S.sideShape.vadj x (.inr K.z₁) ∧
      S.topShape.adj x (.inr K.y₁) then
        V.cell x (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)) •
          (V.vert x (.inr K.z₁) 3 * F.hop x (.inr K.y₁) 4) else 0) := by
    rw [show t • v = E.hop (.inr K.z₁) (.inl (K.br' b)) 3 * v by
      rw [ht, smul_mul_assoc, hv, V.proj_mul_vert _ _ 4 hyb (hat.2.2.2.2.2 b).2],
      hv, V.hop_mul_vert_eq_sum hz hzb hyb]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [V.cellAt_eq_cell ⟨hx.2, hzb, hx.1, hyb⟩ hz]
    · rfl
  have only : ∀ x, S.sideShape.vadj x (.inr K.z₁) ∧ S.topShape.adj x (.inr K.y₁) →
      x = .inl K.x₁ ∨ ∃ c, x = .inl (K.br c) := fun x h =>
    K.eq_of_top_left h.1 h.2
  have hV : ∀ c, S.sideShape.vadj (.inl (K.br c)) (.inr K.z₁) := K.left_br
  have hPV : ∀ x, S.sideShape.vadj x (.inr K.z₁) ∧ S.topShape.adj x (.inr K.y₁) →
      x ≠ .inl (K.br a) → P a * V.vert x (.inr K.z₁) 3 = 0 := by
    intro x hx hxa
    obtain ⟨r, hr⟩ : ∃ r : ℂ, P a * V.vert x (.inr K.z₁) 3 = r • P a :=
      ⟨_, hP.mul_eq_smul_left L (V.vert_mem x _ 3 hx.1 hz) a⟩
    rw [← V.vert_mul_proj hx.1 hz, ← mul_assoc, hr, smul_mul_assoc]
    have hx4 : S.topShape.At x 4 := S.sideShape.at_succ hx.1 hz
    have h0 := F.ortho _ _ 4 (Ne.symm hxa) (hat.2.2.2.2.2 a).1 hx4 1 (one_mem _)
    rw [mul_one] at h0
    rw [show P a * F.proj x (3 + 1) = 0 from h0, smul_zero]
  have h1 : t • (star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) * v) =
      (V.cell (.inl (K.br a)) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)) * κ) •
        F.proj (.inr K.y₁) 5 := by
    have hgP : star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) * P a =
        star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) := by
      conv_rhs => rw [← F.proj_mul_hop _ _ 4 (hay a) (hat.2.2.2.2.2 a).1, star_mul,
        F.star_proj (hat.2.2.2.2.2 a).1]
    rw [← mul_smul_comm, hsq, Finset.mul_sum, Finset.sum_eq_single (.inl (K.br a))]
    · rw [if_pos ⟨hV a, hay a⟩, hκ, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← mul_assoc, show star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) * P a = _ from hgP,
        F.star_hop_mul_hop _ _ 4 (hay a) (hat.2.2.2.2.2 a).1]
    · intro x _ hxa
      split_ifs with hx
      · rw [mul_smul_comm, ← hgP, mul_assoc, ← mul_assoc (P a), hPV x hx hxa, zero_mul,
          mul_zero, smul_zero]
      · rw [mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : conj t • (F.proj (.inr K.y₁) 5 * (star v * L.asc 0 3)) =
      conj (V.cell (.inl K.x₁) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b))) •
        (star (F.hop (.inl K.x₁) (.inr K.y₁) 4) * star (V.vert (.inl K.x₁) (.inr K.z₁) 3) *
          L.asc 0 3) := by
    rw [← mul_assoc, show F.proj (.inr K.y₁) 5 * star v = star v from
      V.proj_mul_star_vert hyb (hat.2.2.2.2.2 b).2, ← smul_mul_assoc,
      show conj t • star v = star (t • v) from (star_smul _ _).symm, hsq, star_sum,
      Finset.sum_mul, Finset.sum_eq_single (Sum.inl K.x₁)]
    · rw [if_pos ⟨K.left_x₁, K.top_x₁⟩, star_smul, star_mul, smul_mul_assoc]
      rfl
    · intro x _ hx1
      split_ifs with hx
      · obtain ⟨c, rfl⟩ := (only x hx).resolve_left hx1
        obtain ⟨κ', hκ'⟩ := hP.absorb c _ (V.vert_mem _ _ 3 (hV c) hz)
        rw [V.vert_mul_proj (hV c) hz] at hκ'
        rw [star_smul, star_mul, hκ', star_smul, F.star_proj (hat.2.2.2.2.2 c).1, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, mul_assoc, show F.proj (.inl (K.br c)) 4 *
            L.asc 0 3 = 0 from hPZ c, mul_zero, smul_zero, smul_zero]
      · rw [star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) * v * (star v * L.asc 0 3) =
      (V.cell (.inl (K.br a)) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)) * κ *
        conj (V.cell (.inl K.x₁) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)))) •
        (star (F.hop (.inl K.x₁) (.inr K.y₁) 4) * star (V.vert (.inl K.x₁) (.inr K.z₁) 3) *
          L.asc 0 3) := by
    set c := V.cell (.inl (K.br a)) (.inr K.y₁) (.inr K.z₁) (.inl (K.br' b)) * κ with hc
    have : star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) * v =
        (conj t * c) • F.proj (.inr K.y₁) 5 := by
      rw [← smul_smul, ← h1, smul_smul, htt, one_smul]
    rw [this, smul_mul_assoc, mul_comm (conj t) c, ← smul_smul, h2, smul_smul]
  have hsum : Q * L.asc 0 3 * star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) = ∑ y,
      (if S.sideShape.vadj y (.inl (K.br' b)) then
        V.vert y (.inl (K.br' b)) 4 * (star (V.vert y (.inl (K.br' b)) 4) * L.asc 0 3 *
          star (F.hop (.inl (K.br a)) (.inr K.y₁) 4)) else 0) := by
    rw [hQdef, ← V.sum_vert _ 4 (hat.2.2.2.2.2 b).2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [mul_assoc]
    · rw [zero_mul, zero_mul]
  have hPae : L.e 4 * P a = (fr * s)⁻¹ • star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) := by
    rw [hg, smul_smul, inv_mul_cancel₀ hfs, one_smul]
  rw [show L.asc 0 4 = L.asc 0 3 * L.e 4 by rw [LambdaLattice.asc_succ], mul_assoc Q,
    mul_assoc (L.asc 0 3), show L.e 4 * F.proj (.inl (K.br a)) 4 = _ from hPae,
    mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, hsum, map_sum,
    Finset.sum_eq_single (Sum.inr K.y₁)]
  · rw [if_pos hyb, L.tr_mul_comm, mul_assoc (star v * L.asc 0 3), L.tr_mul_comm, h3, map_smul,
      smul_eq_mul]
    ring
  · intro y _ hy1
    split_ifs with hyc
    · have hy5 : S.topShape.At y 5 := S.sideShape.at_succ hyc (hat.2.2.2.2.2 b).2
      have hz0 : star (F.hop (.inl (K.br a)) (.inr K.y₁) 4) *
          V.vert y (.inl (K.br' b)) 4 = 0 := F.eq_zero_of_ne (Ne.symm hy1) hat.1 hy5
        (mul_mem (star_mem (F.hop_mem _ _ 4 (hay a) (hat.2.2.2.2.2 a).1))
          (V.vert_mem _ _ 4 hyc (hat.2.2.2.2.2 b).2))
        (by rw [← mul_assoc, F.proj_mul_star_hop (hay a) (hat.2.2.2.2.2 a).1])
        (by rw [mul_assoc, V.vert_mul_proj hyc (hat.2.2.2.2.2 b).2])
      rw [L.tr_mul_comm, mul_assoc, hz0, mul_zero, map_zero]
    · rw [map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The click through the cells.** The word between the branches pairs to one factor times
the weights of the branches and the conjugate of the corner. -/
theorem exists_tr_asc_eq_corner
    (h : IsShapeMatching L S.topShape S.bottomShape S.sideShape f g)
    (hF : ∀ a, F.proj a (S.topShape.depth a) = (f a).2.out.1)
    (hE : ∀ c, E.proj c (S.bottomShape.depth c) =
      (((g c).2.out.1 : L.dualCarrier) : 𝔄))
    (V : VertFrame F E S.sideShape) :
    ∃ C : ℂ, ∀ a b,
      L.tr (E.proj (.inl (K.br' b)) 4 * L.asc 0 4 * F.proj (.inl (K.br a)) 4) =
        C * (S.wX (K.br a) : ℝ) * (S.wU (K.br' b) : ℝ) *
          conj (K.corner (S.values V) a b) := by
  have hP := K.isBranchFamily h hF
  have hQ := K.isBranchFamily_dual h hE
  obtain ⟨ρ, hρ⟩ := exists_branch_ratio K V (K.isChainOf h) (K.isChainOf_dual h) hP
  set wy : ℝ := S.wY K.y₁
  refine ⟨ρ * L.tr (star (F.hop (.inl K.x₁) (.inr K.y₁) 4) *
      star (V.vert (.inl K.x₁) (.inr K.z₁) 3) * L.asc 0 3) *
    S.topShape.foldRatio L.modulus (.inl K.x₁) (.inr K.y₁) /
      ((wy : ℂ) * (L.modulus : ℂ) * (S.wZ K.z₁ : ℝ)), fun a b => ?_⟩
  obtain ⟨s, κ, hs0, hκ0, hs, hκ⟩ := branch_edges K V hP a
  have hd := L.modulus_pos
  have hwx : ∀ x, 0 < S.wX x := S.wX_pos
  have hwu : ∀ u, 0 < S.wU u := S.wU_pos
  have hwy := S.wY_pos K.y₁
  have hwz := S.wZ_pos K.z₁
  rw [tr_asc_eq_cells K V hP hQ a b hs0 hs hκ, hρ a s κ hs hκ hκ0,
    top_cell_eq K V (K.isCell (K.left_br a) (K.top_br a) b),
    top_cell_eq K V (K.isCell K.left_x₁ K.top_x₁ b)]
  set A := S.topShape.foldRatio L.modulus (.inl (K.br a)) (.inr K.y₁) with hA
  set A' := S.topShape.foldRatio L.modulus (.inr K.y₁) (.inl (K.br a)) with hA'
  set B := S.bottomShape.foldRatio L.modulus (.inr K.z₁) (.inl (K.br' b)) with hB
  have hAA : A * A' = (L.modulus : ℂ) := GradedShape.foldRatio_mul_swap hd _ _
  have hA2 : A * A = ((L.modulus * S.wX (K.br a) / wy : ℝ) : ℂ) := by
    refine GradedSquare.sqrt_mul_sqrt_div ?_
    have := hwx (K.br a)
    positivity
  have hB2 : B * B = ((L.modulus * S.wZ K.z₁ / S.wU (K.br' b) : ℝ) : ℂ) := by
    refine GradedSquare.sqrt_mul_sqrt_div ?_
    have := hwu (K.br' b)
    positivity
  have hA0 : A ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hA'0 : A' ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hB0 : B ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hcorner : conj (K.corner (S.values V) a b) =
      S.values V (K.br a) K.u₁ K.z₁ K.y₁ *
        conj (S.values V (K.br a) (K.br' b) K.z₁ K.y₁) *
        S.values V K.x₁ (K.br' b) K.z₁ K.y₁ := by
    simp [corner]
  rw [hcorner]
  simp only [map_mul, map_div₀, Complex.conj_conj,
    show conj (S.topShape.foldRatio L.modulus (.inl K.x₁) (.inr K.y₁)) = _ from
      GradedShape.star_foldRatio L.modulus _ _,
    show conj B = B from GradedShape.star_foldRatio L.modulus _ _]
  have hq : A / (A' * (B * B)) = ((S.wX (K.br a) : ℝ) : ℂ) *
      ((S.wU (K.br' b) : ℝ) : ℂ) /
        ((wy : ℂ) * (L.modulus : ℂ) * ((S.wZ K.z₁ : ℝ) : ℂ)) := by
    rw [show A / (A' * (B * B)) = A * A / ((A * A') * (B * B)) by field_simp, hAA, hA2, hB2]
    have := (hwu (K.br' b)).ne'
    push_cast
    field_simp
  generalize L.tr (star (F.hop (.inl K.x₁) (.inr K.y₁) 4) *
    star (V.vert (.inl K.x₁) (.inr K.z₁) 3) * L.asc 0 3) = T
  linear_combination (S.values V (K.br a) K.u₁ K.z₁ K.y₁ *
    conj (S.values V (K.br a) (K.br' b) K.z₁ K.y₁) *
    S.values V K.x₁ (K.br' b) K.z₁ K.y₁ * ρ * T *
    S.topShape.foldRatio L.modulus (.inl K.x₁) (.inr K.y₁)) * hq +
    (A'⁻¹ * A * B⁻¹ ^ 2 * T * ρ * S.values V (K.br a) K.u₁ K.z₁ K.y₁ *
    conj (S.values V (K.br a) (K.br' b) K.z₁ K.y₁) *
    S.values V K.x₁ (K.br' b) K.z₁ K.y₁ *
    S.topShape.foldRatio L.modulus (.inl K.x₁) (.inr K.y₁)) * mul_inv_cancel₀ hs0

end Fork

end FarTopology.Subfactor

end
