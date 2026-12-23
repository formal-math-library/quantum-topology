import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Branches
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJSquare

/-!
# The click at the branch of `3311` through the cells

Between the branches of the two graphs of a λ-lattice matched with the square of `3311` the click
pairs by the conjugate of the corner of the cells at the branch, up to one factor.

## Main results

* `SmallIndexSubfactors.isChainOf_ghj`, `isBranchFamily_ghj`: the chain and the branches.
* `SmallIndexSubfactors.exists_tr_asc_eq_corner`: the pairing.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The vertices of the square of `3311` at depth `4` in either row. -/
def ghjBranch : Fin 3 → Fin 6 := ![2, 3, 4]

/-- The vertices below the branch in either row. -/
def ghjChain : ℕ → Fin 6 ⊕ Fin 3
  | 0 => .inl 0
  | 1 => .inr 0
  | 2 => .inl 1
  | _ => .inr 1

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {f : ghjGraded.topShape.V ≃ L.PrincipalVertex}
  {g : ghjGraded.bottomShape.V ≃ L.dual.PrincipalVertex}

/-- The principal graph is a chain up to depth `4`. -/
theorem isChainOf_ghj
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g) :
    L.wgraph.IsChainOf 4 (fun k => f (ghjChain k)) := by
  refine ⟨fun k hk => ⟨(h.depth_left _).trans ?_, fun w hw => ?_⟩, fun k hk => ?_⟩
  · interval_cases k <;> rfl
  · obtain ⟨a, rfl⟩ := f.surjective w
    have ha : ghjGraded.topShape.depth a = k := (h.depth_left a).symm.trans hw
    congr 1
    clear hw
    revert ha
    revert a
    interval_cases k <;> decide
  · rw [h.adj_left, if_pos]
    have : k < 3 := by omega
    interval_cases k <;> decide

/-- The dual principal graph is a chain up to depth `4`. -/
theorem isChainOf_ghj_dual
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g) :
    L.dual.wgraph.IsChainOf 4 (fun k => g (ghjChain k)) := by
  refine ⟨fun k hk => ⟨(h.depth_right _).trans ?_, fun w hw => ?_⟩, fun k hk => ?_⟩
  · interval_cases k <;> rfl
  · obtain ⟨a, rfl⟩ := g.surjective w
    have ha : ghjGraded.bottomShape.depth a = k := (h.depth_right a).symm.trans hw
    congr 1
    clear hw
    revert ha
    revert a
    interval_cases k <;> decide
  · rw [h.adj_right, if_pos]
    have : k < 3 := by omega
    interval_cases k <;> decide

/-- The branches of the principal graph. -/
theorem isBranchFamily_ghj
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g)
    {F : RowFrame L 0 ghjGraded.topShape}
    (hF : ∀ a, F.proj a (ghjGraded.topShape.depth a) = (f a).2.out.1) :
    IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (ghjBranch a)) 4 := by
  have h4 : ∀ a, ghjGraded.topShape.depth (.inl (ghjBranch a)) = 4 := by decide
  have hfam := isBranchFamily_out (k := 3) (isChainOf_ghj h)
    (P := fun a : Fin 3 => f (.inl (ghjBranch a)))
    (f.injective.comp (Sum.inl_injective.comp (by decide))) (fun w => ?_) (fun a => ?_)
  · have : (fun a => F.proj (.inl (ghjBranch a)) 4) =
        fun a => (f (.inl (ghjBranch a))).2.out.1 := funext fun a => by rw [← hF, h4]
    rwa [this]
  · obtain ⟨b, rfl⟩ := f.surjective w
    change (f b).1 = 4 ↔ _
    rw [h.depth_left]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    revert b
    decide
  · rw [h.adj_left, if_pos]
    revert a
    decide

/-- The branches of the dual principal graph. -/
theorem isBranchFamily_ghj_dual
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g)
    {E : RowFrame L 1 ghjGraded.bottomShape}
    (hE : ∀ c, E.proj c (ghjGraded.bottomShape.depth c) =
      (((g c).2.out.1 : L.dualCarrier) : 𝔄)) :
    IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) fun b => E.proj (.inl (ghjBranch b)) 4 := by
  have h4 : ∀ b, ghjGraded.bottomShape.depth (.inl (ghjBranch b)) = 4 := by decide
  have hfam := isBranchFamily_coe_out (k := 3) (isChainOf_ghj_dual h)
    (Q := fun b : Fin 3 => g (.inl (ghjBranch b)))
    (g.injective.comp (Sum.inl_injective.comp (by decide))) (fun w => ?_) (fun b => ?_)
  · have : (fun b => E.proj (.inl (ghjBranch b)) 4) =
        fun b => ((((g (.inl (ghjBranch b))).2.out.1 : L.dualCarrier)) : 𝔄) :=
      funext fun b => by rw [← hE, h4]
    rwa [this]
  · obtain ⟨c, rfl⟩ := g.surjective w
    change (g c).1 = 4 ↔ _
    rw [h.depth_right]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    revert c
    decide
  · rw [h.adj_right, if_pos]
    revert b
    decide

variable {F : RowFrame L 0 ghjGraded.topShape} {E : RowFrame L 1 ghjGraded.bottomShape}

/-- The vertex `(inr 1)` occurs at the level `5`, a branch at the level `4`. -/
private theorem ghj_at : ghjGraded.topShape.At (.inr 1) 5 ∧ ghjGraded.topShape.At (.inl 1) 4 ∧
    ∀ a, ghjGraded.topShape.At (.inl (ghjBranch a)) 4 ∧
      ghjGraded.bottomShape.At (.inl (ghjBranch a)) 4 := by
  decide

/-- The edges of a branch of the row `0` are multiples of its projection, and so is the vertical
edge to the end of the chain of the row `1`; the first of the two multiples is not zero. -/
private theorem branch_edges (V : VertFrame F E ghjGraded.sideShape)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (ghjBranch a)) 4)
    (a : Fin 3) :
    ∃ s κ : ℂ, s ≠ 0 ∧ κ ≠ 0 ∧
      F.hop (.inr 1) (.inl (ghjBranch a)) 3 = s • F.proj (.inl (ghjBranch a)) 4 ∧
      V.vert (.inl (ghjBranch a)) (.inr 1) 3 = κ • F.proj (.inl (ghjBranch a)) 4 := by
  have hy : ghjGraded.topShape.At (.inr 1) 3 := by decide
  have hz : ghjGraded.bottomShape.At (.inr 1) 3 := by decide
  have hab : ghjGraded.topShape.adj (.inr 1) (.inl (ghjBranch a)) := by revert a; decide
  have hva : ghjGraded.sideShape.vadj (.inl (ghjBranch a)) (.inr 1) := by revert a; decide
  have hat := (ghj_at.2.2 a).1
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
private theorem exists_branch_ratio (V : VertFrame F E ghjGraded.sideShape)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf 4 c₁) (hc₂ : L.dual.wgraph.IsChainOf 4 c₂)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (ghjBranch a)) 4) :
    ∃ ρ : ℂ, ∀ a s κ,
      F.hop (.inr 1) (.inl (ghjBranch a)) 3 = s • F.proj (.inl (ghjBranch a)) 4 →
      V.vert (.inl (ghjBranch a)) (.inr 1) 3 = κ • F.proj (.inl (ghjBranch a)) 4 → κ ≠ 0 →
      κ = ghjGraded.values V (ghjBranch a) 1 1 1 * s * ρ := by
  have hu : ghjGraded.bottomShape.At (.inl 1) 2 := by decide
  have hzu : ghjGraded.bottomShape.adj (.inl 1) (.inr 1) := by decide
  have hyu : ghjGraded.sideShape.vadj (.inr 1) (.inl 1) := by decide
  have hm₁ : E.hop (.inl 1) (.inr 1) 2 ∈ L.alg 1 4 := E.hop_mem _ _ 2 hzu hu
  have hm₂ : V.vert (.inr 1) (.inl 1) 2 ∈ L.alg 0 3 := V.vert_mem _ _ 2 hyu hu
  obtain ⟨y, hy, hyE⟩ := L.exists_dualCarrier_eq (i := 0) (j := 3) hm₁
  obtain ⟨r, hr⟩ :=
    L.dual.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₂ (by omega : 3 < 4) hy
  obtain ⟨r', hr'⟩ := L.exists_sub_smul_mem_basicIdeal_of_isChainOf hc₁ (by omega : 3 < 4) hm₂
  refine ⟨r' / r, fun a s κ hs hκ hκ0 => ?_⟩
  set P := F.proj (.inl (ghjBranch a)) 4 with hPdef
  have hk : ∀ k, 1 ≤ k → k < 4 → L.e k * P = 0 := fun k h1 h4 =>
    hP.ideal_mul a _ (e_mem_basicIdeal h1 h4)
  have e₁ : E.hop (.inl 1) (.inr 1) 2 * P = r • P := by
    have h0 := L.coe_mem_dualIdeal_iff.2 hr
    have h := dualIdeal_mul_eq_zero hc₂ (by omega : 3 ≤ 4)
      (fun k h2 h3 => hk k (by omega) (by omega)) h0
    rw [← hyE]
    simpa [sub_mul, sub_eq_zero] using h
  have e₂ : V.vert (.inr 1) (.inl 1) 2 * P = r' • P := by
    have h := basicIdeal_mul_eq_zero hc₁ (by omega : 3 ≤ 4)
      (fun k h1 h3 => hk k h1 (by omega)) hr'
    simpa [sub_mul, sub_eq_zero] using h
  have hP0 : P ≠ 0 := (hP.minimal a).2.2.1
  have hvx : ghjGraded.sideShape.vadj (.inl (ghjBranch a)) (.inr 1) := by
    clear * -; revert a; decide
  have hr0 : r ≠ 0 := by
    intro hr0
    have h1 : E.proj (.inr 1) 3 * P = 0 := by
      rw [← E.star_hop_mul_hop _ _ 2 hzu hu, mul_assoc, e₁, hr0, zero_smul, mul_zero]
    have h2 := V.proj_mul_vert _ _ 3 hvx (by decide)
    rw [hκ, mul_smul_comm, h1, smul_zero] at h2
    exact hP0 ((smul_eq_zero.1 h2.symm).resolve_left hκ0)
  have hsq := V.hop_mul_vert_eq_sum hu hzu hvx
  rw [Finset.sum_eq_single (Sum.inr 1) (fun x _ hx => if_neg (by
    clear * - hx; revert x a; decide)) (fun h => absurd (Finset.mem_univ _) h),
    if_pos ⟨hyu, by clear * -; revert a; decide⟩] at hsq
  change E.hop (.inl 1) (.inr 1) 2 * V.vert (.inl (ghjBranch a)) (.inr 1) 3 =
    V.cellAt (.inr 1) (.inl (ghjBranch a)) (.inl 1) (.inr 1) 2 •
      (V.vert (.inr 1) (.inl 1) 2 * F.hop (.inr 1) (.inl (ghjBranch a)) 3) at hsq
  rw [V.cellAt_eq_cell (by clear * -; revert a; decide) hu, hκ, hs, mul_smul_comm, e₁,
    mul_smul_comm, e₂, smul_smul, smul_smul, smul_smul] at hsq
  have := smul_left_injective ℂ hP0 hsq
  simp only [GradedSquare.values]
  field_simp
  linear_combination this

/-- The cell on top of a branch through the values. -/
private theorem top_cell_eq (V : VertFrame F E ghjGraded.sideShape) {x u : Fin 6}
    (hc : ghjGraded.IsCell x u 1 1) :
    V.cell (.inl x) (.inr 1) (.inr 1) (.inl u) = conj (ghjGraded.values V x u 1 1) *
      (ghjGraded.topShape.foldRatio L.modulus (.inl x) (.inr 1) /
        ghjGraded.bottomShape.foldRatio L.modulus (.inr 1) (.inl u)) := by
  have hG := GradedShape.foldRatio_ne_zero (G := ghjGraded.topShape) L.modulus_pos
    (.inl x) (.inr 1)
  have hH := GradedShape.foldRatio_ne_zero (G := ghjGraded.bottomShape) L.modulus_pos
    (.inr 1) (.inl u)
  rw [ghjGraded.values_eq V hc, map_mul, map_div₀, Complex.conj_conj,
    show conj (ghjGraded.bottomShape.foldRatio L.modulus (.inr 1) (.inl u)) = _ from
      GradedShape.star_foldRatio L.modulus _ _,
    show conj (ghjGraded.topShape.foldRatio L.modulus (.inl x) (.inr 1)) = _ from
      GradedShape.star_foldRatio L.modulus _ _]
  field_simp

/-- The trace of the word between a branch of each row, in cells. -/
private theorem tr_asc_eq_cells (V : VertFrame F E ghjGraded.sideShape)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) fun a => F.proj (.inl (ghjBranch a)) 4)
    (hQ : IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) fun b => E.proj (.inl (ghjBranch b)) 4)
    (a b : Fin 3) {s κ : ℂ} (hs0 : s ≠ 0)
    (hs : F.hop (.inr 1) (.inl (ghjBranch a)) 3 = s • F.proj (.inl (ghjBranch a)) 4)
    (hκ : V.vert (.inl (ghjBranch a)) (.inr 1) 3 = κ • F.proj (.inl (ghjBranch a)) 4) :
    L.tr (E.proj (.inl (ghjBranch b)) 4 * L.asc 0 4 * F.proj (.inl (ghjBranch a)) 4) =
      (ghjGraded.topShape.foldRatio L.modulus (.inr 1) (.inl (ghjBranch a)) * s)⁻¹ *
        (κ * V.cell (.inl (ghjBranch a)) (.inr 1) (.inr 1) (.inl (ghjBranch b)) *
          conj (V.cell (.inl 1) (.inr 1) (.inr 1) (.inl (ghjBranch b))) *
          L.tr (star (F.hop (.inl 1) (.inr 1) 4) *
            star (V.vert (.inl 1) (.inr 1) 3) * L.asc 0 3)) := by
  set P : Fin 3 → 𝔄 := fun a => F.proj (.inl (ghjBranch a)) 4 with hPdef
  set Q := E.proj (.inl (ghjBranch b)) 4 with hQdef
  set fr := ghjGraded.topShape.foldRatio L.modulus (.inr 1) (.inl (ghjBranch a)) with hfr
  have hat := ghj_at
  have hy : ghjGraded.topShape.At (.inr 1) 3 := by decide
  have hz : ghjGraded.bottomShape.At (.inr 1) 3 := by decide
  have hzb : ghjGraded.bottomShape.adj (.inr 1) (.inl (ghjBranch b)) := by
    clear * -; revert b; decide
  have hay : ∀ c, ghjGraded.topShape.adj (.inl (ghjBranch c)) (.inr 1) := by decide
  have hya : ghjGraded.topShape.adj (.inr 1) (.inl (ghjBranch a)) := by
    clear * -; revert a; decide
  have hyb : ghjGraded.sideShape.vadj (.inr 1) (.inl (ghjBranch b)) := by
    clear * -; revert b; decide
  have hPZ : ∀ c, P c * L.asc 0 3 = 0 := fun c => by
    have hc : ∀ k, 1 ≤ k → k < 4 → P c * L.e k = 0 := fun k h1 h4 => by
      have := congrArg star (hP.ideal_mul c _ (e_mem_basicIdeal h1 h4))
      rwa [star_mul, (F.star_proj (hat.2.2 c).1), star_zero,
        (L.e_isStarProjection k h1).isSelfAdjoint.star_eq] at this
    rw [show L.asc 0 3 = L.e 1 * L.e 2 * L.e 3 by simp [LambdaLattice.asc_succ], ← mul_assoc,
      ← mul_assoc, hc 1 le_rfl (by omega), zero_mul, zero_mul]
  -- the reflected edge at the branch
  have hg : star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) = (fr * s) • (L.e 4 * P a) := by
    rw [show F.hop (.inl (ghjBranch a)) (.inr 1) 4 =
      fr • (star (F.hop (.inr 1) (.inl (ghjBranch a)) 3) * L.e 4) from
        F.hop_down _ _ 3 hya hy, hs]
    simp only [star_smul, star_mul, smul_mul_assoc, smul_smul, star_star, hfr,
      GradedShape.star_foldRatio, (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq,
      F.star_proj (hat.2.2 a).1, hPdef]
    rw [mul_comm s]
  have hfs : fr * s ≠ 0 := mul_ne_zero (GradedShape.foldRatio_ne_zero L.modulus_pos _ _) hs0
  -- the edge of the row `1` into its branch
  obtain ⟨t, ht⟩ := hQ.absorb b _ (E.hop_mem (.inr 1) (.inl (ghjBranch b)) 3 hzb hz)
  rw [E.hop_mul_proj hzb hz] at ht
  have htt : conj t * t = 1 := by
    have h := E.star_hop_mul_hop _ _ 3 hzb hz
    rw [ht, star_smul, smul_mul_smul_comm, E.star_proj (hat.2.2 b).2,
      E.proj_mul_proj (hat.2.2 b).2] at h
    exact smul_left_injective ℂ (hQ.minimal b).2.2.1 (h.trans (one_smul ℂ Q).symm)
  set v := V.vert (.inr 1) (.inl (ghjBranch b)) 4 with hv
  -- the square on top
  have hsq : t • v = ∑ x, (if ghjGraded.sideShape.vadj x (.inr 1) ∧
      ghjGraded.topShape.adj x (.inr 1) then
        V.cell x (.inr 1) (.inr 1) (.inl (ghjBranch b)) •
          (V.vert x (.inr 1) 3 * F.hop x (.inr 1) 4) else 0) := by
    rw [show t • v = E.hop (.inr 1) (.inl (ghjBranch b)) 3 * v by
      rw [ht, smul_mul_assoc, hv, V.proj_mul_vert _ _ 4 hyb (hat.2.2 b).2],
      hv, V.hop_mul_vert_eq_sum hz hzb hyb]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [V.cellAt_eq_cell ⟨hx.2, hzb, hx.1, hyb⟩ hz]
    · rfl
  have only : ∀ x, ghjGraded.sideShape.vadj x (.inr 1) ∧ ghjGraded.topShape.adj x (.inr 1) →
      x = .inl 1 ∨ ∃ c, x = .inl (ghjBranch c) := by decide
  have hV : ∀ c, ghjGraded.sideShape.vadj (.inl (ghjBranch c)) (.inr 1) := by decide
  have hPV : ∀ x, ghjGraded.sideShape.vadj x (.inr 1) ∧ ghjGraded.topShape.adj x (.inr 1) →
      x ≠ .inl (ghjBranch a) → P a * V.vert x (.inr 1) 3 = 0 := by
    intro x hx hxa
    obtain ⟨r, hr⟩ : ∃ r : ℂ, P a * V.vert x (.inr 1) 3 = r • P a :=
      ⟨_, hP.mul_eq_smul_left L (V.vert_mem x _ 3 hx.1 hz) a⟩
    rw [← V.vert_mul_proj hx.1 hz, ← mul_assoc, hr, smul_mul_assoc]
    have hx4 : ghjGraded.topShape.At x 4 := ghjGraded.sideShape.at_succ hx.1 hz
    have h0 := F.ortho _ _ 4 (Ne.symm hxa) (hat.2.2 a).1 hx4 1 (one_mem _)
    rw [mul_one] at h0
    rw [show P a * F.proj x (3 + 1) = 0 from h0, smul_zero]
  have h1 : t • (star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) * v) =
      (V.cell (.inl (ghjBranch a)) (.inr 1) (.inr 1) (.inl (ghjBranch b)) * κ) •
        F.proj (.inr 1) 5 := by
    have hgP : star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) * P a =
        star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) := by
      conv_rhs => rw [← F.proj_mul_hop _ _ 4 (hay a) (hat.2.2 a).1, star_mul,
        F.star_proj (hat.2.2 a).1]
    rw [← mul_smul_comm, hsq, Finset.mul_sum, Finset.sum_eq_single (.inl (ghjBranch a))]
    · rw [if_pos ⟨hV a, hay a⟩, hκ, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← mul_assoc, show star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) * P a = _ from hgP,
        F.star_hop_mul_hop _ _ 4 (hay a) (hat.2.2 a).1]
    · intro x _ hxa
      split_ifs with hx
      · rw [mul_smul_comm, ← hgP, mul_assoc, ← mul_assoc (P a), hPV x hx hxa, zero_mul,
          mul_zero, smul_zero]
      · rw [mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : conj t • (F.proj (.inr 1) 5 * (star v * L.asc 0 3)) =
      conj (V.cell (.inl 1) (.inr 1) (.inr 1) (.inl (ghjBranch b))) •
        (star (F.hop (.inl 1) (.inr 1) 4) * star (V.vert (.inl 1) (.inr 1) 3) *
          L.asc 0 3) := by
    rw [← mul_assoc, show F.proj (.inr 1) 5 * star v = star v from
      V.proj_mul_star_vert hyb (hat.2.2 b).2, ← smul_mul_assoc,
      show conj t • star v = star (t • v) from (star_smul _ _).symm, hsq, star_sum,
      Finset.sum_mul, Finset.sum_eq_single (Sum.inl 1)]
    · rw [if_pos (by decide), star_smul, star_mul, smul_mul_assoc]
      rfl
    · intro x _ hx1
      split_ifs with hx
      · obtain ⟨c, rfl⟩ := (only x hx).resolve_left hx1
        obtain ⟨κ', hκ'⟩ := hP.absorb c _ (V.vert_mem _ _ 3 (hV c) hz)
        rw [V.vert_mul_proj (hV c) hz] at hκ'
        rw [star_smul, star_mul, hκ', star_smul, F.star_proj (hat.2.2 c).1, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, mul_assoc, show F.proj (.inl (ghjBranch c)) 4 *
            L.asc 0 3 = 0 from hPZ c, mul_zero, smul_zero, smul_zero]
      · rw [star_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) * v * (star v * L.asc 0 3) =
      (V.cell (.inl (ghjBranch a)) (.inr 1) (.inr 1) (.inl (ghjBranch b)) * κ *
        conj (V.cell (.inl 1) (.inr 1) (.inr 1) (.inl (ghjBranch b)))) •
        (star (F.hop (.inl 1) (.inr 1) 4) * star (V.vert (.inl 1) (.inr 1) 3) *
          L.asc 0 3) := by
    set c := V.cell (.inl (ghjBranch a)) (.inr 1) (.inr 1) (.inl (ghjBranch b)) * κ with hc
    have : star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) * v = (conj t * c) • F.proj (.inr 1) 5 := by
      rw [← smul_smul, ← h1, smul_smul, htt, one_smul]
    rw [this, smul_mul_assoc, mul_comm (conj t) c, ← smul_smul, h2, smul_smul]
  have hsum : Q * L.asc 0 3 * star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) = ∑ y,
      (if ghjGraded.sideShape.vadj y (.inl (ghjBranch b)) then
        V.vert y (.inl (ghjBranch b)) 4 * (star (V.vert y (.inl (ghjBranch b)) 4) * L.asc 0 3 *
          star (F.hop (.inl (ghjBranch a)) (.inr 1) 4)) else 0) := by
    rw [hQdef, ← V.sum_vert _ 4 (hat.2.2 b).2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [mul_assoc]
    · rw [zero_mul, zero_mul]
  have hPae : L.e 4 * P a = (fr * s)⁻¹ • star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) := by
    rw [hg, smul_smul, inv_mul_cancel₀ hfs, one_smul]
  rw [show L.asc 0 4 = L.asc 0 3 * L.e 4 by rw [LambdaLattice.asc_succ], mul_assoc Q,
    mul_assoc (L.asc 0 3), show L.e 4 * F.proj (.inl (ghjBranch a)) 4 = _ from hPae,
    mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, hsum, map_sum,
    Finset.sum_eq_single (Sum.inr 1)]
  · rw [if_pos hyb, L.tr_mul_comm, mul_assoc (star v * L.asc 0 3), L.tr_mul_comm, h3, map_smul,
      smul_eq_mul]
    ring
  · intro y _ hy1
    split_ifs with hyc
    · have hy5 : ghjGraded.topShape.At y 5 := ghjGraded.sideShape.at_succ hyc (hat.2.2 b).2
      have hz0 : star (F.hop (.inl (ghjBranch a)) (.inr 1) 4) *
          V.vert y (.inl (ghjBranch b)) 4 = 0 := F.eq_zero_of_ne (Ne.symm hy1) hat.1 hy5
        (mul_mem (star_mem (F.hop_mem _ _ 4 (hay a) (hat.2.2 a).1))
          (V.vert_mem _ _ 4 hyc (hat.2.2 b).2))
        (by rw [← mul_assoc, F.proj_mul_star_hop (hay a) (hat.2.2 a).1])
        (by rw [mul_assoc, V.vert_mul_proj hyc (hat.2.2 b).2])
      rw [L.tr_mul_comm, mul_assoc, hz0, mul_zero, map_zero]
    · rw [map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The click through the cells.** The word between the branches has as trace one factor times
the weights of the branches and the conjugate of the corner. -/
theorem exists_tr_asc_eq_corner
    (h : IsShapeMatching L ghjGraded.topShape ghjGraded.bottomShape ghjGraded.sideShape f g)
    (hF : ∀ a, F.proj a (ghjGraded.topShape.depth a) = (f a).2.out.1)
    (hE : ∀ c, E.proj c (ghjGraded.bottomShape.depth c) =
      (((g c).2.out.1 : L.dualCarrier) : 𝔄))
    (V : VertFrame F E ghjGraded.sideShape) :
    ∃ K : ℂ, ∀ a b,
      L.tr (E.proj (.inl (ghjBranch b)) 4 * L.asc 0 4 * F.proj (.inl (ghjBranch a)) 4) =
        K * ghjBranchWeight a * ghjBranchWeight b *
          conj (ghjCorner (ghjGraded.values V) a b) := by
  have hP := isBranchFamily_ghj h hF
  have hQ := isBranchFamily_ghj_dual h hE
  obtain ⟨ρ, hρ⟩ := exists_branch_ratio V (isChainOf_ghj h) (isChainOf_ghj_dual h) hP
  set wy : ℝ := ghjGraded.wY 1
  refine ⟨ρ * L.tr (star (F.hop (.inl 1) (.inr 1) 4) *
      star (V.vert (.inl 1) (.inr 1) 3) * L.asc 0 3) *
    ghjGraded.topShape.foldRatio L.modulus (.inl 1) (.inr 1) /
      ((wy : ℂ) * (L.modulus : ℂ) * (ghjGraded.wZ 1 : ℝ)), fun a b => ?_⟩
  obtain ⟨s, κ, hs0, hκ0, hs, hκ⟩ := branch_edges V hP a
  have hd := L.modulus_pos
  have hwx : ∀ x, 0 < ghjGraded.wX x := ghjGraded.wX_pos
  have hwu : ∀ u, 0 < ghjGraded.wU u := ghjGraded.wU_pos
  have hwy := ghjGraded.wY_pos 1
  have hwz := ghjGraded.wZ_pos 1
  have hwa : ghjBranchWeight a = ((ghjGraded.wX (ghjBranch a) : ℝ) : ℂ) := by
    fin_cases a <;> simp [ghjBranchWeight, ghjBranch]
  have hwb : ghjBranchWeight b = ((ghjGraded.wU (ghjBranch b) : ℝ) : ℂ) := by
    fin_cases b <;> simp [ghjBranchWeight, ghjBranch]
  rw [tr_asc_eq_cells V hP hQ a b hs0 hs hκ, hρ a s κ hs hκ hκ0,
    top_cell_eq V (by clear * -; revert a b; decide),
    top_cell_eq V (by clear * -; revert b; decide), hwa, hwb]
  set A := ghjGraded.topShape.foldRatio L.modulus (.inl (ghjBranch a)) (.inr 1) with hA
  set A' := ghjGraded.topShape.foldRatio L.modulus (.inr 1) (.inl (ghjBranch a)) with hA'
  set B := ghjGraded.bottomShape.foldRatio L.modulus (.inr 1) (.inl (ghjBranch b)) with hB
  have hAA : A * A' = (L.modulus : ℂ) := GradedShape.foldRatio_mul_swap hd _ _
  have hA2 : A * A = ((L.modulus * ghjGraded.wX (ghjBranch a) / wy : ℝ) : ℂ) := by
    refine GradedSquare.sqrt_mul_sqrt_div ?_
    have := hwx (ghjBranch a)
    positivity
  have hB2 : B * B = ((L.modulus * ghjGraded.wZ 1 / ghjGraded.wU (ghjBranch b) : ℝ) : ℂ) := by
    refine GradedSquare.sqrt_mul_sqrt_div ?_
    have := hwu (ghjBranch b)
    positivity
  have hA0 : A ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hA'0 : A' ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hB0 : B ≠ 0 := GradedShape.foldRatio_ne_zero hd _ _
  have hcorner : conj (ghjCorner (ghjGraded.values V) a b) =
      ghjGraded.values V (ghjBranch a) 1 1 1 *
        conj (ghjGraded.values V (ghjBranch a) (ghjBranch b) 1 1) *
        ghjGraded.values V 1 (ghjBranch b) 1 1 := by
    simp [ghjCorner, ghjBranch]
  rw [hcorner]
  simp only [map_mul, map_div₀, Complex.conj_conj,
    show conj (ghjGraded.topShape.foldRatio L.modulus (.inl 1) (.inr 1)) = _ from
      GradedShape.star_foldRatio L.modulus _ _,
    show conj B = B from GradedShape.star_foldRatio L.modulus _ _]
  have hq : A / (A' * (B * B)) = ((ghjGraded.wX (ghjBranch a) : ℝ) : ℂ) *
      ((ghjGraded.wU (ghjBranch b) : ℝ) : ℂ) /
        ((wy : ℂ) * (L.modulus : ℂ) * ((ghjGraded.wZ 1 : ℝ) : ℂ)) := by
    rw [show A / (A' * (B * B)) = A * A / ((A * A') * (B * B)) by field_simp, hAA, hA2, hB2]
    have := (hwu (ghjBranch b)).ne'
    push_cast
    field_simp
  generalize L.tr (star (F.hop (.inl 1) (.inr 1) 4) *
    star (V.vert (.inl 1) (.inr 1) 3) * L.asc 0 3) = T
  linear_combination (ghjGraded.values V (ghjBranch a) 1 1 1 *
    conj (ghjGraded.values V (ghjBranch a) (ghjBranch b) 1 1) *
    ghjGraded.values V 1 (ghjBranch b) 1 1 * ρ * T *
    ghjGraded.topShape.foldRatio L.modulus (.inl 1) (.inr 1)) * hq +
    (A'⁻¹ * A * B⁻¹ ^ 2 * T * ρ * ghjGraded.values V (ghjBranch a) 1 1 1 *
    conj (ghjGraded.values V (ghjBranch a) (ghjBranch b) 1 1) *
    ghjGraded.values V 1 (ghjBranch b) 1 1 *
    ghjGraded.topShape.foldRatio L.modulus (.inl 1) (.inr 1)) * mul_inv_cancel₀ hs0

end SmallIndexSubfactors

end
