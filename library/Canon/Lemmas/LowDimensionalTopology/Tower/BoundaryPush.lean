/-
The push of the uncusped part of a coned complex into its truncation.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Carrier.Weights
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarPush
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Lemmas.Triangulation.Realization

/-!
# Pushing the boundary towards the cones

In a complex some vertices are tips of cones, and a boundary face is one that spans a face with a
tip, of which there is one.  The uncusped part is pushed into the truncation so that a boundary
face goes parallel to itself to the level of the truncation.

In the barycentric subdivision a point has weights on nested faces; let `W` be its weight on
boundary faces, which are the first of them.  The missing weight `1 - W` is given to them from
below, `S` becoming `S + min (1 - W) S` on partial sums, and taken from the others from below.  So
beyond `W = 1/2` the point is in a boundary face, and of its new weights the least ones, up to
the total `2 W - 1`, are shifted to the tip.  These formulas are piecewise linear as they stand.

## Main results

* `LowDimensionalTopology.Tower.exists_boundaryPush`: the push, with boundedly many pieces.
-/

open Set Diagram AbstractSimplicialComplex
open scoped Classical

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ}

/-- The share of a member in `f` of the total, the members taken by their sizes. -/
def layerShare (D : Finset (Finset (Fin n))) (α : Finset (Fin n) → ℝ) (f : ℝ → ℝ)
    (F : Finset (Fin n)) : ℝ :=
  f ((∑ G ∈ D with G.card < F.card, α G) + α F) - f (∑ G ∈ D with G.card < F.card, α G)

/-- The shares add up, if no two members of positive weight have one size. -/
theorem sum_layerShare {D : Finset (Finset (Fin n))} {α : Finset (Fin n) → ℝ} (f : ℝ → ℝ)
    (hinj : ∀ F ∈ D, ∀ G ∈ D, α F ≠ 0 → α G ≠ 0 → F.card = G.card → F = G) :
    ∑ F ∈ D, layerShare D α f F = f (∑ F ∈ D, α F) - f 0 := by
  have key : ∀ S ⊆ D, (∀ F ∈ S, α F ≠ 0) → ∑ F ∈ S,
      (f ((∑ G ∈ S with G.card < F.card, α G) + α F) - f (∑ G ∈ S with G.card < F.card, α G)) =
        f (∑ F ∈ S, α F) - f 0 := by
    intro S
    induction S using Finset.induction_on_max_value (fun F : Finset (Fin n) => F.card) with
    | empty => simp
    | insert M S hM hmax ih =>
      intro hsub hne
      have hlt : ∀ F ∈ S, F.card < M.card := fun F hF => (hmax F hF).lt_of_ne fun he => hM <| by
        rwa [hinj F (hsub (Finset.mem_insert_of_mem hF)) M (hsub (Finset.mem_insert_self _ _))
          (hne F (Finset.mem_insert_of_mem hF)) (hne M (Finset.mem_insert_self _ _)) he] at hF
      have hM' : (insert M S).filter (fun G => G.card < M.card) = S := by
        rw [Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_true_of_mem hlt]
      have hrest : ∀ F ∈ S, (insert M S).filter (fun G => G.card < F.card) =
          S.filter fun G => G.card < F.card := fun F hF => by
        rw [Finset.filter_insert, if_neg (hlt F hF).le.not_gt]
      have hS : ∑ F ∈ S, (f ((∑ G ∈ insert M S with G.card < F.card, α G) + α F) -
          f (∑ G ∈ insert M S with G.card < F.card, α G)) = f (∑ F ∈ S, α F) - f 0 := by
        rw [← ih ((Finset.subset_insert _ _).trans hsub) fun F hF =>
          hne F (Finset.mem_insert_of_mem hF)]
        exact Finset.sum_congr rfl fun F hF => by rw [hrest F hF]
      rw [Finset.sum_insert hM, Finset.sum_insert hM, hM', hS, add_comm (α M)]
      ring
  have hfilter : ∀ F : Finset (Fin n), ∑ G ∈ D with G.card < F.card, α G =
      ∑ G ∈ D.filter (α · ≠ 0) with G.card < F.card, α G := fun F => by
    rw [Finset.filter_comm, Finset.sum_filter_ne_zero]
  rw [← Finset.sum_filter_of_ne (p := fun F => α F ≠ 0) fun F _ h h0 => h (by
      simp [layerShare, h0]), ← Finset.sum_filter_ne_zero (s := D)]
  simp only [layerShare, hfilter]
  exact key _ (Finset.filter_subset _ _) fun F hF => (Finset.mem_filter.1 hF).2

/-- The pieces of maps with boundedly many pieces in each coordinate. -/
theorem HasPiecesOn.pi {ι U W : Type*} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℕ} {X : Set U} {f : ι → U → W}
    (h : ∀ i, HasPiecesOn K (f i) X) :
    HasPiecesOn (K ^ Fintype.card ι) (fun x i => f i x) X := by
  choose A hA using h
  let e : Fin (K ^ Fintype.card ι) ≃ (ι → Fin K) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun p => AffineMap.pi fun i => A i (e p i), fun x hx => ?_⟩
  choose o ho using fun i => hA i x hx
  exact ⟨e.symm o, funext fun i => by simp [ho i]⟩

/-- The pieces of a difference. -/
theorem HasPiecesOn.sub {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {K L : ℕ} {X : Set U}
    {f g : U → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K * L) (fun x => f x - g x) X :=
  ((hf.prodMk hg).affine_comp ((LinearMap.fst ℝ ℝ ℝ) - LinearMap.snd ℝ ℝ ℝ).toAffineMap).congr
    fun x _ => by simp

/-- A weight of the subdivision has boundedly many pieces. -/
theorem hasPiecesOn_secondWeight (F : Finset (Fin n)) :
    HasPiecesOn ((n + 1) * (n + 1)) (fun x : Fin n → ℝ => secondWeight Finset.univ x F) univ := by
  let v : Option (Fin n) → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun o => o.elim 0 LinearMap.proj
  let A : Option (Fin n) × Option (Fin n) → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    fun o => (F.card : ℝ) • (v o.1 - v o.2)
  let e : Fin ((n + 1) * (n + 1)) ≃ Option (Fin n) × Option (Fin n) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun p => (A (e p)).toAffineMap, fun x _ => ?_⟩
  rcases exists_secondWeight_eq (S := Finset.univ) (c := F) (w := x) with h | ⟨a, -, h⟩
  · exact ⟨e.symm (none, none), by simp [A, v, h]⟩
  · rcases h with h | ⟨b, -, h⟩
    · exact ⟨e.symm (some a, none), by simp [A, v, h]⟩
    · exact ⟨e.symm (some a, some b), by simp [A, v, h]⟩

/-- The pieces of the push are below a tower. -/
theorem boundaryPush_count_le (n : ℕ) :
    64 ^ 2 ^ n * ((n + 1) * (n + 1)) ^ 2 ^ n ≤ iteratedExp 4 (n + 4) :=
  calc 64 ^ 2 ^ n * ((n + 1) * (n + 1)) ^ 2 ^ n
      ≤ (2 ^ 6) ^ 2 ^ n * (2 ^ (n + 1) * 2 ^ (n + 1)) ^ 2 ^ n :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left
          (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le) _)
    _ = 2 ^ ((2 * n + 8) * 2 ^ n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ iteratedExp 3 (n + 4) := by
        rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
        refine Nat.pow_le_pow_right two_pos ?_
        calc (2 * n + 8) * 2 ^ n ≤ 2 ^ (n + 4) * 2 ^ n := by
              refine Nat.mul_le_mul_right _ ?_
              have := (Nat.lt_two_pow_self : n < 2 ^ n)
              rw [pow_add]
              omega
          _ = 2 ^ (n + 4 + n) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ 2 ^ (n + 4) := Nat.pow_le_pow_right two_pos (by
              have := (Nat.lt_two_pow_self : n < 2 ^ n)
              rw [pow_add]
              omega)
    _ ≤ iteratedExp 4 (n + 4) := iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **The boundary push.**  The uncusped part goes into the truncation, a boundary face parallel
to itself to the level of the truncation, with boundedly many affine pieces. -/
theorem exists_boundaryPush (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (huniq : ∀ s ∈ K.faces, Disjoint s A → ∀ a ∈ A, ∀ b ∈ A,
      insert a s ∈ K.faces → insert b s ∈ K.faces → a = b) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ π : (Fin n → ℝ) → Fin n → ℝ,
      ContinuousOn π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) ∧
      MapsTo π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) (truncation K A c) ∧
      HasPiecesOn (iteratedExp 4 (n + 4)) π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) ∧
      ∀ x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}, ∀ a ∈ A,
        ((∃ s ∈ K.faces, Disjoint s A ∧ insert a s ∈ K.faces ∧ x ∈ closedFace s) →
          π x = c • Pi.single a (1 : ℝ) + (1 - c) • x) ∧
        (π x a = c → ∃ s ∈ K.faces, Disjoint s A ∧ insert a s ∈ K.faces ∧ x ∈ closedFace s) ∧
        ∀ i ∉ A, x i = 0 → π x i = 0 := by
  let Bd : Finset (Finset (Fin n)) := Finset.univ.filter fun F =>
    F ∈ K.faces ∧ Disjoint F A ∧ ∃ a ∈ A, insert a F ∈ K.faces
  let tip : Finset (Fin n) → Fin n → ℝ := fun F i =>
    if i ∈ A ∧ insert i F ∈ K.faces then 1 else 0
  let bary : Finset (Fin n) → Fin n → ℝ := fun F i => if i ∈ F then (F.card : ℝ)⁻¹ else 0
  -- the total weight on the boundary, the weight shifted and the three rules
  let W : (Finset (Fin n) → ℝ) → ℝ := fun α => ∑ F ∈ Bd, α F
  let shifted : (Finset (Fin n) → ℝ) → ℝ := fun α => max 0 (2 * W α - 1)
  let fB : (Finset (Fin n) → ℝ) → ℝ → ℝ := fun α S => S + min (1 - W α) S
  let fO : (Finset (Fin n) → ℝ) → ℝ → ℝ := fun α S => max 0 (S - W α)
  let fT : (Finset (Fin n) → ℝ) → ℝ → ℝ := fun α S => min (fB α S) (shifted α)
  let kept : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ := fun α F =>
    if F ∈ Bd then layerShare Bd α (fB α) F else layerShare Bdᶜ α (fO α) F
  let moved : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ := fun α F =>
    if F ∈ Bd then layerShare Bd α (fT α) F else 0
  let Γ : (Finset (Fin n) → ℝ) → Fin n → ℝ := fun α =>
    ∑ F, ((kept α F - c * moved α F) • bary F + (c * moved α F) • tip F)
  let wt : (Fin n → ℝ) → Finset (Fin n) → ℝ := fun x F => secondWeight Finset.univ x F
  -- the facts at one point
  have hpoint : ∀ x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0},
      (∀ F, kept (wt x) F ≠ 0 → 0 < wt x F) ∧
      (∀ F, 0 ≤ moved (wt x) F ∧ moved (wt x) F ≤ kept (wt x) F) ∧
      ∑ F, kept (wt x) F = 1 ∧ ∑ F, moved (wt x) F = shifted (wt x) ∧
      (0 < shifted (wt x) → ∃ F ∈ Bd, ∀ G, kept (wt x) G ≠ 0 → G ∈ Bd ∧ G ⊆ F) ∧
      (∀ F, 0 < wt x F → F.Nonempty ∧ ∀ i ∈ F, x i ≠ 0) := by
    rintro x ⟨hxK, hxA⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxK
    have hnn : ∀ F, 0 ≤ wt x F := fun F => secondWeight_nonneg
    have hpos : ∀ F, 0 < wt x F → F.Nonempty ∧ ∀ i ∈ F, x i ≠ 0 := fun F hF =>
      ⟨(outerBound_lt_of_secondWeight_pos hF).1, fun i hi => (pos_of_secondWeight_pos hF hi).ne'⟩
    have hnest : ∀ F G, wt x F ≠ 0 → wt x G ≠ 0 → F ⊆ G ∨ G ⊆ F := fun F G hF hG =>
      secondWeight_nested (Finset.subset_univ _) (Finset.subset_univ _)
        ((hnn F).lt_of_ne' hF) ((hnn G).lt_of_ne' hG)
    have hinj : ∀ F G, wt x F ≠ 0 → wt x G ≠ 0 → F.card = G.card → F = G := fun F G hF hG he =>
      (hnest F G hF hG).elim (fun h => Finset.eq_of_subset_of_card_le h he.ge)
        fun h => (Finset.eq_of_subset_of_card_le h he.le).symm
    have hW0 : 0 ≤ W (wt x) := Finset.sum_nonneg fun F _ => hnn F
    have htot : W (wt x) + ∑ F ∈ Bdᶜ, wt x F = 1 := by
      rw [Finset.sum_add_sum_compl, ← Finset.powerset_univ]
      exact (sum_secondWeight fun i _ => hxs.1.1 i).trans hxs.1.2
    have hW1 : W (wt x) ≤ 1 := by
      linarith [Finset.sum_nonneg fun F (_ : F ∈ Bdᶜ) => hnn F]
    have hB : ∀ {S S'}, S ≤ S' → fB (wt x) S ≤ fB (wt x) S' := fun {S S'} h =>
      add_le_add h (min_le_min_left _ h)
    have hO : ∀ {S S'}, S ≤ S' → fO (wt x) S ≤ fO (wt x) S' := fun {S S'} h =>
      max_le_max le_rfl (by linarith)
    have hk : ∀ F, 0 ≤ kept (wt x) F := fun F => by
      by_cases hF : F ∈ Bd <;> simp only [kept, hF, if_true, if_false, layerShare, sub_nonneg]
      exacts [hB (le_add_of_nonneg_right (hnn F)), hO (le_add_of_nonneg_right (hnn F))]
    have hm : ∀ F, 0 ≤ moved (wt x) F ∧ moved (wt x) F ≤ kept (wt x) F := fun F => by
      refine ⟨?_, ?_⟩ <;> by_cases hF : F ∈ Bd <;>
        simp only [moved, kept, hF, if_true, if_false, le_refl, layerShare, sub_nonneg]
      · exact min_le_min_right _ (hB (le_add_of_nonneg_right (hnn F)))
      · have h := hB (le_add_of_nonneg_right (hnn F)
          (a := ∑ G ∈ Bd with G.card < F.card, wt x G))
        simp only [fT]
        rcases min_cases (fB (wt x) ((∑ G ∈ Bd with G.card < F.card, wt x G) + wt x F))
          (shifted (wt x)) with h1 | h1 <;>
          rcases min_cases (fB (wt x) (∑ G ∈ Bd with G.card < F.card, wt x G))
            (shifted (wt x)) with h2 | h2 <;> linarith [h1.1, h2.1, h1.2, h2.2]
      · exact hO (le_add_of_nonneg_right (hnn F))
    have hsum : ∀ (D : Finset (Finset (Fin n))) f,
        ∑ F ∈ D, layerShare D (wt x) f F = f (∑ F ∈ D, wt x F) - f 0 := fun D f =>
      sum_layerShare f fun F _ G _ => hinj F G
    have hshift : fT (wt x) (W (wt x)) = shifted (wt x) ∧ fT (wt x) 0 = 0 := by
      simp only [fT, fB, shifted]
      constructor
      · refine min_eq_right (max_le (by linarith [le_min (sub_nonneg.2 hW1) hW0]) ?_)
        rcases min_cases (1 - W (wt x)) (W (wt x)) with h | h <;> linarith [h.1]
      · rw [min_eq_right (sub_nonneg.2 hW1), add_zero, min_eq_left (le_max_left _ _)]
    have hBsum : ∑ F ∈ Bd, kept (wt x) F = W (wt x) + min (1 - W (wt x)) (W (wt x)) := by
      rw [Finset.sum_congr rfl (g := layerShare Bd (wt x) (fB (wt x))) fun F hF => if_pos hF,
        hsum]
      simp [fB, W, min_eq_right (sub_nonneg.2 hW1)]
    have hOsum : ∑ F ∈ Bdᶜ, kept (wt x) F = max 0 (1 - W (wt x) - W (wt x)) := by
      rw [Finset.sum_congr rfl (g := layerShare Bdᶜ (wt x) (fO (wt x)))
        fun F hF => if_neg (Finset.mem_compl.1 hF), hsum]
      simp only [fO, show ∑ F ∈ Bdᶜ, wt x F = 1 - W (wt x) by linarith, zero_sub,
        max_eq_left (neg_nonpos.2 hW0), sub_zero]
    have hkpos : ∀ F, kept (wt x) F ≠ 0 → 0 < wt x F := fun F hne =>
      (hnn F).lt_of_ne' fun h0 => hne (by simp [kept, layerShare, h0])
    refine ⟨hkpos, hm, ?_, ?_, fun hsh => ?_, hpos⟩
    · rw [← Finset.sum_add_sum_compl Bd, hBsum, hOsum]
      rcases le_total (1 - W (wt x)) (W (wt x)) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    · rw [← Finset.sum_subset (Finset.subset_univ Bd) fun F _ hF => if_neg hF,
        Finset.sum_congr rfl (g := layerShare Bd (wt x) (fT (wt x))) fun F hF => if_pos hF,
        hsum, hshift.1, hshift.2, sub_zero]
    · have hhalf : 1 < 2 * W (wt x) := by
        by_contra hle
        simp [shifted, max_eq_left (show 2 * W (wt x) - 1 ≤ 0 by linarith)] at hsh
      have hzero : ∀ F ∈ Bdᶜ, kept (wt x) F = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun F _ => hk F).1
          (hOsum.trans (max_eq_left (by linarith)))
      obtain ⟨F₀, hF₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show W (wt x) ≠ 0 by linarith)
      obtain ⟨F, hF, hmax⟩ := (Bd.filter fun F => wt x F ≠ 0).exists_max_image Finset.card
        ⟨F₀, Finset.mem_filter.2 ⟨hF₀, hne₀⟩⟩
      rw [Finset.mem_filter] at hF
      refine ⟨F, hF.1, fun G hG => ?_⟩
      have hGB : G ∈ Bd := by_contra fun hn => hG (hzero G (Finset.mem_compl.2 hn))
      have hG0 := (hkpos G hG).ne'
      refine ⟨hGB, ?_⟩
      rcases hnest G F hG0 hF.2 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmax G (Finset.mem_filter.2 ⟨hGB, hG0⟩))).ge
  have htip : ∀ {F a}, F ∈ Bd → a ∈ A → insert a F ∈ K.faces → tip F = Pi.single a 1 := by
    intro F a hF ha hins
    funext i
    rw [Pi.single_apply]
    obtain ⟨hFK, hFA, -⟩ := (Finset.mem_filter.1 hF).2
    refine if_congr ⟨fun h => huniq F hFK hFA i h.1 a ha h.2 hins, ?_⟩ rfl rfl
    rintro rfl
    exact ⟨ha, hins⟩
  have hbary : ∀ {F : Finset (Fin n)}, F.Nonempty → ∑ i, bary F i = 1 := fun {F} hF => by
    simp [bary, (Nat.cast_ne_zero (R := ℝ)).2 hF.card_pos.ne']
  have hmem : ∀ {F}, F ∈ Bd → F ∈ K.faces ∧ Disjoint F A ∧ ∃ a ∈ A, insert a F ∈ K.faces :=
    fun hF => (Finset.mem_filter.1 hF).2
  have hval : ∀ x i, Γ (wt x) i = ∑ F, ((kept (wt x) F - c * moved (wt x) F) * bary F i +
      c * moved (wt x) F * tip F i) := fun x i => by simp [Γ, Finset.sum_apply]
  refine ⟨fun x => Γ (wt x), ?_, ?_, ?_, ?_⟩
  · have hwt : Continuous wt := continuous_pi fun F => continuous_secondWeight
    have hW : Continuous W := continuous_finsetSum _ fun F _ => continuous_apply F
    have hΓ : Continuous Γ := by
      have hB : ∀ {g : (Finset (Fin n) → ℝ) → ℝ}, Continuous g → Continuous fun α => fB α (g α) :=
        fun hg => hg.add ((continuous_const.sub hW).min hg)
      have hO : ∀ {g : (Finset (Fin n) → ℝ) → ℝ}, Continuous g → Continuous fun α => fO α (g α) :=
        fun hg => continuous_const.max (hg.sub hW)
      have hT : ∀ {g : (Finset (Fin n) → ℝ) → ℝ}, Continuous g → Continuous fun α => fT α (g α) :=
        fun hg => (hB hg).min
          (continuous_const.max ((continuous_const.mul hW).sub continuous_const))
      have hS : ∀ (D : Finset (Finset (Fin n))) F,
          Continuous fun α : Finset (Fin n) → ℝ => ∑ G ∈ D with G.card < F, α G :=
        fun D F => continuous_finsetSum _ fun G _ => continuous_apply G
      refine continuous_finsetSum _ fun F _ => ?_
      have hk : Continuous fun α => kept α F := by
        by_cases hF : F ∈ Bd <;> simp only [kept, hF, if_true, if_false, layerShare]
        exacts [(hB ((hS _ _).add (continuous_apply F))).sub (hB (hS _ _)),
          (hO ((hS _ _).add (continuous_apply F))).sub (hO (hS _ _))]
      have hm : Continuous fun α => c * moved α F := by
        refine continuous_const.mul ?_
        by_cases hF : F ∈ Bd <;> simp only [moved, hF, if_true, if_false, layerShare]
        exacts [(hT ((hS _ _).add (continuous_apply F))).sub (hT (hS _ _)), continuous_const]
      exact ((hk.sub hm).smul continuous_const).add (hm.smul continuous_const)
    exact (hΓ.comp hwt).continuousOn
  · intro x hx
    show Γ (wt x) ∈ truncation K A c
    obtain ⟨hk, hm, hk1, hm1, hbd, hpos⟩ := hpoint x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx.1
    have hmB : ∀ F, moved (wt x) F ≠ 0 → F ∈ Bd := fun F hne =>
      by_contra fun hn => hne (if_neg hn)
    have hkept : ∀ F, kept (wt x) F ≠ 0 → F.Nonempty ∧ ∀ i ∈ F, i ∈ s ∧ i ∉ A := fun F hne =>
      ⟨(hpos F (hk F hne)).1, fun i hi =>
        ⟨mem_of_mem_closedFace_of_ne_zero hxs ((hpos F (hk F hne)).2 i hi),
          fun hiA => (hpos F (hk F hne)).2 i hi (hx.2 i hiA)⟩⟩
    have hsum : ∑ i, Γ (wt x) i = 1 := by
      simp only [hval]
      rw [Finset.sum_comm, ← hk1]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rcases eq_or_ne (kept (wt x) F) 0 with h0 | h0
      · simp [h0, le_antisymm ((hm F).2.trans h0.le) (hm F).1]
      rw [hbary (hkept F h0).1]
      rcases eq_or_ne (moved (wt x) F) 0 with h1 | h1
      · simp [h1]
      obtain ⟨a, ha, hins⟩ := (hmem (hmB F h1)).2.2
      rw [htip (hmB F h1) ha hins, Finset.sum_pi_single' a (1 : ℝ) Finset.univ]
      simp
    have hnn : ∀ i, 0 ≤ Γ (wt x) i := fun i => by
      rw [hval]
      refine Finset.sum_nonneg fun F _ => add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg
        (mul_nonneg hc.1.le (hm F).1) ?_)
      · nlinarith [(hm F).1, (hm F).2, hc.2]
      · simp only [bary]; split_ifs <;> positivity
      · simp only [tip]; split_ifs <;> positivity
    have hcusp : ∀ a ∈ A, Γ (wt x) a ≤ c * shifted (wt x) := fun a ha => by
      rw [hval, ← hm1, Finset.mul_sum]
      refine Finset.sum_le_sum fun F _ => ?_
      have h1 : (kept (wt x) F - c * moved (wt x) F) * bary F a = 0 := by
        rcases eq_or_ne (kept (wt x) F) 0 with h0 | h0
        · simp [h0, le_antisymm ((hm F).2.trans h0.le) (hm F).1]
        · simp [bary, show a ∉ F from fun haF => ((hkept F h0).2 a haF).2 ha]
      rw [h1, zero_add]
      refine mul_le_of_le_one_right (mul_nonneg hc.1.le (hm F).1) ?_
      simp only [tip]; split_ifs <;> norm_num
    refine ⟨?_, fun a ha => (hcusp a ha).trans (mul_le_of_le_one_right hc.1.le ?_)⟩
    · refine mem_stdRealization_iff.2 ?_
      by_cases hsh : 0 < shifted (wt x)
      · obtain ⟨F, hF, hsub⟩ := hbd hsh
        obtain ⟨-, -, a, ha, hins⟩ := hmem hF
        refine ⟨insert a F, hins, hnn, hsum, fun i hi => ?_⟩
        rw [Finset.mem_insert, not_or] at hi
        rw [hval]
        refine Finset.sum_eq_zero fun G _ => ?_
        rcases eq_or_ne (kept (wt x) G) 0 with h0 | h0
        · simp [h0, le_antisymm ((hm G).2.trans h0.le) (hm G).1]
        obtain ⟨hGB, hGF⟩ := hsub G h0
        have hGa : insert a G ∈ K.faces :=
          (K.isRelLowerSet_faces hins).2 (Finset.insert_subset_insert a hGF) (by simp)
        have hiG : i ∉ G := fun h => hi.2 (hGF h)
        simp [htip hGB ha hGa, hi.1, bary, hiG]
      · have hzero : ∀ G, moved (wt x) G = 0 := fun G => by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun G _ => (hm G).1).1
            (hm1.trans (le_antisymm (not_lt.1 hsh) (le_max_left _ _)))
          exact this G (Finset.mem_univ G)
        refine ⟨s, hs, hnn, hsum, fun i hi => ?_⟩
        rw [hval]
        refine Finset.sum_eq_zero fun G _ => ?_
        rcases eq_or_ne (kept (wt x) G) 0 with h0 | h0
        · simp [h0, hzero]
        · simp [bary, hzero, show i ∉ G from fun hiG => hi ((hkept G h0).2 i hiG).1]
    · rw [← hm1, ← hk1]
      exact Finset.sum_le_sum fun F _ => (hm F).2
  · let sumL : Finset (Finset (Fin n)) → (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ :=
      fun D => ∑ G ∈ D, LinearMap.proj G
    have hlin : ∀ l : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ,
        HasPiecesOn 1 (fun α => l α) univ ∧ HasPiecesOn 2 (fun α => fB α (l α)) univ ∧
        HasPiecesOn 2 (fun α => fO α (l α)) univ ∧ HasPiecesOn 4 (fun α => fT α (l α)) univ := by
      intro l
      have hWl : ∀ α, sumL Bd α = W α := fun α => by simp [sumL, W, LinearMap.sum_apply]
      let one : (Finset (Fin n) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1
      have hB : HasPiecesOn 2 (fun α => fB α (l α)) univ := by
        refine ⟨![l.toAffineMap + (one - (sumL Bd).toAffineMap), l.toAffineMap + l.toAffineMap],
          fun α _ => ?_⟩
        rcases min_choice (1 - W α) (l α) with h | h
        exacts [⟨0, by simp [fB, h, one, hWl]⟩, ⟨1, by simp [fB, h]⟩]
      have hS : HasPiecesOn 2 shifted univ := by
        refine ⟨![0, (2 : ℝ) • (sumL Bd).toAffineMap - one], fun α _ => ?_⟩
        rcases max_choice 0 (2 * W α - 1) with h | h
        exacts [⟨0, by simp [shifted, h]⟩, ⟨1, by simp [shifted, h, one, hWl]⟩]
      refine ⟨hasPiecesOn_affine l.toAffineMap _, hB, ?_, hB.min hS⟩
      refine ⟨![0, l.toAffineMap - (sumL Bd).toAffineMap], fun α _ => ?_⟩
      rcases max_choice 0 (l α - W α) with h | h
      exacts [⟨0, by simp [fO, h]⟩, ⟨1, by simp [fO, h, hWl]⟩]
    have hterm : ∀ F, HasPiecesOn 64 (fun α => (kept α F, moved α F)) univ := fun F => by
      have hs : ∀ (D : Finset (Finset (Fin n))) α, ∑ G ∈ D with G.card < F.card, α G =
          sumL (D.filter fun G => G.card < F.card) α := fun D α => by
        simp [sumL, LinearMap.sum_apply]
      have hs' : ∀ (l : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ) α,
          l α + α F = (l + (LinearMap.proj F : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ)) α := fun l α => rfl
      by_cases hF : F ∈ Bd <;> simp only [kept, moved, hF, if_true, if_false, layerShare, hs, hs']
      · exact ((hlin _).2.1.sub (hlin _).2.1).prodMk ((hlin _).2.2.2.sub (hlin _).2.2.2)
      · refine HasPiecesOn.mono (K := 2 * 2 * 1) ?_ (by norm_num)
        exact ((hlin _).2.2.1.sub (hlin _).2.2.1).prodMk
          (hasPiecesOn_affine (AffineMap.const ℝ _ (0 : ℝ)) _)
    let comb : (Finset (Fin n) → ℝ × ℝ) →ₗ[ℝ] Fin n → ℝ := ∑ F,
      ((LinearMap.fst ℝ ℝ ℝ - c • LinearMap.snd ℝ ℝ ℝ).smulRight (bary F) +
        (c • LinearMap.snd ℝ ℝ ℝ).smulRight (tip F)) ∘ₗ LinearMap.proj F
    have hΓ : HasPiecesOn (64 ^ 2 ^ n) Γ univ := by
      have := (HasPiecesOn.pi hterm).affine_comp comb.toAffineMap
      simp only [Fintype.card_finset, Fintype.card_fin] at this
      refine this.congr fun α _ => ?_
      simp [comb, Γ, LinearMap.sum_apply]
    have hwt := HasPiecesOn.pi fun F : Finset (Fin n) => hasPiecesOn_secondWeight F
    simp only [Fintype.card_finset, Fintype.card_fin] at hwt
    exact ((hΓ.comp hwt (mapsTo_univ _ _)).mono_set (subset_univ _)).mono
      (boundaryPush_count_le n)
  · intro x hx a ha
    show (_ → Γ (wt x) = _) ∧ (Γ (wt x) a = c → _) ∧ ∀ i ∉ A, x i = 0 → Γ (wt x) i = 0
    obtain ⟨hk, hm, hk1, hm1, hbd, hpos⟩ := hpoint x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx.1
    refine ⟨?_, fun hpa => ?_, fun i hi hxi => ?_⟩
    · rintro ⟨s, hs, hsA, hins, hxs⟩
      -- all weights are on faces of `s`, with the tip `a`
      have hall : ∀ F, wt x F ≠ 0 → F ∈ Bd ∧ insert a F ∈ K.faces := fun F hF => by
        obtain ⟨hne, hFx⟩ := hpos F (secondWeight_nonneg.lt_of_ne' hF)
        have hFs : F ⊆ s := fun i hi => mem_of_mem_closedFace_of_ne_zero hxs (hFx i hi)
        have hFins : insert a F ∈ K.faces :=
          (K.isRelLowerSet_faces hins).2 (Finset.insert_subset_insert a hFs) (by simp)
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (K.isRelLowerSet_faces hs).2 hFs hne,
          hsA.mono_left hFs, a, ha, hFins⟩, hFins⟩
      have htot : ∑ F, wt x F = 1 := by
        rw [← Finset.powerset_univ]
        exact (sum_secondWeight fun i _ => hxt.1.1 i).trans hxt.1.2
      have hW : W (wt x) = 1 := by
        rw [← htot]
        exact Finset.sum_subset (Finset.subset_univ _) fun F _ hF =>
          by_contra fun h0 => hF (hall F h0).1
      have hS : ∀ F, 0 ≤ ∑ G ∈ Bd with G.card < F, wt x G := fun F =>
        Finset.sum_nonneg fun G _ => secondWeight_nonneg
      have hS1 : ∀ F, (∑ G ∈ Bd with G.card < F, wt x G) ≤ 1 := fun F =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun G _ _ => secondWeight_nonneg).trans hW.le
      have hid : ∀ F ∈ Bd, kept (wt x) F = wt x F ∧ moved (wt x) F = wt x F := by
        intro F hF
        have hle : (∑ G ∈ Bd with G.card < F.card, wt x G) + wt x F ≤ 1 := by
          rw [← hW, add_comm,
            ← Finset.sum_insert (show F ∉ Bd.filter fun G => G.card < F.card by simp)]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.insert_subset hF (Finset.filter_subset _ _)) fun G _ _ => secondWeight_nonneg
        have hfix : ∀ S, 0 ≤ S → S ≤ 1 → fB (wt x) S = S ∧ fT (wt x) S = S := fun S h0 h1 => by
          simp only [fT, fB, shifted, hW, sub_self, min_eq_left h0, add_zero]
          norm_num [h1]
        obtain ⟨h1, h2⟩ := hfix _ (hS F.card) (hS1 F.card)
        obtain ⟨h3, h4⟩ := hfix ((∑ G ∈ Bd with G.card < F.card, wt x G) + wt x F)
          (add_nonneg (hS F.card) secondWeight_nonneg) hle
        simp only [kept, moved, hF, if_true, layerShare, h1, h2, h3, h4, add_sub_cancel_left,
          and_self]
      funext i
      have hrec : ∑ F, wt x F * bary F i = x i := by
        have := sum_secondWeight_div (S := Finset.univ) (w := x) (fun j _ => hxt.1.1 j)
          (Finset.mem_univ i)
        rw [← this, Finset.powerset_univ, Finset.sum_filter]
        exact Finset.sum_congr rfl fun F _ => by simp [wt, bary, div_eq_mul_inv]
      rw [hval, Finset.sum_congr rfl (g := fun F => (1 - c) * (wt x F * bary F i) +
        wt x F * (c * (Pi.single a (1 : ℝ) : Fin n → ℝ) i)) fun F _ => ?_,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hrec, htot]
      · simp
        ring
      · rcases eq_or_ne (wt x F) 0 with h0 | h0
        · simp [kept, moved, layerShare, h0]
        · obtain ⟨hFB, hFins⟩ := hall F h0
          rw [(hid F hFB).1, (hid F hFB).2, htip hFB ha hFins]
          ring
    · obtain ⟨F₁, -, hF₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hval x a).symm.trans hpa |>.trans_ne hc.1.ne')
      have hb : ∀ F, (kept (wt x) F - c * moved (wt x) F) * bary F a = 0 := fun F => by
        rcases eq_or_ne (kept (wt x) F) 0 with h0 | h0
        · simp [h0, le_antisymm ((hm F).2.trans h0.le) (hm F).1]
        · simp [bary, show a ∉ F from fun haF => (hpos F (hk F h0)).2 a haF (hx.2 a ha)]
      rw [hb, zero_add] at hF₁
      have hins₁ : insert a F₁ ∈ K.faces :=
        by_contra fun hn => hF₁ (by simp [tip, hn])
      have hm0 : moved (wt x) F₁ ≠ 0 := fun h0 => hF₁ (by simp [h0])
      have hfull : 1 ≤ shifted (wt x) := by
        refine le_of_mul_le_mul_left ?_ hc.1
        rw [mul_one, ← hm1, Finset.mul_sum]
        refine hpa.symm.le.trans ?_
        rw [hval]
        refine Finset.sum_le_sum fun F _ => ?_
        rw [hb, zero_add]
        refine mul_le_of_le_one_right (mul_nonneg hc.1.le (hm F).1) ?_
        simp only [tip]; split_ifs <;> norm_num
      have hW : W (wt x) = 1 := by
        have hle : W (wt x) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bd)
            fun F _ _ => secondWeight_nonneg).trans_eq (by
              rw [← Finset.powerset_univ]
              exact (sum_secondWeight fun i _ => hxt.1.1 i).trans hxt.1.2)
        simp only [shifted, le_max_iff, not_le.2 zero_lt_one, false_or] at hfull
        linarith
      obtain ⟨F₀, hF₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW.trans_ne one_ne_zero)
      obtain ⟨F, hF, hmax⟩ := (Bd.filter fun F => wt x F ≠ 0).exists_max_image Finset.card
        ⟨F₀, Finset.mem_filter.2 ⟨hF₀, hne₀⟩⟩
      rw [Finset.mem_filter] at hF
      obtain ⟨hFK, hFA, b, hb', hbins⟩ := hmem hF.1
      have hsub : ∀ G, wt x G ≠ 0 → G ⊆ F := fun G hG => by
        have hGB : G ∈ Bd := by
          by_contra hn
          have hrest : ∑ G ∈ Bdᶜ, wt x G = 0 := by
            have : W (wt x) + ∑ G ∈ Bdᶜ, wt x G = 1 := by
              rw [Finset.sum_add_sum_compl, ← Finset.powerset_univ]
              exact (sum_secondWeight fun i _ => hxt.1.1 i).trans hxt.1.2
            linarith
          exact hG ((Finset.sum_eq_zero_iff_of_nonneg fun G _ => secondWeight_nonneg).1 hrest G
            (Finset.mem_compl.2 hn))
        rcases secondWeight_nested (Finset.subset_univ G) (Finset.subset_univ F)
          (secondWeight_nonneg.lt_of_ne' hG) (secondWeight_nonneg.lt_of_ne' hF.2) with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hmax G (Finset.mem_filter.2 ⟨hGB, hG⟩))).ge
      have hab : b = a := by
        have hk₁ : kept (wt x) F₁ ≠ 0 := fun h0 =>
          hm0 (le_antisymm ((hm F₁).2.trans h0.le) (hm F₁).1)
        have hF₁B : F₁ ∈ Bd := by_contra fun hn => hm0 (if_neg hn)
        obtain ⟨hF₁K, hF₁A, -⟩ := hmem hF₁B
        exact huniq F₁ hF₁K hF₁A b hb' a ha ((K.isRelLowerSet_faces hbins).2
          (Finset.insert_subset_insert b (hsub F₁ (hk F₁ hk₁).ne')) (by simp)) hins₁
      refine ⟨F, hFK, hFA, hab ▸ hbins, hxt.1, fun i hi => ?_⟩
      have := sum_secondWeight_div (S := Finset.univ) (w := x) (fun j _ => hxt.1.1 j)
        (Finset.mem_univ i)
      rw [← this]
      refine Finset.sum_eq_zero fun G hG => ?_
      rcases eq_or_ne (wt x G) 0 with h0 | h0
      · simp only [wt] at h0
        simp [h0]
      · exact absurd (hsub G h0 (Finset.mem_filter.1 hG).2) hi
    · show Γ (wt x) i = 0
      rw [hval]
      refine Finset.sum_eq_zero fun F _ => ?_
      rcases eq_or_ne (kept (wt x) F) 0 with h0 | h0
      · simp [h0, le_antisymm ((hm F).2.trans h0.le) (hm F).1]
      · have hiF : i ∉ F := fun hiF => (hpos F (hk F h0)).2 i hiF hxi
        simp [bary, tip, hiF, hi]

end LowDimensionalTopology.Tower
