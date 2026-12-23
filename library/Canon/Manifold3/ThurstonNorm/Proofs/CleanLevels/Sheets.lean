/-
The components of a minimal surface in a fibred class, seen in the sheets of the line times the
fibre.
-/
import Canon.Bridge.Proofs.Surface.SheetPieces
import Canon.Lemmas.CircleFibration.BandCollar

/-!
# A minimal surface in a fibred class, sheet by sheet

Let `f : N → S¹` be covered by `ℝ × F`, the fibre `F` cut into `d` surfaces of type `(g, n)`, and
let the level `h⁻¹ p` of a map in the class of `f`, a product near `p`, be cut into surfaces of
complexity at most `d χ₋(g, n)` in all. In each sheet `ℝ × X i` one piece carries the fundamental
group of `X i` and every other piece has complexity zero and is null: some integer function is
locally constant off it and grows by one across it. So without such pieces every lift of the level
to a sheet is one surface with the fundamental group of the sheet.

## Main results

* `Manifold3.CleanLevels.exists_jump_of_chiMinusOfType_eq_zero`
* `Manifold3.CleanLevels.bijective_map_sheetLevel`
-/

noncomputable section

open Set Function Topology Filter Surface
open scoped Real

namespace Manifold3.CleanLevels

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] {f : C(N, Circle)}
  {b₀ : Circle} {q : C(ℝ × ↥(f ⁻¹' {b₀}), N)} (hq : IsCoveringMap q)
  (hqf : ∀ a, f (q a) = b₀ * Circle.exp a.1) (hqi : ∀ s y y', q (s, y) = q (s, y') → y = y')
  (hqs : ∀ x s, f x = b₀ * Circle.exp s → ∃ y, q (s, y) = x)
  {d g n : ℕ} {X : Fin d → Set ↥(f ⁻¹' {b₀})} (hXo : ∀ i, IsOpen (X i))
  (hXd : Pairwise fun i j => Disjoint (X i) (X j)) (hXu : ⋃ i, X i = univ)
  (hXt : ∀ i, IsOfType (X i) g n 0)
  {h : C(N, Circle)} {L : C(N, ℝ)} (hL : ∀ x, h x = f x * Circle.exp (L x))
  {p : Circle} {U : Set Circle} (hU : IsOpen U) (hp : p ∈ U)
  {e : ↥(h ⁻¹' U) ≃ₜ ↥U × ↥(h ⁻¹' {p})} (he : ∀ x, ((e x).1 : Circle) = h x)
  {k : ℕ} {C : Fin k → Set ↥(h ⁻¹' {p})} {g' n' : Fin k → ℕ} (hCo : ∀ j, IsOpen (C j))
  (hCd : Pairwise fun i j => Disjoint (C i) (C j)) (hCu : ⋃ j, C j = univ)
  (hCt : ∀ j, IsOfType (C j) (g' j) (n' j) 0)
  (hsum : ∑ j, chiMinusOfType (g' j) (n' j) ≤ d * chiMinusOfType g n)

omit [T2Space N] in
include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **The pieces sheet by sheet.** The band about the level is a collar. In each sheet one piece
has the complexity of the fibre piece, boundary with it and, when this is positive, its fundamental
group; the other pieces have complexity zero and a step with a lift of compact support. -/
theorem exists_sheet_pieces {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p) :
    ∃ (ε : ℝ) (ρ : C(ℝ, ℝ)) (c : ↥(h ⁻¹' {p}) × Ioo (-1 : ℝ) 1 → ℝ × ↥(f ⁻¹' {b₀}))
      (J : Fin d → Fin k),
      (0 < ε ∧ ε ≤ π) ∧ ((∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) ∧ ∀ t ≥ (1 / 2 : ℝ), ρ t = 1) ∧
      IsOpenEmbedding c ∧ IsOpenEmbedding (q ∘ c) ∧
      (∀ z, h (q (c z)) = p * Circle.exp (ε * z.2)) ∧
      (∀ x, q (c (x, ⟨0, by norm_num⟩)) = x) ∧
      (∀ a (ha : a.1 + L (q a) = r₀), a = c (⟨q a, by
        show h (q a) = p
        rw [hL, hqf, mul_assoc, ← Circle.exp_add, ← hr₀, ha]⟩, ⟨0, by norm_num⟩)) ∧
      (∀ x, (c (x, ⟨0, by norm_num⟩)).1 + L (q (c (x, ⟨0, by norm_num⟩))) = r₀) ∧
      (∀ j i, (∃ x ∈ C j, ∃ t, (c (x, t)).2 ∈ X i) → ∀ x ∈ C j, ∀ t, (c (x, t)).2 ∈ X i) ∧
      (∀ i, (∀ x ∈ C (J i), ∀ t, (c (x, t)).2 ∈ X i) ∧
        (n' (J i) = 0 ↔ n = 0) ∧
        chiMinusOfType (g' (J i)) (n' (J i)) = chiMinusOfType g n ∧
        ∀ ψ : C(↥(C (J i)), ↥(X i)),
          (∀ x : ↥(C (J i)), (ψ x : ↥(f ⁻¹' {b₀})) = (c (x.1, ⟨0, by norm_num⟩)).2) →
          2 < 2 * g + n → ∀ x, Bijective (FundamentalGroup.map ψ x)) ∧
      ∀ j, (∀ i, J i ≠ j) → chiMinusOfType (g' j) (n' j) = 0 ∧
        (0 < chiMinusOfType g n → ∃ (Φ : C(ℝ × ↥(f ⁻¹' {b₀}), ℝ)) (K : Set _),
          IsCompact K ∧ (∀ a ∉ K, Φ a = 0) ∧
          (∀ z, z.1 ∈ C j → Circle.exp (Φ (c z)) = Circle.exp (2 * π * ρ z.2)) ∧
          ∀ a, (∀ z, z.1 ∈ C j → c z ≠ a) → Circle.exp (Φ a) = 1) := by
  classical
  obtain ⟨ε, c, hε, hεπ, hc, hqc, hcF, hch, hc0, hrange⟩ :=
    Topology.CircleBundle.exists_band_collar hq.isLocalHomeomorph hqi f hqf hqs h L hL hU hp e he
      hr₀
  let ρ : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (t + 1 / 2)), by fun_prop⟩
  obtain ⟨h0, h1⟩ := Surface.ramp_step ρ fun t => rfl
  have hcpt : CompactSpace ↥(h ⁻¹' {p}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h.continuous).isCompact
  have hXc : ∀ i, IsClosed (X i) := fun i => by
    rw [← isOpen_compl_iff, show (X i)ᶜ = ⋃ i' : {i' // i' ≠ i}, X i' from Subset.antisymm
      (fun y hy => by
        obtain ⟨i', hi'⟩ := mem_iUnion.1 (hXu ▸ mem_univ y)
        exact mem_iUnion.2 ⟨⟨i', fun h => hy (h ▸ hi')⟩, hi'⟩)
      (iUnion_subset fun i' => fun y hy => disjoint_left.1 (hXd i'.2) hy)]
    exact isOpen_iUnion fun i' => hXo i'
  -- the collar of a connected piece lies in one sheet
  have hone : ∀ j i, (∃ x ∈ C j, ∃ t, (c (x, t)).2 ∈ X i) →
      ∀ x ∈ C j, ∀ t, (c (x, t)).2 ∈ X i := fun j i ⟨x, hx, t, ht⟩ x' hx' t' => by
    have hconn : IsPreconnected ((fun z => (c z).2) '' (C j ×ˢ univ)) := by
      have := (hCt j).connectedSpace
      have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
      exact ((isPreconnected_iff_preconnectedSpace.2 inferInstance).prod
        isPreconnected_univ).image _ (continuous_snd.comp hc.continuous).continuousOn
    exact hconn.subset_isClopen ⟨hXc i, hXo i⟩ ⟨_, ⟨(x, t), ⟨hx, trivial⟩, rfl⟩, ht⟩
      ⟨(x', t'), ⟨hx', trivial⟩, rfl⟩
  have hne : ∀ j, (C j).Nonempty := fun j => by
    obtain ⟨x⟩ := (hCt j).connectedSpace.toNonempty
    exact ⟨x, x.2⟩
  have hsheet : ∀ j, ∃ i, ∀ x ∈ C j, ∀ t, (c (x, t)).2 ∈ X i := fun j => by
    obtain ⟨x, hx⟩ := hne j
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hXu ▸ mem_univ (c (x, ⟨0, by norm_num⟩)).2)
    exact ⟨i, hone j i ⟨x, hx, _, hi⟩⟩
  choose σ hσ using hsheet
  -- the collars in their sheets
  let κ : ∀ i, ↥(X i) × ℝ → ℝ × ↥(f ⁻¹' {b₀}) := fun i y => (y.2, y.1)
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun i =>
    (IsOpenEmbedding.id.prodMap (hXo i).isOpenEmbedding_subtypeVal).comp
      (Homeomorph.prodComm ↥(X i) ℝ).isOpenEmbedding
  let cs : ∀ i (j : {j // σ j = i}), ↥(C j) × Ioo (-1 : ℝ) 1 → ↥(X i) × ℝ := fun i j z =>
    (⟨(c (z.1.1, z.2)).2, by simpa only [j.2] using hσ j z.1 z.1.2 z.2⟩, (c (z.1.1, z.2)).1)
  have hcs : ∀ i j, IsOpenEmbedding (cs i j) := fun i j => IsOpenEmbedding.of_comp _ (hκ i)
    (show IsOpenEmbedding (fun z : ↥(C j) × Ioo (-1 : ℝ) 1 => c (z.1.1, z.2)) from
      hc.comp ((hCo j).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))
  have hcsd : ∀ i, Pairwise fun j j' => Disjoint (range (cs i j)) (range (cs i j')) := by
    rintro i j j' hjj
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    have hz : c (z'.1.1, z'.2) = c (z.1.1, z.2) := congrArg (κ i) hz'
    have hzz : z'.1.1 = z.1.1 := congrArg Prod.fst (hc.injective hz)
    exact disjoint_left.1 (hCd fun h => hjj (Subtype.ext h)) z.1.2 (hzz ▸ z'.1.2)
  -- the step of the band in each sheet
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, |L x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp L.continuous)).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  let B : ∀ i, C(↥(X i) × ℝ, ℝ) := fun i =>
    ⟨fun y => 2 * π * ρ (((κ i y).1 + L (q (κ i y)) - r₀) / ε),
      continuous_const.mul (ρ.continuous.comp ((((hκ i).continuous.fst).add
        (L.continuous.comp (q.continuous.comp (hκ i).continuous))).sub continuous_const
          |>.div_const ε))⟩
  have hBc : ∀ i j z, Circle.exp (B i (cs i j z)) = Circle.exp (2 * π * ρ z.2) := fun i j z => by
    show Circle.exp (2 * π * ρ (((c (z.1.1, z.2)).1 + L (q (c (z.1.1, z.2))) - r₀) / ε)) = _
    rw [hcF, mul_div_cancel_left₀ _ hε.ne']
  have hout : ∀ t : ℝ, ε ≤ |t| → Circle.exp (2 * π * ρ (t / ε)) = 1 := fun t ht => by
    rcases le_abs.1 ht with ht | ht
    · rw [h1 _ (by rw [ge_iff_le, le_div_iff₀ hε]; linarith), mul_one, Circle.exp_two_pi]
    · rw [h0 _ (by rw [div_le_iff₀ hε]; linarith), mul_zero, Circle.exp_zero]
  have hBout : ∀ i y, (∀ j, y ∉ range (cs i j)) → Circle.exp (B i y) = 1 := fun i y hy =>
    hout _ <| not_lt.1 fun hlt => by
      obtain ⟨⟨x, t⟩, hxt⟩ : κ i y ∈ range c := hrange ▸ hlt
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hCu ▸ mem_univ x)
      have hji : σ j = i := by
        by_contra hne'
        exact disjoint_left.1 (hXd hne') (hσ j x hj t) (hxt ▸ y.1.2)
      exact hy ⟨j, hji⟩ ⟨(⟨x, hj⟩, t), (hκ i).injective hxt⟩
  have hlow : ∀ i (x : ↥(X i)), ∀ t ≤ -(ε + M + |r₀|), B i (x, t) = 0 := fun i x t ht => by
    show 2 * π * ρ ((t + L (q (t, x.1)) - r₀) / ε) = 0
    rw [h0 _ (by rw [div_le_iff₀ hε]; linarith [abs_le.1 (hM (q (t, x.1))), neg_abs_le r₀]),
      mul_zero]
  have hup : ∀ i (x : ↥(X i)), ∀ t ≥ ε + M + |r₀|, B i (x, t) = 2 * π := fun i x t ht => by
    show 2 * π * ρ ((t + L (q (t, x.1)) - r₀) / ε) = 2 * π
    rw [h1 _ (by rw [ge_iff_le, le_div_iff₀ hε]
                 linarith [abs_le.1 (hM (q (t, x.1))), le_abs_self r₀]), mul_one]
  -- one piece of degree one in each sheet
  choose J₁ hJn hJχ hJb using fun i => (hXt i).exists_piece_degreeOne (fun j => hCt j.1) (hcs i)
    (hcsd i) h0 h1 (hBc i) (hBout i) (hlow i) (hup i)
  let J : Fin d → Fin k := fun i => (J₁ i).1
  have hJinj : Injective J := fun i i' hii =>
    (J₁ i).2.symm.trans ((congrArg σ hii).trans (J₁ i').2)
  have hJχ' : ∀ i, chiMinusOfType g n ≤ chiMinusOfType (g' (J i)) (n' (J i)) := hJχ
  have hsub : ∑ i, chiMinusOfType (g' (J i)) (n' (J i)) ≤
      ∑ j, chiMinusOfType (g' j) (n' j) := by
    rw [← Finset.sum_image (f := fun j => chiMinusOfType (g' j) (n' j))
      fun i _ i' _ h => hJinj h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hconst : ∑ _i : Fin d, chiMinusOfType g n = d * chiMinusOfType g n := by simp
  have hmono : ∑ _i : Fin d, chiMinusOfType g n ≤ ∑ i, chiMinusOfType (g' (J i)) (n' (J i)) :=
    Finset.sum_le_sum fun i _ => hJχ' i
  have heq : ∀ i, chiMinusOfType (g' (J i)) (n' (J i)) = chiMinusOfType g n := fun i =>
    ((Finset.sum_eq_sum_iff_of_le fun i _ => hJχ' i).1 (by omega) i (Finset.mem_univ i)).symm
  have hzero : ∀ j, (∀ i, J i ≠ j) → chiMinusOfType (g' j) (n' j) = 0 := fun j hj => by
    have hle : ∑ l ∈ insert j (Finset.univ.image J), chiMinusOfType (g' l) (n' l) ≤
        ∑ l, chiMinusOfType (g' l) (n' l) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simpa using hj), Finset.sum_image fun i _ i' _ h => hJinj h] at hle
    omega
  refine ⟨ε, ρ, c, J, ⟨hε, hεπ⟩, ⟨h0, h1⟩, hc, hqc, hch, hc0, fun a ha => ?_, fun x => ?_, hone,
    fun i => ⟨fun x hx t => by simpa only [(J₁ i).2] using hσ (J₁ i).1 x hx t, hJn i, heq i,
      fun ψ hψ hχ => hJb i ψ (fun x => Subtype.ext (hψ x)) hχ (heq i)⟩,
    fun j hj => ⟨hzero j hj, fun hpos => ?_⟩⟩
  · obtain ⟨⟨x, t⟩, hxt⟩ : a ∈ range c := hrange ▸ (by
      show |a.1 + L (q a) - r₀| < ε
      rw [ha, sub_self, abs_zero]; exact hε)
    have ht : ε * (t : ℝ) = 0 := by
      have := hcF (x, t)
      rw [hxt, ha, sub_self] at this
      exact this.symm
    obtain rfl : t = ⟨0, by norm_num⟩ :=
      Subtype.ext ((mul_eq_zero.1 ht).resolve_left hε.ne')
    conv_lhs => rw [← hxt]
    exact congrArg (fun u => c (u, _)) (Subtype.ext ((hc0 x).symm.trans (congrArg q hxt)))
  · have := hcF (x, ⟨0, by norm_num⟩)
    simp only [mul_zero] at this
    linarith
  · -- the step of a piece without complexity, extended by zero
    obtain ⟨Φ, K, hK, hΦ0, hΦc, hΦout⟩ :=
      (hXt (σ j)).exists_compactSupport_lift_of_chiMinusOfType_lt
      (fun l : {l // σ l = σ j} => hCt l.1) (hcs (σ j)) h0 h1 (j := ⟨j, rfl⟩)
      ((hzero j hj).trans_lt hpos)
    let Φ' : ℝ × ↥(f ⁻¹' {b₀}) → ℝ := fun a => extend (κ (σ j)) Φ 0 a
    have hin : ∀ y, Φ' (κ (σ j) y) = Φ y := fun y => (hκ (σ j)).injective.extend_apply ..
    have hout' : ∀ a, a.2 ∉ X (σ j) → Φ' a = 0 := fun a ha =>
      extend_apply' _ _ _ fun ⟨y, hy⟩ => ha (hy ▸ y.1.2)
    have hcont : Continuous Φ' := continuous_iff_continuousAt.2 fun a => by
      by_cases ha : a.2 ∈ X (σ j)
      · obtain ⟨y, rfl⟩ : a ∈ range (κ (σ j)) := ⟨(⟨a.2, ha⟩, a.1), rfl⟩
        refine (hκ (σ j)).continuousAt_iff.1 ?_
        rw [show Φ' ∘ κ (σ j) = Φ from funext hin]
        exact Φ.continuous.continuousAt
      · exact continuousAt_const.congr (eventually_of_mem
          (((hXc (σ j)).preimage continuous_snd).isOpen_compl.mem_nhds ha)
          fun u hu => (hout' u hu).symm)
    refine ⟨⟨Φ', hcont⟩, κ (σ j) '' K, hK.image (hκ _).continuous, fun a ha => ?_, fun z hz => ?_,
      fun a ha => ?_⟩
    · show Φ' a = 0
      by_cases h : a.2 ∈ X (σ j)
      · rw [show a = κ (σ j) (⟨a.2, h⟩, a.1) from rfl, hin,
          hΦ0 _ fun hy => ha ⟨_, hy, rfl⟩]
      · exact hout' a h
    · show Circle.exp (Φ' (c z)) = _
      rw [show c z = κ (σ j) (cs (σ j) ⟨j, rfl⟩ (⟨z.1, hz⟩, z.2)) from rfl, hin, hΦc]
    · show Circle.exp (Φ' a) = 1
      by_cases h : a.2 ∈ X (σ j)
      · rw [show a = κ (σ j) (⟨a.2, h⟩, a.1) from rfl, hin, hΦout]
        rintro ⟨z, hz⟩
        exact ha (z.1.1, z.2) z.1.2 (congrArg (κ (σ j)) hz)
      · rw [hout' a h, Circle.exp_zero]

include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **A piece without complexity is null**: some integer function is locally constant off it and
grows by one across it to the side where `h` is ahead of `p`. -/
theorem exists_jump_of_chiMinusOfType_eq_zero (hpos : 0 < chiMinusOfType g n) {j : Fin k}
    (hj : chiMinusOfType (g' j) (n' j) = 0) :
    ∃ s : N → ℤ, (∀ x ∉ Subtype.val '' C j, ∀ᶠ y in 𝓝 x, s y = s x) ∧
      ∀ x ∈ Subtype.val '' C j, ∀ᶠ y in 𝓝 x,
        s y = s x + if 0 < ((h y / p : Circle) : ℂ).im then 1 else 0 := by
  classical
  obtain ⟨ε, ρ, c, J, ⟨hε, hεπ⟩, ⟨h0, h1⟩, hc, hqc, hch, hc0, -, -, -, hJ, hnull⟩ :=
    exists_sheet_pieces hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum
      (r₀ := Complex.arg (b₀⁻¹ * p : Circle)) (by rw [Circle.exp_arg, mul_inv_cancel_left])
  have hne : ∀ i, J i ≠ j := fun i hi => by
    have := (hJ i).2.2.1
    rw [hi, hj] at this
    omega
  obtain ⟨Φ, K, hK, hΦ0, hΦc, hΦout⟩ := (hnull j hne).2 hpos
  have : T2Space (ℝ × ↥(f ⁻¹' {b₀})) := inferInstance
  let w : C(N, ℝ) := ⟨_, hq.continuous_finsum_fiber Φ.continuous hK hΦ0⟩
  let Ψ : ↥(C j) × Ioo (-1 : ℝ) 1 → N := fun z => q (c (z.1.1, z.2))
  have hΨ : IsOpenEmbedding Ψ :=
    hqc.comp ((hCo j).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  -- the exponential of the sum is the product over the fibre
  have hexp : ∀ (t : Finset (ℝ × ↥(f ⁻¹' {b₀}))),
      Circle.exp (∑ a ∈ t, Φ a) = ∏ a ∈ t, Circle.exp (Φ a) := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
  have hfin : ∀ x, ∃ t : Finset (ℝ × ↥(f ⁻¹' {b₀})), w x = ∑ a ∈ t, Φ a ∧
      (∀ a ∈ t, q a = x) ∧ ∀ a, q a = x → Φ a ≠ 0 → a ∈ t := fun x => by
    have hf : (q ⁻¹' {x} ∩ support Φ).Finite := by
      refine ((hK.inter_left (isClosed_singleton.preimage q.continuous :
        IsClosed (q ⁻¹' {x}))).finite ((show IsDiscrete (q ⁻¹' {x}) from ⟨(hq x).1⟩).mono
          inter_subset_left)).subset fun a ha => ⟨ha.1, by_contra fun h => ha.2 (hΦ0 a h)⟩
    exact ⟨hf.toFinset, finsum_mem_eq_sum_of_inter_support_eq _ (by ext; simp),
      fun a ha => (hf.mem_toFinset.1 ha).1, fun a ha ha' => hf.mem_toFinset.2 ⟨ha, ha'⟩⟩
  have hwc : ∀ z, Circle.exp (w (Ψ z)) = Circle.exp (2 * π * ρ z.2) := fun z => by
    obtain ⟨t, ht, htq, htm⟩ := hfin (Ψ z)
    rw [ht, hexp, ← hΦc (z.1.1, z.2) z.1.2]
    refine Finset.prod_eq_single _ (fun a ha hne' => hΦout a fun u hu heq => ?_) fun hnot => ?_
    · refine hne' (heq ▸ congrArg c (hqc.injective (?_ : q (c u) = q (c (z.1.1, z.2)))))
      rw [heq]
      exact htq a ha
    · rw [not_ne_iff.1 fun h => hnot (htm _ rfl h), Circle.exp_zero]
  have hw' : ∀ y ∉ range Ψ, Circle.exp (w y) = 1 := fun y hy => by
    obtain ⟨t, ht, htq, -⟩ := hfin y
    rw [ht, hexp]
    refine Finset.prod_eq_one fun a ha => hΦout a fun u hu heq => ?_
    exact hy ⟨(⟨u.1, hu⟩, u.2), (congrArg q heq).trans (htq a ha)⟩
  have := (hCt j).compactSpace
  obtain ⟨s, hloc, hjump, -⟩ := CrossingLine.exists_jump_function hΨ h0 h1 hwc hw'
  have hmid : ∀ x : ↥(C j), Ψ (x, ⟨0, by norm_num⟩) = x.1.1 := fun x => hc0 x.1
  have hZ : Ψ '' {z | (z.2 : ℝ) = 0} = Subtype.val '' C j := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext ht
      exact ⟨x, x.2, (hmid x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), rfl, hmid ⟨x, hx⟩⟩
  rw [hZ] at hloc
  refine ⟨s, hloc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hmid ⟨x, hx⟩, ← hΨ.map_nhds_eq, eventually_map]
  filter_upwards [hjump ⟨x, hx⟩] with z hz
  rw [hz]
  congr 1
  have him : ((h (Ψ z) / p : Circle) : ℂ).im = Real.sin (ε * z.2) := by
    rw [show h (Ψ z) = _ from hch (z.1.1, z.2), mul_div_cancel_left, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  rw [him]
  have hz1 : -1 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := z.2.2
  refine if_congr ⟨fun hpos' => Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith),
    fun hsin => ?_⟩ rfl rfl
  by_contra hle
  push Not at hle
  exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (mul_nonpos_of_nonneg_of_nonpos hε.le hle) (by nlinarith))

omit [T2Space N] in
include hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum in
/-- **Without pieces of complexity zero, the level in each sheet is one surface with the group of
the sheet.** -/
theorem bijective_map_sheetLevel (hχ : 2 < 2 * g + n)
    (hclean : ∀ j, chiMinusOfType (g' j) (n' j) ≠ 0) {r₀ : ℝ} (hr₀ : b₀ * Circle.exp r₀ = p)
    (i : Fin d) :
    (∃ g₁ n₁, IsOfType ↥{a : ℝ × ↥(X i) | a.1 + L (q (a.1, a.2.1)) = r₀} g₁ n₁ 0 ∧
      (0 < g₁ ∨ 0 < n₁)) ∧
      ∀ a : ↥{a : ℝ × ↥(X i) | a.1 + L (q (a.1, a.2.1)) = r₀},
        Bijective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(_, ℝ × ↥(X i))) a) := by
  classical
  obtain ⟨ε, ρ, c, J, -, -, hc, -, -, hc0, hlev, hlev', hone, hJ, hnull⟩ :=
    exists_sheet_pieces hq hqf hqi hqs hXo hXd hXu hXt hL hU hp he hCo hCd hCu hCt hsum hr₀
  obtain ⟨hin, hn, heq, hbij⟩ := hJ i
  set A := {a : ℝ × ↥(X i) | a.1 + L (q (a.1, a.2.1)) = r₀}
  -- the level in the sheet is the middle of the piece
  have hmemC : ∀ a : A, q (a.1.1, a.1.2.1) ∈ h ⁻¹' {p} := fun a => by
    show h (q (a.1.1, a.1.2.1)) = p
    rw [hL, hqf, mul_assoc, ← Circle.exp_add, ← hr₀]
    exact congrArg (fun t => b₀ * Circle.exp t) a.2
  have hC : ∀ a : A, (⟨q (a.1.1, a.1.2.1), hmemC a⟩ : ↥(h ⁻¹' {p})) ∈ C (J i) := fun a => by
    obtain ⟨j, hj⟩ :=
      mem_iUnion.1 (hCu ▸ mem_univ (⟨q (a.1.1, a.1.2.1), hmemC a⟩ : ↥(h ⁻¹' {p})))
    obtain ⟨i', hi'⟩ : ∃ i', J i' = j := by
      by_contra h
      push Not at h
      exact hclean j (hnull j h).1
    suffices i' = i by subst this; rwa [hi']
    by_contra hne
    have h' := (hJ i').1 _ (hi'.symm ▸ hj) ⟨0, by norm_num⟩
    rw [← hlev (a.1.1, a.1.2.1) a.2] at h'
    exact disjoint_left.1 (hXd hne) h' a.1.2.2
  let mid : ↥(C (J i)) → A := fun x =>
    ⟨((c (x.1, ⟨0, by norm_num⟩)).1, ⟨(c (x.1, ⟨0, by norm_num⟩)).2, hin x.1 x.2 _⟩), hlev' x.1⟩
  have hmid : Continuous mid := by
    have := hc.continuous
    fun_prop
  let Θ : ↥(C (J i)) ≃ₜ A :=
    { toFun := mid
      invFun := fun a => ⟨⟨q (a.1.1, a.1.2.1), hmemC a⟩, hC a⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (hc0 x.1))
      right_inv := fun a => Subtype.ext
        (Prod.ext (congrArg Prod.fst (hlev (a.1.1, a.1.2.1) a.2)).symm
          (Subtype.ext (congrArg Prod.snd (hlev (a.1.1, a.1.2.1) a.2)).symm))
      continuous_toFun := hmid
      continuous_invFun := by fun_prop }
  refine ⟨⟨g' (J i), n' (J i), (hCt (J i)).of_homeomorph Θ, ?_⟩, fun a => ?_⟩
  · by_contra hz
    push Not at hz
    refine hclean (J i) ?_
    unfold chiMinusOfType
    omega
  · -- the projection to the piece of the fibre is bijective, and a homotopy equivalence
    let pr : C(ℝ × ↥(X i), ↥(X i)) := .snd
    let ι : C(A, ℝ × ↥(X i)) := ⟨Subtype.val, continuous_subtype_val⟩
    let E : ContinuousMap.HomotopyEquiv (ℝ × ↥(X i)) ↥(X i) :=
      ⟨pr, ⟨fun x => (0, x), by fun_prop⟩,
        ⟨{ toFun := fun u => ((u.1 : ℝ) * u.2.1, u.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun u => by simp [pr]
           map_one_left := fun u => by simp }⟩,
        ⟨ContinuousMap.Homotopy.refl _⟩⟩
    have hpr : Bijective (FundamentalGroup.map pr (a : ℝ × ↥(X i))) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
    have hψ := hbij ((pr.comp ι).comp (Θ : C(↥(C (J i)), A))) (fun x => rfl) hχ (Θ.symm a)
    have hΘ : Bijective (FundamentalGroup.map (Θ : C(↥(C (J i)), A)) (Θ.symm a)) :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
        Θ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _
    have ha : Θ (Θ.symm a) = a := Θ.apply_symm_apply a
    have key : ∀ γ, FundamentalGroup.map ((pr.comp ι).comp (Θ : C(↥(C (J i)), A))) (Θ.symm a) γ =
        FundamentalGroup.map (pr.comp ι) (Θ (Θ.symm a))
          (FundamentalGroup.map (Θ : C(↥(C (J i)), A)) (Θ.symm a) γ) := fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    have hcomp : Bijective (FundamentalGroup.map (pr.comp ι) (Θ (Θ.symm a))) :=
      (Bijective.of_comp_iff _ hΘ).1 ⟨fun u v huv => hψ.1 ((key u).trans (huv.trans (key v).symm)),
        fun y => (hψ.2 y).imp fun γ hγ => (key γ).symm.trans hγ⟩
    rw [ha] at hcomp
    have key' : ∀ γ, FundamentalGroup.map (pr.comp ι) a γ =
        FundamentalGroup.map pr (a : ℝ × ↥(X i)) (FundamentalGroup.map ι a γ) := fun γ => by
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
    exact (Bijective.of_comp_iff' hpr _).1
      ⟨fun u v huv => hcomp.1 ((key' u).trans (huv.trans (key' v).symm)),
        fun y => (hcomp.2 y).imp fun γ hγ => (key' γ).symm.trans hγ⟩

end Manifold3.CleanLevels

end
