/-
A locally finite fundamental cycle of the interior from a cycle with small boundary.
-/
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Exhaustion
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Prism
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.TorusTail
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.SmallBoundaryVolume

/-!
# The tail in the collar

Let `M` be compact with empty or toroidal boundary, and `X` its interior.  A relative fundamental
cycle `c` with small boundary `b₀` extends to a locally finite cycle of `X` by a tail of small
norm: cycles `bᵢ` of norm at most `ε / 2ⁱ` on the tori, chains `uᵢ` with
`∂uᵢ = bᵢ - bᵢ₊₁` at deeper and deeper levels of a collar, and prisms between the levels.

Route: in Gromov's comparison of the two volumes the uniform boundary condition is replaced by
fillings up to a small error, which the next level carries.

## Main results

* `Manifold3.OpenVolume.openSimplicialVolume_le_smallBoundaryVolume`: the bound.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Set Topology SingularSubdivision TopManifold
open Manifold3.GromovThurston

universe u

namespace Manifold3.OpenVolume

/-- The boundary of a boundary vanishes. -/
theorem d_d_apply {M : Type u} [TopologicalSpace M] {n : ℕ}
    (C : (singularChainComplexB ℝ (univ : Set M)).X (n + 2)) :
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
      (((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom C) = 0 :=
  congrArg (fun f => f.hom C) ((singularChainComplexB ℝ (univ : Set M)).d_comp_d (n + 2) (n + 1) n)

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]

/-- Cycles on the tori with norms falling by halves, and chains of no larger norm joining each to
the next. -/
theorem exists_halving {B : Set M} {k : ℕ} (e : ↥B ≃ₜ Fin k × (Circle × Circle))
    (b₀ : (singularChainComplexB ℝ (univ : Set M)).X 2) (hb₀ : b₀ ∈ chainsOn B 2)
    (hd₀ : ((singularChainComplexB ℝ (univ : Set M)).d 2 1).hom b₀ = 0) {ε : ℝ} (hε : 0 < ε)
    (hn : relativeChainNorm univ ∅ 2 b₀ ≤ ε) :
    ∃ (b : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 2)
      (u : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 3),
      b 0 = b₀ ∧ ∀ i, b i ∈ chainsOn B 2 ∧ u i ∈ chainsOn B 3 ∧
        relativeChainNorm univ ∅ 2 (b i) ≤ ε / 2 ^ i ∧
        relativeChainNorm univ ∅ 3 (u i) ≤ ε / 2 ^ i ∧
        ((singularChainComplexB ℝ (univ : Set M)).d 3 2).hom (u i) = b i - b (i + 1) := by
  let T := {x : (singularChainComplexB ℝ (univ : Set M)).X 2 //
    x ∈ chainsOn B 2 ∧ ((singularChainComplexB ℝ (univ : Set M)).d 2 1).hom x = 0}
  have key : ∀ (x : T) (δ : ℝ), 0 < δ → ∃ (y : T) (u : (singularChainComplexB ℝ (univ : Set M)).X 3),
      u ∈ chainsOn B 3 ∧ relativeChainNorm univ ∅ 3 u ≤ relativeChainNorm univ ∅ 2 x.1 ∧
      relativeChainNorm univ ∅ 2 y.1 ≤ δ ∧
      ((singularChainComplexB ℝ (univ : Set M)).d 3 2).hom u = x.1 - y.1 := by
    intro x δ hδ
    obtain ⟨u, hu, hun, hud⟩ := exists_almost_filling e x.1 x.2.1 x.2.2 hδ
    exact ⟨⟨_, Submodule.sub_mem _ x.2.1 (d_mem hu),
      by rw [map_sub, x.2.2, d_d_apply, sub_zero]⟩, u, hu, hun, hud, (sub_sub_cancel _ _).symm⟩
  choose y u hu hun hyn hud using fun (x : T) (i : ℕ) =>
    key x (ε / 2 ^ (i + 1)) (by positivity)
  let b : ℕ → T := fun i => Nat.rec ⟨b₀, hb₀, hd₀⟩ (fun i x => y x i) i
  have hb : ∀ i, relativeChainNorm univ ∅ 2 (b i).1 ≤ ε / 2 ^ i := fun i => by
    cases i with
    | zero => rw [pow_zero, div_one]; exact hn
    | succ i => exact hyn (b i) i
  exact ⟨fun i => (b i).1, fun i => u (b i) i, rfl, fun i =>
    ⟨(b i).2.1, hu (b i) i, hb i, (hun (b i) i).trans (hb i), hud (b i) i⟩⟩

/-- Maps of a compact manifold into its interior at levels that sink to the boundary, with the
homotopies between consecutive levels and from the identity. -/
theorem exists_levels [CompactSpace M] (hM : IsTopologicalManifold (2 + 1) M)
    (h : ↥(manifoldBoundary (2 + 1) M)ᶜ ≃ₜ X) :
    ∃ (f : ℕ → C(M, X)) (Φ : ℕ → C(M × unitInterval, X)) (Hom : ℕ → C(M × unitInterval, M)),
      (∀ i p, Φ i (p, 0) = f i p) ∧ (∀ i p, Φ i (p, 1) = f (i + 1) p) ∧
      (∀ i p, Hom i (p, 0) = p) ∧ (∀ i p, Hom i (p, 1) = interiorIncl h (f i p)) ∧
      ∀ K : Set X, IsCompact K → ∃ N₀, ∀ N, N₀ ≤ N → ∀ p ∈ manifoldBoundary (2 + 1) M, ∀ t,
        Φ N (p, t) ∈ Kᶜ ∧ Hom N (p, t) ∈ (interiorIncl h '' K)ᶜ := by
  have := hM.t2Space
  obtain ⟨col, hcol, hcol0, hcolB, hop⟩ :
      ∃ col : C(manifoldBoundary (2 + 1) M × unitInterval, M),
      IsClosedEmbedding col ∧ (∀ q, col (q, 0) = q) ∧
      (∀ q t, col (q, t) ∈ manifoldBoundary (2 + 1) M → t = 0) ∧
      IsOpen (col '' {p | (p.2 : ℝ) < 1}) :=
    exists_boundaryCollar hM
  let hlf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨G, hG, hGid⟩ := exists_extend_collar hcol hop (liftHeight hlf) (liftHeight_top hlf)
  have hBrange : ∀ p (hp : p ∈ manifoldBoundary (2 + 1) M), p = col (⟨p, hp⟩, 0) := fun p hp =>
    (hcol0 ⟨p, hp⟩).symm
  have hGB : ∀ p (hp : p ∈ manifoldBoundary (2 + 1) M) s,
      G (p, s) = col (⟨p, hp⟩, s * hlf) := fun p hp s => by
    conv_lhs => rw [hBrange p hp]
    rw [hG]
    exact congrArg (fun t => col (_, t)) (max_eq_right (s * hlf).2.1)
  have hGint : ∀ p (s : unitInterval), 0 < (s : ℝ) →
      G (p, s) ∉ manifoldBoundary (2 + 1) M := fun p s hs => by
    by_cases hp : p ∈ range col
    · obtain ⟨⟨q, t⟩, rfl⟩ := hp
      rw [hG]
      intro hmem
      have h0 : ((max t (s * hlf) : unitInterval) : ℝ) = 0 :=
        congrArg Subtype.val (hcolB _ _ hmem)
      have hle : ((s * hlf : unitInterval) : ℝ) ≤ 0 :=
        h0 ▸ Subtype.coe_le_coe.2 (le_max_right t (s * hlf))
      have h2 : (s : ℝ) * (1 / 2) ≤ 0 := hle
      linarith
    · rw [hGid p hp]
      exact fun hmem => hp ⟨_, (hBrange p hmem).symm⟩
  let Pos := {s : unitInterval // 0 < (s : ℝ)}
  let Hm : C(M × Pos, X) := ⟨fun z => h ⟨G (z.1, z.2.1), hGint _ _ z.2.2⟩,
    h.continuous.comp ((G.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩
  have hgH : ∀ p s, interiorIncl h (Hm (p, s)) = G (p, s.1) := fun p s =>
    congrArg Subtype.val (h.symm_apply_apply _)
  let lev : ℕ → Pos := fun i => ⟨⟨1 / (i + 1), by positivity, by
    rw [div_le_one (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]⟩,
    show (0 : ℝ) < 1 / (i + 1) by positivity⟩
  have hlev : ∀ i (t : unitInterval),
      0 < (1 - (t : ℝ)) * (lev i).1 + t * (lev (i + 1)).1 ∧
      (1 - (t : ℝ)) * (lev i).1 + t * (lev (i + 1)).1 ≤ (lev i).1 := fun i t => by
    have h1 : ((lev (i + 1)).1 : ℝ) ≤ (lev i).1 := by
      show (1 : ℝ) / ((i + 1 : ℕ) + 1) ≤ 1 / (i + 1)
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    have h0 := (lev (i + 1)).2
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 t.2.1,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - (t : ℝ) by linarith [t.2.2])]
  refine ⟨fun i => Hm.comp ⟨fun p => (p, lev i), by fun_prop⟩, fun i => Hm.comp
    ⟨fun z => (z.1, ⟨⟨_, (hlev i z.2).1.le, (hlev i z.2).2.trans (lev i).1.2.2⟩, (hlev i z.2).1⟩),
      continuous_fst.prodMk (Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _)⟩,
    fun i => G.comp ⟨fun z => (z.1, z.2 * (lev i).1), by fun_prop⟩,
    fun i p => congrArg (fun s => Hm (p, s)) (Subtype.ext (Subtype.ext (by
      show (1 - (0 : ℝ)) * _ + 0 * _ = _
      ring))),
    fun i p => congrArg (fun s => Hm (p, s)) (Subtype.ext (Subtype.ext (by
      show (1 - (1 : ℝ)) * _ + 1 * _ = _
      ring))),
    fun i p => ?_, fun i p => ?_, fun K hK => ?_⟩
  · show G (p, 0 * (lev i).1) = p
    rw [zero_mul]
    by_cases hp : p ∈ range col
    · obtain ⟨⟨q, t⟩, rfl⟩ := hp
      rw [hG, liftHeight_zero]
    · exact hGid p hp 0
  · show G (p, 1 * (lev i).1) = _
    rw [one_mul]
    exact (hgH p (lev i)).symm
  · obtain ⟨a, ha0, -, haK⟩ := exists_height_le hcol hcol0 (hK.image (interiorIncl h).continuous)
      (Set.disjoint_left.2 fun _ ⟨x, _, hx⟩ hy => interiorIncl_notMem h x (hx ▸ hy))
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt ha0
    refine ⟨N₀, fun N hN p hp t => ?_⟩
    have hmono : ((lev N).1 : ℝ) ≤ (lev N₀).1 :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
    have hlow : ∀ s : unitInterval, (s : ℝ) ≤ (lev N).1 →
        G (p, s) ∉ interiorIncl h '' K := fun s hs hmem => by
      rw [hGB p hp] at hmem
      have h1 : (a : ℝ) ≤ (s : ℝ) * (1 / 2) := haK _ hmem
      have h2 : (s : ℝ) ≤ 1 / (N₀ + 1) := hs.trans hmono
      linarith [s.2.1]
    refine ⟨fun hmem => hlow _ (hlev N t).2 ⟨_, hmem, hgH p _⟩, hlow (t * (lev N).1) ?_⟩
    show (t : ℝ) * _ ≤ _
    exact mul_le_of_le_one_left (lev N).2.le t.2.2

/-- The exhausting chains built from a cycle, its tail and the prisms between the levels. -/
theorem exists_exhaustion (f : ℕ → C(M, X)) (Φ : ℕ → C(M × unitInterval, X))
    (h0 : ∀ i p, Φ i (p, 0) = f i p) (h1 : ∀ i p, Φ i (p, 1) = f (i + 1) p)
    {B : Set M} (c : (singularChainComplexB ℝ (univ : Set M)).X 3)
    (b : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 2)
    (u : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 3) {ε : ℝ} (hε : 0 ≤ ε)
    (hb0 : b 0 = ((singularChainComplexB ℝ (univ : Set M)).d 3 2).hom c)
    (hbu : ∀ i, b i ∈ chainsOn B 2 ∧ u i ∈ chainsOn B 3 ∧
      relativeChainNorm univ ∅ 2 (b i) ≤ ε / 2 ^ i ∧
      relativeChainNorm univ ∅ 3 (u i) ≤ ε / 2 ^ i ∧
      ((singularChainComplexB ℝ (univ : Set M)).d 3 2).hom (u i) = b i - b (i + 1)) :
    ∃ (D : ℕ → (singularChainComplexB ℝ (univ : Set X)).X 3)
      (E : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 3), ∀ N,
      relativeChainNorm univ ∅ 3 (D N) ≤
          relativeChainNorm univ ∅ 3 c + ε * (prismBound 2 + 2) ∧
      c - E N ∈ chainsOn B 3 ∧
      (∃ Q, D N = pushUniv ℝ (f N) 3 (E N) +
        ((singularChainComplexB ℝ (univ : Set X)).d 4 3).hom Q) ∧
      ((singularChainComplexB ℝ (univ : Set X)).d 3 2).hom (D N) = pushUniv ℝ (f N) 2 (b N) ∧
      ∀ A : Set X, (∀ p ∈ B, ∀ t, Φ N (p, t) ∈ A) → D (N + 1) - D N ∈ chainsOn A 3 := by
  choose P hPd hPn hPmem using fun i => exists_prism (Φ i) (f i) (f (i + 1)) (h0 i) (h1 i)
  let C : ℕ → (singularChainComplexB ℝ (univ : Set X)).X 3 := fun i =>
    P i 2 (b (i + 1)) - pushUniv ℝ (f i) 3 (u i)
  let D : ℕ → (singularChainComplexB ℝ (univ : Set X)).X 3 := fun N =>
    pushUniv ℝ (f 0) 3 c + ∑ i ∈ Finset.range N, C i
  let E : ℕ → (singularChainComplexB ℝ (univ : Set M)).X 3 := fun N =>
    c - ∑ i ∈ Finset.range N, u i
  have hdE : ∀ N, ((singularChainComplexB ℝ (univ : Set M)).d 3 2).hom (E N) = b N := fun N => by
    show _ = b N
    simp only [E, map_sub, map_sum, fun i => (hbu i).2.2.2.2]
    rw [Finset.sum_range_sub', hb0]
    abel
  have hDs : ∀ N, D (N + 1) = D N + C N := fun N => by
    simp only [D, Finset.sum_range_succ, add_assoc]
  have hEs : ∀ N, E N = E (N + 1) + u N := fun N => by
    simp only [E, Finset.sum_range_succ]
    abel
  have hDE : ∀ N, ∃ Q, D N = pushUniv ℝ (f N) 3 (E N) +
      ((singularChainComplexB ℝ (univ : Set X)).d 4 3).hom Q := fun N => by
    induction N with
    | zero => exact ⟨0, by simp [D, E]⟩
    | succ N ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨Q - P N 3 (E (N + 1)), ?_⟩
      have hp : ((singularChainComplexB ℝ (univ : Set X)).d 4 3).hom (P N 3 (E (N + 1))) +
          P N 2 (b (N + 1)) =
          pushUniv ℝ (f (N + 1)) 3 (E (N + 1)) - pushUniv ℝ (f N) 3 (E (N + 1)) := by
        rw [← hdE]
        exact hPd N 2 (E (N + 1))
      rw [hDs, hQ, hEs]
      simp only [C]
      generalize E (N + 1) = e at hp ⊢
      rw [map_add, map_sub, eq_sub_of_add_eq hp]
      abel
  refine ⟨D, E, fun N => ⟨?_, ?_, hDE N, ?_, fun A hA => ?_⟩⟩
  · refine (relativeChainNorm_add_le _ _).trans (add_le_add (chainNorm_pushUniv_le _ _) ?_)
    refine (relativeChainNorm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun i => (ε * (prismBound 2 + 2) / 2) * (1 / 2) ^ i)
        fun i _ => ?_).trans ?_)
    · obtain ⟨-, -, -, hun, -⟩ := hbu i
      obtain ⟨-, -, hbn, -, -⟩ := hbu (i + 1)
      simp only [C, sub_eq_add_neg]
      refine (relativeChainNorm_add_le _ _).trans ?_
      rw [relativeChainNorm_neg]
      refine (add_le_add ((hPn i 2 _).trans (mul_le_mul_of_nonneg_left hbn (prismBound_nonneg 2)))
        ((chainNorm_pushUniv_le _ _).trans hun)).trans (le_of_eq ?_)
      rw [div_pow, one_pow, pow_succ]
      field_simp
    · rw [← Finset.mul_sum]
      nlinarith [sum_geometric_two_le N,
        mul_nonneg hε (add_nonneg (prismBound_nonneg 2) zero_le_two)]
  · simp only [E, sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => (hbu i).2.1
  · obtain ⟨Q, hQ⟩ := hDE N
    rw [hQ, map_add, d_d_apply, add_zero, ← pushUniv_d, hdE]
  · rw [hDs, add_sub_cancel_left]
    exact Submodule.sub_mem _ (hPmem N 2 B A hA _ (hbu (N + 1)).1)
      (pushUniv_mem (fun p hp => h0 N p ▸ hA p hp 0) (hbu N).2.1)

/-- A cycle with small boundary whose norm is below a bound on the volume with small boundary. -/
theorem exists_cycle_of_smallBoundaryVolume_lt {n : ℕ}
    {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ} {r : ENNReal}
    (hr : smallBoundaryVolume μ < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
      (IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
        (∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
          IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
          IsRelativeFundamentalClass μ
            (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _)
              (n + 1) c₀) ∧
          relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
            relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
              (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) ∧
        relativeChainNorm univ ∅ n
          (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) ≤ ε) ∧
      ENNReal.ofReal (relativeChainNorm univ ∅ (n + 1) c) < r := by
  unfold smallBoundaryVolume at hr
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 ((le_iSup₂ ε hε).trans_lt hr)
  obtain ⟨hc1, hc2⟩ := iInf_lt_iff.1 hc
  exact ⟨c, hc1, hc2⟩

/-- A map into the interior that is homotopic to the identity off a point carries the fundamental
class to the local class at the point. -/
theorem pushed_class_eq [CompactSpace M] (hM : IsTopologicalManifold (2 + 1) M)
    (h : ↥(manifoldBoundary (2 + 1) M)ᶜ ≃ₜ X)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ)
    (μX : ROrientation ℤ (2 + 1) X)
    (hμX : ∀ x : X,
      (homologyAlong.map ℤ (interiorIncl h) (interiorIncl h).continuous
        (isOpenEmbedding_interiorIncl h hM).injective x (2 + 1)).hom (μX.toFun x).val =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (2 + 1) M)ᶜ, M))
          (subset_univ ({h.symm x}ᶜ : Set ↥(manifoldBoundary (2 + 1) M)ᶜ))
          (subset_univ ({(h.symm x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton (h.symm x)) (2 + 1)).hom (μ.toFun (h.symm x)).val)
    {z : relativeHomology ℤ (univ : Set M) (manifoldBoundary (2 + 1) M) (subset_univ _) (2 + 1)}
    (hz : IsRelativeFundamentalClass μ z) (f : C(M, X)) (H : C(M × unitInterval, M))
    (hstart : ∀ p, H (p, 0) = p) (hend : ∀ p, H (p, 1) = interiorIncl h (f p)) {x₀ : X}
    (hstay : ∀ p ∈ manifoldBoundary (2 + 1) M, ∀ t, H (p, t) ∈ ({interiorIncl h x₀}ᶜ : Set M))
    (x : X) (hx : x = x₀) (hfx : MapsTo f (manifoldBoundary (2 + 1) M) ({x}ᶜ : Set X)) :
    (relativeHomology.map ℤ f (subset_univ (manifoldBoundary (2 + 1) M))
      (subset_univ ({x}ᶜ : Set X)) (mapsTo_univ _ _) hfx (2 + 1)).hom z = (μX.toFun x).val := by
  subst hx
  have := hM.t2Space
  have hinj : Function.Injective
      (homologyAlong.map ℤ (interiorIncl h) (interiorIncl h).continuous
        (isOpenEmbedding_interiorIncl h hM).injective x (2 + 1)).hom :=
    fun _ _ e => homologyAlong.map_injective (interiorIncl h)
      (isOpenEmbedding_interiorIncl h hM) x (2 + 1) e
  apply hinj
  rw [hμX x, ← hz (h.symm x)]
  have hm : MapsTo ((interiorIncl h).comp f) (manifoldBoundary (2 + 1) M)
      ({interiorIncl h x}ᶜ : Set M) := fun p hp => hend p ▸ hstay p hp 1
  refine ((congrArg (fun φ => φ.hom z) (relativeHomology.map_comp ℤ f (interiorIncl h)
    (subset_univ (manifoldBoundary (2 + 1) M)) (subset_univ ({x}ᶜ : Set X))
    (subset_univ ({interiorIncl h x}ᶜ : Set M)) (mapsTo_univ _ _) hfx (mapsTo_univ _ _)
    (fun _ hy e => hy ((isOpenEmbedding_interiorIncl h hM).injective e)) (2 + 1))).symm.trans ?_)
  exact (congrArg (fun φ => φ.hom z) (map_eq_of_pairHomotopy ℤ
    (mapsTo_id_compl_singleton_val (h.symm x)) hm H hstart hend hstay (2 + 1))).symm

/-- **The tail in the collar.**  For the orientation of `X` that `μ` gives, the open simplicial
volume of `X` is at most the simplicial volume with small boundary of `M`. -/
theorem openSimplicialVolume_le_smallBoundaryVolume [CompactSpace M]
    (hM : IsTopologicalManifold (2 + 1) M) (hbd : HasToroidalBoundary M)
    (h : ↥(manifoldBoundary (2 + 1) M)ᶜ ≃ₜ X)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) :
    ∃ μX : ROrientation ℤ (2 + 1) X,
      openSimplicialVolume μX ≤ smallBoundaryVolume μ := by
  have := hM.t2Space
  obtain ⟨μX, hμX⟩ := exists_rOrientation_interior h hM μ
  refine ⟨μX, ENNReal.le_of_forall_pos_le_add fun δ hδ htop => ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := hbd
  obtain ⟨f, Φ, Hom, hΦ0, hΦ1, hstart, hend, hfar⟩ := exists_levels hM h
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  have hW0 := prismBound_nonneg 2
  set ε : ℝ := δ / 2 / (prismBound 2 + 2) with hεdef
  have hε : 0 < ε := by positivity
  have hlt : smallBoundaryVolume μ < smallBoundaryVolume μ + ENNReal.ofReal (δ / 2) :=
    ENNReal.lt_add_right htop.ne (by simp [hδ])
  obtain ⟨c, ⟨hcyc, ⟨c₀, hc₀, hfund, hclass⟩, hdc⟩, hcnorm⟩ :=
    exists_cycle_of_smallBoundaryVolume_lt hlt hε
  obtain ⟨b, u, hb0, hbu⟩ :=
    exists_halving (B := manifoldBoundary (2 + 1) M) e _ (isCycleModulo_iff.1 hcyc) (d_d_apply c)
      hε hdc
  obtain ⟨D, E, hDE⟩ := exists_exhaustion f Φ hΦ0 hΦ1 c b u hε.le hb0 hbu
  have hbound : openSimplicialVolume μX ≤
      ENNReal.ofReal (relativeChainNorm univ ∅ 3 c + ε * (prismBound 2 + 2)) := by
    refine openSimplicialVolume_le_of_exhaustion μX D _ (fun K hK => ?_) fun N => (hDE N).1
    obtain ⟨N₀, hN₀⟩ := hfar K hK
    refine ⟨N₀, fun N hN => ⟨(hDE N).2.2.2.2 Kᶜ fun p hp t => (hN₀ N hN p hp t).1, ?_,
      fun x hx => ?_⟩⟩
    · rw [(hDE N).2.2.2.1]
      exact pushUniv_mem (fun p hp => hΦ0 N p ▸ (hN₀ N hN p hp 0).1) (hbu N).1
    obtain ⟨Q, hQ⟩ := (hDE N).2.2.1
    have hfx : MapsTo (f N) (manifoldBoundary (2 + 1) M) ({x}ᶜ : Set X) := fun p hp e' =>
      (hN₀ N hN p hp 0).1 (by rw [hΦ0, mem_singleton_iff.1 e']; exact hx)
    have hEB := isCycle_and_cycleClass_add_of_mem_negligible (B := manifoldBoundary (2 + 1) M)
      (w := -(c - E N)) (Submodule.neg_mem _ (Submodule.mem_sup_right (hDE N).2.1)) hcyc
    rw [← sub_eq_add_neg, sub_sub_cancel] at hEB
    rw [hQ, (isCycle_and_cycleClass_add_of_mem_negligible
      (Submodule.mem_sup_left ⟨Q, rfl⟩) (isCycleModulo_pushUniv (f N) hfx hEB.1)).2,
      ofChain_pushUniv (f N) hfx hEB.1, hEB.2, hclass, ofChain_changeCoeff _ hc₀,
      ← relativeHomology.changeCoeff_map]
    congr 1
    exact (pushed_class_eq hM h μ μX hμX hfund (f N) (Hom N) (hstart N) (hend N)
      (fun p hp t e' => (hN₀ N hN p hp t).2 ⟨x, hx, (mem_singleton_iff.1 e').symm⟩) x rfl hfx)
  refine hbound.trans ?_
  have hεW : ε * (prismBound 2 + 2) = δ / 2 := by
    rw [hεdef]
    field_simp
  rw [hεW, ENNReal.ofReal_add (SingularSubdivision.relativeChainNorm_nonneg c) (by positivity)]
  refine (add_le_add hcnorm.le le_rfl).trans (le_of_eq ?_)
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
    ENNReal.ofReal_coe_nnreal]

end Manifold3.OpenVolume
