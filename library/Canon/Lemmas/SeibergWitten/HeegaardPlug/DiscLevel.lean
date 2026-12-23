/-
The degrees of the ends of paths that follow a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Degrees along a disc

A holomorphic disc of index `μ` is followed by a family of paths whose ends have the phases of
references. The degrees of these differ at least by `μ`. The phases of the ends of all paths that
follow the disc, or a disc near it, are those of the references. So the degrees of these ends differ
at least by `μ` as well.

## Main definition

* `SeibergWitten.HeegaardPlug.HasStart`: there are such paths and references.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_le_sub`
-/

open Complex ContinuousLog EmbeddedContact Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

open PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}

section Start

variable [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S]
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {d : M → Fin 3 → ℝ}
  {A : Set S} {y x : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {Tα : Set (SymmetricProductSpace S g)}

/-- The phases near the ends of a family of paths that follow a disc. -/
theorem IsDiscStart.eventually_phaseClass_eq (hF : IsThinning F) {n : ℕ} (hn : (F n).IsThin)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    {w : ℝ → ℝ → MonopoleFloer.Field M} {e : ℝ} (he : e ∈ Icc (0 : ℝ) (1 / 4))
    (hw : IsDiscStart (F n) d y x (squeezedDisc e u) w)
    (hu : IsWhitneyDisk Tα (torus fun j => range (b j)) y x u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hb : ∀ j, c.symm 0 ∉ range (b j)) (hy0 : c.symm 0 ∉ points y) (hx0 : c.symm 0 ∉ points x)
    (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1)) (hy : ∀ p ∈ points y, p ∉ A)
    (hx : ∀ p ∈ points x, p ∉ A) {R : ℝ}
    (h : ∀ t, R ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ points (stripForm u (s, t)), p ∉ A) :
    ∀ᶠ r in atTop, ∀ t ≤ -|R|, ∀ t' ≥ |R|, (F n).IsClear d A (w r t) ∧
      (F n).IsClear d A (w r t') ∧ ∀ᶠ r' in atTop, (F n).IsClear d A (w r' R) ∧
        (F n).IsClear d A (w r' (-R)) ∧
          (F n).phaseClass d A (w r' R) (w r t') = (F n).phaseClass d A (w r' (-R)) (w r t) := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have h1 := hw.eventually_hasLogOn_div hF hn hd hd1 he hu hh hb hy0 hx0 hA hA1 hy hx h
  have h2 := hw.eventually_isClear A hA hA1 hy hx R (notMem_of_mem_points_squeezedDisc he h)
  have h3 := (hw.followsPoints (1 / 2) (by norm_num) ∅ isClosed_empty
    (notMem_empty _)).eventually_isSmoothFamily
  have hR1 : R ≤ |R| := le_abs_self R
  have hR2 : R ≤ |-R| := by rwa [abs_neg]
  filter_upwards [(eventually_swap_iff.1 h1).curry, h2, h3] with r h1 h4 h3 t ht t' ht'
  have h5 : R ≤ |t| := by linarith [neg_le_abs t]
  have h6 : R ≤ |t'| := by linarith [le_abs_self t']
  have h7 : (F n).phaseClass d A (w r R) (w r t') = 1 :=
    phaseClass_eq_one hn hA0 hd1 hd.continuous hA.isCompact h3.2.continuous fun s hs => h4 s
      (by rw [uIcc_of_ge (hR1.trans ht')] at hs; exact hs.1.trans (le_abs_self s))
  have h8 : (F n).phaseClass d A (w r (-R)) (w r t) = 1 :=
    phaseClass_eq_one hn hA0 hd1 hd.continuous hA.isCompact h3.2.continuous fun s hs => h4 s
      (by rw [uIcc_of_le (by linarith)] at hs; linarith [hs.2, neg_le_abs s])
  refine ⟨h4 t h5, h4 t' h6, (h1.and h2).mono fun r' ⟨h1, h2⟩ => ?_⟩
  refine ⟨h2 R hR1, h2 (-R) hR2, ?_⟩
  rw [← phaseClass_mul_phaseClass hn hA0 hd1 hd.continuous (h2 R hR1) (h4 R hR1) (h4 t' h6), h7,
    ← phaseClass_mul_phaseClass hn hA0 hd1 hd.continuous (h2 _ hR2) (h4 _ hR2) (h4 t h5), h8]
  simp only [mul_one]
  exact (phaseClass_eq_iff hn hA0 hd1 (h2 R hR1) (h4 R hR1) (h2 _ hR2) (h4 _ hR2)).2 h1

end Start

/-- Countably many conditions for large numbers `r`. -/
theorem exists_forall_eventually {κ : Type*} [Countable κ] {p : κ → ℕ → ℝ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, ∀ᶠ r in atTop, p k n r) :
    ∃ R : ℕ → ℝ, ∀ k, ∀ᶠ n in atTop, ∀ r ≥ R n, p k n r := by
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  have h1 (n : ℕ) : ∀ᶠ r in atTop, ∀ k ∈ f ⁻¹' Iic n, (∀ᶠ r in atTop, p k n r) → p k n r :=
    (eventually_all_finite ((finite_Iic n).preimage hf.injOn)).2 fun k _ =>
      eventually_imp_distrib_left.2 id
  choose R hR using fun n => eventually_atTop.1 (h1 n)
  refine ⟨R, fun k => ?_⟩
  filter_upwards [h k, eventually_ge_atTop (f k)] with n h2 h3 r hr using hR n r hr k h3 h2

variable (F : ∀ n, PlugField o ι a b c (thin n) T L) (d : M → Fin 3 → ℝ) (A : Set S)
  (Ref : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ → Prop)

/-- There are paths of pairs that follow the holomorphic disc `u`, squeezed less and less. Near
their ends they have the phases over `A` of references for the generators `q` and `q'`. The degrees
of these differ at least by `μ`. -/
def HasStart [RiemannSurface S] [Nonempty S] (q q' : SymmetricProductSpace S g × ℕ) (μ : ℤ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) : Prop :=
  IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) q.1 q'.1 u ∧
    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
    ∃ (e : ℕ → ℝ) (w : ℕ → ℝ → ℝ → MonopoleFloer.Field M), (∀ n, 0 ≤ e n) ∧
      Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, IsDiscStart (F n) d q.1 q'.1 (squeezedDisc (e n) u) (w n)) ∧
      ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∃ z z' δ δ', μ ≤ δ - δ' ∧
        (Ref n r q z δ ∧ (F n).IsClear d A z ∧
          ∀ᶠ t in atBot, (F n).phaseClass d A (w n r t) z = 1) ∧
        Ref n r q' z' δ' ∧ (F n).IsClear d A z' ∧
          ∀ᶠ t in atTop, (F n).phaseClass d A (w n r t) z' = 1

variable {F d A Ref} [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S]
  [MeasurableSpace M] [BorelSpace M]

/-- **Degrees along a disc.** The degrees `E n r q z` agree with those of the references up to a
function of the phases. If a sequence of paths follows a disc near which there are discs with paths
between references, the degrees of its paths drop at least by the same number. -/
theorem exists_forall_le_sub (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hA2 : Disjoint A (Manifold3.circleSet a ∩ Manifold3.circleSet b))
    {E : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    {e : ℕ → ℝ → LogClasses A → ℤ}
    (hE : ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ q z δ, Ref n r q z δ → (F n).IsClear d A z →
      ∀ z', (F n).IsClear d A z' → E n r q z' = δ + e n r ((F n).phaseClass d A z' z)) :
    ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o) (A' : ℕ → Set M) (D : ℝ), StrictMono φ →
      P.direction = d → (∀ n, R (φ n) ≤ P.strength n) → IsPlugSequence (fun n => F (φ n)) A' D P →
        ∀ (q q' : SymmetricProductSpace S g × ℕ) (μ : ℤ) u N B B' l k, HasLimit P (F 0) N B B' →
          IsLevel (c.symm 0) a b N u q.1 q'.1 l k → u ∈ closure {v | HasStart F d A Ref q q' μ v} →
            ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ᶠ n in atTop, (F (φ n)).IsClear d A (P.path n (-m)) ∧
              (F (φ n)).IsClear d A (P.path n m) ∧ μ ≤ E (φ n) (P.strength n) q (P.path n (-m)) -
                E (φ n) (P.strength n) q' (P.path n m) := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  have hb (j) : c.symm 0 ∉ range (b j) := fun h =>
    disjoint_left.1 (hD.disjoint_upper j) h ⟨0, by simp, rfl⟩
  have hmem {x : SymmetricProductSpace S g}
      (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {p : S}
      (hp : p ∈ points x) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b := by
    have h1 (a : Fin g → Circle → S) (hx : x ∈ torus fun j => range (a j)) :
        p ∈ Manifold3.circleSet a := by
      obtain ⟨q, hq, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      exact mem_iUnion.2 ⟨k, hq k⟩
    exact ⟨h1 a hx.1, h1 b hx.2⟩
  have hpts {x : SymmetricProductSpace S g}
      (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
      (∀ p ∈ points x, p ∉ A) ∧ c.symm 0 ∉ points x := by
    refine ⟨fun p hp h => disjoint_left.1 hA2 h (hmem hx hp), fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hmem hx h).2
    exact hb j hj
  -- countably many discs
  let G := ((torus fun j => range (a j)) ∩ torus fun j => range (b j)) ×ˢ (univ : Set ℕ)
  have hG : Countable G := ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper
    hD.crosses).countable.prod countable_univ).to_subtype
  have h1 (i : G × G × ℤ) : ∃ C ⊆ {v | HasStart F d A Ref i.1 i.2.1 i.2.2 v}, C.Countable ∧
      {v | HasStart F d A Ref i.1 i.2.1 i.2.2 v} ⊆ closure C := by
    have : CompactSpace (SymmetricProductSpace S g) := mk_surjective.compactSpace mk.continuous
    have := ChartedSpace.secondCountable_of_sigmaCompact (Fin g → ℂ) (SymmetricProductSpace S g)
    obtain ⟨t, ht, htd⟩ := TopologicalSpace.exists_countable_dense
      {v | HasStart F d A Ref i.1 i.2.1 i.2.2 v}
    exact ⟨_, Subtype.coe_image_subset _ t, ht.image _, Subtype.dense_iff.1 htd⟩
  choose C hC hCc hCd using h1
  have hCc' (i) : Countable (C i) := (hCc i).to_subtype
  choose e' w he he' hw hw' using fun (i) (v : C i) => (hC i v.2).2.2
  have h2 (k : (Σ i, C i) × ℕ) : ∀ᶠ n in atTop, ∀ᶠ r in atTop,
      (∀ t, (k.2 : ℝ) ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ p ∈ points (stripForm k.1.2.1 (s, t)), p ∉ A) → ∀ z z', (F n).IsClear d A z →
          (F n).IsClear d A z' → (∀ᶠ r' in atTop, (F n).phaseClass d A z' (w _ k.1.2 n r' k.2) =
            (F n).phaseClass d A z (w _ k.1.2 n r' (-k.2))) →
              k.1.1.2.2 ≤ E n r k.1.1.1 z - E n r k.1.1.2.1 z' := by
    obtain ⟨⟨i, v⟩, m⟩ := k
    have hv := hC i v.2
    have hy := hpts (mem_inter_of_isWhitneyDisk hv.1).1
    have hx := hpts (mem_inter_of_isWhitneyDisk hv.1).2
    filter_upwards [hw i v, hw' i v, hE, hF.eventually_isThin hD.lt,
      (he' i v).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n h2 h3 h4 h5 h0
    by_cases h6 : ∀ t, (m : ℝ) ≤ |t| → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ points (stripForm v.1 (s, t)), p ∉ A
    swap
    · exact .of_forall fun r h => absurd h h6
    filter_upwards [h2.eventually_phaseClass_eq hF h5 hd hd1 ⟨he i v n, h0⟩ hv.1 hv.2.1 hb hy.2 hx.2
      hA hA1 hy.1 hx.1 h6, h3, h4] with r h7 ⟨z₀, z₁, δ, δ', h8, ⟨h9, h10, h11⟩, h12, h13, h14⟩ h15
      _ z z' hz hz' h16
    obtain ⟨t, h11, ht⟩ := (h11.and (eventually_le_atBot _)).exists
    obtain ⟨t', h14, ht'⟩ := (h14.and (eventually_ge_atTop _)).exists
    obtain ⟨hw₀, hw₁, h7⟩ := h7 t ht t' ht'
    obtain ⟨r', ⟨h17, h18, h19⟩, h20⟩ := (h7.and h16).exists
    have hmul {z₁ z₂ z₃ : MonopoleFloer.Field M} (h₁ : (F n).IsClear d A z₁)
        (h₂ : (F n).IsClear d A z₂) (h₃ : (F n).IsClear d A z₃) :=
      phaseClass_mul_phaseClass h5 hA0 hd1 hd.continuous h₁ h₂ h₃
    rw [h15 _ _ _ h9 h10 z hz, h15 _ _ _ h12 h13 z' hz', ← hmul hz hw₀ h10, h11,
      ← hmul hz' hw₁ h13, h14, ← hmul hz' h17 hw₁, h19, h20, hmul hz h18 hw₀]
    linarith
  obtain ⟨R, hR⟩ := exists_forall_eventually h2
  refine ⟨R, fun φ P A' D' hφ hPd hPR hP q q' μ u N B B' l k hL hN hu => ?_⟩
  have hq := mem_inter_of_isWhitneyDisk hN.isWhitneyDisk
  have hy := hpts hq.1
  have hx := hpts hq.2
  let i : G × G × ℤ := (⟨q, hq.1, trivial⟩, ⟨q', hq.2, trivial⟩, μ)
  have hne : (𝓝[C i] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal (hCd i) isClosed_closure hu)
  let W := Function.extend Subtype.val (w i) 0
  let V := Function.extend Subtype.val (e' i) 0
  have hW (v) (hv : v ∈ C i) : W v = w i ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply (w i) 0 ⟨v, hv⟩
  have hV (v) (hv : v ∈ C i) : V v = e' i ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply (e' i) 0 ⟨v, hv⟩
  have h3 := hP.exists_eventually_hasLogOn_div hD ((hF.hasLimit_iff _).2 hL) hN hA hA1 hy.1 hx.1
    hy.2 hx.2 (C := C i) (κ := 0) (w := fun v n => W v (φ n)) (e := fun v n => V v (φ n))
    (eventually_nhdsWithin_of_forall fun v hv => by
      rw [hW v hv, hV v hv, hPd]
      exact ⟨fun n => he i ⟨v, hv⟩ (φ n), (he' i ⟨v, hv⟩).comp hφ.tendsto_atTop,
        hφ.tendsto_atTop.eventually (hw i ⟨v, hv⟩)⟩)
  rw [hPd] at h3
  obtain ⟨R₀, h3⟩ := h3
  refine ⟨⌈R₀⌉₊, fun m hm => ?_⟩
  obtain ⟨h4, h5⟩ := h3 m (Nat.ceil_le.1 hm)
  obtain ⟨v, ⟨h6, h7⟩, hv⟩ := (h5.and self_mem_nhdsWithin).exists
  rw [hW v hv] at h7
  filter_upwards [h4, h7, hφ.tendsto_atTop.eventually (hR (⟨i, v, hv⟩, m)),
    hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt),
    hφ.tendsto_atTop.eventually (hw i ⟨v, hv⟩), hφ.tendsto_atTop.eventually
      ((he' i ⟨v, hv⟩).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))]
    with n h4 h7 h8 h9 h10 h0
  refine ⟨h4.2, h4.1, h8 _ (hPR n) h6 _ _ h4.2 h4.1 ?_⟩
  filter_upwards [h7, h10.eventually_isClear A hA hA1 hy.1 hx.1 m
    (notMem_of_mem_points_squeezedDisc ⟨he i ⟨v, hv⟩ (φ n), h0⟩ h6)] with r' h7 h11
  exact (phaseClass_eq_iff h9 hA0 hd1 h4.1 (h11 _ (le_abs_self _)) h4.2
    (h11 _ (by rw [abs_neg]; exact le_abs_self _))).2 h7

end SeibergWitten.HeegaardPlug
