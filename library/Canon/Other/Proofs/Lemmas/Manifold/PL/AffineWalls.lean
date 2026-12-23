import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Functions that are constant between the walls of affine functions

A function on space is locally constant where finitely many affine functions do not vanish. When
it takes the same value on both sides wherever a line crosses walls of one plane outside a closed
set, then off that set it extends to a locally constant function.

## Main results

* `Canon.exists_forall_apply_ne_zero`
* `Canon.eventually_indicator_add_indicator`: a cell cut out by affine functions at a crossing.
* `Canon.exists_extension_of_crossing`
-/

open Set Filter
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*}

/-- Some point of an open set avoids the zeros of finitely many nonzero affine functions. -/
theorem exists_forall_apply_ne_zero (I : Finset ι) (f : ι → E →ᴬ[ℝ] ℝ) {O : Set E}
    (hO : IsOpen O) (hne : O.Nonempty) (hf : ∀ i ∈ I, ∃ x, f i x ≠ 0) :
    ∃ x ∈ O, ∀ i ∈ I, f i x ≠ 0 := by
  classical
  induction I using Finset.induction_on generalizing O with
  | empty => exact hne.imp fun x hx => ⟨hx, by simp⟩
  | @insert a I haI ih =>
    rw [Finset.forall_mem_insert] at hf
    obtain ⟨y, hy⟩ := hf.1
    have hne' : (O ∩ {x | f a x ≠ 0}).Nonempty := by
      by_contra h
      have heq : Set.EqOn (f a).toAffineMap (0 : E →ᵃ[ℝ] ℝ) O := fun x hx => by
        by_contra hx'
        exact h ⟨x, hx, hx'⟩
      exact hy (by
        simpa using congrArg (fun g => g y) (AffineMap.ext_on (hO.affineSpan_eq_top hne) heq))
    obtain ⟨x, hx, hxI⟩ := ih (hO.inter (isOpen_ne.preimage (f a).continuous)) hne' hf.2
    exact ⟨x, hx.1, by simpa using And.intro hx.2 hxI⟩

/-- An affine function moves with the linear part. -/
theorem affine_apply_add (g : E →ᴬ[ℝ] ℝ) (x d : E) : g (x + d) = g x + g.contLinear d := by
  have h : ∀ y, g y = g.contLinear y + g 0 := fun y => congrFun g.decomp y
  rw [h (x + d), h x, map_add]
  ring

/-- The values of an affine function on a line. -/
theorem affine_apply_add_smul_eq (g : E →ᴬ[ℝ] ℝ) (x d : E) (a : ℝ) :
    g (x + a • d) = g x + a * (g (x + d) - g x) := by
  have h : ∀ y, g y = g.contLinear y + g 0 := fun y => congrFun g.decomp y
  simp only [h (x + a • d), h (x + d), h x, map_add, map_smul, smul_eq_mul]
  ring

/-- A cell cut out by affine functions of which at most one vanishes at a point is met by just
one of two opposite nearby points on a transversal line if it has the point on a facet, and
otherwise by both or neither. -/
theorem eventually_indicator_add_indicator (s : Finset κ) (c : κ → E →ᴬ[ℝ] ℝ) {x d : E}
    (hone : ∀ k ∈ s, ∀ l ∈ s, c k x = 0 → c l x = 0 → k = l)
    (hd : ∀ k ∈ s, c k x = 0 → c k (x + d) ≠ 0)
    [∀ y, Decidable (∀ k ∈ s, 0 < c k y)]
    [Decidable (∃ k ∈ s, c k x = 0 ∧ ∀ l ∈ s, l ≠ k → 0 < c l x)] :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((if ∀ k ∈ s, 0 < c k (x + ε • d) then 1 else 0) +
          (if ∀ k ∈ s, 0 < c k (x - ε • d) then 1 else 0) : ZMod 2) =
        if ∃ k ∈ s, c k x = 0 ∧ ∀ l ∈ s, l ≠ k → 0 < c l x then 1 else 0 := by
  classical
  have hsign : ∀ k ∈ s.filter (fun k => c k x ≠ 0), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (0 < c k (x + ε • d) ↔ 0 < c k x) ∧ (0 < c k (x - ε • d) ↔ 0 < c k x) := by
    intro k hk
    have h1 : Tendsto (fun ε : ℝ => c k (x + ε • d)) (𝓝[>] 0) (𝓝 (c k x)) :=
      ((show Continuous fun ε : ℝ => c k (x + ε • d) by fun_prop).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => c k (x - ε • d)) (𝓝[>] 0) (𝓝 (c k x)) :=
      ((show Continuous fun ε : ℝ => c k (x - ε • d) by fun_prop).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    rcases (Finset.mem_filter.1 hk).2.lt_or_gt with hlt | hgt
    · filter_upwards [h1.eventually_lt_const hlt, h2.eventually_lt_const hlt] with ε e₁ e₂
      exact ⟨iff_of_false e₁.not_gt hlt.not_gt, iff_of_false e₂.not_gt hlt.not_gt⟩
    · filter_upwards [h1.eventually_const_lt hgt, h2.eventually_const_lt hgt] with ε e₁ e₂
      exact ⟨iff_of_true e₁ hgt, iff_of_true e₂ hgt⟩
  filter_upwards [(s.filter fun k => c k x ≠ 0).eventually_all.2 hsign, self_mem_nhdsWithin]
    with ε hε (hε0 : 0 < ε)
  by_cases hz : ∃ k ∈ s, c k x = 0
  · obtain ⟨k, hk, hk0⟩ := hz
    have honly : ∀ l ∈ s, l ≠ k → c l x ≠ 0 := fun l hl hne hl0 => hne (hone l hl k hk hl0 hk0)
    by_cases hpos : ∀ l ∈ s, l ≠ k → 0 < c l x
    · rw [if_pos (show ∃ k ∈ s, c k x = 0 ∧ ∀ l ∈ s, l ≠ k → 0 < c l x from ⟨k, hk, hk0, hpos⟩)]
      have hiff : ∀ y, (∀ l ∈ s, l ≠ k → 0 < c l y) → ((∀ l ∈ s, 0 < c l y) ↔ 0 < c k y) :=
        fun y hy => ⟨fun h => h k hk, fun h l hl => by
          rcases eq_or_ne l k with rfl | hne
          exacts [h, hy l hl hne]⟩
      have hplus := hiff (x + ε • d) fun l hl hne =>
        (hε l (Finset.mem_filter.2 ⟨hl, honly l hl hne⟩)).1.2 (hpos l hl hne)
      have hminus := hiff (x - ε • d) fun l hl hne =>
        (hε l (Finset.mem_filter.2 ⟨hl, honly l hl hne⟩)).2.2 (hpos l hl hne)
      have e₁ : c k (x + ε • d) = ε * c k (x + d) := by rw [affine_apply_add_smul_eq, hk0]; ring
      have e₂ : c k (x - ε • d) = -(ε * c k (x + d)) := by
        rw [sub_eq_add_neg, ← neg_smul, affine_apply_add_smul_eq, hk0]; ring
      simp only [hplus, hminus, e₁, e₂]
      rcases (hd k hk hk0).lt_or_gt with hlt | hgt
      · rw [if_neg (mul_neg_of_pos_of_neg hε0 hlt).not_gt,
          if_pos (neg_pos.2 (mul_neg_of_pos_of_neg hε0 hlt)), zero_add]
      · rw [if_pos (mul_pos hε0 hgt), if_neg (neg_neg_iff_pos.2 (mul_pos hε0 hgt)).not_gt,
          add_zero]
    · have hnot : ¬ ∃ k ∈ s, c k x = 0 ∧ ∀ l ∈ s, l ≠ k → 0 < c l x := fun ⟨k', hk', hk0', h'⟩ =>
        hpos (hone k' hk' k hk hk0' hk0 ▸ h')
      push Not at hpos
      obtain ⟨l, hl, hne, hle⟩ := hpos
      have hl' := hε l (Finset.mem_filter.2 ⟨hl, honly l hl hne⟩)
      rw [if_neg hnot, if_neg fun h => hle.not_gt (hl'.1.1 (h l hl)),
        if_neg fun h => hle.not_gt (hl'.2.1 (h l hl)), add_zero]
  · push Not at hz
    have hnot : ¬ ∃ k ∈ s, c k x = 0 ∧ ∀ l ∈ s, l ≠ k → 0 < c l x :=
      fun ⟨k, hk, hk0, _⟩ => hz k hk hk0
    have hiff : (∀ k ∈ s, 0 < c k (x + ε • d)) ↔ ∀ k ∈ s, 0 < c k (x - ε • d) := by
      refine forall₂_congr fun k hk => ?_
      have h := hε k (Finset.mem_filter.2 ⟨hk, hz k hk⟩)
      rw [h.1, h.2]
    rw [if_neg hnot]
    simp only [hiff]
    exact CharTwo.add_self_eq_zero _

/-- **Extension across walls.** Let a function be locally constant where none of finitely many
affine functions vanishes and, off a closed set, take one value on both sides of each point where
the vanishing functions have one plane. Then it extends to a function that is constant on
connected sets off the closed set. -/
theorem exists_extension_of_crossing {α : Type*} [Inhabited α] (I : Finset ι) (f : ι → E →ᴬ[ℝ] ℝ)
    (hf : ∀ i ∈ I, ∃ x, f i x ≠ 0) {U : Set E} (hU : IsClosed U) (S : E → α)
    (hS : ∀ x, (∀ i ∈ I, f i x ≠ 0) → ∀ᶠ y in 𝓝 x, S y = S x)
    (hcross : ∀ x ∉ U, ∀ d, (∀ i ∈ I, ∀ j ∈ I, f i x = 0 → f j x = 0 →
        ∀ y, f i y = 0 ↔ f j y = 0) →
      (∀ i ∈ I, f i x = 0 → f i (x + d) ≠ 0) →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, S (x + ε • d) = S (x - ε • d)) :
    ∃ σ : E → α, (∀ B, IsPreconnected B → Disjoint B U → ∀ x ∈ B, ∀ y ∈ B, σ x = σ y) ∧
      ∀ x ∉ U, (∀ i ∈ I, f i x ≠ 0) → σ x = S x := by
  classical
  let := (⊥ : TopologicalSpace α)
  have : DiscreteTopology α := ⟨rfl⟩
  let Good : E → Prop := fun x => ∀ i ∈ I, f i x ≠ 0
  have hopen : IsOpen {x | Good x} := by
    simp only [Good, ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_ne.preimage (f i).continuous
  have hball : ∀ B : Set E, IsOpen B → Convex ℝ B → Disjoint B U →
      ∀ a ∈ B, Good a → ∀ b ∈ B, Good b → S a = S b := by
    intro B hBo hBc hBU a haB ha b hbB hb
    let J := (I ×ˢ I).filter fun p => ¬ ∀ y, f p.1 y = 0 ↔ f p.2 y = 0
    let comb : ι × ι → E → E →ᴬ[ℝ] ℝ := fun p z => f p.2 z • f p.1 - f p.1 z • f p.2
    have hJ : ∀ z, Good z → ∀ p ∈ J, ∃ y, comb p z y ≠ 0 := by
      intro z hz p hp
      obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
      by_contra hall
      push Not at hall
      refine hne fun y => ?_
      have h : f p.2 z * f p.1 y - f p.1 z * f p.2 y = 0 := hall y
      constructor <;> intro hy <;> rw [hy] at h <;> simp [hz _ hi, hz _ hj] at h <;> exact h
    obtain ⟨z, hzO, hz⟩ := exists_forall_apply_ne_zero (J.disjSum J)
      (Sum.elim (fun p => comb p a) fun p => comb p b) (hBo.inter hopen)
      ⟨a, haB, ha⟩ fun p hp => by
        rcases Finset.mem_disjSum.1 hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
        exacts [hJ a ha q hq, hJ b hb q hq]
    have hseg : ∀ a ∈ B, Good a → (∀ p ∈ J, comb p a z ≠ 0) → S a = S z := by
      intro a haB ha hz
      let γ : ℝ → E := fun s => a + s • (z - a)
      have hγc : Continuous γ := by fun_prop
      have hγ : ∀ (i : ι) (s : ℝ), f i (γ s) = f i a + s * (f i z - f i a) := fun i s => by
        simp only [γ, affine_apply_add_smul_eq, add_sub_cancel]
      have hsame : ∀ s, ∀ i ∈ I, ∀ j ∈ I, f i (γ s) = 0 → f j (γ s) = 0 →
          ∀ y, f i y = 0 ↔ f j y = 0 := by
        intro s i hi j hj hi0 hj0
        by_contra hne
        refine hz (i, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hne⟩) ?_
        show f j a * f i z - f i a * f j z = 0
        rw [hγ] at hi0 hj0
        rcases eq_or_ne s 0 with rfl | hs
        · exact absurd (by simpa using hi0) (ha i hi)
        · apply mul_left_cancel₀ hs
          linear_combination f j a * hi0 - f i a * hj0
      have hgood : ∀ s, ∀ᶠ t in 𝓝[≠] s, Good (γ t) := by
        refine fun s => I.eventually_all.2 fun i hi => ?_
        rcases eq_or_ne (f i (γ s)) 0 with h0 | h0
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ s) h1
          rw [hγ] at h0 h1
          have : (t - s) * (f i z - f i a) = 0 := by linear_combination h1 - h0
          rcases mul_eq_zero.1 this with h' | h'
          · exact ht (sub_eq_zero.1 h')
          · exact ha i hi (by linear_combination h0 - s * h')
        · exact ((((f i).continuous.comp hγc).continuousAt (x := s)).eventually_ne h0).filter_mono
            nhdsWithin_le_nhds
      have hloc : ∀ s, γ s ∈ B → ∃ r, ∀ᶠ t in 𝓝[≠] s, S (γ t) = r := by
        intro s hs
        have hd : ∀ i ∈ I, f i (γ s) = 0 → f i (γ s + (z - a)) ≠ 0 := by
          intro i hi h0 h1
          have : γ s + (z - a) = γ (s + 1) := by simp only [γ]; module
          rw [this, hγ] at h1
          rw [hγ] at h0
          exact ha i hi (by linear_combination (s + 1) * h0 - s * h1)
        have h := hcross (γ s) (disjoint_left.1 hBU hs) (z - a) (hsame s) hd
        obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.1 (hgood s)
        have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ e₁ ∈ Ioo 0 δ, ∀ e₂ ∈ Ioo 0 δ,
            S (γ (s + σ * e₁)) = S (γ (s + σ * e₂)) := by
          intro σ hσ e₁ he₁ e₂ he₂
          refine isPreconnected_Ioo.constant (f := fun e => S (γ (s + σ * e)))
            (fun e he => ?_) he₁ he₂
          have hmem : Good (γ (s + σ * e)) := hδg ⟨by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos he.1]
            rcases hσ with rfl | rfl <;> simpa using he.2, by
            rcases hσ with rfl | rfl <;> simp [he.1.ne']⟩
          refine ((continuousAt_const (y := S (γ (s + σ * e)))).congr ?_).continuousWithinAt
          exact (((hγc.comp (continuous_const.add
            (continuous_const.mul continuous_id))).continuousAt (x := e)).eventually
              (hS _ hmem)).mono fun x hx => hx.symm
        obtain ⟨e, he, he'⟩ := (h.and (Ioo_mem_nhdsGT hδ)).exists
        rw [show γ s + e • (z - a) = γ (s + e) by simp only [γ]; module,
          show γ s - e • (z - a) = γ (s - e) by simp only [γ]; module] at he
        refine ⟨S (γ (s + e)), ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)] with t (ht : t ≠ s) htb
        rw [Metric.mem_ball, Real.dist_eq] at htb
        rcases ht.lt_or_gt with hlt | hgt
        · have := hside (-1) (.inr rfl) (s - t) ⟨sub_pos.2 hlt, by
            rwa [abs_of_neg (sub_neg.2 hlt), neg_sub] at htb⟩ e he'
          rw [he]
          simpa [← sub_eq_add_neg] using this
        · have := hside 1 (.inl rfl) (t - s) ⟨sub_pos.2 hgt, by
            rwa [abs_of_pos (sub_pos.2 hgt)] at htb⟩ e he'
          simpa using this
      choose! r hr using hloc
      have hrloc : ∀ s, γ s ∈ B → ∀ᶠ t in 𝓝 s, r t = r s := by
        intro s hs
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hr s hs)
        filter_upwards [Metric.ball_mem_nhds s hδ,
          hγc.continuousAt.preimage_mem_nhds (hBo.mem_nhds hs)] with t ht htB
        rcases eq_or_ne t s with rfl | hne
        · rfl
        obtain ⟨y, hy, hy', hys⟩ : ∃ y, S (γ y) = r t ∧ y ∈ Metric.ball s δ ∧ y ≠ s :=
          ((hr t htB).and (((Metric.isOpen_ball.eventually_mem ht).and
            (isOpen_ne.eventually_mem hne)).filter_mono nhdsWithin_le_nhds)).exists
        exact hy.symm.trans (hball ⟨hy', hys⟩)
      have hend : ∀ s, γ s ∈ B → Good (γ s) → r s = S (γ s) := fun s hs hg => by
        obtain ⟨y, hy, hy'⟩ := ((hr s hs).and (((hγc.continuousAt (x := s)).eventually
          (hS _ hg)).filter_mono nhdsWithin_le_nhds)).exists
        exact hy.symm.trans hy'
      have h0 : γ 0 = a := by simp [γ]
      have h1 : γ 1 = z := by simp [γ]
      have hconv : Convex ℝ {s : ℝ | γ s ∈ B} := by
        rw [show {s : ℝ | γ s ∈ B} = (AffineMap.lineMap a z : ℝ →ᵃ[ℝ] E) ⁻¹' B by
          ext s
          simp [γ, AffineMap.lineMap_apply_module', add_comm]]
        exact hBc.affine_preimage _
      have key := hconv.isPreconnected.constant (f := r)
        (fun s hs => ((continuousAt_const (y := r s)).congr
          ((hrloc s hs).mono fun t ht => ht.symm)).continuousWithinAt)
        (show γ 0 ∈ B by rwa [h0]) (show γ 1 ∈ B by rw [h1]; exact hzO.1)
      rw [hend 0 (by rwa [h0]) (by rwa [h0]), hend 1 (by rw [h1]; exact hzO.1)
        (by rw [h1]; exact hzO.2), h0, h1] at key
      exact key
    exact (hseg a haB ha fun p hp => hz _ (Finset.inl_mem_disjSum.2 hp)).trans
      (hseg b hbB hb fun p hp => hz _ (Finset.inr_mem_disjSum.2 hp)).symm
  let σ : E → α := fun x =>
    if h : ∃ r, ∀ᶠ y in 𝓝 x, Good y → S y = r then h.choose else default
  have hσ : ∀ B : Set E, IsOpen B → Convex ℝ B → Disjoint B U →
      ∀ x ∈ B, ∀ y ∈ B, Good y → σ x = S y := by
    intro B hBo hBc hBU x hx y hy hg
    have hex : ∃ r, ∀ᶠ y in 𝓝 x, Good y → S y = r := ⟨S y,
      eventually_of_mem (hBo.mem_nhds hx) fun z hz hz' => hball B hBo hBc hBU z hz hz' y hy hg⟩
    simp only [σ, dif_pos hex]
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hex.choose_spec
    obtain ⟨z, hz, hzg⟩ :=
      exists_forall_apply_ne_zero I f (hOo.inter hBo) ⟨x, hxO, hx⟩ hf
    exact (hO z hz.1 hzg).symm.trans (hball B hBo hBc hBU z hz.2 hzg y hy hg)
  have hnhds : ∀ x ∉ U, ∃ δ > 0, Disjoint (Metric.ball x δ) U := fun x hx =>
    (Metric.isOpen_iff.1 hU.isOpen_compl x hx).imp fun δ h =>
      ⟨h.1, disjoint_left.2 fun y hy => h.2 hy⟩
  refine ⟨σ, fun B hB hBU x hx y hy => hB.constant (f := σ) (fun z hz => ?_) hx hy,
    fun x hx hg => ?_⟩
  · obtain ⟨δ, hδ, hd⟩ := hnhds z (disjoint_left.1 hBU hz)
    obtain ⟨g, hg, hgood⟩ := exists_forall_apply_ne_zero I f Metric.isOpen_ball
      ⟨z, Metric.mem_ball_self hδ⟩ hf
    refine ((continuousAt_const (y := σ z)).congr ?_).continuousWithinAt
    filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
    rw [hσ _ Metric.isOpen_ball (convex_ball _ _) hd z (Metric.mem_ball_self hδ) g hg hgood,
      hσ _ Metric.isOpen_ball (convex_ball _ _) hd z' hz' g hg hgood]
  · obtain ⟨δ, hδ, hd⟩ := hnhds x hx
    exact hσ _ Metric.isOpen_ball (convex_ball _ _) hd x (Metric.mem_ball_self hδ) x
      (Metric.mem_ball_self hδ) hg

end Canon
