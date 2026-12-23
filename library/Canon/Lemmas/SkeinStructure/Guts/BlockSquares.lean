/-
Discs from their rims and blocks from squares between their caps.
-/
import Canon.Lemmas.SkeinStructure.Guts.BandChains
import Canon.Lemmas.SkeinStructure.Guts.BlockCharts
import Canon.Lemmas.SkeinStructure.Guts.SquareRim

/-!
# Discs and blocks from squares

Arcs that follow each other in a cycle and meet only so make a circle in equal steps.  A circle
on the rim of a disc extends to a chart of the disc, and so do four arcs to a square.  Squares
that stand on the rim of one cap of a ball, meet only in whole verticals and end on the other cap
give a product chart of the ball.

## Main results

* `SkeinStructure.Guts.exists_circle_of_cycle`
* `SkeinStructure.Guts.exists_disc_of_rim`, `SkeinStructure.Guts.exists_square_onto`
* `SkeinStructure.Guts.exists_top_of_squares`, `SkeinStructure.Guts.exists_blockChart_of_squares`
-/

open Set Metric Topology BallCut
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- Two maps of a compact space with one fibre relation, the first onto the circle, differ by an
embedded circle. -/
theorem exists_circle_factor {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {α : Z → Circle}
    {β : Z → X} (hα : Continuous α) (hs : Function.Surjective α) (hβ : Continuous β)
    (h : ∀ z z', α z = α z' ↔ β z = β z') :
    ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ (∀ z, γ (α z) = β z) ∧
      range γ = range β := by
  choose s hsα using hs
  have hγ : ∀ z, β (s (α z)) = β z := fun z ↦ (h _ _).1 (hsα _)
  refine ⟨β ∘ s, ?_, fun u v e ↦ ?_, hγ, ?_⟩
  · have hq : IsQuotientMap α :=
      hα.isClosedMap.isQuotientMap hα fun u ↦ ⟨s u, hsα u⟩
    refine hq.continuous_iff.2 ?_
    convert hβ using 1
    exact funext hγ
  · rw [← hsα u, ← hsα v]
    exact (h _ _).2 e
  · exact Subset.antisymm (range_subset_iff.2 fun u ↦ mem_range_self _)
      (range_subset_iff.2 fun z ↦ ⟨α z, hγ z⟩)

/-- **A cycle of arcs is a circle in equal steps.**  The middle of the arc `j` is sent from the
angle `2 π j / n`. -/
theorem exists_circle_of_cycle {n : ℕ} (hn : 0 < n) (c : ℤ → C(I, X))
    (hper : ∀ j, c (j + n) = c j) (hjoin : ∀ j, c j 1 = c (j + 1) 0)
    (hmeet : ∀ i j a b, c i a = c j b →
      ((n : ℤ) ∣ j - i ∧ a = b) ∨ ((n : ℤ) ∣ j - i - 1 ∧ a = 1 ∧ b = 0) ∨
        ((n : ℤ) ∣ i - j - 1 ∧ a = 0 ∧ b = 1)) :
    ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧
      (∀ (j : ℤ) (a : I), γ (Circle.exp (2 * π * ((j : ℝ) + a - 1 / 2) / n)) = c j a) ∧
      range γ = ⋃ j, range (c j) := by
  let α : ℤ → I → Circle := fun j a ↦ Circle.exp (2 * π * ((j : ℝ) + a - 1 / 2) / n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcd : ∀ {i j : ℤ}, (n : ℤ) ∣ j - i → c i = c j := fun {i j} ⟨l, hl⟩ ↦ by
    have hp : Function.Periodic c (n : ℤ) := hper
    obtain rfl : j = i + l * n := by linarith
    exact (hp.int_mul l i).symm
  have hα : ∀ i j a b, α i a = α j b ↔ ∃ l : ℤ, (i : ℝ) + a = j + b + l * n := fun i j a b ↦ by
    simp only [α, Circle.exp_eq_exp]
    refine exists_congr fun l ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · field_simp at e
      nlinarith [Real.pi_pos]
    · field_simp
      linear_combination 2 * e
  have key : ∀ i j a b, α i a = α j b ↔ c i a = c j b := by
    refine fun i j a b ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨l, hl⟩ := (hα i j a b).1 e
      obtain ⟨d, hd⟩ : ∃ d : ℤ, d = j + l * n - i := ⟨_, rfl⟩
      have hd' : (d : ℝ) = a - b := by
        rw [hd]; push_cast; linarith
      have h1 : (d : ℝ) ≤ 1 ∧ -1 ≤ (d : ℝ) := by
        constructor <;> linarith [a.2.1, a.2.2, b.2.1, b.2.2]
      have h1' : d ≤ 1 ∧ -1 ≤ d := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = -1 := by omega
      · obtain rfl : a = b := Subtype.ext (by push_cast at hd'; linarith)
        exact DFunLike.congr_fun (hcd (i := i) (j := j) ⟨-l, by linarith⟩) a
      · push_cast at hd'
        obtain rfl : a = 1 := Subtype.ext (by rw [Icc.coe_one]; linarith [a.2.2, b.2.1])
        obtain rfl : b = 0 := Subtype.ext (by rw [Icc.coe_zero]; rw [Icc.coe_one] at hd'; linarith)
        rw [hjoin i, hcd (i := i + 1) (j := j) ⟨-l, by linarith⟩]
      · push_cast at hd'
        obtain rfl : b = 1 := Subtype.ext (by rw [Icc.coe_one]; linarith [a.2.1, b.2.2])
        obtain rfl : a = 0 := Subtype.ext (by rw [Icc.coe_zero]; rw [Icc.coe_one] at hd'; linarith)
        rw [hjoin j, hcd (i := i) (j := j + 1) ⟨-l, by linarith⟩]
    · rw [hα]
      rcases hmeet i j a b e with ⟨⟨l, hl⟩, rfl⟩ | ⟨⟨l, hl⟩, rfl, rfl⟩ | ⟨⟨l, hl⟩, rfl, rfl⟩
      all_goals
        have hl' := congrArg (Int.cast : ℤ → ℝ) hl
        push_cast at hl'
      · exact ⟨-l, by push_cast; linarith⟩
      · exact ⟨-l, by push_cast; simp; linarith⟩
      · exact ⟨l, by simp; linarith⟩
  have hmod : ∀ j a, α j a = α ((j % n).toNat : ℕ) a := fun j a ↦ (key _ _ _ _).2 <| by
    rw [hcd (i := j) (j := ((j % n).toNat : ℕ)) ?_]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact ⟨-(j / n), by linarith [Int.emod_add_mul_ediv j n]⟩
  have hlt : ∀ j : ℤ, (j % n).toNat < n := fun j ↦ by
    have := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < n)
    omega
  obtain ⟨γ, hγ, hγi, hγα, hγr⟩ := exists_circle_factor
    (Z := Fin n × I) (α := fun z ↦ α (z.1 : ℕ) z.2) (β := fun z ↦ c (z.1 : ℕ) z.2)
    (continuous_prod_of_discrete_left.2 fun i ↦ by simp only [α]; fun_prop)
    (fun u ↦ by
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      set x : ℝ := θ * n / (2 * π) + 1 / 2 with hx
      refine ⟨(⟨_, hlt ⌊x⌋⟩, ⟨Int.fract x, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
        (hmod ⌊x⌋ _).symm.trans (congrArg Circle.exp ?_)⟩
      simp only [Int.floor_add_fract, hx]
      field_simp
      ring)
    (continuous_prod_of_discrete_left.2 fun i ↦ (c ((i : ℕ) : ℤ)).continuous) fun z z' ↦ key _ _ _ _
  have hall : ∀ (j : ℤ) a, γ (α j a) = c j a := fun j a ↦ by
    rw [hmod]
    exact (hγα (⟨_, hlt j⟩, a)).trans ((key _ _ _ _).1 (hmod j a).symm)
  refine ⟨γ, hγ, hγi, hall, hγr.trans (Subset.antisymm (range_subset_iff.2 fun z ↦
    mem_iUnion.2 ⟨_, mem_range_self _⟩) (iUnion_subset fun j ↦ range_subset_iff.2 fun a ↦ ?_))⟩
  exact ⟨(⟨_, hlt j⟩, a), (key _ _ _ _).1 (hmod j a).symm⟩

omit [T2Space X] in
/-- A circle on the rim of a disc extends to a chart of the disc. -/
theorem exists_disc_of_rim {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e) {γ : Circle → X}
    (hγ : Continuous γ) (hγi : Function.Injective γ)
    (hm : ∀ u, γ u ∈ e '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ q : closedBall (0 : ℂ) 1 → X, IsEmbedding q ∧ range q = range e ∧
      (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (u : ℂ) = z → q z = γ u) ∧
      (∀ z, q z ∈ e '' {z | ‖(z : ℂ)‖ = 1} ↔ ‖(z : ℂ)‖ = 1) ∧
      range γ = e '' {z | ‖(z : ℂ)‖ = 1} := by
  classical
  let f : ℂ → X := fun z ↦ if h : ‖z‖ = 1 then γ ⟨z, mem_sphere_zero_iff_norm.2 h⟩
    else e ⟨0, by simp⟩
  have hf : ∀ (z : ℂ) (u : Circle), (u : ℂ) = z → f z = γ u := fun z u hu ↦ by
    have h : ‖z‖ = 1 := hu ▸ Circle.norm_coe u
    simp only [f, dif_pos h]
    exact congrArg γ (Subtype.ext hu.symm)
  have hfr : frontier (closedBall (0 : ℂ) 1) = sphere (0 : ℂ) 1 :=
    frontier_closedBall _ one_ne_zero
  obtain ⟨q, hq, hqr, hqf, hqb⟩ := exists_extension_of_convex (E := ℂ) (S := closedBall (0 : ℂ) 1)
    Complex.finrank_real_complex (convex_closedBall _ _) (isCompact_closedBall _ _)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero]) he (f := f)
    (by
      rw [hfr, continuousOn_iff_continuous_domRestrict]
      exact hγ.congr fun u ↦ (hf u u rfl).symm)
    (by
      rw [hfr]
      intro z hz z' hz' e
      rw [hf z ⟨z, hz⟩ rfl, hf z' ⟨z', hz'⟩ rfl] at e
      exact congrArg Subtype.val (hγi e))
    (by
      rw [hfr]
      intro z hz
      rw [hf z ⟨z, hz⟩ rfl]
      exact hm _)
  simp only [hfr, mem_sphere_zero_iff_norm] at hqf hqb
  refine ⟨q, hq, hqr, fun z u hu ↦ ?_, hqb,
    Subset.antisymm (range_subset_iff.2 hm) ?_⟩
  · rw [hqf z (hu ▸ Circle.norm_coe u), hf z u hu]
  · rintro x hx
    obtain ⟨z, rfl⟩ := hqr.symm.subset (image_subset_range _ _ hx)
    have hz := (hqb z).1 hx
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, ((hqf z hz).trans (hf _ _ rfl)).symm⟩

omit [T2Space X] in
/-- **Four arcs on the rim of a disc extend to a square on it.** -/
theorem exists_square_onto {e : closedBall (0 : ℂ) 1 → X} (he : IsEmbedding e)
    (f g : Bool → C(I, X)) (hfi : ∀ a, Function.Injective (f a))
    (hgi : ∀ b, Function.Injective (g b))
    (hcorner : ∀ a b, f a (endPoint b) = g b (endPoint a))
    (hff : ∀ x y, f false x ≠ f true y) (hgg : ∀ x y, g false x ≠ g true y)
    (hfg : ∀ a b x y, f a x = g b y → x = endPoint b ∧ y = endPoint a)
    (hfm : ∀ a x, f a x ∈ e '' {z | ‖(z : ℂ)‖ = 1})
    (hgm : ∀ b x, g b x ∈ e '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ q : C(I × I, X), IsEmbedding q ∧ range q = range e ∧
      (∀ a x, q (endPoint a, x) = f a x) ∧ (∀ b x, q (x, endPoint b) = g b x) ∧
      ∀ p, q p ∈ e '' {z | ‖(z : ℂ)‖ = 1} ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  have hend : ∀ b, endPoint b = bif b then (1 : I) else 0 := fun b ↦ by
    cases b <;> rfl
  simp only [hend] at hcorner hfg ⊢
  obtain ⟨h, hh⟩ := exists_squareChart
  obtain ⟨γ, hγ, hγi, hγc, hγv⟩ := exists_rimCurve h hh (fun a ↦ (f a).continuous)
    (fun b ↦ (g b).continuous) hfi hgi hcorner hff hgg hfg
  obtain ⟨q, hq, hqr, hqγ, hqb, -⟩ := exists_disc_of_rim he hγ hγi fun u ↦ by
    rcases hγc u with ⟨a, x, h⟩ | ⟨b, x, h⟩ <;> rw [← h]
    exacts [hfm a x, hgm b x]
  refine ⟨⟨q ∘ h, hq.continuous.comp h.continuous⟩, hq.comp h.isEmbedding, ?_, fun a x ↦ ?_,
    fun b x ↦ ?_, fun p ↦ (hqb _).trans (hh p)⟩
  · exact (h.surjective.range_comp q).trans hqr
  all_goals show q (h _) = _
  · have hn : ‖(h (bif a then 1 else 0, x) : ℂ)‖ = 1 := (hh _).2 (by cases a <;> simp)
    rw [hqγ _ ⟨_, mem_sphere_zero_iff_norm.2 hn⟩ rfl]
    exact (hγv a x _).1 rfl
  · have hn : ‖(h (x, bif b then 1 else 0) : ℂ)‖ = 1 := (hh _).2 (by cases b <;> simp)
    rw [hqγ _ ⟨_, mem_sphere_zero_iff_norm.2 hn⟩ rfl]
    exact (hγv b x _).2 rfl

/-- **The upper cap follows the squares.** -/
theorem exists_top_of_squares {e₀ e : closedBall (0 : ℂ) 1 → X} (he₀ : IsEmbedding e₀)
    (he : IsEmbedding e) {ι : Type*} [Finite ι] (Λ : ι → C(I × I, X))
    (hrim : e₀ '' {z | ‖(z : ℂ)‖ = 1} = ⋃ k, range fun a ↦ Λ k (a, 0))
    (hmeet : ∀ k l p q, Λ k p = Λ l q → p.2 = q.2 ∧ ∀ v, Λ k (p.1, v) = Λ l (q.1, v))
    (htop : ∀ k a, Λ k (a, 1) ∈ e '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ e₁ : closedBall (0 : ℂ) 1 → X, IsEmbedding e₁ ∧ range e₁ = range e ∧
      (∀ k a z, e₀ z = Λ k (a, 0) → e₁ z = Λ k (a, 1)) ∧
      ∀ z, e₁ z ∈ e '' {z | ‖(z : ℂ)‖ = 1} ↔ ‖(z : ℂ)‖ = 1 := by
  have := Fintype.ofFinite ι
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hex : ∀ x : ι × I, ∃ u : Circle,
      e₀ ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ = Λ x.1 (x.2, 0) := fun x ↦ by
    obtain ⟨z, hz, h⟩ := hrim.symm.subset (mem_iUnion.2 ⟨x.1, x.2, rfl⟩)
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, h⟩
  choose α hα using hex
  let ι' : Circle → closedBall (0 : ℂ) 1 := fun u ↦
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι' : IsEmbedding ι' := IsEmbedding.inclusion sphere_subset_closedBall
  obtain ⟨γ, hγ, hγi, hγα, -⟩ := exists_circle_factor (α := α)
    (β := fun x : ι × I ↦ Λ x.1 (x.2, 1))
    ((he₀.comp hι').isInducing.continuous_iff.2 (by
      rw [show (e₀ ∘ ι') ∘ α = fun x ↦ Λ x.1 (x.2, 0) from funext hα]
      exact continuous_prod_of_discrete_left.2 fun k ↦ by fun_prop))
    (fun u ↦ by
      obtain ⟨k, a, h⟩ := mem_iUnion.1 (hrim.subset ⟨ι' u, Circle.norm_coe u, rfl⟩)
      exact ⟨(k, a), (he₀.comp hι').injective ((hα (k, a)).trans h)⟩)
    (continuous_prod_of_discrete_left.2 fun k ↦ by fun_prop)
    fun x y ↦ ⟨fun h ↦ (hmeet _ _ (x.2, 0) (y.2, 0)
      (((hα x).symm.trans (congrArg (e₀ ∘ ι') h)).trans (hα y))).2 1, fun h ↦
        (he₀.comp hι').injective (((hα x).trans ((hmeet _ _ (x.2, 1) (y.2, 1) h).2 0)).trans
          (hα y).symm)⟩
  obtain ⟨q, hq, hqr, hqγ, hqb, -⟩ := exists_disc_of_rim he hγ hγi fun u ↦ by
    obtain ⟨k, a, h⟩ := mem_iUnion.1 (hrim.subset ⟨ι' u, Circle.norm_coe u, rfl⟩)
    rw [show u = α (k, a) from ((he₀.comp hι').injective ((hα (k, a)).trans h)).symm, hγα]
    exact htop k a
  refine ⟨q, hq, hqr, fun k a z hz ↦ ?_, hqb⟩
  obtain rfl : z = ι' (α (k, a)) := he₀.injective (hz.trans (hα (k, a)).symm)
  exact (hqγ _ _ rfl).trans (hγα (k, a))

/-- **A block from squares between its caps.** -/
theorem exists_blockChart_of_squares {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    {e₀ e₁ : closedBall (0 : ℂ) 1 → X} (he₀ : IsEmbedding e₀) (he₁ : IsEmbedding e₁)
    (h₀B : range e₀ ⊆ B ∩ T) (h₁B : range e₁ ⊆ B ∩ T) (h₀₁ : Disjoint (range e₀) (range e₁))
    {ι : Type*} [Finite ι] (Λ : ι → C(I × I, X))
    (hrim : e₀ '' {z | ‖(z : ℂ)‖ = 1} = ⋃ k, range fun a ↦ Λ k (a, 0))
    (hinj : ∀ k, Function.Injective fun a ↦ Λ k (a, 0))
    (hm : ∀ k, range (Λ k) ⊆ B ∩ T)
    (htop : ∀ k a z, e₀ z = Λ k (a, 0) → e₁ z = Λ k (a, 1))
    (hmeet : ∀ k l p q, Λ k p = Λ l q → p.2 = q.2 ∧ ∀ v, Λ k (p.1, v) = Λ l (q.1, v))
    (hcap₀ : ∀ k p, Λ k p ∈ range e₀ → p.2 = 0) (hcap₁ : ∀ k p, Λ k p ∈ range e₁ → p.2 = 1) :
    ∃ H : closedBall (0 : ℂ) 1 × I → X, IsEmbedding H ∧ range H = B ∧
      (∀ z, H (z, 0) = e₀ z) ∧ (∀ z, H (z, 1) = e₁ z) ∧
      (∀ k a z u, e₀ z = Λ k (a, 0) → H (z, u) = Λ k (a, u)) ∧
      (∀ p, H p ∈ T ↔ p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1) ∧
      B ∩ T = range e₀ ∪ range e₁ ∪ ⋃ k, range (Λ k) := by
  classical
  let bot : ι → C(I, X) := fun k ↦ (Λ k).comp ⟨fun a ↦ (a, 0), by fun_prop⟩
  have hbot : ∀ k, IsEmbedding (bot k) := fun k ↦
    ((bot k).continuous.isClosedEmbedding (hinj k)).isEmbedding
  let χ : ι → X × I → X := fun k x ↦
    if h : x.1 ∈ range (bot k) then Λ k ((hbot k).toHomeomorph.symm ⟨x.1, h⟩, x.2) else x.1
  have hχ : ∀ k a u, χ k (Λ k (a, 0), u) = Λ k (a, u) := fun k a u ↦ by
    have h : Λ k (a, 0) ∈ range (bot k) := ⟨a, rfl⟩
    simp only [χ, dif_pos h]
    rw [show (hbot k).toHomeomorph.symm ⟨_, h⟩ = a from
      (hbot k).toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)]
  have himg : ∀ k, χ k '' (range (bot k) ×ˢ univ) = range (Λ k) := fun k ↦ by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, u⟩, ⟨⟨a, rfl⟩, -⟩, rfl⟩
      exact ⟨(a, u), (hχ k a u).symm⟩
    · rintro _ ⟨⟨a, u⟩, rfl⟩
      exact ⟨(Λ k (a, 0), u), ⟨⟨a, rfl⟩, mem_univ _⟩, hχ k a u⟩
  obtain ⟨H, hH, hr, h0, h1, hside, hT, hBT⟩ := exists_blockChart hB he₀ he₁ h₀B h₁B h₀₁
    (fun k ↦ range (bot k)) (fun k ↦ (isCompact_range (bot k).continuous).isClosed) hrim χ
    (fun k ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((Λ k).continuous.comp (((hbot k).toHomeomorph.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk
          fun x : (range (bot k) ×ˢ univ : Set (X × I)) ↦ x.2.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))).congr fun x ↦ ?_
      simp only [domRestrict_apply, Function.comp_apply, χ, dif_pos x.2.1])
    (fun k x hx ↦ hm k (himg k ▸ mem_image_of_mem _ hx))
    (by rintro k _ ⟨a, rfl⟩; exact hχ k a 0)
    (by rintro k z - ⟨a, ha⟩; rw [← ha, show bot k a = Λ k (a, 0) from rfl, hχ]
        exact (htop k a z ha.symm).symm)
    (by rintro k l _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ u
        rw [show χ l (bot k a, u) = χ l (bot l b, u) by rw [hb]]
        exact (hχ k a u).trans (((hmeet k l (a, 0) (b, 0) hb.symm).2 u).trans (hχ l b u).symm))
    (by rintro k l _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ u v h
        rw [show bot k a = Λ k (a, 0) from rfl, show bot l b = Λ l (b, 0) from rfl, hχ, hχ] at h
        obtain ⟨huv, hl⟩ := hmeet k l (a, u) (b, v) h
        exact ⟨hl 0, huv⟩)
    (by rintro k _ ⟨a, rfl⟩ u h
        rw [show bot k a = Λ k (a, 0) from rfl, hχ] at h
        exact hcap₀ k (a, u) h)
    (by rintro k _ ⟨a, rfl⟩ u h
        rw [show bot k a = Λ k (a, 0) from rfl, hχ] at h
        exact hcap₁ k (a, u) h)
  refine ⟨H, hH, hr, h0, h1, fun k a z u hz ↦ ?_, hT, hBT.trans ?_⟩
  · have hzn : ‖(z : ℂ)‖ = 1 := by
      obtain ⟨z', hz', he⟩ := hrim.symm.subset (mem_iUnion.2 ⟨k, a, rfl⟩)
      exact he₀.injective (hz.trans he.symm) ▸ hz'
    rw [hside k z u hzn ⟨a, hz.symm⟩, hz, hχ]
  · simp only [himg]

end SkeinStructure.Guts

end
