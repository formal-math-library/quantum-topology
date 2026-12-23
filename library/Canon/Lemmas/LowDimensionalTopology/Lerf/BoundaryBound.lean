/-
Bounded cuts of the core from convex sets with frontiers of linear area.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Cosets
import Canon.Lemmas.LowDimensionalTopology.Lerf.HullCuts

/-!
# Cuts of the core from areas

For every `n` let `P n` be a closed convex set that is invariant under the shifted subgroup of
index `n`, contains the orbit of the first `n + 1` powers of `t`, is within `1/6` of the hull of
that orbit and has a frontier of area linear in `n` modulo the subgroup.  The segments from each
power of `t` to the next and to its products with the generators form a connected carrier with
linearly many unit balls modulo the subgroup, so linearly many cosets come near each frontier,
and the core has cuts with boundedly many exits.

## Main results

* `LowDimensionalTopology.exists_core_cuts_of_area`
-/

open MeasureTheory Metric Metric.FourPoint Set Filter Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

/-- A point whose coordinate is a limit of coordinates of points of a closed set lies in it. -/
theorem mem_of_klein_mem_closure_image {C : Set UpperHalfSpace} (hC : IsClosed C) {z :
    UpperHalfSpace}
    (hz : klein z ∈ closure (klein '' C)) : z ∈ C := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  choose u hu hue using hv
  obtain rfl : (fun n => klein (u n)) = v := funext hue
  refine hC.mem_of_tendsto (f := u) (b := atTop) ?_ (Eventually.of_forall hu)
  have hsq : ∀ p : UpperHalfSpace, 1 / toHyperboloid p 0 ^ 2 = 1 - ‖klein p‖ ^ 2 := fun p => by
    linarith [norm_klein_sq p]
  have hcosh : ∀ p : UpperHalfSpace, Real.cosh (dist p z) =
      (1 - ⟪klein p, klein z⟫) / (√(1 - ‖klein p‖ ^ 2) * √(1 - ‖klein z‖ ^ 2)) := by
    intro p
    have hp := toHyperboloid_zero_pos p
    have hzp := toHyperboloid_zero_pos z
    rw [inner_klein, ← hsq, ← hsq, Real.sqrt_div zero_le_one, Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_sq hp.le, Real.sqrt_sq hzp.le]
    field_simp
    ring
  have hz0 : 0 < √(1 - ‖klein z‖ ^ 2) := Real.sqrt_pos.2 (by
    rw [← hsq]; have := toHyperboloid_zero_pos z; positivity)
  have hi : Tendsto (fun n => ⟪klein (u n), klein z⟫) atTop (𝓝 ⟪klein z, klein z⟫) :=
    hlim.inner (tendsto_const_nhds (x := klein z))
  have hc : Tendsto (fun n => (1 - ⟪klein (u n), klein z⟫) /
      (√(1 - ‖klein (u n)‖ ^ 2) * √(1 - ‖klein z‖ ^ 2))) atTop
      (𝓝 ((1 - ⟪klein z, klein z⟫) / (√(1 - ‖klein z‖ ^ 2) * √(1 - ‖klein z‖ ^ 2)))) :=
    (tendsto_const_nhds.sub hi).div
      (((tendsto_const_nhds.sub (hlim.norm.pow 2)).sqrt).mul tendsto_const_nhds)
      (mul_ne_zero hz0.ne' hz0.ne')
  simp only [← hcosh, dist_self, Real.cosh_zero] at hc
  refine tendsto_iff_dist_tendsto_zero.2 (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hc (Real.cosh ε - 1)
    (by linarith [Real.one_lt_cosh.2 hε.ne'])
  refine ⟨N, fun n hn => ?_⟩
  have h2 := (abs_lt.1 (hN n hn)).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  by_contra hlt
  have : Real.cosh ε ≤ Real.cosh (dist (u n) z) := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos hε, abs_of_nonneg dist_nonneg]
    exact not_lt.1 hlt)
  linarith

/-- The points between two points. -/
def between (a b : UpperHalfSpace) : Set UpperHalfSpace :=
  {u | dist a u + dist u b = dist a b}

/-- The points between two points form a compact preconnected set. -/
theorem isCompact_between_and_isPreconnected (a b : UpperHalfSpace) :
    IsCompact (between a b) ∧ IsPreconnected (between a b) := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_isometry_geodesic a b
  suffices h : between a b = γ '' Icc 0 (dist a b) by
    rw [h]
    exact ⟨isCompact_Icc.image hγ.continuous,
      isPreconnected_Icc.image γ hγ.continuous.continuousOn⟩
  have hbet : ∀ t ∈ Icc (0 : ℝ) (dist a b), dist a (γ t) = t ∧ dist (γ t) b = dist a b - t := by
    intro t ht
    constructor
    · conv_lhs => rw [← h0, hγ.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
    · conv_lhs => rw [← h1, hγ.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
      ring
  refine Subset.antisymm (fun u hu => ?_) (image_subset_iff.2 fun t ht => ?_)
  · have hd := dist_nonneg (x := u) (y := b)
    have hu' : dist a u + dist u b = dist a b := hu
    have ht : dist a u ∈ Icc (0 : ℝ) (dist a b) := ⟨dist_nonneg, by linarith⟩
    refine ⟨dist a u, ht, ?_⟩
    obtain ⟨e1, e2⟩ := hbet _ ht
    rcases eq_or_lt_of_le (dist_nonneg (x := a) (y := b)) with hab | hab
    · have : dist a u = 0 := by linarith [dist_nonneg (x := a) (y := u)]
      rw [this, h0, ← dist_eq_zero.1 this]
    refine toHyperboloid_injective ((eq_smul_add_smul_of_lorentz (d1 := dist a u)
      (d2 := dist a b - dist a u) (A := toHyperboloid a) (B := toHyperboloid b)
      (by linarith) (lorentz_toHyperboloid_self a) (lorentz_toHyperboloid_self b)
      (lorentz_toHyperboloid_self _) (by rw [lorentz_toHyperboloid, add_sub_cancel])
      (by rw [lorentz_toHyperboloid, add_sub_cancel, dist_comm b a])
      (by rw [lorentz_toHyperboloid, dist_comm, e1]) (by rw [lorentz_toHyperboloid, e1])
      (by rw [lorentz_toHyperboloid, e2]) (by rw [lorentz_toHyperboloid, dist_comm, e2])).trans
      (Eq.symm (eq_smul_add_smul_of_lorentz (A := toHyperboloid a) (B := toHyperboloid b)
      (by linarith) (lorentz_toHyperboloid_self a) (lorentz_toHyperboloid_self b)
      (lorentz_toHyperboloid_self u) (by rw [lorentz_toHyperboloid, add_sub_cancel])
      (by rw [lorentz_toHyperboloid, add_sub_cancel, dist_comm b a])
      (by rw [lorentz_toHyperboloid, dist_comm]) (by rw [lorentz_toHyperboloid])
      (by rw [lorentz_toHyperboloid, show dist u b = dist a b - dist a u by linarith])
      (by rw [lorentz_toHyperboloid, dist_comm, show dist u b = dist a b - dist a u by linarith]))))
  · obtain ⟨e1, e2⟩ := hbet t ht
    show dist a (γ t) + dist (γ t) b = dist a b
    linarith

variable {G Q : Type*} [Group G] [Group Q] {φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {o :
    UpperHalfSpace}

/-- An isometry carries the points between two points to those between their images. -/
theorem mem_between_image {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} {a b u : UpperHalfSpace} (hu : u ∈
    between a b) :
    e u ∈ between (e a) (e b) := by
  simpa only [between, Set.mem_ofPred_eq, e.dist_eq] using hu

/-- The first `n + 1` powers of `t` and the segments from each to the next and to its products
with `B`. -/
def carrierStep (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace) (B : Set G) (t :
    G) (n : ℕ) : Set UpperHalfSpace :=
  {x | (∃ i ≤ n, x = φ (t ^ i) o) ∨ (∃ i < n, x ∈ between (φ (t ^ i) o) (φ (t ^ (i + 1)) o)) ∨
    ∃ i ≤ n, ∃ b ∈ B, x ∈ between (φ (t ^ i) o) (φ (t ^ i * b) o)}

/-- The carrier: the translates of these points and segments by the shifted subgroup. -/
def carrier (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace) (B : Set G) (t : G)
    (n : ℕ) : Set UpperHalfSpace :=
  {x | ∃ g ∈ shifted B t n, x ∈ φ g '' carrierStep φ o B t n}

/-- The points of the carrier lie between two points of the orbit of the powers of `t`. -/
theorem exists_between_of_mem_carrier {B : Set G} {t : G} {n : ℕ} {x : UpperHalfSpace}
    (hx : x ∈ carrier φ o B t n) :
    ∃ p ∈ (fun g => φ g o) '' {g | ∃ b ∈ shifted B t n, ∃ i ≤ n, g = b * t ^ i},
      ∃ q ∈ (fun g => φ g o) '' {g | ∃ b ∈ shifted B t n, ∃ i ≤ n, g = b * t ^ i},
        x ∈ between p q := by
  obtain ⟨g, hg, y, hy, rfl⟩ := hx
  have key : ∀ b ∈ shifted B t n, ∀ i ≤ n, φ g (φ (b * t ^ i) o) ∈
      (fun g => φ g o) '' {g | ∃ b ∈ shifted B t n, ∃ i ≤ n, g = b * t ^ i} := fun b hb i hi =>
    ⟨g * b * t ^ i, ⟨g * b, mul_mem hg hb, i, hi, rfl⟩, by
      show φ (g * b * t ^ i) o = φ g (φ (b * t ^ i) o)
      rw [mul_assoc, map_mul φ g, IsometryEquiv.mul_apply]⟩
  have h1 : ∀ i ≤ n, φ (t ^ i) o = φ (1 * t ^ i) o := fun i _ => by rw [one_mul]
  rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, hy⟩ | ⟨i, hi, b, hb, hy⟩
  · refine ⟨_, key 1 (one_mem _) i hi, _, key 1 (one_mem _) i hi, ?_⟩
    simp [between]
  · rw [h1 i hi.le, h1 (i + 1) hi] at hy
    exact ⟨_, key 1 (one_mem _) i hi.le, _, key 1 (one_mem _) (i + 1) hi, mem_between_image hy⟩
  · have hx : t ^ i * b * (t ^ i)⁻¹ ∈ shifted B t n :=
      Subgroup.subset_closure ⟨i, hi, b, hb, rfl⟩
    rw [h1 i hi, show t ^ i * b = t ^ i * b * (t ^ i)⁻¹ * t ^ i by group] at hy
    exact ⟨_, key 1 (one_mem _) i hi, _, key _ hx i hi, mem_between_image hy⟩

/-- The carrier is preconnected. -/
theorem isPreconnected_carrier (B : Set G) (t : G) (n : ℕ) :
    IsPreconnected (carrier φ o B t n) := by
  set T := carrier φ o B t n with hT
  have hstep : ∀ g ∈ shifted B t n, ∀ y ∈ carrierStep φ o B t n, φ g y ∈ T :=
    fun g hg y hy => ⟨g, hg, mem_image_of_mem _ hy⟩
  -- the set of the points joined to `o`
  set C := connectedComponentIn T o with hC
  have ho : o ∈ T := by simpa using hstep 1 (one_mem _) o (Or.inl ⟨0, n.zero_le, by simp⟩)
  have hseg : ∀ g ∈ shifted B t n, ∀ p q, between p q ⊆ carrierStep φ o B t n →
      (φ g p ∈ C ↔ φ g q ∈ C) := by
    intro g hg p q hsub
    have hpre := (isCompact_between_and_isPreconnected p q).2.image (φ g)
      (φ g).continuous.continuousOn
    have hin : φ g '' between p q ⊆ T := image_subset_iff.2 fun u hu => hstep g hg u (hsub hu)
    have hp : p ∈ between p q := by simp [between]
    have hq : q ∈ between p q := by simp [between]
    constructor <;> intro h
    · rw [hC, connectedComponentIn_eq h]
      exact hpre.subset_connectedComponentIn (mem_image_of_mem _ hp) hin (mem_image_of_mem _ hq)
    · rw [hC, connectedComponentIn_eq h]
      exact hpre.subset_connectedComponentIn (mem_image_of_mem _ hq) hin (mem_image_of_mem _ hp)
  have hpow : ∀ g ∈ shifted B t n, ∀ i ≤ n, (φ g (φ (t ^ i) o) ∈ C ↔ φ g o ∈ C) := by
    intro g hg i hi
    induction i with
    | zero => simp
    | succ i ih =>
      refine Iff.trans ?_ (ih (by omega))
      exact (hseg g hg _ _ fun u hu => Or.inr (Or.inl ⟨i, hi, hu⟩)).symm
  have hgen : ∀ g ∈ shifted B t n, ∀ i ≤ n, ∀ b ∈ B,
      (φ (g * (t ^ i * b * (t ^ i)⁻¹)) o ∈ C ↔ φ g o ∈ C) := by
    intro g hg i hi b hb
    have hx : t ^ i * b * (t ^ i)⁻¹ ∈ shifted B t n :=
      Subgroup.subset_closure ⟨i, hi, b, hb, rfl⟩
    rw [← hpow _ (mul_mem hg hx) i hi, ← hpow g hg i hi,
      ← IsometryEquiv.mul_apply, ← map_mul, mul_assoc g, inv_mul_cancel_right, map_mul φ g,
      IsometryEquiv.mul_apply]
    exact (hseg g hg _ _ fun u hu => Or.inr (Or.inr ⟨i, hi, b, hb, hu⟩)).symm
  have horb : ∀ g ∈ shifted B t n, φ g o ∈ C := by
    intro g hg
    induction hg using Subgroup.closure_induction_right with
    | one => simpa [hC] using mem_connectedComponentIn ho
    | mul_right x hx y hy ih =>
      obtain ⟨i, hi, b, hb, rfl⟩ := hy
      exact (hgen x hx i hi b hb).2 ih
    | mul_inv_cancel x hx y hy ih =>
      obtain ⟨i, hi, b, hb, rfl⟩ := hy
      refine (hgen _ (mul_mem hx (inv_mem (Subgroup.subset_closure ⟨i, hi, b, hb, rfl⟩)))
        i hi b hb).1 ?_
      rwa [inv_mul_cancel_right]
  have hall : T ⊆ C := by
    rintro _ ⟨g, hg, y, hy, rfl⟩
    have hsub : ∀ p q, between p q ⊆ carrierStep φ o B t n → y ∈ between p q →
        φ g p ∈ C → φ g y ∈ C := by
      intro p q hpq hy hp
      rw [hC, connectedComponentIn_eq hp]
      exact ((isCompact_between_and_isPreconnected p q).2.image (φ g)
        (φ g).continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (by simp [between]))
          (image_subset_iff.2 fun u hu => hstep g hg u (hpq hu) : φ g '' between p q ⊆ T)
              (mem_image_of_mem _ hy)
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, hy⟩ | ⟨i, hi, b, hb, hy⟩
    · exact (hpow g hg i hi).2 (horb g hg)
    · exact hsub _ _ (fun u hu => Or.inr (Or.inl ⟨i, hi, hu⟩)) hy
        ((hpow g hg i hi.le).2 (horb g hg))
    · exact hsub _ _ (fun u hu => Or.inr (Or.inr ⟨i, hi, b, hb, hu⟩)) hy
        ((hpow g hg i hi).2 (horb g hg))
  rw [show T = C from hall.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- Linearly many unit balls cover the carrier modulo the shifted subgroup. -/
theorem exists_unit_balls_carrier (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o :
    UpperHalfSpace) (B : Finset G) (t : G) :
    ∃ N : ℕ, ∀ n, ∃ Z : Finset UpperHalfSpace, Z.card ≤ N * (n + 1) ∧
      ∀ x ∈ carrier φ o (B : Set G) t n, ∃ a ∈ shifted (B : Set G) t n, ∃ z ∈ Z,
        dist (φ a x) z ≤ 1 := by
  classical
  set T₀ : Set UpperHalfSpace := between o (φ t o) ∪ ⋃ b ∈ B, between o (φ b o) with hT₀
  have hcpt : IsCompact T₀ := (isCompact_between_and_isPreconnected _ _).1.union
    (B.isCompact_biUnion fun b _ => (isCompact_between_and_isPreconnected _ _).1)
  obtain ⟨Z₀, -, hZ₀fin, hZ₀⟩ := hcpt.finite_cover_balls (e := 1) one_pos
  refine ⟨hZ₀fin.toFinset.card, fun n => ⟨
    ((Finset.range (n + 1)) ×ˢ hZ₀fin.toFinset).image fun p => φ (t ^ p.1) p.2, ?_, ?_⟩⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, mul_comm]
  rintro _ ⟨g, hg, y, hy, rfl⟩
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, IsometryEquiv.coe_one, id_eq]
  have key : ∀ i ≤ n, ∀ p q, between p q ⊆ T₀ → y ∈ between (φ (t ^ i) p) (φ (t ^ i) q) →
      ∃ z ∈ ((Finset.range (n + 1)) ×ˢ hZ₀fin.toFinset).image fun p => φ (t ^ p.1) p.2,
        dist y z ≤ 1 := by
    intro i hi p q hsub hy
    have hy' := mem_between_image (e := (φ (t ^ i)).symm) hy
    rw [IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply] at hy'
    obtain ⟨z, hz, hzd⟩ := mem_iUnion₂.1 (hZ₀ (hsub hy'))
    refine ⟨φ (t ^ i) z, (Finset.mem_image.2 ⟨(i, z),
      Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), hZ₀fin.mem_toFinset.2 hz⟩, rfl⟩), ?_⟩
    rw [← (φ (t ^ i)).symm.dist_eq, IsometryEquiv.symm_apply_apply]
    exact (mem_ball.1 hzd).le
  rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, hy⟩ | ⟨i, hi, b, hb, hy⟩
  · exact key i hi o (φ t o) subset_union_left (by simp [between])
  · rw [pow_succ, map_mul, IsometryEquiv.mul_apply] at hy
    exact key i hi.le o (φ t o) subset_union_left hy
  · rw [map_mul, IsometryEquiv.mul_apply] at hy
    exact key i hi o (φ b o) (fun u hu => Or.inr (mem_iUnion₂.2 ⟨b, hb, hu⟩)) hy

/-- **Cuts of the core from areas.**  If for every `n` a closed convex invariant set near the hull
of the shifted subgroup has frontier of area linear in `n` modulo the subgroup, every finite set
of core points lies in a cut with boundedly many exits. -/
theorem exists_core_cuts_of_area
    {D₀ : ℝ} (hD₀ : ∀ x : UpperHalfSpace, ∃ g : G, dist x (φ g o) ≤ D₀)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite) (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (χ : G →* Q) {H : Subgroup G} {t : G} {B : Finset G}
    (hB : (B : Set G) ⊆ H ⊓ χ.ker) (hH : H = Subgroup.closure (insert t (B : Set G)))
    (hinj : Function.Injective fun j : ℤ => χ t ^ j)
    (hqc : ∀ n, (shifted (B : Set G) t n).IsQuasiconvex (S : Set G))
    {a : G} (ha : a ∈ H ⊓ χ.ker) {C : ℝ} (hC : 0 ≤ C)
    (hax : ∀ n : ℕ, product o (φ (a ^ n) o) (φ (a ^ n)⁻¹ o) ≤ C)
    (hfar : ∀ r : ℝ, ∃ n : ℕ, r ≤ dist o (φ (a ^ n) o)) {Λ : ℝ≥0}
    (harea : ∀ n, ∃ P F : Set UpperHalfSpace, IsClosed P ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ u, dist p u + dist u q = dist p q → u ∈ P) ∧
      (∀ g ∈ shifted (B : Set G) t n, φ g '' P = P) ∧
      (∀ g ∈ shifted (B : Set G) t n, ∀ i ≤ n, φ (g * t ^ i) o ∈ P) ∧
      (∀ x ∈ P, ∃ y, dist x y ≤ 1 / 6 ∧ klein y ∈ closure (convexHull ℝ (klein ''
        ((fun g => φ g o) '' {g | ∃ b ∈ shifted (B : Set G) t n, ∃ i ≤ n, g = b * t ^ i})))) ∧
      (∀ p ∈ frontier P, ∃ g ∈ shifted (B : Set G) t n, φ g p ∈ F) ∧
      μH[2] F ≤ Λ * (n + 1 : ℕ))
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ (A : ℕ) (D' : ℝ), ∀ F : Finset G, (∀ g ∈ F, IsCorePoint φ o (H ⊓ χ.ker) D (φ g⁻¹ o)) →
      ∃ Ω : Set (G ⧸ H), Ω.Finite ∧ (∀ g ∈ F, (g : G ⧸ H) ∈ Ω) ∧
        Ω ⊆ coreCosets φ o H (H ⊓ χ.ker) D' ∧ (exits S Ω).ncard ≤ A := by
  classical
  choose P F hclosed hconv hinv horb hhull hfront hF using harea
  have : Countable G := by
    have h : (univ : Set G) = ⋃ r : ℕ, {g | dist o (φ g o) ≤ (r : ℝ)} :=
      (eq_univ_of_forall fun g => mem_iUnion.2 (exists_nat_ge (dist o (φ g o)))).symm
    exact countable_univ_iff.1 (h ▸ countable_iUnion fun r => (hfin r).countable)
  obtain ⟨L, hL⟩ := (S.finite_toSet.image fun s => dist o (φ s o)).bddAbove
  have hL' : ∀ s ∈ S, dist o (φ s o) ≤ max L 0 := fun s hs =>
    (hL ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_card_le_of_cosets_near_frontier φ o hD₀ hfin (D + 12 + max L 0)
  obtain ⟨N, hN⟩ := exists_unit_balls_carrier φ o B t
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (Λ : ℝ≥0∞) / ENNReal.ofReal (1 / 160000) ≤ W := by
    have : (Λ : ℝ≥0∞) / ENNReal.ofReal (1 / 160000) ≠ ∞ :=
      ENNReal.div_ne_top ENNReal.coe_ne_top (by simp)
    obtain ⟨W, hW⟩ := ENNReal.exists_nat_gt this
    exact ⟨W, hW.le⟩
  set κ := M * (W + N)
  refine ⟨4 * (S.card * κ), 14 + 1 / 6 + (D + 12) + 1 + C + 12, fun F' hF' =>
    exists_core_cuts_of_hulls hD₀ hfin S hgen (le_max_right L 0) hL' χ hB hH hinj hqc ha hC hax
      hfar hD P (fun n => ?_) hinv hconv hhull (κ := κ) (fun n I hI hnear => ?_) F' hF'⟩
  · rintro _ ⟨g, hg, rfl⟩
    simpa using horb n g hg 0 n.zero_le
  set Y := (fun g => φ g o) '' {g | ∃ b ∈ shifted (B : Set G) t n, ∃ i ≤ n, g = b * t ^ i}
  have hYP : Y ⊆ P n := by
    rintro _ ⟨_, ⟨b, hb, i, hi, rfl⟩, rfl⟩
    exact horb n b hb i hi
  have hTP : carrier φ o (B : Set G) t n ⊆ P n := fun x hx => by
    obtain ⟨p, hp, q, hq, hx⟩ := exists_between_of_mem_carrier hx
    exact hconv n p (hYP hp) q (hYP hq) x hx
  have hne : (frontier (P n)).Nonempty := by
    by_contra hempty
    have hPne : (P n).Nonempty := ⟨_, horb n 1 (one_mem _) 0 n.zero_le⟩
    have huniv : P n = univ := by
      by_contra hne'
      obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hne'
      obtain ⟨x, hx⟩ := hPne
      obtain ⟨f, hf, -⟩ := exists_frontier_klein_mem_segment hx hy
      exact hempty ⟨f, hf⟩
    have hfinite := finite_nearCosets_of_hull hD₀ hfin S.finite_toSet hgen (hqc n) hPne
      (hhull n) 0
    have : (univ : Set (G ⧸ shifted (B : Set G) t n)).Finite := hfinite.subset fun q _ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl, by rw [infDist_zero_of_mem (huniv ▸ mem_univ _)]⟩
    have hinj' : Function.Injective fun j : ℤ => ((t ^ j : G) : G ⧸ shifted (B : Set G) t n) := by
      intro i j h
      have hker := (shifted_le χ hB (hH ▸ Subgroup.subset_closure (mem_insert _ _)) n
        (QuotientGroup.eq.1 h)).2
      rw [SetLike.mem_coe, Subgroup.mem_toSubmonoid, MonoidHom.mem_ker, map_mul, map_inv, map_zpow,
        map_zpow, inv_mul_eq_one] at hker
      exact hinj hker
    exact infinite_range_of_injective hinj' (this.subset (subset_univ _))
  obtain ⟨Z, hZcard, hZ⟩ := hN n
  have hcount := hM (shifted (B : Set G) t n) (P n) (carrier φ o (B : Set G) t n) (F n) (hconv n)
    (hclosed n) (hinv n) hne hTP (isPreconnected_carrier _ _ _)
    (fun C' hC' hconv' hTC' p hp => by
      obtain ⟨y, hpy, hy⟩ := hhull n p hp
      refine ⟨y, mem_of_klein_mem_closure_image hC' (closure_mono ?_ hy), hpy⟩
      refine convexHull_min (image_mono fun x hx => hTC' ?_) (convex_image_klein hconv')
      obtain ⟨_, ⟨b, hb, i, hi, rfl⟩, rfl⟩ := hx
      refine ⟨b, hb, φ (t ^ i) o, Or.inl ⟨i, hi, rfl⟩, ?_⟩
      show φ b (φ (t ^ i) o) = φ (b * t ^ i) o
      rw [map_mul, IsometryEquiv.mul_apply])
    (hfront n) Z hZ I hI hnear
  have h : (I.card : ℝ≥0∞) ≤ ((κ * (n + 1) : ℕ) : ℝ≥0∞) := by
    refine hcount.trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, mul_assoc, add_mul]
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · refine le_trans (ENNReal.div_le_div_right
        ((measure_mono inter_subset_right).trans (hF n)) _) ?_
      rw [ENNReal.mul_div_right_comm]
      exact mul_le_mul_left hW _
    · exact_mod_cast hZcard
  exact_mod_cast h

end LowDimensionalTopology
