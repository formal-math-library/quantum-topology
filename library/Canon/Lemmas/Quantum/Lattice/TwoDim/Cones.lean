/-
Sums of products of weights across the boundaries of cones of the square lattice.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Crossing weights at the boundaries of cones

The cone of slope `t` consists of the sites `(x, y)` of `ℤ²` with `|y| ≤ t |x|`; it is the cone of
opening `θ` for `t = tan θ`.  Two sets are far apart when the norm of a site of one is at most a
multiple of `1 +` its distance to any site of the other, as cones and the complements of wider
cones are.  When every site of `B` is far from `A` or far from the complement of `S`, the sums of
`w(a, b) w(b, c)` over `a ∈ A`, `b ∈ B`, `c ∉ S` are bounded, for a weight of polynomial decay.

* `Quantum.Lattice.slopeCone`: the cone of given slope.
* `Quantum.Lattice.FarApart`: sets that are far apart.
* `Quantum.Lattice.exists_sum_weight_le`: the bound on the sums.
-/

open Finset

namespace Quantum.Lattice

/-- The sites `(x, y)` with `|y| ≤ t |x|`. -/
def slopeCone (t : ℝ) : Set (Fin 2 → ℤ) := {p | |(p 1 : ℝ)| ≤ t * |(p 0 : ℝ)|}

/-- Membership in a cone. -/
theorem mem_slopeCone {t : ℝ} {p : Fin 2 → ℤ} : p ∈ slopeCone t ↔ |(p 1 : ℝ)| ≤ t * |(p 0 : ℝ)| := Iff.rfl

/-- Cones grow with the slope. -/
theorem slopeCone_mono {t t' : ℝ} (h : t ≤ t') : slopeCone t ⊆ slopeCone t' := fun _ hp =>
  le_trans (mem_slopeCone.1 hp) (mul_le_mul_of_nonneg_right h (abs_nonneg _))

/-- The norm of a site of a set is at most a multiple of `1 +` its distance to the other set. -/
def FarApart (A B : Set (Fin 2 → ℤ)) : Prop :=
  ∃ K : ℝ, ∀ a ∈ A, ∀ b ∈ B, ‖a‖ ≤ K * (1 + dist a b)

namespace FarApart

variable {A A' B B' : Set (Fin 2 → ℤ)}

/-- Being far apart is symmetric. -/
theorem symm (h : FarApart A B) : FarApart B A := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K| + 1, fun b hb a ha => ?_⟩
  have h1 : ‖b‖ ≤ ‖a‖ + dist b a := by
    rw [dist_eq_norm]
    exact norm_le_norm_add_norm_sub' b a
  have h2 := (hK a ha b hb).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  rw [dist_comm] at h2
  nlinarith [abs_nonneg K, dist_nonneg (x := b) (y := a)]

/-- Subsets of sets that are far apart are far apart. -/
theorem mono (h : FarApart A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : FarApart A' B' :=
  let ⟨K, hK⟩ := h
  ⟨K, fun a ha b hb => hK a (hA ha) b (hB hb)⟩

/-- A union of two sets is far from what both are far from. -/
theorem union_left (h : FarApart A B) (h' : FarApart A' B) : FarApart (A ∪ A') B := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨K', hK'⟩ := h'
  refine ⟨max K K', fun a ha b hb => ?_⟩
  rcases ha with ha | ha
  · exact (hK a ha b hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hK' a ha b hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- A set is far from a union of two sets that it is far from. -/
theorem union_right (h : FarApart A B) (h' : FarApart A B') : FarApart A (B ∪ B') :=
  (h.symm.union_left h'.symm).symm

end FarApart

/-- The difference of a coordinate is at most the distance. -/
theorem abs_cast_sub_le_dist (a b : Fin 2 → ℤ) (i : Fin 2) :
    |(a i : ℝ) - b i| ≤ dist a b := by
  rw [← Int.dist_eq]
  exact dist_le_pi_dist a b i

/-- The norm of a site is at most what bounds its two coordinates. -/
theorem norm_le_of_abs_le {a : Fin 2 → ℤ} {M : ℝ} (hM : 0 ≤ M) (h0 : |(a 0 : ℝ)| ≤ M)
    (h1 : |(a 1 : ℝ)| ≤ M) : ‖a‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).2 fun i => by
    rw [Int.norm_eq_abs]
    fin_cases i <;> assumption

/-- A cone is far from the complement of a wider cone. -/
theorem farApart_slopeCone_compl {t t' : ℝ} (ht : 0 ≤ t) (h : t < t') :
    FarApart (slopeCone t) (slopeCone t')ᶜ := by
  refine FarApart.symm ⟨(t + 1) * (t' + 1) / (t' - t), fun b hb a ha => ?_⟩
  have hd : 0 < t' - t := by linarith
  set d := dist b a
  have hd0 : 0 ≤ d := dist_nonneg
  have h0 := abs_cast_sub_le_dist b a 0
  have h1 := abs_cast_sub_le_dist b a 1
  rw [mem_slopeCone] at ha
  simp only [Set.mem_compl_iff, mem_slopeCone, not_le] at hb
  have hax : |(a 0 : ℝ)| ≤ |(b 0 : ℝ)| + d := by
    linarith [abs_sub_abs_le_abs_sub (a 0 : ℝ) (b 0), abs_sub_comm (a 0 : ℝ) (b 0)]
  have hby : |(b 1 : ℝ)| ≤ t * |(b 0 : ℝ)| + (t + 1) * d := by
    nlinarith [abs_sub_abs_le_abs_sub (b 1 : ℝ) (a 1)]
  have hx : (t' - t) * |(b 0 : ℝ)| ≤ (t + 1) * d := by nlinarith
  refine norm_le_of_abs_le (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le)
    (by linarith)) ?_ ?_
  all_goals rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  · nlinarith [mul_nonneg (mul_nonneg (add_nonneg ht zero_le_one) hd0) (ht.trans h.le)]
  · nlinarith [mul_le_mul_of_nonneg_left hx ht, mul_le_mul_of_nonneg_right hby hd.le]

/-- The part of a cone on one side of the vertical axis is far from the other side. -/
theorem farApart_cone_halfPlane (t : ℝ) :
    FarApart (slopeCone t ∩ {p | p 0 < 0}) {p | 0 ≤ p 0} ∧
      FarApart (slopeCone t ∩ {p | 0 ≤ p 0}) {p | p 0 < 0} := by
  have key : ∀ a b : Fin 2 → ℤ, a ∈ slopeCone t → |(a 0 : ℝ)| ≤ |(a 0 : ℝ) - b 0| →
      ‖a‖ ≤ (|t| + 1) * (1 + dist a b) := fun a b ha h => by
    have hd := h.trans (abs_cast_sub_le_dist a b 0)
    have hy := (mem_slopeCone.1 ha).trans (mul_le_mul (le_abs_self t) hd (abs_nonneg _) (abs_nonneg _))
    refine norm_le_of_abs_le (by positivity) ?_ ?_ <;>
      nlinarith [abs_nonneg t, dist_nonneg (x := a) (y := b)]
  refine ⟨⟨_, fun a ha b hb => key a b ha.1 ?_⟩, ⟨_, fun a ha b hb => key a b ha.1 ?_⟩⟩
  · have hb' : (0 : ℝ) ≤ b 0 := by exact_mod_cast hb
    have ha' : (a 0 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt ha.2)
    rw [abs_of_nonpos ha', abs_of_nonpos (by linarith)]
    linarith
  · have hb' : (b 0 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hb)
    have ha' : (0 : ℝ) ≤ a 0 := by exact_mod_cast ha.2
    rw [abs_of_nonneg ha', abs_of_nonneg (by linarith)]
    linarith

/-- The part of the complement of a cone on one side of the horizontal axis is far from the other
side. -/
theorem farApart_compl_cone_halfPlane {t : ℝ} (ht : 0 < t) :
    FarApart ((slopeCone t)ᶜ ∩ {p | p 1 < 0}) {p | 0 ≤ p 1} ∧
      FarApart ((slopeCone t)ᶜ ∩ {p | 0 ≤ p 1}) {p | p 1 < 0} := by
  have key : ∀ a b : Fin 2 → ℤ, a ∈ (slopeCone t)ᶜ → |(a 1 : ℝ)| ≤ |(a 1 : ℝ) - b 1| →
      ‖a‖ ≤ (1 / t + 1) * (1 + dist a b) := fun a b ha h => by
    have hd := h.trans (abs_cast_sub_le_dist a b 1)
    simp only [Set.mem_compl_iff, mem_slopeCone, not_le] at ha
    have hx : |(a 0 : ℝ)| ≤ dist a b / t := by
      rw [le_div_iff₀ ht]
      linarith
    have : 0 ≤ dist a b / t := by positivity
    refine norm_le_of_abs_le (by positivity) ?_ ?_ <;>
    · have h1 : (1 / t + 1) * (1 + dist a b) = 1 / t + dist a b / t + 1 + dist a b := by ring
      have : (0 : ℝ) ≤ 1 / t := by positivity
      linarith [dist_nonneg (x := a) (y := b)]
  refine ⟨⟨_, fun a ha b hb => key a b ha.1 ?_⟩, ⟨_, fun a ha b hb => key a b ha.1 ?_⟩⟩
  · have hb' : (0 : ℝ) ≤ b 1 := by exact_mod_cast hb
    have ha' : (a 1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt ha.2)
    rw [abs_of_nonpos ha', abs_of_nonpos (by linarith)]
    linarith
  · have hb' : (b 1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt hb)
    have ha' : (0 : ℝ) ≤ a 1 := by exact_mod_cast ha.2
    rw [abs_of_nonneg ha', abs_of_nonneg (by linarith)]
    linarith

/-- Sums of `(1 + ‖z‖)⁻⁴` over finite sets of sites are bounded. -/
theorem exists_sum_inv_one_add_norm_pow_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset (Fin 2 → ℤ), ∑ z ∈ s, ((1 + ‖z‖) ^ 4)⁻¹ ≤ C := by
  have hsum : Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.2 (by norm_num : 1 < 2)) ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs (k : ℝ), one_div]
    gcongr
    linarith
  have h0 : ∀ k : ℤ, 0 ≤ ((1 + |(k : ℝ)|) ^ 2)⁻¹ := fun k => by positivity
  refine ⟨(∑' k : ℤ, ((1 + |(k : ℝ)|) ^ 2)⁻¹) ^ 2, sq_nonneg _, fun s => ?_⟩
  have hle : ∀ z : Fin 2 → ℤ, ((1 + ‖z‖) ^ 4)⁻¹ ≤
      ((1 + |(z 0 : ℝ)|) ^ 2)⁻¹ * ((1 + |(z 1 : ℝ)|) ^ 2)⁻¹ := fun z => by
    have h : ∀ i, |(z i : ℝ)| ≤ ‖z‖ := fun i => by
      rw [← Int.norm_eq_abs]
      exact norm_le_pi_norm z i
    rw [← mul_inv, show 4 = 2 + 2 from rfl, pow_add]
    gcongr <;> apply h
  refine (Finset.sum_le_sum fun z _ => hle z).trans ?_
  rw [← Finset.sum_image (f := fun q : ℤ × ℤ =>
    ((1 + |(q.1 : ℝ)|) ^ 2)⁻¹ * ((1 + |(q.2 : ℝ)|) ^ 2)⁻¹) (g := fun z : Fin 2 → ℤ => (z 0, z 1))
    (fun z _ z' _ h => funext fun i => by
      simp only [Prod.mk.injEq] at h
      fin_cases i <;> simp [h.1, h.2])]
  set T := s.image fun z : Fin 2 → ℤ => (z 0, z 1)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.image Prod.fst ×ˢ T.image Prod.snd)
    (fun q hq => mem_product.2 ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩)
    fun q _ _ => mul_nonneg (h0 _) (h0 _)).trans ?_
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, sq]
  exact mul_le_mul (hsum.sum_le_tsum _ fun k _ => h0 k) (hsum.sum_le_tsum _ fun k _ => h0 k)
    (Finset.sum_nonneg fun k _ => h0 k) (tsum_nonneg h0)

/-- A product of two weights decays in both distances and in what their sum bounds. -/
theorem inv_pow_mul_inv_pow_le {p : ℕ} (hp : 8 ≤ p) {x y u K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hK : 0 ≤ K) (h : 1 + u ≤ K * (1 + x + y)) :
    ((1 + x) ^ p)⁻¹ * ((1 + y) ^ p)⁻¹ ≤
      K ^ 4 * (((1 + u) ^ 4)⁻¹ * (((1 + x) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹)) := by
  have h8 : ∀ z : ℝ, 0 ≤ z → ((1 + z) ^ p)⁻¹ ≤ ((1 + z) ^ 4)⁻¹ * ((1 + z) ^ 4)⁻¹ := fun z hz => by
    rw [← mul_inv, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hp)
  have h4 : ((1 + x) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹ ≤ K ^ 4 * ((1 + u) ^ 4)⁻¹ := by
    have hxy : 1 + u ≤ K * ((1 + x) * (1 + y)) :=
      h.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx hy]) hK)
    rw [← mul_inv, ← mul_pow, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hxy 4
  refine (mul_le_mul (h8 x hx) (h8 y hy) (by positivity) (by positivity)).trans ?_
  calc ((1 + x) ^ 4)⁻¹ * ((1 + x) ^ 4)⁻¹ * (((1 + y) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹)
      = (((1 + x) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹) * (((1 + x) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹) := by ring
    _ ≤ K ^ 4 * ((1 + u) ^ 4)⁻¹ * (((1 + x) ^ 4)⁻¹ * ((1 + y) ^ 4)⁻¹) := by gcongr
    _ = _ := by ring

/-- **Crossing weights.** If every site of `B` is far from `A` or far from the complement of `S`,
the sums of `w(a, b) w(b, c)` over finitely many `(a, b, c)` with `a ∈ A`, `b ∈ B` and `c ∉ S` are
bounded, where `w(x, y) = (1 + dist x y)⁻ᵖ` with `p ≥ 8`. -/
theorem exists_sum_weight_le {p : ℕ} (hp : 8 ≤ p) {A B U V S : Set (Fin 2 → ℤ)}
    (hU : FarApart U A) (hV : FarApart V Sᶜ) (hB : B ⊆ U ∪ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (∀ x ∈ T, x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.2 ∉ S) →
      ∑ x ∈ T, ((1 + dist x.1 x.2.1) ^ p)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ p)⁻¹ ≤ C := by
  obtain ⟨K, hK⟩ := hU
  obtain ⟨K', hK'⟩ := hV
  obtain ⟨C, hC, hsum⟩ := exists_sum_inv_one_add_norm_pow_le
  set L := |K| + |K'| + 1
  refine ⟨L ^ 4 * C ^ 3, by positivity, fun T hT => ?_⟩
  let f : (Fin 2 → ℤ) → ℝ := fun z => ((1 + ‖z‖) ^ 4)⁻¹
  have hf : ∀ z, 0 ≤ f z := fun z => by positivity
  have hle : ∀ x ∈ T, ((1 + dist x.1 x.2.1) ^ p)⁻¹ * ((1 + dist x.2.1 x.2.2) ^ p)⁻¹ ≤
      L ^ 4 * (f x.2.1 * (f (x.1 - x.2.1) * f (x.2.1 - x.2.2))) := by
    intro x hx
    obtain ⟨ha, hb, hc⟩ := hT x hx
    simp only [f, ← dist_eq_norm]
    refine inv_pow_mul_inv_pow_le hp dist_nonneg dist_nonneg (norm_nonneg _) (by positivity) ?_
    have h1 : 0 ≤ dist x.1 x.2.1 := dist_nonneg
    have h2 : 0 ≤ dist x.2.1 x.2.2 := dist_nonneg
    have hexp : L * (1 + dist x.1 x.2.1 + dist x.2.1 x.2.2) =
        (|K| + |K'|) * (1 + dist x.1 x.2.1 + dist x.2.1 x.2.2) +
          (1 + dist x.1 x.2.1 + dist x.2.1 x.2.2) := by ring
    rw [hexp]
    rcases hB hb with hb | hb
    · have h := (hK _ hb _ ha).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      rw [dist_comm] at h
      nlinarith [abs_nonneg K, abs_nonneg K']
    · have h := (hK' _ hb _ hc).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (by positivity))
      nlinarith [abs_nonneg K, abs_nonneg K']
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let g : (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
    fun x => (x.2.1, x.1 - x.2.1, x.2.1 - x.2.2)
  have hg : Set.InjOn g T := fun x _ y _ h => by
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1] at h2 h3
    exact Prod.ext (sub_left_inj.1 h2) (Prod.ext h1 (sub_right_inj.1 h3))
  rw [← Finset.sum_image (f := fun y : _ × _ × _ => f y.1 * (f y.2.1 * f y.2.2)) (g := g) hg]
  set T' := T.image g
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T'.image Prod.fst ×ˢ ((T'.image fun y => y.2.1) ×ˢ (T'.image fun y => y.2.2)))
    (fun y hy => mem_product.2 ⟨mem_image_of_mem _ hy,
      mem_product.2 ⟨mem_image_of_mem (fun y => y.2.1) hy, mem_image_of_mem (fun y => y.2.2) hy⟩⟩)
    fun y _ _ => mul_nonneg (hf _) (mul_nonneg (hf _) (hf _))).trans ?_
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, show C ^ 3 = C * (C * C) by ring]
  exact mul_le_mul (hsum _) (mul_le_mul (hsum _) (hsum _) (sum_nonneg fun z _ => hf z) hC)
    (mul_nonneg (sum_nonneg fun z _ => hf z) (sum_nonneg fun z _ => hf z)) hC

end Quantum.Lattice
