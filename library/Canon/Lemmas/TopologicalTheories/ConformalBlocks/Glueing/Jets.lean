/-
Functions with prescribed Laurent jets at two of the points of a compact Riemann surface.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries

/-!
# Jets at two points

On a compact Riemann surface, connected or not, let `a` and `b` be two of the marked points and let
the component of each hold a further one.  Then the functions with poles at the marked points have
any finite Laurent jets at `a` and at `b`.

## Main results

* `FarTopology.ConformalBlocks.exists_expansions_order_vanishing_finset`: any order at `a`, high
  at finitely many other points.
* `FarTopology.ConformalBlocks.exists_expansions_jet_finset`: any jet at `a`, high at finitely
  many other points.
* `FarTopology.ConformalBlocks.exists_expansions_jets`: any jets at the two points.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open CFT CFT.Propagation StableMappingClass.Moduli

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {κ : Type*} (P : InsertionData X κ) {a b x : κ}

/-- A function with poles at the marked points has any order at `a` and is as small as desired at
finitely many others, when the component of `a` holds one further marked point. -/
theorem exists_expansions_order_vanishing_finset {B : Finset κ} (haB : a ∉ B) (hxa : x ≠ a)
    (hxB : x ∉ B) (hconn : P.point x ∈ connectedComponent (P.point a)) (n M : ℤ) :
    ∃ c ∈ P.expansions, VanishesBelow n (c a) ∧ (c a).coeff n ≠ 0 ∧
      ∀ b ∈ B, VanishesBelow M (c b) := by
  classical
  set d : ℤ := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1
  set D : X →₀ ℤ := Finsupp.single (P.point a) (-n) + ∑ b ∈ B, Finsupp.single (P.point b) (-M) +
    Finsupp.single (P.point x) (d + |n| + B.card * |M|) with hDdef
  have hne : ∀ {i j : κ}, i ≠ j → P.point i ≠ P.point j := fun h => P.point_injective.ne h
  have hD : ∀ y, D y = (if y = P.point a then -n else 0) +
      (∑ b ∈ B, if y = P.point b then -M else 0) +
      if y = P.point x then d + |n| + B.card * |M| else 0 := fun y => by
    simp only [hDdef, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]
  have hDa : D (P.point a) = -n := by
    rw [hD, if_pos rfl, if_neg (hne hxa.symm), Finset.sum_eq_zero fun b hb =>
      if_neg (hne fun (h : a = b) => haB (h ▸ hb))]
    simp
  have hDb : ∀ b ∈ B, D (P.point b) = -M := fun b hb => by
    rw [hD, if_neg (hne fun (h : b = a) => haB (h ▸ hb)),
      if_neg (hne fun (h : b = x) => hxB (h ▸ hb)), Finset.sum_eq_single b
        (fun b' _ hb' => if_neg (hne hb'.symm)) (fun h => absurd hb h)]
    simp
  have hdeg : d ≤ componentDegree (P.point a) D := by
    simp only [hDdef, componentDegree, map_add, map_sum, Finsupp.linearCombination_single,
      indicator_of_mem mem_connectedComponent, indicator_of_mem hconn, smul_eq_mul,
      Pi.one_apply, mul_one]
    have hle : -((B.card : ℤ) * |M|) ≤
        ∑ b ∈ B, -M * (connectedComponent (P.point a)).indicator 1 (P.point b) := by
      rw [show -((B.card : ℤ) * |M|) = ∑ _b ∈ B, -|M| by simp [mul_comm]]
      refine Finset.sum_le_sum fun b _ => ?_
      rcases em (P.point b ∈ connectedComponent (P.point a)) with h | h
      · rw [indicator_of_mem h, Pi.one_apply, mul_one]
        exact neg_le_neg (le_abs_self M)
      · rw [indicator_of_notMem h, mul_zero]
        exact neg_nonpos.2 (abs_nonneg M)
    linarith [le_abs_self n]
  obtain ⟨f, hf, hfD, hfa⟩ := hasSharpSeries (X := X) (P.point a) D hdeg
  obtain ⟨u, huo, hum, hud, -⟩ := exists_holomorphic_representative hf
  choose c hc using fun j => P.exists_expansion hum j
  have hbelow : ∀ (j : κ) (k : ℤ), D (P.point j) = -k → VanishesBelow k (c j) :=
    fun j k hk i hi => by
      by_contra hne
      have hcj : c j ≠ 0 := fun h => hne (by rw [h, HahnSeries.coeff_zero])
      have h1 : ((k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (u ∘ (P.coord j).symm) 0 := by
        rw [← P.order_point, huo]
        refine le_trans ?_ (hfD _)
        rw [hk, neg_neg]
      rw [(hc j).meromorphicOrderAt_eq hcj, WithTop.coe_le_coe] at h1
      exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi h1))
  refine ⟨c, ⟨u, fun p hp => hud p (le_trans ?_ (hfD p)), hc⟩, hbelow a n hDa, ?_,
    fun b hb => hbelow b M (hDb b hb)⟩
  · rw [hD, if_neg fun (h : p = P.point a) => hp ⟨a, h.symm⟩,
      Finset.sum_eq_zero fun b _ => if_neg fun (h : p = P.point b) => hp ⟨b, h.symm⟩,
      if_neg fun (h : p = P.point x) => hp ⟨x, h.symm⟩]
    simp
  have hord : meromorphicOrderAt (u ∘ (P.coord a).symm) 0 = (n : WithTop ℤ) := by
    rw [← P.order_point, huo, hfa, hDa, neg_neg]
  have hne0 : c a ≠ 0 := fun h0 => by
    have h1 := hc a
    rw [h0] at h1
    rw [h1.meromorphicOrderAt_eq_top] at hord
    exact WithTop.top_ne_coe hord
  rw [(hc a).meromorphicOrderAt_eq hne0, WithTop.coe_inj] at hord
  subst hord
  exact HahnSeries.coeff_order_eq_zero.not.2 hne0

/-- Any finite jet at `a` occurs with any vanishing at finitely many other points. -/
theorem exists_expansions_jet_finset {B : Finset κ} (haB : a ∉ B) (hxa : x ≠ a) (hxB : x ∉ B)
    (hconn : P.point x ∈ connectedComponent (P.point a)) (f : LaurentSeries ℂ) (N M : ℤ) :
    ∃ c ∈ P.expansions, VanishesBelow N (c a - f) ∧ ∀ b ∈ B, VanishesBelow M (c b) := by
  suffices h : ∀ (d : ℕ) (f : LaurentSeries ℂ) (n : ℤ), n + d = N → VanishesBelow n f →
      ∃ c ∈ P.expansions, VanishesBelow N (c a - f) ∧ ∀ b ∈ B, VanishesBelow M (c b) by
    rcases eq_or_ne f 0 with rfl | hf
    · exact ⟨0, zero_mem _, by simpa using VanishesBelow.zero N,
        fun b _ => by simpa using VanishesBelow.zero M⟩
    · refine h (N - min f.order N).toNat f (min f.order N) (by omega) fun k hk => ?_
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hk (min_le_left _ _))
  intro d
  induction d with
  | zero =>
    intro f n hn hf
    refine ⟨0, zero_mem _, fun k hk => ?_, fun b _ => by simpa using VanishesBelow.zero M⟩
    rw [Pi.zero_apply, HahnSeries.coeff_sub, hf k (by omega), HahnSeries.coeff_zero, sub_zero]
  | succ d ih =>
    intro f n hn hf
    obtain ⟨c, hc, hcn, hcne, hcb⟩ :=
      exists_expansions_order_vanishing_finset P haB hxa hxB hconn n M
    set r := f.coeff n / (c a).coeff n with hr
    obtain ⟨e, he, hev, heb⟩ := ih (f - r • c a) (n + 1) (by omega) fun k hk => by
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases (show k < n ∨ k = n by omega) with hk' | rfl
      · rw [hf k hk', hcn k hk', mul_zero, sub_zero]
      · rw [hr, div_mul_cancel₀ _ hcne, sub_self]
    refine ⟨e + r • c, add_mem he (Submodule.smul_mem _ r hc), fun k hk => ?_,
      fun b hb k hk => ?_⟩
    · rw [show (e + r • c) a - f = e a - (f - r • c a) by
        simp only [Pi.add_apply, Pi.smul_apply]; abel]
      exact hev k hk
    · rw [Pi.add_apply, Pi.smul_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, heb b hb k hk,
        hcb b hb k hk, smul_zero, add_zero]

/-- Any finite jet at `a` occurs with any vanishing at `b`. -/
theorem exists_expansions_jet (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hconn : P.point x ∈ connectedComponent (P.point a)) (f : LaurentSeries ℂ) (N M : ℤ) :
    ∃ c ∈ P.expansions, VanishesBelow N (c a - f) ∧ VanishesBelow M (c b) := by
  obtain ⟨c, hc, hN, hM⟩ := exists_expansions_jet_finset P (B := {b}) (by simpa using hab) hxa
    (by simpa using hxb) hconn f N M
  exact ⟨c, hc, hN, hM b (Finset.mem_singleton_self b)⟩

/-- **Jets at two points.**  When the component of each of the points `a`, `b` holds a further
marked point, functions with poles at the marked points have any finite jets at `a` and `b`. -/
theorem exists_expansions_jets (hab : a ≠ b)
    (ha : ∃ y, y ≠ a ∧ y ≠ b ∧ P.point y ∈ connectedComponent (P.point a))
    (hb : ∃ y, y ≠ a ∧ y ≠ b ∧ P.point y ∈ connectedComponent (P.point b))
    (f h : LaurentSeries ℂ) (N : ℤ) :
    ∃ c ∈ P.expansions, VanishesBelow N (c a - f) ∧ VanishesBelow N (c b - h) := by
  obtain ⟨y, hya, hyb, hy⟩ := ha
  obtain ⟨z, hza, hzb, hz⟩ := hb
  obtain ⟨c, hc, hca, hcb⟩ := exists_expansions_jet P hab hya hyb hy f N N
  obtain ⟨e, he, heb, hea⟩ := exists_expansions_jet P hab.symm hzb hza hz h N N
  refine ⟨c + e, add_mem hc he, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Pi.add_apply, add_sub_right_comm, HahnSeries.coeff_add, hca k hk, hea k hk, add_zero]
  · rw [Pi.add_apply, add_sub_assoc, HahnSeries.coeff_add, hcb k hk, heb k hk, add_zero]

end FarTopology.ConformalBlocks
