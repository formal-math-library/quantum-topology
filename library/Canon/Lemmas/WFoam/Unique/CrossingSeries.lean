import Canon.Lemmas.WFoam.Structure.Primitive
import Canon.Lemmas.RingTheory.GradedCompletionExpDiff
import Canon.Lemmas.WFoam.Eval.CrossingEquations
import Canon.Lemmas.WFoam.Translate.Cap
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lemmas.WFoam.Unique.TreeEquation

/-!
# The series of the crossing is the exponential of the arrow

A group-like series `X` on two strands that begins with the arrow from the over to the under
strand, is absorbed by the series of a cap on the under strand up to what this cap kills, and
satisfies the Yang–Baxter equation is the exponential of the arrow. In the lowest degree in which
its logarithm differs from the arrow, the cap leaves only trees with their heads on the under
strand, and the Yang–Baxter equation kills these.

* `WFoamB.ArrowAlgebra.eq_crossingSeries`.
-/

open GradedCompletion (component degreeGE)
open FreeAlgebra (gradedPart)

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {x y : GradedCompletion 𝒜} {d : ℕ}

/-- The two lowest terms of a product with a series that begins in degree `d`. -/
theorem component_succ_mul_of_mem_degreeGE_left (hx : x ∈ degreeGE 𝒜 d) :
    component 𝒜 (d + 1) (x * y) =
      component 𝒜 (d + 1) x * component 𝒜 0 y + component 𝒜 d x * component 𝒜 1 y := by
  rw [component_mul, ← Finset.sum_pair (f := fun p : ℕ × ℕ => component 𝒜 p.1 x *
    component 𝒜 p.2 y) (show (d + 1, 0) ≠ (d, 1) by simp)]
  refine (Finset.sum_subset ?_ ?_).symm
  · simp [Finset.insert_subset_iff]
  · rintro ⟨i, j⟩ hij hne
    have : i < d := by
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne
      omega
    rw [mem_degreeGE.1 hx i this, zero_mul]

/-- The two lowest terms of a product with a series that begins in degree `d`. -/
theorem component_succ_mul_of_mem_degreeGE_right (hy : y ∈ degreeGE 𝒜 d) :
    component 𝒜 (d + 1) (x * y) =
      component 𝒜 0 x * component 𝒜 (d + 1) y + component 𝒜 1 x * component 𝒜 d y := by
  rw [component_mul, ← Finset.sum_pair (f := fun p : ℕ × ℕ => component 𝒜 p.1 x *
    component 𝒜 p.2 y) (show (0, d + 1) ≠ (1, d) by simp)]
  refine (Finset.sum_subset ?_ ?_).symm
  · simp [Finset.insert_subset_iff, add_comm 1 d]
  · rintro ⟨i, j⟩ hij hne
    have : j < d := by
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne
      omega
    rw [mem_degreeGE.1 hy j this, mul_zero]

/-- The linear part, two degrees deep, of the change of a product of three series. -/
theorem component_succ_triple_sub {A' B' C' A₀ B₀ C₀ : GradedCompletion 𝒜}
    (hA : A' - A₀ ∈ degreeGE 𝒜 d) (hB : B' - B₀ ∈ degreeGE 𝒜 d) (hC : C' - C₀ ∈ degreeGE 𝒜 d)
    (a0 : component 𝒜 0 A₀ = 1) (b0 : component 𝒜 0 B₀ = 1) (b0' : component 𝒜 0 B' = 1)
    (c0' : component 𝒜 0 C' = 1) :
    component 𝒜 (d + 1) (A' * B' * C' - A₀ * B₀ * C₀) =
      component 𝒜 (d + 1) (A' - A₀) + component 𝒜 (d + 1) (B' - B₀) +
          component 𝒜 (d + 1) (C' - C₀) +
        component 𝒜 d (A' - A₀) * (component 𝒜 1 B' + component 𝒜 1 C') +
        component 𝒜 d (B' - B₀) * component 𝒜 1 C' +
        component 𝒜 1 A₀ * component 𝒜 d (B' - B₀) +
        (component 𝒜 1 A₀ + component 𝒜 1 B₀) * component 𝒜 d (C' - C₀) := by
  have e : A' * B' * C' - A₀ * B₀ * C₀ =
      (A' - A₀) * (B' * C') + A₀ * ((B' - B₀) * C') + A₀ * B₀ * (C' - C₀) := by
    simp only [sub_mul, mul_sub, mul_assoc]; abel
  have h1 : ∀ u v : GradedCompletion 𝒜, component 𝒜 0 u = 1 → component 𝒜 0 v = 1 →
      component 𝒜 1 (u * v) = component 𝒜 1 u + component 𝒜 1 v := fun u v hu hv => by
    rw [component_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide), hu, hv, one_mul, mul_one, add_comm]
  have hBC : (B' - B₀) * C' ∈ degreeGE 𝒜 d := by
    simpa using mul_mem_degreeGE hB (show C' ∈ degreeGE 𝒜 0 by
      rw [degreeGE_zero]; exact Submodule.mem_top)
  rw [e, map_add, map_add, component_succ_mul_of_mem_degreeGE_left hA,
    component_succ_mul_of_mem_degreeGE_right hBC,
    component_succ_mul_of_mem_degreeGE_right hC,
    component_succ_mul_of_mem_degreeGE_left hB, component_mul_of_mem_degreeGE_left hB _,
    component_zero_mul, component_zero_mul, a0, b0, b0', c0', h1 _ _ b0' c0', h1 _ _ a0 b0]
  simp only [one_mul, mul_one]
  abel

end GradedCompletion

namespace WFoamB

namespace StrandWords

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- Wheels of a degree with vanishing sums of the coefficients over the rotations of every word
vanish. -/
theorem wheelMap_eq_zero_of_sum_rotate {d : ℕ} {q : FreeAlgebra K (Fin n)}
    (hq : q ∈ gradedPart K (Fin n) d)
    (h : 2 ≤ d → ∀ w : Fin d → Fin n, ∑ r ∈ Finset.range d,
      (FreeAlgebra.basisFreeMonoid K (Fin n)).repr q
        (FreeMonoid.ofList ((List.ofFn w).rotate r)) = 0) : wheelMap K q = 0 := by
  set f : KV.Ass K (Fin n) := FreeAlgebra.lift K KV.Ass.gen q
  have hf : component (gradedPart K (Fin n)) d f = q := by
    rw [KV.Ass.component_lift_gen_of_mem hq, if_pos rfl]
  have e := ArrowAlgebra.component_wheelSum_mk_eq_zero f d fun hd w => by
    refine (Finset.sum_congr rfl fun r _ => ?_).trans (h hd w)
    rw [KV.Ass.coeff_eq_repr_component, List.length_rotate, List.length_ofFn, hf]
  rwa [component_wheelSum, hf] at e

end StrandWords

namespace ArrowAlgebra

open StrandWords WeightSystem

attribute [local instance] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

/-- The combinations of diagrams with a head at the top of the under strand. -/
noncomputable def underKilled : Submodule K (ArrowAlgebra K 2) :=
  Submodule.span K {x | ∃ (D : StrandDiagram 2) (u : List (ℕ ⊕ ℕ)) (a : ℕ),
    D.1 1 = u ++ [Sum.inr a] ∧ x = of K D}

variable {K}

theorem underKilled_le_capKilled [CharZero K] : underKilled K ≤ capKilled K 2 :=
  Submodule.span_mono fun _ ⟨D, u, a, h, e⟩ => ⟨D, 1, u, a, h, e⟩

/-- An arrow on top ends with its head. -/
theorem mul_arrow_mem_underKilled (y : ArrowAlgebra K 2) :
    y * of K (StrandDiagram.arrow 0 1) ∈ underKilled K := by
  induction y using induction_of with
  | h0 => rw [zero_mul]; exact zero_mem _
  | hadd p q hp hq => rw [add_mul]; exact add_mem hp hq
  | hof c E =>
    rw [smul_mul_assoc, ← of_mul]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, E.1 1, E.degree, ?_, rfl⟩)
    change (StrandDiagram.stack E _).1 1 = _
    rw [StrandDiagram.stack_val, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).1 =
      ![[Sum.inl 0], [Sum.inr 0]] by decide]
    simp

/-- A strand passing over commutes with a diagram on the under strand. -/
theorem commute_arrow_placeHom_under (x : ArrowAlgebra K 1) :
    Commute (of K (StrandDiagram.arrow (0 : Fin 2) 1))
      (placeHom K ![(1 : Fin 2)] (by decide) x) := by
  simpa using commute_sum_arrow_placeHom K ![(1 : Fin 2)] (by decide) (q := 0) (by decide) x

/-- What the cap kills has no trees on the over strand. -/
theorem eq_zero_of_sum_treeMap_mem_underKilled {p : Fin 2 → FreeAlgebra K (Fin 2)}
    (hp : ∀ j, (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (p j) 1 = 0)
    (h : ∑ j, treeMap K j (p j) ∈ underKilled K) : p 0 = 0 := by
  classical
  refine eq_zero_of_lift_cycleMatrix_eq_zero fun d c => ?_
  let bg := Matrix.stdBasis K (Fin (d + 1)) (Fin (d + 1))
  have hρ : ∀ x y : Matrix (Fin (d + 1)) (Fin (d + 1)) K,
      (LinearMap.id : Matrix (Fin (d + 1)) (Fin (d + 1)) K →ₗ[K] _) ⁅x, y⁆ = x * y - y * x :=
    fun x y => LieRing.of_associative_ring_bracket x y
  set L := weight (isRep_polynomial bg hρ trace_ad_matrix (some (0 : Fin 2))) with hL
  have hk : ∀ z ∈ underKilled K, L z 1 = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
    | mem z hz =>
      obtain ⟨D, u, a, hD, rfl⟩ := hz
      exact weight_of_apply_one_eq_zero_of_ne bg hρ trace_ad_matrix (some 0) (by simp) hD
  have e := hk _ h
  rw [hL, map_sum, LinearMap.sum_apply] at e
  simp only [weight_treeMap_apply_one bg hρ trace_ad_matrix _ _ (hp _), Option.some.injEq,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  have e' := map_lift_genericMatrix bg LinearMap.id (cycleMatrix K c) (p 0)
  rw [e, map_zero] at e'
  exact e'.symm

variable [CharZero K]

/-- A series absorbed by the cap whose terms below degree `d` are those of the exponential of
the arrow differs from it in degree `d` by what the cap kills. -/
theorem component_sub_mem_underKilled {X : Series K 2} {C : Series K 1} {c : K} {d : ℕ}
    (hC : component (degreePart K 1) 0 C = c • 1) (hc : c ≠ 0)
    (hCP : component (degreePart K 2) d (X * placeSeries K ![(1 : Fin 2)] (by decide) C -
      placeSeries K ![(1 : Fin 2)] (by decide) C) ∈ underKilled K)
    (hX : X - crossingSeries K true ∈ degreeGE (degreePart K 2) d) :
    component (degreePart K 2) d (X - crossingSeries K true) ∈ underKilled K := by
  set P := placeSeries K ![(1 : Fin 2)] (by decide) C with hP
  have h2 : component (degreePart K 2) d ((crossingSeries K true - 1) * P) ∈ underKilled K := by
    rw [GradedCompletion.component_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [map_sub, component_crossingSeries, GradedCompletion.component_one]
    rcases hr : r.1 with _ | i
    · simp [show of K (1 : StrandDiagram 2) = 1 from map_one (ArrowAlgebra.mk K 2)]
    rw [if_neg (Nat.succ_ne_zero i), sub_zero, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    have hp : ∀ j, of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ j) =
        of K (StrandDiagram.arrow 0 1) ^ j := fun j => by
      induction j with
      | zero => rw [pow_zero, pow_zero]; exact map_one (ArrowAlgebra.mk K 2)
      | succ j ih => rw [pow_succ, pow_succ, of_mul, ih]
    rw [hp, hP, component_placeSeries, ((commute_arrow_placeHom_under _).pow_left _).eq, pow_succ,
      ← mul_assoc]
    exact mul_arrow_mem_underKilled _
  have e : component (degreePart K 2) d (X * P - P) =
      c • component (degreePart K 2) d (X - crossingSeries K true) +
        component (degreePart K 2) d ((crossingSeries K true - 1) * P) := by
    rw [show X * P - P = (X - crossingSeries K true) * P + (crossingSeries K true - 1) * P by
      simp only [sub_mul, one_mul]; abel,
      map_add, GradedCompletion.component_mul_of_mem_degreeGE_left hX _, hP,
      component_placeSeries, hC, map_smul, map_one, mul_smul_comm, mul_one]
  rw [e] at hCP
  exact (Submodule.smul_mem_iff _ hc).1 ((Submodule.add_mem_iff_left _ h2).1 hCP)

/-- **The series of the crossing**: a group-like series that begins with the arrow, is absorbed
by the cap on the under strand and satisfies the Yang–Baxter equation is `e^a`. -/
theorem eq_crossingSeries {X : Series K 2} {C : Series K 1} {c : K} (hg : IsGroupLike X)
    (h0 : component (degreePart K 2) 0 X = 1)
    (h1 : component (degreePart K 2) 1 X = of K (StrandDiagram.arrow 0 1))
    (hC : component (degreePart K 1) 0 C = c • 1) (hc : c ≠ 0)
    (hCP : ∀ d, component (degreePart K 2) d (X * placeSeries K ![(1 : Fin 2)] (by decide) C -
      placeSeries K ![(1 : Fin 2)] (by decide) C) ∈ underKilled K)
    (hR3 : placeSeries K ![(0 : Fin 3), 1] (by decide) X *
          placeSeries K ![(0 : Fin 3), 2] (by decide) X *
        placeSeries K ![(1 : Fin 3), 2] (by decide) X =
      placeSeries K ![(1 : Fin 3), 2] (by decide) X *
          placeSeries K ![(0 : Fin 3), 2] (by decide) X *
        placeSeries K ![(0 : Fin 3), 1] (by decide) X) :
    X = crossingSeries K true := by
  set ℓ := GradedCompletion.log X with hℓ
  have hXℓ : X = GradedCompletion.exp ℓ := (GradedCompletion.exp_log h0).symm
  have hconn : ∀ d, component (degreePart K 2) d ℓ ∈ connected K ∅ 0 d :=
    component_log_mem_connected hg h0
  have hℓ1 : ℓ ∈ degreeGE (degreePart K 2) 1 := GradedCompletion.mem_degreeGE.2 fun e he => by
    obtain rfl : e = 0 := by omega
    have := hconn 0
    rwa [connected_zero, Submodule.mem_bot] at this
  have ha : ∀ d, component (degreePart K 2) d (arrowSeries K) =
      if d = 1 then of K (StrandDiagram.arrow 0 1) else 0 := fun d => by
    rw [arrowSeries, GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · simp [homogeneous, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).degree = 1 by decide]
    · rfl
  have ha1 : arrowSeries K ∈ degreeGE (degreePart K 2) 1 :=
    GradedCompletion.mem_degreeGE.2 fun e he => by rw [ha, if_neg (by omega)]
  rw [hXℓ, crossingSeries, if_pos rfl]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have hGE : ℓ - arrowSeries K ∈ degreeGE (degreePart K 2) d :=
    GradedCompletion.mem_degreeGE.2 fun e he => by rw [map_sub, ih e he, sub_self]
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [ha]
    rcases d with _ | _ | d
    · rw [if_neg (by decide)]
      exact GradedCompletion.mem_degreeGE.1 hℓ1 0 one_pos
    · rw [if_pos rfl, ← h1, hXℓ, GradedCompletion.component_one_exp]
    · omega
  set t := component (degreePart K 2) d ℓ with ht
  rw [ha, if_neg (by omega)]
  have hΔ : X - crossingSeries K true ∈ degreeGE (degreePart K 2) d := by
    rw [hXℓ, crossingSeries, if_pos rfl]
    exact GradedCompletion.exp_sub_exp_mem_degreeGE hℓ1 ha1 hGE
  have hΔd : component (degreePart K 2) d (X - crossingSeries K true) = t := by
    rw [map_sub, hXℓ, crossingSeries, if_pos rfl,
      GradedCompletion.component_exp_sub_component_exp hℓ1 ha1 hGE, ha, if_neg (by omega),
      sub_zero]
  have hk : t ∈ underKilled K := hΔd ▸ component_sub_mem_underKilled hC hc (hCP d) hΔ
  obtain ⟨p, q, hp, hq, e⟩ := exists_treeMap_add_wheelMap (hconn d)
  have hp0 : ∀ j, (FreeAlgebra.basisFreeMonoid K (Fin 2)).repr (p j) 1 = 0 := fun j =>
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart (hp j).2 (by simp; omega)
  have hw : wheelMap K q = 0 := wheelMap_eq_zero_of_sum_rotate hq fun h2 w =>
    sum_rotate_eq_zero_of_wheelMap_killed h2 hq (fun L hL => by
      have hle : capKilled K 2 ≤ LinearMap.ker L := Submodule.span_le.2 (by
        rintro _ ⟨D, j, u, a, hD, rfl⟩
        exact hL D j u a hD)
      have hs : ∑ j, treeMap K j (p j) ∈ capKilled K 2 :=
        Submodule.sum_mem _ fun j _ => treeMap_mem_capKilled j (hp0 j)
      have := hle (Submodule.sub_mem _ (underKilled_le_capKilled hk) hs)
      rwa [ht, e, add_sub_cancel_left] at this) w
  rw [hw, add_zero, ← ht] at e
  have hpz : p 0 = 0 := eq_zero_of_sum_treeMap_mem_underKilled hp0 (e ▸ hk)
  rw [Fin.sum_univ_two, hpz, map_zero, zero_add] at e
  suffices hp1 : p 1 = 0 by rw [e, hp1, map_zero]
  refine eq_zero_of_linearised_yangBaxter hd (hp 1).1 (hp 1).2 ?_
  intro t' a P
  set E := crossingSeries K true with hE
  have hE0 : component (degreePart K 2) 0 E = 1 := GradedCompletion.component_zero_exp _
  have hE1 : component (degreePart K 2) 1 E = a := by
    rw [hE, crossingSeries, if_pos rfl, GradedCompletion.component_one_exp, ha, if_pos rfl]
  have hsub : ∀ (f : Fin 2 → Fin 3) (hf : Function.Injective f),
      placeSeries K f hf X - placeSeries K f hf E ∈ degreeGE (degreePart K 3) d ∧
      component (degreePart K 3) d (placeSeries K f hf X - placeSeries K f hf E) = P f hf t' ∧
      component (degreePart K 3) 0 (placeSeries K f hf X) = 1 ∧
      component (degreePart K 3) 0 (placeSeries K f hf E) = 1 ∧
      component (degreePart K 3) 1 (placeSeries K f hf X) = P f hf a ∧
      component (degreePart K 3) 1 (placeSeries K f hf E) = P f hf a := fun f hf => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine GradedCompletion.mem_degreeGE.2 fun i hi => ?_
      rw [map_sub, component_placeSeries, component_placeSeries, ← map_sub, ← map_sub,
        GradedCompletion.mem_degreeGE.1 hΔ i hi, map_zero]
    · rw [map_sub, component_placeSeries, component_placeSeries, ← map_sub, ← map_sub, hΔd, e]
    · rw [component_placeSeries, h0, map_one]
    · rw [component_placeSeries, hE0, map_one]
    · rw [component_placeSeries, h1]
    · rw [component_placeSeries, hE1]
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := hsub ![0, 1] (by decide)
  obtain ⟨B1, B2, B3, B4, B5, B6⟩ := hsub ![0, 2] (by decide)
  obtain ⟨C1, C2, C3, C4, C5, C6⟩ := hsub ![1, 2] (by decide)
  have l := GradedCompletion.component_succ_triple_sub A1 B1 C1 A4 B4 B3 C3
  have r := GradedCompletion.component_succ_triple_sub C1 B1 A1 C4 B4 B3 A3
  rw [hR3] at l
  rw [yangBaxter_crossing] at l
  rw [r, A2, B2, C2, A5, A6, B5, B6, C5, C6] at l
  simp only [Ring.lie_def]
  rw [← sub_eq_zero] at l
  simp only [mul_add, add_mul] at l
  linear_combination (norm := abel) -l

end ArrowAlgebra

end WFoamB
