/-
Connected pieces of some surfaces in the solid torus and of their boundaries.
-/
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pieces of surfaces in the solid torus

The solid torus is `D² × S¹`, that is `Metric.closedBall (0 : ℂ) 1 × Circle`, with boundary torus
`{(z, w) | ‖z‖ = 1}`.  This file records how some surfaces meet the boundary torus:

* the circles `{c} × S¹` are closed and connected;
* a meridian disc `D² × {w}` meets the boundary torus in a connected set, a meridian circle;
* the annulus `{re z = 0}` meets it in the two circles `{i} × S¹` and `{-i} × S¹`, so that this
  intersection has two connected components;
* the Möbius band `{(r u, u²)}` meets it in the single circle `{(v, v²)}`.
-/

open Set

namespace SolidTorusPieces

/-- A complex number of norm at most `1` lies in the closed unit disc. -/
theorem mem_closedBall_of_norm_le {c : ℂ} (hc : ‖c‖ ≤ 1) : c ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa using hc

/-- The circle `{c} × S¹` over a point `c` of the disc is connected. -/
theorem isConnected_fibre {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsConnected {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = c} := by
  have h : {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = c} =
      range fun u : Circle =>
        ((⟨c, mem_closedBall_of_norm_le hc⟩ : Metric.closedBall (0 : ℂ) 1), u) := by
    ext ⟨z, u⟩
    constructor
    · intro hz
      exact ⟨u, Prod.ext (Subtype.ext hz.symm) rfl⟩
    · rintro ⟨v, hv⟩
      have := congrArg (fun q : Metric.closedBall (0 : ℂ) 1 × Circle => (q.1 : ℂ)) hv
      exact this.symm
  rw [h]
  exact isConnected_range (by fun_prop)

/-- The circle `{c} × S¹` over a point `c` of the disc is closed in the solid torus. -/
theorem isClosed_fibre (c : ℂ) :
    IsClosed {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ) = c} :=
  isClosed_eq (by fun_prop) continuous_const

/-- The annulus `{re z = 0}` meets the boundary torus in the two circles `{i} × S¹` and
`{-i} × S¹`. -/
theorem annulus_inter_torus :
    {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ).re = 0} ∩ {p | ‖(p.1 : ℂ)‖ = 1} =
      {p | (p.1 : ℂ) = Complex.I} ∪ {p | (p.1 : ℂ) = -Complex.I} := by
  ext ⟨z, u⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hre, hn⟩
    have hz : (z : ℂ) = ((z : ℂ).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hn with h | h
    · left; rw [hz, h]; simp
    · right; rw [hz, h]; simp
  · rintro (h | h) <;> simp [h]

/-- The part of the annulus `{re z = 0}` on the boundary torus has two connected components. -/
theorem card_connectedComponents_annulus_inter_torus :
    Nat.card (ConnectedComponents ↥({p : Metric.closedBall (0 : ℂ) 1 × Circle |
      (p.1 : ℂ).re = 0} ∩ {p | ‖(p.1 : ℂ)‖ = 1})) = 2 := by
  have hC : ∀ b : Bool, IsConnected {p : Metric.closedBall (0 : ℂ) 1 × Circle |
      (p.1 : ℂ) = if b then Complex.I else -Complex.I} := fun b =>
    isConnected_fibre (by cases b <;> simp)
  have hd : Pairwise (Function.onFun Disjoint fun b : Bool =>
      {p : Metric.closedBall (0 : ℂ) 1 × Circle |
        (p.1 : ℂ) = if b then Complex.I else -Complex.I}) := by
    intro a b hab
    refine disjoint_left.2 fun p hpa hpb => ?_
    have hpa' : (p.1 : ℂ) = if a then Complex.I else -Complex.I := hpa
    have hpb' : (p.1 : ℂ) = if b then Complex.I else -Complex.I := hpb
    rw [hpa'] at hpb'
    have hI : Complex.I ≠ -Complex.I := fun h => by
      have := congrArg Complex.im h
      norm_num at this
    cases a <;> cases b
    · exact hab rfl
    · exact hI (by simpa using hpb'.symm)
    · exact hI (by simpa using hpb')
    · exact hab rfl
  have hU : {p : Metric.closedBall (0 : ℂ) 1 × Circle | (p.1 : ℂ).re = 0} ∩
      {p | ‖(p.1 : ℂ)‖ = 1} = ⋃ b : Bool, {p : Metric.closedBall (0 : ℂ) 1 × Circle |
        (p.1 : ℂ) = if b then Complex.I else -Complex.I} := by
    rw [annulus_inter_torus]
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, Bool.exists_bool]
    simp [or_comm]
  rw [hU, FinitePieces.card_connectedComponents hC (fun b => isClosed_fibre _) hd]
  simp

/-- The meridian circle `S¹ × {w}` on the boundary torus is connected. -/
theorem isConnected_meridian (w : Circle) :
    IsConnected ({p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = w} ∩ {p | ‖(p.1 : ℂ)‖ = 1}) := by
  have h : {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = w} ∩ {p | ‖(p.1 : ℂ)‖ = 1} =
      range fun a : Circle =>
        ((⟨(a : ℂ), mem_closedBall_of_norm_le (Circle.norm_coe a).le⟩ :
          Metric.closedBall (0 : ℂ) 1), w) := by
    ext ⟨z, u⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hz⟩
      exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl, hu.symm⟩
    · rintro ⟨a, ha, hw⟩
      refine ⟨hw.symm, ?_⟩
      rw [← ha]
      exact Circle.norm_coe a
  rw [h]
  exact isConnected_range (by fun_prop)

/-- The Möbius band `{(r u, u²)}` of the solid torus meets the boundary torus in the single
circle `{(v, v²)}`, which is connected. -/
theorem isConnected_moebius_inter_torus :
    IsConnected ({p : Metric.closedBall (0 : ℂ) 1 × Circle |
      ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} ∩ {p | ‖(p.1 : ℂ)‖ = 1}) := by
  have h : {p : Metric.closedBall (0 : ℂ) 1 × Circle |
      ∃ (r : ℝ) (u : Circle), (p.1 : ℂ) = r * u ∧ p.2 = u ^ 2} ∩ {p | ‖(p.1 : ℂ)‖ = 1} =
      range fun a : Circle =>
        ((⟨(a : ℂ), mem_closedBall_of_norm_le (Circle.norm_coe a).le⟩ :
          Metric.closedBall (0 : ℂ) 1), a ^ 2) := by
    ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨r, u, hz, hw⟩, hn⟩
      rw [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hn with h | h
      · refine ⟨u, Subtype.ext ?_, ?_⟩
        · simp [hz, h]
        · exact hw.symm
      · refine ⟨-u, Subtype.ext ?_, ?_⟩
        · simp [hz, h]
        · rw [hw]; simp
    · rintro ⟨a, ha, hw⟩
      refine ⟨⟨1, a, ?_, hw.symm⟩, ?_⟩
      · rw [← ha]; simp
      · rw [← ha]
        exact Circle.norm_coe a
  rw [h]
  exact isConnected_range (by fun_prop)

end SolidTorusPieces
