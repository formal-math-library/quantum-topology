/-
Filling the complement of an embedded solid torus: generalities.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Dehn filling of the complement of a solid torus

Let `ν` be a map of the solid torus `S¹ × D²` into a space `M`.  This file collects facts on the
Dehn fillings of the complement of the image of the open solid torus which need no smoothness.

## Main results

* `Manifold3.injective_zpow_zpow_iff`: the curve `u ↦ (u ^ q, u ^ p)` on the torus is simple
  exactly if `p` and `q` are coprime.
* `Manifold3.isCoprime_of_exists_isDehnFilling_compl_image`: a filling along the curve
  `u ↦ ν (u ^ q, u ^ p)` exists only if `p` and `q` are coprime.
* `Manifold3.isDehnFilling_subtype_congr`: Dehn filling does not see which of two equal subsets
  carries the space.
* `Manifold3.exists_isDehnFilling_compl_image_meridian`: the trivial surgery.  Filling along the
  meridian of the solid torus gives the space back, when the complement is a three-manifold with
  the torus in its boundary.
-/

open Set Metric Topology

namespace Manifold3

/-- The curve `u ↦ (u ^ q, u ^ p)` on the torus `S¹ × S¹` is a simple closed curve only if `p`
and `q` are coprime. -/
theorem isCoprime_of_injective_zpow_zpow {p q : ℤ}
    (h : Function.Injective fun u : Circle => (u ^ q, u ^ p)) : IsCoprime p q := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hd
  rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
    have h1 : (fun u : Circle => (u ^ (0 : ℤ), u ^ (0 : ℤ))) (Circle.exp Real.pi) =
        (fun u : Circle => (u ^ (0 : ℤ), u ^ (0 : ℤ))) 1 := by
      simp
    exact Circle.exp_pi_ne_one (h h1)
  · set d := Int.gcd p q with hd'
    have hd2 : 2 ≤ d := by omega
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
    obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
    rw [← hd'] at hp' hq'
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hpos
    have key : ∀ k k' : ℤ, k = d * k' → Circle.exp (2 * Real.pi / d) ^ k = 1 := by
      intro k k' hk
      rw [← Circle.exp_intCast_mul, Circle.exp_eq_one]
      refine ⟨k', ?_⟩
      rw [hk]
      push_cast
      field_simp
    have h1 : (fun u : Circle => (u ^ q, u ^ p)) (Circle.exp (2 * Real.pi / d)) =
        (fun u : Circle => (u ^ q, u ^ p)) 1 := by
      simp [key q q' hq', key p p' hp']
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h h1)
    have hm' : (1 : ℝ) = m * d := by
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      field_simp at hm
      linarith
    have hm'' : (1 : ℤ) = m * d := by exact_mod_cast hm'
    have : (d : ℤ) ∣ 1 := ⟨m, by rw [hm'']; ring⟩
    have := Int.le_of_dvd one_pos this
    omega

/-- The curve `u ↦ (u ^ q, u ^ p)` on the torus `S¹ × S¹` is a simple closed curve if `p` and `q`
are coprime. -/
theorem injective_zpow_zpow_of_isCoprime {p q : ℤ} (h : IsCoprime p q) :
    Function.Injective fun u : Circle => (u ^ q, u ^ p) := by
  obtain ⟨a, b, hab⟩ := h
  intro u v huv
  have h1 : u ^ q = v ^ q := congrArg Prod.fst huv
  have h2 : u ^ p = v ^ p := congrArg Prod.snd huv
  have key : ∀ w : Circle, w = (w ^ p) ^ a * (w ^ q) ^ b := fun w => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a, mul_comm q b, hab, zpow_one]
  rw [key u, key v, h1, h2]

/-- The curve `u ↦ (u ^ q, u ^ p)` on the torus `S¹ × S¹` is a simple closed curve exactly if `p`
and `q` are coprime. -/
theorem injective_zpow_zpow_iff {p q : ℤ} :
    (Function.Injective fun u : Circle => (u ^ q, u ^ p)) ↔ IsCoprime p q :=
  ⟨isCoprime_of_injective_zpow_zpow, injective_zpow_zpow_of_isCoprime⟩

/-- The relation `IsDehnFilling` does not change when the subset carrying the space to be filled
is replaced by an equal one. -/
theorem isDehnFilling_subtype_congr {M : Type*} [TopologicalSpace M] {ι : Type*} [Finite ι]
    {A B : Set M} (h : A = B) (X : ι → Set M) (c : ι → Circle → ↥A) (c' : ι → Circle → ↥B)
    (hc : ∀ i u, (c i u : M) = c' i u) (W : Type*) [TopologicalSpace W] :
    IsDehnFilling ↥A (fun i => Subtype.val ⁻¹' X i) c W ↔
      IsDehnFilling ↥B (fun i => Subtype.val ⁻¹' X i) c' W := by
  subst h
  have h' : c = c' := funext fun i => funext fun u => Subtype.ext (hc i u)
  rw [h']

/-- An injective map of the solid torus sends its boundary torus into the complement of the
image of the open solid torus. -/
theorem apply_mem_compl_image_of_norm_eq_one {M : Type*} {ν : Circle × closedBall (0 : ℂ) 1 → M}
    (hν : Function.Injective ν)
    {x : Circle × closedBall (0 : ℂ) 1} (hx : ‖(x.2 : ℂ)‖ = 1) :
    ν x ∈ (ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ := by
  rintro ⟨y, hy, hyx⟩
  obtain rfl := hν hyx
  exact absurd hx (ne_of_lt hy)

/-- A Dehn filling of the complement of the image of the open solid torus under a map `ν`, along
the curve `u ↦ ν (u ^ q, u ^ p)`, exists only if `p` and `q` are coprime: the curve is the
meridian of the solid torus glued in, a simple closed curve. -/
theorem isCoprime_of_exists_isDehnFilling_compl_image {M : Type*} [TopologicalSpace M]
    {ν : Circle × closedBall (0 : ℂ) 1 → M} {p q : ℤ} {W : Type*} [TopologicalSpace W]
    (h : ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (u ^ q, ⟨((u ^ p : Circle) : ℂ),
        mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W) :
    IsCoprime p q := by
  obtain ⟨c, hc, -, -, j, g, -, hg, -, -, -, -, hm⟩ := h
  refine isCoprime_of_injective_zpow_zpow fun u v huv => ?_
  have h1 : u ^ q = v ^ q := congrArg Prod.fst huv
  have h2 : u ^ p = v ^ p := congrArg Prod.snd huv
  have h3 : c u = c v := Subtype.ext (by rw [hc, hc, h1, h2])
  have h4 : g 0 (solidTorusMeridian u) = g 0 (solidTorusMeridian v) := by
    rw [hm, hm]
    exact congrArg j h3
  have h5 : solidTorusMeridian u = solidTorusMeridian v := (hg 0).injective h4
  exact Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h5)

variable {M : Type*} [TopologicalSpace M] {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- **The trivial surgery.**  Let `ν` embed the solid torus `S¹ × D²` in a Hausdorff space `M`
with the image of the open solid torus open, and let the complement of that image be a
three-manifold whose boundary contains the image of the boundary torus.  Then `M` itself is a
Dehn filling of the complement, along the image of the boundary torus and the meridian
`u ↦ ν (1, u)`: the solid torus is glued back as it was. -/
theorem exists_isDehnFilling_compl_image_meridian [T2Space M] (hν : IsEmbedding ν)
    (hopen : IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}))
    (hN : TopManifold.IsTopologicalManifold 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ)
    (hbd : Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) ⊆
      TopManifold.boundary 3 ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) :
    ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (1, ⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩)) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) M := by
  have hinj := hν.injective
  have hT : Subtype.val '' (Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1}) :
      Set ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ) = ν '' {x | ‖(x.2 : ℂ)‖ = 1} := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_compl_image_of_norm_eq_one hinj hx
  have hg : (fun x : closedBall (0 : ℂ) 1 × Circle => ν (x.2, x.1)) '' {x | ‖(x.1 : ℂ)‖ = 1} =
      ν '' {x | ‖(x.2 : ℂ)‖ = 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.2, x.1), hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.2, x.1), hx, rfl⟩
  refine ⟨fun u => ⟨ν (1, ⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩),
    apply_mem_compl_image_of_norm_eq_one hinj (Circle.norm_coe u)⟩, fun u => rfl, ?_⟩
  refine IsDehnFillingVia.isDehnFilling_of_subset_boundary (j := Subtype.val)
    ⟨fun _ x => ν (x.2, x.1), hopen.isClosed_compl.isClosedEmbedding_subtypeVal,
    fun _ => ?_, fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
    fun _ u => rfl⟩ hN (fun _ => hbd)
  · exact (hν.continuous.comp (by fun_prop)).isClosedEmbedding
      (hinj.comp fun x y h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · rw [Subtype.range_coe, eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ ν '' {x | ‖(x.2 : ℂ)‖ < 1}
    · obtain ⟨x, -, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨0, ⟨(x.2, x.1), rfl⟩⟩)
    · exact Or.inl hy
  · rw [hT, Subtype.range_coe]
    ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      refine ⟨(x.2, x.1), ?_, rfl⟩
      have h1 : ‖(x.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
      have h2 : ¬ ‖(x.1 : ℂ)‖ < 1 := fun h => hy ⟨(x.2, x.1), h, rfl⟩
      exact le_antisymm h1 (not_lt.1 h2)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨apply_mem_compl_image_of_norm_eq_one hinj hx, (x.2, x.1), rfl⟩
  · rw [hT, hg]

end Manifold3
