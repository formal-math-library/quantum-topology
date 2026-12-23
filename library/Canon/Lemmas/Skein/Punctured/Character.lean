/-
The characters of the once-punctured torus along lifted curves.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Surface.ClosedLifts

/-!
# The characters of the once-punctured torus along lifted curves

The character `(z, w) ↦ z ^ v₁ * w ^ v₂` of the torus, restricted to the once-punctured torus,
has closed lifts over the curve covered by a lifted simple closed curve advancing by `w`
exactly when `v₁ w₁ + v₂ w₂ = 0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The character `(z, w) ↦ z ^ v₁ * w ^ v₂` of the torus, on the punctured torus. -/
def pchar (v : ℤ × ℤ) : C(Surface.puncturedTorus, Circle) :=
  ⟨fun x => (x : Circle × Circle).1 ^ v.1 * (x : Circle × Circle).2 ^ v.2,
    ((continuous_fst.comp continuous_subtype_val).zpow v.1).mul
      ((continuous_snd.comp continuous_subtype_val).zpow v.2)⟩

/-- An integer vector lies in the integer lattice. -/
theorem intCast_mem_lattice (w : ℤ × ℤ) : ((w.1 : ℝ), (w.2 : ℝ)) ∈ lattice :=
  ⟨w, rfl⟩

/-- The character with exponents `v` at the image of a point `p` of the plane off the lattice is
`exp (2πi (v₁ p₁ + v₂ p₂))`. -/
theorem pchar_proj (v : ℤ × ℤ) {p : ℝ × ℝ} (hp : p ∉ lattice) :
    pchar v (proj p) = Circle.exp (2 * Real.pi * (v.1 * p.1 + v.2 * p.2)) := by
  change ((proj p : Surface.puncturedTorus) : Circle × Circle).1 ^ v.1 *
    ((proj p : Surface.puncturedTorus) : Circle × Circle).2 ^ v.2 = _
  rw [coe_proj_of_notMem hp, pexp, SmoothCover.torus_apply, ← Circle.exp_zsmul,
    ← Circle.exp_zsmul, ← Circle.exp_add]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zsmul_eq_mul]
  ring

/-- A continuous real function on the line which is constant on the fibres of a continuous
`1`-periodic map into a Hausdorff space descends to a function which is continuous on the range
of the map. -/
theorem exists_continuousOn_range_descent {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} (hf : Continuous f) (hper : Function.Periodic f 1) {g₀ : ℝ → ℝ}
    (hg₀ : Continuous g₀) (h : ∀ s s', f s = f s' → g₀ s = g₀ s') :
    ∃ g : X → ℝ, ContinuousOn g (range f) ∧ ∀ s, g (f s) = g₀ s := by
  classical
  let g : X → ℝ := fun x => if hx : x ∈ range f then g₀ hx.choose else 0
  have hg : ∀ s, g (f s) = g₀ s := fun s => by
    have hx : f s ∈ range f := mem_range_self s
    simp only [g, dif_pos hx]
    exact h _ _ hx.choose_spec
  refine ⟨g, ?_, hg⟩
  rw [continuousOn_iff_continuous_domRestrict]
  let q : Icc (0 : ℝ) 1 → range f := fun t => ⟨f t, mem_range_self _⟩
  have hq : Continuous q := (hf.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective q := by
    rintro ⟨x, s, rfl⟩
    obtain ⟨y, hy, hfy⟩ := hper.exists_mem_Ico₀ one_pos s
    exact ⟨⟨y, hy.1, hy.2.le⟩, Subtype.ext hfy.symm⟩
  have hquot : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hsurj
  rw [hquot.continuous_iff]
  have hcomp : (range f).domRestrict g ∘ q = fun t : Icc (0 : ℝ) 1 => g₀ t := by
    funext t
    exact hg t
  rw [hcomp]
  exact hg₀.comp continuous_subtype_val

/-- **The degree of a character along a lifted curve.**  The character with exponents `v` has
closed lifts over the curve covered by a lifted simple closed curve advancing by `w` exactly
when `v₁ w₁ + v₂ w₂ = 0`. -/
theorem hasClosedLifts_pchar_iff {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) (v : ℤ × ℤ) :
    Surface.HasClosedLifts (pchar v) (range fun s => proj (c s)) ↔
      v.1 * w.1 + v.2 * w.2 = 0 := by
  obtain ⟨hsm, hstep, -, hoff, hinj⟩ := hc
  have hcont : Continuous fun s => proj (c s) :=
    (contMDiff_proj_comp hsm.contMDiff hoff).continuous
  let g₀ : ℝ → ℝ := fun s => 2 * Real.pi * (v.1 * (c s).1 + v.2 * (c s).2)
  have hg₀c : Continuous g₀ :=
    continuous_const.mul ((continuous_const.mul (continuous_fst.comp hsm.continuous)).add
      (continuous_const.mul (continuous_snd.comp hsm.continuous)))
  have hlift : ∀ s, pchar v (proj (c s)) = Circle.exp (g₀ s) := fun s => pchar_proj v (hoff s)
  have hg₀step : ∀ s, g₀ (s + 1) = g₀ s + 2 * Real.pi * ((v.1 * w.1 + v.2 * w.2 : ℤ) : ℝ) := by
    intro s
    simp only [g₀, hstep s, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h01 : proj (c ((0 : unitInterval) : ℝ)) = proj (c ((1 : unitInterval) : ℝ)) := by
      rw [proj_eq_proj_iff (hoff _) (hoff _), Set.Icc.coe_zero, Set.Icc.coe_one]
      have h1 : c 1 = c 0 + ((w.1 : ℝ), (w.2 : ℝ)) := by simpa using hstep 0
      rw [h1, sub_add_cancel_left]
      exact lattice.neg_mem (intCast_mem_lattice w)
    have h1 := h (fun t : unitInterval => proj (c t)) (fun t => g₀ t)
      (hcont.comp continuous_subtype_val) (hg₀c.comp continuous_subtype_val) h01
      (fun t => mem_range_self _) (fun t => (hlift t).symm)
    have h2 := hg₀step 0
    rw [zero_add] at h2
    have h3 : 2 * Real.pi * ((v.1 * w.1 + v.2 * w.2 : ℤ) : ℝ) = 0 := by
      have h4 : g₀ 1 = g₀ 0 := by simpa using h1
      linarith
    exact_mod_cast (mul_eq_zero.1 h3).resolve_left hpi
  · intro hvw
    have hper₀ : Function.Periodic g₀ 1 := fun s => by
      rw [hg₀step, hvw, Int.cast_zero, mul_zero, add_zero]
    have hperf : Function.Periodic (fun s => proj (c s)) 1 := fun s => by
      change proj (c (s + 1)) = proj (c s)
      rw [proj_eq_proj_iff (hoff _) (hoff _), hstep, add_sub_cancel_left]
      exact intCast_mem_lattice w
    have hfib : ∀ s s', proj (c s) = proj (c s') → g₀ s = g₀ s' := by
      intro s s' hss
      obtain ⟨k, rfl⟩ := hinj s s' ((proj_eq_proj_iff (hoff _) (hoff _)).1 hss)
      have h1 := (hper₀.int_mul k) s
      rw [mul_one] at h1
      exact h1.symm
    obtain ⟨g, hgc, hg⟩ := exists_continuousOn_range_descent hcont hperf hg₀c hfib
    have hg' : ∀ s, g (proj (c s)) = g₀ s := hg
    intro ℓ a hℓ ha h01 hK hexp
    have hcomp : Continuous fun t => g (ℓ t) := hgc.comp_continuous hℓ hK
    have hone : ∀ t, Circle.exp (a t - g (ℓ t)) = 1 := by
      intro t
      obtain ⟨s, hs⟩ := hK t
      have hs' : ℓ t = proj (c s) := hs.symm
      rw [Circle.exp_sub, hexp t, hs', hg' s, hlift s, div_self']
    have hconst : a 1 - g (ℓ 1) = a 0 - g (ℓ 0) :=
      Circle.isCoveringMap_exp.const_of_comp (ha.sub hcomp)
        (fun t t' => (hone t).trans (hone t').symm) 1 0
    rw [← h01] at hconst
    linarith

end Skein.Punctured
