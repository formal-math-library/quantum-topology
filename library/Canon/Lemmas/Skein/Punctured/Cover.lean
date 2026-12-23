/-
The covering of the once-punctured torus by the plane without the lattice.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.TorusLinkLift
import Canon.Lemmas.Topology.CircleDegree

/-!
# The covering of the once-punctured torus by the plane without the lattice

The map `Skein.Punctured.proj` restricts, off the integer lattice, the covering
`(x, y) ↦ (exp (2πix), exp (2πiy))` of the torus by the plane; the lattice is the fibre of the
removed point `(1, 1)`.  This file proves that it is a smooth covering of the punctured torus
whose fibres are the cosets of the lattice.

## Main results

* `Skein.Punctured.proj_eq_proj_iff`: the fibres of `proj` off the lattice are the cosets of the
  lattice.
* `Skein.Punctured.contMDiff_proj_comp`: `proj` turns smooth maps off the lattice into smooth
  maps to the punctured torus.
* `Skein.Punctured.injective_mfderiv_proj_comp_iff`: the image of a smooth curve off the lattice
  is immersed exactly where the velocity of the curve does not vanish.
* `Skein.Punctured.exists_lift`: smooth closed curves of the punctured torus lift to the plane.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The covering `pexp` in coordinates. -/
theorem Cover.pexp_apply (p : ℝ × ℝ) :
    pexp p = (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2)) := rfl

/-- The points of the lattice are the points with integer coordinates. -/
theorem Cover.mem_lattice_iff_exists {p : ℝ × ℝ} :
    p ∈ lattice ↔ ∃ m k : ℤ, p.1 = m ∧ p.2 = k := by
  constructor
  · rintro ⟨⟨m, k⟩, rfl⟩
    exact ⟨m, k, rfl, rfl⟩
  · rintro ⟨m, k, h1, h2⟩
    exact ⟨(m, k), Prod.ext h1.symm h2.symm⟩

/-- Two points of the plane have the same image on the torus exactly when they differ by a
lattice vector. -/
theorem Cover.pexp_eq_pexp_iff {p q : ℝ × ℝ} : pexp p = pexp q ↔ p - q ∈ lattice := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [Cover.pexp_apply, Cover.pexp_apply, Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp,
    Cover.mem_lattice_iff_exists]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    refine ⟨m, k, ?_, ?_⟩
    · have : 2 * Real.pi * (p.1 - q.1 - m) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hpi
      simp only [Prod.fst_sub]
      linarith
    · have : 2 * Real.pi * (p.2 - q.2 - k) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hpi
      simp only [Prod.snd_sub]
      linarith
  · rintro ⟨m, k, hm, hk⟩
    simp only [Prod.fst_sub, Prod.snd_sub] at hm hk
    exact ⟨⟨m, by rw [← hm]; ring⟩, ⟨k, by rw [← hk]; ring⟩⟩

/-- The points of the plane over the point `(1, 1)` of the torus are the lattice points. -/
theorem pexp_eq_one_iff {p : ℝ × ℝ} : pexp p = 1 ↔ p ∈ lattice := by
  have h0 : pexp 0 = 1 := by
    simp [Cover.pexp_apply, Prod.ext_iff]
  rw [← h0, Cover.pexp_eq_pexp_iff, sub_zero]

/-- The points of the plane over the punctured torus are the points off the lattice. -/
theorem Cover.pexp_mem_iff {p : ℝ × ℝ} : pexp p ∈ Surface.puncturedTorus ↔ p ∉ lattice :=
  not_congr pexp_eq_one_iff

/-- Off the lattice, `proj` is the covering `pexp` of the torus. -/
theorem coe_proj_of_notMem {p : ℝ × ℝ} (hp : p ∉ lattice) :
    ((proj p : Surface.puncturedTorus) : Circle × Circle) = pexp p := by
  rw [proj, dif_pos (Cover.pexp_mem_iff.2 hp)]

/-- Off the lattice, two points have the same image under `proj` exactly when they differ by a
lattice vector. -/
theorem proj_eq_proj_iff {p q : ℝ × ℝ} (hp : p ∉ lattice) (hq : q ∉ lattice) :
    proj p = proj q ↔ p - q ∈ lattice := by
  rw [← Cover.pexp_eq_pexp_iff, ← coe_proj_of_notMem hp, ← coe_proj_of_notMem hq,
    Subtype.ext_iff]

/-- The covering `pexp` of the torus by the plane is smooth. -/
theorem Cover.contMDiff_pexp : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ pexp := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ SmoothCover.torus := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact SmoothCover.contMDiff_torus
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (2 * Real.pi) • p :=
    (contDiff_const_smul (2 * Real.pi)).contMDiff
  exact h1.comp h2

/-- The composition of `proj` with a smooth map which avoids the lattice is smooth. -/
theorem contMDiff_proj_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {f : N → ℝ × ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (h : ∀ x, f x ∉ lattice) : ContMDiff J ((𝓡 1).prod (𝓡 1)) ∞ fun x => proj (f x) := by
  refine (ContMDiff.subtypeVal_comp_iff Surface.puncturedTorus fun x => proj (f x)).1 ?_
  have he : (Subtype.val ∘ fun x => proj (f x)) = fun x => pexp (f x) :=
    funext fun x => coe_proj_of_notMem (h x)
  rw [he]
  exact Cover.contMDiff_pexp.comp hf


/-- A continuous linear map out of the line is injective exactly when its value at `1` does not
vanish. -/
theorem Cover.injective_iff_apply_one_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : ℝ →L[ℝ] F) : Function.Injective L ↔ L 1 ≠ 0 := by
  constructor
  · intro hL h1
    exact one_ne_zero (hL (h1.trans (map_zero L).symm))
  · intro h1 x y hxy
    have h0 : (x - y) • L 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, map_sub, hxy, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right h1)

/-- The differential of the covering of the torus by the plane is bijective at every point. -/
theorem Cover.bijective_mfderiv_torus (p : ℝ × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus p) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact SmoothCover.mfderiv_torus_bijective p

/-- The covering of the torus by the plane is differentiable. -/
theorem Cover.mdifferentiableAt_torus (p : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact SmoothCover.mdifferentiableAt_torus p

/-- The image under `proj` of a smooth curve off the lattice has injective differential exactly
where the velocity of the curve does not vanish. -/
theorem injective_mfderiv_proj_comp_iff {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (h : ∀ s, c s ∉ lattice) (s : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s) ↔
      deriv c s ≠ 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s :=
    (contMDiff_proj_comp hc.contMDiff h).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Subtype.val : Surface.puncturedTorus → Circle × Circle) (proj (c s)) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => pexp (c s)) s =
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (c s)) s := by
    have he : (fun s => pexp (c s)) = Subtype.val ∘ fun s => proj (c s) :=
      funext fun s => (coe_proj_of_notMem (h s)).symm
    rw [he, mfderiv_comp s hval hg, Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  have hd : DifferentiableAt ℝ (fun s => (2 * Real.pi) • c s) s :=
    (hc.differentiable (by simp) s).fun_const_smul _
  have h2 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => pexp (c s)) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) SmoothCover.torus ((2 * Real.pi) • c s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => (2 * Real.pi) • c s) s) :=
    mfderiv_comp s (Cover.mdifferentiableAt_torus _) hd.mdifferentiableAt
  have hB : Function.Injective (fderiv ℝ (fun s => (2 * Real.pi) • c s) s) ↔ deriv c s ≠ 0 := by
    rw [Cover.injective_iff_apply_one_ne_zero, fderiv_apply_one_eq_deriv,
      deriv_fun_const_smul _ (hc.differentiable (by simp) s), smul_ne_zero_iff]
    exact and_iff_right hpi
  rw [← h1, h2, mfderiv_eq_fderiv]
  exact (Function.Injective.of_comp_iff (Cover.bijective_mfderiv_torus _).1 _).trans hB

/-- Every continuous map from the line to the circle is the exponential of a continuous real
function. -/
theorem Cover.exists_circle_lift {f : ℝ → Circle} (hf : Continuous f) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ s, Circle.exp (F s) = f s := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨f, hf⟩ : C(ℝ, Circle)) (0 : ℝ) e₀ he₀
  exact ⟨F, F.continuous, fun t => congrFun hF t⟩

/-- Every smooth closed curve of the punctured torus lifts to a smooth curve of the plane off
the lattice, which advances by a lattice vector in one turn. -/
theorem exists_lift {σ : ℝ → Surface.puncturedTorus}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ σ) (hper : ∀ s, σ (s + 1) = σ s) :
    ∃ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), ContDiff ℝ ∞ c ∧ (∀ s, c s ∉ lattice) ∧
      (∀ s, proj (c s) = σ s) ∧ ∀ s, c (s + 1) = c s + ((w.1 : ℝ), (w.2 : ℝ)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hτ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => (σ s : Circle × Circle) :=
    contMDiff_subtype_val.comp hσ
  have hτ₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => (σ s : Circle × Circle).1 := hτ.fst
  have hτ₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => (σ s : Circle × Circle).2 := hτ.snd
  obtain ⟨F₁, hF₁c, hF₁⟩ := Cover.exists_circle_lift hτ₁.continuous
  obtain ⟨F₂, hF₂c, hF₂⟩ := Cover.exists_circle_lift hτ₂.continuous
  have hF₁sm : ContDiff ℝ ∞ F₁ :=
    contMDiff_iff_contDiff.1 (Manifold.contMDiff_of_circleExp_comp hF₁c
      (hτ₁.congr fun s => hF₁ s))
  have hF₂sm : ContDiff ℝ ∞ F₂ :=
    contMDiff_iff_contDiff.1 (Manifold.contMDiff_of_circleExp_comp hF₂c
      (hτ₂.congr fun s => hF₂ s))
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s => F₁ (s + 1)) (G := F₁)
    (by fun_prop) hF₁c fun s => by rw [hF₁, hF₁, hper]
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (F := fun s => F₂ (s + 1)) (G := F₂)
    (by fun_prop) hF₂c fun s => by rw [hF₂, hF₂, hper]
  have hx : ∀ s, pexp ((2 * Real.pi)⁻¹ * F₁ s, (2 * Real.pi)⁻¹ * F₂ s) = σ s := fun s => by
    rw [Cover.pexp_apply, mul_inv_cancel_left₀ hpi, mul_inv_cancel_left₀ hpi, hF₁, hF₂]
  have hp : ∀ s, ((2 * Real.pi)⁻¹ * F₁ s, (2 * Real.pi)⁻¹ * F₂ s) ∉ lattice := fun s => by
    rw [← Cover.pexp_mem_iff, hx]
    exact (σ s).2
  refine ⟨fun s => ((2 * Real.pi)⁻¹ * F₁ s, (2 * Real.pi)⁻¹ * F₂ s), (m, k),
    (contDiff_const.mul hF₁sm).prodMk (contDiff_const.mul hF₂sm), hp,
    fun s => Subtype.ext ((coe_proj_of_notMem (hp s)).trans (hx s)), fun s => ?_⟩
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  rw [hm, hk]
  constructor <;> field_simp

end Skein.Punctured
