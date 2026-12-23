/-
Tests for generic paths between Morse functions.
-/
import Canon.Manifold.GenericMorsePath
import Canon.Lemmas.Manifold.CircleCerf
import Canon.Lemmas.Manifold.CircleCrossing
import Canon.Lemmas.Manifold.DiscreteMorse
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Manifold.IsGenericMorsePath`

First properties: a birth–death time and a crossing time exclude each other, the first because
a critical point is degenerate and the second because two critical values agree; the ends of a
generic path are smooth functions, the exceptional times are the finitely many times at which
the function is not a Morse function with distinct critical values, and at each of them exactly
one of the two events happens; any two smooth functions are joined by a path of functions, the
segment between them; a generic path depends only on the functions `f t` for `t ∈ [0, 1]`.

Constant paths: the constant path at `g` is generic exactly when `g` is a smooth function whose
critical points are non-degenerate with pairwise distinct critical values.  On the circle the
constant path at the cosine is generic and the constant path at its square is not.

A death of two critical points on the circle `ℝ / ℤ`: the family
`cos θ (a sin θ + 1 - 2 a²)` with `a = 9 / 10 + t / 5` is a generic path, with four critical
points before the time `1 / 2`, two after it, and a birth–death point at `θ = π / 2` at the
time `1 / 2`, which is not a crossing time.  The same family with `a = 1 + (t - 1 / 2)² / 10`, so
that the derivative in `t` vanishes at the degenerate point, is not generic; neither is the
family `cos² θ - 2 cos θ + (t - 1 / 2) sin θ (1 + cos θ)`, whose degenerate critical point at
the time `1 / 2` has vanishing third derivative, although at all other times the function is a
Morse function with distinct critical values; nor a path that starts at a function with a
degenerate critical point.

A crossing of two critical values on the circle: the family
`1 - 2 sin² θ + 2 sin θ + c cos³ θ sin θ` with `c = t - 1 / 2` keeps its four critical points,
two minima and two maxima, and is a generic path: the values of the two maxima, at `θ = π / 6`
and `θ = 5 π / 6`, differ by a non-zero multiple of `c` and cross at the time `1 / 2`, which is
not a birth–death time.  With `c = (t - 1 / 2)²` the two values touch without crossing, the time
`1 / 2` is not a crossing time and the family is not a generic path.

Manifolds of dimension zero: on two points the family with the values `0` and `t - 1 / 2` is a
generic path whose only exceptional time `1 / 2` is a crossing time; with the values `0` and
`(t - 1 / 2)²` the critical values touch without crossing and the path is not generic; on three
points with the values `0`, `t - 1 / 2` and `2 (t - 1 / 2)` three critical values agree at the
time `1 / 2` and the path is not generic; a family with a kink in `t` is not a path of
functions.  No time is a birth–death time there.
-/

namespace Manifold

namespace GenericMorsePathSanity

open Set
open FlatTorus
open scoped Manifold ContDiff Topology

/-! ### First properties of the two events -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [FiniteDimensional ℝ E] [IsManifold I 2 X]

theorem not_allCriticalPointsNondegenerate_of_isBirthDeathTime {f : ℝ → X → ℝ} {s : ℝ}
    (h : IsBirthDeathTime I f s) : ¬ AllCriticalPointsNondegenerate I (f s) := by
  obtain ⟨x, v, hx, hv, hker, -⟩ := h
  intro hall
  obtain ⟨w, hw⟩ := (hx.isNondegenerateCriticalPoint_iff.1 (hall x hx)).2 v hv
  have hmem : v ∈ LinearMap.ker (chartHessianB I (f s) x : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    rw [hker]
    exact Submodule.mem_span_singleton_self v
  rw [LinearMap.mem_ker] at hmem
  exact hw (congrArg (fun L : E →L[ℝ] ℝ => L w) hmem)

theorem not_injOn_of_isCrossingTime {f : ℝ → X → ℝ} {s : ℝ} (h : IsCrossingTime I f s) :
    ¬ InjOn (f s) {x | IsCriticalPoint I (f s) x} := by
  obtain ⟨-, x, y, hxy, hx, hy, hval, -⟩ := h
  exact fun hinj => hxy (hinj hx hy hval)

theorem not_isBirthDeathTime_and_isCrossingTime {f : ℝ → X → ℝ} {s : ℝ} :
    ¬ (IsBirthDeathTime I f s ∧ IsCrossingTime I f s) := fun h =>
  not_allCriticalPointsNondegenerate_of_isBirthDeathTime h.1 h.2.1

theorem contMDiff_apply_of_isFunctionPath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsFunctionPath I f₀ f₁ f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : X => (x, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have h2 := h.1.comp h1.contMDiffOn (s := univ) (fun x _ => ⟨mem_univ _, ht⟩)
  exact contMDiffOn_univ.1 h2

theorem isFunctionPath_lineMap {f₀ f₁ : X → ℝ} (h₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) :
    IsFunctionPath I f₀ f₁ fun t x => (1 - t) * f₀ x + t * f₁ x := by
  refine ⟨ContMDiff.contMDiffOn ?_, ?_, ?_⟩
  · have ht : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : X × ℝ => p.2) := contMDiff_snd
    have hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun _ : X × ℝ => (1 : ℝ)) :=
      contMDiff_const
    exact ((hc.sub ht).mul (h₀.comp contMDiff_fst)).add (ht.mul (h₁.comp contMDiff_fst))
  · funext x
    simp
  · funext x
    simp

theorem exists_isFunctionPath {f₀ f₁ : X → ℝ} (h₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁) : ∃ f : ℝ → X → ℝ, IsFunctionPath I f₀ f₁ f :=
  ⟨_, isFunctionPath_lineMap h₀ h₁⟩

theorem not_isBirthDeathTime_const (g : X → ℝ) (s : ℝ) :
    ¬ IsBirthDeathTime I (fun _ => g) s := by
  rintro ⟨x, v, -, -, -, -, hmix, -⟩
  exact hmix (deriv_const s _)

theorem not_isCrossingTime_const (g : X → ℝ) (s : ℝ) : ¬ IsCrossingTime I (fun _ => g) s := by
  rintro ⟨-, x, y, -, -, -, -, -, γ, δ, -, -, hγs, hδs, hcrit, hd⟩
  apply hd
  have key : ∀ {γ : ℝ → X}, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s → IsCriticalPoint I g (γ s) →
      HasDerivAt (fun t => g (γ t)) 0 s := by
    intro γ hγ hc
    have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (g ∘ γ) s :=
      mdifferentiableAt_iff_differentiableAt.1 (hc.1.comp s hγ')
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) s =
        (mfderiv I 𝓘(ℝ, ℝ) g (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s) := mfderiv_comp s hc.1 hγ'
    have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) s = fderiv ℝ (g ∘ γ) s := mfderiv_eq_fderiv
    have e4 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) ((g ∘ γ) s) => L (1 : ℝ)) (e2.symm.trans e1)
    have e5 := congrArg (fun L : TangentSpace I (γ s) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g (γ s)) =>
      L ((mfderiv 𝓘(ℝ, ℝ) I γ s) 1)) hc.2
    have h0 : deriv (g ∘ γ) s = 0 := e4.trans e5
    exact hd.hasDerivAt.congr_deriv h0
  have hx := hcrit.self_of_nhds
  have h : HasDerivAt (fun t => g (γ t) - g (δ t)) (0 - 0) s :=
    (key hγs hx.1).sub (key hδs hx.2)
  simpa using h.deriv

theorem isBirthDeathTime_of_eventuallyEq {f g : ℝ → X → ℝ} {s : ℝ}
    (h : ∀ᶠ t in 𝓝 s, f t = g t) (hf : IsBirthDeathTime I f s) : IsBirthDeathTime I g s := by
  have hs : f s = g s := h.self_of_nhds
  obtain ⟨x, v, hx, hv, hker, h3, hmix, hnd, hinj⟩ := hf
  have hd : deriv (fun t : ℝ => (mfderiv I 𝓘(ℝ, ℝ) (g t) x v : ℝ)) s =
      deriv (fun t : ℝ => (mfderiv I 𝓘(ℝ, ℝ) (f t) x v : ℝ)) s :=
    Filter.EventuallyEq.deriv_eq (h.mono fun t ht => by beta_reduce; rw [ht])
  rw [hs] at hx hker h3 hnd hinj
  exact ⟨x, v, hx, hv, hker, h3, by rw [hd]; exact hmix, hnd, hinj⟩

theorem isCrossingTime_of_eventuallyEq {f g : ℝ → X → ℝ} {s : ℝ}
    (h : ∀ᶠ t in 𝓝 s, f t = g t) (hf : IsCrossingTime I f s) : IsCrossingTime I g s := by
  have hs : f s = g s := h.self_of_nhds
  obtain ⟨hall, x, y, hxy, hx, hy, hval, huniq, γ, δ, hγ, hδ, hγs, hδs, hcrit, hd⟩ := hf
  have hd' : deriv (fun t : ℝ => g t (γ t) - g t (δ t)) s =
      deriv (fun t : ℝ => f t (γ t) - f t (δ t)) s :=
    Filter.EventuallyEq.deriv_eq (h.mono fun t ht => by beta_reduce; rw [ht])
  rw [hs] at hall hx hy hval huniq
  refine ⟨hall, x, y, hxy, hx, hy, hval, huniq, γ, δ, hγ, hδ, hγs, hδs, ?_, by rw [hd']; exact hd⟩
  filter_upwards [h, hcrit] with t ht hc
  rw [← ht]
  exact hc

end Helpers

/-! ### First properties of generic paths -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X] [BoundarylessManifold I X]

theorem apply_zero_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) : f 0 = f₀ :=
  h.2.2.1.2.1

theorem apply_one_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) : f 1 = f₁ :=
  h.2.2.1.2.2

theorem contMDiff_left_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀ := by
  rw [← apply_zero_of_isGenericMorsePath h]
  exact contMDiff_apply_of_isFunctionPath h.2.2.1 ⟨le_rfl, zero_le_one⟩

theorem contMDiff_right_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := by
  rw [← apply_one_of_isGenericMorsePath h]
  exact contMDiff_apply_of_isFunctionPath h.2.2.1 ⟨zero_le_one, le_rfl⟩

theorem finite_exceptional_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) :
    {t : ℝ | 0 < t ∧ t < 1 ∧ ¬ (AllCriticalPointsNondegenerate I (f t) ∧
      InjOn (f t) {x | IsCriticalPoint I (f t) x})}.Finite := by
  obtain ⟨-, -, -, T, -, hT, -⟩ := h
  refine T.finite_toSet.subset fun t ht => ?_
  by_contra hmem
  exact ht.2.2 (hT t ht.1 ht.2.1 hmem)

theorem xor_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (ht : ¬ (AllCriticalPointsNondegenerate I (f t) ∧
      InjOn (f t) {x | IsCriticalPoint I (f t) x})) :
    Xor (IsBirthDeathTime I f t) (IsCrossingTime I f t) := by
  obtain ⟨-, -, -, T, -, hT, hX⟩ := h
  by_cases hmem : t ∈ T
  · exact hX t hmem
  · exact (ht (hT t h0 h1 hmem)).elim

theorem isBirthDeathTime_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {x : X}
    (hx : IsCriticalPoint I (f t) x) (hdeg : ¬ IsNondegenerateCriticalPointB I (f t) x) :
    IsBirthDeathTime I f t := by
  rcases xor_of_isGenericMorsePath h h0 h1 (fun h' => hdeg (h'.1 x hx)) with ⟨hb, -⟩ | ⟨hc, -⟩
  · exact hb
  · exact (hdeg (hc.1 x hx)).elim

theorem isCrossingTime_of_isGenericMorsePath {f₀ f₁ : X → ℝ} {f : ℝ → X → ℝ}
    (h : IsGenericMorsePath I f₀ f₁ f) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hM : AllCriticalPointsNondegenerate I (f t))
    (hinj : ¬ InjOn (f t) {x | IsCriticalPoint I (f t) x}) : IsCrossingTime I f t := by
  rcases xor_of_isGenericMorsePath h h0 h1 (fun h' => hinj h'.2) with ⟨hb, -⟩ | ⟨hc, -⟩
  · exact (not_allCriticalPointsNondegenerate_of_isBirthDeathTime hb hM).elim
  · exact hc

theorem not_isGenericMorsePath_of_degenerate {f : ℝ → X → ℝ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    {x : X} (hx : IsCriticalPoint I (f s) x) (hdeg : ¬ IsNondegenerateCriticalPointB I (f s) x)
    (hbd : ¬ IsBirthDeathTime I f s) (f₀ f₁ : X → ℝ) : ¬ IsGenericMorsePath I f₀ f₁ f := by
  intro h
  rcases xor_of_isGenericMorsePath h h0 h1 (fun h' => hdeg (h'.1 x hx)) with ⟨hb, -⟩ | ⟨hc, -⟩
  · exact hbd hb
  · exact hdeg (hc.1 x hx)

theorem not_isGenericMorsePath_of_not_xor {f : ℝ → X → ℝ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hexc : ¬ (AllCriticalPointsNondegenerate I (f s) ∧
      InjOn (f s) {x | IsCriticalPoint I (f s) x}))
    (hbd : ¬ IsBirthDeathTime I f s) (hcr : ¬ IsCrossingTime I f s) (f₀ f₁ : X → ℝ) :
    ¬ IsGenericMorsePath I f₀ f₁ f := by
  intro h
  rcases xor_of_isGenericMorsePath h h0 h1 hexc with ⟨hb, -⟩ | ⟨hc, -⟩
  · exact hbd hb
  · exact hcr hc

theorem isGenericMorsePath_const_iff (g : X → ℝ) :
    IsGenericMorsePath I g g (fun _ => g) ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ AllCriticalPointsNondegenerate I g ∧
        InjOn g {x | IsCriticalPoint I g x} := by
  constructor
  · intro h
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := by
      have h1 : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : X => (x, (0 : ℝ))) :=
        contMDiff_id.prodMk contMDiff_const
      have h2 := h.2.2.1.1.comp h1.contMDiffOn (s := univ)
        (fun x _ => ⟨mem_univ _, le_rfl, zero_le_one⟩)
      exact contMDiffOn_univ.1 h2
    obtain ⟨hM, -, -, T, -, hT, hX⟩ := h
    refine ⟨hsm, hM, ?_⟩
    by_cases hmem : (1 / 2 : ℝ) ∈ T
    · rcases hX _ hmem with ⟨hb, -⟩ | ⟨hc, -⟩
      · exact (not_isBirthDeathTime_const g _ hb).elim
      · exact (not_isCrossingTime_const g _ hc).elim
    · exact (hT (1 / 2) (by norm_num) (by norm_num) hmem).2
  · rintro ⟨hsm, hM, hinj⟩
    refine ⟨hM, hM, ⟨(hsm.comp contMDiff_fst).contMDiffOn, rfl, rfl⟩, ∅, by simp,
      fun t _ _ _ => ⟨hM, hinj⟩, by simp⟩

theorem isGenericMorsePath_of_eqOn {f₀ f₁ : X → ℝ} {f g : ℝ → X → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) (hf : IsGenericMorsePath I f₀ f₁ f) :
    IsGenericMorsePath I f₀ f₁ g := by
  obtain ⟨h0, h1, ⟨hsm, hf0, hf1⟩, T, hT01, hT, hX⟩ := hf
  have hev : ∀ t : ℝ, 0 < t → t < 1 → ∀ᶠ u in 𝓝 t, f u = g u := fun t ht0 ht1 => by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
    exact h u ⟨hu.1.le, hu.2.le⟩
  refine ⟨h0, h1, ⟨hsm.congr fun p hp => by rw [h p.2 hp.2], ?_, ?_⟩, T, hT01, ?_, ?_⟩
  · rw [← h 0 ⟨le_rfl, zero_le_one⟩, hf0]
  · rw [← h 1 ⟨zero_le_one, le_rfl⟩, hf1]
  · intro t ht0 ht1 hmem
    rw [← h t ⟨ht0.le, ht1.le⟩]
    exact hT t ht0 ht1 hmem
  · intro t ht
    have hev' := hev t (hT01 t ht).1 (hT01 t ht).2
    have hev'' : ∀ᶠ u in 𝓝 t, g u = f u := hev'.mono fun u hu => hu.symm
    rcases hX t ht with ⟨hb, hc⟩ | ⟨hc, hb⟩
    · exact Or.inl ⟨isBirthDeathTime_of_eventuallyEq hev' hb,
        fun hc' => hc (isCrossingTime_of_eventuallyEq hev'' hc')⟩
    · exact Or.inr ⟨isCrossingTime_of_eventuallyEq hev' hc,
        fun hb' => hb (isBirthDeathTime_of_eventuallyEq hev'' hb')⟩

theorem isGenericMorsePath_congr {f₀ f₁ : X → ℝ} {f g : ℝ → X → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t = g t) :
    IsGenericMorsePath I f₀ f₁ f ↔ IsGenericMorsePath I f₀ f₁ g :=
  ⟨isGenericMorsePath_of_eqOn h, isGenericMorsePath_of_eqOn fun t ht => (h t ht).symm⟩

end Path

/-! ### A path on the circle with a death of two critical points -/

theorem isBirthDeathTime_cuspFamily :
    IsBirthDeathTime (𝓡 1) (cuspFamily fun t => 9 / 10 + t / 5) (1 / 2) := by
  have ha : (fun t : ℝ => 9 / 10 + t / 5) (1 / 2) = 1 := by norm_num
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 :=
    ne_zero_iff_apply_zero_ne.2 (by simp)
  refine ⟨point (1 / 4), EuclideanSpace.single 0 1,
    isCriticalPoint_cuspFamily_point (a := fun t : ℝ => 9 / 10 + t / 5) (t := 1 / 2) ha, hv,
    ker_chartHessianB_cuspFamily_point hv, ?_, ?_,
    fun y hy hne => isNondegenerateCriticalPointB_cuspFamily_of_ne
      (a := fun t : ℝ => 9 / 10 + t / 5) (t := 1 / 2) ha hy hne,
    injOn_cuspFamily (a := fun t : ℝ => 9 / 10 + t / 5) (t := 1 / 2) (by norm_num)
      (by norm_num)⟩
  · rw [iteratedDeriv_three_chart_cuspFamily_point (a := fun t : ℝ => 9 / 10 + t / 5)
      (t := 1 / 2) ha]
    simp
  · have hd : HasDerivAt (fun t : ℝ => 9 / 10 + t / 5) (1 / 5) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).div_const 5).const_add (9 / 10)
    rw [(hasDerivAt_mfderiv_cuspFamily hd _ _).deriv, sinCoord_point_quarter,
      cosCoord_point_quarter]
    simp
    positivity

theorem not_isCrossingTime_cuspFamily :
    ¬ IsCrossingTime (𝓡 1) (cuspFamily fun t => 9 / 10 + t / 5) (1 / 2) := fun h =>
  not_isNondegenerateCriticalPointB_cuspFamily_point
    (h.1 _ (isCriticalPoint_cuspFamily_point (a := fun t : ℝ => 9 / 10 + t / 5) (t := 1 / 2)
      (by norm_num)))

theorem isGenericMorsePath_cuspFamily :
    IsGenericMorsePath (𝓡 1) (cuspFamily (fun t => 9 / 10 + t / 5) 0)
      (cuspFamily (fun t => 9 / 10 + t / 5) 1) (cuspFamily fun t => 9 / 10 + t / 5) := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≠ 1 / 2 →
      AllCriticalPointsNondegenerate (𝓡 1) (cuspFamily (fun t => 9 / 10 + t / 5) t) ∧
        InjOn (cuspFamily (fun t => 9 / 10 + t / 5) t)
          {x | IsCriticalPoint (𝓡 1) (cuspFamily (fun t => 9 / 10 + t / 5) t) x} := by
    intro t h0 h1 hne
    have h9 : 9 / 10 ≤ (fun t : ℝ => 9 / 10 + t / 5) t := by
      change (9 : ℝ) / 10 ≤ 9 / 10 + t / 5
      linarith
    have h11 : (fun t : ℝ => 9 / 10 + t / 5) t ≤ 11 / 10 := by
      change (9 : ℝ) / 10 + t / 5 ≤ 11 / 10
      linarith
    have hne' : (fun t : ℝ => 9 / 10 + t / 5) t ≠ 1 := by
      intro h
      apply hne
      change (9 : ℝ) / 10 + t / 5 = 1 at h
      linarith
    exact ⟨fun q hq => isNondegenerateCriticalPointB_cuspFamily
      (a := fun t : ℝ => 9 / 10 + t / 5) (t := t) h9 hne' hq,
      injOn_cuspFamily (a := fun t : ℝ => 9 / 10 + t / 5) (t := t) h9 h11⟩
  refine ⟨(key 0 le_rfl zero_le_one (by norm_num)).1, (key 1 zero_le_one le_rfl (by norm_num)).1,
    ⟨(contMDiff_cuspFamily (by fun_prop)).contMDiffOn, rfl, rfl⟩, {1 / 2}, ?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    norm_num
  · intro t h0 h1 hT
    rw [Finset.mem_singleton] at hT
    exact key t h0.le h1.le hT
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact Or.inl ⟨isBirthDeathTime_cuspFamily, not_isCrossingTime_cuspFamily⟩

/-! ### The slow family -/

theorem not_isBirthDeathTime_cuspFamily_sq :
    ¬ IsBirthDeathTime (𝓡 1) (cuspFamily fun t => 1 + (t - 1 / 2) ^ 2 / 10) (1 / 2) := by
  rintro ⟨x, v, -, -, -, -, hmix, -, -⟩
  have hd : HasDerivAt (fun t : ℝ => 1 + (t - 1 / 2) ^ 2 / 10) 0 (1 / 2) := by
    have h := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2).div_const 10).const_add 1
    simpa using h
  rw [(hasDerivAt_mfderiv_cuspFamily hd x v).deriv] at hmix
  simp at hmix

theorem not_isGenericMorsePath_cuspFamily_sq (f₀ f₁ : FlatTorus 1 → ℝ) :
    ¬ IsGenericMorsePath (𝓡 1) f₀ f₁ (cuspFamily fun t => 1 + (t - 1 / 2) ^ 2 / 10) :=
  not_isGenericMorsePath_of_degenerate (s := 1 / 2) (by norm_num) (by norm_num)
    (isCriticalPoint_cuspFamily_point (a := fun t : ℝ => 1 + (t - 1 / 2) ^ 2 / 10) (t := 1 / 2)
      (by norm_num))
    not_isNondegenerateCriticalPointB_cuspFamily_point not_isBirthDeathTime_cuspFamily_sq f₀ f₁

/-! ### A degenerate critical point of order four -/

theorem not_isBirthDeathTime_quarticFamily : ¬ IsBirthDeathTime (𝓡 1) quarticFamily (1 / 2) := by
  rintro ⟨x, v, hx, -, -, h3, -, -, -⟩
  exact h3 (iteratedDeriv_three_chart_quarticFamily_half
    ((isCriticalPoint_quarticFamily_half_iff x).1 hx) v)

theorem allCriticalPointsNondegenerate_quarticFamily {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hne : t ≠ 1 / 2) :
    AllCriticalPointsNondegenerate (𝓡 1) (quarticFamily t) ∧
      InjOn (quarticFamily t) {x | IsCriticalPoint (𝓡 1) (quarticFamily t) x} := by
  have ht : |t - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  exact ⟨fun q hq => isNondegenerateCriticalPointB_quarticFamily ht (sub_ne_zero.2 hne) hq,
    injOn_quarticFamily ht (sub_ne_zero.2 hne)⟩

theorem not_isGenericMorsePath_quarticFamily (f₀ f₁ : FlatTorus 1 → ℝ) :
    ¬ IsGenericMorsePath (𝓡 1) f₀ f₁ quarticFamily :=
  not_isGenericMorsePath_of_degenerate (s := 1 / 2) (by norm_num) (by norm_num)
    ((isCriticalPoint_quarticFamily_half_iff (point 0)).2 sinCoord_point_zero)
    (fun h => by
      have h1 := ((isNondegenerateCriticalPointB_quarticFamily_half_iff (point 0)).1 h).2
      rw [cosCoord_point_zero] at h1
      norm_num at h1)
    not_isBirthDeathTime_quarticFamily f₀ f₁

/-! ### A path that starts at a function with a degenerate critical point -/

theorem not_isGenericMorsePath_cuspFamily_of_degenerate_start (f₁ : FlatTorus 1 → ℝ) :
    ¬ IsGenericMorsePath (𝓡 1) (cuspFamily (fun t => 1 + t / 10) 0) f₁
      (cuspFamily fun t => 1 + t / 10) := fun h =>
  not_isNondegenerateCriticalPointB_cuspFamily_point
    (h.1 _ (isCriticalPoint_cuspFamily_point (a := fun t : ℝ => 1 + t / 10) (t := 0)
      (by norm_num)))

/-! ### The cosine and its square on the circle -/

theorem allCriticalPointsNondegenerate_circleTrig_cos :
    AllCriticalPointsNondegenerate (𝓡 1) (circleTrig 1 0 0 0) := by
  intro q hq
  rw [isCriticalPoint_circleTrig_iff] at hq
  rw [isNondegenerateCriticalPointB_circleTrig_iff]
  have hsq := sinCoord_sq_add_cosCoord_sq q
  have hS : sinCoord q = 0 := by linarith
  refine ⟨hq, fun h => ?_⟩
  have hC : cosCoord q = 0 := by linarith
  rw [hS, hC] at hsq
  norm_num at hsq

theorem isGenericMorsePath_const_circleTrig_cos :
    IsGenericMorsePath (𝓡 1) (circleTrig 1 0 0 0) (circleTrig 1 0 0 0)
      fun _ => circleTrig 1 0 0 0 := by
  refine (isGenericMorsePath_const_iff _).2 ⟨contMDiff_circleTrig 1 0 0 0,
    allCriticalPointsNondegenerate_circleTrig_cos, ?_⟩
  intro q hq q' hq' hv
  have hq1 := (isCriticalPoint_circleTrig_iff 1 0 0 0 q).1 hq
  have hq2 := (isCriticalPoint_circleTrig_iff 1 0 0 0 q').1 hq'
  rw [circleTrig_apply, circleTrig_apply] at hv
  exact eq_of_sinCoord_eq_of_cosCoord_eq (by linarith) (by linarith)

theorem not_allCriticalPointsNondegenerate_quarticFamily :
    ¬ AllCriticalPointsNondegenerate (𝓡 1) (quarticFamily (1 / 2)) := fun h => by
  have h1 := ((isNondegenerateCriticalPointB_quarticFamily_half_iff (point 0)).1
    (h _ ((isCriticalPoint_quarticFamily_half_iff (point 0)).2 sinCoord_point_zero))).2
  rw [cosCoord_point_zero] at h1
  norm_num at h1

theorem not_isGenericMorsePath_const_circleTrig_cos_sq :
    ¬ IsGenericMorsePath (𝓡 1) (circleTrig 0 0 0 1) (circleTrig 0 0 0 1)
      fun _ => circleTrig 0 0 0 1 := by
  intro h
  have hinj := ((isGenericMorsePath_const_iff _).1 h).2.2
  have h0 : IsCriticalPoint (𝓡 1) (circleTrig 0 0 0 1) (point 0) := by
    rw [isCriticalPoint_circleTrig_iff, sinCoord_point_zero]
    ring
  have h1 : IsCriticalPoint (𝓡 1) (circleTrig 0 0 0 1) (point (1 / 2)) := by
    rw [isCriticalPoint_circleTrig_iff, sinCoord_point_half]
    ring
  refine point_zero_ne_point_half (hinj h0 h1 ?_)
  rw [circleTrig_apply, circleTrig_apply, cosCoord_point_zero, cosCoord_point_half]
  ring

/-! ### A crossing of two critical values on the circle -/

theorem allCriticalPointsNondegenerate_crossFamily {c : ℝ → ℝ} {t : ℝ} (hc : |c t| ≤ 1 / 2) :
    AllCriticalPointsNondegenerate (𝓡 1) (crossFamily c t) :=
  fun _ hq => isNondegenerateCriticalPointB_crossFamily hc hq

theorem isCrossingTime_crossFamily :
    IsCrossingTime (𝓡 1) (crossFamily fun t => t - 1 / 2) (1 / 2) := by
  have h0 : (fun t : ℝ => t - 1 / 2) (1 / 2) = 0 := by norm_num
  have hc : |(fun t : ℝ => t - 1 / 2) (1 / 2)| ≤ 1 / 2 := by
    rw [h0, abs_zero]
    norm_num
  have hcrit := isCriticalPoint_crossFamily_point (c := fun t : ℝ => t - 1 / 2) (t := 1 / 2) hc
  refine ⟨allCriticalPointsNondegenerate_crossFamily hc, point (1 / 12), point (5 / 12),
    point_twelfth_ne_point_five_twelfths, hcrit.1, hcrit.2, ?_,
    fun x' y' hx' hy' hv => eq_or_eq_of_crossFamily_eq (c := fun t : ℝ => t - 1 / 2)
      (t := 1 / 2) h0 hx' hy' hv,
    fun _ => point (1 / 12), fun _ => point (5 / 12), rfl, rfl, contMDiffAt_const,
    contMDiffAt_const, ?_, ?_⟩
  · have h := crossFamily_point_sub (fun t : ℝ => t - 1 / 2) (1 / 2)
    rw [sub_self, zero_mul] at h
    exact sub_eq_zero.1 h
  · filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have hct : |(fun t : ℝ => t - 1 / 2) t| ≤ 1 / 2 := by
      change |t - 1 / 2| ≤ 1 / 2
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    exact isCriticalPoint_crossFamily_point (c := fun t : ℝ => t - 1 / 2) (t := t) hct
  · have hfun : (fun t : ℝ => crossFamily (fun t => t - 1 / 2) t (point (1 / 12)) -
        crossFamily (fun t => t - 1 / 2) t (point (5 / 12))) =
        fun t : ℝ => (t - 1 / 2) * cosCoord (point (1 / 12)) ^ 3 :=
      funext fun t => crossFamily_point_sub _ t
    have hd : HasDerivAt (fun t : ℝ => (t - 1 / 2) * cosCoord (point (1 / 12)) ^ 3)
        (1 * cosCoord (point (1 / 12)) ^ 3) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).mul_const _
    rw [hfun, hd.deriv, one_mul]
    exact pow_ne_zero 3 cosCoord_point_twelfth_pos.ne'

theorem not_isBirthDeathTime_crossFamily :
    ¬ IsBirthDeathTime (𝓡 1) (crossFamily fun t => t - 1 / 2) (1 / 2) := fun h =>
  not_allCriticalPointsNondegenerate_of_isBirthDeathTime h
    (allCriticalPointsNondegenerate_crossFamily (by norm_num))

theorem isGenericMorsePath_crossFamily :
    IsGenericMorsePath (𝓡 1) (crossFamily (fun t => t - 1 / 2) 0)
      (crossFamily (fun t => t - 1 / 2) 1) (crossFamily fun t => t - 1 / 2) := by
  have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |(fun t : ℝ => t - 1 / 2) t| ≤ 1 / 2 := by
    intro t h0 h1
    change |t - 1 / 2| ≤ 1 / 2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨allCriticalPointsNondegenerate_crossFamily (hc 0 le_rfl zero_le_one),
    allCriticalPointsNondegenerate_crossFamily (hc 1 zero_le_one le_rfl),
    ⟨(contMDiff_crossFamily (by fun_prop)).contMDiffOn, rfl, rfl⟩, {1 / 2}, ?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    norm_num
  · intro t h0 h1 hT
    rw [Finset.mem_singleton] at hT
    exact ⟨allCriticalPointsNondegenerate_crossFamily (hc t h0.le h1.le),
      injOn_crossFamily (c := fun t : ℝ => t - 1 / 2) (t := t) (hc t h0.le h1.le)
        (sub_ne_zero.2 hT)⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact Or.inr ⟨isCrossingTime_crossFamily, not_isBirthDeathTime_crossFamily⟩

/-! ### Two critical values that touch on the circle -/

theorem not_isCrossingTime_crossFamily_sq :
    ¬ IsCrossingTime (𝓡 1) (crossFamily fun t => (t - 1 / 2) ^ 2) (1 / 2) := by
  rintro ⟨-, x, y, hxy, hx, hy, hval, -, γ, δ, hγ, hδ, hγs, hδs, hcrit, hd⟩
  apply hd
  have h0 : (fun t : ℝ => (t - 1 / 2) ^ 2) (1 / 2) = 0 := by norm_num
  have hc : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), |(fun t : ℝ => (t - 1 / 2) ^ 2) t| ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hγc := eventually_eq_of_isCriticalPoint_crossFamily hγs.continuousAt hc
    (hcrit.mono fun t ht => ht.1)
  have hδc := eventually_eq_of_isCriticalPoint_crossFamily hδs.continuousAt hc
    (hcrit.mono fun t ht => ht.2)
  have key : ∃ ε : ℝ, ∀ t : ℝ, crossFamily (fun t => (t - 1 / 2) ^ 2) t x -
      crossFamily (fun t => (t - 1 / 2) ^ 2) t y = ε * (t - 1 / 2) ^ 2 := by
    rcases eq_or_eq_of_crossFamily_eq (c := fun t : ℝ => (t - 1 / 2) ^ 2) (t := 1 / 2) h0 hx hy
      hval with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hxy
    · refine ⟨cosCoord (point (1 / 12)) ^ 3, fun t => ?_⟩
      rw [h1, h2, crossFamily_point_sub]
      ring
    · refine ⟨-cosCoord (point (1 / 12)) ^ 3, fun t => ?_⟩
      rw [h1, h2, ← neg_sub, crossFamily_point_sub]
      ring
  obtain ⟨ε, hε⟩ := key
  have hev : (fun t : ℝ => crossFamily (fun t => (t - 1 / 2) ^ 2) t (γ t) -
      crossFamily (fun t => (t - 1 / 2) ^ 2) t (δ t)) =ᶠ[𝓝 (1 / 2)]
      fun t : ℝ => ε * (t - 1 / 2) ^ 2 := by
    filter_upwards [hγc, hδc] with t h1 h2
    rw [h1, h2, hγ, hδ]
    exact hε t
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun t : ℝ => ε * (t - 1 / 2) ^ 2) _ (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2).const_mul ε
  rw [h.deriv]
  simp

theorem not_isGenericMorsePath_crossFamily_sq (f₀ f₁ : FlatTorus 1 → ℝ) :
    ¬ IsGenericMorsePath (𝓡 1) f₀ f₁ (crossFamily fun t => (t - 1 / 2) ^ 2) :=
  not_isGenericMorsePath_of_not_xor (s := 1 / 2) (by norm_num) (by norm_num)
    (fun h => point_twelfth_ne_point_five_twelfths (h.2
      (isCriticalPoint_crossFamily_point (c := fun t : ℝ => (t - 1 / 2) ^ 2) (t := 1 / 2)
        (by norm_num)).1
      (isCriticalPoint_crossFamily_point (c := fun t : ℝ => (t - 1 / 2) ^ 2) (t := 1 / 2)
        (by norm_num)).2
      (sub_eq_zero.1 (by
        rw [crossFamily_point_sub]
        norm_num))))
    (fun h => not_allCriticalPointsNondegenerate_of_isBirthDeathTime h
      (allCriticalPointsNondegenerate_crossFamily (by norm_num)))
    not_isCrossingTime_crossFamily_sq f₀ f₁

/-! ### Manifolds of dimension zero -/

section Discrete

attribute [local instance] ChartedSpace.ofDiscreteTopology

theorem not_isBirthDeathTime_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 X] (f : ℝ → X → ℝ) (s : ℝ) :
    ¬ IsBirthDeathTime 𝓘(ℝ, Fin 0 → ℝ) f s := by
  rintro ⟨x, v, -, hv, -⟩
  exact hv (Subsingleton.elim v 0)

theorem allCriticalPointsNondegenerate_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [IsManifold 𝓘(ℝ, Fin 0 → ℝ) 2 X] (g : X → ℝ) :
    AllCriticalPointsNondegenerate 𝓘(ℝ, Fin 0 → ℝ) g :=
  fun x _ => isNondegenerateCriticalPointB_of_discreteTopology g x

local instance (n : ℕ) : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ (Fin n) := IsManifold.of_discreteTopology _

theorem isCrossingTime_finFamily_two :
    IsCrossingTime 𝓘(ℝ, Fin 0 → ℝ) (finFamily 2 fun t => t - 1 / 2) (1 / 2) := by
  refine ⟨allCriticalPointsNondegenerate_of_discreteTopology _, 0, 1, by decide,
    isCriticalPoint_of_discreteTopology _ _, isCriticalPoint_of_discreteTopology _ _,
    by simp [finFamily], ?_, fun _ => 0, fun _ => 1, rfl, rfl, contMDiffAt_const,
    contMDiffAt_const, Filter.Eventually.of_forall fun t =>
      ⟨isCriticalPoint_of_discreteTopology _ _, isCriticalPoint_of_discreteTopology _ _⟩, ?_⟩
  · intro x' y' _ _ _
    fin_cases x' <;> fin_cases y' <;> simp
  · have h : (fun t : ℝ => finFamily 2 (fun t => t - 1 / 2) t 0 -
        finFamily 2 (fun t => t - 1 / 2) t 1) = fun t : ℝ => 1 / 2 - t := by
      funext t
      simp [finFamily]
    have hd : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) (1 / 2) :=
      (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)
    rw [h, hd.deriv]
    norm_num

theorem isGenericMorsePath_finFamily_two :
    IsGenericMorsePath 𝓘(ℝ, Fin 0 → ℝ) (finFamily 2 (fun t => t - 1 / 2) 0)
      (finFamily 2 (fun t => t - 1 / 2) 1) (finFamily 2 fun t => t - 1 / 2) := by
  refine ⟨allCriticalPointsNondegenerate_of_discreteTopology _,
    allCriticalPointsNondegenerate_of_discreteTopology _,
    ⟨(contMDiff_family_of_discreteTopology fun x => ?_).contMDiffOn, rfl, rfl⟩, {1 / 2}, ?_, ?_, ?_⟩
  · unfold finFamily
    fun_prop
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    norm_num
  · intro t _ _ hT
    rw [Finset.mem_singleton] at hT
    refine ⟨allCriticalPointsNondegenerate_of_discreteTopology _, fun i _ j _ h => ?_⟩
    have hc : t - 1 / 2 ≠ 0 := sub_ne_zero.2 hT
    have h' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_right_cancel₀ hc h
    exact Fin.val_injective (Nat.cast_injective h')
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact Or.inr ⟨isCrossingTime_finFamily_two, not_isBirthDeathTime_of_discreteTopology _ _⟩

theorem not_isCrossingTime_finFamily_sq :
    ¬ IsCrossingTime 𝓘(ℝ, Fin 0 → ℝ) (finFamily 2 fun t => (t - 1 / 2) ^ 2) (1 / 2) := by
  rintro ⟨-, x, y, -, -, -, -, -, γ, δ, hγ, hδ, hγs, hδs, -, hd⟩
  apply hd
  have hev : (fun t : ℝ => finFamily 2 (fun t => (t - 1 / 2) ^ 2) t (γ t) -
      finFamily 2 (fun t => (t - 1 / 2) ^ 2) t (δ t)) =ᶠ[𝓝 (1 / 2)]
      fun t : ℝ => (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) * (t - 1 / 2) ^ 2 := by
    filter_upwards [eventually_eq_of_continuousAt_of_discreteTopology hγs.continuousAt,
      eventually_eq_of_continuousAt_of_discreteTopology hδs.continuousAt] with t h1 h2
    rw [h1, h2, hγ, hδ]
    simp only [finFamily]
    ring
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun t : ℝ => (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)) * (t - 1 / 2) ^ 2) _
      (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2).const_mul
      (((x : ℕ) : ℝ) - ((y : ℕ) : ℝ))
  rw [h.deriv]
  simp

theorem not_isCrossingTime_finFamily_three :
    ¬ IsCrossingTime 𝓘(ℝ, Fin 0 → ℝ) (finFamily 3 fun t => t - 1 / 2) (1 / 2) := by
  rintro ⟨-, x, y, hxy, -, -, -, huniq, -⟩
  have hz : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide
  obtain ⟨z, hzx, hzy⟩ := hz x y
  rcases huniq x z (isCriticalPoint_of_discreteTopology _ _)
    (isCriticalPoint_of_discreteTopology _ _) (by simp [finFamily]) with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact hzx h.symm
  · exact hzy h
  · exact hxy h

theorem not_isGenericMorsePath_finFamily_sq (f₀ f₁ : Fin 2 → ℝ) :
    ¬ IsGenericMorsePath 𝓘(ℝ, Fin 0 → ℝ) f₀ f₁ (finFamily 2 fun t => (t - 1 / 2) ^ 2) :=
  not_isGenericMorsePath_of_not_xor (s := 1 / 2) (by norm_num) (by norm_num)
    (fun h => by
      have h1 := h.2 (isCriticalPoint_of_discreteTopology _ (0 : Fin 2))
        (isCriticalPoint_of_discreteTopology _ (1 : Fin 2)) (by simp [finFamily])
      exact absurd h1 (by decide))
    (not_isBirthDeathTime_of_discreteTopology _ _) not_isCrossingTime_finFamily_sq f₀ f₁

theorem not_isGenericMorsePath_finFamily_three (f₀ f₁ : Fin 3 → ℝ) :
    ¬ IsGenericMorsePath 𝓘(ℝ, Fin 0 → ℝ) f₀ f₁ (finFamily 3 fun t => t - 1 / 2) :=
  not_isGenericMorsePath_of_not_xor (s := 1 / 2) (by norm_num) (by norm_num)
    (fun h => by
      have h1 := h.2 (isCriticalPoint_of_discreteTopology _ (0 : Fin 3))
        (isCriticalPoint_of_discreteTopology _ (1 : Fin 3)) (by simp [finFamily])
      exact absurd h1 (by decide))
    (not_isBirthDeathTime_of_discreteTopology _ _) not_isCrossingTime_finFamily_three f₀ f₁

theorem not_isFunctionPath_finFamily_abs (f₀ f₁ : Fin 2 → ℝ) :
    ¬ IsFunctionPath 𝓘(ℝ, Fin 0 → ℝ) f₀ f₁ (finFamily 2 fun t => 1 + |t - 1 / 4|) := by
  rintro ⟨hsm, -, -⟩
  have hmem : (univ : Set (Fin 2)) ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 ((1 : Fin 2), (1 / 4 : ℝ)) :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => ((1 : Fin 2), t)) (1 / 4) :=
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  have h3 := ((hsm.contMDiffAt hmem).comp (1 / 4 : ℝ) h2).mdifferentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (fun t : ℝ => 1 + |t - 1 / 4|) (1 / 4) := by
    have h5 := mdifferentiableAt_iff_differentiableAt.1 h3
    have h6 : ((fun p : Fin 2 × ℝ => finFamily 2 (fun t => 1 + |t - 1 / 4|) p.2 p.1) ∘
        fun t : ℝ => ((1 : Fin 2), t)) = fun t : ℝ => 1 + |t - 1 / 4| := by
      funext t
      simp [finFamily]
    rwa [h6] at h5
  have h7 : DifferentiableAt ℝ (fun t : ℝ => 1 + |t - 1 / 4| - 1) ((0 : ℝ) + 1 / 4) := by
    rw [zero_add]
    exact h4.sub_const 1
  have h8 := h7.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 4 : ℝ))
  have h9 : ((fun t : ℝ => 1 + |t - 1 / 4| - 1) ∘ fun u : ℝ => id u + 1 / 4) =
      fun u : ℝ => |u| := by
    funext u
    simp
  rw [h9] at h8
  exact not_differentiableAt_abs_zero h8

theorem not_isGenericMorsePath_finFamily_abs (f₀ f₁ : Fin 2 → ℝ) :
    ¬ IsGenericMorsePath 𝓘(ℝ, Fin 0 → ℝ) f₀ f₁ (finFamily 2 fun t => 1 + |t - 1 / 4|) :=
  fun h => not_isFunctionPath_finFamily_abs f₀ f₁ h.2.2.1

end Discrete

end GenericMorsePathSanity

end Manifold
