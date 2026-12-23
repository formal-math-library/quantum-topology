import Canon.NumberTheory.Automorphic.TraceFormula.ArchimedeanPaleyWiener
import Canon.NumberTheory.Automorphic.TraceFormula.Cuspidal
import Canon.NumberTheory.Automorphic.TraceFormula.FineSpectral

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TraceFormula

variable {W h : Type*} [Group W] [Fintype W] [MulAction W h] [MeasurableSpace h]

variable (W) in
/-- The symmetrized Dirac measure `α_H = |W|⁻¹ Σ_{s ∈ W} δ_{s⁻¹H}` on `𝔥₁`.
See more: arthur-intro-trace-formula, p. 121, prose.
Catalogue: nt-con-symmetrized-dirac-measure-alpha-h. -/
def symmetrizedDirac (H : h) : Measure h :=
  (Fintype.card W : ℝ≥0∞)⁻¹ • ∑ s : W, Measure.dirac (s⁻¹ • H)

section Multiplier

variable {E HE : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HE]
  (𝓜 : ModelWithCorners ℝ E HE) {X Y : Type*} [Group X] [TopologicalSpace X] [ChartedSpace HE X]
  [Group Y] [TopologicalSpace Y] (K : Subgroup X) (L : Subgroup Y)

/-- The Hecke algebra `H(G(𝔸))`: the functions in `C_c^∞(G(𝔸))` on `G(𝔸) = G(F_∞) × G(𝔸^∞)` that are
finite under `K = K_∞ × K_fin` from both sides.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 118.
Catalogue: nt-con-the-multiplier-action-f-f-on-the-global-hecke-algebra-h-g. -/
def adelicHeckeAlgebra : Submodule ℂ (X × Y → ℂ) :=
  (adelicSmoothCompactSupport 𝓜 X Y).kFinite (K.prod L)

variable {𝓜 K L}

/-- The slices `f(·, y)` of a function in `H(G(𝔸))` lie in `H(G(F_∞))`. -/
theorem adelicHeckeAlgebra.slice_mem [T2Space X] {f : X × Y → ℂ}
    (hf : f ∈ adelicHeckeAlgebra 𝓜 K L) (y : Y) :
    (fun x => f (x, y)) ∈ archimedeanHeckeAlgebra 𝓜 X K := by
  obtain ⟨⟨hc, hs, -⟩, hfin⟩ := hf
  refine ⟨⟨hs y, ?_⟩, ?_⟩
  · refine HasCompactSupport.intro (hc.isCompact.image continuous_fst) fun x hx => ?_
    by_contra h
    exact hx ⟨(x, y), subset_tsupport f h, rfl⟩
  · let ρ : (X × Y → ℂ) →ₗ[ℂ] X → ℂ := LinearMap.funLeft ℂ ℂ fun x => (x, y)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.map ρ (Submodule.span ℂ (Set.range
      fun k : K.prod L × K.prod L => fun x => f (k.1 * x * k.2)))) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_map.2 ⟨_, Submodule.subset_span ⟨(⟨(k.1, 1), k.1.2, L.one_mem⟩,
      ⟨(k.2, 1), k.2.2, L.one_mem⟩), rfl⟩, ?_⟩
    funext x
    change f (((k.1 : X), (1 : Y)) * (x, y) * ((k.2 : X), (1 : Y))) = _
    simp

/-- A function in `H(G(𝔸))` has only finitely many slices `f(·, y)`. -/
theorem adelicHeckeAlgebra.finite_range_slice [IsTopologicalGroup Y] {f : X × Y → ℂ}
    (hf : f ∈ adelicHeckeAlgebra 𝓜 K L) : (Set.range fun y x => f (x, y)).Finite := by
  obtain ⟨⟨hc, -, U, hU, hfU⟩, -⟩ := hf
  obtain ⟨t, -, ht⟩ := (hc.isCompact.image continuous_snd).elim_nhds_subcover
    (fun y => (y * ·) '' U) fun y _ => by
      simpa using (Homeomorph.mulLeft y).isOpenMap.image_mem_nhds hU
  refine ((t.finite_toSet.image fun y x => f (x, y)).insert 0).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases h : (fun x => f (x, y)) = 0
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    obtain ⟨y', hy', u, hu, rfl⟩ := Set.mem_iUnion₂.1 (ht ⟨(x, y), subset_tsupport f hx, rfl⟩)
    exact Or.inr ⟨y', hy', funext fun x => (hfU x y' u hu).symm⟩

/-- A linear operator `T` of `H(G(F_∞))` acts on the archimedean component of `f ∈ H(G(𝔸))`: the
slices `f(·, y)` go to `T f(·, y)`. -/
def adelicHeckeAlgebra.act [T2Space X]
    (T : archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] archimedeanHeckeAlgebra 𝓜 X K)
    (f : adelicHeckeAlgebra 𝓜 K L) : X × Y → ℂ :=
  fun z => (T ⟨fun x => f.1 (x, z.2), adelicHeckeAlgebra.slice_mem f.2 z.2⟩).1 z.1

/-- The result lies in `H(G(𝔸))` again. -/
theorem adelicHeckeAlgebra.act_mem [T2Space X] [IsTopologicalGroup Y]
    (T : archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] archimedeanHeckeAlgebra 𝓜 X K)
    (f : adelicHeckeAlgebra 𝓜 K L) : adelicHeckeAlgebra.act T f ∈ adelicHeckeAlgebra 𝓜 K L := by
  let s : Y → archimedeanHeckeAlgebra 𝓜 X K := fun y =>
    ⟨fun x => f.1 (x, y), adelicHeckeAlgebra.slice_mem f.2 y⟩
  have hs : (Set.range s).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    rw [← Set.range_comp]
    exact adelicHeckeAlgebra.finite_range_slice f.2
  refine ⟨⟨?_, fun y => (T (s y)).2.1.1, ?_⟩, ?_⟩
  · have hK : IsCompact ((⋃ g ∈ Set.range s, tsupport (T g).1) ×ˢ (Prod.snd '' tsupport f.1)) :=
      (hs.isCompact_biUnion fun g _ => (T g).2.1.2.isCompact).prod
        (f.2.1.1.isCompact.image continuous_snd)
    refine HasCompactSupport.intro hK fun z hz => ?_
    by_contra h
    refine hz ⟨Set.mem_biUnion (Set.mem_range_self z.2) (subset_tsupport _ h), ?_⟩
    by_contra h2
    have h0 : s z.2 = 0 := Subtype.ext (funext fun x => by
      by_contra h3
      exact h2 ⟨(x, z.2), subset_tsupport f.1 h3, rfl⟩)
    refine h ?_
    change (T (s z.2)).1 z.1 = 0
    rw [h0, map_zero]
    rfl
  · obtain ⟨U, hU, hfU⟩ := f.2.1.2.2
    refine ⟨U, hU, fun x y u hu => ?_⟩
    change (T (s (y * u))).1 x = (T (s y)).1 x
    rw [show s (y * u) = s y from Subtype.ext (funext fun x => hfU x y u hu)]
  · -- the slices span a finite-dimensional space, and so do the translates of their images
    let A : Submodule ℂ (archimedeanHeckeAlgebra 𝓜 X K) := Submodule.span ℂ (Set.range s)
    let B : Submodule ℂ (X → ℂ) := ⨆ g ∈ Set.range s, Submodule.span ℂ
      (Set.range fun k : K × K => fun x => (T g).1 (k.1 * x * k.2))
    have : FiniteDimensional ℂ A := FiniteDimensional.span_of_finite ℂ hs
    have : FiniteDimensional ℂ B := by
      have := hs.to_subtype
      have h (g : Set.range s) := (T g.1).2.2
      rw [show B = ⨆ g : Set.range s, Submodule.span ℂ (Set.range fun k : K × K => fun x =>
        (T g.1).1 (k.1 * x * k.2)) from iSup_subtype'.trans rfl]
      exact Submodule.finiteDimensional_iSup _
    let β : (A →ₗ[ℂ] B) →ₗ[ℂ] (Y → A) →ₗ[ℂ] X × Y → ℂ := LinearMap.mk₂ ℂ
      (fun Φ φ z => (Φ (φ z.2)).1 z.1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun Φ φ φ' => funext fun z => by simp) (fun c Φ φ => funext fun z => by simp)
    let F : Submodule ℂ (Y → A) := Submodule.span ℂ (Set.range fun l : L × L => fun y =>
      ⟨s (l.1 * y * l.2), Submodule.subset_span (Set.mem_range_self _)⟩)
    have hF : F.FG := by
      let ev : (Y → A) →ₗ[ℂ] X × Y → ℂ :=
        { toFun := fun φ z => (φ z.2).1.1 z.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have := f.2.2
      refine Submodule.fg_of_fg_map_injective ev (fun φ φ' h => funext fun y => Subtype.ext
        (Subtype.ext (funext fun x => congrFun h (x, y)))) (Module.Finite.iff_fg.1
          (Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range
            fun k : K.prod L × K.prod L => fun x => f.1 (k.1 * x * k.2))) ?_))
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(⟨(1, l.1), K.one_mem, l.1.2⟩,
        ⟨(1, l.2), K.one_mem, l.2.2⟩), ?_⟩
      funext z
      change f.1 (((1 : X), (l.1 : Y)) * z * ((1 : X), (l.2 : Y))) = f.1 (z.1, l.1 * z.2 * l.2)
      exact congrArg f.1 (Prod.ext (by simp) (by simp))
    have hle : Submodule.span ℂ (Set.range fun k : K.prod L × K.prod L => fun x =>
        adelicHeckeAlgebra.act T f (k.1 * x * k.2)) ≤ Submodule.map₂ β ⊤ F := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      let τ : archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] X → ℂ :=
        LinearMap.funLeft ℂ ℂ (fun x => k.1.1.1 * x * k.2.1.1) ∘ₗ Submodule.subtype _ ∘ₗ T
      have hA : A ≤ B.comap τ := by
        rw [Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        exact Submodule.mem_iSup_of_mem (s y) (Submodule.mem_iSup_of_mem (Set.mem_range_self y)
          (Submodule.subset_span ⟨(⟨k.1.1.1, k.1.2.1⟩, ⟨k.2.1.1, k.2.2.1⟩), rfl⟩))
      have hk : (fun y => ⟨s (k.1.1.2 * y * k.2.1.2),
          Submodule.subset_span (Set.mem_range_self _)⟩ : Y → A) ∈ F :=
        Submodule.subset_span ⟨(⟨k.1.1.2, k.1.2.2⟩, ⟨k.2.1.2, k.2.2.2⟩), rfl⟩
      exact Submodule.apply_mem_map₂ β (m := (τ.domRestrict A).codRestrict B fun a => hA a.2)
        Submodule.mem_top hk
    have : Module.Free ℂ A := Module.Free.of_divisionRing ℂ A
    have : Module.Finite ℂ (A →ₗ[ℂ] B) := Module.Finite.linearMap ℂ ℂ A B
    have := Module.Finite.iff_fg.2 (Submodule.FG.map₂ β Module.Finite.fg_top hF)
    exact Submodule.finiteDimensional_of_le hle

variable {Rep N : Type*} {V : Rep → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]

variable (𝓜 K) in
/-- An archimedean multiplier for `α̂` (Theorem 20.4): a linear operator `g ↦ g_α` of the Hecke
algebra `H(G(F_∞))` (`X = G(F_∞)`, `K = K_∞`) with `π_p(g_α) = α̂(ν_p) π_p(g)` for all irreducible
representations `π_p` of `G(F_∞)` (`R p = π_p(·)`, `ν p` its infinitesimal character). By `hR` these
tell the functions in `H(G(F_∞))` apart, so `α̂` determines the multiplier.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-multiplier-action-f-f-on-the-global-hecke-algebra-h-g. -/
structure ArchimedeanMultiplier
    (R : ∀ p, archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] Module.End ℂ (V p))
    (hR : ∀ g, (∀ p, R p g = 0) → g = 0) (ν : Rep → N) (αHat : N → ℂ) where
  /-- The operator `g ↦ g_α`. -/
  toLinearMap : archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] archimedeanHeckeAlgebra 𝓜 X K
  /-- `π_p(g_α) = α̂(ν_p) π_p(g)`. -/
  spectral : ∀ p g, R p (toLinearMap g) = αHat (ν p) • R p g

variable {R : ∀ p, archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] Module.End ℂ (V p)}
  {hR : ∀ g, (∀ p, R p g = 0) → g = 0}

/-- There is at most one multiplier for `α̂`. -/
instance {ν : Rep → N} {αHat : N → ℂ} : Subsingleton (ArchimedeanMultiplier 𝓜 K R hR ν αHat) :=
  ⟨fun ⟨S, hS⟩ ⟨T, hT⟩ => by
    obtain rfl : S = T := LinearMap.ext fun g =>
      sub_eq_zero.1 (hR _ fun p => by rw [map_sub, hS, hT, sub_self])
    rfl⟩

variable [T2Space X] [IsTopologicalGroup Y]

/-- `f_α` for `f ∈ H(G(𝔸))`, `G(𝔸) = G(F_∞) × G(𝔸^∞)`: `α` acts on the archimedean component,
`f_α(x_∞, x^∞) = (f(·, x^∞))_α(x_∞)`.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-multiplier-action-f-f-on-the-global-hecke-algebra-h-g. -/
def ArchimedeanMultiplier.globalAction {ν : Rep → N} {αHat : N → ℂ}
    (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat) :
    adelicHeckeAlgebra 𝓜 K L →ₗ[ℂ] adelicHeckeAlgebra 𝓜 K L where
  toFun f := ⟨adelicHeckeAlgebra.act m.toLinearMap f, adelicHeckeAlgebra.act_mem _ f⟩
  map_add' f g := Subtype.ext (funext fun z => congrFun (congrArg Subtype.val (map_add m.toLinearMap
    ⟨fun x => f.1 (x, z.2), adelicHeckeAlgebra.slice_mem f.2 z.2⟩
    ⟨fun x => g.1 (x, z.2), adelicHeckeAlgebra.slice_mem g.2 z.2⟩)) z.1)
  map_smul' c f := Subtype.ext (funext fun z => congrFun (congrArg Subtype.val
    (map_smul m.toLinearMap c ⟨fun x => f.1 (x, z.2), adelicHeckeAlgebra.slice_mem f.2 z.2⟩)) z.1)

variable (𝓜 K L) in
/-- The restriction of the functions in `H(G(𝔸))` to `A₁ = G(𝔸)¹`. Its range is `H(G)`, the Hecke
algebra of `G(𝔸)¹`. -/
def adelicHeckeAlgebra.restrict (A₁ : Subgroup (X × Y)) :
    adelicHeckeAlgebra 𝓜 K L →ₗ[ℂ] A₁ → ℂ :=
  LinearMap.funLeft ℂ ℂ ((↑) : A₁ → X × Y) ∘ₗ Submodule.subtype _

/-- `f_α` for `f ∈ H(G) = H(G(𝔸)¹)` (`A₁ = G(𝔸)¹`): the restriction of `F_α` for any `F ∈ H(G(𝔸))`
that restricts to `f`. By `hA₁` (Arthur's consequence of `α ∈ E(𝔥₁)^W`) it depends on `f` alone.
See more: arthur-intro-trace-formula, §20, p. 119, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 119.
Catalogue: nt-con-the-multiplier-action-f-f-on-the-global-hecke-algebra-h-g. -/
def ArchimedeanMultiplier.heckeAction {ν : Rep → N} {αHat : N → ℂ}
    (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat) (A₁ : Subgroup (X × Y))
    (hA₁ : ∀ F : adelicHeckeAlgebra 𝓜 K L, adelicHeckeAlgebra.restrict 𝓜 K L A₁ F = 0 →
      adelicHeckeAlgebra.restrict 𝓜 K L A₁ (m.globalAction F) = 0) :
    LinearMap.range (adelicHeckeAlgebra.restrict 𝓜 K L A₁) →ₗ[ℂ]
      LinearMap.range (adelicHeckeAlgebra.restrict 𝓜 K L A₁) :=
  (LinearMap.ker (adelicHeckeAlgebra.restrict 𝓜 K L A₁)).liftQ
      ((adelicHeckeAlgebra.restrict 𝓜 K L A₁).rangeRestrict ∘ₗ m.globalAction)
      (fun F hF => Subtype.ext (hA₁ F hF)) ∘ₗ
    (adelicHeckeAlgebra.restrict 𝓜 K L A₁).quotKerEquivRange.symm.toLinearMap

variable (W) [AddCommGroup h] [Module ℝ h] in
/-- `p^T(H,f) = J^T_χ(f_{α_H})`: `J f = J^T_χ(f)`, `m H` the multiplier for
`α̂_H(ν) = ∫ e^{ν(x)} dα_H(x)`.
See more: arthur-intro-trace-formula, p. 121, prose.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 121.
Catalogue: nt-con-the-function-p-t-h-f. -/
def diracMultiplierTerm {ν : Rep → h →ₗ[ℝ] ℂ}
    (m : ∀ H : h, ArchimedeanMultiplier 𝓜 K R hR ν
      (fun l => ∫ x, Complex.exp (l x) ∂symmetrizedDirac W H))
    (J : adelicHeckeAlgebra 𝓜 K L → ℂ) (H : h) (f : adelicHeckeAlgebra 𝓜 K L) : ℂ :=
  J ((m H).globalAction f)

end Multiplier

/-- `a^T ∼ b^T`: `a^T − b^T → 0` as `T → ∞` in every cone `𝔞^r_{P₀} = {T | d_{P₀}(T) ≥ r‖T‖}`,
`r > 0`, `d_{P₀}(T) = min_{α ∈ Δ₀} α(T)` (`α i`, `i ∈ ι`).
See more: arthur-intro-trace-formula, p. 126, prose.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 126.
Catalogue: nt-not-asymptotic-equivalence-a-t-b-t. -/
def ConeAsymptoticEquivalent {ι 𝔞 : Type*} [NormedAddCommGroup 𝔞] [NormedSpace ℝ 𝔞]
    (α : ι → 𝔞 →L[ℝ] ℝ) (a b : 𝔞 → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    Tendsto (a - b) (Bornology.cobounded 𝔞 ⊓ 𝓟 {T | ∀ i, r * ‖T‖ ≤ α i T}) (𝓝 0)

/-- `P^T(B,f) = Σ_{Γ ∈ E} ∫_{𝔥₁} p^T_Γ(H,f) β(H) dH` (`p Γ = p^T_Γ(·,f)`), `β` the transform of
`B`: `B(iλ) = ∫ e^{iλ(H)} β(H) dH` (`hβ`). For one class, `∫ p^T(H,f) β(H) dH`.
See more: arthur-intro-trace-formula, p. 122, prose (generalised p. 126).
Catalogue: nt-con-the-polynomial-p-t-b-f. -/
def finePolynomial {E 𝔥 : Type*} [Fintype E] [AddCommGroup 𝔥] [Module ℝ 𝔥] [MeasurableSpace 𝔥]
    (dH : Measure 𝔥) (p : E → 𝔥 → ℂ) (B : (𝔥 →ₗ[ℝ] ℝ) → ℂ) (β : 𝔥 → ℂ)
    (_hβ : ∀ l, B l = ∫ H, Complex.exp (Complex.I * l H) * β H ∂dH) : ℂ :=
  ∑ Γ, ∫ H, p Γ H * β H ∂dH

open Classical in
/-- `ψ^T_Γ(H,f) = |W|⁻¹ Σ_{(P,π,s) ∈ Γ} e^{iY_π(s⁻¹H)} ψ^T_π(s⁻¹H,f)` over the triples `i`
with `⟦i⟧ = Γ` (`x i = sX_π`), `s i` the `s`, `Y i = Y_π`, `ψ i = ψ^T_π(·,f)`.
See more: arthur-intro-trace-formula, p. 121, prose.
See more: clay-harmonic-analysis-trace-formula, §20, unnumbered, p. 121.
Catalogue: nt-con-the-function-psi-gamma-t-h-f. -/
def classTruncatedTransform {I X' 𝔥 : Type*} [Fintype I] [NormedAddCommGroup 𝔥]
    [InnerProductSpace ℝ 𝔥] [MulAction W 𝔥] (x : I → X') (s : I → W) (Y : I → 𝔥)
    (ψ : I → 𝔥 → ℂ) (Γ : Quotient (Setoid.ker x)) (H : 𝔥) : ℂ :=
  (Fintype.card W : ℂ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk _ i = Γ),
    Complex.exp (Complex.I * inner ℝ (Y i) ((s i)⁻¹ • H)) * ψ i ((s i)⁻¹ • H)

/-- `H_Γ ∈ 𝔥₁` with `(H_Γ, H) = X_Γ(H)` for every `H` (Riesz, the chosen inner product).
See more: arthur-intro-trace-formula, p. 124-125, prose.
Catalogue: nt-con-the-point-h-gamma-dual-to-the-exponent-x-gamma. -/
def exponentDualPoint {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥] [CompleteSpace 𝔥]
    (XΓ : 𝔥 →L[ℝ] ℝ) : 𝔥 :=
  (InnerProductSpace.toDual ℝ 𝔥).symm XΓ

/-- `Y_Q(T)`: the projection (`proj : 𝔞₀ → 𝔞_M`) of `t⁻¹(T − T₀) + T₀`, `Q = w_t⁻¹ P₁ w_t`.
See more: arthur-intro-trace-formula, p. 128, prose.
See more: clay-harmonic-analysis-trace-formula, §21, unnumbered, p. 128.
Catalogue: nt-con-the-point-y-q-t. -/
def truncationPoint {𝔞 𝔞M : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] [AddCommGroup 𝔞M] [Module ℝ 𝔞M]
    (proj : 𝔞 →ₗ[ℝ] 𝔞M) (t : 𝔞 ≃ₗ[ℝ] 𝔞) (T₀ T : 𝔞) : 𝔞M :=
  proj (t.symm (T - T₀) + T₀)

end TraceFormula

namespace AutomorphicForm

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- `f^0(x) = ∫_{A_G} f(ax) da_G`.
See more: getz-hahn, eq. (12.10.4), second formula; restated §12.11.
Catalogue: nt-con-truncation-f-0-x. -/
def centralAverage (A : Subgroup G) (da : Measure A) (f : G → ℂ) (x : G) : ℂ :=
  ∫ a, f (a * x) ∂da

variable [TopologicalSpace G] [BorelSpace G] (Γ A : Subgroup G)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A)))) (𝒩 : Set (Subgroup G))
  (μN : ∀ N : Subgroup G, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (hμN : ∀ N ∈ 𝒩, IsConstantTermMeasure Γ N (μN N)) (ν : Measure G) [ν.IsHaarMeasure]

/-- `f` has purely cuspidal image: `R(f)` maps `L²(G(F) A_G \ G(𝔸_F))` into `L²₀`.
See more: getz-hahn, §12.6, prose.
Catalogue: nt-con-functions-with-purely-cuspidal-image-lindenstrauss-venkatesh. -/
def HasCuspidalImage (μA : Measure (Quotient (QuotientGroup.rightRel A)))
    (f : Quotient (QuotientGroup.rightRel A) → ℂ) : Prop :=
  ∀ φ ∈ automorphicL2 Γ A μ, quotientConvolution A μA f φ ∈ cuspidalL2 Γ A μ 𝒩 μN hμN ν

end AutomorphicForm
