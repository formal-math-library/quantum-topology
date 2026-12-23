/-
The framed links with disjoint embedded shadows span the skein module of a fibred three-manifold.
-/
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.GeneralPosition
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.ModuleLift

/-!
# Spanning by the links which are simple over the surface

Let `p : M → F` be a fibred map from an oriented three-manifold.  Every framed link of `M` can be
moved until the shadows of its cores are regular, and the skein relation at a crossing of the
shadows expresses the links on these cores through links with fewer crossings.  By induction on
the number of crossings the classes of the framed links whose cores have disjoint embedded
shadows span the skein module.

## Main results

* `Skein.Fibred.simpleSpan`: the span of the classes of the framed links which are simple over
  the surface.
* `Skein.Fibred.coreSpan_le_simpleSpan`: the framed links on cores with regular shadows lie in
  this span.
* `Skein.Fibred.simpleSpan_eq_top`: the span is the whole skein module.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The span of the classes of the framed links which are simple over `F`. -/
def simpleSpan (o : Manifold.Orientation I M) (p : M → F) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (SkeinModule o R A) :=
  Submodule.span R {x | ∃ L : FramedLink I M, IsSimpleOver o p L ∧ x = SkeinModule.mk o R A L}

/-- The framed links whose cores have regular shadows are combinations of framed links which are
simple over `F`: induction on the number of crossings of the shadows, by the skein relation at a
crossing. -/
theorem coreSpan_le_simpleSpan [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ) :
    coreSpan o R A c ≤ simpleSpan o p R A := by
  suffices H : ∀ (k : ℕ) (n : ℕ) (c : Fin n → ℝ → M), IsCoreSystem I c →
      IsRegularOver o p c Set.univ → (crossingSet p c).ncard = k →
      coreSpan o R A c ≤ simpleSpan o p R A from H _ n c hc hreg rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hc hreg hk
    rcases (crossingSet p c).eq_empty_or_nonempty with h0 | hx
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨b, L, hb, hL, hcore, rfl⟩
      have hfun : (fun i s => b i (s, 0)) = c := funext fun i => funext fun s => hcore i s
      exact Submodule.subset_span ⟨L, ⟨n, b, hb, hL, hfun ▸ hreg, hfun ▸ h0⟩, rfl⟩
    · obtain ⟨n₀, c₀, n₁, c₁, hc₀, hr₀, hc₁, hr₁, hlt₀, hlt₁, hle⟩ :=
        exists_coreSpan_le_sup_of_crossing hp R A hc hreg hx
      exact hle.trans (sup_le (ih _ (hk ▸ hlt₀) n₀ c₀ hc₀ hr₀ rfl)
        (ih _ (hk ▸ hlt₁) n₁ c₁ hc₁ hr₁ rfl))

/-- **The framed links which are simple over the surface span the skein module.**  For a fibred
map `p : M → F` from an oriented three-manifold, the classes of the framed links whose cores
have disjoint embedded shadows span the skein module of `M`. -/
theorem simpleSpan_eq_top [T2Space M] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ) : simpleSpan o p R A = ⊤ := by
  rw [eq_top_iff, ← SkeinModule.span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨C, hC, hC0, hreg⟩ :=
    exists_isCoreFamily_isRegularOver hp (isCoreSystem_of_isBandFamily hb)
  have h1 : SkeinModule.mk o R A L ∈ coreSpan o R A (C 0) := by
    rw [hC0]
    exact mk_mem_coreSpan o R A hb hL
  rw [coreSpan_eq_of_isCoreFamily o R A hC] at h1
  exact coreSpan_le_simpleSpan hp R A (hC.2 1 (Set.right_mem_Icc.2 zero_le_one)) hreg h1

end Skein.Fibred

