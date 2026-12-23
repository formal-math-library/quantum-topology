/-
The boundary of a thickened surface, diffeomorphisms and isotopies of thickened surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Virtual.StableEquivalence

/-!
# The two boundary surfaces of a thickened surface, and ambient isotopies

The boundary of the thickened surface `S × [0, 1]` of a link in a thickened surface consists of
the lower boundary surface `S × 0` and the upper boundary surface `S × 1`.  A diffeomorphism of
thickened surfaces carries boundary to boundary; if it carries the lower boundary surface onto the
lower one, then it carries the upper boundary surface onto the upper one, and conversely.

A smooth isotopy of a thickened surface which starts at the identity consists of diffeomorphisms
which preserve the orientation and keep each boundary surface in place.  Hence its end is an
isomorphism of pairs from a link onto the moved link.  The orientation is followed along the
isotopy: for a jointly `C¹` family of maps, preserving orientation at a fixed point is an open
condition on the parameter.
-/

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem Orientation.PreservesAt.eventually_param_aux [FiniteDimensional ℝ E]
    {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family_aux [FiniteDimensional ℝ E]
    {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hopen : ∀ o'' : Orientation I' M', IsOpen {s : ℝ | o.PreservesAt o'' (f s) x₀} := by
    intro o''
    rw [isOpen_iff_mem_nhds]
    intro s hs
    exact Orientation.PreservesAt.eventually_param_aux (hf s) hs
  by_contra hcon
  have hneg : o.PreservesAt (-o') (f t) x₀ :=
    (Orientation.preservesAt_or_neg o o' (hbij t)).resolve_left hcon
  have hcover : (Set.univ : Set ℝ) ⊆ {s | o.PreservesAt o' (f s) x₀} ∪
      {s | o.PreservesAt (-o') (f s) x₀} := fun s _ =>
    Orientation.preservesAt_or_neg o o' (hbij s)
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_univ _ _ (hopen o') (hopen (-o')) hcover
    ⟨t₀, trivial, h₀⟩ ⟨t, trivial, hneg⟩
  exact hz1.not_neg hz2

end Manifold

namespace Virtual

namespace SurfaceLink

/-- The boundary of a thickened surface consists of the two boundary surfaces `S × 0` and
`S × 1`. -/
theorem boundary_thickened (P : SurfaceLink) :
    (P.model.prod (𝓡∂ 1)).boundary (P.S × unitInterval) = Set.univ ×ˢ {0, 1} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  rfl

/-- A diffeomorphism of thickened surfaces carries boundary points to boundary points and
interior points to interior points. -/
theorem snd_diffeomorph_mem_iff {P Q : SurfaceLink}
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (p : P.S × unitInterval) :
    (Φ p).2 = 0 ∨ (Φ p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h := Φ.preimage_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [boundary_thickened, boundary_thickened] at h
  have h1 := Set.ext_iff.1 h p
  simpa using h1

/-- A diffeomorphism of thickened surfaces which carries the lower boundary surface onto the
lower boundary surface carries the upper one onto the upper one, and conversely. -/
theorem lower_iff_upper {P Q : SurfaceLink}
    (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval)) :
    (∀ p, (Φ p).2 = 0 ↔ p.2 = 0) ↔ ∀ p, (Φ p).2 = 1 ↔ p.2 = 1 := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  constructor
  · intro h p
    have hp := snd_diffeomorph_mem_iff Φ p
    constructor
    · intro h1
      rcases hp.1 (Or.inr h1) with h2 | h2
      · exact absurd (((h p).2 h2).symm.trans h1) h01
      · exact h2
    · intro h1
      rcases hp.2 (Or.inr h1) with h2 | h2
      · exact absurd (((h p).1 h2).symm.trans h1) h01
      · exact h2
  · intro h p
    have hp := snd_diffeomorph_mem_iff Φ p
    constructor
    · intro h1
      rcases hp.1 (Or.inl h1) with h2 | h2
      · exact h2
      · exact absurd (h1.symm.trans ((h p).2 h2)) h01
    · intro h1
      rcases hp.2 (Or.inl h1) with h2 | h2
      · exact h2
      · exact absurd (h1.symm.trans ((h p).1 h2)) h01

variable (P : SurfaceLink)
  (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
    (P.S × unitInterval))

/-- The diffeomorphisms of a smooth isotopy of a thickened surface which starts at the identity
preserve the orientation of the thickened surface. -/
theorem preserves_of_isotopy
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞) (t : ℝ) :
    P.thickenedOrientation.Preserves P.thickenedOrientation (ψ t) := by
  intro p
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Manifold.Orientation.PreservesAt.of_family_aux (f := fun s => ψ s) (t₀ := 0)
    (fun s => ?_) (fun s => ?_) ?_ t
  · exact (hψ.of_le (by simp)).contMDiffAt
  · exact (((ψ s).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv hn0).bijective
  · rw [h0]
    exact Manifold.Orientation.preserves_diffeomorph_refl _ p

/-- The diffeomorphisms of an isotopy of a thickened surface which starts at the identity keep
every point of the two boundary surfaces at its level. -/
theorem snd_isotopy_eq
    (hψ : Continuous (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    {p : P.S × unitInterval} (hp : p.2 = 0 ∨ p.2 = 1) (t : ℝ) : (ψ t p).2 = p.2 := by
  have hg : Continuous fun s : ℝ => (ψ s p).2 :=
    continuous_snd.comp (hψ.comp (Continuous.prodMk_left p))
  have h01 : ∀ s, (ψ s p).2 = 0 ∨ (ψ s p).2 = 1 := fun s =>
    (snd_diffeomorph_mem_iff (ψ s) p).2 hp
  have hne : (0 : unitInterval) ≠ 1 := zero_ne_one
  have hclopen : IsClopen {s : ℝ | (ψ s p).2 = 0} := by
    refine ⟨isClosed_eq hg continuous_const, ?_⟩
    have h1 : {s : ℝ | (ψ s p).2 = 0} = {s : ℝ | (ψ s p).2 = 1}ᶜ := by
      ext s
      constructor
      · intro hs hs'
        exact hne ((show (ψ s p).2 = 0 from hs).symm.trans hs')
      · intro hs
        exact (h01 s).resolve_right hs
    rw [h1]
    exact (isClosed_eq hg continuous_const).isOpen_compl
  have h00 : (ψ 0 p).2 = p.2 := by rw [h0]; rfl
  rcases isClopen_iff.1 hclopen with h | h
  · have h1 : ∀ s, (ψ s p).2 = 1 := fun s =>
      (h01 s).resolve_left fun hs => (Set.eq_empty_iff_forall_notMem.1 h s) hs
    rw [h1 t, ← h00, h1 0]
  · have h1 : ∀ s, (ψ s p).2 = 0 := fun s => by
      have : s ∈ {s : ℝ | (ψ s p).2 = 0} := by rw [h]; trivial
      exact this
    rw [h1 t, ← h00, h1 0]

/-- The diffeomorphisms of an isotopy of a thickened surface which starts at the identity carry
the lower boundary surface onto itself. -/
theorem lower_of_isotopy
    (hψ : Continuous (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞) (t : ℝ)
    (p : P.S × unitInterval) : (ψ t p).2 = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    rcases (snd_diffeomorph_mem_iff (ψ t) p).1 (Or.inl h) with hp | hp
    · exact hp
    · have h1 := snd_isotopy_eq P ψ hψ h0 (Or.inr hp) t
      exact absurd (h.symm.trans (h1.trans hp)) zero_ne_one
  · intro hp
    exact (snd_isotopy_eq P ψ hψ h0 (Or.inl hp) t).trans hp

end SurfaceLink

end Virtual
