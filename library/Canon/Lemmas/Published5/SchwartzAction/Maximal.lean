import Canon.Lemmas.Published5.ModuliRepresentation
import Canon.Lemmas.Published5.SchwartzAction.Representation

/-!
# The ∗-representations of the quantum moduli space

There are Schwartz spaces that are maximal among the domains of the modular double that the
operators of flips and the transports by mapping classes preserve.  They exist by Zorn's lemma: such
domains in a chain lie in one more such domain.

## Main results

* `Published5.SchwartzAction.laurentValue_eq`: the operators of functions.
* `Published5.SchwartzAction.IsInvariantDomain.exists_le_of_isChain`: chains of domains.
* `Published5.SchwartzAction.nonempty_moduliRepresentation`: existence of the ∗-representations.
-/

open Complex FareySet FareySet.IdealTriangulation FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial TensorProduct

noncomputable section

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}
  {hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)}
  {a : ∀ T, QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι →+*
    Module.End ℂ (entireVectors (W T))}

omit [DecidableEq ι] in
/-- The value of a Laurent polynomial in the coordinates of a triangulation. -/
theorem laurentValue_eq {H : Type*} [AddCommGroup H] [Module ℂ H] (b s : ℝ)
    {T : IdealTriangulation G p cusp ι} (a : T.InnerChekhovFock ℤ[T;T⁻¹] formalParameter)
    (F : (ι → ℂ) → H) : laurentValue b s a F =
      torusValue (phaseHom b) (fun v => F fun i => s * v i) (inverseHom formalParameter T a) := by
  show _ = ((basis _ _).repr (inverseHom formalParameter T a)).sum
    fun m r => phaseHom b r • F fun i => s * -(I * m i)
  rw [repr_inverseHom, Finsupp.sum_mapDomain_index (fun _ => by simp)
    fun _ _ _ => by rw [map_add, add_smul]]
  refine Finsupp.sum_congr fun k _ => ?_
  congr 2
  funext i
  simp only [AddMonoidHom.neg_apply, Pi.neg_apply, Int.cast_neg]
  change I * s * (T.innerExtend k i : ℤ) = _
  ring

/-- Invariant domains in a chain lie in one more invariant domain. -/
theorem IsInvariantDomain.exists_le_of_isChain {κ : Type*} [Nonempty κ]
    {D : κ → ∀ T, Submodule ℂ (V T)} {ρ : ∀ i T, _ →+* Module.End ℂ (D i T)}
    (h : ∀ i, IsInvariantDomain hW a (D i) (ρ i)) (hD : ∀ i j, D i ≤ D j ∨ D j ≤ D i) :
    ∃ D' ρ', IsInvariantDomain hW a D' ρ' ∧ ∀ i, D i ≤ D' := by
  choose D' ρ' hρ hR hD' using fun T => exists_of_family (fun i => ρ i T)
    (fun i => (D i T).subtype) (fun i j c x y => by
      obtain hij | hij := hD i j
      · exact (congrArg (⟪·, (y : V T)⟫_ℂ) ((h i).apply_eq (h j) x (hij T x.2) c).symm).trans
          ((h j).isStar T c ⟨x, hij T x.2⟩ y)
      · exact ((h i).isStar T c x ⟨y, hij T y.2⟩).trans
          (congrArg (⟪(x : V T), ·⟫_ℂ) ((h j).apply_eq (h i) y (hij T y.2) (star c))))
  have hle : ∀ i, D i ≤ D' := fun i T x hx => (hR T i ⟨x, hx⟩).1
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  refine ⟨D', ρ', ⟨hρ, fun T x => ?_,
    fun {w T T' R} hR => hD' T' ((D' T).comap (R : V T' →ₗ[ℂ] V T)) fun i x =>
      hle i T ((h i).flip hR x x.2),
    fun {T T' σ Φ} hT' {J} hJ => hD' T ((D' T').comap J.toLinearEquiv.toLinearMap) fun i x =>
      hle i T' ((h i).transport hT' hJ x x.2)⟩, hle⟩
  obtain ⟨hx, e⟩ := (h i₀).apply_entire T x
  obtain ⟨hx', e'⟩ := hR T i₀ ⟨x, hx⟩
  exact ⟨hx', fun c => (e' c).trans (e c)⟩

/-- **The ∗-representations of the quantum moduli space** of a surface without boundary. -/
theorem nonempty_moduliRepresentation (hħ : 0 < ħ)
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T)) :
    Nonempty (ModuliRepresentation hW) := by
  choose a ha using fun T => exists_isDoubleAction hħ.ne' (hW T)
  obtain ⟨D₀, hD₀⟩ := exists_isInvariantDomain hħ hin ha
  obtain ⟨D, -, ⟨ρ₀, h₀⟩, hD⟩ := zorn_le_nonempty₀ {D | ∃ ρ, IsInvariantDomain hW a D ρ}
    (fun c hc hcc D hD => by
      choose ρ hρ using fun i : c => hc i.2
      have : Nonempty c := ⟨⟨D, hD⟩⟩
      obtain ⟨D', ρ', h', hle⟩ := IsInvariantDomain.exists_le_of_isChain hρ
        fun i j => hcc.total i.2 j.2
      exact ⟨D', ⟨ρ', h'⟩, fun D hD => hle ⟨D, hD⟩⟩) D₀ hD₀
  obtain ⟨D', ρ, h, hρ, hle⟩ := h₀.exists_isStarRepresentation hħ hin ha
  obtain rfl := (hD ⟨ρ, h⟩ hle).antisymm hle
  exact ⟨{
    schwartzSpace := D'
    action := ρ
    isStarRepresentation := hρ
    apply_entire := fun T A b hb x F hF => by
      obtain ⟨hx, e⟩ := h.apply_entire T ⟨x, F, hF⟩
      have hF' : extendedOrbit (W T) ⟨x, F, hF⟩ = F := IsEntireOrbit.eq_extendedOrbit hF
      have hb' : inverseChart T A = inverseHom formalParameter T.1 b :=
        congrArg (inverseHom formalParameter T.1) (QuantumFunctions.chart_eq hb)
      refine ⟨hx, (e _).trans ?_, (e _).trans ?_⟩
      · rw [(ha T).apply_left, hF', hb', laurentValue_eq]
        simp
      · rw [(ha T).apply_right, hF', hb', laurentValue_eq]
    exists_flip := exists_isFlipChainOperator hħ hW hin
    flip := fun hR z => ⟨_, h.apply_flip hħ hin ha hR z⟩
    flip_comp := fun h h' => (h.comp h').exists_eq_smul hħ hin
    exists_mappingClass := fun T => exists_isMappingClassIntertwiner hħ hW hin T
    transport := fun {T T' σ Φ} hT' J hJ z => by
      obtain ⟨f, -, hfJ, hf⟩ := h.exists_apply_transport hħ hin ha hT' hJ
      exact ⟨_, fun Ψ hΨ A A' B B' hA hB => (hf Ψ hΨ A A' B B' hA hB).symm ▸ hfJ z _⟩
    projective := fun h h' h'' => ⟨by
      obtain ⟨U, hU⟩ := h.exists_linearIsometryEquiv hħ
      convert (Unitary.linearIsometryEquiv.symm U).2
      exact ContinuousLinearMap.ext hU, (h.mul hħ.ne' h').exists_eq_smul hħ hin h''⟩
    maximal := fun {E ρ'} hρ' hE hle' => by
      have hle : D' ≤ E := fun T x hx => (hle' T ⟨x, hx⟩).1
      refine (hD ⟨ρ', ⟨fun T => (hρ' T).inner_apply, fun T x => ?_, hE.1,
        fun {_ _ _ _} hT' {J} => hE.2 hT' J⟩⟩ hle).antisymm hle
      obtain ⟨hx, e⟩ := h.apply_entire T x
      obtain ⟨hx', e'⟩ := hle' T ⟨x, hx⟩
      exact ⟨hx', fun c => (e' c).trans (e c)⟩ }⟩

end Published5.SchwartzAction
