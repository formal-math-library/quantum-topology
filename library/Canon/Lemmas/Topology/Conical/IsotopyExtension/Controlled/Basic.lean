/-
Extensions of isotopies with control of the displacement.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Scale
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Step

/-!
# Controlled extensions of isotopies

Smallness is measured by neighbourhoods of the diagonal.  An isotopy is short on an open set if
all tracks that start there are close to constant, and it has a margin around a closed set if it
stands still near all points close to that set.  Extensions are controlled on a compact set if
isotopies which are short enough have solutions which move every point by little.  The bound on
the isotopy depends only on the bound asked for and on the margin, not on the isotopy or its
parameters.

## Main definitions

* `Topology.PartialFamily.ShortOn`, `Topology.PartialFamily.HasMargin`.
* `Topology.ControlledOn Y C₀ O₀`: extensions over `C₀` supported in `O₀` are controlled.
* `Topology.ControlledExtensionIn Y O`: they are so for all compact sets in `O`.

## Main results

* `Topology.ControlledOn.mono`.
* `Topology.ControlledOn.exists_flows`: the control holds at all times at once.
* `Topology.exists_nhdsSet_diagonal_comp`: small neighbourhoods of the diagonal compose to small
  ones over a compact set.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

/-- Over a compact set there is a neighbourhood of the diagonal whose square is in a given one. -/
theorem exists_nhdsSet_diagonal_comp {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {K : Set X} (hK : IsCompact K) {V : Set (X × X)} (hV : V ∈ 𝓝ˢ (diagonal X)) :
    ∃ W ∈ 𝓝ˢ (diagonal X), ∀ x ∈ K, ∀ y z, (x, y) ∈ W → (y, z) ∈ W → (x, z) ∈ V := by
  have h : ∀ x : X, ∃ M M' N : Set X, M ∈ 𝓝 x ∧ IsClosed M ∧ IsClosed M' ∧ IsOpen N ∧
      M ⊆ interior M' ∧ M' ⊆ N ∧ N ×ˢ N ⊆ V := by
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := mem_nhds_prod_iff.1 (mem_nhdsSet_iff_forall.1 hV (x, x) rfl)
    obtain ⟨N, hNsub, hN, hxN⟩ := mem_nhds_iff.1 (inter_mem ha hb)
    obtain ⟨M', hM'x, hM'c, hM'N⟩ := exists_mem_nhds_isClosed_subset (hN.mem_nhds hxN)
    obtain ⟨M, hMx, hMc, hMM'⟩ :=
      exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hM'x)
    exact ⟨M, M', N, hMx, hMc, hM'c, hN, hMM', hM'N,
      (prod_mono (fun y hy => (hNsub hy).1) fun y hy => (hNsub hy).2).trans hab⟩
  choose M M' N hM hMc hM'c hN hMM' hM'N hNV using h
  obtain ⟨t, -, hcov⟩ := hK.elim_nhds_subcover M fun x _ => hM x
  refine ⟨⋂ x ∈ t, ((M x)ᶜ ×ˢ univ ∪ univ ×ˢ interior (M' x)) ∩
    ((M' x)ᶜ ×ˢ univ ∪ univ ×ˢ N x), ?_, ?_⟩
  · refine IsOpen.mem_nhdsSet
      (isOpen_biInter_finset fun x _ => (((hMc x).isOpen_compl.prod isOpen_univ).union
        (isOpen_univ.prod isOpen_interior)).inter (((hM'c x).isOpen_compl.prod isOpen_univ).union
        (isOpen_univ.prod (hN x)))) |>.2 ?_
    rintro ⟨y, y'⟩ (rfl : y = y')
    refine mem_iInter₂.2 fun x _ => ⟨?_, ?_⟩
    · by_cases hy : y ∈ M x
      · exact Or.inr ⟨trivial, hMM' x hy⟩
      · exact Or.inl ⟨hy, trivial⟩
    · by_cases hy : y ∈ M' x
      · exact Or.inr ⟨trivial, hM'N x hy⟩
      · exact Or.inl ⟨hy, trivial⟩
  · intro a ha b c hab hbc
    obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hcov ha)
    have haM' : a ∈ M' x := interior_subset (hMM' x hax)
    have hb : b ∈ interior (M' x) :=
      ((mem_iInter₂.1 hab x hx).1.resolve_left fun h => h.1 hax).2
    exact hNV x ⟨hM'N x haM',
      ((mem_iInter₂.1 hbc x hx).2.resolve_left fun h => h.1 (interior_subset hb)).2⟩

namespace PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- Over `U` the tracks of the points of `O` up to time one are defined and `V`-short. -/
def ShortOn (H : PartialFamily (ℝ × E) Y) (U : Set E) (O : Set Y.carrier)
    (V : Set (Y.carrier × Y.carrier)) : Prop :=
  ∀ e ∈ U, ∀ y ∈ O, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((τ, e), y) ∈ H.source ∧ (y, H.fn ((τ, e), y)) ∈ V

/-- Up to time one the isotopy stands still near the points of `O` which are `V`-close to `A`
over `U`. -/
def HasMargin (H : PartialFamily (ℝ × E) Y) (U : Set E) (O : Set Y.carrier)
    (V : Set (Y.carrier × Y.carrier)) (A : Set (E × Y.carrier)) : Prop :=
  ∀ z ∈ A, z.1 ∈ U → ∀ y ∈ O, (z.2, y) ∈ V →
    ∀ᶠ w in 𝓝 (z.1, y), ∀ τ ∈ Icc (0 : ℝ) 1, H.fn ((τ, w.1), w.2) = w.2

theorem ShortOn.mono {H : PartialFamily (ℝ × E) Y} {U U' : Set E} {O O' : Set Y.carrier}
    {V V' : Set (Y.carrier × Y.carrier)} (h : H.ShortOn U O V) (hU : U' ⊆ U) (hO : O' ⊆ O)
    (hV : V ⊆ V') : H.ShortOn U' O' V' :=
  fun e he y hy τ hτ => ⟨(h e (hU he) y (hO hy) τ hτ).1, hV (h e (hU he) y (hO hy) τ hτ).2⟩

theorem HasMargin.mono {H : PartialFamily (ℝ × E) Y} {U U' : Set E} {O O' : Set Y.carrier}
    {V V' : Set (Y.carrier × Y.carrier)} {A A' : Set (E × Y.carrier)} (h : H.HasMargin U O V A)
    (hU : U' ⊆ U) (hO : O' ⊆ O) (hV : V' ⊆ V) (hA : A' ⊆ A) : H.HasMargin U' O' V' A' :=
  fun z hz hze y hy hzy => h z (hA hz) (hU hze) y (hO hy) (hV hzy)

theorem FixedNear.clamp {H : PartialFamily (ℝ × E) Y} {A : Set (E × Y.carrier)}
    (h : H.FixedNear A) : H.clamp.FixedNear A :=
  fun z hz => (h z hz).mono fun _ hw τ => hw (Real.smoothTransition τ)

/-- A solution of the isotopy with bent time solves the isotopy. -/
theorem Solves.of_clamp {H : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C W A : Set (E × Y.carrier)} (h : H.clamp.Solves Ψ C W A) : H.Solves Ψ C W A :=
  h.of_endTime (fun w hw => by
    simp only [mem_clamp_source, clamp_fn, Real.smoothTransition.one] at hw ⊢
    exact ⟨hw, True.intro⟩) fun _ he => he.clamp

end PartialFamily

open PartialFamily

/-- Extensions over `C₀` supported in `O₀` are controlled: for a margin and a bound on the
displacement there is a bound on the isotopies, the same for all parameters and isotopies. -/
def ControlledOn (Y : ConicallySmoothStratifiedSpace) (C₀ O₀ : Set Y.carrier) : Prop :=
  ∀ Vρ ∈ 𝓝ˢ (diagonal Y.carrier), ∀ Vε ∈ 𝓝ˢ (diagonal Y.carrier),
    ∃ Vδ ∈ 𝓝ˢ (diagonal Y.carrier), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (H : PartialFamily (ℝ × E) Y) (U : Set E)
      (C A : Set (E × Y.carrier)), H.StartsAtId → IsOpen U → H.ShortOn U O₀ Vδ → IsCompact C →
        C ⊆ U ×ˢ C₀ → IsClosed A → H.FixedNear A → H.HasMargin U O₀ Vρ A →
          ∃ Ψ, H.Solves Ψ C (univ ×ˢ O₀) A ∧ ∀ z, (z.2, Ψ.fn z) ∈ Vε

/-- Extensions over compact subsets of `O` are controlled. -/
def ControlledExtensionIn (Y : ConicallySmoothStratifiedSpace) (O : Set Y.carrier) : Prop :=
  ∀ C₀ O₀ : Set Y.carrier, IsCompact C₀ → IsOpen O₀ → C₀ ⊆ O₀ → IsCompact (closure O₀) →
    closure O₀ ⊆ O → ControlledOn Y C₀ O₀

variable {Y : ConicallySmoothStratifiedSpace}

theorem ControlledOn.mono {C₀ C₀' O₀ O₀' : Set Y.carrier} (h : ControlledOn Y C₀ O₀)
    (hC : C₀' ⊆ C₀) (hO : O₀ ⊆ O₀') : ControlledOn Y C₀' O₀' := by
  intro Vρ hρ Vε hε
  obtain ⟨Vδ, hδ, hsol⟩ := h Vρ hρ Vε hε
  refine ⟨Vδ, hδ, fun E _ _ _ H U C A hH hU hsh hC' hCU hA hHA hm => ?_⟩
  obtain ⟨Ψ, hΨ, hΨε⟩ := hsol E H U C A hH hU (hsh.mono subset_rfl hO subset_rfl) hC'
    (hCU.trans (prod_mono_right hC)) hA hHA (hm.mono subset_rfl hO subset_rfl subset_rfl)
  exact ⟨Ψ, hΨ.mono subset_rfl (prod_mono_right hO) subset_rfl, hΨε⟩

theorem controlledOn_empty (O₀ : Set Y.carrier) : ControlledOn Y ∅ O₀ := by
  refine fun Vρ _ Vε hε => ⟨univ, univ_mem, fun E _ _ _ H U C A _ _ _ _ hC _ _ _ =>
    ⟨PartialFamily.refl E Y, ?_, fun z => subset_of_mem_nhdsSet hε rfl⟩⟩
  rw [subset_empty_iff.1 (hC.trans (prod_empty).subset)]
  exact solves_empty H _ _

/-- Controlled extensions can be made at all times at once. -/
theorem ControlledOn.exists_flows {C₀ O₀ : Set Y.carrier} (h : ControlledOn Y C₀ O₀)
    {Vρ Vε : Set (Y.carrier × Y.carrier)} (hρ : Vρ ∈ 𝓝ˢ (diagonal Y.carrier))
    (hε : Vε ∈ 𝓝ˢ (diagonal Y.carrier)) :
    ∃ Vδ ∈ 𝓝ˢ (diagonal Y.carrier), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (H : PartialFamily (ℝ × E) Y) (U : Set E)
      (C A : Set (E × Y.carrier)), H.StartsAtId → IsOpen U → H.ShortOn U O₀ Vδ → IsCompact C →
        C ⊆ U ×ˢ C₀ → IsClosed A → H.clamp.FixedNear A → H.HasMargin U O₀ Vρ A →
          ∃ Φ, H.clamp.Flows Φ C (univ ×ˢ O₀) A ∧ ∀ w, (w.2, Φ.fn w) ∈ Vε := by
  obtain ⟨Vδ, hδ, hsol⟩ := h Vρ hρ Vε hε
  refine ⟨Vδ, hδ, fun E _ _ _ H U C A hH hU hsh hC hCU hA hHA hm => ?_⟩
  have hm' : H.clamp.mulTime.HasMargin (univ ×ˢ U) O₀ Vρ ((fun w => (w.1.2, w.2)) ⁻¹' A) := by
    intro z hz hzU y hy hzy
    have hc : Tendsto (fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (𝓝 (z.1, y))
        (𝓝 (z.1.2, y)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    refine (hc.eventually (hm _ hz hzU.2 y hy hzy)).mono fun w hw τ _ => ?_
    simpa [PartialFamily.mulTime] using
      hw _ ⟨Real.smoothTransition.nonneg (τ * w.1.1), Real.smoothTransition.le_one (τ * w.1.1)⟩
  obtain ⟨Φ, hΦ, hΦε⟩ := hsol (ℝ × E) H.clamp.mulTime (univ ×ˢ U) (timeProd C)
    ((fun w => (w.1.2, w.2)) ⁻¹' A) hH.clamp.mulTime (isOpen_univ.prod hU)
    (fun p hp y hy τ _ => by
      simpa [PartialFamily.mulTime, mem_pullback_source] using hsh p.2 hp.2 y hy _
        ⟨Real.smoothTransition.nonneg (τ * p.1), Real.smoothTransition.le_one (τ * p.1)⟩)
    (isCompact_timeProd hC) (by
      rintro _ ⟨⟨σ, z⟩, ⟨-, hz⟩, rfl⟩
      exact ⟨⟨trivial, (hCU hz).1⟩, (hCU hz).2⟩)
    (hA.preimage (f := fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (by fun_prop))
    hHA.mulTime hm'
  exact ⟨Φ, Solves.flows hH.clamp
    (hΦ.mono subset_rfl (fun w hw => ⟨trivial, hw.2⟩) subset_rfl), hΦε⟩

end Topology
