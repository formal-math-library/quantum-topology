/-
A two-colouring of a surface minus finitely many points and a compact set extends over the
points.
-/
import Canon.Lemmas.Surface.PuncturedFiniteType

/-!
# Filling the punctures under a two-colouring

Let `U` be an open subset of a Hausdorff surface `S` with finite complement, `C` a compact subset
of `U`, and `ε` a function on `U` that is continuous off `C` with the values `1` and `-1` there.
A point `x` outside `U` has a neighbourhood that misses `C` and the other points outside `U` and
stays preconnected when `x` is removed, so `ε` is constant on that punctured neighbourhood; giving
`x` this constant extends `ε` to a function on `S` that is continuous off `C`, with the values
`1` and `-1` there.

## Main result

* `Surface.exists_extension_of_finite_compl`: the extension.
-/

open Set Topology

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]

/-- A function on an open subset `U` of a Hausdorff surface, continuous with the values `1` and
`-1` off a compact subset `C` of `U`, extends to the whole surface, continuous with the values `1`
and `-1` off `C`, if the complement of `U` is finite: near a point outside `U` the function is
constant, because small punctured neighbourhoods of a point of a surface are preconnected. -/
theorem exists_extension_of_finite_compl {U : TopologicalSpace.Opens S}
    (hU : ((U : Set S)ᶜ).Finite) {C : Set U} (hC : IsCompact C) {ε : U → ℝ}
    (hε : ContinuousOn ε Cᶜ) (hε1 : ∀ p ∉ C, ε p = 1 ∨ ε p = -1) :
    ∃ ε' : S → ℝ, ContinuousOn ε' (Subtype.val '' C)ᶜ ∧
      (∀ p ∉ Subtype.val '' C, ε' p = 1 ∨ ε' p = -1) ∧ ∀ p : U, p ∉ C → ε' p = ε p := by
  classical
  set K : Set S := Subtype.val '' C with hK
  have hKc : IsClosed K := (hC.image continuous_subtype_val).isClosed
  have hKU : ∀ q ∈ K, q ∈ (U : Set S) := by
    rintro _ ⟨p, _, rfl⟩
    exact p.2
  have hnotC : ∀ p : U, (p : S) ∉ K → p ∉ C := fun p hp hpC => hp ⟨p, hpC, rfl⟩
  -- the extension by zero, continuous off `K` at the points of `U`
  set ε₀ : S → ℝ := fun p => if h : p ∈ (U : Set S) then ε ⟨p, h⟩ else 0 with hε₀
  have h₀ : ∀ p : U, ε₀ p = ε p := fun p => dif_pos p.2
  have hcont₀ : ∀ p : U, (p : S) ∉ K → ContinuousWithinAt ε₀ Kᶜ p := by
    intro p hp
    have h1 : ContinuousWithinAt ε Cᶜ p := hε p (hnotC p hp)
    have h2 : Filter.map Subtype.val (𝓝[Cᶜ] p) = 𝓝[Subtype.val '' Cᶜ] (p : S) :=
      Topology.IsEmbedding.subtypeVal.map_nhdsWithin_eq _ _
    have h3 : 𝓝[Kᶜ] (p : S) ≤ 𝓝[Subtype.val '' Cᶜ] (p : S) := by
      have h4 : Kᶜ ∩ (U : Set S) ⊆ Subtype.val '' Cᶜ := by
        rintro q ⟨hqK, hqU⟩
        exact ⟨⟨q, hqU⟩, hnotC ⟨q, hqU⟩ hqK, rfl⟩
      refine le_trans ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds p.2))]
    refine Filter.Tendsto.mono_left ?_ h3
    rw [← h2, Filter.tendsto_map'_iff]
    exact h1.congr (fun q _ => h₀ q) (h₀ p)
  -- near a point outside `U` the function is constant
  have key : ∀ x, x ∉ (U : Set S) → ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∃ W ∈ 𝓝 x,
      (∀ q ∈ W, q ∉ (U : Set S) → q = x) ∧ ∀ q ∈ W, q ∈ (U : Set S) → ε₀ q = c := by
    intro x hx
    have hO : IsOpen (K ∪ ((U : Set S)ᶜ \ {x}))ᶜ :=
      (hKc.union (hU.subset sdiff_subset).isClosed).isOpen_compl
    have hxO : x ∈ (K ∪ ((U : Set S)ᶜ \ {x}))ᶜ := by
      rintro (h | h)
      · exact hx (hKU x h)
      · exact h.2 rfl
    obtain ⟨D, hDo, hxD, hDO, hDpre⟩ :=
      exists_isOpen_diff_singleton_isPreconnected x (hO.mem_nhds hxO)
    have hDU : ∀ q ∈ D, q ∉ K ∧ (q ∉ (U : Set S) → q = x) := by
      intro q hq
      have h := hDO hq
      refine ⟨fun hqK => h (Or.inl hqK), fun hqU => ?_⟩
      by_contra hne
      exact h (Or.inr ⟨hqU, hne⟩)
    have hsub : D \ {x} ⊆ Kᶜ ∩ (U : Set S) := by
      rintro q ⟨hq, hqx⟩
      refine ⟨(hDU q hq).1, ?_⟩
      by_contra hqU
      exact hqx ((hDU q hq).2 hqU)
    have hcont : ContinuousOn ε₀ (D \ {x}) := fun q hq =>
      (hcont₀ ⟨q, (hsub hq).2⟩ (hsub hq).1).mono fun q' hq' => (hsub hq').1
    have hmaps : MapsTo ε₀ (D \ {x}) ({1, -1} : Set ℝ) := by
      intro q hq
      rw [show ε₀ q = ε ⟨q, (hsub hq).2⟩ from h₀ ⟨q, (hsub hq).2⟩]
      exact hε1 _ (hnotC ⟨q, (hsub hq).2⟩ (hsub hq).1)
    rcases (D \ {x}).eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
    · refine ⟨1, Or.inl rfl, D, hDo.mem_nhds hxD, fun q hq => (hDU q hq).2, fun q hq hqU => ?_⟩
      have : q ∈ D \ {x} := ⟨hq, fun h => hx (h ▸ hqU)⟩
      rw [hemp] at this
      exact this.elim
    · refine ⟨ε₀ q₀, hmaps hq₀, D, hDo.mem_nhds hxD, fun q hq => (hDU q hq).2, fun q hq hqU => ?_⟩
      exact hDpre.constant_of_mapsTo ((Set.toFinite _).isDiscrete) hcont hmaps
        ⟨hq, fun h => hx (h ▸ hqU)⟩ hq₀
  choose c hc W hW hWU hWc using key
  refine ⟨fun p => if h : p ∈ (U : Set S) then ε₀ p else c p h, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpU : p ∈ (U : Set S)
    · refine (hcont₀ ⟨p, hpU⟩ hp).congr_of_eventuallyEq ?_ (dif_pos hpU)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hpU)] with q hq
      exact dif_pos hq
    · refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := c p hpU)).congr ?_
      filter_upwards [hW p hpU] with q hq
      by_cases hqU : q ∈ (U : Set S)
      · rw [dif_pos hqU, hWc p hpU q hq hqU]
      · obtain rfl := hWU p hpU q hq hqU
        rw [dif_neg hqU]
  · intro p hp
    beta_reduce
    by_cases hpU : p ∈ (U : Set S)
    · rw [dif_pos hpU, h₀ ⟨p, hpU⟩]
      exact hε1 _ (hnotC ⟨p, hpU⟩ hp)
    · rw [dif_neg hpU]
      exact hc p hpU
  · intro p _
    beta_reduce
    rw [dif_pos (show (p : S) ∈ (U : Set S) from p.2), h₀ p]

end Surface
