import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Parametrised families in the boxes

Each point of the boxes of a family of intervals has a compact neighbourhood inside them.  A
family of parametrised subsets of the boxes which is injective in each member and proper over
their compact parts has a continuous parameter on its points, and meets the compact parts of the
boxes in compact sets.

## Main results

* `TangleGeneral.exists_compact_nhds_subset`: compact neighbourhoods inside open sets of positions.
* `TangleGeneral.continuousOn_parameter`: the parameter of a proper injective family is continuous.
* `TangleGeneral.isCompact_image_inter_preimage`: the points over a compact part form a compact set.
-/

open Set Filter
open scoped Topology

namespace TangleGeneral

open HigherBord

variable {d l : ℕ} {kk : Fin d → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- A neighbourhood of a position in a member contains a compact one. -/
theorem exists_compact_nhds_subset {z : (Fin d → ℝ) × ExtSimplex l}
    {U : Set ((Fin d → ℝ) × ExtSimplex l)} (hU : U ∈ 𝓝 z) :
    ∃ Q ∈ 𝓝 z, Q ⊆ U ∧ IsCompact Q :=
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  local_compact_nhds hU

variable {T : Type*} [TopologicalSpace T] {dom : Set (T × (Fin (l + 1) → ℝ))}
  {path : T × (Fin (l + 1) → ℝ) → Fin d → ℝ}

/-- **The parameter is continuous on the points** of a family which is injective in each member
and proper over the compact parts of the boxes. -/
theorem continuousOn_parameter (hpath : ContinuousOn path dom)
    (hinj : ∀ (s : ExtSimplex l) ⦃τ τ' : T⦄, (τ, s.1) ∈ dom → (τ', s.1) ∈ dom →
      path (τ, s.1) = path (τ', s.1) → τ = τ')
    (hproper : ∀ Q ⊆ boxFamily I, IsCompact Q → IsCompact {q : T × ExtSimplex l |
      (q.1, q.2.1) ∈ dom ∧ ((path (q.1, q.2.1), q.2) : _ × _) ∈ Q})
    {coord : (Fin d → ℝ) × ExtSimplex l → T}
    (hcoord : ∀ ⦃τ : T⦄ ⦃s : ExtSimplex l⦄, (τ, s.1) ∈ dom → coord (path (τ, s.1), s) = τ) :
    ContinuousOn coord {q | q ∈ boxFamily I ∧ ∃ τ, (τ, q.2.1) ∈ dom ∧ q.1 = path (τ, q.2.1)} := by
  intro q₀ hq₀
  obtain ⟨hbox, τ, hτ, e⟩ := hq₀
  obtain ⟨x, s⟩ := q₀
  obtain rfl : x = path (τ, s.1) := e
  rw [ContinuousWithinAt, hcoord hτ]
  obtain ⟨Q, hQ, hQs, hQc⟩ := exists_compact_nhds_subset ((isOpen_boxes I).mem_nhds hbox)
  refine tendsto_def.2 fun W hW ↦ ?_
  obtain ⟨O, hOW, hO, hτO⟩ := mem_nhds_iff.1 hW
  set P := {q : T × ExtSimplex l |
    (q.1, q.2.1) ∈ dom ∧ ((path (q.1, q.2.1), q.2) : _ × _) ∈ Q}
  have hP : IsCompact (P \ O ×ˢ univ) := (hproper Q hQs hQc).diff (hO.prod isOpen_univ)
  have hc : ContinuousOn (fun q : T × ExtSimplex l ↦
      ((path (q.1, q.2.1), q.2) : _ × _)) (P \ O ×ˢ univ) :=
    (hpath.comp
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn)
      fun q hq ↦ hq.1.1).prodMk continuous_snd.continuousOn
  have hnot : (path (τ, s.1), s) ∉ (fun q : T × ExtSimplex l ↦
      (path (q.1, q.2.1), q.2)) '' (P \ O ×ˢ univ) := by
    rintro ⟨⟨τ', s'⟩, ⟨⟨hτ', -⟩, hO'⟩, e⟩
    obtain rfl : s' = s := congrArg Prod.snd e
    obtain rfl : τ' = τ := hinj _ hτ' hτ (congrArg Prod.fst e)
    exact hO' ⟨hτO, trivial⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hQ,
    mem_nhdsWithin_of_mem_nhds ((hP.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hnot),
    self_mem_nhdsWithin] with q hqQ hqC hq
  obtain ⟨-, τ', hτ', e⟩ := hq
  obtain ⟨x, s'⟩ := q
  obtain rfl : x = path (τ', s'.1) := e
  rw [mem_preimage, hcoord hτ']
  by_contra hne
  exact hqC ⟨(τ', s'), ⟨⟨hτ', hqQ⟩, fun h ↦ hne (hOW h.1)⟩, rfl⟩

/-- The points of a proper family over a compact part of the boxes form a compact set. -/
theorem isCompact_image_inter_preimage (hpath : ContinuousOn path dom)
    (hproper : ∀ Q ⊆ boxFamily I, IsCompact Q → IsCompact {q : T × ExtSimplex l |
      (q.1, q.2.1) ∈ dom ∧ ((path (q.1, q.2.1), q.2) : _ × _) ∈ Q})
    {Q : Set ((Fin d → ℝ) × ExtSimplex l)} (hQ : Q ⊆ boxFamily I) (hQc : IsCompact Q) :
    IsCompact ({x : Total 0 d l | x.2 ∈ boxFamily I ∧
      ∃ τ, (τ, x.2.2.1) ∈ dom ∧ x.2.1 = path (τ, x.2.2.1)} ∩ Prod.snd ⁻¹' Q) := by
  have h : {x : Total 0 d l | x.2 ∈ boxFamily I ∧
      ∃ τ, (τ, x.2.2.1) ∈ dom ∧ x.2.1 = path (τ, x.2.2.1)} ∩ Prod.snd ⁻¹' Q =
      (fun q : T × ExtSimplex l ↦ ((0 : Fin 0 → ℝ), path (q.1, q.2.1), q.2)) ''
        {q | (q.1, q.2.1) ∈ dom ∧ ((path (q.1, q.2.1), q.2) : _ × _) ∈ Q} := by
    ext y
    constructor
    · rintro ⟨⟨-, τ, hτ, e⟩, hyQ⟩
      exact ⟨(τ, y.2.2), ⟨hτ, show (path (τ, y.2.2.1), y.2.2) ∈ Q by rw [← e]; exact hyQ⟩,
        Prod.ext (Subsingleton.elim _ _) (Prod.ext e.symm rfl)⟩
    · rintro ⟨q, ⟨hq, hqQ⟩, rfl⟩
      exact ⟨⟨hQ hqQ, q.1, hq, rfl⟩, hqQ⟩
  rw [h]
  exact (hproper Q hQ hQc).image_of_continuousOn (continuousOn_const.prodMk
    ((hpath.comp ((continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn) fun q hq ↦ hq.1).prodMk
        continuous_snd.continuousOn))

end TangleGeneral
