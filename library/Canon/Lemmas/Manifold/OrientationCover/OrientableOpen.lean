/-
The orientation double cover is trivial over orientable open sets.
-/
import Canon.Lemmas.Manifold.TwistedIBundle
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection

/-!
# The orientation double cover over an orientable open set

Let `S` be a `C¹` manifold and `S'` its orientation double cover
(`Manifold.TwistedIBundle.Cover`), with projection `p` and deck involution `τ`.  Over an open set
`U` of `S` that is orientable, as an open submanifold, the cover is trivial: an orientation of `U`
is a continuous section of `p` over `U`, and `p⁻¹(U)` is the disjoint union of the open sheet of
this section and of its image under `τ`.  Hence a connected subset of `S'` lying over an
orientable open set does not meet its image under `τ`.

For a surface this gives a criterion that needs no differentiability: if `A` is a connected open
set of `S'` and there is a continuous map from `A` to an orientable surface without boundary
which identifies exactly the pairs of points of `A` over one point of `S`, then `A` does not meet
`τ A`.  Indeed the map descends to a continuous injection of the open set `p(A)` of `S`, which
is therefore orientable (`Manifold.IsOrientableB.of_continuous_injective`).

## Main results

* `Manifold.TwistedIBundle.Cover.exists_isOpen_sheets`: over an orientable open set the cover is
  the disjoint union of two open sheets exchanged by the deck involution.
* `Manifold.TwistedIBundle.Cover.disjoint_image_deck_of_isPreconnected`: a connected set over an
  orientable open set does not meet its image under the deck involution.
* `Manifold.TwistedIBundle.Cover.disjoint_image_deck_of_injective`,
  `Manifold.TwistedIBundle.Cover.disjoint_image_deck_of_injective_plane`: the criterion for
  surfaces.
-/

open scoped Manifold Topology
open Module Set

noncomputable section

namespace Manifold

namespace TwistedIBundle.Cover

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

open Classical in
/-- The section of the orientation double cover over an open set `U` given by an orientation of
`U`: a point `y` of `U` goes to `y` with the orientation of `U` at `y`.  Outside `U` an arbitrary
local orientation is taken. -/
def sectionOfOpens (U : TopologicalSpace.Opens S) (o : Orientation I U) (y : S) : Cover I S :=
  if h : y ∈ U then mk y (o.toFun ⟨y, h⟩)
  else mk y (Classical.choice (nonempty_orientation_fin_finrank E))

/-- The section given by an orientation of an open set, at a point of the open set. -/
theorem sectionOfOpens_of_mem (U : TopologicalSpace.Opens S) (o : Orientation I U) {y : S}
    (h : y ∈ U) : sectionOfOpens U o y = mk y (o.toFun ⟨y, h⟩) := by
  classical
  exact dif_pos h

/-- The section given by an orientation of an open set is a section of the projection. -/
theorem proj_sectionOfOpens (U : TopologicalSpace.Opens S) (o : Orientation I U) (y : S) :
    proj (sectionOfOpens U o y) = y := by
  classical
  unfold sectionOfOpens
  split_ifs <;> rfl

/-- A point `mk x w` lies in the sheet through `mk x₀ w₀` over `V` when `x` lies in `V` and the
derivative at `x` of the change of coordinates from the preferred chart at `x` to that at `x₀`
carries `w` to `w₀`. -/
theorem mk_mem_sheet_mk {x x₀ : S} {w w₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {V : Set S} (hx : x ∈ V) (A : E ≃ₗ[ℝ] E)
    (hA : ∀ v, A v = tangentCoordChange I x x₀ x v)
    (hAw : _root_.Orientation.map (Fin (finrank ℝ E)) A w = w₀) :
    (mk x w : Cover I S) ∈ sheet (mk x₀ w₀ : Cover I S) V :=
  ⟨hx, A, hA, hAw⟩

/-- The section given by an orientation of an open set `U` is continuous on `U`. -/
theorem continuousOn_sectionOfOpens (U : TopologicalSpace.Opens S) (o : Orientation I U) :
    ContinuousOn (sectionOfOpens U o) U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have hx₀' : x₀ ∈ U := hx₀
  refine (nhds_hasBasis (sectionOfOpens U o x₀)).tendsto_right_iff.2 fun V hV => ?_
  rw [proj_sectionOfOpens] at hV
  have hmap : Filter.map (Subtype.val : U → S) (𝓝 (⟨x₀, hx₀'⟩ : U)) = 𝓝 x₀ :=
    U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x₀, hx₀'⟩
  rw [← hmap, Filter.eventually_map]
  have hV' : ∀ᶠ x : U in 𝓝 (⟨x₀, hx₀'⟩ : U), (x : S) ∈ V :=
    continuous_subtype_val.continuousAt.eventually hV
  filter_upwards [o.locally_const ⟨x₀, hx₀'⟩, hV'] with x hx hxV
  obtain ⟨A, hA, hAo⟩ := hx
  rw [sectionOfOpens_of_mem U o x.2, sectionOfOpens_of_mem U o hx₀']
  exact mk_mem_sheet_mk hxV A (fun v => (hA v).trans
    (DFunLike.congr_fun (tangentCoordChange_opens U x ⟨x₀, hx₀'⟩) v)) hAo

/-- **The orientation double cover is trivial over an orientable open set.**  If the open set
`U` of the manifold is orientable, the part of the orientation double cover over `U` is the
union of two disjoint open sets exchanged by the deck involution. -/
theorem exists_isOpen_sheets [FiniteDimensional ℝ E] (U : TopologicalSpace.Opens S)
    (h : IsOrientableB I U) :
    ∃ W : Set (Cover I S), IsOpen W ∧ IsOpen (deck '' W) ∧ Disjoint W (deck '' W) ∧
      W ∪ deck '' W = proj ⁻¹' (U : Set S) := by
  obtain ⟨o⟩ := h
  set s := sectionOfOpens U o with hs
  have hpt : ∀ y, proj (s y) = y := proj_sectionOfOpens U o
  have hW : IsOpen {ζ : Cover I S | proj ζ ∈ (U : Set S) ∧ ζ = s (proj ζ)} :=
    TwistedIBundle.isOpen_setOf_eq_section s U.isOpen (continuousOn_sectionOfOpens U o) hpt
  have himage : ∀ W : Set (Cover I S), deck '' W = deck ⁻¹' W := by
    intro W
    ext ζ
    constructor
    · rintro ⟨η, hη, rfl⟩
      show deck (deck η) ∈ W
      rw [deck_deck]
      exact hη
    · intro hζ
      exact ⟨deck ζ, hζ, deck_deck ζ⟩
  refine ⟨_, hW, ?_, ?_, ?_⟩
  · rw [himage]
    exact hW.preimage continuous_deck
  · rw [Set.disjoint_left]
    rintro ζ ⟨-, hζ⟩ ⟨η, ⟨-, hη⟩, rfl⟩
    have h1 : proj (deck η) = proj η := proj_deck η
    rw [h1, ← hη] at hζ
    exact deck_ne η hζ
  · ext ζ
    constructor
    · rintro (⟨hζ, -⟩ | ⟨η, ⟨hη, -⟩, rfl⟩)
      · exact hζ
      · exact hη
    · intro hζ
      have hζ' : proj ζ ∈ (U : Set S) := hζ
      rcases eq_or_eq_deck_of_proj_eq (ξ := s (proj ζ)) (η := ζ) (hpt (proj ζ)).symm with h1 | h1
      · exact Or.inl ⟨hζ', h1⟩
      · refine Or.inr ⟨s (proj ζ), ⟨?_, ?_⟩, h1.symm⟩
        · show proj (s (proj ζ)) ∈ (U : Set S)
          rw [hpt]
          exact hζ'
        · rw [hpt]

/-- **A connected set over an orientable open set.**  A preconnected subset of the orientation
double cover whose projection lies in an orientable open set does not meet its image under the
deck involution. -/
theorem disjoint_image_deck_of_isPreconnected [FiniteDimensional ℝ E]
    (U : TopologicalSpace.Opens S)
    (h : IsOrientableB I U) {C : Set (Cover I S)} (hC : IsPreconnected C)
    (hCU : C ⊆ proj ⁻¹' (U : Set S)) : Disjoint C (deck '' C) := by
  obtain ⟨W, hW, hW', hdisj, hunion⟩ := exists_isOpen_sheets U h
  have hsub : C ⊆ W ∪ deck '' W := hunion ▸ hCU
  rcases hC.subset_or_subset hW hW' hdisj hsub with h1 | h1
  · exact hdisj.mono h1 (Set.image_mono h1)
  · refine (hdisj.mono (?_ : deck '' C ⊆ W) h1).symm
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨η, hη, rfl⟩ := h1 hζ
    rw [deck_deck]
    exact hη

end General

section Surface

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' 1 Y]

/-- **A connected open set of the orientation double cover of a surface which folds into an
orientable surface.**  Let `A` be a preconnected open set of the orientation double cover of the
`C¹` surface `S`, possibly with boundary, and let `Φ` be a map to an orientable `C¹` surface
without boundary, continuous on `A`, which takes the same value at two points of `A` exactly
when they lie over the same point of `S`.  Then `A` does not meet its image under the deck
involution. -/
theorem disjoint_image_deck_of_injective [BoundarylessManifold I' Y] (hY : IsOrientableB I' Y)
    {A : Set (Cover I S)} (hA : IsOpen A) (hAc : IsPreconnected A) {Φ : Cover I S → Y}
    (hΦ : ContinuousOn Φ A) (hinj : ∀ ξ ∈ A, ∀ η ∈ A, Φ ξ = Φ η ↔ proj ξ = proj η) :
    Disjoint A (deck '' A) := by
  classical
  have hopen : IsOpenMap (proj : Cover I S → S) :=
    (isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph.isOpenMap
  let U : TopologicalSpace.Opens S := ⟨proj '' A, hopen A hA⟩
  -- the projection of `A` onto its image is a quotient map
  let pA : A → U := fun ξ => ⟨proj (ξ : Cover I S), ⟨ξ, ξ.2, rfl⟩⟩
  have hpAc : Continuous pA := (continuous_proj.comp continuous_subtype_val).subtype_mk _
  have hpAs : Function.Surjective pA := by
    rintro ⟨x, ξ, hξ, rfl⟩
    exact ⟨⟨ξ, hξ⟩, rfl⟩
  have hpAo : IsOpenMap pA := by
    intro O hO
    have h1 : IsOpen (Subtype.val '' O : Set (Cover I S)) := hA.isOpenMap_subtype_val O hO
    have h2 : IsOpen (proj '' (Subtype.val '' O : Set (Cover I S))) := hopen _ h1
    have h3 : pA '' O = Subtype.val ⁻¹' (proj '' (Subtype.val '' O : Set (Cover I S))) := by
      ext x
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        exact ⟨ξ, ⟨ξ, hξ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, hx⟩
        exact ⟨ξ, hξ, Subtype.ext hx⟩
    rw [h3]
    exact h2.preimage continuous_subtype_val
  have hq : Topology.IsQuotientMap pA := hpAo.isQuotientMap hpAc hpAs
  -- the map induced by `Φ` on the image of `A`
  let g : U → Y := fun x => Φ (Classical.choose x.2)
  have hgspec : ∀ ξ : A, g (pA ξ) = Φ ξ := by
    intro ξ
    have hc := Classical.choose_spec (pA ξ).2
    exact (hinj _ hc.1 _ ξ.2).2 hc.2
  have hgc : Continuous g := by
    rw [hq.continuous_iff]
    have : g ∘ pA = fun ξ : A => Φ ξ := funext hgspec
    rw [this]
    exact hΦ.domRestrict
  have hgi : Function.Injective g := by
    intro x x' hxx'
    obtain ⟨ξ, rfl⟩ := hpAs x
    obtain ⟨ξ', rfl⟩ := hpAs x'
    rw [hgspec, hgspec] at hxx'
    exact Subtype.ext ((hinj _ ξ.2 _ ξ'.2).1 hxx')
  have hU : IsOrientableB I U := IsOrientableB.of_continuous_injective hgc hgi hY
  exact disjoint_image_deck_of_isPreconnected U hU hAc (fun ξ hξ => ⟨ξ, hξ, rfl⟩)

/-- The criterion `Manifold.TwistedIBundle.Cover.disjoint_image_deck_of_injective` for maps to
the plane: a preconnected open set of the orientation double cover of a surface, with a map to
the plane that is continuous on it and identifies exactly the pairs of its points over one point
of the surface, does not meet its image under the deck involution. -/
theorem disjoint_image_deck_of_injective_plane {A : Set (Cover I S)} (hA : IsOpen A)
    (hAc : IsPreconnected A) {Φ : Cover I S → EuclideanSpace ℝ (Fin 2)} (hΦ : ContinuousOn Φ A)
    (hinj : ∀ ξ ∈ A, ∀ η ∈ A, Φ ξ = Φ η ↔ proj ξ = proj η) : Disjoint A (deck '' A) := by
  obtain ⟨ω⟩ := nonempty_orientation_fin_finrank (EuclideanSpace ℝ (Fin 2))
  exact disjoint_image_deck_of_injective (I' := 𝓡 2) ⟨Orientation.ofModel (𝓡 2) ω⟩ hA hAc hΦ hinj

end Surface

end TwistedIBundle.Cover

end Manifold
