/-
The orientation double cover of a manifold: sheets, neighbourhoods, projection and deck involution.
-/
import Canon.Manifold.TwistedIBundle
import Canon.Lemmas.Manifold.CoordChangeOrientation

/-!
# The topology of the orientation double cover

The orientation double cover `Manifold.TwistedIBundle.Cover I S` of a manifold `S` has as points the
pairs of a point of `S` and an orientation of the tangent space there, and its open sets are
defined through the sheets `Manifold.TwistedIBundle.Cover.sheet ξ V`.  This file shows that the
sheets through a point `ξ` over the neighbourhoods of its base point form a basis of
neighbourhoods of `ξ` (`Manifold.TwistedIBundle.Cover.nhds_hasBasis`).  The main step is that the
orientation of a point read in a fixed preferred chart (`Manifold.TwistedIBundle.Cover.chartRead`)
is constant along sheets.

It then gives the first properties of the projection and of the deck involution: both are
continuous, the deck involution has no fixed point, and each fibre of the projection consists of
a point and its image under the deck involution.
-/

open scoped Manifold Topology
open Module Set

noncomputable section

namespace Manifold

namespace TwistedIBundle.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The local orientation of a point of the orientation double cover, as an orientation of the
model vector space, which every tangent space is. -/
def orient (ξ : Cover I S) : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := ξ.2

/-- The point `mk x o` of the orientation double cover lies over `x`. -/
theorem proj_mk (x : S) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    proj (mk x o : Cover I S) = x := rfl

/-- The local orientation of the point `mk x o` of the orientation double cover is `o`. -/
theorem orient_mk (x : S) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    orient (mk x o : Cover I S) = o := rfl

/-- A point of the orientation double cover is the point `mk` of its base point and its local
orientation. -/
theorem mk_proj_orient (ξ : Cover I S) :
    mk (I := I) (proj ξ) (orient ξ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = ξ := rfl

/-- The deck involution of the orientation double cover keeps the base point. -/
theorem proj_deck (ξ : Cover I S) : proj (deck ξ) = proj ξ := rfl

/-- The deck involution of the orientation double cover reverses the local orientation. -/
theorem orient_deck (ξ : Cover I S) : orient (deck ξ) = -orient ξ := rfl

/-- The deck involution takes the point `mk x o` of the orientation double cover to `mk x (-o)`. -/
theorem deck_mk (x : S) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    deck (mk x o : Cover I S) = mk x (-o) := rfl

/-- Two points of the orientation double cover over the same point with the same local
orientation are equal. -/
theorem ext {ξ η : Cover I S} (h : proj ξ = proj η) (ho : orient ξ = orient η) :
    ξ = η := by
  obtain ⟨x, o⟩ := ξ
  obtain ⟨y, o'⟩ := η
  obtain rfl : x = y := h
  exact congrArg (mk x) ho

/-- A set of the orientation double cover is open exactly when with each of its points it
contains the sheet through it over a neighbourhood of the base point. -/
theorem isOpen_iff {W : Set (Cover I S)} :
    IsOpen W ↔ ∀ ξ ∈ W, ∃ V ∈ 𝓝 (proj ξ), sheet ξ V ⊆ W := Iff.rfl

/-- A point `η` lies in the sheet through `ξ` over a set `V` if and only if its base point lies in
`V` and it lies in the sheet through `ξ` over the whole space. -/
theorem mem_sheet {ξ η : Cover I S} {V : Set S} :
    η ∈ sheet ξ V ↔ proj η ∈ V ∧ η ∈ sheet ξ univ :=
  ⟨fun h => ⟨h.1, mem_univ _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- Membership in a sheet, for a point whose base point lies in the domain of the preferred
chart at the base point of the sheet. -/
theorem mem_sheet_iff_of_mem_source {ξ η : Cover I S}
    (h : proj η ∈ (chartAt H (proj ξ)).source) {V : Set S} :
    η ∈ sheet ξ V ↔ proj η ∈ V ∧
      _root_.Orientation.map (Fin (finrank ℝ E))
        (coordChangeEquiv (I := I) (mem_chart_source H (proj η)) h) (orient η) = orient ξ := by
  constructor
  · rintro ⟨hV, A, hA, hAo⟩
    have hA' : A = (coordChangeEquiv (I := I) (mem_chart_source H (proj η)) h : E ≃ₗ[ℝ] E) :=
      LinearEquiv.ext hA
    subst hA'
    exact ⟨hV, hAo⟩
  · rintro ⟨hV, ho⟩
    exact ⟨hV, (coordChangeEquiv (I := I) (mem_chart_source H (proj η)) h : E ≃ₗ[ℝ] E),
      fun v => rfl, ho⟩

/-- A point lies in the sheet through itself. -/
theorem mem_sheet_self (ξ : Cover I S) {V : Set S} (h : proj ξ ∈ V) :
    ξ ∈ sheet ξ V := by
  refine (mem_sheet_iff_of_mem_source (mem_chart_source H (proj ξ))).2 ⟨h, ?_⟩
  rw [coordChangeEquiv_self]
  exact DFunLike.congr_fun
    (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) (orient ξ)

/-- Two points of one sheet over the same point of the manifold are equal. -/
theorem eq_of_mem_sheet {ξ η ζ : Cover I S} {V V' : Set S} (hη : η ∈ sheet ξ V)
    (hζ : ζ ∈ sheet ξ V') (h : proj η = proj ζ) : η = ζ := by
  obtain ⟨y, o⟩ := η
  obtain ⟨y', o'⟩ := ζ
  obtain rfl : y = y' := h
  obtain ⟨-, A, hA, hAo⟩ := hη
  obtain ⟨-, A', hA', hA'o⟩ := hζ
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  have ho : o = o' := (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective
    (hAo.trans hA'o.symm)
  subst ho
  rfl

open Classical in
/-- The local orientation of a point of the orientation double cover read in the preferred chart
at `x₀`, as an orientation of the model vector space; it is meant for points over the domain of
that chart. -/
def chartRead (x₀ : S) (ξ : Cover I S) : _root_.Orientation ℝ E (Fin (finrank ℝ E)) :=
  if h : proj ξ ∈ (chartAt H x₀).source then
    _root_.Orientation.map (Fin (finrank ℝ E))
      (coordChangeEquiv (I := I) (mem_chart_source H (proj ξ)) h) (orient ξ)
  else orient ξ

/-- For a point `ξ` over the domain of the preferred chart at `x₀`, the orientation `chartRead x₀ ξ`
is the image of the local orientation of `ξ` under the change of coordinates from the preferred
chart at the base point of `ξ` to the preferred chart at `x₀`. -/
theorem chartRead_of_mem {x₀ : S} {ξ : Cover I S}
    (h : proj ξ ∈ (chartAt H x₀).source) :
    chartRead x₀ ξ = _root_.Orientation.map (Fin (finrank ℝ E))
      (coordChangeEquiv (I := I) (mem_chart_source H (proj ξ)) h) (orient ξ) :=
  dif_pos h

/-- Over a small neighbourhood of the base point of `ξ`, the sheet through `ξ` consists of the
points whose local orientation read in the preferred chart at `x₀` is that of `ξ`. -/
theorem exists_nhds_mem_sheet_iff (x₀ : S) (ξ : Cover I S)
    (hξ : proj ξ ∈ (chartAt H x₀).source) :
    ∃ V ∈ 𝓝 (proj ξ), V ⊆ (chartAt H x₀).source ∧ ∀ η : Cover I S, proj η ∈ V →
      (η ∈ sheet ξ univ ↔ chartRead x₀ η = chartRead x₀ ξ) := by
  have hL := eventually_map_coordChangeEquiv_eq (I := I) (mem_chart_source H (proj ξ)) hξ
  refine ⟨{y | ∃ (hy' : y ∈ (chartAt H (proj ξ)).source) (hy₀' : y ∈ (chartAt H x₀).source),
      ∀ ω : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
        _root_.Orientation.map (Fin (finrank ℝ E)) (coordChangeEquiv (I := I) hy' hy₀') ω =
          _root_.Orientation.map (Fin (finrank ℝ E))
            (coordChangeEquiv (I := I) (mem_chart_source H (proj ξ)) hξ) ω}, hL,
    fun y hy => hy.2.1, ?_⟩
  rintro η ⟨hy', hy₀', hω⟩
  rw [mem_sheet_iff_of_mem_source hy', chartRead_of_mem hy₀', chartRead_of_mem hξ,
    ← coordChangeEquiv_trans (I := I) (mem_chart_source H (proj η)) hy' hy₀',
    Orientation.map_trans_apply, hω]
  simp only [mem_univ, true_and]
  exact ((_root_.Orientation.map (Fin (finrank ℝ E))
    (coordChangeEquiv (I := I) (mem_chart_source H (proj ξ)) hξ)).apply_eq_iff_eq).symm

/-- The points over an open subset of a chart domain whose local orientation read in that chart
is a given one form an open set. -/
theorem isOpen_setOf_chartRead_eq (x₀ : S) (c : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    {V : Set S} (hV : IsOpen V) (hsub : V ⊆ (chartAt H x₀).source) :
    IsOpen {η : Cover I S | proj η ∈ V ∧ chartRead x₀ η = c} := by
  rw [isOpen_iff]
  rintro η ⟨hηV, hηc⟩
  obtain ⟨V₁, hV₁, -, hiff⟩ := exists_nhds_mem_sheet_iff x₀ η (hsub hηV)
  refine ⟨V₁ ∩ V, Filter.inter_mem hV₁ (hV.mem_nhds hηV), ?_⟩
  intro ζ hζ
  exact ⟨hζ.1.2, ((hiff ζ hζ.1.1).1 (mem_sheet.1 hζ).2).trans hηc⟩

/-- The sheet through a point over a neighbourhood of its base point is a neighbourhood of the
point. -/
theorem sheet_mem_nhds (ξ : Cover I S) {V : Set S} (hV : V ∈ 𝓝 (proj ξ)) :
    sheet ξ V ∈ 𝓝 ξ := by
  obtain ⟨V₁, hV₁, hsub, hiff⟩ :=
    exists_nhds_mem_sheet_iff (proj ξ) ξ (mem_chart_source H (proj ξ))
  have hmem : proj ξ ∈ interior (V ∩ V₁) :=
    mem_interior_iff_mem_nhds.2 (Filter.inter_mem hV hV₁)
  refine mem_nhds_iff.2
    ⟨{η | proj η ∈ interior (V ∩ V₁) ∧ chartRead (proj ξ) η = chartRead (proj ξ) ξ}, ?_,
      isOpen_setOf_chartRead_eq (proj ξ) _ isOpen_interior
        (fun y hy => hsub (interior_subset hy).2), hmem, rfl⟩
  rintro η ⟨hη, hηc⟩
  exact mem_sheet.2 ⟨(interior_subset hη).1, (hiff η (interior_subset hη).2).2 hηc⟩

/-- The sheets through a point over the neighbourhoods of its base point form a basis of its
neighbourhoods. -/
theorem nhds_hasBasis (ξ : Cover I S) :
    (𝓝 ξ).HasBasis (fun V : Set S => V ∈ 𝓝 (proj ξ)) (sheet ξ) := by
  refine ⟨fun W => ⟨fun hW => ?_, fun ⟨V, hV, hsub⟩ => Filter.mem_of_superset
    (sheet_mem_nhds ξ hV) hsub⟩⟩
  obtain ⟨W', hW'W, hW', hξ⟩ := mem_nhds_iff.1 hW
  obtain ⟨V, hV, hsub⟩ := isOpen_iff.1 hW' ξ hξ
  exact ⟨V, hV, hsub.trans hW'W⟩

/-- The projection of the orientation double cover is continuous. -/
theorem continuous_proj : Continuous (proj : Cover I S → S) :=
  continuous_def.2 fun V hV =>
    isOpen_iff.2 fun _ hξ => ⟨V, hV.mem_nhds hξ, fun _ hη => hη.1⟩

/-- The deck involution maps the sheet through a point to the sheet through its image. -/
theorem deck_mem_sheet {ξ η : Cover I S} {V : Set S} (h : η ∈ sheet ξ V) :
    deck η ∈ sheet (deck ξ) V := by
  obtain ⟨hV, A, hA, hAo⟩ := h
  refine ⟨hV, A, hA, ?_⟩
  change _root_.Orientation.map (Fin (finrank ℝ E)) A (-η.2) = -ξ.2
  rw [_root_.Orientation.map_neg, hAo]

/-- The deck involution is continuous. -/
theorem continuous_deck : Continuous (deck : Cover I S → Cover I S) :=
  continuous_def.2 fun W hW => isOpen_iff.2 fun ξ hξ => by
    obtain ⟨V, hV, hsub⟩ := isOpen_iff.1 hW (deck ξ) hξ
    exact ⟨V, hV, fun η hη => hsub (deck_mem_sheet hη)⟩

/-- Reversing the local orientation twice gives the point back. -/
theorem deck_deck (ξ : Cover I S) : deck (deck ξ) = ξ :=
  ext rfl (neg_neg (orient ξ))

/-- The deck involution has no fixed point. -/
theorem deck_ne (ξ : Cover I S) : deck ξ ≠ ξ := fun h =>
  Module.Ray.ne_neg_self (orient ξ) (congrArg orient h).symm

/-- A fibre of the projection consists of a point and its image under the deck involution. -/
theorem eq_or_eq_deck_of_proj_eq {ξ η : Cover I S} (h : proj η = proj ξ) :
    η = ξ ∨ η = deck ξ := by
  rcases orientation_fin_finrank_eq_or_eq_neg E (orient η) (orient ξ) with ho | ho
  · exact Or.inl (ext h ho)
  · exact Or.inr (ext h ho)

/-- The deck involution moves a point out of the sheet through it. -/
theorem deck_notMem_sheet (ξ : Cover I S) (V : Set S) : deck ξ ∉ sheet ξ V := fun h =>
  deck_ne ξ (eq_of_mem_sheet h (mem_sheet_self ξ (mem_univ (proj ξ))) rfl)

/-- Every point of the orientation double cover has an open neighbourhood that does not contain
its image under the deck involution. -/
theorem exists_isOpen_deck_notMem (ξ : Cover I S) :
    ∃ W : Set (Cover I S), IsOpen W ∧ ξ ∈ W ∧ deck ξ ∉ W := by
  obtain ⟨W, hW, hopen, hξ⟩ := mem_nhds_iff.1 (sheet_mem_nhds ξ (Filter.univ_mem (f := 𝓝 (proj ξ))))
  exact ⟨W, hopen, hξ, fun h => deck_notMem_sheet ξ univ (hW h)⟩

/-- Every point of the manifold carries a local orientation: the projection of the orientation
double cover is surjective. -/
theorem surjective_proj : Function.Surjective (proj : Cover I S → S) := fun x => by
  obtain ⟨o⟩ := nonempty_orientation_fin_finrank E
  exact ⟨mk x o, rfl⟩

end TwistedIBundle.Cover

end Manifold
