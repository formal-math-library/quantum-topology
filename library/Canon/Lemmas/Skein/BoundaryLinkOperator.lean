/-
The operator of a framed link of the boundary: values, uniqueness, and the relation with the
action of the skein algebra of the boundary surface.
-/
import Canon.Skein.BoundaryLinkOperator

/-!
# The operator of a framed link of the boundary: values

For an end collar `e : F × ℝ → M` (`h : Skein.IsCollarOfEnd oF o e`) and a framed link `Φ` of the
surface `F`, the operator `Skein.boundaryLinkOperator h R A Φ` sends the class of a framed link
`L` of `M` to the class of `e (Φ × {2}) ∪ s (L)`, where `s` is the shrinking along the collar.

## Main results

* `Skein.IsCollarOfEnd.boundaryLinkOperator_mk`: the values on the classes of framed links.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_mk_of_disjoint`: the value `[e (Φ × {2}) ∪ L]` on a
  framed link `L` off the part `e (F × [0, ∞))` of the collar.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_mk_of_disjoint_range`: the value `[e (Φ × {0}) ∪ L]`
  on a framed link `L` off the collar.
* `Skein.IsCollarOfEnd.eq_boundaryLinkOperator`: uniqueness.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_eq_collarAction`: the operator is the action of the
  class of the flat framed link `Φ × {0}` of the thickened surface.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_eq_collarAction_vertical`: it is also the action of
  the class of the vertical bands over the cores of `Φ`.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_empty`: the empty link gives the identity.
* `Skein.boundaryLinkOperator_id`: on the thickened surface the operator is the left
  multiplication by the class of the flat framed link.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space F] [T2Space M]

namespace IsCollarOfEnd

/-- **The values of the operator of a framed link of the boundary.**  The class of a framed link
`L` of `M` goes to the class of any framed link whose underlying set is the union of the copy
`e (Φ × {2})` of `Φ` with the shrunk copy of `L`. -/
theorem boundaryLinkOperator_mk (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {L K : FramedLink I' M}
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K :=
  Classical.choose_spec (h.existsUnique_linearMap_boundaryLink R A Φ).exists L K hK

/-- **Uniqueness of the operator of a framed link of the boundary.**  A linear endomorphism of
the skein module with the values of the operator on the classes of framed links is the
operator. -/
theorem eq_boundaryLinkOperator (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {T : Module.End R (SkeinModule o R A)}
    (hT : ∀ L K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) →
        T (SkeinModule.mk o R A L) = SkeinModule.mk o R A K) :
    T = boundaryLinkOperator h R A Φ :=
  (h.existsUnique_linearMap_boundaryLink R A Φ).unique hT
    fun _ _ hK => h.boundaryLinkOperator_mk R A Φ hK

/-- **The operator is the action of the flat framed link.**  The operator of a framed link `Φ`
of the surface `F` is the action, along the collar, of the class in the skein algebra of `F` of
the framed link `Φ × {0}` of the thickened surface. -/
theorem boundaryLinkOperator_eq_collarAction (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {Φ₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hΦ₀ : (Φ₀ : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0}) :
    boundaryLinkOperator h R A Φ =
      collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A Φ₀) :=
  (h.eq_boundaryLinkOperator R A Φ fun _ _ hK =>
    h.collarAction_mk_mk R A (by rw [hK, hΦ₀, Collar.outer_image_prod_zero])).symm

/-- **The operator on framed links off the collar neighbourhood.**  A framed link `L` of `M`
which does not meet the part `e (F × [0, ∞))` of the collar is not moved: its class goes to the
class of the union of `L` with the copy `e (Φ × {2})` of `Φ`. -/
theorem boundaryLinkOperator_mk_of_disjoint (h : IsCollarOfEnd oF o e) (Φ : FramedLink I F)
    {L K : FramedLink I' M} (hd : Disjoint (e '' {p | 0 ≤ p.2}) (L : Set M))
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K := by
  refine h.boundaryLinkOperator_mk R A Φ ?_
  have hw : ∀ w ∈ (L : Set M), Collar.shrink e w = w := fun w hw =>
    Collar.push_of_notMem_image h.2.1 (fun _ => Collar.squeeze_of_nonpos)
      fun hr => Set.disjoint_left.1 hd hr hw
  have hfix : Collar.shrink e '' (L : Set M) = (L : Set M) := by
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [hw w' hw']
      exact hw'
    · intro hw'
      exact ⟨w, hw', hw w hw'⟩
  rw [hK, hfix]

/-- **The operator on framed links off the collar.**  For a framed link `L` of `M` which does
not meet the collar at all, the copy of `Φ` may be taken at the height `0` of the collar: the
class of `L` goes to the class of the union of `L` with `e (Φ × {0})`. -/
theorem boundaryLinkOperator_mk_of_disjoint_range (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F) {L K : FramedLink I' M} (hd : Disjoint (range e) (L : Set M))
    (hK : (K : Set M) = e '' ((Φ : Set F) ×ˢ {0}) ∪ (L : Set M)) :
    boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K := by
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  rw [h.boundaryLinkOperator_eq_collarAction R A Φ hΦ₀]
  exact h.collarAction_mk_mk_of_disjoint R A hd (by rw [hK, hΦ₀])

/-- **The operator is the action of the vertical bands over the cores.**  Let the annuli of the
framed link `Φ` of the surface `F` be parametrised by the bands `τ`.  The operator of `Φ` is the
action of the class of the framed link of `F × ℝ` made of the vertical bands of heights
`[-1, 1]` over the core curves `t ↦ τ i (t, 0)`: the framing that `Φ` has in the surface and the
vertical framing of its cores agree. -/
theorem boundaryLinkOperator_eq_collarAction_vertical (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F) {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    (hΦ : (Φ : Set F) = bandSet τ) {L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL' : (L' : Set (F × ℝ)) = (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1) :
    boundaryLinkOperator h R A Φ =
      collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A L') := by
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  rw [h.boundaryLinkOperator_eq_collarAction R A Φ hΦ₀,
    SkeinModule.mk_eq_of_isotopic (thickenedOrientation oF) R A
      (FramedLink.bandIsotopic_flat_vertical hτ (by rw [hΦ₀, hΦ]) hL').isotopic]

/-- **The empty link of the boundary gives the identity.** -/
theorem boundaryLinkOperator_empty (h : IsCollarOfEnd oF o e) :
    boundaryLinkOperator h R A (∅ : FramedLink I F) = LinearMap.id := by
  rw [h.boundaryLinkOperator_eq_collarAction R A ∅
    (Φ₀ := (∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)))
    (by rw [FramedLink.coe_empty, FramedLink.coe_empty, empty_prod]), ← SkeinAlgebra.one_def,
    map_one]
  rfl

end IsCollarOfEnd

/-- **The thickened surface.**  Along the identity collar of `F × ℝ`, the operator of a framed
link `Φ` of `F` is the left multiplication, in the skein algebra of `F`, by the class of the
flat framed link `Φ × {0}`. -/
theorem boundaryLinkOperator_id (oF : Manifold.Orientation I F) (Φ : FramedLink I F)
    {Φ₀ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hΦ₀ : (Φ₀ : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0}) (y : SkeinAlgebra oF R A) :
    boundaryLinkOperator (isCollarOfEnd_id oF) R A Φ y =
      SkeinModule.mk (thickenedOrientation oF) R A Φ₀ * y := by
  rw [(isCollarOfEnd_id oF).boundaryLinkOperator_eq_collarAction R A Φ hΦ₀, collarAction_id]

end Skein
