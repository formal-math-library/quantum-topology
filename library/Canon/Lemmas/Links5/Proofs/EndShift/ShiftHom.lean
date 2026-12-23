/-
The slide of the ends of links as a homomorphism of skein algebras.
-/
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Surjective
import Canon.Lemmas.Links5.Proofs.EndShift.ShiftTangle
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftAlgHom

/-!
# The homomorphism that slides the ends off the marked points

The proofs about the skein algebra of links of a marked surface use a homomorphism into the reduced
stated skein algebra, which slides the ends of a link off the marked points.  Read in the algebras
of tangles given by bands, it sends the class of every tangle to that of the tangle with its ends
moved, as in `Published5.IsEndShift`, against the boundary orientation.

The map `Published5.IsShiftHom` moves the ends in the direction of the boundary orientation and has
values in the stated skein algebra, over the surface without the boundary components that carry no
marked point.  The homomorphism here keeps these components.

## Main definitions

* `Links5.IsSlid T T₁`: the stated tangle `T₁` is the tangle `T` with its ends moved.

## Main results

* `Links5.exists_isSlid`, `Links5.isotopicB_of_isSlid`: the ends can be moved, in one way up to
  isotopy.
* `Links5.tangleClassEquiv_of_isSlid`: the slid tangle of a link is the tangle of the link with
  moved ends.
* `Links5.shiftValue_eq_smul_mk_of_isSlid`: the value of a link.
* `Links5.forall_isSlid_iff`: the homomorphism sends the class of every tangle to that of the tangle
  with moved ends.
-/

open scoped Manifold ContDiff
open Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes Published5 Published5.EndShift

noncomputable section

namespace Links5

variable {S : Canon.MarkedSurface} (B : ShiftBoxes S) (hS : S.BoundaryMarked) {L : Link S}
  {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}

/-- The stated tangle `T₁` of the surface without its marked points is the tangle `T` of the marked
surface with its ends moved off the marked points, **against the boundary orientation**: as a set it
is a tangle with moved ends in the sense of `Published5.IsEndShift`, and all its states are `+`. -/
def IsSlid (T : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
    (T₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured) : Prop :=
  Export.IsPlusStated T₁ ∧ ∃ (U : TopologicalSpace.Opens S.carrier)
    (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U),
    IsEndShift (-Manifold.Orientation.ofOther S.orientation) T T' ∧
      (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T₁.1.1 =
        (fun p : U × ℝ => ((p.1 : S.carrier), p.2)) '' T'.1.1

/-- An isotopy that carries the marked points against the boundary orientation moves the ends. -/
theorem IsSlid.exists_movesForward {T : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}
    {T₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (h : IsSlid T T₁) :
    ∃ Φ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier),
      MovesForward (-Manifold.Orientation.ofOther S.orientation) (S.marked : Set S.carrier) Φ ∧
        (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T₁.1.1 =
          (fun p : S.carrier × ℝ => ((Φ (1, p.1)).2, p.2)) '' T.1.1 := by
  obtain ⟨-, U, T', ⟨-, -, Φ, hΦ, he⟩, he₁⟩ := h
  exact ⟨Φ, movesForward_of_isEndPush hΦ, he₁.trans he⟩

include hS in
/-- **The ends of every tangle can be moved off the marked points.** -/
theorem exists_isSlid (T : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ T₁, IsSlid T T₁ := by
  have hP : (S.marked : Set S.carrier) ⊆ (𝓡∂ 2).boundary S.carrier := fun _ hx => hS hx
  obtain ⟨T', T₁, hT', hp, he⟩ := exists_isEndShift_and_image_eq
    (-Manifold.Orientation.ofOther S.orientation)
    (U := ⟨_, isOpen_compl_union_disjoint S.marked.finite_toSet hP⟩)
    ⟨S.marked.finite_toSet, hP, compl_compl _⟩ (isPunctured_punctured hS) T
  exact ⟨T₁, hp, _, T', hT', he⟩

include hS in
/-- **The tangle with moved ends is unique up to isotopy**, and isotopic tangles give isotopic
tangles. -/
theorem isotopicB_of_isSlid {T V : Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}
    {T₁ V₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hTV : T.IsotopicB V) (hT : IsSlid T T₁)
    (hV : IsSlid V V₁) : T₁.IsotopicB V₁ := by
  obtain ⟨Φ, hΦ, he⟩ := hT.exists_movesForward
  obtain ⟨Ψ, hΨ, he₁⟩ := hV.exists_movesForward
  exact hΦ.isotopicB (isPunctured_punctured hS) hΨ hTV hT.1 hV.1 he he₁

/-- **The slid tangle of a link is the tangle of the link with moved ends.**  Their classes
correspond. -/
theorem tangleClassEquiv_of_isSlid (H : IsLiftHeight L h r)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : IsSlid (liftTangle hS H) T)
    (o : Manifold.Orientation (𝓡∂ 2) S.punctured) :
    tangleClassEquiv o (Quot.mk _ T) =
      Canon.Skein.TangleClass.mk (B.shiftTangle L h H.toIsLinkHeight) := by
  obtain ⟨Φ, hΦ, he⟩ := hT.exists_movesForward
  obtain ⟨-, T₁, -, -, h₁, -⟩ := exists_thickens_shiftTangle B H
  rw [← tangleClassEquiv_mk o h₁]
  exact congrArg _ (Quot.sound (isotopicB_thickens_shiftTangle B hS H hΦ hT.1 he h₁))

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- **The value of a link** in the reduced stated skein algebra is the class of the tangle of the
link with moved ends, with the coefficient that the tangle of the link has in the class of the link
in the skein algebra of tangles, see
`Canon.MarkedSurface.HasLiftExchange.liftValue_eq_smul_mk`. -/
theorem shiftValue_eq_smul_mk_of_isSlid (H : IsLiftHeight L h r)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : IsSlid (liftTangle hS H) T)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : Thickens α T) :
    B.shiftValue v L = ((v ^ liftExponent L h : Rˣ) : R) •
      Canon.Skein.ReducedStatedSkeinAlgebra.mk S v α := by
  have h1 := tangleClassEquiv_of_isSlid B hS H hT (.ofOther S.puncturedOrientation)
  rw [tangleClassEquiv_mk _ hα] at h1
  rw [B.shiftValue_eq_smul_mk v H.toIsLinkHeight,
    Canon.Skein.ReducedStatedSkeinAlgebra.mk_congr (Quotient.exact h1)]
  rfl

variable {v}
  {π : Skein.StatedSkein
      ((Manifold.Orientation.ofOther S.orientation).restrictOpens S.punctured) R v →ₐ[R]
    Canon.Skein.ReducedStatedSkeinAlgebra S v}
  (hπ : ∀ α T, Thickens α T → π (Skein.StatedSkein.mk _ R v T) =
    Canon.Skein.ReducedStatedSkeinAlgebra.mk S v α)
include hπ

/-- The value of a link, read in the stated skein algebra of tangles given by bands. -/
theorem shiftValue_eq_smul_apply (H : IsLiftHeight L h r)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : IsSlid (liftTangle hS H) T) :
    B.shiftValue v L = ((v ^ liftExponent L h : Rˣ) : R) • π (Skein.StatedSkein.mk _ R v T) := by
  obtain ⟨-, T₁, -, -, h₁, -⟩ := exists_thickens_shiftTangle B H
  obtain ⟨Φ, hΦ, he⟩ := hT.exists_movesForward
  rw [Skein.StatedSkein.mk_eq_of_isotopic
    (isotopicB_thickens_shiftTangle B hS H hΦ hT.1 he h₁), hπ _ _ h₁]
  exact B.shiftValue_eq_smul_mk v H.toIsLinkHeight

/-- **The homomorphism that slides the ends off the marked points.**  Let `ψ` be the map from the
skein algebra of links to that of tangles and `π` the map from the stated skein algebra of bands to
the reduced one of framed curves.  A homomorphism `g` sends the class of every tangle to that of the
tangle with its ends moved against the boundary orientation if and only if it is the slide of
links. -/
theorem forall_isSlid_iff
    {ψ : MullerAlgebra S R v →ₐ[R] Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) R (v ^ 2)}
    (hψ : ∀ L, ψ (MullerAlgebra.mk R v L) =
      liftValue hS (Manifold.Orientation.ofOther S.orientation) v L)
    {g : Skein.MullerSkein (Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) R (v ^ 2) →ₐ[R] Canon.Skein.ReducedStatedSkeinAlgebra S v} :
    (∀ T T₁, IsSlid T T₁ → g (Skein.MullerSkein.mk _ _ R (v ^ 2) T) =
      π (Skein.StatedSkein.mk _ R v T₁)) ↔ ∀ x, g (ψ x) = B.shiftHom v x := by
  have hex := hasLiftExchange hS v
  constructor
  · intro hg x
    suffices h : g.comp ψ = B.shiftHom v from DFunLike.congr_fun h x
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun L => ?_))
    change g (ψ (MullerAlgebra.mk R v L)) = B.shiftHom v (MullerAlgebra.mk R v L)
    obtain ⟨_, -, r, H⟩ := Link.exists_isLiftHeight hS L
    obtain ⟨T, hT⟩ := exists_isSlid hS (liftTangle hS H)
    rw [hψ, hex.liftValue_eq_smul_mk H, map_smul, hg _ _ hT, shiftHom_mk,
      shiftValue_eq_smul_apply B hS hπ H hT]
  · refine fun hx T T₁ hT => ?_
    obtain ⟨n, m, c, a, σ, τ, hg, he, hs, hτ, hvert, hiso⟩ := Skein.StatedTangle.exists_verticalGerm
      (Manifold.Orientation.ofOther S.orientation) hS T
    obtain ⟨L, h, r, H, hL⟩ := exists_isotopicB_liftTangle hS hg he hs hτ hvert hiso
    obtain ⟨V, hV⟩ := exists_isSlid hS (liftTangle hS H)
    have h1 := hx (MullerAlgebra.mk R v L)
    rw [hψ, hex.liftValue_eq_smul_mk H, map_smul, shiftHom_mk,
      shiftValue_eq_smul_apply B hS hπ H hV] at h1
    rw [Skein.MullerSkein.mk_eq_of_isotopic _ _ R (v ^ 2) hL,
      Skein.StatedSkein.mk_eq_of_isotopic (isotopicB_of_isSlid hS hL hT hV)]
    exact (v ^ liftExponent L h).isUnit.smul_left_cancel.1 h1

end Links5
