/-
Blackboard diagrams of framed links, for the framed grading of foam homology.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.FramedTwist

/-!
# Blackboard diagrams of framed links

Every framed link of `ℝ³` is, up to isotopy of framed links, a drawn link with its blackboard
framing.

## Main definition

* `FurtherTheory.FoamHomology.IsBlackboardDiagram`: a drawn link is a diagram of a framed link.

## Main result

* `FurtherTheory.FoamHomology.exists_isBlackboardDiagram`: every framed link has a picture that is
  a blackboard diagram of it.
-/

open FoamCat Knot
open scoped Manifold

namespace FurtherTheory.FoamHomology

variable {n : ℕ}

/-- The drawn link `X` with its blackboard framing is a diagram of the framed link `K`: an isotopy
of framed links carries `K` to it, the components numbered in any way. -/
def IsBlackboardDiagram (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (X : DrawnLink) : Prop :=
  ∃ (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (e : Fin n ≃ Fin X.numComponents),
    K.IsotopicB K' ∧ K'.IsBlackboard ∧ ∀ i, K'.toFun i = X.link (e i)

/-- **Every framed link has a blackboard diagram**, which is a picture of the link under it. -/
theorem exists_isBlackboardDiagram (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ P : LinkPicture K.toLink, IsBlackboardDiagram K P.target := by
  obtain ⟨L₁, h01, hbr⟩ := K.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := K.exists_isotopic_of_link_isotopic h01
  have hbr₁ : Braid.IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (Braid.upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨m, w, C, hC, ⟨f, hf⟩, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  have hiso : K.IsotopicB (Braid.upright C hC) :=
    hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))
  obtain ⟨D, h, hD, hA, hdraw⟩ :=
    FloerLinks.Picture.exists_drawnLink_of_isProjectionOf hf.isProjectionOf_planeDiagram
  obtain ⟨Φ, hΦ, ε, hε, h0, h1⟩ := hiso.toLink.exists_isIsotopyPath
  let φ : Link.Isotopy K.toLink C :=
    { toFun := Φ
      contMDiff' := fun i => Link.contMDiff_prod_iff_contDiff.2 (hΦ i)
      start' := ⟨ε, hε, h0⟩
      finish' := ⟨ε, hε, fun t ht => by rw [h1 t ht, h1 1 (by linarith)]⟩
      isReparametrization' := by
        rw [h1 1 (by linarith)]
        exact Link.IsReparametrization.refl C }
  exact ⟨⟨⟨D, hD, hA, n, C, h, hdraw⟩, φ.track (Equiv.refl _) (fun _ _ => rfl), K.toLink, C, φ,
    φ.isTrackOf_track _ _⟩, Braid.upright C hC, Equiv.refl _, hiso,
    Braid.isBlackboard_upright C hC, fun _ => rfl⟩

end FurtherTheory.FoamHomology
