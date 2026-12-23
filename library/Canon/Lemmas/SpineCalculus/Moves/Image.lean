/-
Images of linked triangulations under homeomorphisms.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarrierEdges

/-!
# Images of linked triangulations

A homeomorphism of the space takes a linked triangulation to the one with the same tetrahedra,
gluings and link edges and with each tetrahedron mapped on by the homeomorphism, which carries
the first to the second. An image under the last stage of an ambient isotopy is isotopic.

## Main definitions

* `SpineCalculus.LinkedTriangulation.image`: the image of a linked triangulation.

## Main results

* `SpineCalculus.LinkedTriangulation.carrier_image`: its link is the image of the link.
* `SpineCalculus.LinkedTriangulation.isIsotopicTo_image`: images at the end of an isotopy.
-/

noncomputable section

open TuraevViro
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] (X : LinkedTriangulation M) (f : M ≃ₜ M)

/-- The triangulation with each tetrahedron of `X` mapped on by `f`. -/
@[reducible]
def imageTri : GluedTetrahedra M where
  Tet := X.tri.Tet
  Face := X.tri.Face
  fintypeTet := X.tri.fintypeTet
  fintypeFace := X.tri.fintypeFace
  side := X.tri.side
  perm := X.tri.perm
  perm_apex := X.tri.perm_apex
  ideal := X.tri.ideal
  ideal_perm := X.tri.ideal_perm
  homeo := X.tri.homeo.trans f

/-- It is quasi-regular. -/
theorem isQuasiRegular_imageTri : (X.imageTri f).IsQuasiRegular :=
  ⟨X.quasiRegular.1, fun t _ _ h => X.quasiRegular.2 t (f.injective h)⟩

/-- Its edges have as ends the images of the old ends. -/
theorem edgeEnds_imageTri (e : X.tri.Edge) :
    edgeEnds (X.isQuasiRegular_imageTri f) e = (edgeEnds X.quasiRegular e).map f := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [edgeEnds_edgeOf X.quasiRegular hab]
  exact edgeEnds_edgeOf (X.isQuasiRegular_imageTri f) (t := t) hab

/-- The linked triangulation with each tetrahedron of `X` mapped on by `f`. -/
@[reducible]
def image : LinkedTriangulation M where
  tri := X.imageTri f
  quasiRegular := X.isQuasiRegular_imageTri f
  linkEdges := X.linkEdges
  ncard_ends t a := by
    have h : ∀ e : X.tri.Edge, f (cornerPoint X.quasiRegular t a) ∈
        edgeEnds (X.isQuasiRegular_imageTri f) e ↔
          cornerPoint X.quasiRegular t a ∈ edgeEnds X.quasiRegular e := fun e => by
      rw [X.edgeEnds_imageTri f e, Sym2.mem_map]
      exact ⟨fun ⟨q, hq, he⟩ => f.injective he ▸ hq, fun hq => ⟨_, hq, rfl⟩⟩
    have hs : {e ∈ X.linkEdges | f (cornerPoint X.quasiRegular t a) ∈
        edgeEnds (X.isQuasiRegular_imageTri f) e} =
          {e ∈ X.linkEdges | cornerPoint X.quasiRegular t a ∈ edgeEnds X.quasiRegular e} :=
      Set.ext fun e => and_congr_right fun _ => h e
    have := X.ncard_ends t a
    rwa [← hs] at this
  nonempty := X.nonempty

/-- The tetrahedra of the image are the images of the old ones. -/
theorem tetMap_image (t : X.tri.Tet) (x : stdSimplex ℝ (Fin 4)) :
    tetMap (X.image f).quasiRegular t x = f (tetMap X.quasiRegular t x) :=
  rfl

/-- The link of the image is the image of the link. -/
theorem carrier_image : (X.image f).carrier = f '' X.carrier := by
  simp only [carrier, Set.image_iUnion₂]
  refine Set.iUnion₂_congr fun e _ => Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨t, s, x, he, hx, hp⟩
    exact ⟨_, ⟨t, s, x, he, hx, rfl⟩, hp⟩
  · rintro ⟨q, ⟨t, s, x, he, hx, rfl⟩, hp⟩
    exact ⟨t, s, x, he, hx, hp⟩

/-- The homeomorphism carries a linked triangulation to its image. -/
def carryingImage : Carrying f X (X.image f) :=
  Carrying.ofImageCarrier (Equiv.refl _) (fun _ => 1) (fun t x => by
    rw [renamePoint_one]
    rfl) (X.carrier_image f).symm

/-- A linked triangulation is isotopic to its image at the end of an ambient isotopy. -/
theorem isIsotopicTo_image {H : I → M ≃ₜ M} (hc : Continuous fun p : I × M => H p.1 p.2)
    (h0 : H 0 = Homeomorph.refl M) : X.IsIsotopicTo (X.image (H 1)) :=
  ⟨H, hc, h0, ⟨X.carryingImage (H 1)⟩⟩

end SpineCalculus.LinkedTriangulation

end
