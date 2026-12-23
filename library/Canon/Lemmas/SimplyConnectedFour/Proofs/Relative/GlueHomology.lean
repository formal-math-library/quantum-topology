/-
The second homology of two bordisms glued along a manifold without low homology.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumHomology
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.TwoPieces

/-!
# The homology of a glued bordism

The collars of the common end deform into it, so the Mayer–Vietoris sequence of the two pieces
applies: if the common end is connected and has no homology in degrees one and two, the second
homology of the glued bordism is the sum of those of the pieces, and the first homology of each
piece embeds in that of the whole.

## Main definitions

* `SimplyConnectedFour.inlMap`, `SimplyConnectedFour.inrMap`: the inclusions of the pieces.

## Main results

* `SimplyConnectedFour.bijective_glue`: the second homology.
* `SimplyConnectedFour.subsingleton_homology_one_of_glue`: the first homology of the pieces.
-/

open Set Function Topology AlgebraicTopology CategoryTheory
open BordismB (glue glueInl glueInr)
open HandleCalculus.Wall (H₂ push₂)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {A L C : BordismB.ClosedOrientedManifold 3}

/-- The inclusion of the first piece into a glued bordism. -/
def inlMap (X : BordismB A L) (Y : BordismB L C) : C(X.carrier, (glue X Y).carrier) :=
  ⟨glueInl X Y, BordismB.continuous_glueInl X Y⟩

/-- The inclusion of the second piece into a glued bordism. -/
def inrMap (X : BordismB A L) (Y : BordismB L C) : C(Y.carrier, (glue X Y).carrier) :=
  ⟨glueInr X Y, BordismB.continuous_glueInr X Y⟩

/-- The inclusion of the zero level deforms from the whole half line times a space. -/
theorem deformsInto_halfLine_zero (P : Type*) [TopologicalSpace P] :
    (univ : Set (EuclideanHalfSpace 1 × P)).DeformsInto
      (range fun y : P => (Manifold.halfLineMk 0, y)) := by
  refine ⟨⟨fun p => (Manifold.halfLineMk ((1 - (p.1 : ℝ)) * Manifold.halfLineCoord p.2.1.1),
    p.2.1.2), ?_⟩, fun x => ?_, fun _ => mem_univ _, fun t x hx => ?_, fun x => ?_⟩
  · have := Manifold.continuous_halfLineMk
    have := Manifold.continuous_halfLineCoord
    fun_prop
  · simp [Manifold.halfLineMk_coord]
  · obtain ⟨y, hy⟩ := hx
    simp [← hy, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  · exact ⟨x.1.2, by simp⟩

variable (X : BordismB A L) (Y : BordismB L C)

/-- The pieces of a glued bordism and their seam, with collar neighbourhoods deforming into it. -/
theorem exists_mayerVietoris_glue :
    (∀ n u v, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (inlMap X Y))).hom u =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (inrMap X Y))).hom v) ↔
      ∃ z, (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom X.outEnd)).hom z = u ∧
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom Y.inEnd)).hom z = v) ∧
    (PathConnectedSpace L.carrier →
      Subsingleton ((singularChainsOver ℤ L.carrier).homology 1) →
      Subsingleton (H₂ L.carrier) →
      Bijective fun p : H₂ X.carrier × H₂ Y.carrier =>
        push₂ (inlMap X Y) p.1 + push₂ (inrMap X Y) p.2) := by
  have he₁ : IsClosedEmbedding (inlMap X Y) :=
    (inlMap X Y).continuous.isClosedEmbedding (BordismB.injective_glueInl X Y)
  have he₂ : IsClosedEmbedding (inrMap X Y) :=
    (inrMap X Y).continuous.isClosedEmbedding (BordismB.injective_glueInr X Y)
  have hcov : range (inlMap X Y) ∪ range (inrMap X Y) = univ :=
    BordismB.range_glueInl_union_range_glueInr X Y
  have hseam : ∀ p, inlMap X Y (X.outEnd p) = inrMap X Y (Y.inEnd p) := fun p =>
    (BordismB.glueInl_eq_glueInr_iff X Y _ _).2 ⟨p, rfl, rfl⟩
  have hmeet : ∀ x y, inlMap X Y x = inrMap X Y y → ∃ p, X.outEnd p = x ∧ Y.inEnd p = y := by
    intro x y h
    obtain ⟨p, hx, hy⟩ := (BordismB.glueInl_eq_glueInr_iff X Y x y).1 h
    exact ⟨p, hx.symm, hy.symm⟩
  have hd₁ : (range X.outCollar).DeformsInto (range X.outEnd) := by
    rw [← image_univ, show range X.outEnd =
      X.outCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp X.outCollar _]
    exact (deformsInto_halfLine_zero L.carrier).image X.isOpenEmbedding_outCollar.isEmbedding
  have hd₂ : (range Y.inCollar).DeformsInto (range Y.inEnd) := by
    rw [← image_univ, show range Y.inEnd =
      Y.inCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp Y.inCollar _]
    exact (deformsInto_halfLine_zero L.carrier).image Y.isOpenEmbedding_inCollar.isEmbedding
  have hs₁ : IsEmbedding X.outEnd := X.isClosedEmbedding_outCollar_zero.isEmbedding
  have hQ₁ := X.isOpenEmbedding_outCollar.isOpen_range
  have hQ₂ := Y.isOpenEmbedding_inCollar.isOpen_range
  have hsQ₁ : range X.outEnd ⊆ range X.outCollar := range_subset_iff.2 fun y => ⟨(_, y), rfl⟩
  have hsQ₂ : range Y.inEnd ⊆ range Y.inCollar := range_subset_iff.2 fun y => ⟨(_, y), rfl⟩
  refine ⟨(SingularHomology.mayerVietoris_of_pieces (ModuleCat.of ℤ (ULift.{0} ℤ)) he₁ he₂ hcov
    hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂).1, fun _ h1 h2 => ?_⟩
  exact (SingularHomology.homology_of_pieces (ModuleCat.of ℤ (ULift.{0} ℤ)) he₁ he₂ hcov
    hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂).2.2 (fun a b _ => h1.elim a b) h2

/-- **The second homology of a glued bordism** is the sum of those of its pieces when the common
end is connected and has no homology in degrees one and two. -/
theorem bijective_glue [ConnectedSpace L.carrier]
    (h1 : Subsingleton ((singularChainsOver ℤ L.carrier).homology 1))
    (h2 : Subsingleton (H₂ L.carrier)) :
    Bijective fun p : H₂ X.carrier × H₂ Y.carrier =>
      push₂ (inlMap X Y) p.1 + push₂ (inrMap X Y) p.2 :=
  (exists_mayerVietoris_glue X Y).2
    (ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) L.carrier) h1 h2

/-- If the common end and the glued bordism have no first homology, neither has a piece. -/
theorem subsingleton_homology_one_of_glue
    (h1 : Subsingleton ((singularChainsOver ℤ L.carrier).homology 1))
    (hG : Subsingleton ((singularChainsOver ℤ (glue X Y).carrier).homology 1)) :
    Subsingleton ((singularChainsOver ℤ X.carrier).homology 1) ∧
      Subsingleton ((singularChainsOver ℤ Y.carrier).homology 1) := by
  refine ⟨subsingleton_of_forall_eq 0 fun u => ?_, subsingleton_of_forall_eq 0 fun v => ?_⟩
  · obtain ⟨z, hz, -⟩ := ((exists_mayerVietoris_glue X Y).1 1 u 0).1 (hG.elim _ _)
    rw [← hz, h1.elim z 0]
    exact map_zero _
  · obtain ⟨z, -, hz⟩ := ((exists_mayerVietoris_glue X Y).1 1 0 v).1 (hG.elim _ _)
    rw [← hz, h1.elim z 0]
    exact map_zero _

end SimplyConnectedFour

end
