import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SmoothSpace

/-!
# The space of a coloured web is smooth

## Main results

* `WebsterWilliamson.Web.hasSmoothSpace`
-/

open CategoryTheory

namespace WebsterWilliamson.Web

instance hasSmoothSpace {N : ℕ} {k : Type} [Field k] (W : Web N) [Finite W.Vertex] :
    Fact (W.stack k).HasSmoothSpace :=
  have := Fintype.ofFinite W.Vertex
  ⟨_, smooth_algSpec (.of k (blockSubgroup.CoordinateRing W.vertex k)), ⟨isoAlgSpec
    (corepresentableByOfExistsUnique (W.universalPoint k) fun B y ↦
      let ⟨f, hf, hf'⟩ := W.existsUnique_mapPoint (B := B) y
      ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩)⟩⟩

end WebsterWilliamson.Web
