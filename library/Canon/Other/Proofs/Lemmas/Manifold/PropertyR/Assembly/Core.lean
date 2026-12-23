import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Cycle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Maps
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.NoMonogon
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.MinimalSphere.Marks
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion.GraphFaces

/-!
# No minimal reducing sphere on a thin nontrivial knot

On a good level the trace of a minimal reducing sphere draws two labelled graphs. The faces on the
reducing sphere do not represent all types, as the surfaces they give in the simply connected
sides of the level would give torsion, whereas without a Scharlemann cycle on the level every type
is uniform on some face.

## Main results

* `Canon.PropertyR.SurgerySphere.not_isMinimal_of_isThin`
-/

noncomputable section

open Set

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K)

/-- A thin knot other than the unknot has no minimal reducing sphere. -/
theorem not_isMinimal_of_isThin (hK : ThinPosition.IsThin K)
    (hunk : ¬IsUnknotInSphere K.1.sphereImage) : ¬S.IsMinimal := fun hS => by
  classical
  obtain ⟨S', hS', ⟨L⟩⟩ := exists_isMinimal_goodLevel hK hunk S hS
  have hm := hS'.1.two_le_card_marks hunk
  have : NeZero S'.marks.card := ⟨by omega⟩
  obtain ⟨D⟩ := L.nonempty_drawing
  have : NeZero L.points.card := ⟨L.points_nonempty.card_ne_zero⟩
  obtain ⟨R, hR, hcompl⟩ :=
    D.markDraw.exists_regions D.before_rotation_markDraw D.base_markDraw fun _ => rfl
  obtain ⟨τ, hτ⟩ := D.exists_type_not_constant {x | R.euler x = 1} hcompl
  obtain ⟨x, hx⟩ := D.exists_uniform hm (D.exists_ne_cornerRegion_eq_point hS') R τ
  obtain ⟨d, d', hd, hd', hne⟩ := hτ x hx.1
  exact hne (hx.2 d d' (by rw [hR, hd]) (by rw [hR, hd']))

end Canon.PropertyR.SurgerySphere

end
