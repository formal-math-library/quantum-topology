/-
Straight strands on the two kinds of annuli.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Plane
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.TurnStrands
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.IdentityStrandsGraph

/-!
# Straight strands on the two kinds of annuli

## Main results

* `Links5.StringNet.shows_strandGraph`: the vertical strands of the cylinder are the straight
  strands of the plane annulus.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open Canon.StringNet (identityData annulusEnd annulusPoint strandColour)
open Canon.StringNet.Strands (middle)
open Canon.StringNet.Strands renaming half → halfStrand

noncomputable section

namespace Links5.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

variable {B : Canon.StringNet.BoundaryValue Circle C} {V : CircleValue C}

/-- The vertical strands with a vertex halfway, seen in the plane. -/
def planeStrands (P : List (ℝ × C)) :
    Drawing C ℂ (Fin P.length ⊕ Fin P.length × Bool) (Fin P.length × Bool) :=
  let D := nodeDrawing true P (-1) (1 / 2) 2
  { D with vertex := planeMap ∘ D.vertex, edge := fun e => planeMap ∘ D.edge e }

/-- **The vertical strands of the cylinder** are the straight strands of the plane annulus. -/
theorem shows_strandGraph (hB : IsListed B V) :
    Shows (strandGraph V) (Canon.StringNet.identityGraph B) := by
  obtain ⟨e, he⟩ := hB
  set D := planeStrands V.points
  set G := closeData (identityData B)
  have hpoint : ∀ (x : Fin B.size) (h : ℝ), planeMap (proj ⟨V.points[e x].1, h⟩) =
      annulusPoint (B.point x) ((1 + h) / 3) := fun x h => by
    rw [(he x).1]
    rfl
  have hedge : ∀ x b, D.edge (e x, b) = G.edge (halfStrand B (x, b)) := fun x b => by
    ext t
    refine (hpoint x _).trans (Eq.trans ?_ (Canon.StringNet.Strands.edge_half B (x, b) t).symm)
    congr 1
    cases b <;> simp [AffineMap.lineMap_apply] <;> ring
  have hcolour : ∀ x b, D.colour (e x, b) = G.colour (halfStrand B (x, b)) := fun x b => by
    refine Eq.trans ?_ (Canon.StringNet.Strands.colour_half B (x, b)).symm
    rw [(he x).2]
    cases b <;> rfl
  have hmiddle : ∀ x, LooksAlike G D.toData (Fin.castAdd _ (middle B x))
      (Fintype.equivFin _ (.inl (e x))) := fun x => by
    have hlist : G.halfEdges (Fin.castAdd _ (middle B x)) =
        [(halfStrand B (x, true), true), (halfStrand B (x, false), true)] :=
      (closeData_halfEdges_left _ _).trans (Canon.StringNet.Strands.halfEdges_middle B x)
    have hends : G.ends (Fin.castAdd _ (middle B x)) =
        (D.halfEdges (.inl (e x))).map fun a => (D.colour a.1, a.2) := by
      rw [GraphData.ends, hlist]
      exact congrArg₂ (fun X Y => [(X, true), (Y, true)]) (hcolour x true).symm
        (hcolour x false).symm
    refine Drawing.looksAlike _ ?_ hends ?_ ?_
    · refine (hpoint x _).trans (Eq.trans ?_ (Fin.append_left _ _ _).symm)
      rw [Canon.StringNet.Strands.vertex_middle]
      norm_num
    · refine eq_of_comp_toEnds hends ?_
      obtain ⟨h₁, hc₁⟩ := closeData_vertexColour_left (identityData B) (middle B x)
      obtain ⟨h₂, hc₂⟩ := Canon.StringNet.Strands.vertexColour_middle B x
      exact eq_of_heq ((comp_eqToHom_heq _ _).trans ((heq_of_eq hc₁.symm).trans
        ((comp_eqToHom_heq _ _).trans ((comp_eqToHom_heq _ _).symm.trans ((heq_of_eq hc₂).trans
          ((congr_arg_heq strandColour (he x).2).trans
            (heq_of_eq (turnOn_toEnds (V.points[e x].2, false)).symm)))))))
    · intro i a b ha hb
      rw [hlist] at ha
      match i with
      | 0 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hb
        exact hedge x true
      | 1 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hb
        exact hedge x false
  have hend : ∀ x b, LooksAlike G D.toData
      (Fin.natAdd _ ((annulusEnd B B).symm (cond b (.inl x) (.inr x))))
      (Fintype.equivFin _ (.inr (e x, b))) := fun x b => by
    have hlist : G.halfEdges (Fin.natAdd _ ((annulusEnd B B).symm (cond b (.inl x) (.inr x)))) =
        [(halfStrand B (x, b), false)] := halfEdges_closeData (Canon.StringNet.identityGraph B)
      (Canon.StringNet.Strands.target_half B (x, b))
    have hends : G.ends (Fin.natAdd _ ((annulusEnd B B).symm (cond b (.inl x) (.inr x)))) =
        (D.halfEdges (.inr (e x, b))).map fun a => (D.colour a.1, a.2) := by
      rw [GraphData.ends, hlist]
      exact congrArg (fun X => [(X, false)]) (hcolour x b).symm
    refine Drawing.looksAlike _ ?_ hends ?_ ?_
    · refine (hpoint x _).trans (Eq.trans ?_ (Fin.append_right _ _ _).symm)
      rw [Canon.StringNet.annulusValue_point]
      cases b <;> norm_num
    · have h0 : G.vertexColour
          (Fin.natAdd _ ((annulusEnd B B).symm (cond b (.inl x) (.inr x)))) = 0 := by
        simp only [G, closeData, Fin.addCases_right]
      exact (congrArg (· ≫ _) h0).trans Limits.zero_comp
    · intro i a a' ha ha'
      rw [hlist] at ha
      match i with
      | 0 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj ha'
        exact hedge x b
  have hvertex : ∀ v : Fin D.toData.numVertices, ∃ v', LooksAlike G D.toData v' v := fun v => by
    obtain ⟨w, rfl⟩ := (Fintype.equivFin _).surjective v
    obtain i | ⟨i, b⟩ := w <;> obtain ⟨x, rfl⟩ := e.surjective i
    exacts [⟨_, hmiddle x⟩, ⟨_, hend x b⟩]
  refine ⟨occursOutside_of_looksAlike (fun a _ => ?_) fun v _ => (hvertex v).imp fun _ => .symm,
    occursOutside_of_looksAlike (fun a _ => ?_) fun v _ => ?_⟩
  · obtain ⟨⟨i, b⟩, rfl⟩ := (Fintype.equivFin (Fin V.points.length × Bool)).surjective a
    obtain ⟨x, rfl⟩ := e.surjective i
    refine ⟨halfStrand B (x, b), ?_, ?_⟩
    · change _ = D.colour ((Fintype.equivFin _).symm _)
      rw [Equiv.symm_apply_apply]
      exact (hcolour x b).symm
    · change _ = D.edge ((Fintype.equivFin _).symm _)
      rw [Equiv.symm_apply_apply]
      exact (hedge x b).symm
  · obtain ⟨⟨x, b⟩, rfl⟩ := (halfStrand B).surjective a
    refine ⟨Fintype.equivFin _ (e x, b), ?_, ?_⟩
    · change D.colour ((Fintype.equivFin _).symm _) = _
      rw [Equiv.symm_apply_apply]
      exact hcolour x b
    · change D.edge ((Fintype.equivFin _).symm _) = _
      rw [Equiv.symm_apply_apply]
      exact hedge x b
  · revert v
    refine Fin.addCases (fun v => ?_) fun b => ?_
    · obtain ⟨x, rfl⟩ := (middle B).surjective v
      exact fun _ => ⟨_, hmiddle x⟩
    · obtain ⟨x | x, rfl⟩ := (annulusEnd B B).symm.surjective b
      exacts [fun _ => ⟨_, hend x true⟩, fun _ => ⟨_, hend x false⟩]

end Links5.StringNet

end
