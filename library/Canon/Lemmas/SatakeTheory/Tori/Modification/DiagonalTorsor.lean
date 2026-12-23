import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.JacobianTorsor
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.PointTorsor

/-!
# The torsor of the diagonal of a curve

The line bundle of the diagonal of `X × X` is trivial off the diagonal. So its torsor of the
multiplicative group has a section there. At an `S`-point `x` of the curve it gives the torsor of
the line bundle `O(x)` on `X × S`, with a section off the graph of `x`.

## Main results

* `SatakeTheory.Tori.exists_diagonalTorsor`: the torsor of the diagonal.
* `SatakeTheory.Tori.isDegreeClass_atPoint`: at a point it has degree one.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
open AlgebraicGeometry.Autoduality
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The ideal of the graph of a point is trivial off the graph.** -/
theorem along_graphsComplementι_graphIdealClass (x : PUnit.{u + 1} → (S ⟶ X)) :
    Scheme.LineClass.along (graphsComplementι x) (graphIdealClass (x ⟨⟩)) = 1 := by
  have hI := DetCohomology.isInvertible_idealModule_section (lift_left_snd (x ⟨⟩))
  obtain ⟨a, ha⟩ := isGenerator_idealModule_of_preimage_eq_bot
    (i := (lift (x ⟨⟩) (𝟙 S)).left) (V := graphsComplementOpens x)
    (eq_bot_iff.2 fun t ht => by
      refine ((mem_graphsComplementOpens x _).1 ht ⟨⟩ ?_).elim
      exact ⟨t, by rw [Over.lift_left]; rfl⟩)
  have h := ha.pullbackSection (graphsComplementι x).left hI.isQuasicoherent
  have htop : (graphsComplementι x).left ⁻¹ᵁ graphsComplementOpens x = ⊤ :=
    (graphsComplementOpens x).ι_preimage_self
  exact Scheme.LineClass.mk_eq_one_iff.2 ⟨(h.res htop.ge).exists_iso_unit.choose⟩

variable (X) in
/-- **The torsor of the diagonal**: one of the multiplicative group with a section off the
diagonal, whose line is that of the diagonal. -/
theorem exists_diagonalTorsor : ∃ D : OffDiagonal X (multiplicativeGroup k),
    Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine = (graphIdealClass (𝟙 X))⁻¹ := by
  obtain ⟨L, hL, h⟩ := Scheme.LineClass.mk_surjective (graphIdealClass (𝟙 X))⁻¹
  obtain ⟨E, ⟨e⟩⟩ := SchemeTorsor.exists_characterLine_iso hL
  have hE : Scheme.LineClass.mk _ E.isInvertible_characterLine = Scheme.LineClass.mk L hL :=
    Scheme.LineClass.mk_eq_mk_iff.2 ⟨e⟩
  obtain ⟨s, hs⟩ := E.exists_point_of_pullback_eq_one
    (graphsComplementι fun _ : PUnit.{u + 1} => 𝟙 X) (by
      rw [hE, h, map_inv, inv_eq_one]
      exact along_graphsComplementι_graphIdealClass fun _ => 𝟙 X)
  exact ⟨⟨E, s, hs⟩, hE.trans h⟩

variable {D : OffDiagonal X (multiplicativeGroup k)}
  (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine = (graphIdealClass (𝟙 X))⁻¹)
  (x : S ⟶ X)

include hD

/-- The torsor of the diagonal at a point is that of the point. -/
theorem mk_characterLine_atPoint :
    Scheme.LineClass.mk _ (D.atPoint x).isInvertible_characterLine = (graphIdealClass x)⁻¹ := by
  rw [SchemeTorsor.mk_characterLine_pullback, hD, map_inv]
  refine congrArg Inv.inv ((along_graphIdealClass x (𝟙 X)).trans ?_)
  rw [Category.comp_id]

/-- **The torsor of a point has degree one.** -/
theorem isDegreeClass_atPoint :
    IsDegreeClass (Scheme.LineClass.mk _ (D.atPoint x).isInvertible_characterLine) 1 := by
  rw [mk_characterLine_atPoint hD]
  exact (isDegreeClass_graphIdealClass x).inv

end SatakeTheory.Tori

end
