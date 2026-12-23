import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.LanglandsTheory.Grassmannian.GluedFamily
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Frames
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# Maps from trivial bundles glued by a loop

Trivial bundles glued by a loop off a point of an affine open with a coordinate have a map to every
chain of one step, over a map of algebras, in which sections of the two bundles differ by the image
of the loop.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_of_isMove`: chains of one step with one move.
* `SatakeTheory.MainEquivalence.testPointsEquiv_openLaurent_comp`: loops change with the algebra.
* `SatakeTheory.MainEquivalence.exists_gluedChain_hom`: the maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory
open LanglandsTheory.ChainMoves (Disc IsMove)
open LanglandsTheory.Grassmannian (familyTuple gluedChain isMove_gluedChain offLabel oneStep
  startAround)
open LanglandsStatement.FactorisationOperation (colour labelMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (allPunctured)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Nodes

variable {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true) (n : ChainNode ρ)

/-- In a chain of one step all nodes lie above one of the two bundles. -/
theorem startNode_or_endNode_le_of_eq (e : ρ = oneStep.{u}) :
    (ChainPoint.startNode h).around Set.univ ≤ n ∨ (ChainPoint.endNode h).around Set.univ ≤ n := by
  subst e
  have key (b : Fin 1) (hb : n.inputs.Nonempty) : b ∈ n.inputs :=
    hb.elim fun a ha => Subsingleton.elim (α := Fin 1) a b ▸ ha
  rcases n.inputs.eq_empty_or_nonempty with h | h
  · exact Or.inl ⟨Set.subset_univ _, fun _ hj => hj.elim,
      fun b hb => absurd (iff_of_false (fun h' => h'.elim) (h ▸ fun h' => h'.elim)) hb⟩
  · exact Or.inr ⟨Set.subset_univ _, fun _ hj => hj.elim,
      fun b hb => absurd (iff_of_true (n.inputs_subset (key b h)) (key b h)) hb⟩

/-- Nodes above both bundles are punctured. -/
theorem offPoints_le_of_le (h₀ : (ChainPoint.startNode h).around Set.univ ≤ n)
    (h₁ : (ChainPoint.endNode h).around Set.univ ≤ n) :
    (ChainPoint.endNode h).offPoints Set.univ ≤ n := by
  refine ⟨Set.subset_univ _, fun j _ hj => ?_, h₁.2.2⟩
  obtain ⟨a, ha, l, hk, hl⟩ := ρ.hom.exists_eq_label _ h j
  by_cases hn : a ∈ n.inputs
  · exact h₀.2.2 a (fun h => (h.2 hn).elim) j ⟨ha, l, hl⟩ hj
  · exact h₁.2.2 a (fun h => hn (h.1 ⟨hk, ha⟩)) j ⟨ha, l, hl⟩ hj

end Nodes

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Chains of one step with one move** between sections of their bundles have a map. -/
theorem exists_hom_of_isMove {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (e : A.operation = B.operation) (hB : B.operation = oneStep)
    (hA' : (colour A.operation).isHecke = true) (hB' : (colour B.operation).isHecke = true)
    (g : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom g ≫ A.points (labelMap (eqToHom e) i))
    {s : Disc A ((ChainPoint.startNode hA').around Set.univ) ⟶ (A.torsor _).tot}
    {hs : s ≫ (A.torsor _).proj = 𝟙 _}
    {t : Disc A ((ChainPoint.endNode hA').around Set.univ) ⟶ (A.torsor _).tot}
    {ht : t ≫ (A.torsor _).proj = 𝟙 _}
    {s' : Disc B ((ChainPoint.startNode hB').around Set.univ) ⟶ (B.torsor _).tot}
    {hs' : s' ≫ (B.torsor _).proj = 𝟙 _}
    {t' : Disc B ((ChainPoint.endNode hB').around Set.univ) ⟶ (B.torsor _).tot}
    {ht' : t' ≫ (B.torsor _).proj = 𝟙 _} {h₀ h₁ h₀' h₁'}
    {b : Disc A ((ChainPoint.endNode hA').offPoints Set.univ) ⟶ hopfGroup k H}
    (hb : IsMove (N := (ChainPoint.endNode hA').offPoints Set.univ) h₀ h₁ hs ht b)
    (hb' : ∀ d : ((ChainPoint.endNode hA').offPoints Set.univ).disc A.points ⟶
      ((ChainPoint.endNode hB').offPoints Set.univ).disc B.points, d.map = g →
        IsMove (N := (ChainPoint.endNode hB').offPoints Set.univ) h₀' h₁' hs' ht'
          (functionsTestHom X d ≫ b)) : ∃ f : A ⟶ B, ChainPoint.Hom.map f = g := by
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom e rfl hA' hB'
  let d := ChainNode.discHom A.disjoint e₂.ge ≫ ChainPoint.liftDiscHom (eqToHom e) g hp
    ((ChainPoint.endNode hB').offPoints Set.univ)
  have hd : d.map = g := Category.id_comp _
  obtain ⟨f, hf, -⟩ := LoopFamilies.exists_chainHom_of_moves hp
    (startNode_or_endNode_le_of_eq hB' · hB) (offPoints_le_of_le hB') e₀ e₁ e₂
    (ChainNode.discHom A.disjoint e₀.ge ≫ ChainPoint.liftDiscHom (eqToHom e) g hp _)
    (Category.id_comp _) d hd hb (hb' d hd)
  exact ⟨f, hf⟩

variable [IsAlgClosed k] {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V)
  (ht : IsCoordinate X.hom t)

/-- **The loops of points of the group off a point** change with the algebra. -/
theorem testPointsEquiv_openLaurent_comp {D E : PuncturedDiscData X} (hD : IsDiscIn V D)
    (hE : IsDiscIn V E) (d : allPunctured D ⟶ allPunctured E)
    (b : testScheme (functionsFunctor.obj (allPunctured D)) ⟶ hopfGroup k H) :
    testPointsEquiv (openLaurent hE hV ht) (functionsTestHom X d ≫ b) =
      pointsMap k H (mapCoeffAlgHom d.map.hom) (testPointsEquiv (openLaurent hD hV ht) b) := by
  let f : D ⟶ E := ⟨d.map, d.exists_eq, fun p hp => by simp [hD.punctured] at hp⟩
  exact testPointsEquiv_comp (fun r => (congrArg (fun φ => φ r)
    (openLaurent_comp hD hE hV ht f d rfl)).trans
      (congrArg (fun φ : LaurentSeries D.algebra →ₐ[k] LaurentSeries E.algebra => φ _)
        (mapAlgHom_eq_mapCoeffAlgHom d.map.hom))) b

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc around a point of an open. -/
theorem isDiscIn_startAround {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) : IsDiscIn V (startAround.disc (familyTuple x)) where
  punctured := Finset.eq_empty_of_forall_notMem fun _ hq =>
    let ⟨_, hi, _⟩ := (ChainNode.mem_pointsAt _).1 hq
    hi.elim
  card_points := Finset.card_eq_one.2 ⟨x, Finset.ext fun q => by
    rw [ChainNode.mem_pointsAt, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨(0 : Fin 1), trivial, h.symm⟩⟩⟩
  le_preimage q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hx

variable [Algebra.FinitePresentation k H]

/-- **The chain of trivial bundles glued by a loop** maps to the chains with its image. -/
theorem exists_gluedChain_hom {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    (b : testScheme (functionsFunctor.obj (offLabel.disc (familyTuple x))) ⟶ hopfGroup k H)
    {B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hB : B.operation = oneStep)
    (hB' : (colour B.operation).isHecke = true) (hD : IsDiscIn V (B.discOn Set.univ))
    (f : R ⟶ B.algebra) (hp : ∀ i, B.points i = testHom f ≫ x)
    {s' : Disc B ((ChainPoint.startNode hB').around Set.univ) ⟶ (B.torsor _).tot}
    {hs' : s' ≫ (B.torsor _).proj = 𝟙 _}
    {t' : Disc B ((ChainPoint.endNode hB').around Set.univ) ⟶ (B.torsor _).tot}
    {ht' : t' ≫ (B.torsor _).proj = 𝟙 _} {h₀' h₁'}
    {c : Disc B ((ChainPoint.endNode hB').offPoints Set.univ) ⟶ hopfGroup k H}
    (hc : IsMove (N := (ChainPoint.endNode hB').offPoints Set.univ) h₀' h₁' hs' ht' c)
    (h : testPointsEquiv (openLaurent hD hV ht) c = pointsMap k H (mapCoeffAlgHom f.hom)
      (testPointsEquiv (openLaurent (isDiscIn_startAround hx) hV ht) b)) :
    ∃ φ : gluedChain (x := x) b ⟶ B, ChainPoint.Hom.map φ = f := by
  have key (d : allPunctured (startAround.disc (familyTuple x)) ⟶ allPunctured (B.discOn Set.univ))
      (hd : d.map = f) : functionsTestHom X d ≫ b = c := by
    refine (testPointsEquiv (openLaurent hD hV ht)).injective ?_
    rw [h, testPointsEquiv_openLaurent_comp hV ht (isDiscIn_startAround hx) hD d, hd]
  exact exists_hom_of_isMove (A := gluedChain (x := x) b) hB.symm hB rfl hB' f hp
    (isMove_gluedChain b) fun d hd => (key d hd).symm ▸ hc

end SatakeTheory.MainEquivalence

end
