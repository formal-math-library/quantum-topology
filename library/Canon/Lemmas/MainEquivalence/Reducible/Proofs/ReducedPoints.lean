import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteCoverings
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.FibreProduct.DiscretePoints
import Canon.MainEquivalence.LeviLevel
import Canon.MainEquivalence.ParabolicStack

/-!
# Points of the reduced local systems over fields

A torsor of a parabolic subgroup `P` over a field `K` is trivial over a larger field, and so it has
a reduction to a Levi subgroup there.  So a local system of `P` over `K` is, over a larger field,
one that is reduced at a given point `x`.

## Main results

* `MainEquivalence.exists_reducedPoint`: the larger field and the reduced local system.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement SatakeTheory.CoarseFunctor

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

open SupportConditions DiscretePoint

variable {k : Type u} [Field k] [CharZero k]

/-- **Points of fibre products from edges to one point**: points of two factors whose images have
edges to a point over an ordinary algebra give, over that algebra, a point of the fibre product. -/
theorem exists_discretePoint_fibreProduct_of_edges {Y U V : Prestack k} (f : Y ⟶ V) (g : U ⟶ V)
    (z : DiscretePoint Y.proj) (m : DiscretePoint U.proj) (y : DiscretePoint V.proj)
    (e : Edge (z.map (Hom.points f) (Hom.points_proj f)).pt y.pt)
    (t : Edge (m.map (Hom.points g) (Hom.points_proj g)).pt y.pt) :
    ∃ v : (fibreProduct f g).points _⦋0⦌,
      (fibreProduct f g).proj.app _ v = discreteVertex y.R ∧
        Nonempty (Edge z.pt ((Hom.points (fibreProduct.fst f g)).app _ v)) := by
  let zV : DiscretePoint V.proj := z.map (Hom.points f) (Hom.points_proj f)
  let mV : DiscretePoint V.proj := m.map (Hom.points g) (Hom.points_proj g)
  obtain ⟨z', hz', ez, -, hez⟩ := exists_lift Y.property z (hom (x := zV) (y := y) e)
  obtain ⟨m', hm', em, -, hem⟩ := exists_lift U.property m (hom (x := mV) (y := y) t)
  let w : DiscretePoint V.proj :=
    (⟨z', y.R, hz'⟩ : DiscretePoint Y.proj).map (Hom.points f) (Hom.points_proj f)
  let w' : DiscretePoint V.proj :=
    (⟨m', y.R, hm'⟩ : DiscretePoint U.proj).map (Hom.points g) (Hom.points_proj g)
  have hz : hom (x := zV) (y := w) (ez.map (Hom.points f)) = hom (x := zV) (y := y) e :=
    (hom_map (x := z) (y := ⟨z', y.R, hz'⟩) ez (Hom.points f) (Hom.points_proj f)).trans hez
  have hm : hom (x := mV) (y := w') (em.map (Hom.points g)) = hom (x := mV) (y := y) t :=
    (hom_map (x := m) (y := ⟨m', y.R, hm'⟩) em (Hom.points g) (Hom.points_proj g)).trans hem
  obtain ⟨a, ha, -⟩ := exists_factor V.property (x := zV) (y := w) (z := y)
    (ez.map (Hom.points f)) e (φ := 𝟙 y.R)
    ((Category.comp_id (hom (x := zV) (y := w) (ez.map (Hom.points f)))).trans hz)
  obtain ⟨b, hb, -⟩ := exists_factor V.property (x := mV) (y := y) (z := w') t
    (em.map (Hom.points g)) (φ := 𝟙 y.R)
    ((Category.comp_id (hom (x := mV) (y := y) t)).trans hm.symm)
  obtain ⟨c, hc⟩ := exists_comp V.property (x := w) (y := y) (z := w') a b
  obtain ⟨c', hc', -⟩ := exists_edge_over V.property (x := w) (y := w') c
  rw [hc, hom_eq_of_edge ha, hom_eq_of_edge hb] at hc'
  have hT : discreteVertex y.R =
      (discretePoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULiftHom.objUp y.R)) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨v, hv, hvz, -, -⟩ := pathFibreProduct.exists_vertex_of_path (f := f.hom) (g := g.hom)
    (Θ := discretePoints k) (R := ULiftHom.objUp y.R) (hz'.trans hT) (hm'.trans hT) c'
    ((isOverArrow_id_iff_discreteEdge c').2
      (hc'.trans (congrArg (fun φ => (discreteEdge φ).edge) (Category.comp_id _))))
  exact ⟨v, hv.trans hT.symm, ⟨ez.ofEq rfl hvz.symm⟩⟩

/-- A torsor over a field is trivial over a larger field. -/
theorem exists_edge_trivialTorsor_field {A : Type u} [CommRing A] [HopfAlgebra k A]
    {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj} (hη : IsClassifyingStack k A η)
    (w : DiscretePoint W.proj) (hw : IsField w.R) :
    ∃ y : DiscretePoint W.proj, IsField y.R ∧ Nonempty (Edge w.pt y.pt) ∧
      Nonempty (Edge (η.left.app (op ⦋0⦌) (trivialTorsor k A)) y.pt) := by
  have := animatedAlgebras.quasicategory k
  have := W.property.innerFibration
  have : Quasicategory W.points := quasicategory_of_innerFibration W.proj
  obtain ⟨y, ε, hε, ⟨a⟩⟩ :=
    exists_covering_edge_trivialTorsor (isEquivalence_toAnimated k) hη w.pt
  obtain ⟨S, φ, hφ, hflat, c, ⟨s⟩⟩ :=
    exists_discreteEdge_of_etaleCovering ((ε.map W.proj).ofEq w.over rfl) hε
  have : Nontrivial w.R := hw.nontrivial
  have : Nontrivial S := by
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum w.R) := inferInstance
    obtain ⟨q, -⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 hflat).2 p
    exact (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  obtain ⟨c', -⟩ := InfinityCat.exists_compStruct c
    (discreteEdge (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)))
  obtain ⟨y', l, hy', -⟩ := W.property.exists_edge_lift y c'
  obtain ⟨e₁, -⟩ := InfinityCat.exists_compStruct ε l
  obtain ⟨e₂, -⟩ := InfinityCat.exists_compStruct a l
  exact ⟨⟨y', _, hy'⟩, (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm, ⟨e₁⟩, ⟨e₂⟩⟩

variable {X : Over (Spec (CommRingCat.of k))} {A B H : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **Local systems of a parabolic subgroup over a field** have, over a larger field, a reduction to
the Levi subgroup at a given point. -/
theorem exists_reducedPoint (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)
    (z : DiscretePoint (localSystems X D.stack).proj) (hz : IsField z.R) :
    ∃ z' : DiscretePoint (reducedSystems x D.ofLevi).proj, IsField z'.R ∧
      Nonempty (hoObj z.pt ⟶ hoObj ((Hom.points
        (fibreProduct.fst (evaluationAt x D.stack) D.ofLevi)).app _ z'.pt)) := by
  obtain ⟨y, hy, ⟨e⟩, ⟨t⟩⟩ := exists_edge_trivialTorsor_field D.isClassifyingStack
    (z.map (Hom.points (evaluationAt x D.stack)) (Hom.points_proj _)) hz
  -- the trivial torsor of the parabolic subgroup comes from that of the Levi subgroup
  let m : DiscretePoint BM.proj :=
    ⟨ηM.left.app (op ⦋0⦌) (trivialTorsor k B), CommAlgCat.of k k,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w ηM) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))⟩
  have hm : (classifyingPointsMap ι).left.app (op ⦋0⦌) (trivialTorsor k B) = trivialTorsor k A :=
    ComposableArrows.ext₀ rfl
  obtain ⟨t'⟩ : Nonempty (Edge (m.map (Hom.points D.ofLevi) (Hom.points_proj _)).pt y.pt) := by
    have := animatedAlgebras.quasicategory k
    have := D.stack.property.innerFibration
    have : Quasicategory D.stack.points := quasicategory_of_innerFibration D.stack.proj
    obtain ⟨-, h, h₀, h₁, -⟩ := D.isInduced_ofLevi
    exact ⟨(InfinityCat.exists_compStruct (MapEdge.component h h₀ h₁ (trivialTorsor k B))
      (t.ofEq (congrArg (D.toStack.left.app (op ⦋0⦌)) hm.symm) rfl)).choose⟩
  obtain ⟨v, hv, ⟨a⟩⟩ := exists_discretePoint_fibreProduct_of_edges _ _ z m y e t'
  exact ⟨⟨v, y.R, hv⟩, hy, ⟨Truncated.HomotopyCategory.homMk a.toTruncated⟩⟩

end MainEquivalence

end
