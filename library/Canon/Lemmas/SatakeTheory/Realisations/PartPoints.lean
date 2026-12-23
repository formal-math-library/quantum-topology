import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.LanglandsSatake.Graph.LocusBase
import Canon.Lemmas.SatakeTheory.Realisations.Subfamily
import Canon.Lemmas.SatakeTheory.Realisations.SupportedEquivalence

/-!
# The points of loops in the ambient of a part of a realisation

For a part of a matrix realisation the projection of the ambients is a bijection from the points of
the loops of a level for the realisation to their points for the part.

## Main definitions

* `SatakeTheory.levelOpen`: the complement of these points.
* `SatakeTheory.partHom`: the projection.

## Main results

* `SatakeTheory.isBijectiveOff_partHom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace LanglandsSatake LanglandsStatement
  LanglandsStatement.MatrixRealisation ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- In the ambient of a realisation, the complement of the closure of the points of the loops of the
same level for another. -/
def levelOpen (ρ τ : MatrixRealisation k H) (N : ℕ) : (ρ.latticeAmbient N k).left.Opens :=
  ⟨(closure (ρ.loopClosedPoint N '' {g | τ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩

variable {τ : MatrixRealisation k H} {m n : ℕ} {ε : Fin m ⊕ Fin n ≃ Fin τ.count}
  (h₁ : τ.Generates (ε ∘ Sum.inl)) (h₂ : τ.Generates (ε ∘ Sum.inr)) (N : ℕ)

/-- The projection to the ambient of a part of a realisation. -/
abbrev partHom : ambientVariety τ N ⟶ ambientVariety (part h₁) N :=
  ObjectProperty.homMk (partProjection h₁ N k)

/-- The projection takes the point of a loop to its point. -/
theorem partHom_loopClosedPoint (g : LoopGroup k H k) :
    toSchemeHom (partHom h₁ N) (τ.loopClosedPoint N g) = (part h₁).loopClosedPoint N g :=
  congrArg (fun f => f.left (IsLocalRing.closedPoint k)) (loopPoint_partProjection h₁ N g)

/-- The loops of a level for the realisation are of this level for the part. -/
theorem levelOpen_part_le : levelOpen (part h₁) (part h₁) N ≤ levelOpen (part h₁) τ N :=
  Set.compl_subset_compl.2 (closure_mono (Set.image_mono fun _ hg _ => hg _))

include h₂ in
/-- The points outside the open for the part are the images of those outside the open for the
realisation. -/
theorem compl_levelOpen_part :
    (levelOpen (part h₁) τ N : Set ((part h₁).latticeAmbient N k).left)ᶜ =
      toSchemeHom (partHom h₁ N) '' (levelOpen τ τ N : Set (τ.latticeAmbient N k).left)ᶜ := by
  have := isProper_partProjection h₁ h₂ N
  have h := (partProjection h₁ N k).left.isClosedMap.closure_image_eq_of_continuous
    (partProjection h₁ N k).left.continuous (τ.loopClosedPoint N '' {g | τ.IsBounded N g})
  rw [Set.image_image] at h
  simp only [levelOpen, Opens.coe_mk, compl_compl]
  exact (congrArg closure
    (Set.image_congr fun g _ => (partHom_loopClosedPoint h₁ N g).symm)).trans h

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P

/-- A rational point outside the open is the point of a loop of the level. -/
theorem exists_pointImage_eq_loopClosedPoint (τ : MatrixRealisation k H) {N : ℕ}
    (x : point ⟶ ambientVariety τ N) (hx : pointImage x ∉ levelOpen τ τ N) :
    ∃ g, τ.IsBounded N g ∧ pointImage x = τ.loopClosedPoint N g := by
  have hc : pointImage x ∈ closedPoints (τ.latticeAmbient N k).left := by
    have h := (toSchemeHom x).isClosedEmbedding.isClosed_range
    rwa [Set.range_unique] at h
  obtain ⟨g, hg, he⟩ := (closure_boundedPoints_inter_closedPoints hG P τ le_rfl).le
    ⟨not_not.1 hx, hc⟩
  exact ⟨g, hg, he.symm⟩

include h₂ in
/-- **The projection is a bijection on the points of the loops of the level.** -/
theorem isBijectiveOff_partHom :
    IsBijectiveOff (partHom h₁ N) (levelOpen τ τ N) (levelOpen (part h₁) τ N) :=
  isBijectiveOff_of_image (compl_levelOpen_part h₁ h₂ N) fun x x' hx hx' h => by
    obtain ⟨g, hg, he⟩ := exists_pointImage_eq_loopClosedPoint hG P τ x hx
    obtain ⟨g', hg', he'⟩ := exists_pointImage_eq_loopClosedPoint hG P τ x' hx'
    rw [he, he', partHom_loopClosedPoint, partHom_loopClosedPoint] at h
    have h' := (τ.loopClosedPoint_eq_iff_class hG P hg hg').2
      (((part h₁).loopClosedPoint_eq_iff_class hG P (fun j => hg _) fun j => hg' _).1 h)
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
      (ambientVariety τ N).obj.hom (Over.w x.hom) (Over.w x'.hom) ?_))
    exact (congrArg (toSchemeHom x) (Subsingleton.elim _ _)).trans
      ((he.trans (h'.trans he'.symm)).trans (congrArg (toSchemeHom x') (Subsingleton.elim _ _)))

end SatakeTheory

end
