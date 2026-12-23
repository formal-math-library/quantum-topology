import Canon.LanglandsStatement.Hecke.Restriction
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.LanglandsTheory.SegalLocal.DiscRestrict
import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Modifications of bundles from their restrictions to the disc

The part of a curve off a tuple of points and the disc around it are charts of the curve.  So a
modification of a bundle at the tuple is the same as a modification of its restriction to the disc:
the map from the Hecke stack to the local Hecke stack is a base change of the restriction of
bundles to the disc.

See more: Beauville and Laszlo, *Un lemme de descente*.

## Main results

* `SatakeTheory.MainEquivalence.hasGlueCharts_tupleDiscToCurve`: the charts.
* `SatakeTheory.MainEquivalence.exists_modification_of_local`: modifications on the disc.
* `SatakeTheory.MainEquivalence.exists_heckeHom`: their maps.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Torsors

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y Y₀ U U₀ D D₀ V V₀ : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {i : D ⟶ Y} {u : V ⟶ U}
  {w : V ⟶ D} {j₀ : U₀ ⟶ Y₀} {i₀ : D₀ ⟶ Y₀} {u₀ : V₀ ⟶ U₀} {w₀ : V₀ ⟶ D₀} {f : Y ⟶ Y₀}
  {g : U ⟶ U₀} {d : D ⟶ D₀} {v : V ⟶ V₀} {S T : SchemeTorsor (hopfGroup k H) Y}
  {S₀ T₀ : SchemeTorsor (hopfGroup k H) Y₀} {α : S.pullback j ≅ T.pullback j}
  {α₀ : S₀.pullback j₀ ≅ T₀.pullback j₀} {σ : MapOver d (S.pullback i) (S₀.pullback i₀)}
  {τ : MapOver f T T₀}

/-- **Maps of modified torsors** are glued from their restrictions to the disc. -/
theorem exists_mapOver_of_restriction (h : HasGlueCharts j i) (hV : IsPullback u w j i)
    (hV₀ : u₀ ≫ j₀ = w₀ ≫ i₀) (hg : g ≫ j₀ = j ≫ f) (hd : d ≫ i₀ = i ≫ f)
    (hw : v ≫ w₀ = w ≫ d) (hu : v ≫ u₀ = u ≫ g)
    (hσ : (MapOver.ofPullback S i).pullIso (.ofPullback T i) u hV.w α =
      σ.pullIso (τ.restrict d hd) v hw
        ((MapOver.ofPullback S₀ i₀).pullIso (.ofPullback T₀ i₀) u₀ hV₀ α₀)) :
    ∃ ρ : MapOver f S S₀, α.hom.hom ≫ T.pullbackFst j ≫ τ.hom =
        (ρ.restrict g hg).hom ≫ α₀.hom.hom ≫ T₀.pullbackFst j₀ ∧ ρ.restrict d hd = σ := by
  let e := (MapOver.ofPullback S i).restrict u hV.w
  let e₀ := (MapOver.ofPullback S₀ i₀).restrict u₀ hV₀
  have h₁ := MapOver.pullIso_hom_fst (MapOver.ofPullback S i) (.ofPullback T i) u hV.w α
  have h₂ := MapOver.eq_pullIso_iff.1 hσ
  have h₃ := MapOver.pullIso_hom_fst (MapOver.ofPullback S₀ i₀) (.ofPullback T₀ i₀) u₀ hV₀ α₀
  have key : e.hom ≫ α.hom.hom ≫ (τ.restrict g hg).hom =
      (σ.restrict v hw).hom ≫ e₀.hom ≫ α₀.hom.hom := by
    refine (T₀.isPullback_pullbackFst j₀).hom_ext ?_ ?_
    · simp only [Category.assoc, MapOver.restrict_hom_fst]
      refine Eq.trans ?_ (congrArg ((σ.restrict v hw).hom ≫ ·) h₃)
      refine Eq.trans ?_ ((congrArg (· ≫ T₀.pullbackFst i₀) h₂).trans (by
        simp only [Category.assoc]
        rfl))
      rw [← reassoc_of% h₁]
      simp only [Category.assoc, MapOver.restrict_hom_fst]
      rfl
    · simp only [Category.assoc, MapOver.restrict_hom_proj, SchemeTorsor.Hom.hom_proj,
        SchemeTorsor.Hom.hom_proj_assoc]
      rw [reassoc_of% e.isPullback.w, e₀.isPullback.w, ← hu,
        reassoc_of% (σ.restrict v hw).isPullback.w]
  let a₀ : MapOver (j ≫ f) (S.pullback j) S₀ :=
    ((MapOver.ofIso α).compOver (τ.restrict g hg) (Category.id_comp _)).compOver
      ((MapOver.ofIso α₀.symm).compOver (.ofPullback S₀ j₀) (Category.id_comp _)) hg
  obtain ⟨ρ, h₄, h₅⟩ := h.exists_mapOver hV e (.ofPullback _ w) (.ofPullback S j)
    (.ofPullback S i) (MapOver.restrict_hom_fst _ _ _) rfl rfl a₀
    (σ.compOver (.ofPullback S₀ i₀) hd) (by
      change e.hom ≫ (α.hom.hom ≫ (τ.restrict g hg).hom) ≫ α₀.inv.hom ≫ S₀.pullbackFst j₀ =
        (S.pullback i).pullbackFst w ≫ σ.hom ≫ S₀.pullbackFst i₀
      rw [← Category.assoc, key]
      simp only [Category.assoc, reassoc_of% hom_comp_inv α₀]
      rw [MapOver.restrict_hom_fst, MapOver.restrict_hom_fst_assoc]
      rfl)
  refine ⟨ρ, ?_, ?_⟩
  · have hρ : (ρ.restrict g hg).hom = (α.hom.hom ≫ (τ.restrict g hg).hom) ≫ α₀.inv.hom := by
      refine (S₀.isPullback_pullbackFst j₀).hom_ext ?_ ?_
      · exact ((MapOver.restrict_hom_fst _ _ _).trans h₄).trans (Category.assoc _ _ _).symm
      · simp only [Category.assoc, MapOver.restrict_hom_proj, SchemeTorsor.Hom.hom_proj,
          SchemeTorsor.Hom.hom_proj_assoc]
    simp only [hρ, Category.assoc, reassoc_of% inv_comp_hom α₀, MapOver.restrict_hom_fst]
  · refine MapOver.ext ((S₀.isPullback_pullbackFst i₀).hom_ext ?_ ?_)
    · exact (MapOver.restrict_hom_fst _ _ _).trans h₅
    · exact (MapOver.restrict_hom_proj _ _ _).trans σ.isPullback.w.symm

end Torsors

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι] {R : CommAlgCat.{u} k}
  (x : ULift.{u} ι → (testScheme R ⟶ X))

omit [IsAlgClosed k] in
/-- The part of the curve off the graphs of a tuple is that off the graphs of its different
points. -/
theorem graphsComplementOpens_tuple {s : Finset (testScheme R ⟶ X)}
    (hs : ∀ p, p ∈ s ↔ ∃ i, x i = p) :
    graphsComplementOpens (fun p : {p // p ∈ s} => p.1) = graphsComplementOpens x := by
  ext z
  exact (mem_graphsComplementOpens _ _).trans (Iff.trans ⟨fun h i => h ⟨x i, (hs _).2 ⟨i, rfl⟩⟩,
    fun h p => by obtain ⟨i, hi⟩ := (hs _).1 p.2; exact hi ▸ h i⟩
      (mem_graphsComplementOpens _ _).symm)

/-- The disc around a tuple in the curve, from an inclusion of the disc around its points. -/
theorem exists_tupleDiscToCurve_eq :
    ∃ (i : Spec (discRing (tupleDisc (x ∘ ULift.up) ∅).tuple) ⟶ pullback X.hom (testScheme R).hom)
      (hi : IsDiscInclusion (tupleDisc (x ∘ ULift.up) ∅).tuple i),
      tupleDiscToCurve x = PuncturedDiscData.toDisc hi ≫ discTupleOverι i := by
  obtain ⟨i, hi, h⟩ := exists_eq_toDisc_comp (isDiscToCurve_tupleDiscToCurve x)
  refine ⟨i, hi, h.trans ?_⟩
  rw [PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **The punctured disc around a tuple** is the part of the disc off the graphs. -/
theorem isPullback_tuplePuncturedToCurve :
    IsPullback (tuplePuncturedToCurve x) (tuplePuncture (x ∘ ULift.up)) (graphsComplementι x)
      (tupleDiscToCurve x) := by
  obtain ⟨i, hi, h⟩ := exists_tupleDiscToCurve_eq x
  have hd := LanglandsTheory.Segal.restrict_comp_toDisc (tupleDiscHom (𝟙 R)
    (fun j => by rw [PuncturedDiscData.testHom_id, Category.id_comp])
    (Set.subset_univ (∅ : Set ι)) : tupleDisc (x ∘ ULift.up) ∅ ⟶ tupleDisc (x ∘ ULift.up) Set.univ)
      rfl hi
  have : IsOpenImmersion (tuplePuncture (x ∘ ULift.up)).left := by
    have : IsOpenImmersion ((tuplePuncture (x ∘ ULift.up)).left ≫
        (PuncturedDiscData.toDisc hi).left) := by
      rw [← Over.comp_left, hd]
      infer_instance
    exact IsOpenImmersion.of_comp _ (PuncturedDiscData.toDisc hi).left
  refine (isPullback_of_preimage (tuplePuncturedToCurve_ι x).symm fun z y hy => ?_).flip
  have hr : (PuncturedDiscData.toDisc hi).left z ∈ (PuncturedDiscData.toDisc
      (D := tupleDisc (x ∘ ULift.up) Set.univ) hi).left.opensRange := by
    rw [LanglandsTheory.opensRange_toDisc_punctured]
    change i ((PuncturedDiscData.toDisc hi).left z) ∈ graphsComplementOpens _
    have e := congrArg (fun t => t.left z) h
    rw [graphsComplementOpens_tuple x]
    · exact (hy.trans e).subst (motive := fun p => p ∈ graphsComplementOpens x) y.2
    · intro p
      simp
  obtain ⟨z', hz'⟩ := hr
  refine ⟨z', (PuncturedDiscData.toDisc hi).left.isOpenEmbedding.injective ?_⟩
  refine Eq.trans ?_ hz'
  rw [← hd, Over.comp_left, Scheme.Hom.comp_apply]

omit [IsAlgClosed k] in
/-- The complement of the graphs does not depend on the labels of the points. -/
theorem isPullback_graphsComplementUnlabel {κ κ' : Type u} [Fintype κ] [Fintype κ']
    {φ : κ → κ'} (hφ : Function.Surjective φ) (y : κ' → (testScheme R ⟶ X)) :
    IsPullback (graphsComplementUnlabel φ hφ y) (graphsComplementι (y ∘ φ)) (graphsComplementι y)
      (𝟙 (X ⊗ testScheme R)) := by
  let e : graphsComplement (y ∘ φ) ≅ graphsComplement y :=
    ⟨graphsComplementUnlabel φ hφ y, graphsComplementRelabel φ y,
      graphsComplement.hom_ext (by
        rw [Category.assoc, graphsComplementRelabel_ι, graphsComplementUnlabel_ι,
          Category.id_comp]),
      graphsComplement.hom_ext (by
        rw [Category.assoc, graphsComplementUnlabel_ι, graphsComplementRelabel_ι,
          Category.id_comp])⟩
  have : IsIso (graphsComplementUnlabel φ hφ y) := e.isIso_hom
  exact IsPullback.of_horiz_isIso ⟨by rw [graphsComplementUnlabel_ι, Category.comp_id]⟩

/-- **The part of the curve off a tuple and the disc around it** are charts of the curve. -/
theorem hasGlueCharts_tupleDiscToCurve :
    HasGlueCharts (graphsComplementι x) (tupleDiscToCurve x) := by
  obtain ⟨i, hi, h⟩ := exists_tupleDiscToCurve_eq x
  let φ : ULift.{u} ι → {p // p ∈ (tupleDisc (x ∘ ULift.up) ∅).points} := fun j =>
    ⟨x j, (Set.Finite.mem_toFinset _).2 ⟨j.down, trivial, rfl⟩⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, hp⟩
    obtain ⟨j, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact ⟨⟨j⟩, rfl⟩
  have := isIso_toDisc hi (by simp)
  have : IsIso (PuncturedDiscData.toDisc hi) := by
    have : IsIso ((Over.forget _).map (PuncturedDiscData.toDisc hi)) :=
      inferInstanceAs (IsIso (PuncturedDiscData.toDisc hi).left)
    exact isIso_of_reflects_iso _ (Over.forget _)
  have : IsOpenImmersion (𝟙 (X ⊗ testScheme R) : X ⊗ _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  have hg := hi.hasGlueCharts (exists_regular_equation (R := R) _)
  have hD : IsPullback (PuncturedDiscData.toDisc hi) (tupleDiscToCurve x) (discTupleOverι i)
      (𝟙 (X ⊗ testScheme R)) := IsPullback.of_horiz_isIso ⟨h.symm.trans (Category.comp_id _).symm⟩
  have hx : (tupleDisc (x ∘ ULift.up) ∅).tuple ∘ φ = x := rfl
  have := hg.of_isPullback (isPullback_graphsComplementUnlabel hφ _) hD
  rwa [hx] at this

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

section Existence

variable [Algebra.FinitePresentation k H]
  {S₀ T₀ : SchemeTorsor (hopfGroup k H) (tupleDiscScheme (x ∘ ULift.up) ∅)}
  (α : S₀.pullback (tuplePuncture (x ∘ ULift.up)) ≅ T₀.pullback (tuplePuncture (x ∘ ULift.up)))
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} (t : MapOver (tupleDiscToCurve x) T₀ T)

/-- **Modifications on the disc come from the curve**: a bundle on the curve and a modification of
it on the disc around a tuple are those of a modification off the tuple. -/
theorem exists_modification_of_local :
    ∃ (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R))
      (β : S.pullback (graphsComplementι x) ≅ T.pullback (graphsComplementι x))
      (s : MapOver (tupleDiscToCurve x) S₀ S),
        α = s.pullIso t (tuplePuncturedToCurve x) (tuplePuncturedToCurve_ι x) β := by
  have : CompactSpace (X ⊗ testScheme R).left := by
    have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.hom (testScheme R).hom)
  let d := (MapOver.ofPullback T₀ (tuplePuncture (x ∘ ULift.up))).comp t
  let p : MapOver (tuplePuncturedToCurve x) (S₀.pullback (tuplePuncture (x ∘ ULift.up)))
      (T.pullback (graphsComplementι x)) :=
    (MapOver.ofPullback T (graphsComplementι x)).lift
      ((MapOver.ofIso α).compOver d (Category.id_comp _)) _ (tuplePuncturedToCurve_ι x)
  obtain ⟨S, a, s, h⟩ := (hasGlueCharts_tupleDiscToCurve x).canGlue
    (isPullback_tuplePuncturedToCurve x) p (.ofPullback S₀ _)
  let β :=
    ((MapOver.ofPullback S (graphsComplementι x)).lift a (𝟙 _) (Category.id_comp _)).toIso rfl
  have hβ : β.hom.hom ≫ S.pullbackFst (graphsComplementι x) = a.hom :=
    MapOver.lift_hom_fst (MapOver.ofPullback S _) a (𝟙 _) (Category.id_comp _)
  have hs : (s.restrict _ (tuplePuncturedToCurve_ι x)).hom = p.hom ≫ β.hom.hom := by
    refine (S.isPullback_pullbackFst (graphsComplementι x)).hom_ext ?_ ?_
    · rw [MapOver.restrict_hom_fst, Category.assoc, hβ]
      exact h.symm
    · rw [MapOver.restrict_hom_proj, Category.assoc, SchemeTorsor.Hom.hom_proj, p.isPullback.w]
  have hi : β.hom.hom ≫ β.inv.hom = 𝟙 _ := hom_comp_inv β
  refine ⟨S, β.symm, s, MapOver.eq_pullIso_iff.2 ?_⟩
  rw [hs, Category.assoc, ← Category.assoc β.hom.hom]
  exact (MapOver.lift_hom_fst (MapOver.ofPullback T (graphsComplementι x)) _ _ _).symm.trans
    (congrArg (p.hom ≫ ·) ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hi.symm)))

end Existence

/-- **Maps of modifications are determined by their restrictions to the disc** and the maps of the
modified bundles. -/
theorem exists_heckeHom {A B : HeckePoint X (hopfGroup k H) (ULift.{u} ι)}
    (m : LocalHeckePoint.Hom A.toLocal B.toLocal)
    (τ : MapOver (X ◁ testHom m.map) B.target A.target)
    (hτ : m.target = τ.restrict _
      (tupleDiscMap_toCurve m.map fun i => m.points_eq (ULift.down i))) :
    ∃ n : HeckePoint.Hom A B, HeckePoint.toLocalMap n = m ∧ n.target.hom = τ.hom := by
  have hp : ∀ i, B.points i = testHom m.map ≫ A.points i := fun i => m.points_eq (ULift.down i)
  obtain ⟨ρ, h₁, h₂⟩ := exists_mapOver_of_restriction (hasGlueCharts_tupleDiscToCurve B.points)
    (isPullback_tuplePuncturedToCurve B.points) (tuplePuncturedToCurve_ι A.points)
    (graphsComplementMap_ι (testHom m.map) A.points B.points hp) (tupleDiscMap_toCurve m.map hp)
    (tupleDiscMap_puncture (x := A.points ∘ ULift.up) (x' := B.points ∘ ULift.up) m.map
      fun i => hp (ULift.up i)) (tupleDiscMap_puncturedToCurve m.map hp) (σ := m.source) (τ := τ)
    (m.modification_eq.trans (by rw [hτ]; rfl))
  exact ⟨⟨m.map, hp, ρ, τ, h₁⟩, LocalHeckePoint.Hom.ext rfl (congrArg MapOver.hom h₂)
    (congrArg MapOver.hom hτ).symm, rfl⟩

end SatakeTheory.MainEquivalence

end
