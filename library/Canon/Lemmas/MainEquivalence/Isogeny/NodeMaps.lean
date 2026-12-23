import Canon.Lemmas.MainEquivalence.Isogeny.InducedGlobalMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DistinctPoints

/-!
# Maps of torsors on parts of a curve over a field

Points of a curve over a field that are different do not meet.  So two parts of the curve, one
larger than the other, have charts: the smaller part, and the disc around the points that it lacks,
which is normal off them.  A map of torsors on the smaller part extends to the larger one, if the
map of the torsors induced along an isogeny does.

## Main results

* `MainEquivalence.exists_normalCharts_of_le`: the charts.
* `MainEquivalence.exists_mapOver_of_node`: extensions of maps of torsors.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (isogenyHom hasGlueCharts_tupleDiscToCurve
  isPullback_tuplePuncturedToCurve)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Over a field the disc around some points lies off all other points. -/
theorem exists_tupleDiscOff {K : CommAlgCat.{u} k} (hK : IsField K) {ι : Type} [Fintype ι]
    (x : ULift.{u} ι → (testScheme K ⟶ X)) {J : Type u} [Fintype J] (y : J → (testScheme K ⟶ X))
    (h : ∀ i j, x i ≠ y j) :
    ∃ b : tupleDiscScheme (x ∘ ULift.up) ∅ ⟶ graphsComplement y,
      b ≫ graphsComplementι y = tupleDiscToCurve x := by
  classical
  let D : PuncturedDiscData X := ⟨K, Finset.univ.image x ∪ Finset.univ.image y,
    Finset.univ.image y, Finset.subset_union_right⟩
  have hid (z : testScheme K ⟶ X) : testHom (𝟙 K) ≫ z = z := by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
  obtain ⟨g, hg⟩ := exists_discToComplement y D (𝟙 K) fun j => by
    rw [hid]
    exact Finset.mem_image_of_mem y (Finset.mem_univ j)
  let f : D ⟶ tupleDisc (x ∘ ULift.up) ∅ :=
    { map := 𝟙 K
      exists_eq := fun q hq => by
        obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
        exact ⟨x ⟨i⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ _)),
          hid _⟩
      mem_punctured := fun p hp => Or.inr (by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
        rw [hid]
        rintro t ⟨q, hq⟩ e
        obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
        exact SatakeTheory.liesOffGraphs_of_ne hK (h ⟨i⟩ j) t PUnit.unit e) }
  refine ⟨functionsTestHom X f ≫ g, ?_⟩
  have e := hg.functionsTestHom_comp f
  rw [Category.comp_id] at e
  exact (Category.assoc _ _ _).trans (discToCurve_eq e (isDiscToCurve_tupleDiscToCurve x))

/-- **Parts of a curve over a field have charts that are normal off a smaller part.** -/
theorem exists_normalCharts_of_le {ρ : ModuleOperation.{w}} {K : CommAlgCat.{u} k} (hK : IsField K)
    (x : Fin ρ.tgt.size → (testScheme K ⟶ X)) {n n' : GlobalNode ρ} (h : n ≤ n') :
    ∃ (D V : Over (Spec (CommRingCat.of k))) (i : D ⟶ n.domain x) (u : V ⟶ n'.domain x)
      (w : V ⟶ D) (_ : IsAffineHom w.left), HasGlueCharts (GlobalNode.restrictDomain x h) i ∧
        IsPullback u w (GlobalNode.restrictDomain x h) i ∧
        IsIso (Scheme.Hom.fromNormalization w.left) := by
  classical
  have := hK.isDomain
  let y (i : ULift.{u} {i // x i ∈ n'.puncturedPoints x ∧ x i ∉ n.puncturedPoints x}) :
    testScheme K ⟶ X := x i.down.1
  obtain ⟨b, hb⟩ := exists_tupleDiscOff hK y (fun p : {p // p ∈ n.puncturedPoints x} => p.1)
    fun i p hp => i.down.2.2 ((show x i.down.1 = p.1 from hp) ▸ p.2)
  let f (i : ULift.{u} {i // x i ∈ n'.puncturedPoints x ∧ x i ∉ n.puncturedPoints x}) :
    {p // p ∈ n'.puncturedPoints x} := ⟨y i, i.down.2.1⟩
  let r : n'.domain x ⟶ graphsComplement y := graphsComplementRelabel f fun p => p.1
  have hr : r ≫ graphsComplementι y = domainι x n' := graphsComplementRelabel_ι f fun p => p.1
  have hU : IsPullback r (GlobalNode.restrictDomain x h) (graphsComplementι y) (domainι x n) := by
    have : IsOpenImmersion r.left := by
      have : IsOpenImmersion (r.left ≫ (graphsComplementι y).left) := by
        rw [← Over.comp_left, hr]
        infer_instance
      exact IsOpenImmersion.of_comp _ (graphsComplementι y).left
    refine isPullback_of_preimage (hr.trans (restrictDomain_domainι x h).symm) fun z p hp => ?_
    have e : p.1 = z.1 := hp
    have hp' : z.1 ∈ graphsComplementOpens fun p : {p // p ∈ n.puncturedPoints x} => p.1 := e ▸ p.2
    have hz : z.1 ∈ graphsComplementOpens fun p : {p // p ∈ n'.puncturedPoints x} => p.1 := by
      rw [mem_graphsComplementOpens] at hp' ⊢
      rintro ⟨q, hq⟩
      obtain ⟨i, -, rfl⟩ := (GlobalNode.mem_puncturedPoints x).1 hq
      by_cases hi : x i ∈ n.puncturedPoints x
      · exact hp' ⟨x i, hi⟩
      · exact (mem_graphsComplementOpens _ _).1 z.2 ⟨i, hq, hi⟩
    exact ⟨⟨z.1, hz⟩, (graphsComplementι y).left.isOpenEmbedding.injective
      (congrArg (fun t => t.left ⟨z.1, hz⟩) hr)⟩
  have hD : IsPullback (𝟙 _) b (tupleDiscToCurve y) (domainι x n) :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp, hb]⟩
  have hV := isPullback_tuplePuncturedToCurve y
  refine ⟨_, _, b, hU.lift (tuplePuncturedToCurve y) (tuplePuncture (y ∘ ULift.up) ≫ b) ?_,
    tuplePuncture (y ∘ ULift.up), inferInstanceAs (IsAffineHom (Spec.map _)),
    (hasGlueCharts_tupleDiscToCurve y).of_isPullback hU hD, IsPullback.of_right ?_
      (hU.lift_snd _ _ _) hU, ?_⟩
  · rw [hV.w, Category.assoc, hb]
  · rw [hU.lift_fst, hb]
    exact hV
  · exact isIso_fromNormalization_functionsTestHom (D := tupleDisc (y ∘ ULift.up) ∅) (by simp) _ rfl

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [Algebra.Smooth k H₁]
  {φ : H₂ →ₐc[k] H₁}

/-- **Maps of torsors extend with those of induced torsors**, over a field, to a larger part of the
curve. -/
theorem exists_mapOver_of_node (hφ : IsIntegralHom (isogenyHom φ).left)
    {ρ : ModuleOperation.{w}} {K : CommAlgCat.{u} k} (hK : IsField K)
    {x : Fin ρ.tgt.size → (testScheme K ⟶ X)} {n n' : GlobalNode ρ} (h : n ≤ n')
    {Y : Over (Spec (CommRingCat.of k))} {g : n.domain x ⟶ Y} {g' : n'.domain x ⟶ Y}
    {E : SchemeTorsor (hopfGroup k H₁) (n.domain x)}
    {E' : SchemeTorsor (hopfGroup k H₁) (n'.domain x)}
    {T : SchemeTorsor (hopfGroup k H₂) (n.domain x)} {P : SchemeTorsor (hopfGroup k H₁) Y}
    {P' : SchemeTorsor (hopfGroup k H₂) Y} (e : MapOver (GlobalNode.restrictDomain x h) E' E)
    (t : TorsorMapAlong φ E T) (p : TorsorMapAlong φ P P') (m : MapOver g T P')
    (m' : MapOver g' E' P) (hg : GlobalNode.restrictDomain x h ≫ g = g')
    (hm : m'.hom ≫ p.hom = e.hom ≫ t.hom ≫ m.hom) :
    ∃ a : MapOver g E P, e.hom ≫ a.hom = m'.hom ∧ a.hom ≫ p.hom = t.hom ≫ m.hom := by
  obtain ⟨D, V, i, u, w, _, hi, hV, _⟩ := exists_normalCharts_of_le hK x h
  obtain ⟨a, ha⟩ := exists_mapOver_of_charts hφ hi hV e t p m hg m' hm
  refine ⟨a, ha, ?_⟩
  have hN := P'.isPullback_pullbackFst g
  have h₁ : (a.hom ≫ p.hom) ≫ P'.proj = E.proj ≫ g := by
    rw [Category.assoc, p.hom_proj, a.isPullback.w]
  have h₂ : (t.hom ≫ m.hom) ≫ P'.proj = E.proj ≫ g := by
    rw [Category.assoc, m.isPullback.w, ← Category.assoc, t.hom_proj]
  have := E.flat
  have h₃ : hN.lift (a.hom ≫ p.hom) E.proj h₁ = hN.lift (t.hom ≫ m.hom) E.proj h₂ := by
    refine hi.torsor_hom_ext (P'.pullback g) E.proj (hN.lift_snd _ _ _) (hN.lift_snd _ _ _)
      fun s r hr => hN.hom_ext ?_ ?_
    · have h₄ := e.isPullback.lift_fst s r hr
      simp only [Category.assoc, hN.lift_fst]
      rw [← h₄, Category.assoc, Category.assoc, reassoc_of% ha, hm]
    · simp only [Category.assoc, hN.lift_snd]
  rw [← hN.lift_fst (a.hom ≫ p.hom) E.proj h₁, h₃, hN.lift_fst]

end MainEquivalence

end
