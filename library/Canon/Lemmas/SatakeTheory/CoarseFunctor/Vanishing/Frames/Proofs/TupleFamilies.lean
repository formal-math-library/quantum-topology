import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FiniteFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AddedPoints

/-!
# Families of tuples

The families of finite subsets whose indices are tuples of points, possibly empty, and which are a
closed part of the sets of entries of longer tuples, contain a point and are closed under unions.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SubsetFamily.IsTuples`: the families.
* `SatakeTheory.CoarseFunctor.SubsetFamily.IsTuples.union`: unions.
* `SatakeTheory.CoarseFunctor.SubsetFamily.isTuples_tuples`,
  `SatakeTheory.CoarseFunctor.FramedFamily.isTuples_point`: the examples.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

section FiniteFibres

variable {F F' G G' : CommAlgCat.{u} k ⥤ Type u}

/-- An isomorphism has finite fibres over fields. -/
theorem hasFiniteFieldFibres_of_isIso (f : F ⟶ G) [IsIso f] : HasFiniteFieldFibres f := by
  have h (K) : Function.Bijective (f.app K) := (isIso_iff_bijective _).1 inferInstance
  refine fun K b _ => ⟨Set.Subsingleton.finite fun a ha a' ha' => (h K).1 (ha.trans ha'.symm),
    fun L _ i a ha => ?_⟩
  obtain ⟨c, rfl⟩ := (h K).2 b
  exact ⟨c, ⟨rfl, (h L).1 ((NatTrans.naturality_apply f i c).trans ha.symm)⟩,
    fun c' hc' => (h K).1 hc'.1⟩

/-- Maps with finite fibres over fields compose. -/
theorem HasFiniteFieldFibres.comp {f : F ⟶ F'} {g : F' ⟶ G} (hf : HasFiniteFieldFibres f)
    (hg : HasFiniteFieldFibres g) : HasFiniteFieldFibres (f ≫ g) := fun K b hK => by
  refine ⟨((hg K b hK).1.biUnion fun c _ => (hf K c hK).1).subset fun a ha =>
    Set.mem_biUnion (x := f.app K a) ha rfl, fun L _ i a ha => ?_⟩
  obtain ⟨c, ⟨hc, hca⟩, hc'⟩ := (hg K b hK).2 L i (f.app L a) ha
  obtain ⟨d, ⟨hd, hda⟩, hd'⟩ := (hf K c hK).2 L i a hca.symm
  refine ⟨d, ⟨(congrArg (g.app K) hd).trans hc, hda⟩, fun d' h => hd' d' ⟨hc' _ ⟨h.1, ?_⟩, h.2⟩⟩
  exact (NatTrans.naturality_apply f i d').symm.trans (congrArg (f.app L) h.2)

/-- Products of maps with finite fibres over fields. -/
theorem HasFiniteFieldFibres.prod {f : F ⟶ F'} {g : G ⟶ G'} (hf : HasFiniteFieldFibres f)
    (hg : HasFiniteFieldFibres g) : HasFiniteFieldFibres
      (FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ f) (FunctorToTypes.prod.snd ≫ g)) :=
  fun K b hK => by
  refine ⟨((hf K b.1 hK).1.prod (hg K b.2 hK).1).subset fun p hp =>
    ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, fun L _ i a ha => ?_⟩
  obtain ⟨c, ⟨hc, hca⟩, hc'⟩ := (hf K b.1 hK).2 L i a.1 (congrArg Prod.fst ha)
  obtain ⟨d, ⟨hd, hda⟩, hd'⟩ := (hg K b.2 hK).2 L i a.2 (congrArg Prod.snd ha)
  exact ⟨(c, d), ⟨Prod.ext hc hd, Prod.ext hca hda⟩, fun p hp => Prod.ext
    (hc' _ ⟨congrArg Prod.fst hp.1, congrArg Prod.fst hp.2⟩)
    (hd' _ ⟨congrArg Prod.snd hp.1, congrArg Prod.snd hp.2⟩)⟩

end FiniteFibres

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))}

namespace SubsetFamily

/-- The families whose indices are tuples of points and which are a closed part of the sets of
entries of longer tuples. -/
structure IsTuples (A : SubsetFamily X) : Prop where
  /-- The indices are tuples. -/
  exists_index : ∃ (J : Type u) (_ : Finite J), Nonempty (A.index ≅ marks (algebraPoints X) J)
  /-- The longer tuples. -/
  exists_map : ∃ (O : Type u) (_ : Finite O) (_ : Nonempty O) (f : A ⟶ .tuples X O),
    IsAdjointableMap f ∧ (∀ R, Function.Injective (f.index.app R)) ∧ HasFiniteFieldFibres f.index

/-- Sets of entries of tuples. -/
theorem isTuples_tuples (J : Type u) [Finite J] [Nonempty J] : (tuples X J).IsTuples where
  exists_index := ⟨J, inferInstance, ⟨Iso.refl _⟩⟩
  exists_map := ⟨J, inferInstance, inferInstance, 𝟙 _, ⟨Category.id_comp _,
    isUniversallyLeftAdjointable_functorDeRham_of_isIso (𝟙 _)⟩, fun _ => Function.injective_id,
    hasFiniteFieldFibres_of_isIso (𝟙 _)⟩

/-- **Unions.** -/
theorem IsTuples.union {A B : SubsetFamily X} (hA : A.IsTuples) (hB : B.IsTuples) :
    (union A B).IsTuples := by
  obtain ⟨⟨J, _, ⟨i⟩⟩, O, _, _, f, hf, hfi, hff⟩ := hA
  obtain ⟨⟨J', _, ⟨i'⟩⟩, O', _, _, g, hg, hgi, hgf⟩ := hB
  let s : (tuples X O).union (tuples X O') ⟶ tuples X (O ⊕ O') :=
    ⟨(marksSum (algebraPoints X) O O').hom, fun R p => (Set.Sum.elim_range p.1 p.2).le⟩
  have hs : IsAdjointableMap s := ⟨marksSum_hom_rangeMarks X O O',
    isUniversallyLeftAdjointable_functorDeRham_of_isIso (marksSum (algebraPoints X) O O').hom⟩
  refine ⟨⟨J ⊕ J', inferInstance, ⟨?_ ≪≫ marksSum _ J J'⟩⟩, O ⊕ O', inferInstance, inferInstance,
    union.map f B ≫ union.lift union.fst (union.snd ≫ g) ≫ s,
    (hf.union_map B).comp ((hg.union_lift _).comp hs), fun R => ?_, ?_⟩
  · exact NatIso.ofComponents (fun R => ((i.app R).toEquiv.prodCongr (i'.app R).toEquiv).toIso)
      fun h => by
        ext p
        · exact NatTrans.naturality_apply i.hom h p.1
        · exact NatTrans.naturality_apply i'.hom h p.2
  · exact (Equiv.sumArrowEquivProdArrow O O' _).symm.injective.comp ((hfi R).prodMap (hgi R))
  · exact (hff.prod hgf).comp (hasFiniteFieldFibres_of_isIso (marksSum (algebraPoints X) O O').hom)

end SubsetFamily

/-- A point alone. -/
theorem FramedFamily.isTuples_point [IsProper X.hom] (x : (algebraPoints X).sections) :
    (FramedFamily.point x).obj.IsTuples where
  exists_index := ⟨PEmpty, inferInstance, ⟨NatIso.ofComponents
    (fun R => (Equiv.ofUnique PUnit (PEmpty → (algebraPoints X).obj R)).toIso) fun f => by
      ext
      exact funext fun i => i.elim⟩⟩
  exists_map := ⟨PUnit, inferInstance, inferInstance, pointTuple x _, ⟨pointTuple_subset x _,
    isUniversallyLeftAdjointable_pointTuple x _⟩, fun _ _ _ _ => rfl, fun K b hK =>
      ⟨Set.toFinite (α := PUnit.{u + 1}) _, fun L _ i a ha => ⟨PUnit.unit,
        ⟨funext fun j => injective_map_of_isField hK i ((x.2 i).trans (congrFun ha j)), rfl⟩,
        fun _ _ => rfl⟩⟩⟩

end SatakeTheory.CoarseFunctor

end
