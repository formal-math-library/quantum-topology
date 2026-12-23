import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Families of finite subsets with finite fibres over fields

A finite set of points of a curve over a field is in finitely many ways the set of entries of a
tuple, or the union of two subsets, and a nonzero algebra over the field gives no others.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HasFiniteFieldFibres`: the condition on maps of functors of points.
* `SatakeTheory.CoarseFunctor.SubsetFamily.hasFiniteFieldFibres_tuples`,
  `SatakeTheory.CoarseFunctor.SubsetFamily.hasFiniteFieldFibres_union`,
  `SatakeTheory.CoarseFunctor.FramedFamily.hasFiniteFieldFibres_all`: the examples.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  Opposite

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- A map of functors of points has finite fibres over fields, and these do not change with the
algebra: over each point over a field `K` there are finitely many points, and over its image in a
nonzero `K`-algebra `L` every point comes from exactly one of them.  Here `L` need not be a field.
So this is more than finite fibres: the map of schemes `Spec (K × K) → Spec K` does not have it, as
four points over `L = K × K` lie over one, and only two of them come from `K`. -/
def HasFiniteFieldFibres {F G : CommAlgCat.{u} k ⥤ Type u} (f : F ⟶ G) : Prop :=
  ∀ (K : CommAlgCat.{u} k) (b : G.obj K), IsField K → {a | f.app K a = b}.Finite ∧
    ∀ (L : CommAlgCat.{u} k) [Nontrivial L] (i : K ⟶ L) (a : F.obj L),
      f.app L a = G.map i b → ∃! c, f.app K c = b ∧ F.map i c = a

variable {X : Over (Spec (CommRingCat.of k))}

/-- Points over a field inject into those over an extension. -/
theorem injective_map_of_isField {K L : CommAlgCat.{u} k} (hK : IsField K) [Nontrivial L]
    (i : K ⟶ L) : Function.Injective ((algebraPoints X).map i) := fun s t h => by
  let _ : Field K := hK.toField
  let j : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom i.hom.toRingHom)
  have : AlgebraicGeometry.Surjective j :=
    ⟨fun y => ⟨Classical.arbitrary (PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective j
  exact Over.OverMorphism.ext ((cancel_epi j).1 (congrArg CommaMorphism.left h))

/-- Finite subsets over a field inject into those over an extension. -/
theorem injective_map_finiteSubsets {K L : CommAlgCat.{u} k} (hK : IsField K) [Nontrivial L]
    (i : K ⟶ L) : Function.Injective ((finiteSubsets (algebraPoints X)).map i) := fun _ _ h =>
  Subtype.ext ((injective_map_of_isField hK i).image_injective (congrArg Subtype.val h))

/-- A part of a finite subset over a field stays one of its parts over extensions. -/
theorem exists_map_finiteSubsets_eq {K L : CommAlgCat.{u} k} (i : K ⟶ L)
    {S : (finiteSubsets (algebraPoints X)).obj K} {T : (finiteSubsets (algebraPoints X)).obj L}
    (h : T.1 ⊆ ((finiteSubsets (algebraPoints X)).map i S).1) :
    ∃ S' : (finiteSubsets (algebraPoints X)).obj K,
      (finiteSubsets (algebraPoints X)).map i S' = T := by
  obtain ⟨S', hS, hT⟩ := Set.subset_image_iff.1 h
  refine ⟨⟨S', S.2.1.subset hS, Set.Nonempty.of_image (hT ▸ T.2.2)⟩, Subtype.ext hT⟩

namespace SubsetFamily

/-- **Sets of entries of tuples.** -/
theorem hasFiniteFieldFibres_tuples (J : Type u) [Finite J] [Nonempty J] :
    HasFiniteFieldFibres (tuples X J).subset := fun K S hK => by
  refine ⟨(Set.Finite.pi fun _ : J => S.2.1).subset fun c hc j _ => ?_, fun L _ i a ha => ?_⟩
  · exact (congrArg Subtype.val hc : Set.range c = S.1).le ⟨j, rfl⟩
  · have hi := injective_map_of_isField (X := X) hK i
    have h : Set.range a = (algebraPoints X).map i '' S.1 := congrArg Subtype.val ha
    choose c hc hca using fun j => h.le ⟨j, rfl⟩
    refine ⟨c, ⟨Subtype.ext (Set.Subset.antisymm (Set.range_subset_iff.2 hc) fun y hy => ?_),
      funext hca⟩, fun c' hc' => funext fun j => hi ((congrFun hc'.2 j).trans (hca j).symm)⟩
    obtain ⟨j, hj⟩ := h.ge ⟨y, hy, rfl⟩
    exact ⟨j, hi ((hca j).trans hj)⟩

/-- **Unions.** -/
theorem hasFiniteFieldFibres_union {A B : SubsetFamily X} (hA : HasFiniteFieldFibres A.subset)
    (hB : HasFiniteFieldFibres B.subset) : HasFiniteFieldFibres (union A B).subset := by
  intro K S hK
  have hS : {T : (finiteSubsets (algebraPoints X)).obj K | T.1 ⊆ S.1}.Finite :=
    S.2.1.finite_subsets.preimage Subtype.val_injective.injOn
  have key {C : SubsetFamily X} (hC : HasFiniteFieldFibres C.subset) :
      {c | (C.subset.app K c).1 ⊆ S.1}.Finite ∧ ∀ (L : CommAlgCat.{u} k) [Nontrivial L] (i : K ⟶ L)
        (a : C.index.obj L), (C.subset.app L a).1 ⊆ ((finiteSubsets (algebraPoints X)).map i S).1 →
          ∃! c, C.index.map i c = a := by
    refine ⟨(hS.biUnion fun T _ => (hC K T hK).1).subset fun c hc => ?_, fun L _ i a ha => ?_⟩
    · exact Set.mem_biUnion (x := C.subset.app K c) hc rfl
    · obtain ⟨T, hT⟩ := exists_map_finiteSubsets_eq i ha
      obtain ⟨c, hc, hc'⟩ := (hC K T hK).2 L i a hT.symm
      refine ⟨c, hc.2, fun c' h => hc' c' ⟨injective_map_finiteSubsets hK i ?_, h⟩⟩
      rw [hT, ← h]
      exact (NatTrans.naturality_apply C.subset i c').symm
  refine ⟨((key hA).1.prod (key hB).1).subset fun p hp => ?_, fun L _ i a ha => ?_⟩
  · have h : (A.subset.app K p.1).1 ∪ (B.subset.app K p.2).1 = S.1 := congrArg Subtype.val hp
    exact ⟨Set.subset_union_left.trans h.le, Set.subset_union_right.trans h.le⟩
  · have h : (A.subset.app L a.1).1 ∪ (B.subset.app L a.2).1 =
      ((finiteSubsets (algebraPoints X)).map i S).1 := congrArg Subtype.val ha
    obtain ⟨c, hc, hc'⟩ := (key hA).2 L i a.1 (Set.subset_union_left.trans h.le)
    obtain ⟨d, hd, hd'⟩ := (key hB).2 L i a.2 (Set.subset_union_right.trans h.le)
    have e : (union A B).index.map i (c, d) = a := Prod.ext hc hd
    refine ⟨(c, d), ⟨injective_map_finiteSubsets hK i ?_, e⟩, fun p hp => Prod.ext
      (hc' _ (congrArg (fun q : (union A B).index.obj L => q.1) hp.2))
      (hd' _ (congrArg (fun q : (union A B).index.obj L => q.2) hp.2))⟩
    rw [← ha, ← e]
    exact (NatTrans.naturality_apply (union A B).subset i _).symm

end SubsetFamily

namespace FramedFamily

variable (x : (algebraPoints X).sections)

/-- The point alone. -/
theorem hasFiniteFieldFibres_point : HasFiniteFieldFibres (point x).obj.subset := fun K S hK => by
  refine ⟨Set.toFinite (α := PUnit.{u + 1}) _, fun L _ i a ha =>
    ⟨PUnit.unit, ⟨injective_map_finiteSubsets hK i ?_, rfl⟩, fun _ _ => rfl⟩⟩
  rw [← ha]
  exact (NatTrans.naturality_apply (point x).obj.subset i _).symm

/-- All subsets that contain a point. -/
theorem hasFiniteFieldFibres_all : HasFiniteFieldFibres (all x).obj.subset := fun K S hK => by
  refine ⟨Set.Subsingleton.finite fun a ha b hb => Subtype.ext (ha.trans hb.symm),
    fun L _ i a ha => ?_⟩
  have h : x.1 L ∈ (algebraPoints X).map i '' S.1 := (congrArg Subtype.val ha).le a.2
  obtain ⟨y, hy, h⟩ := h
  obtain rfl : y = x.1 K := injective_map_of_isField hK i (h.trans (x.2 i).symm)
  exact ⟨⟨S, hy⟩, ⟨rfl, Subtype.ext ha.symm⟩, fun c hc => Subtype.ext hc.1⟩

end FramedFamily

end SatakeTheory.CoarseFunctor

end
