import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanAdjointable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples

/-!
# Families of finite subsets with a pushforward to the Ran space

Let `X` be a proper curve.  Pullback along the map from the indices of a family of finite subsets
to the Ran space has a universal left adjoint for tuples, for a point, for all finite subsets, and
for those that contain a point, and unions of families inherit this property.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SubsetFamily.IsAdjointable`: the property.
* `SatakeTheory.CoarseFunctor.SubsetFamily.IsAdjointable.union`: unions.
* `SatakeTheory.CoarseFunctor.SubsetFamily.isAdjointable_tuples`,
  `SatakeTheory.CoarseFunctor.FramedFamily.isAdjointable_point`,
  `SatakeTheory.CoarseFunctor.FramedFamily.isAdjointable_all`: the examples.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  Opposite
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Functors

variable {F F' G G' : CommAlgCat.{u} k ⥤ Type u}

/-- Universally left adjointable maps compose. -/
theorem isUniversallyLeftAdjointable_functorDeRham_comp {f : F ⟶ G} {g : G ⟶ G'}
    (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f))
    (hg : IsUniversallyLeftAdjointable ((functorDeRham k).map g)) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (f ≫ g)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  rw [Functor.map_comp]
  exact IsUniversallyLeftAdjointable.comp (fun A t => hf.isLeftAdjointableAt_field _) hg

/-- Universally left adjointable maps are stable under base change. -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_isPullback {a : F ⟶ G} {b : F ⟶ F'}
    {f : G ⟶ G'} {g : F' ⟶ G'} (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f))
    (sq : IsPullback a b f g) : IsUniversallyLeftAdjointable ((functorDeRham k).map b) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact hf.functorDeRham_of_isPullback sq

/-- The product with a functor keeps universally left adjointable maps. -/
theorem isUniversallyLeftAdjointable_functorDeRham_prodLeft {f : F ⟶ F'}
    (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f)) (G : CommAlgCat.{u} k ⥤ Type u) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (FunctorToTypes.prod.lift
      (FunctorToTypes.prod.fst ≫ f) FunctorToTypes.prod.snd :
        FunctorToTypes.prod F G ⟶ FunctorToTypes.prod F' G)) :=
  isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := FunctorToTypes.prod.fst)
    (g := FunctorToTypes.prod.fst) hf
    (IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ h => Prod.ext h.1 (congrArg (fun r : F'.obj R × G.obj R => r.2) h.2),
        fun p q h => ⟨(p, q.2), rfl, Prod.ext h rfl⟩⟩)

/-- The product of a functor with universally left adjointable maps. -/
theorem isUniversallyLeftAdjointable_functorDeRham_prodRight {f : F ⟶ F'}
    (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f)) (G : CommAlgCat.{u} k ⥤ Type u) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (FunctorToTypes.prod.lift
      FunctorToTypes.prod.fst (FunctorToTypes.prod.snd ≫ f) :
        FunctorToTypes.prod G F ⟶ FunctorToTypes.prod G F')) :=
  isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := FunctorToTypes.prod.snd)
    (g := FunctorToTypes.prod.snd) hf
    (IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ h => Prod.ext (congrArg (fun r : G.obj R × F'.obj R => r.1) h.2) h.1,
        fun p q h => ⟨(q.1, p), rfl, Prod.ext rfl h⟩⟩)

/-- **Products of universally left adjointable maps.** -/
theorem isUniversallyLeftAdjointable_functorDeRham_prod {f : F ⟶ F'} {g : G ⟶ G'}
    (hf : IsUniversallyLeftAdjointable ((functorDeRham k).map f))
    (hg : IsUniversallyLeftAdjointable ((functorDeRham k).map g))
    {h : FunctorToTypes.prod F G ⟶ FunctorToTypes.prod F' G'}
    (h₁ : h ≫ FunctorToTypes.prod.fst = FunctorToTypes.prod.fst ≫ f)
    (h₂ : h ≫ FunctorToTypes.prod.snd = FunctorToTypes.prod.snd ≫ g) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map h) := by
  have e : h = FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ f) FunctorToTypes.prod.snd ≫
      FunctorToTypes.prod.lift FunctorToTypes.prod.fst (FunctorToTypes.prod.snd ≫ g) := by
    change FunctorToTypes.prod.lift (h ≫ FunctorToTypes.prod.fst)
      (h ≫ FunctorToTypes.prod.snd) = _
    rw [h₁, h₂]
    rfl
  rw [e]
  exact isUniversallyLeftAdjointable_functorDeRham_comp
    (isUniversallyLeftAdjointable_functorDeRham_prodLeft hf G)
    (isUniversallyLeftAdjointable_functorDeRham_prodRight hg F')

/-- Isomorphisms are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_isIso (f : F ⟶ G) [IsIso f] :
    IsUniversallyLeftAdjointable ((functorDeRham k).map f) := by
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  have hT : IsIso T.hom := inferInstanceAs (IsIso (𝟙 _))
  let t (H : CommAlgCat.{u} k ⥤ Type u) : H ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj T :=
    { app R := ↾fun _ => Over.mkIdTerminal.from _
      naturality R R' g := by
        ext
        exact Over.mkIdTerminal.hom_ext _ _ }
  have : IsClosedImmersion (𝟙 T : T ⟶ T).left := inferInstanceAs (IsClosedImmersion (𝟙 T.left))
  refine isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := t F) (g := t G)
    (ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion (𝟙 T)
      ⟨inferInstance, inferInstance, inferInstance⟩) (IsPullback.of_vert_isIso ⟨?_⟩)
  ext
  exact Over.mkIdTerminal.hom_ext _ _

end Functors

variable {X : Over (Spec (CommRingCat.of k))}

namespace SubsetFamily

variable {A B : SubsetFamily X} {U : Subfunctor (finiteSubsets (algebraPoints X))}

/-- Pullback from the Ran space to the indices has a left adjoint, universally. -/
def IsAdjointable (A : SubsetFamily X) : Prop :=
  IsUniversallyLeftAdjointable ((functorDeRham k).map A.subset)

/-- **An adjointable family of subsets of a kind is adjointable over all subsets of this kind.** -/
theorem IsAdjointable.toKind (hA : A.IsAdjointable) (h : ∀ R n, A.subset.app R n ∈ U.obj R) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (toKind h).index) :=
  isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := 𝟙 _) (g := U.ι) hA
    (IsPullback.of_forall_isPullback_app fun _ => (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun _ _ h => h.1, fun p _ h => ⟨p, rfl, Subtype.ext h⟩⟩)

/-- **All subsets of a kind form an adjointable family** if adjointable families of such subsets
reach all of them. -/
theorem isAdjointable_ofKind {ι₀ : Type u} {A : ι₀ → SubsetFamily X}
    (hA : ∀ a, (A a).IsAdjointable) (h : ∀ a R n, (A a).subset.app R n ∈ U.obj R)
    (hsurj : ∀ R, ∀ S ∈ U.obj R, ∃ a n, (A a).subset.app R n = S) : (ofKind U).IsAdjointable := by
  refine isUniversallyLeftAdjointable_of_pieces (fun a => (SubsetFamily.toKind (h a)).index) _
    (fun a => (hA a).toKind (h a)) (fun a => ?_) fun R _ S => ?_
  · rw [← Functor.map_comp]
    exact hA a
  · obtain ⟨a, n, hn⟩ := hsurj R S.1 S.2
    exact ⟨a, n, Subtype.ext hn⟩

/-- Two tuples are one tuple. -/
def marksSum (F : CommAlgCat.{u} k ⥤ Type u) (ι ι' : Type u) :
    FunctorToTypes.prod (marks F ι) (marks F ι') ≅ marks F (ι ⊕ ι') :=
  NatIso.ofComponents (fun R => (Equiv.sumArrowEquivProdArrow ι ι' (F.obj R)).symm.toIso)
    fun f => by
      ext p
      exact funext fun i => by cases i <;> rfl

variable (X) in
omit [CharZero k] in
/-- The union of the sets of entries of two tuples. -/
theorem marksSum_hom_rangeMarks (ι ι' : Type u) [Finite ι] [Nonempty ι] [Finite ι'] [Nonempty ι'] :
    (marksSum (algebraPoints X) ι ι').hom ≫ rangeMarks X (ι ⊕ ι') =
      (union (tuples X ι) (tuples X ι')).subset := by
  ext R p
  exact Subtype.ext (Set.Sum.elim_range p.1 p.2)

variable (X) in
omit [CharZero k] in
/-- Finite subsets are sets of entries of tuples. -/
theorem exists_tuples_subset (R : CommAlgCat.{u} k) (S : (finiteSubsets (algebraPoints X)).obj R) :
    ∃ (n : ULift.{u} ℕ) (y : (tuples X (ULift.{u} (Fin (n.down + 1)))).index.obj R),
      (tuples X (ULift.{u} (Fin (n.down + 1)))).subset.app R y = S := by
  have : Finite S.1 := S.2.1.to_subtype
  have : Nonempty S.1 := S.2.2.to_subtype
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin S.1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2
    (Fin.pos_iff_nonempty.2 ⟨f (Classical.arbitrary _)⟩)
  let e : ULift.{u} (Fin (n + 1)) ≃ S.1 := Equiv.ulift.trans f.symm
  refine ⟨ULift.up n, fun i => (e i).1, Subtype.ext ?_⟩
  change Set.range (Subtype.val ∘ e) = S.1
  rw [e.surjective.range_comp, Subtype.range_coe]

variable (X) [IsProper X.hom]

/-- **The tuples are an adjointable family.** -/
theorem isAdjointable_tuples (ι : Type u) [Finite ι] [Nonempty ι] : (tuples X ι).IsAdjointable :=
  isUniversallyLeftAdjointable_rangeMarks X ι

/-- Unions of sets of entries of tuples are an adjointable family. -/
theorem isAdjointable_union_tuples (ι ι' : Type u) [Finite ι] [Nonempty ι] [Finite ι']
    [Nonempty ι'] : (union (tuples X ι) (tuples X ι')).IsAdjointable := by
  have h := isUniversallyLeftAdjointable_functorDeRham_comp
    (isUniversallyLeftAdjointable_functorDeRham_of_isIso (marksSum (algebraPoints X) ι ι').hom)
    (isUniversallyLeftAdjointable_rangeMarks X (ι ⊕ ι'))
  rwa [marksSum_hom_rangeMarks] at h

/-- **Unions of pairs of finite subsets are an adjointable family.** -/
theorem isAdjointable_subsetUnion :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (subsetUnion (algebraPoints X))) := by
  let T (n : ULift.{u} ℕ) := tuples X (ULift.{u} (Fin (n.down + 1)))
  let g (n : ULift.{u} ℕ × ULift.{u} ℕ) : FunctorToTypes.prod (T n.1).index (T n.2).index ⟶
      subsetPairs (algebraPoints X) := FunctorToTypes.prod.lift
    (FunctorToTypes.prod.fst ≫ (T n.1).subset) (FunctorToTypes.prod.snd ≫ (T n.2).subset)
  refine isUniversallyLeftAdjointable_of_pieces g _ (fun n => ?_) (fun n => ?_) fun R _ S => ?_
  · exact isUniversallyLeftAdjointable_functorDeRham_prod (isAdjointable_tuples X _)
      (isAdjointable_tuples X _) rfl rfl
  · rw [← Functor.map_comp]
    exact isAdjointable_union_tuples X _ _
  · obtain ⟨n, y, hy⟩ := exists_tuples_subset X R S.1
    obtain ⟨m, z, hz⟩ := exists_tuples_subset X R S.2
    exact ⟨(n, m), (y, z), Prod.ext hy hz⟩

variable {X}

/-- **Unions of adjointable families are adjointable.** -/
theorem IsAdjointable.union (hA : A.IsAdjointable) (hB : B.IsAdjointable) :
    (union A B).IsAdjointable :=
  isUniversallyLeftAdjointable_functorDeRham_comp
    (isUniversallyLeftAdjointable_functorDeRham_prod hA hB rfl rfl) (isAdjointable_subsetUnion X)

end SubsetFamily

namespace FramedFamily

variable [IsProper X.hom] (x : (algebraPoints X).sections)

/-- The point as a constant tuple. -/
def pointTuple (ι : Type u) [Finite ι] [Nonempty ι] : (point x).obj ⟶ .tuples X ι where
  index :=
    { app R := ↾fun _ _ => x.1 R
      naturality R R' f := by
        ext
        exact funext fun _ => (x.2 f).symm }
  subset_le R _ := Set.range_subset_iff.2 fun _ => rfl

omit [CharZero k] [IsProper X.hom] in
theorem pointTuple_subset (ι : Type u) [Finite ι] [Nonempty ι] :
    (pointTuple x ι).index ≫ (SubsetFamily.tuples X ι).subset = (point x).obj.subset := by
  ext R
  exact Subtype.ext (Set.range_const (c := x.1 R))

/-- **The point is an adjointable part of the curve.** -/
theorem isUniversallyLeftAdjointable_pointTuple (ι : Type u) [Unique ι] :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (pointTuple x ι).index) := by
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let d : T ⟶ X := x.1 (CommAlgCat.of k k)
  have hT : IsIso T.hom := inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  have : IsClosedImmersion (d.left ≫ X.hom) := (Over.w d).symm ▸ inferInstance
  have : IsClosedImmersion d.left := IsClosedImmersion.of_comp d.left X.hom
  have hS (R : CommAlgCat.{u} k) : Subsingleton (op R ⟶ op (CommAlgCat.of k k)) :=
    ⟨fun f g => Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Subsingleton.elim _ _))⟩
  have hS' (R : CommAlgCat.{u} k) : Subsingleton
      (((Scheme.schemePoints (CommRingCat.of k)).obj T).obj R) :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv.symm.subsingleton
  let a : (point x).obj.index ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj T :=
    { app R := ↾fun _ => (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (Algebra.ofId k R)).op
      naturality R R' f := by
        ext
        exact (hS' R').elim _ _ }
  have : ∀ R, IsIso (a.app R) := fun R => (isIso_iff_bijective _).2
    ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, (hS' R).elim _ _⟩⟩
  have : IsIso a := NatIso.isIso_of_isIso_app a
  let c : (SubsetFamily.tuples X ι).index ⟶ algebraPoints X :=
    { app R := ↾fun y => y default }
  have : ∀ R, IsIso (c.app R) := fun R => (isIso_iff_bijective _).2
    (Equiv.funUnique ι ((algebraPoints X).obj R)).bijective
  have : IsIso c := NatIso.isIso_of_isIso_app c
  refine isUniversallyLeftAdjointable_functorDeRham_of_isPullback (a := a) (g := c)
    (b := (pointTuple x ι).index) (f := (Scheme.schemePoints (CommRingCat.of k)).map d)
    (ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion d
      ⟨inferInstance, inferInstance, inferInstance⟩) (IsPullback.of_horiz_isIso ⟨?_⟩)
  ext R
  exact x.2 (CommAlgCat.ofHom (Algebra.ofId k R))

/-- **A point is an adjointable family.** -/
theorem isAdjointable_point : (point x).obj.IsAdjointable := by
  rw [SubsetFamily.IsAdjointable, ← pointTuple_subset x PUnit]
  exact isUniversallyLeftAdjointable_functorDeRham_comp
    (isUniversallyLeftAdjointable_pointTuple x PUnit) (SubsetFamily.isAdjointable_tuples X PUnit)

/-- **The finite subsets that contain a point are an adjointable family.** -/
theorem isAdjointable_all : (all x).obj.IsAdjointable := by
  refine SubsetFamily.isAdjointable_ofKind
    (A := fun n : ULift.{u} ℕ => ((point x).extend (.tuples X (ULift.{u} (Fin (n.down + 1))))).obj)
    (fun n => (isAdjointable_point x).union (SubsetFamily.isAdjointable_tuples X _))
    (fun n => ((point x).extend _).property) fun R S hS => ?_
  obtain ⟨n, y, hy⟩ := SubsetFamily.exists_tuples_subset X R S
  refine ⟨n, (PUnit.unit, y), Subtype.ext ?_⟩
  exact (congrArg (fun T : (finiteSubsets (algebraPoints X)).obj R => {x.1 R} ∪ T.1) hy).trans
    (Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 hS))

end FramedFamily

end SatakeTheory.CoarseFunctor

end
