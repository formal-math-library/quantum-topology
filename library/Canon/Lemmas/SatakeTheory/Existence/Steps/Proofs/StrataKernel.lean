import Canon.Lemmas.SatakeTheory.Existence.Steps.NilpotentKernel
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.PairLabels
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Morphisms of sheaves that vanish on the strata of labelled points

Let the points of a prestack come with finitely many labelled points of a smooth projective curve
over their reduced algebras.  On the stratum of a partition of the labels the points agree along the
partition and have disjoint graphs otherwise.  The morphisms of sheaves that vanish on all strata
are nilpotent.

## Main definitions and results

* `SatakeTheory.SheafHomotopy`, `SatakeTheory.sheafHomotopyMap`: sheaves and pullback.
* `SatakeTheory.PointLabels.strataClass`: the morphisms that vanish on the strata.
* `SatakeTheory.PointLabels.isNilpotentClass_strataClass`: they are nilpotent.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Simplicial Opposite ClassicalLanglands
  DerivedGeometry InfinityCat LanglandsStatement Pretriangulated

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U V T : Prestack k}

variable (U) in
/-- The triangulated category of sheaves on a prestack. -/
@[reducible] def SheafHomotopy := StableHomotopy (isStableCategory_qcoh U)

/-- Pullback of sheaves. -/
def sheafHomotopyMap (f : U ⟶ V) : SheafHomotopy V ⥤ SheafHomotopy U :=
  StableHomotopy.map _ _ (underlyingPullback f)

/-- Pullback is exact. -/
theorem isExactFunctor_sheafHomotopyMap (f : U ⟶ V) : IsExactFunctor (sheafHomotopyMap f) := by
  exact StableHomotopy.isExactFunctor_map.{u} (hC := isStableCategory_qcoh V)
    (hD := isStableCategory_qcoh U) (preservesSmallColimits_underlyingPullback_field f)

/-- Pullback along a composite. -/
theorem sheafHomotopyMap_comp (f : U ⟶ V) (g : V ⟶ T) :
    sheafHomotopyMap (f ≫ g) = sheafHomotopyMap g ⋙ sheafHomotopyMap f :=
  sheafPullback_comp f g

/-- Sheaves and pullbacks over a commutative square: a morphism that vanishes on one side does so on
the common part. -/
theorem map_map_eq_zero {S S' T' : Prestack k} {a : S' ⟶ S} {b : S ⟶ T} {c : S' ⟶ T'} {d : T' ⟶ T}
    (h : a ≫ b = c ≫ d) {A B : SheafHomotopy T} {f : A ⟶ B}
    (hf : (sheafHomotopyMap b).map f = 0) :
    (sheafHomotopyMap c).map ((sheafHomotopyMap d).map f) = 0 := by
  have key : ∀ {F G : SheafHomotopy T ⥤ SheafHomotopy S'}, F = G → F.map f = 0 → G.map f = 0 := by
    rintro _ _ rfl h
    exact h
  refine key (F := sheafHomotopyMap b ⋙ sheafHomotopyMap a) (G := sheafHomotopyMap d ⋙
    sheafHomotopyMap c) (by rw [← sheafHomotopyMap_comp, h, sheafHomotopyMap_comp]) ?_
  rw [Functor.comp_map, hf, (isExactFunctor_sheafHomotopyMap _).map_zero]

/-- A morphism that vanishes on a prestack with a section does so. -/
theorem eq_zero_of_section {a : U ⟶ V} {b : V ⟶ U} (h : a ≫ b = 𝟙 U) {A B : SheafHomotopy U}
    {f : A ⟶ B} (hf : (sheafHomotopyMap b).map f = 0) : f = 0 := by
  have key : ∀ {F : SheafHomotopy U ⥤ SheafHomotopy U}, F = 𝟭 _ → F.map f = 0 → f = 0 := by
    rintro _ rfl h
    exact h
  refine key (F := sheafHomotopyMap b ⋙ sheafHomotopyMap a) ?_ ?_
  · rw [← sheafHomotopyMap_comp, h]
    exact congrArg Cat.Hom.toFunctor (qcohHo.map_id (op U))
  · rw [Functor.comp_map, hf, (isExactFunctor_sheafHomotopyMap _).map_zero]

omit [CharZero k] in
/-- The subprestack on all points has a section. -/
theorem exists_section_subprestackMap {P : Set (U.points _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) (h : ∀ z, z ∈ P) :
    ∃ s : U ⟶ subprestack U hP, s ≫ subprestackMap U hP = 𝟙 U :=
  ⟨ObjectProperty.homMk (Over.homMk (SSet.Subcomplex.lift (𝟙 _)
    (InfinityCat.range_le_fullSubcomplex _ fun z => h z)) rfl), rfl⟩

/-- A right adjoint. -/
theorem exists_rightAdjoint_sheafHomotopyMap {f : U ⟶ V}
    (h : ∃ (G : qcohHo.obj (op U) ⥤ qcohHo.obj (op V)) (adj : sheafPullback f ⊣ G),
      IsIso adj.counit) :
    ∃ (G : SheafHomotopy U ⥤ SheafHomotopy V) (adj : sheafHomotopyMap f ⊣ G), IsIso adj.counit :=
  h

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type}

namespace PointLabels

variable (x : PointLabels X W ι) (t : U ⟶ deRham W) (i j : ι)

/-- **Composites vanish** when the first morphism does where two labels are disjoint and the second
one where they agree. -/
theorem comp_eq_zero {A B M : SheafHomotopy U} {f : A ⟶ B} {g : B ⟶ M}
    (hf : (sheafHomotopyMap (subprestackMap U _ : (x.pair i j).part ⊥ ⊥ t ⟶ U)).map f = 0)
    (hg : (sheafHomotopyMap (subprestackMap U
      (subprestack.preimage_closed (x.cutOut i j).deRhamSet_closed t))).map g = 0) : f ≫ g = 0 := by
  obtain ⟨G, adj, hadj⟩ := exists_rightAdjoint_sheafHomotopyMap ((x.pair i j).exists_rightAdjoint t)
  obtain ⟨D, f', d, hD, rfl⟩ := (isExactFunctor_sheafHomotopyMap _).exists_factor adj hf
  have hac : Tori.AcyclicOver t {a | x.IsDisjoint i j a} D := fun y hy =>
    (isZero_restrict_iff _ D).1 hD y ⟨fun _ _ h => congrArg ((x.pair i j).point · _) h, by
      have h := IsDisjoint.symm (isReduced_obj_deRhamPoints _) hy
      rintro (_ | _) (_ | _) hij
      exacts [(hij rfl).elim, hy, h, (hij rfl).elim]⟩
  let r := sheafHomotopyMap (subprestackMap U
    (subprestack.preimage_closed (x.cutOut i j).deRhamSet_closed t))
  have h₁ : r.map (d ≫ g) = r.map 0 := by
    rw [r.map_comp, hg, comp_zero, (isExactFunctor_sheafHomotopyMap _).map_zero]
  have h₂ : d ≫ g = 0 := (hac.bijective_map (x.cutOut i j) M).1 h₁
  rw [Category.assoc, h₂, comp_zero]

variable {i j}

/-- The morphisms of sheaves that vanish on the strata: where the labels agree along a partition and
are disjoint otherwise. -/
def strataClass : MorphismProperty (SheafHomotopy U) := fun _ _ f =>
  ∀ R : Setoid ι, (sheafHomotopyMap (subprestackMap U _ : x.part R R t ⟶ U)).map f = 0

omit [IsSmoothProjectiveCurve X.hom] in
/-- Morphisms that vanish on the strata do so on every prestack over the given one. -/
theorem strataClass_comp (r : V ⟶ U) :
    x.strataClass t ≤ (x.strataClass (r ≫ t)).inverseImage (sheafHomotopyMap r) :=
  fun _ _ _ hf R => map_map_eq_zero (subprestack.change_ι x.deRhamSet_locus_closed t r) (hf R)

/-- **Composites of morphisms that vanish on the strata** are zero, as soon as there are enough
factors. -/
theorem isNilpotentClass_strataClass [Finite ι] : IsNilpotentClass (x.strataClass t) := by
  classical
  have := Fintype.ofFinite ι
  have key (s : Finset (ι × ι)) : ∀ {V : Prestack k} (r : V ⟶ deRham W),
      (∀ p ∉ s, (∀ z, (Hom.points r).app _ z ∈ deRhamSet W {a | x.point p.1 a = x.point p.2 a}) ∨
        ∀ z, (Hom.points r).app _ z ∈ deRhamSet W ((x.pair p.1 p.2).locus ⊥ ⊥)) →
      IsNilpotentClass (x.strataClass r) := by
    induction s using Finset.induction with
    | empty =>
      intro V r h
      let R : Setoid ι :=
        { r i j := ∀ z, (Hom.points r).app _ z ∈ deRhamSet W {a | x.point i a = x.point j a}
          iseqv := ⟨fun _ _ => rfl, fun h z => (h z).symm, fun h h' z => (h z).trans (h' z)⟩ }
      obtain ⟨s, hs⟩ := exists_section_subprestackMap (subprestack.preimage_closed
        (x.deRhamSet_locus_closed (R := R) (C := R)) r) fun z => ⟨fun i j hij => hij z,
          fun i j hij => ((h (i, j) (Finset.notMem_empty _)).resolve_left hij z).2 false true
            Bool.false_ne_true⟩
      exact .of_eq_zero fun A B f hf => eq_zero_of_section hs (hf R)
    | insert p s hp ih =>
      intro V r h
      refine .of_pair (F := sheafHomotopyMap (subprestackMap V _ : (x.pair p.1 p.2).part ⊥ ⊥ r ⟶ V))
        (G := sheafHomotopyMap (subprestackMap V
          (subprestack.preimage_closed (x.cutOut p.1 p.2).deRhamSet_closed r)))
        (ih (subprestackMap V _ ≫ r) fun q hq => ?_) (ih (subprestackMap V _ ≫ r) fun q hq => ?_)
        (x.strataClass_comp r _) (x.strataClass_comp r _)
        fun _ _ _ f g hf hg => x.comp_eq_zero r p.1 p.2 hf hg
      · by_cases hpq : q = p
        · subst hpq
          exact .inr fun z => ((InfinityCat.vertex_mem_fullSubcomplex_iff z.1).1 z.2 :)
        · exact (h q (by simp [hpq, hq])).imp (fun h z => h _) fun h z => h _
      · by_cases hpq : q = p
        · subst hpq
          exact .inl fun z => ((InfinityCat.vertex_mem_fullSubcomplex_iff z.1).1 z.2 :)
        · exact (h q (by simp [hpq, hq])).imp (fun h z => h _) fun h z => h _
  exact key Finset.univ t fun p hp => (hp (Finset.mem_univ p)).elim

end PointLabels

end SatakeTheory

end
