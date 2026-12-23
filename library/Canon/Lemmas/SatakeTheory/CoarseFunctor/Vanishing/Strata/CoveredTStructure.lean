import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalColimit
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# t-structures with a given connective part

Let `R i` be exact functors from a triangulated category to categories with t-structures, that
preserve coproducts and have left adjoints `L i`.  The objects whose `R i` are in degrees at least
one are the coconnective part of a t-structure, without any assumption of compactness: every object
is covered, in degrees at most zero, by the values of the `L i` at truncations, and the telescope of
the successive covers is the connective part of the object.  A class of objects closed under
suspension, extensions and coproducts is the connective part of this t-structure as soon as it
contains these values and meets the coconnective part in zero.

So a t-structure can be glued from one on each stratum of a stratification: the class of the objects
that are connective on every stratum is preserved by restriction to closed unions of strata.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.vanishing`: the objects at which all functors of a family vanish.
* `SatakeTheory.CoarseFunctor.exists_tStructure_of_covers`: homological functors.
* `SatakeTheory.CoarseFunctor.exists_tStructure_of_adjunctions`: right adjoints.
-/

universe w v v' u

open CategoryTheory Category Limits Pretriangulated Triangulated Triangulated.CompactThick
  Triangulated.HomologicalColimit

namespace SatakeTheory.CoarseFunctor

section Support

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (F : C ⥤ AddCommGrpCat.{v'})

/-- A restriction to a finite set of summands followed by the one to a larger set. -/
theorem sigmaRestrict_comp_of_subset {J : Type w} (Y : J → C) {s t : Finset J} (h : s ⊆ t) :
    sigmaRestrict Y s ≫ sigmaRestrict Y t = sigmaRestrict Y s := by
  conv_lhs => rw [sigmaRestrict, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [assoc, ι_sigmaRestrict_of_mem Y (h hj)]

/-- Elements of the value at a coproduct have finite support, for a functor to abelian groups that
preserves coproducts. -/
theorem exists_map_sigmaRestrict_eq {J : Type w} [PreservesColimitsOfShape (Discrete J) F]
    (Y : J → C) (x : F.obj (∐ Y)) : ∃ s : Finset J, F.map (sigmaRestrict Y s) x = x := by
  classical
  have hmono {s t : Finset J} (h : s ⊆ t) {x : F.obj (∐ Y)}
      (hs : F.map (sigmaRestrict Y s) x = x) : F.map (sigmaRestrict Y t) x = x := by
    rw [← hs, ← ConcreteCategory.comp_apply, ← F.map_comp, sigmaRestrict_comp_of_subset Y h]
  let S : AddSubgroup (F.obj (∐ Y)) :=
    { carrier := {x | ∃ s : Finset J, F.map (sigmaRestrict Y s) x = x}
      zero_mem' := ⟨∅, map_zero _⟩
      add_mem' := by
        rintro x y ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s ∪ t, by rw [map_add, hmono Finset.subset_union_left hs,
          hmono Finset.subset_union_right ht]⟩
      neg_mem' := by
        rintro x ⟨s, hs⟩
        exact ⟨s, by rw [map_neg, hs]⟩ }
  let q : F.obj (∐ Y) ⟶ AddCommGrpCat.of (F.obj (∐ Y) ⧸ S) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  have hq : q = 0 := (isColimitOfPreserves F (coproductIsCoproduct Y)).hom_ext fun ⟨j⟩ => by
    ext y
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨{j}, ?_⟩
    change F.map (sigmaRestrict Y {j}) (F.map (Sigma.ι Y j) y) = F.map (Sigma.ι Y j) y
    rw [← ConcreteCategory.comp_apply, ← F.map_comp,
      ι_sigmaRestrict_of_mem Y (Finset.mem_singleton_self j)]
  exact (QuotientAddGroup.eq_zero_iff x).1 (congrArg (fun f => f.hom x) hq)

variable [F.Additive]

omit [HasCoproducts.{w} C] in
/-- The value of an additive functor on a sum of maps. -/
theorem map_sum_apply {X Y : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (x : F.obj X) :
    F.map (∑ j ∈ s, f j) x = ∑ j ∈ s, F.map (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, F.map_zero]
    rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, F.map_add]
    rfl

variable (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1))
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]

/-- One minus the shift is injective on the value at the coproduct of a sequence. -/
theorem map_telescopeMap_injective : Function.Injective (F.map (telescopeMap.{w} W t)) := by
  refine (injective_iff_map_eq_zero (F.map (telescopeMap.{w} W t)).hom).2 fun x hx => ?_
  obtain ⟨s, hs⟩ := exists_map_sigmaRestrict_eq F (fun n : ULift.{w} ℕ => W n.down) x
  rw [← hs, sigmaRestrict, map_sum_apply]
  refine Finset.sum_eq_zero fun ⟨j⟩ _ => ?_
  rw [← telescopeMap_telescopeTo W t j, assoc, F.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg _ hx).trans (map_zero _)

omit [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F] F [F.Additive] in
/-- The maps from the members of a sequence to an object below its telescope are compatible. -/
theorem ι_comp_of_telescopeMap_comp {A : C} {p : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ A}
    (hp : telescopeMap.{w} W t ≫ p = 0) (k : ℕ) :
    Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ ≫ p =
      t k ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k + 1⟩ ≫ p := by
  have h₀ : Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ ≫ telescopeMap.{w} W t ≫ p = 0 := by
    rw [hp, comp_zero]
  rw [← sub_eq_zero]
  simpa [telescopeMap, Preadditive.sub_comp] using h₀

omit [F.Additive] in
/-- The elements that come from the coproduct of a sequence to an object below the telescope come
from a member of the sequence. -/
theorem exists_map_ι_comp_eq {A : C} {p : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ A}
    (hp : telescopeMap.{w} W t ≫ p = 0) (x : F.obj (∐ fun n : ULift.{w} ℕ => W n.down)) :
    ∃ (N : ℕ) (z : F.obj (W N)),
      F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨N⟩ ≫ p) z = F.map p x := by
  let T : ULift.{w} ℕ → C := fun n => W n.down
  have hpush {k M : ℕ} (hk : k ≤ M) :
      Sigma.ι T ⟨k⟩ ≫ p = stepTo W t k M ≫ Sigma.ι T ⟨M⟩ ≫ p := by
    induction hk with
    | refl => rw [stepTo_self, id_comp]
    | @step m hm ih => rw [← stepTo_comp _ _ hm, assoc, ← ι_comp_of_telescopeMap_comp W t hp, ih]
  obtain ⟨s, hs⟩ := exists_map_sigmaRestrict_eq F T x
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ s, k.down ≤ N :=
    ⟨s.sup fun k => k.down, fun k hk => Finset.le_sup (f := fun k => k.down) hk⟩
  refine ⟨N, F.map (∑ k ∈ s, sigmaProj T k ≫ stepTo W t k.down N) x, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, Preadditive.sum_comp]
  conv_rhs => rw [← hs, ← ConcreteCategory.comp_apply, ← F.map_comp, sigmaRestrict,
    Preadditive.sum_comp]
  refine congrArg (F.map · x) (Finset.sum_congr rfl fun k hk => ?_)
  rw [assoc, assoc, ← hpush (hN k hk)]

end Support

section TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {J : Type*} (H : J → C ⥤ AddCommGrpCat.{v'})

/-- The objects at which all functors of a family vanish. -/
def vanishing : ObjectProperty C := fun X => ∀ j, IsZero ((H j).obj X)

variable [∀ j, (H j).IsHomological] [∀ j, (H j).Additive]

/-- **A map is extended so as to kill its kernel** by an object that covers its cone. -/
theorem exists_killing_extension {A X : C} (a : A ⟶ X) {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (hP : ∀ Z, ∃ (W : C) (f : W ⟶ Z), P W ∧ ∀ j, Function.Surjective ((H j).map f)) :
    ∃ (A' : C) (s : A ⟶ A') (a' : A' ⟶ X), s ≫ a' = a ∧ (P A → P A') ∧
      ∀ j x, (shiftFunctor C (1 : ℤ) ⋙ H j).map a x = 0 →
        (shiftFunctor C (1 : ℤ) ⋙ H j).map s x = 0 := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle a
  obtain ⟨W, f, hW, hf⟩ := hP Z
  obtain ⟨A', s, g', hT'⟩ := distinguished_cocone_triangle₂ (f ≫ δ)
  obtain ⟨a', ha, -⟩ := complete_distinguished_triangle_morphism₂ _ _ hT' hT (𝟙 A) f
    ((congrArg _ ((shiftFunctor C (1 : ℤ)).map_id A)).trans (comp_id _))
  refine ⟨A', s, a', ha.trans (id_comp a), fun hA => P.ext_of_isTriangulatedClosed₂ _ hT' hA hW,
    fun j x hx => ?_⟩
  obtain ⟨y, hy⟩ := exists_of_map_mor₂_eq_zero (H j)
    (rot_of_distTriang _ (rot_of_distTriang _ hT)) x (by
      change (H j).map (-(shiftFunctor C 1).map a) x = 0
      rw [Functor.map_neg]
      exact neg_eq_zero.2 hx)
  obtain ⟨z, rfl⟩ := hf j y
  obtain rfl : (H j).map δ ((H j).map f z) = x := hy
  rw [Functor.comp_map, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← assoc, show (f ≫ δ) ≫ s⟦(1 : ℤ)⟧' = 0 from
      comp_distTriang_mor_zero₃₁ _ hT', Functor.map_zero]
  rfl

variable [HasCoproducts.{w} C] [∀ j, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H j)]

/-- **The truncation triangle**: the telescope of the successive covers of an object. -/
theorem exists_triangle_of_covers {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hP₁ : ∀ X, P X → P (X⟦(1 : ℤ)⟧))
    (hP : ∀ Z, ∃ (W : C) (f : W ⟶ Z), P W ∧ ∀ j, Function.Surjective ((H j).map f)) (X : C) :
    ∃ (A Z : C) (a : A ⟶ X) (b : X ⟶ Z) (c : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang C ∧ P A ∧ vanishing H Z := by
  obtain ⟨A₀, a₀, hA₀, hsurj⟩ := hP X
  let St := Σ' A : C, Σ' _ : A ⟶ X, PLift (P A)
  choose nxt s a' hs hgen hkill using fun t : St => exists_killing_extension H t.2.1 hP
  let W : ℕ → St := fun k => Nat.rec ⟨A₀, a₀, ⟨hA₀⟩⟩
    (fun _ t => ⟨nxt t, a' t, ⟨hgen t t.2.2.down⟩⟩) k
  let T : ULift.{w} ℕ → C := fun k => (W k.down).1
  let d : ∐ T ⟶ ∐ T := telescopeMap (fun k => (W k).1) fun k => s (W k)
  obtain ⟨A, p, δ, hT⟩ := distinguished_cocone_triangle d
  let α : ∐ T ⟶ X := Sigma.desc fun k => (W k.down).2.1
  have hdα : d ≫ α = 0 := Sigma.hom_ext _ _ fun ⟨k⟩ => by
    simp only [d, α, telescopeMap, Sigma.ι_desc_assoc, comp_zero, Preadditive.sub_comp, assoc,
      Sigma.ι_desc]
    exact sub_eq_zero.2 (hs (W k)).symm
  obtain ⟨a, ha⟩ : ∃ a : A ⟶ X, α = p ≫ a := Triangle.yoneda_exact₂ _ hT α hdα
  have hsum : P (∐ T) := P.prop_colimit _ fun k => (W k.as.down).2.2.down
  have hA : P A := P.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ hT) hsum (hP₁ _ hsum)
  obtain ⟨Z, b, c, hZ⟩ := distinguished_cocone_triangle a
  have ha0 (k : ℕ) : Sigma.ι T ⟨k⟩ ≫ p ≫ a = (W k).2.1 := by
    rw [← ha]
    exact Sigma.ι_desc _ _
  have hdp : d ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have key (j) (x) (hx : (shiftFunctor C (1 : ℤ) ⋙ H j).map a x = 0) : x = 0 := by
    let F := shiftFunctor C (1 : ℤ) ⋙ H j
    let F' := shiftFunctor C (1 : ℤ) ⋙ F
    have h₁ : F.map δ x = 0 := by
      refine map_telescopeMap_injective F' (fun k => (W k).1) (fun k => s (W k)) ?_
      rw [map_zero]
      change F.map ((shiftFunctor C 1).map d) (F.map δ x) = 0
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        show δ ≫ d⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero]
      rfl
    obtain ⟨y, hy⟩ := exists_of_map_mor₂_eq_zero (H j) (rot_of_distTriang _ (rot_of_distTriang _
      (rot_of_distTriang _ (rot_of_distTriang _ hT)))) x (by
        change (H j).map (-(shiftFunctor C 1).map δ) x = 0
        rw [Functor.map_neg]
        exact neg_eq_zero.2 h₁)
    obtain ⟨N, z, hz⟩ := exists_map_ι_comp_eq F (fun k => (W k).1) (fun k => s (W k)) hdp (-y)
    have hx' : F.map (Sigma.ι T ⟨N⟩ ≫ p) z = x := by
      refine hz.trans (Eq.trans ?_ hy)
      change F.map p (-y) = (H j).map (-(shiftFunctor C 1).map p) y
      rw [Functor.map_neg]
      exact map_neg (F.map p).hom y
    have h₂ : F.map (s (W N)) z = 0 := hkill (W N) j z <| by
      change F.map (W N).2.1 z = 0
      rw [← ha0, ← assoc, F.map_comp, ConcreteCategory.comp_apply, hx']
      exact hx
    rw [← hx', ι_comp_of_telescopeMap_comp _ _ hdp, F.map_comp, ConcreteCategory.comp_apply, h₂,
      map_zero]
  refine ⟨A, Z, a, b, c, hZ, hA, fun j => ?_⟩
  have : Subsingleton ((H j).obj Z) := subsingleton_of_forall_eq 0 fun z => by
    obtain ⟨x, rfl⟩ := exists_of_map_mor₂_eq_zero (H j) (rot_of_distTriang _ hZ) z
      (key j _ (by
        change (H j).map ((shiftFunctor C 1).map a) ((H j).map c z) = 0
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
          show c ≫ a⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hZ, Functor.map_zero]
        rfl))
    obtain ⟨y, rfl⟩ := hsurj j x
    change (H j).map b ((H j).map a₀ y) = 0
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, show a₀ = _ from (ha0 0).symm, assoc,
      assoc, show a ≫ b = 0 from comp_distTriang_mor_zero₁₂ _ hZ, comp_zero, comp_zero,
      Functor.map_zero]
    rfl
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **The t-structure of a family of homological functors**, closed under desuspension, with a given
connective part `A`: every object is covered by one of `A` from which there are no maps to the
objects where the functors vanish. -/
theorem exists_tStructure_of_covers {A : ObjectProperty C} [A.IsClosedUnderIsomorphisms]
    [A.IsTriangulatedClosed₂] [A.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hA : ∀ X, A X → A (X⟦(1 : ℤ)⟧))
    (hV : ∀ X, vanishing H X → vanishing H (X⟦(-1 : ℤ)⟧))
    (hcover : ∀ Z, ∃ (W : C) (f : W ⟶ Z), A W ∧ (vanishing H).leftOrthogonal W ∧ ∀ j,
      Function.Surjective ((H j).map f))
    (hzero : ∀ Z, A Z → vanishing H Z → IsZero Z) :
    ∃ t : TStructure C, (∀ X, t.le 0 X ↔ A X) ∧ ∀ X, t.ge 1 X ↔ vanishing H X := by
  let V := vanishing H
  let P : ObjectProperty C := A ⊓ V.leftOrthogonal
  have hV' : V.IsClosedUnderIsomorphisms := ⟨fun e h j => (h j).of_iso ((H j).mapIso e.symm)⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    ⟨A.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1, fun Y f hY => by
      obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f (h₁.2 _ hY)
      rw [h₃.2 g hY, comp_zero]⟩
  have : P.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ)) :=
    ⟨fun X ⟨p⟩ => ⟨A.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).1,
      fun Y f hY => p.isColimit.hom_ext fun j =>
        ((p.prop_diag_obj j).2 _ hY).trans comp_zero.symm⟩⟩
  have htriangle (X : C) := exists_triangle_of_covers H (P := P) (fun X hX => ⟨hA X hX.1,
    fun Y f hY => by
      obtain ⟨g, rfl⟩ := ((shiftEquiv C (1 : ℤ)).toAdjunction.homEquiv X Y).symm.surjective f
      rw [hX.2 g (hV Y hY), Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
      rfl⟩)
    (fun Z => (hcover Z).imp fun W h => h.imp fun f h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) X
  have horth (X : C) (hX : A X) : V.leftOrthogonal X := by
    obtain ⟨B, Z, a, b, c, hT, hB, hZ⟩ := htriangle X
    have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hzero Z
      (A.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ hT) hX (hA _ hB.1)) hZ)
    exact V.leftOrthogonal.prop_of_iso (asIso a) hB.2
  let t : TStructure C :=
    { le n := A.shift n
      ge n := V.shift (n - 1)
      le_shift n a n' h X hX := by
        rw [ObjectProperty.prop_shift_iff] at hX ⊢
        exact A.prop_of_iso ((shiftFunctorAdd' C a n' n h).app X) hX
      ge_shift n a n' h X hX := by
        rw [ObjectProperty.prop_shift_iff] at hX ⊢
        exact V.prop_of_iso ((shiftFunctorAdd' C a (n' - 1) (n - 1) (by omega)).app X) hX
      zero' X Y f hX hY := horth X (A.prop_of_iso ((shiftFunctorZero C ℤ).app X) hX) f
        (V.prop_of_iso ((shiftFunctorZero' C (1 - 1 : ℤ) (by simp)).app Y) hY)
      le_zero_le X hX := by
        rw [ObjectProperty.prop_shift_iff] at hX ⊢
        exact hA _ (A.prop_of_iso ((shiftFunctorZero C ℤ).app X) hX)
      ge_one_le X hX := by
        rw [ObjectProperty.prop_shift_iff] at hX ⊢
        exact hV _ (V.prop_of_iso ((shiftFunctorZero' C (1 - 1 : ℤ) (by simp)).app X) hX)
      exists_triangle_zero_one X := by
        obtain ⟨B, Z, a, b, c, hT, hB, hZ⟩ := htriangle X
        exact ⟨B, Z, A.prop_of_iso ((shiftFunctorZero C ℤ).app B).symm hB.1,
          V.prop_of_iso ((shiftFunctorZero' C (1 - 1 : ℤ) (by simp)).app Z).symm hZ, a, b, c, hT⟩ }
  exact ⟨t, fun X => A.prop_iff_of_iso ((shiftFunctorZero C ℤ).app X),
    fun X => V.prop_iff_of_iso ((shiftFunctorZero' C (1 - 1 : ℤ) (by simp)).app X)⟩

/-- **The t-structure of a family of right adjoints.**  Let `R i` be exact functors to categories
with t-structures, that preserve coproducts and have left adjoints `L i`, and let `A` be a class
closed under suspension, extensions and coproducts that contains the values of `L i` at connective
objects.  If an object of `A` is zero as soon as all its `R i` are in degrees at least one, then `A`
is the connective part of a t-structure, whose objects in degrees at least one are those whose `R i`
are. -/
theorem exists_tStructure_of_adjunctions {I : Type w} {E : I → Type*} [∀ i, Category* (E i)]
    [∀ i, Preadditive (E i)] [∀ i, HasZeroObject (E i)] [∀ i, HasShift (E i) ℤ]
    [∀ i (n : ℤ), (shiftFunctor (E i) n).Additive] [∀ i, Pretriangulated (E i)]
    (t : ∀ i, TStructure (E i)) {L : ∀ i, E i ⥤ C} {R : ∀ i, C ⥤ E i} (adj : ∀ i, L i ⊣ R i)
    [∀ i, (R i).CommShift ℤ] [∀ i, (R i).IsTriangulated]
    [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R i)] {J : I → Type*}
    {h : ∀ i, J i → E i ⥤ AddCommGrpCat.{v'}} [∀ i j, (h i j).IsHomological]
    [∀ i j, (h i j).Additive]
    [∀ i j, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (h i j)]
    (hge : ∀ i X, (t i).ge 1 X ↔ ∀ j, IsZero ((h i j).obj X)) {A : ObjectProperty C}
    [A.IsClosedUnderIsomorphisms] [A.IsTriangulatedClosed₂]
    [∀ K : Type w, A.IsClosedUnderColimitsOfShape (Discrete K)]
    (hA : ∀ X, A X → A (X⟦(1 : ℤ)⟧)) (hL : ∀ i X, (t i).le 0 X → A ((L i).obj X))
    (hzero : ∀ Z, A Z → (∀ i, (t i).ge 1 ((R i).obj Z)) → IsZero Z) :
    ∃ t' : TStructure C, (∀ X, t'.le 0 X ↔ A X) ∧
      ∀ X, t'.ge 1 X ↔ ∀ i, (t i).ge 1 ((R i).obj X) := by
  let H (p : Σ i, J i) : C ⥤ AddCommGrpCat.{v'} := R p.1 ⋙ h p.1 p.2
  have hH (X : C) : vanishing H X ↔ ∀ i, (t i).ge 1 ((R i).obj X) :=
    ⟨fun hX i => (hge i _).2 fun j => hX ⟨i, j⟩, fun hX p => (hge p.1 _).1 (hX p.1) p.2⟩
  have hV (X : C) (hX : vanishing H X) : vanishing H (X⟦(-1 : ℤ)⟧) := (hH _).2 fun i => by
    have : (t i).IsGE ((R i).obj X) 1 := ⟨(hH X).1 hX i⟩
    have := (t i).isGE_shift ((R i).obj X) 1 (-1) 2
    have := (t i).isGE_of_ge (((R i).obj X)⟦(-1 : ℤ)⟧) 1 2
    exact ((t i).ge 1).prop_of_iso (((R i).commShiftIso (-1 : ℤ)).app X).symm this.ge
  obtain ⟨t', h₀, h₁⟩ := exists_tStructure_of_covers.{w} H hA hV (fun Z => by
    choose X Y hX hY f g δ hT using fun i => (t i).exists_triangle_zero_one ((R i).obj Z)
    let u : (∐ fun i => (L i).obj (X i)) ⟶ Z :=
      Sigma.desc fun i => ((adj i).homEquiv _ _).symm (f i)
    refine ⟨_, u, A.prop_colimit _ fun i => hL _ _ (hX i.as), fun Y' v hY' => ?_,
      fun ⟨i, j⟩ y => ?_⟩
    · refine Sigma.hom_ext _ _ fun i => ((adj i).homEquiv _ _).injective ?_
      have : (t i).IsLE (X i) 0 := ⟨hX i⟩
      have : (t i).IsGE ((R i).obj Y') 1 := ⟨(hH Y').1 hY' i⟩
      exact ((t i).zero _ 0 1).trans ((t i).zero _ 0 1).symm
    · obtain ⟨x, rfl⟩ := exists_of_map_mor₂_eq_zero (h i j) (hT i) y
        ((AddCommGrpCat.subsingleton_of_isZero ((hge i _).1 (hY i) j)).elim _ _)
      obtain ⟨v, hv⟩ : ∃ v : X i ⟶ (R i).obj (∐ fun i => (L i).obj (X i)),
          v ≫ (R i).map u = f i := by
        refine ⟨(adj i).unit.app (X i) ≫ (R i).map (Sigma.ι (fun i => (L i).obj (X i)) i), ?_⟩
        rw [assoc, ← Functor.map_comp, Sigma.ι_desc]
        exact ((adj i).homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
      refine ⟨(h i j).map v x, ?_⟩
      change (h i j).map ((R i).map u) ((h i j).map v x) = (h i j).map (f i) x
      rw [← hv, Functor.map_comp]
      rfl)
    fun Z hZ hZ' => hzero Z hZ ((hH Z).1 hZ')
  exact ⟨t', h₀, fun X => (h₁ X).trans (hH X)⟩

end TStructure

end SatakeTheory.CoarseFunctor
