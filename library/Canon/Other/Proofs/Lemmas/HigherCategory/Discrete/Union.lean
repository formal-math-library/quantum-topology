import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Mapping spaces out of unions of diagrams of sets

A diagram of sets is a diagram of discrete spaces. Maps out of a finite union of subdiagrams into
an injectively fibrant diagram form a contractible space as soon as those out of all intersections
of the members do.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra

universe u

namespace Canon.mapSpace

variable {J : Type} [SmallCategory J] {T : J ⥤ Type u} {Y : J ⥤ SSet.{u}}

/-- Passing to discrete spaces preserves pushouts of diagrams of sets. -/
theorem isPushout_whiskerConst {P Q R S : J ⥤ Type u} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) :
    IsPushout (Functor.whiskerRight a (Functor.const SimplexCategoryᵒᵖ))
      (Functor.whiskerRight b _) (Functor.whiskerRight c _) (Functor.whiskerRight d _) := by
  have := ((constLimAdj (C := Type u) (J := SimplexCategoryᵒᵖ)).whiskerRight
    J).leftAdjoint_preservesColimits.{0, 0}
  exact sq.map ((Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ))

/-- The diagram of discrete spaces of a monomorphism of diagrams of sets is a monomorphism. -/
theorem mono_whiskerConst {P Q : J ⥤ Type u} (a : P ⟶ Q) [Mono a] :
    Mono (Functor.whiskerRight a (Functor.const SimplexCategoryᵒᵖ)) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun j ↦
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun _ ↦ inferInstanceAs (Mono (a.app j))

/-- The space of maps out of a diagram of sets is contractible. -/
abbrev IsContractibleOn (T : J ⥤ Type u) (Y : J ⥤ SSet.{u}) : Prop :=
  IsWeakEquivalence (terminal.from (mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y))

/-- Contractibility passes along isomorphisms. -/
theorem isContractibleOn_of_iso {T' : J ⥤ Type u} (e : T ≅ T') (h : IsContractibleOn T Y) :
    IsContractibleOn T' Y := by
  let e' := isoOfIso (Functor.isoWhiskerRight e (Functor.const SimplexCategoryᵒᵖ)) Y
  have h' := (IsWeakEquivalence.of_isIso e'.inv).comp h
  rwa [terminal.comp_from] at h'

/-- Out of the corepresentable at a contractible level maps form a contractible space. -/
theorem isContractibleOn_coyoneda {j : J} (h : IsWeakEquivalence (terminal.from (Y.obj j))) :
    IsContractibleOn (coyoneda.obj (op j) ⋙ uliftFunctor.{u, 0}) Y := by
  have h' := (IsWeakEquivalence.of_isIso (evalUliftCorep j Y).hom).comp h
  rwa [terminal.comp_from] at h'

/-- Maps out of an empty diagram form a point. -/
theorem isContractibleOn_of_isEmpty (h : ∀ j, IsEmpty (T.obj j)) : IsContractibleOn T Y := by
  have : ∀ Z, Unique (T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Z) := fun Z ↦
    { default :=
        { app := fun j ↦
            { app := fun _ ↦ ↾fun x ↦ ((h j).false x).elim
              naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ((h j).false x).elim }
          naturality := fun j _ _ ↦ SSet.hom_ext fun _ ↦
            ConcreteCategory.hom_ext _ _ fun x ↦ ((h j).false x).elim }
      uniq := fun _ ↦ NatTrans.ext (funext fun j ↦ SSet.hom_ext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ ((h j).false x).elim) }
  have : ∀ W, Unique (W ⟶ mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y) :=
    fun W ↦ (cotensorEquiv W).unique
  let e := (IsTerminal.ofUnique
    (mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y)).uniqueUpToIso terminalIsTerminal
  have h' := IsWeakEquivalence.of_isIso e.hom
  rwa [terminal.hom_ext e.hom (terminal.from _)] at h'

/-- An element whose images fill a diagram of sets bijectively makes maps out of it contractible
as soon as the level there is. -/
theorem isContractibleOn_of_bijective {j : J} (z : T.obj j)
    (h : ∀ k, Function.Bijective fun θ : j ⟶ k ↦ T.map θ z)
    (hj : IsWeakEquivalence (terminal.from (Y.obj j))) : IsContractibleOn T Y := by
  exact isContractibleOn_of_iso
    (NatIso.ofComponents (fun k ↦ (Equiv.ulift.trans (Equiv.ofBijective _ (h k))).toIso)
      fun f ↦ ConcreteCategory.hom_ext _ _ fun θ ↦ (Functor.map_comp_apply T θ.down f z))
    (isContractibleOn_coyoneda hj)

/-- A simplex of a union of finitely many subdiagrams is in one of them. -/
theorem mem_finset_sup {ι : Type} (S : Finset ι)
    (A : ι → Subfunctor T) {j : J} (x : T.obj j) :
    x ∈ (S.sup A).obj j ↔ ∃ i ∈ S, x ∈ (A i).obj j := by
  simp [Finset.sup_eq_iSup]

/-- A simplex of an intersection of finitely many subdiagrams is in each of them. -/
theorem mem_finset_inf {ι : Type} (S : Finset ι)
    (A : ι → Subfunctor T) {j : J} (x : T.obj j) :
    x ∈ (S.inf A).obj j ↔ ∀ i ∈ S, x ∈ (A i).obj j := by
  simp [Finset.inf_eq_iInf]

/-- Copies of a diagram of sets, indexed by a type. -/
abbrev copies (ι : Type) (T : J ⥤ Type u) : J ⥤ Type u where
  obj j := ι × T.obj j
  map f := ↾fun x ↦ (x.1, T.map f x.2)

/-- The inclusion of a copy. -/
def copiesIncl {ι : Type} (T : J ⥤ Type u) (i : ι) : T ⟶ copies ι T where
  app j := ↾fun x ↦ (i, x)

/-- The simplex of a tensor with a diagram of sets under a simplex of one with its copies. -/
abbrev copiesVal {ι : Type} {T : J ⥤ Type u} {K : SSet.{u}} {j : J} {k : SimplexCategoryᵒᵖ}
    (x : (((copies ι T ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙
      MonoidalCategory.tensorRight K).obj j).obj k) :
    (((T ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ MonoidalCategory.tensorRight K).obj j).obj k :=
  (x.1.2, x.2)

/-- Maps out of copies of a diagram of sets are tuples of maps out of it. -/
noncomputable def copiesIso (ι : Type) (T : J ⥤ Type u) (Y : J ⥤ SSet.{u}) :
    mapSpace (copies ι T ⋙ Functor.const SimplexCategoryᵒᵖ) Y ≅
      ∏ᶜ fun _ : ι ↦ mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y :=
  let P := ∏ᶜ fun _ : ι ↦ mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y
  let pr : ι → (P ⟶ mapSpace (T ⋙ Functor.const SimplexCategoryᵒᵖ) Y) := fun i ↦ Pi.π _ i
  { hom := Pi.lift fun i ↦
      precomp (Functor.whiskerRight (copiesIncl T i) (Functor.const SimplexCategoryᵒᵖ)) Y
    inv :=
      { app := fun l ↦ ↾fun y ↦
          { app := fun j ↦
              { app := fun k ↦ ↾fun x ↦ (((pr x.1.1).app l y).app j).app k
                  (copiesVal (T := T) (K := SSet.stdSimplex.obj _) x)
                naturality := fun k k' a ↦ by
                  ext x
                  exact NatTrans.naturality_apply (((pr x.1.1).app l y).app j) a
                    (copiesVal (T := T) (K := SSet.stdSimplex.obj _) x) }
            naturality := fun j j' f ↦ by
              refine SSet.hom_ext fun k ↦ ?_
              ext x
              exact ConcreteCategory.congr_hom
                (NatTrans.congr_app (((pr x.1.1).app l y).naturality f) k)
                (copiesVal (T := T) (K := SSet.stdSimplex.obj _) x) }
        naturality := fun l l' a ↦ by
          ext y
          refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun k ↦ ?_)
          ext x
          exact congrArg
            (fun φ ↦ (φ.app j).app k (copiesVal (T := T) (K := SSet.stdSimplex.obj _) x))
            (NatTrans.naturality_apply (pr x.1.1) a y) }
    hom_inv_id := by
      refine SSet.hom_ext fun l ↦ ?_
      ext φ
      refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun k ↦ ?_)
      ext x
      exact congrArg (fun ψ ↦ (ψ.app j).app k (copiesVal (T := T) (K := SSet.stdSimplex.obj _) x))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun i ↦ precomp
          (Functor.whiskerRight (copiesIncl T i) (Functor.const SimplexCategoryᵒᵖ)) Y) x.1.1) l) φ)
    inv_hom_id := Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      refine SSet.hom_ext fun l ↦ ?_
      ext y
      rfl }

variable (hY : IsInjectivelyFibrant Y)

include hY

/-- In a pushout along a monomorphism, if maps out of the corner and out of the other side form
contractible spaces, restriction to the remaining one is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_isPushout {P Q R S : J ⥤ Type u} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) [Mono a] (hP : IsContractibleOn P Y)
    (hR : IsContractibleOn R Y) :
    IsWeakEquivalence (precomp (Functor.whiskerRight c (Functor.const SimplexCategoryᵒᵖ)) Y) := by
  have := mono_whiskerConst a
  have := fibration_precomp (Functor.whiskerRight a (Functor.const SimplexCategoryᵒᵖ)) hY
  have := kanComplex (X := P ⋙ Functor.const SimplexCategoryᵒᵖ) hY
  have := kanComplex (X := R ⋙ Functor.const SimplexCategoryᵒᵖ) hY
  have hb : IsWeakEquivalence
      (precomp (Functor.whiskerRight b (Functor.const SimplexCategoryᵒᵖ)) Y) :=
    (IsWeakEquivalence.comp_iff_left hP).1 (by rwa [terminal.comp_from])
  exact hb.of_isPullback (isPullback_precomp (isPushout_whiskerConst sq) Y)

/-- Maps out of a union of two subdiagrams form a contractible space if those out of each and out
of the intersection do. -/
theorem isContractibleOn_sup {A B : Subfunctor T} (hA : IsContractibleOn A.toFunctor Y)
    (hB : IsContractibleOn B.toFunctor Y) (hAB : IsContractibleOn (A ⊓ B).toFunctor Y) :
    IsContractibleOn (A ⊔ B).toFunctor Y := by
  let l := Subfunctor.homOfLe (inf_le_left : A ⊓ B ≤ A)
  let r := Subfunctor.homOfLe (inf_le_right : A ⊓ B ≤ B)
  let u := Subfunctor.homOfLe (le_sup_left : A ≤ A ⊔ B)
  let w := Subfunctor.homOfLe (le_sup_right : B ≤ A ⊔ B)
  have sq : IsPushout l r u w := IsPushout.of_forall_isPushout_app fun j ↦ by
    have : Mono (u.app j) := inferInstance
    refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun x y h ↦ ?_, ?_⟩) ?_ ?_
    · exact (mono_iff_injective (l.app j)).1 inferInstance h.1
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      obtain rfl : x = y := congrArg Subtype.val h
      exact ⟨⟨x, hx, hy⟩, rfl, rfl⟩
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      rcases x with ⟨x, hx | hx⟩
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
    · exact fun x y _ _ h ↦ (mono_iff_injective (w.app j)).1 inferInstance h
  have h := (isWeakEquivalence_precomp_of_isPushout hY sq hAB hB).comp hA
  rwa [terminal.comp_from] at h

/-- Maps out of a finite union of subdiagrams form a contractible space if those out of all
intersections of its members do. -/
theorem isContractibleOn_finset_sup {ι : Type} [DecidableEq ι] (S : Finset ι) :
    ∀ A : ι → Subfunctor T,
      (∀ R ⊆ S, R.Nonempty → IsContractibleOn (R.inf A).toFunctor Y) →
        IsContractibleOn (S.sup A).toFunctor Y := by
  induction S using Finset.induction with
  | empty => exact fun _ _ ↦ isContractibleOn_of_isEmpty fun _ ↦ ⟨fun x ↦ x.2⟩
  | @insert i S _ ih =>
    intro A hA
    have e : ∀ R : Finset ι, R.Nonempty → R.inf (fun b ↦ A i ⊓ A b) = (insert i R).inf A := by
      intro R hR
      rw [Finset.inf_insert]
      induction hR using Finset.Nonempty.cons_induction with
      | singleton b => simp
      | cons b R _ _ h => simp only [Finset.inf_cons, h, ← inf_inf_distrib_left]
    rw [Finset.sup_insert]
    refine isContractibleOn_sup hY ?_
      (ih A fun R hR ↦ hA R (hR.trans (Finset.subset_insert i S))) ?_
    · simpa using hA {i} (by simp) (Finset.singleton_nonempty i)
    · rw [show A i ⊓ S.sup A = S.sup fun b ↦ A i ⊓ A b from
        Finset.apply_sup_eq_sup_comp (A i ⊓ ·)
          (fun B C ↦ by rw [inf_comm, Subfunctor.max_min, inf_comm B, inf_comm C]) (inf_bot_eq _)]
      refine ih _ fun R hR hR' ↦ ?_
      rw [e R hR']
      exact hA _ (Finset.insert_subset_insert i hR) (Finset.insert_nonempty i R)

end Canon.mapSpace
