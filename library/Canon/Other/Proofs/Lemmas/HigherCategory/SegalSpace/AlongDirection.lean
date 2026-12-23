import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping

/-!
# Spreading a simplicial space along one direction

The restriction of a multi-simplicial space to one direction, the other indices being fixed, has a
left adjoint, the product with the corepresentable in the other directions. It preserves
monomorphisms and weak equivalences, so restriction preserves injective fibrancy and lifting
problems pass between the two.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- Letting the `i`-th index vary and fixing the others. -/
abbrev directionFunctor (i : Fin n) (k : MultiSimplex n) : SimplexCategory ⥤ MultiSimplex n :=
  Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)

variable {i : Fin n} {k : MultiSimplex n}

theorem directionFunctor_obj_self (a : SimplexCategory) : (directionFunctor i k).obj a i = a :=
  congrArg (fun F : SimplexCategory ⥤ SimplexCategory ↦ F.obj a) (if_pos rfl)

theorem directionFunctor_obj_of_ne {j : Fin n} (h : j ≠ i) (a : SimplexCategory) :
    (directionFunctor i k).obj a j = k j :=
  congrArg (fun F : SimplexCategory ⥤ SimplexCategory ↦ F.obj a) (if_neg h)

theorem directionFunctor_map_self {a b : SimplexCategory} (f : a ⟶ b) :
    (directionFunctor i k).map f i = eqToHom (directionFunctor_obj_self a) ≫ f ≫
      eqToHom (directionFunctor_obj_self b).symm :=
  Functor.congr_hom (if_pos rfl : (if i = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k i)) = 𝟭 SimplexCategory) f

theorem directionFunctor_map_of_ne {j : Fin n} (h : j ≠ i) {a b : SimplexCategory} (f : a ⟶ b) :
    (directionFunctor i k).map f j = eqToHom (directionFunctor_obj_of_ne h a) ≫
      eqToHom (directionFunctor_obj_of_ne h b).symm :=
  (Functor.congr_hom (if_neg h : (if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)) = (Functor.const _).obj (k j)) f).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))

variable (i k)

/-- The maps of a multi-index into the fixed indices away from the `i`-th direction. -/
abbrev OtherCoordinates (b : MultiSimplex n) : Type := ∀ j : {j : Fin n // j ≠ i}, b j.1 ⟶ k j.1

/-- A simplicial space spread along the `i`-th direction. -/
def alongDirection : SimplicialSpace.{u} ⥤ MultiSimplicialSpace.{u} n where
  obj S :=
    { obj := fun b ↦ discreteSSet (ULift.{u} (OtherCoordinates i k b.unop)) ⊗ S.obj (op (b.unop i))
      map := fun {b b'} u ↦
        (Functor.const SimplexCategoryᵒᵖ).map (↾fun g ↦ ⟨fun j ↦ u.unop j.1 ≫ g.down j⟩) ⊗ₘ
          S.map (u.unop i).op
      map_id := fun b ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨g⟩, s⟩
        refine Prod.ext (ULift.ext _ _ (funext fun j ↦ Category.id_comp (g j))) ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id (op (b.unop i))) l) s
      map_comp := fun {b b' b''} u v ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨g⟩, s⟩
        refine Prod.ext (ULift.ext _ _ (funext fun j ↦ Category.assoc _ _ (g j))) ?_
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (S.map_comp (u.unop i).op (v.unop i).op) l) s }
  map c :=
    { app := fun b ↦ _ ◁ c.app (op (b.unop i))
      naturality := fun b b' u ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨g⟩, s⟩
        refine Prod.ext rfl ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality (u.unop i).op) l) s }

/-- The map of a multi-index to the indices fixed away from the `i`-th direction given by maps
into them. -/
def mixMap {b : MultiSimplex n} (g : OtherCoordinates i k b) :
    b ⟶ (directionFunctor i k).obj (b i) := fun j ↦
  if h : j = i then eqToHom (by subst h; exact (directionFunctor_obj_self (b j)).symm)
  else g ⟨j, h⟩ ≫ eqToHom (directionFunctor_obj_of_ne h (b i)).symm

/-- The identities of the fixed indices. -/
def otherId (a : SimplexCategory) : OtherCoordinates i k ((directionFunctor i k).obj a) := fun j ↦
  eqToHom (directionFunctor_obj_of_ne j.2 a)

/-- Maps out of a spread simplicial space are maps into the restriction to the direction. -/
def alongDirectionHomEquiv (S : SimplicialSpace.{u}) (Y : MultiSimplicialSpace.{u} n) :
    ((alongDirection i k).obj S ⟶ Y) ≃ (S ⟶ (directionFunctor i k).op ⋙ Y) where
  toFun φ :=
    { app := fun a ↦ CartesianMonoidalCategory.lift
        (SSet.const (X := S.obj a) (Y := discreteSSet _) (ULift.up.{u} (otherId i k a.unop)))
        (S.map (eqToHom (directionFunctor_obj_self a.unop)).op) ≫
          φ.app (op ((directionFunctor i k).obj a.unop))
      naturality := fun a b u ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext s
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality ((directionFunctor i k).map u.unop).op) l) _)
        refine congrArg ((φ.app (op ((directionFunctor i k).obj b.unop))).app l) (Prod.ext ?_ ?_)
        · refine ULift.ext _ _ (funext fun j ↦ ?_)
          change otherId i k b.unop j =
            (directionFunctor i k).map u.unop j.1 ≫ otherId i k a.unop j
          rw [otherId, otherId, directionFunctor_map_of_ne j.2]
          simp
        · change (S.map u ≫ S.map (eqToHom _).op).app l s =
            (S.map (eqToHom _).op ≫ S.map ((directionFunctor i k).map u.unop i).op).app l s
          rw [← S.map_comp, ← S.map_comp, directionFunctor_map_self, ← op_comp, Category.assoc,
            Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl }
  invFun ψ :=
    { app := fun b ↦
        { app := fun l ↦ ↾fun x ↦
            (Y.map (mixMap i k x.1.down).op).app l ((ψ.app (op (b.unop i))).app l x.2)
          naturality := fun l l' a ↦ by
            ext ⟨⟨g⟩, s⟩
            refine (congrArg ((Y.map (mixMap i k g).op).app l')
              (NatTrans.naturality_apply (ψ.app (op (b.unop i))) a s)).trans ?_
            exact NatTrans.naturality_apply (Y.map (mixMap i k g).op) a _ }
      naturality := fun b b' u ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext ⟨⟨g⟩, s⟩
        change (Y.map (mixMap i k (fun j ↦ u.unop j.1 ≫ g j)).op).app l
            ((S.map (u.unop i).op ≫ ψ.app (op (b'.unop i))).app l s) =
          (Y.map (mixMap i k g).op ≫ Y.map u).app l ((ψ.app (op (b.unop i))).app l s)
        rw [ψ.naturality]
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _) l) _).symm.trans ?_
        rw [← Y.map_comp]
        refine congrArg (fun f ↦ (Y.map (Quiver.Hom.op f)).app l
          ((ψ.app (op (b.unop i))).app l s)) ?_
        funext j
        change mixMap i k (fun j ↦ u.unop j.1 ≫ g j) j ≫ (directionFunctor i k).map (u.unop i) j =
          u.unop j ≫ mixMap i k g j
        rcases eq_or_ne j i with h | h
        · subst h
          rw [directionFunctor_map_self, mixMap, dif_pos rfl, mixMap, dif_pos rfl]
          simp
        · rw [directionFunctor_map_of_ne h, mixMap, dif_neg h, mixMap, dif_neg h]
          simp }
  left_inv φ := by
    refine NatTrans.ext (funext fun b ↦ SSet.hom_ext fun l ↦ ?_)
    ext ⟨⟨g⟩, s⟩
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (φ.naturality (mixMap i k g).op) l) _).symm.trans ?_
    refine congrArg ((φ.app b).app l) (Prod.ext ?_ ?_)
    · refine ULift.ext _ _ (funext fun j ↦ ?_)
      change mixMap i k g j.1 ≫ otherId i k (b.unop i) j = g j
      rw [otherId, mixMap, dif_neg j.2]
      simp
    · change (S.map (eqToHom _).op ≫ S.map (mixMap i k g i).op).app l s = s
      rw [← S.map_comp, ← op_comp, mixMap, dif_pos rfl, eqToHom_trans, eqToHom_refl, op_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.map_id _) l) s
  right_inv ψ := by
    refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun l ↦ ?_)
    ext s
    change (Y.map (mixMap i k (otherId i k a.unop)).op).app l
      ((S.map (eqToHom _).op ≫ ψ.app (op ((directionFunctor i k).obj a.unop i))).app l s) =
        (ψ.app a).app l s
    rw [ψ.naturality]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _) l) _).symm.trans ?_
    refine (congrArg (fun f ↦ (Y.map f).app l ((ψ.app a).app l s)) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id _) l) _)
    refine Quiver.Hom.unop_inj (funext fun j ↦ ?_)
    change mixMap i k (otherId i k a.unop) j ≫ (directionFunctor i k).map
      (eqToHom (directionFunctor_obj_self a.unop)) j = 𝟙 _
    rcases eq_or_ne j i with h | h
    · subst h
      rw [directionFunctor_map_self, mixMap, dif_pos rfl]
      simp
    · rw [directionFunctor_map_of_ne h, mixMap, dif_neg h, otherId]
      simp

/-- Spreading along a direction is left adjoint to restricting to it. -/
noncomputable def alongDirectionAdjunction :
    alongDirection i k ⊣ (Functor.whiskeringLeft _ _ SSet.{u}).obj (directionFunctor i k).op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := alongDirectionHomEquiv i k
      homEquiv_naturality_left_symm := fun c ψ ↦ by
        refine NatTrans.ext (funext fun b ↦ SSet.hom_ext fun l ↦ ?_)
        ext ⟨⟨g⟩, s⟩
        rfl
      homEquiv_naturality_right := fun φ u ↦ by
        refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun l ↦ ?_)
        ext s
        rfl }

variable {i k}

/-- Spreading along a direction preserves monomorphisms. -/
theorem mono_alongDirection_map {S T : SimplicialSpace.{u}} (c : S ⟶ T) [Mono c] :
    Mono ((alongDirection i k).map c) := by
  have : ∀ b, Mono (((alongDirection i k).map c).app b) := fun b ↦ by
    change Mono (discreteSSet (ULift.{u} (OtherCoordinates i k b.unop)) ◁ c.app (op (b.unop i)))
    exact ⟨fun f g w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono (c.app (op (b.unop i)))).1
        (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  exact NatTrans.mono_of_mono_app _

/-- Spreading along a direction preserves levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_alongDirection_map {S T : SimplicialSpace.{u}} {c : S ⟶ T}
    (hc : IsLevelwiseWeakEquivalence c) :
    IsLevelwiseWeakEquivalence ((alongDirection i k).map c) := fun b ↦
  (hc (op (b.unop i))).whiskerLeft _

/-- Restriction to a direction preserves injective fibrancy. -/
theorem isInjectivelyFibrant_direction {Y : MultiSimplicialSpace.{u} n}
    (hY : IsInjectivelyFibrant Y)
    (i : Fin n) (k : MultiSimplex n) : IsInjectivelyFibrant (Y.direction i k) := by
  intro A B c hc hw u
  have := hc
  obtain ⟨v, hv⟩ := hY ((alongDirection i k).map c) (mono_alongDirection_map c)
    (isLevelwiseWeakEquivalence_alongDirection_map hw)
    (((alongDirectionAdjunction i k).homEquiv A Y).symm u)
  refine ⟨(alongDirectionAdjunction i k).homEquiv B Y v, ?_⟩
  exact ((alongDirectionAdjunction i k).homEquiv_naturality_left c v).symm.trans
    ((congrArg _ hv).trans (Equiv.apply_symm_apply _ u))

/-- Lifting against restriction along a spread map is lifting against restriction in the
direction. -/
theorem hasLiftingProperty_precomp_alongDirection {S T : SimplicialSpace.{u}} (c : S ⟶ T)
    {A B : SSet.{u}} (j : A ⟶ B) (Y : MultiSimplicialSpace.{u} n) :
    HasLiftingProperty j (mapSpace.precomp ((alongDirection i k).map c) Y) ↔
      HasLiftingProperty j (mapSpace.precomp c (Y.direction i k)) := by
  rw [mapSpace.hasLiftingProperty_precomp_iff,
    (alongDirectionAdjunction i k).hasLiftingProperty_iff,
    mapSpace.hasLiftingProperty_precomp_iff]
  rfl

end Canon.MultiSimplicialSpace
