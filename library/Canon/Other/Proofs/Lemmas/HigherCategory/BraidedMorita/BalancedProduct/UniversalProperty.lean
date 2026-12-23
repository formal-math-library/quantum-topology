import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The universal property of modules over an internal endomorphism algebra

If the evaluations `U n ⊙ₗ g ⟶ n` are split epimorphisms, every object of `N` is a coequalizer of
objects `a ⊙ₗ g`, and composition with the balanced functor into the algebras of the internal
endomorphism monad is an equivalence onto balanced functors that are cocontinuous in each
variable.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon.InternalEnd

universe w v u u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] in
/-- With split evaluations, each object is the coequalizer of its canonical presentation. -/
lemma existsUnique_ev_comp (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n)
    {n Z : N} (t : U.obj n ⊙ₗ g ⟶ Z)
    (ht : U.map (ev adj n) ⊵ₗ g ≫ t = ev adj (U.obj n ⊙ₗ g) ≫ t) :
    ∃! d : n ⟶ Z, ev adj n ≫ d = t := by
  obtain ⟨s, hs⟩ := hsplit n
  refine ⟨s ≫ t, ?_, fun d hd ↦ by rw [← hd, reassoc_of% hs]⟩
  obtain ⟨s', hs'⟩ := hsplit (U.obj n ⊙ₗ g)
  have : ev adj (U.obj n ⊙ₗ g) ≫ (ev adj n ≫ s) ≫ t = ev adj (U.obj n ⊙ₗ g) ≫ t := by
    rw [← map_ev_assoc, ← ht, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← U.map_comp, Category.assoc, hs, Category.comp_id]
  calc ev adj n ≫ s ≫ t = s' ≫ ev adj (U.obj n ⊙ₗ g) ≫ (ev adj n ≫ s) ≫ t := by
        rw [reassoc_of% hs']; simp
    _ = t := by rw [this, reassoc_of% hs']

variable (hMr : ∀ a : A, IsCocontinuousLinear k (MonoidalRightAction.actionRight M a))
  (hMl : ∀ m, IsCocontinuousLinear k (MonoidalRightAction.actionLeft A m : A ⥤ M))
  (hU : IsCocontinuousLinear k U)
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]

attribute [local instance] algebraLinear

section Descent

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasCoequalizers L]
  (F : BalancedFunctor k A M N L)

/-- The action of the algebra, seen through a balanced functor. -/
def descTop (X : (monad adj M).Algebra) :
    (F.toFunctor.obj (X.A ⊙ᵣ U.obj g)).obj g ⟶ (F.toFunctor.obj X.A).obj g :=
  (F.toFunctor.map X.a).app g

/-- The evaluation, seen through a balanced functor. -/
def descBottom (X : (monad adj M).Algebra) :
    (F.toFunctor.obj (X.A ⊙ᵣ U.obj g)).obj g ⟶ (F.toFunctor.obj X.A).obj g :=
  (F.balance X.A (U.obj g) g).hom ≫ (F.toFunctor.obj X.A).map (ev adj g)

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
lemma descTop_naturality {X Y : (monad adj M).Algebra} (f : X ⟶ Y) :
    descTop adj F X ≫ (F.toFunctor.map f.f).app g =
      (F.toFunctor.map (f.f ⊵ᵣ U.obj g)).app g ≫ descTop adj F Y := by
  have h : X.a ≫ f.f = (f.f ⊵ᵣ U.obj g) ≫ Y.a := f.h.symm
  exact (NatTrans.congr_app (F.toFunctor.map_comp X.a f.f) g).symm.trans
    ((congrArg (fun t ↦ (F.toFunctor.map t).app g) h).trans
      (NatTrans.congr_app (F.toFunctor.map_comp (f.f ⊵ᵣ U.obj g) Y.a) g))

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
lemma descBottom_naturality {X Y : (monad adj M).Algebra} (f : X ⟶ Y) :
    descBottom adj F X ≫ (F.toFunctor.map f.f).app g =
      (F.toFunctor.map (f.f ⊵ᵣ U.obj g)).app g ≫ descBottom adj F Y := by
  simp only [descBottom, Category.assoc]
  rw [(F.toFunctor.map f.f).naturality, ← reassoc_of% (F.balance_naturality_left f.f (U.obj g) g)]

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive]
  [(monad adj M : M ⥤ M).Linear k] in
lemma desc_condition {X Y : (monad adj M).Algebra} (f : X ⟶ Y) :
    descTop adj F X ≫ (F.toFunctor.map f.f).app g ≫
        coequalizer.π (descTop adj F Y) (descBottom adj F Y) =
      descBottom adj F X ≫ (F.toFunctor.map f.f).app g ≫
        coequalizer.π (descTop adj F Y) (descBottom adj F Y) := by
  rw [reassoc_of% (descTop_naturality adj F f), reassoc_of% (descBottom_naturality adj F f),
    coequalizer.condition]

/-- The functor on algebras induced by a balanced functor. -/
noncomputable def descFunctor : (monad adj M).Algebra ⥤ L where
  obj X := coequalizer (descTop adj F X) (descBottom adj F X)
  map f := coequalizer.desc ((F.toFunctor.map f.f).app g ≫ coequalizer.π _ _)
    (desc_condition adj F f)
  map_id X := coequalizer.hom_ext (by simp)
  map_comp f f' := coequalizer.hom_ext (by simp)

/-- The projection onto the induced functor. -/
noncomputable def descπ (X : (monad adj M).Algebra) :
    (F.toFunctor.obj X.A).obj g ⟶ (descFunctor adj F).obj X :=
  coequalizer.π _ _

instance (X : (monad adj M).Algebra) : Epi (descπ adj F X) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive]
  [(monad adj M : M ⥤ M).Linear k] in
@[reassoc]
lemma descπ_map {X Y : (monad adj M).Algebra} (f : X ⟶ Y) :
    descπ adj F X ≫ (descFunctor adj F).map f =
      (F.toFunctor.map f.f).app g ≫ descπ adj F Y :=
  coequalizer.π_desc _ _

variable (hF : IsCocontinuousBilinear k F.toFunctor)

omit [Preadditive A] [Linear k A] in
include hMr hF in
/-- The induced functor is linear and cocontinuous. -/
lemma descFunctor_isCocontinuousLinear [HasColimitsOfSize.{v, v} M] :
    IsCocontinuousLinear k (descFunctor adj F) := by
  obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_right g
  obtain ⟨_, hT⟩ := algebra_colimits adj hMr
  have := (monad_isCocontinuousLinear adj M hMr).preservesColimits
  let P₀ := (monad adj M).forget ⋙ F.toFunctor.flip.obj g
  let P₁ := (monad adj M).forget ⋙ (monad adj M : M ⥤ M) ⋙ F.toFunctor.flip.obj g
  refine ⟨⟨fun {X Y f f'} ↦ ?_⟩, ⟨fun {X Y} f c ↦ ?_⟩,
    ⟨fun {J} _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩⟩
  · rw [← cancel_epi (descπ adj F X), Preadditive.comp_add, descπ_map, descπ_map, descπ_map,
      ← Preadditive.add_comp]
    exact congrArg (· ≫ _) ((F.toFunctor.flip.obj g).map_add)
  · rw [← cancel_epi (descπ adj F X), Linear.comp_smul, descπ_map, descπ_map, ← Linear.smul_comp]
    exact congrArg (· ≫ _) ((F.toFunctor.flip.obj g).map_smul c f.f)
  let h₀ : IsColimit (P₀.mapCocone c) := isColimitOfPreserves P₀ hc
  let h₁ : IsColimit (P₁.mapCocone c) := isColimitOfPreserves P₁ hc
  let comp : ∀ s : Cocone (D ⋙ descFunctor adj F), Cocone (D ⋙ P₀) := fun s ↦
    { pt := s.pt
      ι :=
        { app := fun j ↦ descπ adj F (D.obj j) ≫ s.ι.app j
          naturality := fun j j' f ↦ by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (descπ_map_assoc adj F (D.map f) (s.ι.app j')).symm.trans ?_
            exact congrArg _ (s.w f) } }
  have hcond : ∀ s, descTop adj F c.pt ≫ h₀.desc (comp s) =
      descBottom adj F c.pt ≫ h₀.desc (comp s) := fun s ↦ h₁.hom_ext fun j ↦ by
    have hj : (F.toFunctor.map (c.ι.app j).f).app g ≫ h₀.desc (comp s) =
        descπ adj F (D.obj j) ≫ s.ι.app j := h₀.fac (comp s) j
    change (F.toFunctor.map ((c.ι.app j).f ⊵ᵣ U.obj g)).app g ≫ _ ≫ _ =
      (F.toFunctor.map ((c.ι.app j).f ⊵ᵣ U.obj g)).app g ≫ _ ≫ _
    refine (reassoc_of% (descTop_naturality adj F (c.ι.app j))) _ |>.symm.trans
      (Eq.trans ?_ ((reassoc_of% (descBottom_naturality adj F (c.ι.app j))) _))
    refine (congrArg _ hj).trans (Eq.trans ?_ (congrArg _ hj).symm)
    exact coequalizer.condition_assoc _ _ _
  exact
    { desc := fun s ↦ coequalizer.desc (h₀.desc (comp s)) (hcond s)
      fac := fun s j ↦ by
        rw [← cancel_epi (descπ adj F (D.obj j))]
        exact (descπ_map_assoc adj F (c.ι.app j) _).trans
          ((congrArg _ (coequalizer.π_desc _ _)).trans (h₀.fac (comp s) j))
      uniq := fun s m hm ↦ coequalizer.hom_ext (Eq.trans (h₀.hom_ext fun j ↦ by
        rw [h₀.fac]
        change (F.toFunctor.map (c.ι.app j).f).app g ≫ descπ adj F c.pt ≫ m =
          descπ adj F (D.obj j) ≫ s.ι.app j
        exact (descπ_map_assoc adj F (c.ι.app j) m).symm.trans (congrArg _ (hm j)))
          (coequalizer.π_desc _ _).symm) }

/-- The comparison at a pure tensor. -/
def descKappa (m : M) (n : N) :
    (F.toFunctor.obj (m ⊙ᵣ U.obj n)).obj g ⟶ (F.toFunctor.obj m).obj n :=
  (F.balance m (U.obj n) g).hom ≫ (F.toFunctor.obj m).map (ev adj n)

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
lemma descTop_pureTensor (m : M) (n : N) :
    descTop adj F (pureTensor adj m n) ≫ (F.balance m (U.obj n) g).hom =
      (F.balance (m ⊙ᵣ U.obj n) (U.obj g) g).hom ≫
        (F.balance m (U.obj n) (U.obj g ⊙ₗ g)).hom ≫
        (F.toFunctor.obj m).map ((αₗ (U.obj n) (U.obj g) g).inv ≫ act adj n ⊵ₗ g) := by
  have hp := F.pentagon m (U.obj n) (U.obj g) g
  change (F.toFunctor.map ((αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n)).app g ≫ _ = _
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, F.balance_naturality_middle,
    Functor.map_comp, ← cancel_epi ((F.toFunctor.map (αᵣ m (U.obj n) (U.obj g)).hom).app g),
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp, ← reassoc_of% hp, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
lemma descBottom_pureTensor (m : M) (n : N) :
    descBottom adj F (pureTensor adj m n) ≫ (F.balance m (U.obj n) g).hom =
      (F.balance (m ⊙ᵣ U.obj n) (U.obj g) g).hom ≫
        (F.balance m (U.obj n) (U.obj g ⊙ₗ g)).hom ≫
        (F.toFunctor.obj m).map (U.obj n ⊴ₗ ev adj g) := by
  change ((F.balance (m ⊙ᵣ U.obj n) (U.obj g) g).hom ≫
    (F.toFunctor.obj (m ⊙ᵣ U.obj n)).map (ev adj g)) ≫ _ = _
  rw [Category.assoc, F.balance_naturality_right]

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
lemma descKappa_condition (m : M) (n : N) :
    descTop adj F (pureTensor adj m n) ≫ descKappa adj F m n =
      descBottom adj F (pureTensor adj m n) ≫ descKappa adj F m n := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine (congrArg (· ≫ _) (descTop_pureTensor adj F m n)).trans
    (Eq.trans ?_ (congrArg (· ≫ _) (descBottom_pureTensor adj F m n)).symm)
  simp only [Category.assoc, ← Functor.map_comp]
  simp

variable [∀ c n, IsIso (tau adj c n)]
  (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n)

include hF hsplit in
omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [HasCoequalizers L] in
/-- The comparison at a pure tensor is a coequalizer. -/
lemma existsUnique_descKappa_comp (m : M) (n : N) {Z : L}
    (t : (F.toFunctor.obj (m ⊙ᵣ U.obj n)).obj g ⟶ Z)
    (ht : descTop adj F (pureTensor adj m n) ≫ t = descBottom adj F (pureTensor adj m n) ≫ t) :
    ∃! d, descKappa adj F m n ≫ d = t := by
  obtain ⟨_, _, _⟩ := hF.cocontinuousLinear_left m
  have : PreservesColimitsOfSize.{0, 0} (F.toFunctor.obj m) :=
    preservesSmallestColimits_of_preservesColimits _
  have hw : U.map (ev adj n) ⊵ₗ g ≫ ev adj n = ev adj (U.obj n ⊙ₗ g) ≫ ev adj n :=
    map_ev adj _
  have hcol : IsColimit (Cofork.ofπ (ev adj n) hw) := Cofork.IsColimit.mk _
    (fun s ↦ (existsUnique_ev_comp adj hsplit s.π s.condition).choose)
    (fun s ↦ (existsUnique_ev_comp adj hsplit s.π s.condition).choose_spec.1)
    fun s d hd ↦ (existsUnique_ev_comp adj hsplit s.π s.condition).choose_spec.2 d hd
  let hFcol := isColimitCoforkMapOfIsColimit (F.toFunctor.obj m) hw hcol
  let e := F.balance m (U.obj n) g
  have hp : (αₗ (U.obj n) (U.obj g) g).inv ≫ act adj n ⊵ₗ g =
      ((αₗ (U.obj n) (U.obj g) g).inv ≫ tau adj (U.obj n) g ⊵ₗ g) ≫
        U.map (ev adj n) ⊵ₗ g := by
    simp [act]
  have hq : U.obj n ⊴ₗ ev adj g =
      ((αₗ (U.obj n) (U.obj g) g).inv ≫ tau adj (U.obj n) g ⊵ₗ g) ≫
        ev adj (U.obj n ⊙ₗ g) := by
    simp
  have ht' : (F.toFunctor.obj m).map (U.map (ev adj n) ⊵ₗ g) ≫ e.inv ≫ t =
      (F.toFunctor.obj m).map (ev adj (U.obj n ⊙ₗ g)) ≫ e.inv ≫ t := by
    have h : (descTop adj F (pureTensor adj m n) ≫ e.hom) ≫ e.inv ≫ t =
        (descBottom adj F (pureTensor adj m n) ≫ e.hom) ≫ e.inv ≫ t :=
      (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id_assoc _ _)).trans
        (ht.trans ((congrArg _ (Iso.hom_inv_id_assoc _ _).symm).trans (Category.assoc _ _ _).symm)))
    rw [descTop_pureTensor, descBottom_pureTensor, hp, hq] at h
    refine (cancel_epi ((F.balance (m ⊙ᵣ U.obj n) (U.obj g) g).hom ≫
      (F.balance m (U.obj n) (U.obj g ⊙ₗ g)).hom ≫ (F.toFunctor.obj m).map
        ((αₗ (U.obj n) (U.obj g) g).inv ≫ tau adj (U.obj n) g ⊵ₗ g))).1 ?_
    simp only [Functor.map_comp, Category.assoc] at h ⊢
    exact h
  refine ⟨Cofork.IsColimit.desc hFcol (e.inv ≫ t) ht', ?_, fun d hd ↦
    Cofork.IsColimit.hom_ext hFcol ?_⟩
  · have h := Cofork.IsColimit.π_desc' hFcol (e.inv ≫ t) ht'
    simp only [Cofork.π_ofπ] at h
    change (e.hom ≫ _) ≫ _ = t
    rw [Category.assoc, h, Iso.hom_inv_id_assoc]
  · rw [Cofork.IsColimit.π_desc', ← hd]
    simp [descKappa, e]

/-- The comparison morphism from the induced functor at a pure tensor. -/
noncomputable def descComparison (m : M) (n : N) :
    (descFunctor adj F).obj (pureTensor adj m n) ⟶ (F.toFunctor.obj m).obj n :=
  coequalizer.desc (descKappa adj F m n) (descKappa_condition adj F m n)

omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [∀ c n, IsIso (tau adj c n)] in
@[reassoc]
lemma descπ_comparison (m : M) (n : N) :
    descπ adj F (pureTensor adj m n) ≫ descComparison adj F m n = descKappa adj F m n :=
  coequalizer.π_desc _ _

include hF hsplit in
omit [Preadditive A] [Linear k A] [(monad adj M : M ⥤ M).Additive]
  [(monad adj M : M ⥤ M).Linear k] in
lemma isIso_descComparison (m : M) (n : N) : IsIso (descComparison adj F m n) := by
  obtain ⟨d, hd, -⟩ := existsUnique_descKappa_comp adj F hF hsplit m n
    (descπ adj F (pureTensor adj m n)) (coequalizer.condition _ _)
  refine ⟨d, ?_, ?_⟩
  · rw [← cancel_epi (descπ adj F (pureTensor adj m n))]
    exact (descπ_comparison_assoc adj F m n d).trans (hd.trans (Category.comp_id _).symm)
  · obtain ⟨x, -, hx⟩ := existsUnique_descKappa_comp adj F hF hsplit m n
      (descKappa adj F m n) (descKappa_condition adj F m n)
    refine (hx _ ?_).trans (hx _ (Category.comp_id _)).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hd).trans (descπ_comparison adj F m n))

variable [HasColimitsOfSize.{v, v} M]

include hF hsplit in
/-- Every balanced functor cocontinuous in each variable factors through the algebras. -/
lemma exists_postcomp_iso :
    ∃ G : CocontinuousLinearFunctor k (monad adj M).Algebra L,
      Nonempty ((BalancedFunctor.cocontinuousPostcomp
        (B := balancedPureTensor adj hMr hMl hU)
        (pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU) L).obj G ≅ ⟨F, hF⟩) := by
  refine ⟨⟨descFunctor adj F, descFunctor_isCocontinuousLinear adj hMr F hF⟩, ?_⟩
  have := fun m n ↦ isIso_descComparison adj F hF hsplit m n
  have hn : ∀ (m : M) {n n' : N} (h : n ⟶ n'),
      (descFunctor adj F).map (pureTensorMapRight adj m h) ≫ descComparison adj F m n' =
        descComparison adj F m n ≫ (F.toFunctor.obj m).map h := fun m n n' h ↦ by
    rw [← cancel_epi (descπ adj F (pureTensor adj m n)), descπ_map_assoc, descπ_comparison,
      descπ_comparison_assoc]
    simp only [descKappa, pureTensorMapRight_f, Category.assoc,
      reassoc_of% (F.balance_naturality_middle m (U.map h) g), ← Functor.map_comp, map_ev]
  have hm : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      (descFunctor adj F).map (pureTensorMapLeft adj f n) ≫ descComparison adj F m' n =
        descComparison adj F m n ≫ (F.toFunctor.map f).app n := fun {m m'} f n ↦ by
    rw [← cancel_epi (descπ adj F (pureTensor adj m n)), descπ_map_assoc, descπ_comparison,
      descπ_comparison_assoc]
    simp only [descKappa, pureTensorMapLeft_f, Category.assoc,
      reassoc_of% (F.balance_naturality_left f (U.obj n) g), NatTrans.naturality]
  let E : pureTensorFunctor adj ⋙ (Functor.whiskeringRight N _ L).obj (descFunctor adj F) ≅
      F.toFunctor :=
    NatIso.ofComponents (fun m ↦ NatIso.ofComponents (fun n ↦
      @asIso _ _ _ _ (descComparison adj F m n) (this m n))
      (fun h ↦ hn m h)) fun f ↦ NatTrans.ext (funext fun n ↦ hm f n)
  have hc : ∀ m c n, (descFunctor adj F).map (pureTensorBalance adj m c n).hom ≫
      descComparison adj F m (c ⊙ₗ n) =
        descComparison adj F (m ⊙ᵣ c) n ≫ (F.balance m c n).hom := fun m c n ↦ by
    have hp := F.pentagon m c (U.obj n) g
    rw [← cancel_epi (descπ adj F (pureTensor adj (m ⊙ᵣ c) n)), descπ_map_assoc,
      descπ_comparison, descπ_comparison_assoc]
    change (F.toFunctor.map ((αᵣ m c (U.obj n)).inv ≫ m ⊴ᵣ tau adj c n)).app g ≫
      descKappa adj F m (c ⊙ₗ n) = _
    simp only [descKappa, Category.assoc, Functor.map_comp, NatTrans.comp_app,
      reassoc_of% (F.balance_naturality_middle m (tau adj c n) g), F.balance_naturality_right]
    rw [← Functor.map_comp (F.toFunctor.obj m), tau_ev, Functor.map_comp, reassoc_of% hp,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  refine ⟨ObjectProperty.isoMk _ ⟨⟨E.hom, fun m c n ↦ hc m c n⟩,
    ⟨E.inv, fun m c n ↦ ?_⟩, BalancedFunctor.hom_ext E.hom_inv_id,
    BalancedFunctor.hom_ext E.inv_hom_id⟩⟩
  change (F.balance m c n).hom ≫ inv (descComparison adj F m (c ⊙ₗ n)) =
    inv (descComparison adj F (m ⊙ᵣ c) n) ≫
      (descFunctor adj F).map (pureTensorBalance adj m c n).hom
  rw [IsIso.comp_inv_eq, Category.assoc, hc, IsIso.inv_hom_id_assoc]

end Descent

variable [∀ c n, IsIso (tau adj c n)]

/-- An algebra as a quotient of a pure tensor. -/
@[simps]
def presentation (X : (monad adj M).Algebra) : pureTensor adj X.A g ⟶ X where
  f := X.a
  h := X.assoc.symm

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] [Preadditive M] [Linear k M]
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k]
  [∀ c n, IsIso (tau adj c n)] in
@[reassoc]
lemma presentation_naturality {X Y : (monad adj M).Algebra} (f : X ⟶ Y) :
    pureTensorMapLeft adj f.f g ≫ presentation adj Y = presentation adj X ≫ f :=
  Monad.Algebra.Hom.ext f.h

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] [Preadditive M] [Linear k M]
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k] in
/-- The second map of the free presentation is a balancing followed by an evaluation. -/
lemma bottomMap_eq (X : (monad adj M).Algebra) :
    Monad.FreeCoequalizer.bottomMap X =
      (pureTensorBalance adj X.A (U.obj g) g).hom ≫ pureTensorMapRight adj X.A (ev adj g) :=
  Monad.Algebra.Hom.ext (by
    change (αᵣ X.A (U.obj g) (U.obj g)).inv ≫ X.A ⊴ᵣ act adj g =
      ((αᵣ X.A (U.obj g) (U.obj g)).inv ≫ X.A ⊴ᵣ tau adj (U.obj g) g) ≫ X.A ⊴ᵣ U.map (ev adj g)
    rw [act, MonoidalRightAction.actionHomRight_comp, Category.assoc])

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] [Preadditive M] [Linear k M]
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k] in
/-- The presentation of a pure tensor is a balancing followed by an evaluation. -/
lemma presentation_pureTensor (m : M) (n : N) :
    presentation adj (pureTensor adj m n) =
      (pureTensorBalance adj m (U.obj n) g).hom ≫ pureTensorMapRight adj m (ev adj n) :=
  Monad.Algebra.Hom.ext (by
    change (αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ act adj n =
      ((αᵣ m (U.obj n) (U.obj g)).inv ≫ m ⊴ᵣ tau adj (U.obj n) g) ≫ m ⊴ᵣ U.map (ev adj n)
    rw [act, MonoidalRightAction.actionHomRight_comp, Category.assoc])

omit [Preadditive A] [Linear k A] [Preadditive N] [Linear k N] [Preadditive M] [Linear k M]
  [(monad adj M : M ⥤ M).Additive] [(monad adj M : M ⥤ M).Linear k] in
lemma presentation_condition (X : (monad adj M).Algebra) :
    pureTensorMapLeft adj X.a g ≫ presentation adj X =
      ((pureTensorBalance adj X.A (U.obj g) g).hom ≫ pureTensorMapRight adj X.A (ev adj g)) ≫
        presentation adj X :=
  (Monad.FreeCoequalizer.condition X).trans (congrArg (· ≫ _) (bottomMap_eq adj X))

/-- Every algebra is the coequalizer of its presentation. -/
noncomputable def presentationIsColimit (X : (monad adj M).Algebra) :
    IsColimit (Cofork.ofπ (presentation adj X) (presentation_condition adj X)) :=
  have h (s : Cofork (pureTensorMapLeft adj X.a g)
      ((pureTensorBalance adj X.A (U.obj g) g).hom ≫ pureTensorMapRight adj X.A (ev adj g))) :
      Monad.FreeCoequalizer.topMap X ≫ s.π = Monad.FreeCoequalizer.bottomMap X ≫ s.π :=
    s.condition.trans (congrArg (· ≫ _) (bottomMap_eq adj X).symm)
  Cofork.IsColimit.mk _
    (fun s ↦ Cofork.IsColimit.desc (Monad.beckAlgebraCoequalizer X) s.π (h s))
    (fun s ↦ Cofork.IsColimit.π_desc' (Monad.beckAlgebraCoequalizer X) s.π (h s))
    fun s _ hd ↦ Cofork.IsColimit.hom_ext (Monad.beckAlgebraCoequalizer X)
      (hd.trans (Cofork.IsColimit.π_desc' (Monad.beckAlgebraCoequalizer X) s.π (h s)).symm)

variable [HasColimitsOfSize.{v, v} M]
  (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n)
  (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] [HasCoequalizers L]

include hsplit in
/-- Composition with the balanced functor into the algebras is an equivalence onto balanced
functors cocontinuous in each variable. -/
theorem isEquivalence_cocontinuousPostcomp :
    (BalancedFunctor.cocontinuousPostcomp (B := balancedPureTensor adj hMr hMl hU)
      (pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU) L).IsEquivalence := by
  let Φ := BalancedFunctor.cocontinuousPostcomp (B := balancedPureTensor adj hMr hMl hU)
    (pureTensorFunctor_isCocontinuousBilinear adj hMr hMl hU) L
  have hcof : ∀ (G : CocontinuousLinearFunctor k (monad adj M).Algebra L)
      (X : (monad adj M).Algebra), Nonempty (IsColimit (Cofork.ofπ (G.obj.map (presentation adj X))
        ((G.obj.map_comp _ _).symm.trans
          ((congrArg G.obj.map (presentation_condition adj X)).trans (G.obj.map_comp _ _)) :
          G.obj.map (pureTensorMapLeft adj X.a g) ≫ G.obj.map (presentation adj X) =
            G.obj.map ((pureTensorBalance adj X.A (U.obj g) g).hom ≫
              pureTensorMapRight adj X.A (ev adj g)) ≫ G.obj.map (presentation adj X)))) :=
    fun G X ↦ by
      have := G.property.preservesColimits
      have : PreservesColimitsOfSize.{0, 0} G.obj :=
        preservesSmallestColimits_of_preservesColimits _
      exact ⟨isColimitCoforkMapOfIsColimit G.obj (presentation_condition adj X)
        (presentationIsColimit adj X)⟩
  have hfaith : Φ.Faithful := ⟨fun {G G'} η η' h ↦ InducedCategory.hom_ext
    (NatTrans.ext (funext fun X ↦ Cofork.IsColimit.hom_ext (hcof G X).some (by
      have h' : η.hom.app (pureTensor adj X.A g) = η'.hom.app (pureTensor adj X.A g) :=
        congrArg (fun t : Φ.obj G ⟶ Φ.obj G' ↦ (t.hom.toNatTrans.app X.A).app g) h
      exact (η.hom.naturality (presentation adj X)).trans ((congrArg (· ≫ _) h').trans
        (η'.hom.naturality (presentation adj X)).symm))))⟩
  have hfull : Φ.Full := ⟨fun {G G'} τ ↦ by
    let t : ∀ m n, G.obj.obj (pureTensor adj m n) ⟶ G'.obj.obj (pureTensor adj m n) := fun m n ↦
      (τ.hom.toNatTrans.app m).app n
    have ht₁ : ∀ {m m'} (f : m ⟶ m') n, G.obj.map (pureTensorMapLeft adj f n) ≫ t m' n =
        t m n ≫ G'.obj.map (pureTensorMapLeft adj f n) := fun f n ↦
      congrArg (fun s ↦ NatTrans.app s n) (τ.hom.toNatTrans.naturality f)
    have ht₂ : ∀ m {n n'} (h : n ⟶ n'), G.obj.map (pureTensorMapRight adj m h) ≫ t m n' =
        t m n ≫ G'.obj.map (pureTensorMapRight adj m h) := fun m n n' h ↦
      (τ.hom.toNatTrans.app m).naturality h
    have ht₃ : ∀ m c n, G.obj.map (pureTensorBalance adj m c n).hom ≫ t m (c ⊙ₗ n) =
        t (m ⊙ᵣ c) n ≫ G'.obj.map (pureTensorBalance adj m c n).hom := fun m c n ↦
      τ.hom.comm m c n
    have ht₄ : ∀ m c {n n'} (h : c ⊙ₗ n ⟶ n'),
        G.obj.map ((pureTensorBalance adj m c n).hom ≫ pureTensorMapRight adj m h) ≫ t m n' =
          t (m ⊙ᵣ c) n ≫
            G'.obj.map ((pureTensorBalance adj m c n).hom ≫ pureTensorMapRight adj m h) :=
      fun m c n n' h ↦ by
        simp only [Functor.map_comp, Category.assoc, ht₂, reassoc_of% (ht₃ m c n)]
    let s : ∀ X : (monad adj M).Algebra, G.obj.obj (pureTensor adj X.A g) ⟶ G'.obj.obj X :=
      fun X ↦ t X.A g ≫ G'.obj.map (presentation adj X)
    have hs : ∀ X, G.obj.map (pureTensorMapLeft adj X.a g) ≫ s X =
        G.obj.map ((pureTensorBalance adj X.A (U.obj g) g).hom ≫
          pureTensorMapRight adj X.A (ev adj g)) ≫ s X := fun X ↦ by
      refine (reassoc_of% (ht₁ X.a g)) _ |>.trans
        (Eq.trans ?_ ((reassoc_of% (ht₄ X.A (U.obj g) (ev adj g))) _).symm)
      exact congrArg _ ((G'.obj.map_comp _ _).symm.trans
        ((congrArg G'.obj.map (presentation_condition adj X)).trans (G'.obj.map_comp _ _)))
    let e : ∀ X, G.obj.obj X ⟶ G'.obj.obj X := fun X ↦
      Cofork.IsColimit.desc (hcof G X).some (s X) (hs X)
    have he : ∀ X, G.obj.map (presentation adj X) ≫ e X = s X := fun X ↦
      Cofork.IsColimit.π_desc' (hcof G X).some _ (hs X)
    have hnat : ∀ {X Y : (monad adj M).Algebra} (f : X ⟶ Y),
        G.obj.map f ≫ e Y = e X ≫ G'.obj.map f := fun {X Y} f ↦ by
      refine Cofork.IsColimit.hom_ext (hcof G X).some ?_
      change G.obj.map (presentation adj X) ≫ _ = G.obj.map (presentation adj X) ≫ _
      rw [← Functor.map_comp_assoc, ← presentation_naturality, Functor.map_comp, Category.assoc,
        he, reassoc_of% (he X)]
      refine ((reassoc_of% (ht₁ f.f g)) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg _ (by rw [← Functor.map_comp, ← Functor.map_comp, presentation_naturality])
    refine ⟨⟨{ app := e, naturality := fun X Y f ↦ hnat f }⟩, InducedCategory.hom_ext
      (BalancedFunctor.hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
        Cofork.IsColimit.hom_ext (hcof G (pureTensor adj m n)).some ?_))))⟩
    change G.obj.map (presentation adj (pureTensor adj m n)) ≫ e (pureTensor adj m n) =
      G.obj.map (presentation adj (pureTensor adj m n)) ≫ t m n
    refine (he _).trans ?_
    change t _ g ≫ _ = _
    rw [presentation_pureTensor]
    exact (ht₄ m (U.obj n) (ev adj n)).symm⟩
  have hsurj : Φ.EssSurj := ⟨fun F ↦ by
    obtain ⟨G, ⟨e⟩⟩ := exists_postcomp_iso adj hMr hMl hU F.obj F.property hsplit
    exact ⟨G, ⟨e⟩⟩⟩
  exact { }

end Canon.InternalEnd
