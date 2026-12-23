import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Componentwise

/-!
# Componentwise actions on balanced Deligne–Kelly products

An action on both factors of a balanced Deligne–Kelly product that commutes with the balancing
category extends to the product by cocontinuous linear functors, componentwise on pure tensors,
and is cocontinuous in the acting object wherever it is so on pure tensors.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v' u' u₁ u₂ u₃ u₄

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {K : Type u'} [Category.{v'} K] [MonoidalCategory K]
  [MonoidalLeftAction K M] [MonoidalLeftAction K N]
  [∀ p : K, (MonoidalLeftAction.actionLeft M p).Additive]
  [∀ p : K, (MonoidalLeftAction.actionLeft M p).Linear k]
  [∀ p : K, (MonoidalLeftAction.actionLeft N p).Additive]
  [∀ p : K, (MonoidalLeftAction.actionLeft N p).Linear k]
  (s : BalancedPair.ComponentwiseData K C M N)
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k C M N P} (h : B.IsBalancedDeligneKellyProduct)

include h in
/-- The componentwise translations extend to the product. -/
theorem nonempty_componentwiseExtension
    (hM : ∀ p : K, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M p))
    (hN : ∀ p : K, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft N p)) :
    letI := s.action k
    Nonempty (ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) K) := by
  let _ := s.action k
  have key : ∀ p : K, ∃ G : P ⥤ P, IsCocontinuousLinear k G ∧
      Nonempty (BalancedPair.extend B ⋙ G ≅
        MonoidalLeftAction.actionLeft (BalancedPair k C M N) p ⋙ BalancedPair.extend B) := by
    intro p
    let F := MonoidalLeftAction.actionLeft (BalancedPair k C M N) p
    have : F.Additive := ⟨fun {y z f g} ↦ map_add (s.map p) f g⟩
    have : F.Linear k := ⟨fun {y z} f r ↦ map_smul (s.map p) r f⟩
    refine h.exists_extend_comp_iso (F ⋙ BalancedPair.extend B) (fun m ↦ ?_) (fun n ↦ ?_) ?_
    · refine IsCocontinuousLinear.of_iso
        (F := MonoidalLeftAction.actionLeft N p ⋙ B.toFunctor.obj (p ⊙ₗ m))
        (e := NatIso.ofComponents (fun n ↦ Iso.refl _) fun g ↦ ?_)
        (h := (hN p).comp (h.isCocontinuousBilinear.cocontinuousLinear_left _))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (s.map_pair (x := ⟨m, _⟩) (y := ⟨m, _⟩) p (𝟙 m) g)).symm
      erw [BalancedPair.extendMap_pair]
      simp
      rfl
    · refine IsCocontinuousLinear.of_iso
        (F := MonoidalLeftAction.actionLeft M p ⋙ B.toFunctor.flip.obj (p ⊙ₗ n))
        (e := NatIso.ofComponents (fun m ↦ Iso.refl _) fun f ↦ ?_)
        (h := (hM p).comp (h.isCocontinuousBilinear.cocontinuousLinear_right _))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (s.map_pair (x := ⟨_, n⟩) (y := ⟨_, n⟩) p f (𝟙 n))).symm
      erw [BalancedPair.extendMap_pair]
      simp
      rfl
    · intro m c n
      change IsIso (BalancedPair.extendMap B _ _ (s.map p (BalancedPair.balanceHom k m c n)))
      rw [BalancedPair.balanceHom, s.map_homMk, BalancedPair.extendMap_homMk]
      simp only [MonoidalLeftAction.actionHomRight_id]
      erw [Category.id_comp, Category.comp_id]
      infer_instance
  choose G hG hθ using key
  exact ⟨{ functor := G, mem := hG, iso := fun p y ↦ (hθ p).some.app y,
           iso_naturality := fun p _ _ f ↦ (hθ p).some.hom.naturality f }⟩

variable (L : @ActionExtension _ _ _ _ (BalancedPair.extend B) (cocontinuousLinearFunctors k P P)
  K _ _ (s.action k))

/-- The extended translation on a pure tensor. -/
noncomputable def componentwiseIso (p : K) (m : M) (n : N) :
    letI := s.action k
    (L.functor p).obj ((B.toFunctor.obj m).obj n) ≅ (B.toFunctor.obj (p ⊙ₗ m)).obj (p ⊙ₗ n) :=
  letI := s.action k
  L.iso p ⟨m, n⟩

omit h in
/-- The comparison on pure tensors is natural in both halves. -/
theorem componentwiseIso_naturality (p : K) {m m' : M} (f : m ⟶ m') {n n' : N} (g : n ⟶ n') :
    letI := s.action k
    (L.functor p).map ((B.toFunctor.map f).app n ≫ (B.toFunctor.obj m').map g) ≫
        (componentwiseIso s L p m' n').hom =
      (componentwiseIso s L p m n).hom ≫
        (B.toFunctor.map (p ⊴ₗ f)).app _ ≫ (B.toFunctor.obj _).map (p ⊴ₗ g) := by
  let _ := s.action k
  rw [← BalancedPair.extendMap_pair B (x := ⟨m, n⟩) (y := ⟨m', n'⟩) f g]
  refine (L.iso_naturality p (BalancedPair.pair f g :
    (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n'⟩)).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (BalancedPair.extendMap B _ _) (s.map_pair
    (x := ⟨m, n⟩) (y := ⟨m', n'⟩) p f g)).trans (BalancedPair.extendMap_pair B _ _)

omit h in
/-- The comparison on pure tensors commutes with the balancing. -/
theorem componentwiseIso_balance (p : K) (m : M) (c : C) (n : N) :
    letI := s.action k
    (L.functor p).map (B.balance m c n).hom ≫ (componentwiseIso s L p m (c ⊙ₗ n)).hom =
      (componentwiseIso s L p (m ⊙ᵣ c) n).hom ≫
        (B.toFunctor.map (s.fstIso p m c).hom).app _ ≫ (B.balance (p ⊙ₗ m) c (p ⊙ₗ n)).hom ≫
          (B.toFunctor.obj _).map (s.sndIso c p n).hom := by
  let _ := s.action k
  rw [← extendMap_balanceHom (B := B) m c n]
  refine (L.iso_naturality p (BalancedPair.balanceHom k m c n)).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (BalancedPair.extendMap B _ _) (s.map_homMk p c _ _)).trans
    ((BalancedPair.extendMap_homMk B c _ _).trans ?_)
  simp only [MonoidalLeftAction.actionHomRight_id]
  erw [Category.id_comp, Category.comp_id]

variable {A : Type u₄} [Category.{v} A] [Preadditive A] [Linear k A] (J : A ⥤ K)

/-- The extended translations are cocontinuous linear in an object mapped to `K` as soon as they
are so on pure tensors. -/
theorem isCocontinuousLinear_componentwise_param
    (hJ : ∀ m n,
        IsCocontinuousLinear k ((J ⋙ (MonoidalLeftAction.curriedAction K M).flip.obj m).prod'
      (J ⋙ (MonoidalLeftAction.curriedAction K N).flip.obj n) ⋙ Functor.uncurry.obj B.toFunctor))
    (z : P) :
    letI := s.action k
    letI := L.toAction h.restrictsUniquely
    IsCocontinuousLinear k (J ⋙ MonoidalLeftAction.actionRight K z) := by
  let _ := s.action k
  let _ := L.toAction h.restrictsUniquely
  refine h.isCocontinuousLinear_flip_obj (J ⋙ MonoidalLeftAction.curriedAction K P)
    (fun a ↦ L.mem (J.obj a)) (fun m n ↦ (hJ m n).of_iso ?_) z
  refine NatIso.ofComponents (fun a ↦ (componentwiseIso s L (J.obj a) m n).symm) fun {a a'} φ ↦ ?_
  refine Eq.trans ?_ (congrArg ((componentwiseIso s L (J.obj a) m n).inv ≫ ·)
    (L.actMap_app h.restrictsUniquely (J.map φ) ⟨m, n⟩)).symm
  refine Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm
  refine congrArg (· ≫ _) ?_
  exact (BalancedPair.extendMap_pair B (x := ⟨_, _⟩) (y := ⟨_, _⟩)
    (J.map φ ⊵ₗ m) (J.map φ ⊵ₗ n)).symm

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
