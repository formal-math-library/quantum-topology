/-
The relative tensor product over the annulus, as one over a tensor category.
-/
import Canon.Lemmas.Supplements.AnnulusCategory.RestrictBalanced
import Canon.Lemmas.Supplements.AnnulusCategory.RestrictLoops
import Canon.Lemmas.Supplements.AnnulusTensor.Exchange
import Canon.FurtherTheorems.AnnulusTensor

/-!
# The relative tensor product over the tensor category of the annulus

Let the category `D` of the annulus act on `M` from the left and on `N` from the right.  Functors on
`N × M` that are cocontinuous and balanced over `D` are those that are balanced over the braided
category `A`, acting by discs, and respect the loops.  So the relative tensor product over the
annulus, given by discs and loops, is the one over the tensor category `D`.

* `Supplements.discFunctor`: restriction to the discs of cocontinuous balanced functors.
* `Supplements.exists_discBalanced_eq`: its image.
* `Supplements.isAnnulusTensorProduct_iff_isRelativeDeligneKellyProduct`: the relative tensor
  product over the annulus is the relative Deligne–Kelly product over `D`.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat
open FactorizationHomology.Bridge (leftActionOfRight)
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Supplements

attribute [local instance] leftActionOfRight

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  [MonoidalLeftAction D M] [MonoidalRightAction D N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a} {E : BraidedModuleCategory A N}
  {φ : ∀ (a : A) (m : M), I.obj a ⊙ₗ m ≅ a ⊙ₗ m}
  (hφ : RestrictsToLeft I ν (fun (a : A) (m : M) => (Γ m a).symm) φ)
  {ψ : ∀ (n : N) (a : A), n ⊙ᵣ I.obj a ≅ n ⊙ᵣ a} (hψ : RestrictsToRight I ν E.aut ψ)

omit [Preadditive A] [Linear k A] in
/-- Balanced functors with the same functor and the same balancing are equal. -/
theorem eq_of_balancing_heq {B B' : BalancedFunctor k A M N L} (h : B.functor = B'.functor)
    (h' : HEq B.balancing B'.balancing) : B = B' := by
  cases B
  cases B'
  cases h
  cases h'
  rfl

/-- A functor on `N × M` that is balanced over `D`, as one on `M × N` that is balanced over `A`. -/
def discBalanced (B : BalancedFunctor k D N M L) : BalancedFunctor k A M N L :=
  moveForth E (restrictBalanced hψ hφ B)

omit [Preadditive A] [Linear k A] [Preadditive D] [Linear k D] in
/-- The balancing over `A`, in terms of that over `D`. -/
theorem discBalanced_balancing_hom (B : BalancedFunctor k D N M L) (m : M) (a : A) (n : N) :
    ((discBalanced hφ hψ B).balancing m a n).hom = (B.functor.obj n).map (φ a m).inv ≫
      (B.balancing n (I.obj a) m).inv ≫ (B.functor.map (ψ n a).hom).app m ≫
        (B.functor.map (E.aut n a).inv).app m := by
  simp [discBalanced, moveForth, restrictBalanced]

omit [Preadditive A] [Linear k A] [Preadditive D] [Linear k D] in
/-- A transformation respects the balancings over `A` if it respects those over `D` at the discs. -/
theorem discBalanced_comm_iff {F G : BalancedFunctor k D N M L} (t : F.functor ⟶ G.functor) (m : M)
    (a : A) (n : N) :
    ((discBalanced hφ hψ F).balancing m a n).hom ≫ (t.app (n ⊙ᵣ a)).app m =
        (t.app n).app (m ⊙ᵣ a) ≫ ((discBalanced hφ hψ G).balancing m a n).hom ↔
      (F.balancing n (I.obj a) m).hom ≫ (t.app n).app (I.obj a ⊙ₗ m) =
        (t.app (n ⊙ᵣ I.obj a)).app m ≫ (G.balancing n (I.obj a) m).hom := by
  have e₁ : ((discBalanced hφ hψ F).balancing m a n).hom ≫ (t.app (n ⊙ᵣ a)).app m =
      (F.functor.obj n).map (φ a m).inv ≫ ((F.balancing n (I.obj a) m).inv ≫
        (t.app (n ⊙ᵣ I.obj a)).app m) ≫ (G.functor.map (ψ n a).hom).app m ≫
          (G.functor.map (E.aut n a).inv).app m := by
    have h {n n' : N} (f : n ⟶ n') : (F.functor.map f).app m ≫ (t.app n').app m =
        (t.app n).app m ≫ (G.functor.map f).app m :=
      congrArg (fun s => s.app m) (t.naturality f)
    rw [discBalanced_balancing_hom]
    change ((F.functor.obj n).map (φ a m).inv ≫ (F.balancing n (I.obj a) m).inv ≫
      (F.functor.map (ψ n a).hom).app m ≫ (F.functor.map (E.aut n a).inv).app m) ≫
        (t.app (n ⊙ᵣ a)).app m = _
    simp only [Category.assoc]
    rw [h, reassoc_of% h]
  have e₂ : (t.app n).app (m ⊙ᵣ a) ≫ ((discBalanced hφ hψ G).balancing m a n).hom =
      (F.functor.obj n).map (φ a m).inv ≫ ((t.app n).app (I.obj a ⊙ₗ m) ≫
        (G.balancing n (I.obj a) m).inv) ≫ (G.functor.map (ψ n a).hom).app m ≫
          (G.functor.map (E.aut n a).inv).app m := by
    rw [discBalanced_balancing_hom]
    change (t.app n).app (m ⊙ᵣ a) ≫ (G.functor.obj n).map (φ a m).inv ≫
      (G.balancing n (I.obj a) m).inv ≫ (G.functor.map (ψ n a).hom).app m ≫
        (G.functor.map (E.aut n a).inv).app m = _
    simp only [Category.assoc]
    exact ((t.app n).naturality_assoc (φ a m).inv _).symm
  rw [e₁, e₂]
  change @Eq ((F.functor.obj n).obj (a ⊙ₗ m) ⟶ (G.functor.obj (n ⊙ᵣ a)).obj m) _ _ ↔ _
  rw [cancel_epi, cancel_mono, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact eq_comm

omit [Preadditive A] [Linear k A] [Preadditive D] [Linear k D] in
/-- A functor that is balanced over `D` respects the loops. -/
theorem respectsLoops_discBalanced (B : BalancedFunctor k D N M L) :
    RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) (discBalanced hφ hψ B) :=
  (respectsLoops_restrictBalanced hψ hφ B).moveForth E

variable (k L) in
/-- Restriction to the discs of functors that are cocontinuous and balanced over `D`. -/
def discFunctor : (cocontinuousBalanced k D N M L).FullSubcategory ⥤
    (cocontinuousBalanced k A M N L).FullSubcategory where
  obj F := ⟨discBalanced hφ hψ F.obj, F.property.2, F.property.1⟩
  map {F G} t := ObjectProperty.homMk
    { natTrans := (flipFunctor N M L).map t.hom.natTrans
      comm := fun m a n =>
        (discBalanced_comm_iff hφ hψ t.hom.natTrans m a n).2 (t.hom.comm n (I.obj a) m) }

instance : (discFunctor k L hφ hψ).Faithful where
  map_injective {F G} t t' h := by
    have h' : (flipFunctor N M L).map t.hom.natTrans = (flipFunctor N M L).map t'.hom.natTrans :=
      congrArg (fun s => s.hom.natTrans) h
    refine ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext ?_)
    ext n m
    exact congrArg (fun s => (s.app m).app n) h'

section Extension

variable (h : IsAnnulusCategory k I ν) [IsLocallyPresentable.{u} L]
  (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D M))
  (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N))

include h hM hN

omit [MonoidalRightAction A M] [MonoidalRightAction A N] in
/-- A transformation that respects the balancings over `D` at the discs respects them. -/
theorem comm_of_forall_disc {F G : BalancedFunctor k D N M L}
    (hF : IsCocontinuousBilinear k F.functor) (hG : IsCocontinuousBilinear k G.functor)
    (t : F.functor ⟶ G.functor)
    (ht : ∀ n a m, (F.balancing n (I.obj a) m).hom ≫ (t.app n).app (I.obj a ⊙ₗ m) =
      (t.app (n ⊙ᵣ I.obj a)).app m ≫ (G.balancing n (I.obj a) m).hom) (n : N) (d : D) (m : M) :
    (F.balancing n d m).hom ≫ (t.app n).app (d ⊙ₗ m) =
      (t.app (n ⊙ᵣ d)).app m ≫ (G.balancing n d m).hom := by
  refine h.eq_of_forall_disc (G := MonoidalRightAction.actionLeft D n ⋙ F.functor.flip.obj m)
    (H := MonoidalLeftAction.actionRight D m ⋙ G.functor.obj n)
    ((hN.2 n).comp k (hF.2 m)) ((hM.2 m).comp k (hG.1 n))
    (γ := fun d => (F.balancing n d m).hom ≫ (t.app n).app (d ⊙ₗ m))
    (γ' := fun d => (t.app (n ⊙ᵣ d)).app m ≫ (G.balancing n d m).hom) ?_ ?_ ?_ d
  · intro d d' f
    change (F.functor.map (n ⊴ᵣ f)).app m ≫ (F.balancing n d' m).hom ≫ (t.app n).app (d' ⊙ₗ m) =
      ((F.balancing n d m).hom ≫ (t.app n).app (d ⊙ₗ m)) ≫ (G.functor.obj n).map (f ⊵ₗ m)
    rw [F.balancing_naturality_middle_assoc, Category.assoc, (t.app n).naturality]
  · intro d d' f
    change (F.functor.map (n ⊴ᵣ f)).app m ≫ (t.app (n ⊙ᵣ d')).app m ≫ (G.balancing n d' m).hom =
      ((t.app (n ⊙ᵣ d)).app m ≫ (G.balancing n d m).hom) ≫ (G.functor.obj n).map (f ⊵ₗ m)
    rw [Category.assoc, ← G.balancing_naturality_middle, ← NatTrans.comp_app_assoc, t.naturality,
      NatTrans.comp_app_assoc]
  · exact fun a => ht n a m

/-- The restriction to the discs is full. -/
theorem full_discFunctor : (discFunctor k L hφ hψ).Full where
  map_surjective {F G} s := by
    let t : F.obj.functor ⟶ G.obj.functor := (flipFunctor M N L).map s.hom.natTrans
    have ht := comm_of_forall_disc h hM hN F.property G.property t fun n a m =>
      (discBalanced_comm_iff hφ hψ t m a n).1 (s.hom.comm m a n)
    exact ⟨ObjectProperty.homMk { natTrans := t, comm := ht }, rfl⟩

/-- A functor that is balanced over `A` and respects the loops is balanced over `D`. -/
theorem exists_discBalanced_eq {B : BalancedFunctor k A M N L}
    (hF : IsCocontinuousBilinear k B.functor)
    (hB : RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) B) :
    ∃ B' : BalancedFunctor k D N M L, B'.functor = B.functor.flip ∧ discBalanced hφ hψ B' = B := by
  have hθ := (hB.moveBack E).movesDiscs hψ hφ
  have hF' : IsCocontinuousBilinear k (moveBack E B).functor := ⟨hF.2, hF.1⟩
  obtain ⟨β, hβ⟩ := hθ.exists_extendsMoves h hF' hN hM
  refine ⟨hβ.balancedFunctor h hF' hN hM hθ h.isPrTensor.isCocontinuousBilinear_curriedTensor, rfl,
    ?_⟩
  have e (m : M) (a : A) (n : N) : (discBalanced hφ hψ (hβ.balancedFunctor h hF' hN hM hθ
      h.isPrTensor.isCocontinuousBilinear_curriedTensor)).balancing m a n = B.balancing m a n := by
    have e : (β n (I.obj a) m).inv = (B.functor.map (φ a m).hom).app n ≫
        (B.balancing m a n).hom ≫ (B.functor.obj m).map (E.aut n a).hom ≫
          (B.functor.obj m).map (ψ n a).inv := by
      rw [hβ.disc]
      change ((B.functor.map (φ a m).hom).app n ≫ ((B.balancing m a n).hom ≫
        (B.functor.obj m).map (E.aut n a).hom)) ≫ (B.functor.obj m).map (ψ n a).inv = _
      simp only [Category.assoc]
    refine Iso.ext ?_
    rw [discBalanced_balancing_hom]
    change (B.functor.map (φ a m).inv).app n ≫ (β n (I.obj a) m).inv ≫
      (B.functor.obj m).map (ψ n a).hom ≫ (B.functor.obj m).map (E.aut n a).inv = _
    rw [e]
    change (B.functor.map (φ a m).inv).app n ≫ ((B.functor.map (φ a m).hom).app n ≫
      (B.balancing m a n).hom ≫ (B.functor.obj m).map (E.aut n a).hom ≫
        (B.functor.obj m).map (ψ n a).inv) ≫ (B.functor.obj m).map (ψ n a).hom ≫
          (B.functor.obj m).map (E.aut n a).inv = (B.balancing m a n).hom
    simp only [Category.assoc]
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    simp only [← Functor.map_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    simp
  exact eq_of_balancing_heq rfl
    (heq_of_eq (funext fun m => funext fun a => funext fun n => e m a n))

end Extension

omit [Preadditive A] [Linear k A] [Preadditive D] [Linear k D] in
/-- The balancing over `A` of a composite is the image of the balancing. -/
theorem discBalanced_postcomp_balancing_hom (B : BalancedFunctor k D N M Q) (G : Q ⥤ L)
    (hG : IsRightExactLinear k G) (m : M) (a : A) (n : N) :
    ((discBalanced hφ hψ (B.postcomp G hG)).balancing m a n).hom =
      (((discBalanced hφ hψ B).postcomp G hG).balancing m a n).hom := by
  rw [discBalanced_balancing_hom]
  change G.map ((B.functor.obj n).map (φ a m).inv) ≫ G.map (B.balancing n (I.obj a) m).inv ≫
    G.map ((B.functor.map (ψ n a).hom).app m) ≫ G.map ((B.functor.map (E.aut n a).inv).app m) =
      G.map ((discBalanced hφ hψ B).balancing m a n).hom
  rw [discBalanced_balancing_hom]
  simp only [← Functor.map_comp]
  rfl

/-- Composition with a cocontinuous functor commutes with the restriction to the discs. -/
def postcompDiscIso (B : BalancedFunctor k D N M Q) (hB : IsCocontinuousBilinear k B.functor) :
    postcompBalanced k L B hB ⋙ discFunctor k L hφ hψ ≅
      postcompBalanced k L (discBalanced hφ hψ B) ⟨hB.2, hB.1⟩ :=
  NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (BalancedFunctor.isoMk (Iso.refl _)
    fun m a n => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact discBalanced_postcomp_balancing_hom hφ hψ B G.obj (G.property.isRightExactLinear k) m a
        n)) fun {G G'} t => by
    refine ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext ?_)
    ext m n
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A functor followed by a fully faithful one is an equivalence if the composite is fully faithful
and has the right image. -/
theorem isEquivalence_iff_of_comp_iso {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    {P : X ⥤ Y} {R : Y ⥤ Z} [R.Full] [R.Faithful] {S : X ⥤ Z} (e : P ⋙ R ≅ S) :
    P.IsEquivalence ↔ S.Full ∧ S.Faithful ∧ ∀ y, S.essImage (R.obj y) := by
  constructor
  · intro hP
    exact ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e, fun y =>
      ⟨P.objPreimage y, ⟨(e.app _).symm ≪≫ R.mapIso (P.objObjPreimageIso y)⟩⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have := Functor.Full.of_iso e.symm
    have := Functor.Faithful.of_iso e.symm
    have : P.Faithful := Functor.Faithful.of_comp P R
    have : P.Full := Functor.Full.of_comp_faithful P R
    have : P.EssSurj := ⟨fun y => by
      obtain ⟨x, ⟨f⟩⟩ := h₃ y
      exact ⟨x, ⟨R.preimageIso (e.app x ≪≫ f)⟩⟩⟩
    exact { }

include hφ hψ in
/-- **Agreement with the source.**  Let the category `D` of the annulus act on `M` from the left and
on `N` from the right, so that the discs act as they do in these module categories and their loops
by the inverse of `Γ` and by `E`.  Then `T` is the relative tensor product over the annulus exactly
if it is the relative Deligne–Kelly product over `D`. -/
theorem isAnnulusTensorProduct_iff_isRelativeDeligneKellyProduct (h : IsAnnulusCategory k I ν)
    (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D M))
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N)) {T : M ⥤ N ⥤ Q} :
    IsAnnulusTensorProduct k Γ E T ↔ ∃ B : BalancedFunctor k D N M Q, B.functor = T.flip ∧
      IsRelativeDeligneKellyProduct k B := by
  have key (B : BalancedFunctor k D N M Q) (hB : IsCocontinuousBilinear k B.functor)
      (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
      [IsLocallyPresentable.{u} L] :
      (postcompBalanced k L B hB).IsEquivalence ↔
        (postcompBalanced k L (discBalanced hφ hψ B) ⟨hB.2, hB.1⟩).Full ∧
          (postcompBalanced k L (discBalanced hφ hψ B) ⟨hB.2, hB.1⟩).Faithful ∧
            ∀ F, (postcompBalanced k L (discBalanced hφ hψ B) ⟨hB.2, hB.1⟩).essImage F ↔
              RespectsLoops Γ (fun (a : A) (n : N) => (E.aut n a).symm) F.obj := by
    have := full_discFunctor hφ hψ (L := L) h hM hN
    rw [isEquivalence_iff_of_comp_iso (postcompDiscIso hφ hψ B hB)]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H F => ⟨?_, fun hF => ?_⟩,
      fun H F => (H _).2 (respectsLoops_discBalanced hφ hψ F.obj)⟩
    · rintro ⟨G, ⟨e⟩⟩
      exact (respectsLoops_discBalanced hφ hψ _).of_iso
        ((cocontinuousBalanced k A M N L).ι.mapIso ((postcompDiscIso hφ hψ B hB).app G ≪≫ e))
    · obtain ⟨B', e, e'⟩ := exists_discBalanced_eq hφ hψ h hM hN F.property hF
      have hB' : IsCocontinuousBilinear k B'.functor := e ▸ ⟨F.property.2, F.property.1⟩
      have e'' : (discFunctor k L hφ hψ).obj ⟨B', hB'⟩ = F := ObjectProperty.FullSubcategory.ext e'
      exact e'' ▸ H ⟨B', hB'⟩
  constructor
  · rintro ⟨-, hQ, B, hB, rfl, hU⟩
    obtain ⟨B', e, rfl⟩ := exists_discBalanced_eq hφ hψ h hM hN hB
      (((hU Q).2.2 ((postcompBalanced k Q B hB).obj ⟨𝟭 Q, isCocontinuousLinear_id k⟩)).1
        ⟨_, ⟨Iso.refl _⟩⟩)
    exact ⟨B', e, hQ, ⟨hB.2, hB.1⟩, fun L => (key B' ⟨hB.2, hB.1⟩ L).2 (hU L)⟩
  · rintro ⟨B, e, hB⟩
    refine ⟨hφ.isAnnulusModule h.toIsAnnulusAutomorphism, hB.isLocallyPresentable,
      discBalanced hφ hψ B, ⟨hB.isCocontinuousBilinear.2, hB.isCocontinuousBilinear.1⟩,
      congrArg Functor.flip e, fun L => (key B _ L).1 (hB.isEquivalence L)⟩

end Supplements

end
