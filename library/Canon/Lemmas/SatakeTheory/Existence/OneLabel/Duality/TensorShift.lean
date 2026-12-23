import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.CommShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionPairing

/-!
# Tensor products into complexes of homomorphisms commute with shifts

The map from the tensor product of a complex of homomorphisms to the complex of homomorphisms out of
the tensor product has no sign, so it commutes with the shifts, whose signs only depend on the
degrees.

## Main results

* `ClassicalLanglands.RelativeBimodule.TensorPairing.commShift_tensorDual`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex
open ClassicalLanglands.SheafHomComplex Pretriangulated.Opposite
open ClassicalLanglands.RelativeBimodule (onComplexes)

namespace CategoryTheory

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive] [F.PreservesZeroMorphisms] (K : CochainComplex C ℤ)

/-- The shift of the image of a complex is the image of the shift. -/
def Functor.mapShift (c : ℤ) :
    (shiftFunctor (CochainComplex D ℤ) c).obj ((onComplexes F).obj K) ⟶
      (onComplexes F).obj ((shiftFunctor (CochainComplex C ℤ) c).obj K) :=
  ((F.mapHomologicalComplex _).commShiftIso c).inv.app K

theorem Functor.mapShift_comp_v {L : CochainComplex D ℤ} {n c : ℤ}
    (z : HomComplex.Cochain
      ((onComplexes F).obj ((shiftFunctor (CochainComplex C ℤ) c).obj K)) L n) (p q : ℤ)
    (hpq : p + n = q) :
    ((HomComplex.Cochain.ofHom (F.mapShift K c)).comp z (zero_add n)).v p q hpq = z.v p q hpq := by
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, mapShift,
    Functor.mapHomologicalComplex_commShiftIso_inv_app_f]
  exact Category.id_comp _

omit [F.Additive] in
theorem Functor.map_shiftFunctorObjXIso_hom (c p m : ℤ) (h : m = p + c) :
    F.map (K.shiftFunctorObjXIso c p m h).hom =
      (shiftFunctorObjXIso ((onComplexes F).obj K) c p m h).hom := by
  subst h
  exact F.map_id _

end

/-- Adjuncts of a commutative square. -/
theorem Adjunction.map_homEquiv_symm_comp {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {A A' : C} {B B' E : D} (a : A ⟶ A') (c : A' ⟶ G.obj B) (d : B ⟶ E)
    (c' : A ⟶ G.obj B') (e : B' ⟶ E) (h : a ≫ c ≫ G.map d = c' ≫ G.map e) :
    F.map a ≫ (adj.homEquiv _ _).symm c ≫ d = (adj.homEquiv _ _).symm c' ≫ e := by
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, ← h]
  exact (adj.homEquiv_naturality_left_symm _ _).symm

end CategoryTheory

namespace CategoryTheory.NatTrans

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Preadditive C] [Preadditive D] [Preadditive C'] [Preadditive D']
  {P : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ} [P.CommShift ℤ]
  {P' : (CochainComplex D ℤ)ᵒᵖ ⥤ CochainComplex D' ℤ} [P'.CommShift ℤ]
  {F : C ⥤ D} [F.Additive] [F.PreservesZeroMorphisms] {F' : C' ⥤ D'} [F'.Additive]
  [F'.PreservesZeroMorphisms]

/-- A transformation of contravariant functors of complexes given by an adjunction commutes with
shifts if the adjuncts do so in each degree. -/
theorem commShift_of_adjuncts {G : D' ⥤ C'} (adj : F' ⊣ G)
    (τ : P ⋙ onComplexes F' ⟶ (onComplexes F).op ⋙ P')
    (t : ∀ (K : CochainComplex C ℤ) (i : ℤ), (P.obj (op K)).X i ⟶
      G.obj ((P'.obj (op ((onComplexes F).obj K))).X i))
    (ht : ∀ K i, (τ.app (op K)).f i = (adj.homEquiv _ _).symm (t K i))
    (σ : ∀ (n : ℤ) (K : CochainComplex C ℤ), (P.obj (op K))⟦n⟧ ≅ P.obj (op (K⟦-n⟧)))
    (hσ : ∀ n K, (P.commShiftIso n).hom.app K =
      P.map ((Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).hom.app K) ≫
        (σ n K.unop).inv)
    (σ' : ∀ (n : ℤ) (K : CochainComplex D ℤ), (P'.obj (op K))⟦n⟧ ≅ P'.obj (op (K⟦-n⟧)))
    (hσ' : ∀ n K, (P'.commShiftIso n).hom.app K =
      P'.map ((Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).hom.app K) ≫
        (σ' n K.unop).inv)
    (h : ∀ (n : ℤ) (K : CochainComplex C ℤ) (i : ℤ),
      (σ n K).hom.f i ≫ t (K⟦-n⟧) i ≫ G.map ((P'.map (F.mapShift K (-n)).op).f i) =
        t K (i + n) ≫ G.map ((σ' n ((onComplexes F).obj K)).hom.f i)) :
    NatTrans.CommShift τ ℤ where
  shift_comm n := by
    refine shift_comm_of_op τ n (-n) (add_neg_cancel n) (σ n) (hσ n) (σ' n) (hσ' n)
      fun K => HomologicalComplex.hom_ext _ _ fun i => ?_
    have e := adj.map_homEquiv_symm_comp ((σ n K).hom.f i) (t (K⟦-n⟧) i)
      ((P'.map (F.mapShift K (-n)).op).f i) (t K (i + n))
      ((σ' n ((onComplexes F).obj K)).hom.f i) (h n K i)
    rw [← ht] at e
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
      CochainComplex.shiftFunctor_map_f', Functor.mapHomologicalComplex_map_f]
    exact (e.trans (congrArg (· ≫ (σ' n ((onComplexes F).obj K)).hom.f i)
      (ht K (i + n)).symm)).trans (Category.id_comp _).symm

end CategoryTheory.NatTrans

namespace ClassicalLanglands.RelativeBimodule

/-- The transformation given by adjuncts in each degree commutes with shifts if the adjuncts do. -/
theorem commShift_dualAdjunct {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Preadditive A]
    [Preadditive B] {F : A ⥤ B} [F.Additive] [F.PreservesZeroMorphisms] {G : B ⥤ A} (adj : F ⊣ G)
    {P : Opposite.{u + 2} (CochainComplex A ℤ) ⥤ CochainComplex A ℤ} [P.CommShift ℤ]
    {P' : Opposite.{u + 2} (CochainComplex B ℤ) ⥤ CochainComplex B ℤ} [P'.CommShift ℤ]
    (c : ∀ K n, (P.obj (op K)).X n ⟶ G.obj ((P'.obj (op ((onComplexes F).obj K))).X n))
    (hc : ∀ K n m, n + 1 = m → c K n ≫ G.map ((P'.obj (op ((onComplexes F).obj K))).d n m) =
      (P.obj (op K)).d n m ≫ c K m)
    (hn : ∀ (K L : CochainComplex A ℤ) (g : L ⟶ K) n, (P.map g.op).f n ≫ c L n =
      c K n ≫ G.map ((P'.map ((onComplexes F).map g).op).f n))
    (σ : ∀ (n : ℤ) (K : CochainComplex A ℤ), (P.obj (op K))⟦n⟧ ≅ P.obj (op (K⟦-n⟧)))
    (hσ : ∀ n K, (P.commShiftIso n).hom.app K =
      P.map ((Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).hom.app K) ≫
        (σ n K.unop).inv)
    (σ' : ∀ (n : ℤ) (K : CochainComplex B ℤ), (P'.obj (op K))⟦n⟧ ≅ P'.obj (op (K⟦-n⟧)))
    (hσ' : ∀ n K, (P'.commShiftIso n).hom.app K =
      P'.map ((Pretriangulated.shiftFunctorOpIso _ n (-n) (add_neg_cancel n)).hom.app K) ≫
        (σ' n K.unop).inv)
    (h : ∀ (n : ℤ) (K : CochainComplex A ℤ) (i : ℤ),
      (σ n K).hom.f i ≫ c (K⟦-n⟧) i ≫ G.map ((P'.map (F.mapShift K (-n)).op).f i) =
        c K (i + n) ≫ G.map ((σ' n ((onComplexes F).obj K)).hom.f i)) :
    NatTrans.CommShift (dualAdjunct adj P P' c hc hn) ℤ :=
  NatTrans.commShift_of_adjuncts adj _ c (fun _ _ => rfl) σ hσ σ' hσ' h

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj) (K : CochainComplex (SheafOfModules.{u} R) ℤ)

namespace TensorPairing

variable {T} {φ ψ : R ⟶ E} {φ' ψ' : S ⟶ E'}
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {I : CochainComplex (SheafOfModules.{u} E') ℤ}
  (b : T.TensorPairing φ ψ φ' ψ' J I)

theorem pairCochain_leftShift {n : ℤ} {U : Opens X} {V : Opens Y}
    (h : U ≤ (Opens.map f).obj V) (z : Sections J K n φ V) (t : T.carrier.obj (op U))
    (c n' : ℤ) (hn : n + c = n') :
    (HomComplex.Cochain.ofHom (T.sheafTensorOnSheaves.mapShift K c)).comp
        (b.pairCochain h (z.leftShift c n' hn) t) (zero_add n') =
      (b.pairCochain h z t).leftShift c n' hn := by
  refine HomComplex.Cochain.ext _ _ fun p q hpq => ?_
  rw [Functor.mapShift_comp_v,
    HomComplex.Cochain.leftShift_v _ c n' hn p q hpq (p + c) (by omega)]
  rw [pairCochain_v, HomComplex.Cochain.leftShift_v _ c n' hn p q hpq (p + c) (by omega),
    pairCochain_v, Units.smul_def, Units.smul_def]
  refine (map_zsmul (b.pairHomAdd h t) _ _).trans (congrArg _ ?_)
  refine (b.pairHom_precomp h _ _ t).trans ?_
  exact congrArg (· ≫ b.pairHom h (z.v (p + c) q (by omega)) t)
    (T.sheafTensorOnSheaves.map_shiftFunctorObjXIso_hom K c p (p + c) (by omega))

variable (hcomm : ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r)
  (hcomm' : ∀ W r s, φ'.hom.app W r * ψ'.hom.app W s = ψ'.hom.app W s * φ'.hom.app W r)

variable (J) in
/-- The shift of a complex of homomorphisms, between values of the functor. -/
def shiftValue (n : ℤ) (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    ((functor hcomm J).obj (op K))⟦n⟧ ≅ (functor hcomm J).obj (op (K⟦-n⟧)) :=
  shiftIso hcomm J K (Int.neg_neg n).symm

theorem tensorDualCurry_shift (n i : ℤ) :
    (shiftValue J hcomm n K).hom.f i ≫ b.tensorDualCurry hcomm hcomm' (K⟦-n⟧) i ≫
        T.sheafHom.map (((functor hcomm' I).map (T.sheafTensorOnSheaves.mapShift K (-n)).op).f i) =
      b.tensorDualCurry hcomm hcomm' K (i + n) ≫ T.sheafHom.map
        ((shiftValue I hcomm' n ((onComplexes T.sheafTensorOnSheaves).obj K)).hom.f i) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections J K (i + n) φ V.unop => T.homSections_ext fun U t => by
      have hn := (Int.neg_neg n).symm
      have e₁ := congrArg (b.pairCochain U.2 · t) (shiftIso_hom_apply hcomm J K hn i V z)
      have e₂ := b.cochainValue_apply hcomm' z U t
      have e₃ := shiftIso_hom_apply hcomm' I
        ((onComplexes T.sheafTensorOnSheaves).obj K) hn i (op U.1)
        (b.pairCochain U.2 z t)
      have e₄ := (b.cochainValue_apply hcomm' ((shiftIso hcomm J K hn).hom.f i |>.val.app V z) U
        t).trans e₁
      refine Eq.trans ?_ ((b.pairCochain_leftShift K U.2 z t (-n) i (by omega)).trans
        (e₃.symm.trans ?_))
      · exact congrArg ((HomComplex.Cochain.ofHom (T.sheafTensorOnSheaves.mapShift K (-n))).comp ·
          (zero_add i)) e₄
      · exact congrArg (fun a => ((shiftIso hcomm' I
          ((onComplexes T.sheafTensorOnSheaves).obj K) hn).hom.f i).val.app
            (op U.1) a) e₂.symm))

/-- The map from the tensor product of a complex of homomorphisms commutes with shifts. -/
instance commShift_tensorDual : NatTrans.CommShift (b.tensorDual hcomm hcomm') ℤ :=
  commShift_dualAdjunct T.sheafTensorHomAdjunction (b.tensorDualCurry hcomm hcomm')
    (b.tensorDualCurry_comp_d hcomm hcomm') (fun _ _ => b.tensorDualCurry_naturality hcomm hcomm')
    (shiftValue J hcomm)
    (fun n => functor_commShiftIso_hom_app hcomm J n (-n) (add_neg_cancel n))
    (shiftValue I hcomm')
    (fun n => functor_commShiftIso_hom_app hcomm' I n (-n) (add_neg_cancel n))
    fun n K i => b.tensorDualCurry_shift K hcomm hcomm' n i

end TensorPairing

end ClassicalLanglands.RelativeBimodule

end
