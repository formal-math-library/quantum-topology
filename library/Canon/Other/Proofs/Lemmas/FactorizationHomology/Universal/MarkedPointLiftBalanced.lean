import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.MarkedPointLift
import Canon.Other.Proofs.FactorizationHomology.MomentMap

/-!
# The balancing of a cocone at a marked point

The balancing of the bifunctor of a cocone at a marked point is natural, is compatible with tensor
products and the unit and takes the loops of the action to those of the module, as one sees on the
values.

## Main definitions

* `Canon.MarkedPointCocone.liftBalanced`: the cocone as a loop balanced bifunctor.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction actionLeft actionRight

noncomputable section

namespace Canon

universe w v u u' uD uS uE vE

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] MarkedInterval.BoundaryAction.monoidal

variable {D E : PresentableLinearCategory.{w, v, uD} k}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {M : Type u'} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [BraidedModuleCategory A M]

namespace MarkedPointCocone

variable (τ : MarkedPointCocone k A E M d) (hσ : σ.IsUniversal)
  (B : d.punctureInterval.BoundaryAction σ)

/-- The balancing is natural in the values. -/
@[reassoc]
theorem liftShift_natural_left {P P' : D.carrier} (g : P ⟶ P') (a : A) (m : M) :
    ((τ.liftBifunctor hσ).map g).app (a ⊙ₗ m) ≫ (τ.liftShift hσ B P' a m).hom =
      (τ.liftShift hσ B P a m).hom ≫ ((τ.liftBifunctor hσ).map ((B.act.obj a).map g)).app m :=
  haveI := hσ E
  ((ObjectProperty.ι _).map
    ((σ.postcompTransformations E).preimageIso (τ.liftShiftCoconeIso hσ B a m)).hom).naturality g

/-- The balancing at one object, as a transformation. -/
def liftShiftHom (a : A) (m : M) :
    ((τ.liftObjects hσ).obj (a ⊙ₗ m)).1 ⟶ B.act.obj a ⋙ ((τ.liftObjects hσ).obj m).1 where
  app P := (τ.liftShift hσ B P a m).hom
  naturality _ _ g := τ.liftShift_natural_left hσ B g a m

/-- A transformation of the values commutes with two balancings when it does after them. -/
private theorem eq_of_squares {C : Type u'} [Category.{v} C] {U U' V V' W W' T T' R R' : C}
    {b : U ⟶ V} {b' : U' ⟶ V'} {K : U ⟶ U'} {N : V ⟶ V'} {c : V ⟶ W} {c' : V' ⟶ W'}
    [Mono c'] {S : W ⟶ W'} {ι : U ⟶ T} {ι' : U' ⟶ T'} {K' : T ⟶ T'} {g : T ⟶ R} {g' : T' ⟶ R'}
    {S' : R ⟶ R'} {j : W ⟶ R} {j' : W' ⟶ R'} [Mono j'] (hb : b ≫ c ≫ j = ι ≫ g)
    (hb' : b' ≫ c' ≫ j' = ι' ≫ g') (hK : K ≫ ι' = ι ≫ K') (hg : K' ≫ g' = g ≫ S')
    (hN : N ≫ c' = c ≫ S) (hS : S ≫ j' = j ≫ S') : K ≫ b' = b ≫ N := by
  rw [← cancel_mono c', ← cancel_mono j', Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, hb', reassoc_of% hK, hg, reassoc_of% hN, hS, reassoc_of% hb]

variable {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
  (X : Fin r → A)

/-- The balancing is natural in the acting object. -/
@[reassoc]
theorem liftShift_natural_middle (P : D.carrier) {a a' : A} (h : a ⟶ a') (m : M) :
    ((τ.liftBifunctor hσ).obj P).map (h ⊵ₗ m) ≫ (τ.liftShift hσ B P a' m).hom =
      (τ.liftShift hσ B P a m).hom ≫
        ((τ.liftBifunctor hσ).map ((B.act.map h).app P)).app m := by
  refine congr_app (DiscCocone.natTrans_ext_values hσ ((τ.liftObjects hσ).obj (a ⊙ₗ m)).2
    (τ.act_lift hσ B a' m)
    (η := ((τ.liftObjects hσ).map (h ⊵ₗ m)).hom ≫ τ.liftShiftHom hσ B a' m)
    (θ := τ.liftShiftHom hσ B a m ≫
      Functor.whiskerRight (B.act.map h) ((τ.liftObjects hσ).obj m).1) fun r e X ↦ ?_) P
  have h₁ : (B.act.map h).app (σ.value.obj e X) ≫ (B.insertion.comparisonAt e a' X).hom =
      (B.insertion.comparisonAt e a X).hom ≫ ((σ.value (r + 1)).obj
        ⟨d.punctureInterval.join r e⟩).map (((DiscTuple.prepend A r).map h).app X) :=
    congrArg (fun t ↦ (t.app ⟨e⟩).app X) ((B.insertion.comparison r).hom.naturality h)
  have h₂ : (τ.toDiscCocone.value.obj e X).map (h ⊵ₗ m) ≫
      (τ.insertion.comparisonAt e a' X).hom.app m =
      (τ.insertion.comparisonAt e a X).hom.app m ≫ (((τ.toDiscCocone.value (r + 1)).obj
        ⟨d.punctureInterval.join r e⟩).map (((DiscTuple.prepend A r).map h).app X)).app m :=
    congr_app (congrArg (fun t ↦ (t.app ⟨e⟩).app X)
      ((τ.insertion.comparison r).hom.naturality h)) m
  change ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).map (h ⊵ₗ m) ≫
      (τ.liftShift hσ B (σ.value.obj e X) a' m).hom =
    (τ.liftShift hσ B (σ.value.obj e X) a m).hom ≫
      ((τ.liftBifunctor hσ).map ((B.act.map h).app (σ.value.obj e X))).app m
  exact eq_of_squares (τ.liftShift_value hσ e B a X m) (τ.liftShift_value hσ e B a' X m)
    (τ.liftValueIso_natural hσ e X (h ⊵ₗ m)) h₂
    ((NatTrans.comp_app _ _ m).symm.trans ((congrArg (fun t ↦ NatTrans.app t m)
      (((τ.liftBifunctor hσ).map_comp _ _).symm.trans ((congrArg
        (fun t ↦ (τ.liftBifunctor hσ).map t)
        h₁).trans ((τ.liftBifunctor hσ).map_comp _ _)))).trans (NatTrans.comp_app _ _ m)))
    (τ.liftValueIso_value hσ (d.punctureInterval.join r e) (((DiscTuple.prepend A r).map h).app X)
      m)

/-- The balancing is natural in the objects at the point. -/
@[reassoc]
theorem liftShift_natural_right (P : D.carrier) (a : A) {m m' : M} (f : m ⟶ m') :
    ((τ.liftBifunctor hσ).obj P).map (a ⊴ₗ f) ≫ (τ.liftShift hσ B P a m').hom =
      (τ.liftShift hσ B P a m).hom ≫
        ((τ.liftBifunctor hσ).obj ((B.act.obj a).obj P)).map f := by
  refine congr_app (DiscCocone.natTrans_ext_values hσ ((τ.liftObjects hσ).obj (a ⊙ₗ m)).2
    (τ.act_lift hσ B a m')
    (η := ((τ.liftObjects hσ).map (a ⊴ₗ f)).hom ≫ τ.liftShiftHom hσ B a m')
    (θ := τ.liftShiftHom hσ B a m ≫
      Functor.whiskerLeft (B.act.obj a) ((τ.liftObjects hσ).map f).hom) fun r e X ↦ ?_) P
  change ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).map (a ⊴ₗ f) ≫
      (τ.liftShift hσ B (σ.value.obj e X) a m').hom =
    (τ.liftShift hσ B (σ.value.obj e X) a m).hom ≫
      ((τ.liftBifunctor hσ).obj ((B.act.obj a).obj (σ.value.obj e X))).map f
  exact eq_of_squares (τ.liftShift_value hσ e B a X m) (τ.liftShift_value hσ e B a X m')
    (τ.liftValueIso_natural hσ e X (a ⊴ₗ f)) ((τ.insertion.comparisonAt e a X).hom.naturality f)
    (((τ.liftBifunctor hσ).map (B.insertion.comparisonAt e a X).hom).naturality f)
    (τ.liftValueIso_natural hσ (d.punctureInterval.join r e) (Fin.cons a X) f)

omit [BalancedBraided A] [Preadditive A] in
/-- A commuting square of isomorphisms, inverted. -/
private theorem inv_square {C : Type u'} [Category.{v} C] {U V U' V' : C} {i : U ≅ V}
    {i' : U' ≅ V'} {p : U ⟶ U'} {q : V ⟶ V'} (h : i.hom ≫ q = p ≫ i'.hom) :
    i.inv ≫ p = q ≫ i'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

/-- Commuting squares side by side, under functors. -/
private theorem comm_trans {C : Type u'} [Category.{v} C] {U V W U' V' W' : C} {i : U ⟶ V}
    {j : V ⟶ W} {i' : U' ⟶ V'} {j' : V' ⟶ W'} {p : U ⟶ U'} {q : V ⟶ V'} {r : W ⟶ W'}
    (h : i ≫ q = p ≫ i') (h' : j ≫ r = q ≫ j') : (i ≫ j) ≫ r = p ≫ i' ≫ j' := by
  rw [Category.assoc, h', reassoc_of% h]

/-- What follows the two comparisons when two discs act in turn. -/
def slideRest {E' : Type uE} [Category.{vE} E'] [Preadditive E'] [Linear k E']
    (υ : DiscCocone k A E'
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)) (a b : A) :
    υ.value.obj (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))
        (Fin.cons b (Fin.cons a X)) ≅
      υ.value.obj (d.punctureInterval.join r e) (Fin.cons (a ⊗ b) X) :=
  (DiscValue.relabelAt (υ.relabel (swapFirst r)) _ (Fin.cons b (Fin.cons a X))).symm ≪≫
    υ.value.cast rfl (DiscTuple.cons_swapFirst a b X).symm ≪≫
    (υ.value.transport (d.punctureInterval.motionAt e) _).symm ≪≫
    DiscValue.fuseAt υ.fuse _ (Fin.cons a (Fin.cons b X))

/-- The last comparison of a chain, cancelled. -/
private theorem chain_cancel {E' : Type uE} [Category.{vE} E'] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : E'}
    (p : X₀ ≅ X₁) (q : X₁ ≅ X₂) (r₁ : X₂ ≅ X₃) (r₂ : X₃ ≅ X₄) (r₃ : X₄ ≅ X₅) (r₄ : X₅ ≅ X₆)
    (c : X₇ ≅ X₆) :
    (p ≪≫ q ≪≫ r₁ ≪≫ r₂ ≪≫ r₃ ≪≫ r₄ ≪≫ c.symm) ≪≫ c = p ≪≫ q ≪≫ r₁ ≪≫ r₂ ≪≫ r₃ ≪≫ r₄ :=
  Iso.ext (by simp)

/-- What follows the comparisons, after a functor. -/
theorem slideRest_postcomp {E₁ : Type uE} [Category.{vE} E₁] [Preadditive E₁] [Linear k E₁]
    {E₂ : Type u'} [Category.{v} E₂] [Preadditive E₂] [Linear k E₂] (Φ : E₁ ⥤ E₂) [Φ.Additive]
    [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]
    (υ : DiscCocone k A E₁
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)) (a b : A) :
    slideRest e X (υ.postcomp Φ) a b = Φ.mapIso (slideRest e X υ a b) :=
  DiscCocone.trans_eq_mapIso Φ rfl (DiscCocone.trans_eq_mapIso Φ
    (DiscCocone.postcompValue_cast Φ _ _ _) (DiscCocone.trans_eq_mapIso Φ rfl rfl))

/-- Maps of values at a composite of chains agree after two cancellations. -/
private theorem eq_of_chain {C : Type u'} [Category.{v} C]
    {U V W V' Z Q Z₃ U₃ T R₁ R₂ R₃ T₃ : C}
    {b₁ : U ⟶ V} {b₂ : V ⟶ W} {μ' : W ⟶ Q} {K : U ⟶ U₃} {b₃ : U₃ ⟶ Q} {C₁ : V ⟶ V'}
    {N : W ⟶ Z} {b₂' : V' ⟶ Z} {Z₂ : C} {C₂ : Z ⟶ Z₂} {C₃ : Q ⟶ Z₃} [Mono C₃] {Rσ : Z₂ ⟶ Z₃}
    {ι₁ : U ⟶ T} {ι₃ : U₃ ⟶ T₃} {K' : T ⟶ T₃} {g₁ : T ⟶ R₁} {j₁ : V' ⟶ R₁} {g₂ : R₁ ⟶ R₂}
    {j₂ : Z₂ ⟶ R₂} {j₃ : Z₃ ⟶ R₃} [Mono j₃] {g₃ : T₃ ⟶ R₃} {Rτ : R₂ ⟶ R₃}
    (hb₁ : b₁ ≫ C₁ ≫ j₁ = ι₁ ≫ g₁) (hn : C₁ ≫ b₂' = b₂ ≫ N)
    (hb₂ : b₂' ≫ C₂ ≫ j₂ = j₁ ≫ g₂) (hR : Rσ ≫ j₃ = j₂ ≫ Rτ)
    (hμ : μ' ≫ C₃ = N ≫ C₂ ≫ Rσ) (hK : K ≫ ι₃ = ι₁ ≫ K') (hb₃ : b₃ ≫ C₃ ≫ j₃ = ι₃ ≫ g₃)
    (hassoc : K' ≫ g₃ = g₁ ≫ g₂ ≫ Rτ) : b₁ ≫ b₂ ≫ μ' = K ≫ b₃ := by
  rw [← cancel_mono C₃, ← cancel_mono j₃]
  simp only [Category.assoc]
  rw [reassoc_of% hμ, hR, ← reassoc_of% hn, reassoc_of% hb₂, reassoc_of% hb₁, hb₃,
    reassoc_of% hK, hassoc]

theorem liftShift_tensor_value (a b : A) (m : M) :
    (τ.liftShift hσ B (σ.value.obj e X) a (b ⊙ₗ m)).hom ≫
        (τ.liftShift hσ B ((B.act.obj a).obj (σ.value.obj e X)) b m).hom ≫
        ((τ.liftBifunctor hσ).map
          ((Functor.LaxMonoidal.μ B.act a b).app (σ.value.obj e X))).app m =
      ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).map (αₗ a b m).inv ≫
        (τ.liftShift hσ B (σ.value.obj e X) (a ⊗ b) m).hom := by
  let f := (τ.liftObjectsIso hσ).hom.app m
  have hR : ((τ.liftBifunctor hσ).map (slideRest e X σ a b).hom).app m ≫
        (τ.liftValueIso hσ (d.punctureInterval.join r e) (Fin.cons (a ⊗ b) X) m).hom =
      (τ.liftValueIso hσ _ (Fin.cons b (Fin.cons a X)) m).hom ≫
        (slideRest e X τ.toDiscCocone a b).hom.app m := by
    obtain ⟨_, _, _⟩ := ((τ.liftObjects hσ).obj m).2
    have hs : (slideRest e X (σ.postcomp ((τ.liftObjects hσ).obj m).1) a b).hom ≫
          ((f.app (r + 1)).app ⟨d.punctureInterval.join r e⟩).app (Fin.cons (a ⊗ b) X) =
        ((f.app (r + 2)).app ⟨_⟩).app (Fin.cons b (Fin.cons a X)) ≫
          (slideRest e X (τ.toDiscCocone.postcomp ((evaluation M E.carrier).obj m)) a b).hom :=
      comm_trans (inv_square (f.relabelAt_comm (swapFirst r) _ _).symm) (comm_trans
        (f.cast_comm rfl _).symm (comm_trans
        (inv_square (f.transport_comm (d.punctureInterval.motionAt e) _).symm)
        (f.fuseAt_comm _ _).symm))
    exact (congrArg (· ≫ _) (congrArg Iso.hom
      (slideRest_postcomp e X ((τ.liftObjects hσ).obj m).1 σ a b)).symm).trans
      (hs.trans (congrArg (_ ≫ ·) (congrArg Iso.hom
        (slideRest_postcomp e X ((evaluation M E.carrier).obj m) τ.toDiscCocone a b))))
  refine eq_of_chain (τ.liftShift_value hσ e B a X (b ⊙ₗ m))
    (τ.liftShift_natural_left hσ B (B.insertion.comparisonAt e a X).hom b m)
    (τ.liftShift_value hσ _ B b (Fin.cons a X) m) hR ?_
    (τ.liftValueIso_natural hσ e X (αₗ a b m).inv)
    (τ.liftShift_value hσ e B (a ⊗ b) X m) ?_
  · have h : (Functor.LaxMonoidal.μ B.act a b).app (σ.value.obj e X) ≫
        (B.insertion.comparisonAt e (a ⊗ b) X).hom =
      (B.act.obj b).map (B.insertion.comparisonAt e a X).hom ≫
        (B.insertion.comparisonAt _ b (Fin.cons a X)).hom ≫ (slideRest e X σ a b).hom := by
      rw [B.μ_value e a b X]
      exact congrArg Iso.hom (chain_cancel _ _ _ _ _ _ (B.insertion.comparisonAt e (a ⊗ b) X))
    exact ((NatTrans.comp_app _ _ m).symm.trans ((congrArg (fun t ↦ NatTrans.app t m)
      (((τ.liftBifunctor hσ).map_comp _ _).symm.trans ((congrArg
        (fun t ↦ (τ.liftBifunctor hσ).map t)
        h).trans (((τ.liftBifunctor hσ).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((τ.liftBifunctor hσ).map_comp _ _)))))).trans
        ((NatTrans.comp_app _ _ m).trans (congrArg (_ ≫ ·) (NatTrans.comp_app _ _ m)))))
  · refine (congrArg (· ≫ _) (τ.insertion_assoc e a b X m).symm).trans ?_
    have h : (τ.insertion.assocIso e a b X).hom ≫ (τ.insertion.comparisonAt e (a ⊗ b) X).hom =
        ((precompAction A E.carrier M).obj b).map (τ.insertion.comparisonAt e a X).hom ≫
          (τ.insertion.comparisonAt _ b (Fin.cons a X)).hom ≫
            (slideRest e X τ.toDiscCocone a b).hom :=
      congrArg Iso.hom (chain_cancel _ _ _ _ _ _ (τ.insertion.comparisonAt e (a ⊗ b) X))
    exact congr_app h m

/-- The balancing takes loops to loops at values. -/
theorem liftShift_loop_value {L : LoopedAction B.act}
    (hloop : ∀ {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (a : A) (X : Fin r → A),
      (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom)
    (a : A) (m : M) :
    ((τ.liftBifunctor hσ).obj (σ.value.obj e X)).map (BraidedModuleCategory.loop a m).hom ≫
        (τ.liftShift hσ B (σ.value.obj e X) a m).hom =
      (τ.liftShift hσ B (σ.value.obj e X) a m).hom ≫
        ((τ.liftBifunctor hσ).map ((L.loop a).hom.app (σ.value.obj e X))).app m := by
  let t := σ.value.transport (d.punctureLoop e) (Fin.cons a X)
  let t' := τ.toDiscCocone.value.transport (d.punctureLoop e) (Fin.cons a X)
  refine eq_of_squares (τ.liftShift_value hσ e B a X m) (τ.liftShift_value hσ e B a X m)
    (τ.liftValueIso_natural hσ e X _) (S := ((τ.liftBifunctor hσ).map t.hom).app m)
    (S' := t'.hom.app m) ?_ ?_
    (((τ.liftObjectsIso hσ).hom.app m).transport_comm (d.punctureLoop e) (Fin.cons a X)).symm
  · have h : (τ.insertion.loopIso e a X).hom ≫ (τ.insertion.comparisonAt e a X).hom =
        (τ.insertion.comparisonAt e a X).hom ≫ t'.hom := by
      simp [MarkedInterval.JoinCoconeIso.loopIso, t']
    exact (congrArg (· ≫ _) (τ.loop_eq e a X m).symm).trans (congr_app h m)
  · have h : (L.loop a).hom.app (σ.value.obj e X) ≫ (B.insertion.comparisonAt e a X).hom =
        (B.insertion.comparisonAt e a X).hom ≫ t.hom := by
      rw [hloop e a X]
      simp [MarkedInterval.JoinCoconeIso.loopIso, t]
    exact (NatTrans.comp_app _ _ m).symm.trans ((congrArg (fun t ↦ NatTrans.app t m)
      (((τ.liftBifunctor hσ).map_comp _ _).symm.trans ((congrArg
        (fun t ↦ (τ.liftBifunctor hσ).map t)
        h).trans ((τ.liftBifunctor hσ).map_comp _ _)))).trans (NatTrans.comp_app _ _ m))

/-- What follows the comparison when the unit acts beside no discs. -/
def forgetRest {E' : Type uE} [Category.{vE} E'] [Preadditive E'] [Linear k E']
    (υ : DiscCocone k A E'
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)) :
    υ.value.obj (d.punctureInterval.join 0 (DiscEmbeddings.empty _))
        (Fin.cons (𝟙_ A) Fin.elim0) ≅
      υ.value.obj (DiscEmbeddings.empty _) Fin.elim0 :=
  υ.value.cast (d.punctureInterval.join_zero_discs _) rfl ≪≫
    (DiscValue.unitAt υ.unit d.punctureInterval.disc Fin.elim0).symm ≪≫
    υ.value.cast (DiscEmbeddings.ext fun i => i.elim0) rfl

/-- What follows the comparison, after a functor. -/
theorem forgetRest_postcomp {E₁ : Type uE} [Category.{vE} E₁] [Preadditive E₁] [Linear k E₁]
    {E₂ : Type u'} [Category.{v} E₂] [Preadditive E₂] [Linear k E₂] (Φ : E₁ ⥤ E₂) [Φ.Additive]
    [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]
    (υ : DiscCocone k A E₁
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)) :
    forgetRest (υ.postcomp Φ) = Φ.mapIso (forgetRest υ) :=
  DiscCocone.trans_eq_mapIso Φ (DiscCocone.postcompValue_cast Φ _ _ _)
    (DiscCocone.trans_eq_mapIso Φ rfl (DiscCocone.postcompValue_cast Φ _ _ _))

/-- Squares of values with a unit. -/
private theorem eq_of_unit {C : Type u'} [Category.{v} C] {U V W Q T₁ T T' R : C}
    {b : U ⟶ V} {η' : V ⟶ Q} {C₁ : V ⟶ W} {j : W ⟶ R} {j₀ : Q ⟶ T'} [Mono j₀] {ι : U ⟶ T}
    {g : T ⟶ R} {R₁ : W ⟶ Q} {R₁' : R ⟶ T'} {K : U ⟶ T₁} {ι' : T₁ ⟶ T'} {K' : T ⟶ T'}
    (hb : b ≫ C₁ ≫ j = ι ≫ g) (hη : η' = C₁ ≫ R₁) (hR : R₁ ≫ j₀ = j ≫ R₁')
    (hg : g ≫ R₁' = K') (hK : K ≫ ι' = ι ≫ K') {K₀ : U ⟶ Q} (hK₀ : K₀ ≫ j₀ = K ≫ ι') :
    b ≫ η' = K₀ := by
  rw [← cancel_mono j₀, hK₀, hK, hη, ← hg]
  simp only [Category.assoc]
  rw [hR, reassoc_of% hb]

/-- The unit is balanced as the unit of the action. -/
theorem liftShift_unit (m : M) :
    (τ.liftShift hσ B σ.distinguished (𝟙_ A) m).hom ≫
        ((τ.liftBifunctor hσ).map
          ((Functor.OplaxMonoidal.η B.act).app σ.distinguished)).app m =
      ((τ.liftBifunctor hσ).obj σ.distinguished).map (λₗ[A] m).hom := by
  obtain ⟨_, _, _⟩ := ((τ.liftObjects hσ).obj m).2
  let f := (τ.liftObjectsIso hσ).hom.app m
  let e₀ := DiscEmbeddings.empty
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
  have h₀ : d.punctureInterval.join 0 e₀ = d.punctureInterval.disc :=
    d.punctureInterval.join_zero_discs e₀
  have h₁ : (DiscConfiguration.drop 0).precomp d.punctureInterval.disc = e₀ :=
    DiscEmbeddings.ext fun i => i.elim0
  have hη : (Functor.OplaxMonoidal.η B.act).app σ.distinguished =
      B.insertion.unitIso.hom := by
    rw [← cancel_mono B.insertion.unitIso.inv, Iso.hom_inv_id, ← B.ε_distinguished]
    exact η_ε_app ..
  let R₁ := forgetRest σ
  let R₁' := forgetRest τ.toDiscCocone
  have hu : B.insertion.unitIso.hom =
      (B.insertion.comparisonAt e₀ (𝟙_ A) Fin.elim0).hom ≫ R₁.hom :=
    congrArg Iso.hom (Iso.trans_assoc (B.insertion.comparisonAt e₀ (𝟙_ A) Fin.elim0) _ _)
  have hu' : τ.insertion.unitIso.hom =
      (τ.insertion.comparisonAt e₀ (𝟙_ A) Fin.elim0).hom ≫ R₁'.hom :=
    congrArg Iso.hom (Iso.trans_assoc (τ.insertion.comparisonAt e₀ (𝟙_ A) Fin.elim0) _ _)
  refine eq_of_unit (τ.liftShift_value hσ e₀ B (𝟙_ A) Fin.elim0 m)
    (R₁ := ((τ.liftBifunctor hσ).map R₁.hom).app m) ?_
    (R₁' := R₁'.hom.app m) (j₀ := (τ.liftValueIso hσ e₀ Fin.elim0 m).hom) ?_
    ((congr_app hu' m).symm.trans (τ.insertion_unit m))
    (τ.liftValueIso_natural hσ e₀ Fin.elim0 (λₗ[A] m).hom) rfl
  · exact (congrArg (fun t ↦ ((τ.liftBifunctor hσ).map t).app m) (hη.trans hu)).trans
      ((congrArg (fun t ↦ NatTrans.app t m) ((τ.liftBifunctor hσ).map_comp _ _)).trans
        (NatTrans.comp_app _ _ m))
  · have hs : (((σ.postcomp ((τ.liftObjects hσ).obj m).1).value.cast h₀ rfl).hom ≫
          (DiscValue.unitAt (σ.postcomp ((τ.liftObjects hσ).obj m).1).unit
            d.punctureInterval.disc Fin.elim0).inv ≫
          ((σ.postcomp ((τ.liftObjects hσ).obj m).1).value.cast h₁ rfl).hom) ≫
          ((f.app 0).app ⟨e₀⟩).app Fin.elim0 =
        ((f.app 1).app ⟨d.punctureInterval.join 0 e₀⟩).app (Fin.cons (𝟙_ A) Fin.elim0) ≫
          ((τ.toDiscCocone.postcomp ((evaluation M E.carrier).obj m)).value.cast h₀ rfl).hom ≫
          (DiscValue.unitAt (τ.toDiscCocone.postcomp ((evaluation M E.carrier).obj m)).unit
            d.punctureInterval.disc Fin.elim0).inv ≫
          ((τ.toDiscCocone.postcomp ((evaluation M E.carrier).obj m)).value.cast h₁ rfl).hom :=
      comm_trans (f.cast_comm h₀ rfl).symm
        (comm_trans (inv_square (f.unitAt_comm _ _).symm) (f.cast_comm h₁ rfl).symm)
    refine (congrArg (· ≫ _) (congrArg Iso.hom
      (forgetRest_postcomp ((τ.liftObjects hσ).obj m).1 σ)).symm).trans ?_
    exact hs.trans (congrArg (_ ≫ ·) (congrArg Iso.hom
      (forgetRest_postcomp ((evaluation M E.carrier).obj m) τ.toDiscCocone)))

/-- The balancing takes the loops of the action to those of the module. -/
theorem liftShift_loop {L : LoopedAction B.act}
    (hloop : ∀ {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (a : A) (X : Fin r → A),
      (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom)
    (P : D.carrier) (a : A) (m : M) :
    ((τ.liftBifunctor hσ).obj P).map (BraidedModuleCategory.loop a m).hom ≫
        (τ.liftShift hσ B P a m).hom =
      (τ.liftShift hσ B P a m).hom ≫
        ((τ.liftBifunctor hσ).map ((L.loop a).hom.app P)).app m :=
  congr_app (DiscCocone.natTrans_ext_values hσ ((τ.liftObjects hσ).obj (a ⊙ₗ m)).2
    (τ.act_lift hσ B a m)
    (η := ((τ.liftObjects hσ).map (BraidedModuleCategory.loop a m).hom).hom ≫
      τ.liftShiftHom hσ B a m)
    (θ := τ.liftShiftHom hσ B a m ≫
      Functor.whiskerRight (L.loop a).hom ((τ.liftObjects hσ).obj m).1)
    fun _ e X ↦ τ.liftShift_loop_value hσ B e X hloop a m) P

/-- A cocone at a marked point as a loop balanced bifunctor. -/
def liftBalanced {L : LoopedAction B.act}
    (hloop : ∀ {r : ℕ}
      (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
      (a : A) (X : Fin r → A),
      (L.loop a).hom.app (σ.value.obj e X) = (B.insertion.loopIso e a X).hom) :
    LoopBalanced M σ.distinguished L E.carrier where
  functor := τ.liftBifunctor hσ
  shift := τ.liftShift hσ B
  shift_natural_left := τ.liftShift_natural_left hσ B
  shift_natural_middle := fun P {_ _} h m ↦ τ.liftShift_natural_middle hσ B P h m
  shift_natural_right := fun P a {_ _} f ↦ τ.liftShift_natural_right hσ B P a f
  shift_tensor := τ.liftShift_tensor_value hσ B _ Fin.elim0
  shift_unit := τ.liftShift_unit hσ B
  shift_loop := τ.liftShift_loop hσ B hloop

end MarkedPointCocone

end Canon

end
