import Canon.Other.Proofs.Lemmas.FactorizationHomology.EndomorphismAlgebra
import Canon.Other.Proofs.Lemmas.FactorizationHomology.TensorBoundaryAction

/-!
# Comparisons at the marked interval after a functor

A comparison of an action on a cocone gives one on the cocone followed by a functor that commutes
with the actions. For modules, the functor that tensors with a fixed module `V` on the right gives
a cocone with distinguished object `V` on which modules act by tensoring.

## Main definitions

* `Canon.MarkedInterval.JoinCoconeIso.postcomp`: the comparison after a functor;
* `Canon.TrivialCoefficients.rightAction`: modules acting on the cocone tensored with `V`.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE vE' uE' uS

namespace MarkedInterval.JoinCoconeIso

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{vE} E] [Preadditive E] [Linear k E] {E' : Type uE'} [Category.{vE'} E']
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {I : MarkedInterval o} {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E} {act' : A ⥤ E' ⥤ E'}
  (Φ : E ⥤ E')
  (θ : act' ⋙ (Functor.whiskeringLeft E E' E').obj Φ ≅
    act ⋙ (Functor.whiskeringRight E E E').obj Φ)
  (T : JoinCoconeIso I σ act)

/-- The isomorphism at one family of discs. -/
def postcompAt (r : ℕ) (a : A) (e : FundamentalGroupoid (DiscEmbeddings o r)) (X : Fin r → A) :
    (act'.obj a).obj (Φ.obj (((σ.value r).obj e).obj X)) ≅
      Φ.obj (((σ.value (r + 1)).obj ((FundamentalGroupoid.map (I.join r)).obj e)).obj
        (((DiscTuple.prepend A r).obj a).obj X)) :=
  (θ.app a).app _ ≪≫ Φ.mapIso ((((T.comparison r).app a).app e).app X)

/-- Naturality in the entries of the tuple. -/
theorem postcompAt_tuple (r : ℕ) (a : A) (e : FundamentalGroupoid (DiscEmbeddings o r))
    {X Y : Fin r → A} (f : X ⟶ Y) :
    (act'.obj a).map (Φ.map (((σ.value r).obj e).map f)) ≫ (T.postcompAt Φ θ r a e Y).hom =
      (T.postcompAt Φ θ r a e X).hom ≫ Φ.map (((σ.value (r + 1)).obj
        ((FundamentalGroupoid.map (I.join r)).obj e)).map
            (((DiscTuple.prepend A r).obj a).map f)) :=
    by
  have hT := (((T.comparison r).app a).app e).hom.naturality f
  dsimp at hT
  have hθ := (θ.app a).hom.naturality (((σ.value r).obj e).map f)
  dsimp at hθ
  simp only [postcompAt, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Φ.map_comp]
  dsimp
  rw [reassoc_of% hθ, ← Φ.map_comp]
  exact congrArg (fun g => _ ≫ Φ.map g) hT

/-- Naturality in isotopies. -/
theorem postcompAt_isotopy (r : ℕ) (a : A) {e e' : FundamentalGroupoid (DiscEmbeddings o r)}
    (p : e ⟶ e') (X : Fin r → A) :
    (act'.obj a).map (Φ.map (((σ.value r).map p).app X)) ≫ (T.postcompAt Φ θ r a e' X).hom =
      (T.postcompAt Φ θ r a e X).hom ≫ Φ.map (((σ.value (r + 1)).map
        ((FundamentalGroupoid.map (I.join r)).map p)).app
            (((DiscTuple.prepend A r).obj a).obj X)) :=
    by
  have hT := congrArg (fun t => t.app X) (((T.comparison r).app a).hom.naturality p)
  dsimp at hT
  have hθ := (θ.app a).hom.naturality (((σ.value r).map p).app X)
  dsimp at hθ
  simp only [postcompAt, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Φ.map_comp]
  dsimp
  rw [reassoc_of% hθ, ← Φ.map_comp]
  exact congrArg (fun g => _ ≫ Φ.map g) hT

/-- Naturality in the acting object. -/
theorem postcompAt_object (r : ℕ) {a b : A} (f : a ⟶ b)
    (e : FundamentalGroupoid (DiscEmbeddings o r)) (X : Fin r → A) :
    (act'.map f).app (Φ.obj (((σ.value r).obj e).obj X)) ≫ (T.postcompAt Φ θ r b e X).hom =
      (T.postcompAt Φ θ r a e X).hom ≫ Φ.map (((σ.value (r + 1)).obj
        ((FundamentalGroupoid.map (I.join r)).obj e)).map
            (((DiscTuple.prepend A r).map f).app X)) :=
    by
  have hT := congrArg (fun t => (t.app e).app X) ((T.comparison r).hom.naturality f)
  dsimp at hT
  have hθ := congrArg (fun t => t.app (((σ.value r).obj e).obj X)) (θ.hom.naturality f)
  dsimp at hθ
  simp only [postcompAt, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Φ.map_comp]
  dsimp
  rw [reassoc_of% hθ, ← Φ.map_comp]
  exact congrArg (fun g => _ ≫ Φ.map g) hT

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Preadditive E] in
/-- An isomorphism under the functor before a comparison. -/
theorem mapIso_postcomp {a : A} {W W' : E} {Z : E} (f : W ≅ W') (c : (act.obj a).obj W' ≅ Z)
    {f' : Φ.obj W ≅ Φ.obj W'} (h : f' = Φ.mapIso f) :
    (act'.obj a).mapIso f' ≪≫ (θ.app a).app W' ≪≫ Φ.mapIso c =
      (θ.app a).app W ≪≫ Φ.mapIso ((act.obj a).mapIso f ≪≫ c) := by
  subst h
  refine Iso.ext ?_
  have hθ := (θ.app a).hom.naturality f.hom
  dsimp at hθ
  simp [reassoc_of% hθ]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Preadditive E] in
/-- A comparison before isomorphisms under the functor. -/
theorem trans_postcomp {a : A} {W : E} {Y Z : E} (c : (act.obj a).obj W ≅ Y) (g : Y ≅ Z)
    {g' : Φ.obj Y ≅ Φ.obj Z} (h : g' = Φ.mapIso g) :
    ((θ.app a).app W ≪≫ Φ.mapIso c) ≪≫ g' = (θ.app a).app W ≪≫ Φ.mapIso (c ≪≫ g) := by
  rw [h, Iso.trans_assoc, Functor.mapIso_trans]

variable [Preadditive E'] [Linear k E'] [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{v, v} Φ]

/-- A comparison on the cocone followed by a functor commuting with the actions. -/
def postcomp : JoinCoconeIso I (σ.postcomp Φ) act' where
  comparison r := NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun e => NatIso.ofComponents (fun X => T.postcompAt Φ θ r a e X)
        fun f => T.postcompAt_tuple Φ θ r a e f)
      fun p => by ext X; exact T.postcompAt_isotopy Φ θ r a p X)
    fun f => by ext e X; exact T.postcompAt_object Φ θ r f e X
  comparison_relabel τ e a X := by
    refine (mapIso_postcomp Φ θ _ _ ?_).trans ((congrArg (fun g => (θ.app a).app _ ≪≫ Φ.mapIso g)
      (T.comparison_relabel τ e a X)).trans (trans_postcomp Φ θ _ _ ?_).symm)
    · rfl
    · repeat' first
        | refine DiscCocone.trans_eq_mapIso Φ ?_ ?_
        | exact DiscCocone.postcompValue_cast _ _ _ _
        | rfl
  comparison_fuse e a b c Y := by
    refine (mapIso_postcomp Φ θ _ _ ?_).trans ((congrArg (fun g => (θ.app a).app _ ≪≫ Φ.mapIso g)
      (T.comparison_fuse e a b c Y)).trans (trans_postcomp Φ θ _ _ ?_).symm)
    · rfl
    · repeat' first
        | refine DiscCocone.trans_eq_mapIso Φ ?_ ?_
        | exact DiscCocone.postcompValue_cast _ _ _ _
        | rfl
  comparison_unit e a X := by
    refine (mapIso_postcomp Φ θ _ _ ?_).trans ((congrArg (fun g => (θ.app a).app _ ≪≫ Φ.mapIso g)
      (T.comparison_unit e a X)).trans (trans_postcomp Φ θ _ _ ?_).symm)
    · rfl
    · repeat' first
        | refine DiscCocone.trans_eq_mapIso Φ ?_ ?_
        | exact DiscCocone.postcompValue_cast _ _ _ _
        | rfl

/-- The marked value after a functor. -/
theorem postcomp_markedValue (a : A) :
    (T.postcomp Φ θ).markedValue a =
      (θ.app a).app σ.distinguished ≪≫ Φ.mapIso (T.markedValue a) :=
  trans_postcomp Φ θ _ _ (DiscCocone.postcompValue_cast Φ _ _ _)

/-- The action of the unit after a functor. -/
theorem postcomp_unitIso :
    (T.postcomp Φ θ).unitIso = (θ.app (𝟙_ A)).app σ.distinguished ≪≫ Φ.mapIso T.unitIso := by
  refine (congrArg (fun g => g ≪≫ _) (postcomp_markedValue Φ θ T _)).trans
    (trans_postcomp Φ θ _ _ ?_)
  exact DiscCocone.trans_eq_mapIso Φ rfl (DiscCocone.postcompValue_cast Φ _ _ _)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Preadditive E] [Preadditive E'] [Linear k E'] [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{v, v} Φ] in
/-- Two comparisons and isomorphisms under the functor in a row. -/
theorem chain_postcomp {a b c : A} {W X₁ Y Y₁ Y₂ Y₃ Z : E} (m : (act.obj a).obj W ≅ X₁)
    (p : (act.obj b).obj X₁ ≅ Y) (r₁ : Y ≅ Y₁) (r₂ : Y₁ ≅ Y₂) (r₃ : Y₂ ≅ Y₃) (r₄ : Y₃ ≅ Z)
    (m' : (act.obj c).obj W ≅ Z) {r₁' : Φ.obj Y ≅ Φ.obj Y₁} {r₂' : Φ.obj Y₁ ≅ Φ.obj Y₂}
    {r₃' : Φ.obj Y₂ ≅ Φ.obj Y₃} {r₄' : Φ.obj Y₃ ≅ Φ.obj Z} (h₁ : r₁' = Φ.mapIso r₁)
    (h₂ : r₂' = Φ.mapIso r₂) (h₃ : r₃' = Φ.mapIso r₃) (h₄ : r₄' = Φ.mapIso r₄) :
    (act'.obj b).mapIso ((θ.app a).app W ≪≫ Φ.mapIso m) ≪≫
        ((θ.app b).app X₁ ≪≫ Φ.mapIso p) ≪≫ r₁' ≪≫ r₂' ≪≫ r₃' ≪≫ r₄' ≪≫
          ((θ.app c).app W ≪≫ Φ.mapIso m').symm =
      (act'.obj b).mapIso ((θ.app a).app W) ≪≫ (θ.app b).app ((act.obj a).obj W) ≪≫
        Φ.mapIso ((act.obj b).mapIso m ≪≫ p ≪≫ r₁ ≪≫ r₂ ≪≫ r₃ ≪≫ r₄ ≪≫ m'.symm) ≪≫
          ((θ.app c).app W).symm := by
  subst h₁ h₂ h₃ h₄
  refine Iso.ext ?_
  have hθ := (θ.app b).hom.naturality m.hom
  dsimp at hθ
  simp [reassoc_of% hθ]

/-- Acting twice beside discs after a functor. -/
theorem postcomp_assocIso {r : ℕ} (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    (T.postcomp Φ θ).assocIso e a b X =
      (act'.obj b).mapIso ((θ.app a).app (σ.value.obj e X)) ≪≫
        (θ.app b).app ((act.obj a).obj (σ.value.obj e X)) ≪≫ Φ.mapIso (T.assocIso e a b X) ≪≫
          ((θ.app (a ⊗ b)).app (σ.value.obj e X)).symm :=
  chain_postcomp Φ θ _ _ _ _ _ _ _ rfl (DiscCocone.postcompValue_cast Φ _ _ _) rfl rfl

end MarkedInterval.JoinCoconeIso

namespace TrivialCoefficients

attribute [local instance] balancing

variable {k : Type u} [CommRing k] (V : ModuleCat.{u} k) {S : Type} [TopologicalSpace S]
  {o : SurfaceOrientation S}

/-- Tensoring on the left commutes with tensoring on the right. -/
def rightCommutes :
    curriedTensor (ModuleCat.{u} k) ⋙
        (Functor.whiskeringLeft _ (ModuleCat.{u} k) (ModuleCat.{u} k)).obj (tensorRight V) ≅
      curriedTensor (ModuleCat.{u} k) ⋙
        (Functor.whiskeringRight _ (ModuleCat.{u} k) (ModuleCat.{u} k)).obj (tensorRight V) :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun W => (α_ a W V).symm)
    fun f => associator_inv_naturality_middle a f V)
    fun f => by ext W : 2; exact associator_inv_naturality_left f W V

/-- Acting twice beside discs keeps the order of the factors. -/
theorem assocIso_right_tmul (I : MarkedInterval o) {r : ℕ} (e : DiscEmbeddings o r)
    {a b : ModuleCat.{u} k} {X : Fin r → ModuleCat.{u} k} (v : a) (w : b) (x : ∀ i, X i) (z : V) :
    (((tensorComparison (k := k) I).postcomp (tensorRight V) (rightCommutes V)).assocIso
        e a b X).hom.hom (w ⊗ₜ[k] (v ⊗ₜ[k] (PiTensorProduct.tprod k x ⊗ₜ[k] z))) =
      (v ⊗ₜ[k] w) ⊗ₜ[k] (PiTensorProduct.tprod k x ⊗ₜ[k] z) := by
  refine (congrArg
    (fun g => g.hom.hom (w ⊗ₜ[k] (v ⊗ₜ[k] (PiTensorProduct.tprod k x ⊗ₜ[k] z))))
    (MarkedInterval.JoinCoconeIso.postcomp_assocIso (tensorRight V) (rightCommutes V)
      (tensorComparison (k := k) I) e a b X)).trans ?_
  refine (trans_apply (w := w ⊗ₜ[k] ((v ⊗ₜ[k] PiTensorProduct.tprod k x) ⊗ₜ[k] z)) rfl).trans
    ((trans_apply (w := (w ⊗ₜ[k] (v ⊗ₜ[k] PiTensorProduct.tprod k x)) ⊗ₜ[k] z) rfl).trans
    ((trans_apply (congrArg (· ⊗ₜ[k] z) (tensorAssocIso_tmul I e v w x))).trans rfl))

attribute [local instance] endofunctorMonoidalCategory

/-- Modules act by tensoring on the cocone of modules tensored with `V`. -/
def rightAction (I : MarkedInterval o) : I.BoundaryAction (rightCocone V o) where
  act := curriedTensor (ModuleCat.{u} k)
  colinear := (tensorAction I).colinear
  insertion := (tensorComparison (k := k) I).postcomp (tensorRight V) (rightCommutes V)
  monoidal := tensorMonoidal
  μ_value e a b X := ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun w =>
    TensorProduct.ext (LinearMap.ext fun v => TensorProduct.ext (PiTensorProduct.ext
      (MultilinearMap.ext fun x => LinearMap.ext fun z =>
        (assocIso_right_tmul V I e v w x z).symm)))))
  ε_distinguished := by
    refine (cancel_mono ((tensorComparison (k := k) I).postcomp (tensorRight V)
      (rightCommutes V)).unitIso.hom).1 ?_
    refine Eq.trans ?_ (Iso.inv_hom_id _).symm
    refine ModuleCat.hom_ext (TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun x =>
      LinearMap.ext fun z => ?_)))
    obtain rfl : x = fun i => i.elim0 := funext fun i => i.elim0
    refine (congrArg (fun g => g.hom.hom (((1 : k) ⊗ₜ[k] (distinguishedVector o ⊗ₜ[k] z))))
      (MarkedInterval.JoinCoconeIso.postcomp_unitIso (tensorRight V) (rightCommutes V)
        (tensorComparison (k := k) I))).trans ?_
    refine (trans_apply (w := ((1 : k) ⊗ₜ[k] distinguishedVector o) ⊗ₜ[k] z) rfl).trans ?_
    exact congrArg (· ⊗ₜ[k] z) ((tensorUnitIso_tmul I (1 : k)).trans (one_smul k _))

end TrivialCoefficients

end Canon

end
