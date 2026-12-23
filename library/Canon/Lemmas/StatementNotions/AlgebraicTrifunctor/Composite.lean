/-
Composites of trifunctors.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.ImageMap
import Canon.Lemmas.StatementNotions.SegalTricategory.TrifunctorStrings
import Canon.Lemmas.StatementNotions.Trifunctor.Image

/-!
# Composites of trifunctors

Let `Φ` be a trifunctor from a tricategory in Segal form to `S`, and let `G` be one from `S` to `T`
in the sense of Gordon, Power and Street. Their composite is a trifunctor as well. It sends a string
of arrows to the image of a string of `Φ` under `G`.

* `StatementNotions.Trifunctor.comp`: the composite.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁ w₂ v₂ u₂ uO

noncomputable section

open CategoryTheory Opposite CobordismLurie AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

namespace AlgebraicTrifunctor

open SegalTricategory (comp_assoc strongTrans_heq)
open Trifunctor (diag tensor identity copyTrans comp_tensor comp_identity pasteNat_mapSquare_heq
  strongTrans_app_heq strongTrans_naturality_heq)

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} (χ : CompComparison F)
  (ι : UnitComparison F) {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {a b c : S.Obj}

theorem comp_tensor_comp (P : A ⥤ᵖ S.Hom a b) (Q : A ⥤ᵖ S.Hom b c) :
    ((diag A).toPseudofunctor.comp (P.prod Q)).comp
        ((prodMap (F a b) (F b c)).comp (T.comp (obj a) (obj b) (obj c))) =
      tensor (P.comp (F a b)) (Q.comp (F b c)) := by
  rw [← comp_assoc, comp_assoc (P.prod Q)]
  rfl

/-- The comparison of composites at the values of two pseudofunctors. -/
def compositeAt (P : A ⥤ᵖ S.Hom a b) (Q : A ⥤ᵖ S.Hom b c) :
    tensor (P.comp (F a b)) (Q.comp (F b c)) ⟶ (tensor P Q).comp (F a c) :=
  copyTrans (comp_tensor_comp P Q)
    (by rw [← comp_assoc, comp_assoc (P.prod Q), comp_assoc (diag A).toPseudofunctor]; rfl)
    ((χ a b c).preWhisker ((diag A).toPseudofunctor.comp (P.prod Q)))
    (fun τ => χApp χ (P.obj τ) (Q.obj τ)) (fun g => χNat χ (P.map g) (Q.map g)) (fun _ => .rfl)
    fun _ => .rfl

/-- The comparison of identities at the constant pseudofunctor. -/
def identityAt (A : Type u₁) [Bicategory.{w₁, v₁} A] (a : S.Obj) :
    identity A (obj a) ⟶ (identity A a).comp (F a a) :=
  copyTrans rfl (comp_assoc _ _ _)
    ((ι a).preWhisker ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
      (Bicategory.Prod.snd A _).toPseudofunctor))
    (fun _ => ιApp ι a) (fun _ => ιNat ι a) (fun _ => .rfl) fun _ => .rfl

variable {P : A ⥤ᵖ S.Hom a b} {Q : A ⥤ᵖ S.Hom b c} {R : A ⥤ᵖ S.Hom a c} {I : A ⥤ᵖ S.Hom a a}

/-- The image of a transformation out of a composite. -/
def imageComposite (m : tensor P Q ⟶ R) :
    tensor (P.comp (F a b)) (Q.comp (F b c)) ⟶ R.comp (F a c) :=
  compositeAt χ P Q ≫ m.postWhisker (F a c)

/-- The image of a transformation out of an identity. -/
def imageIdentity (m : identity A a ⟶ I) : identity A (obj a) ⟶ I.comp (F a a) :=
  identityAt ι A a ≫ m.postWhisker (F a a)

section Restriction

variable {K : B ⥤ᵖ A}

/-- The image of a transformation out of a composite, restricted. -/
theorem imageComposite_preWhisker {P' : B ⥤ᵖ S.Hom a b} {Q' : B ⥤ᵖ S.Hom b c}
    {R' : B ⥤ᵖ S.Hom a c} (hP : K.comp P = P') (hQ : K.comp Q = Q') (hR : K.comp R = R')
    {m : tensor P Q ⟶ R} {m' : tensor P' Q' ⟶ R'} (h : m.preWhisker K ≍ m') :
    (imageComposite χ m).preWhisker K ≍ imageComposite χ m' := by
  subst hP hQ hR
  have hK := comp_tensor K P Q
  have ha := strongTrans_app_heq hK rfl h
  refine strongTrans_heq ?_ (comp_assoc _ _ _) (fun τ => ?_) fun g => ?_
  · rw [comp_tensor, comp_assoc, comp_assoc]
  · exact heq_of_eq (congrArg (imageComp χ) (eq_of_heq (ha τ)))
  · exact pasteNat_mapSquare_heq _ (eq_of_heq (ha _)) (eq_of_heq (ha _))
      (strongTrans_naturality_heq hK rfl h g)

/-- The image of a transformation out of an identity, restricted. -/
theorem imageIdentity_preWhisker {I' : B ⥤ᵖ S.Hom a a} (hI : K.comp I = I') {m : identity A a ⟶ I}
    {m' : identity B a ⟶ I'} (h : m.preWhisker K ≍ m') :
    (imageIdentity ι m).preWhisker K ≍ imageIdentity ι m' := by
  subst hI
  have hK := comp_identity K a
  have ha := strongTrans_app_heq hK rfl h
  refine strongTrans_heq (comp_identity K (obj a)) (comp_assoc _ _ _) (fun τ => ?_) fun g => ?_
  · exact heq_of_eq (congrArg (imageUnit ι) (eq_of_heq (ha τ)))
  · exact pasteNat_mapSquare_heq _ (eq_of_heq (ha _)) (eq_of_heq (ha _))
      (strongTrans_naturality_heq hK rfl h g)

end Restriction

end AlgebraicTrifunctor

namespace Trifunctor

open SegalTricategory

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w₁, v₁, u₁}}
  {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} (Φ : Trifunctor D S) (G : AlgebraicTrifunctor S T obj)
  (s : LabelledSimplex O)

/-- The strings of a trifunctor agree with their restrictions. -/
theorem string_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) (τ : D.obj (op s)) :
    Φ.string ⟨m, s.vert ∘ θ⟩ ((restrict D s θ).obj τ) = (Φ.string s τ).comap θ :=
  ArrowString.ext_heq (fun _ _ ij => congrArg (fun R => R.obj τ) (Φ.hom_restrict s θ ij))
    (fun ij jk => strongTrans_app_heq (tensor_restrict Φ.hom_restrict s θ ij jk)
      (Φ.hom_restrict s θ _) (Φ.χ_hom_restrict s θ ij jk) τ)
    (fun i => strongTrans_app_heq (comp_identity _ _) (Φ.hom_restrict s θ _)
      (Φ.ι_hom_restrict s θ i) τ)
    (fun ij jk kl => Φ.ω_restrict s θ ij jk kl τ) (fun ij => Φ.γ_restrict s θ ij τ)
    fun ij => Φ.δ_restrict s θ ij τ

/-- A map of strings in the source of a trifunctor gives one in the target. -/
def stringMap {τ τ' : D.obj (op s)} (g : τ ⟶ τ') : (Φ.string s τ).Map (Φ.string s τ') where
  app ij := (Φ.hom s ij).map g
  χ ij jk := (Φ.χ s ij jk).hom.naturality g
  ι i := (Φ.ι s i).hom.naturality g
  ω_comm ij jk kl := Φ.ω_naturality s ij jk kl g
  γ_comm ij := Φ.γ_naturality s ij g
  δ_comm ij := Φ.δ_naturality s ij g

/-- The comparison of composites of a composite of trifunctors. -/
def compComposites {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) : Bicategory.Equivalence
    (tensor ((Φ.hom s ij).comp (G.hom _ _)) ((Φ.hom s jk).comp (G.hom _ _)))
    ((Φ.hom s (ij.trans jk)).comp (G.hom _ _)) :=
  equivalenceOf (AlgebraicTrifunctor.imageComposite G.comp (Φ.χ s ij jk).hom)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      G.isEquivalence_imageComp (isEquivalence_hom_app (Φ.χ s ij jk) τ))

/-- The comparison of identities of a composite of trifunctors. -/
def compUnits (i : Fin (s.len + 1)) : Bicategory.Equivalence
    (identity (D.obj (op s)) (obj (Φ.obj (s.vert i))))
    ((Φ.hom s (le_refl i)).comp (G.hom _ _)) :=
  equivalenceOf (AlgebraicTrifunctor.imageIdentity G.unit (Φ.ι s i).hom)
    (Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun τ =>
      G.isEquivalence_imageUnit (isEquivalence_hom_app (Φ.ι s i) τ))

theorem comp_hom_restrict {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
    (ij : i ≤ j) : (restrict D s θ).comp ((Φ.hom ⟨m, s.vert ∘ θ⟩ ij).comp (G.hom _ _)) =
      (Φ.hom s (θ.monotone ij)).comp (G.hom _ _) :=
  (comp_assoc _ _ _).trans (congrArg (Pseudofunctor.comp · (G.hom _ _)) (Φ.hom_restrict s θ ij))

/-- The composite of a trifunctor out of a tricategory in Segal form and one of Gordon, Power and
Street. -/
def comp : Trifunctor D T where
  segal := Φ.segal
  obj o := obj (Φ.obj o)
  hom s _ _ ij := (Φ.hom s ij).comp (G.hom _ _)
  hom_restrict := Φ.comp_hom_restrict G
  χ := composites (obj := fun o => obj (Φ.obj o))
    (hom := fun s _ _ ij => (Φ.hom s ij).comp (G.hom _ _)) (Φ.comp_hom_restrict G)
    (Φ.compComposites G) fun s _ θ _ _ _ ij jk =>
      AlgebraicTrifunctor.imageComposite_preWhisker G.comp (Φ.hom_restrict s θ ij)
        (Φ.hom_restrict s θ jk) (Φ.hom_restrict s θ (ij.trans jk)) (Φ.χ_hom_restrict s θ ij jk)
  χ_restrict := composites_restrict (obj := fun o => obj (Φ.obj o))
    (hom := fun s _ _ ij => (Φ.hom s ij).comp (G.hom _ _)) _ _ _
  ι := units (obj := fun o => obj (Φ.obj o))
    (hom := fun s _ _ ij => (Φ.hom s ij).comp (G.hom _ _)) (Φ.comp_hom_restrict G)
    (Φ.compUnits G) fun s _ θ i => AlgebraicTrifunctor.imageIdentity_preWhisker G.unit
      (Φ.hom_restrict s θ (le_refl i)) (Φ.ι_hom_restrict s θ i)
  ι_restrict := units_restrict (obj := fun o => obj (Φ.obj o))
    (hom := fun s _ _ ij => (Φ.hom s ij).comp (G.hom _ _)) _ _ _
  ω s _ _ _ _ ij jk kl τ := (G.imageString (Φ.string s τ)).ω ij jk kl
  ω_naturality s _ _ _ _ ij jk kl _ _ g := (G.imageMap (Φ.stringMap s g)).ω_comm ij jk kl
  ω_restrict s _ θ _ _ _ _ ij jk kl τ :=
    congr_arg_heq (fun σ => (G.imageString σ).ω ij jk kl) (Φ.string_restrict s θ τ)
  γ s _ _ ij τ := (G.imageString (Φ.string s τ)).γ ij
  γ_naturality s _ _ ij _ _ g := (G.imageMap (Φ.stringMap s g)).γ_comm ij
  γ_restrict s _ θ _ _ ij τ :=
    congr_arg_heq (fun σ => (G.imageString σ).γ ij) (Φ.string_restrict s θ τ)
  δ s _ _ ij τ := (G.imageString (Φ.string s τ)).δ ij
  δ_naturality s _ _ ij _ _ g := (G.imageMap (Φ.stringMap s g)).δ_comm ij
  δ_restrict s _ θ _ _ ij τ :=
    congr_arg_heq (fun σ => (G.imageString σ).δ ij) (Φ.string_restrict s θ τ)
  hta1 := hta1_iff_forall.2 fun s _ _ _ _ _ ij jk kl lm τ =>
    (G.imageString (Φ.string s τ)).hta1 ij jk kl lm
      (G.pentagonatorOver_imageString (Φ.pentagonatorOver s τ))
  hta2 := hta2_iff_forall.2 fun s _ _ _ ij jk τ =>
    (G.imageString (Φ.string s τ)).hta2 ij jk
      (G.middleUnitOver_imageString (Φ.middleUnitOver s τ))

end Trifunctor

end StatementNotions
