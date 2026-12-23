import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Cocones in a full subcategory

A cocone whose values are all isomorphic to images of a fully faithful linear functor is the
composite of one with this functor.

## Main results

* `Canon.DiscCocone.exists_lift`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uD vD uE vE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E] {W : D ⥤ E}
  {V : DiscValue A E o} {obj : ∀ r, DiscEmbeddings o r → (Fin r → A) → D}
  (φ : ∀ r e X, W.obj (obj r e X) ≅ V.obj e X)

namespace DiscValue

variable [W.Full] [W.Faithful]

/-- Values lifted along a fully faithful functor. -/
def lift : DiscValue A D o := fun r =>
  { obj := fun e =>
      { obj := fun X => obj r e.as X
        map := fun {X X'} f =>
          W.preimage ((φ r e.as X).hom ≫ ((V r).obj e).map f ≫ (φ r e.as X').inv)
        map_id := fun X => W.map_injective (by simp)
        map_comp := fun f g => W.map_injective (by simp) }
    map := fun {e e'} p =>
      { app := fun X =>
          W.preimage ((φ r e.as X).hom ≫ ((V r).map p).app X ≫ (φ r e'.as X).inv)
        naturality := fun X X' f => W.map_injective (by simp) }
    map_id := fun e => by
      ext X
      exact W.map_injective (by simp)
    map_comp := fun p q => by
      ext X
      exact W.map_injective (by simp) }

/-- An isomorphism of lifted values lies over one of values. -/
structure Lifts {r s : ℕ} {e : DiscEmbeddings o r} {X : Fin r → A} {e' : DiscEmbeddings o s}
    {X' : Fin s → A} (f : (lift φ).obj e X ≅ (lift φ).obj e' X')
    (g : V.obj e X ≅ V.obj e' X') : Prop where
  /-- The square of the two isomorphisms commutes. -/
  w : W.map f.hom ≫ (φ s e' X').hom = (φ r e X).hom ≫ g.hom

variable {φ} {r s t : ℕ} {e : DiscEmbeddings o r} {X : Fin r → A} {e' : DiscEmbeddings o s}
  {X' : Fin s → A} {e'' : DiscEmbeddings o t} {X'' : Fin t → A}

omit [MonoidalCategory A] [BraidedCategory A] in
theorem Lifts.trans {f : (lift φ).obj e X ≅ (lift φ).obj e' X'}
    {f' : (lift φ).obj e' X' ≅ (lift φ).obj e'' X''} {g : V.obj e X ≅ V.obj e' X'}
    {g' : V.obj e' X' ≅ V.obj e'' X''} (h : Lifts φ f g) (h' : Lifts φ f' g') :
    Lifts φ (f ≪≫ f') (g ≪≫ g') :=
  ⟨(congrArg (· ≫ _) (W.map_comp f.hom f'.hom)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h'.w).trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) h.w)).trans (Category.assoc _ _ _))))⟩

omit [MonoidalCategory A] [BraidedCategory A] in
theorem Lifts.eq {f f' : (lift φ).obj e X ≅ (lift φ).obj e' X'}
    {g g' : V.obj e X ≅ V.obj e' X'} (h : Lifts φ f g) (h' : Lifts φ f' g') (hg : g = g') :
    f = f' := by
  subst hg
  exact Iso.ext (W.map_injective ((cancel_mono (φ s e' X').hom).1 (h.w.trans h'.w.symm)))

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_of_eq {f : (lift φ).obj e X ≅ (lift φ).obj e' X'} {g : V.obj e X ≅ V.obj e' X'}
    (h : W.map f.hom = (φ r e X).hom ≫ g.hom ≫ (φ s e' X').inv) : Lifts φ f g :=
  ⟨(congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ s e' X').inv_hom_id).trans
      (Category.comp_id _)))))⟩

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_cast {e e' : DiscEmbeddings o r} {X X' : Fin r → A} (he : e = e') (hX : X = X') :
    Lifts φ ((lift φ).cast he hX) (V.cast he hX) := by
  subst he hX
  exact ⟨((congrArg (· ≫ _) (W.map_id _)).trans (Category.id_comp _)).trans
    (Category.comp_id _).symm⟩

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_transport {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    Lifts φ ((lift φ).transport p X) (V.transport p X) :=
  lifts_of_eq (W.map_preimage _)

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_transportMotion {l : ℕ} (q : DiscMotion l r) (e : DiscEmbeddings o r)
    {e₁ e₂ : DiscEmbeddings o l} (h₁ : (q.config 0).precomp e = e₁)
    (h₂ : (q.config 1).precomp e = e₂)
    (X : Fin l → A) :
    Lifts φ ((lift φ).transportMotion q e h₁ h₂ X) (V.transportMotion q e h₁ h₂ X) :=
  lifts_transport _ _

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_mapIso {e : DiscEmbeddings o r} {X X' : Fin r → A} (f : X ≅ X') :
    Lifts φ ((lift φ).mapIso e f) (V.mapIso e f) :=
  lifts_of_eq (W.map_preimage _)

omit [MonoidalCategory A] [BraidedCategory A] in
theorem lifts_preimageIso (g : V.obj e X ≅ V.obj e' X') :
    Lifts φ (W.preimageIso (φ r e X ≪≫ g ≪≫ (φ s e' X').symm)) g :=
  lifts_of_eq (W.map_preimage _)

/-- Squares of lifted maps. -/
theorem preimage_square {P P' Q Q' : D} {V₁ V₂ V₃ V₄ : E} {φ₁ : W.obj P ≅ V₁}
    {φ₂ : W.obj P' ≅ V₂} {φ₃ : W.obj Q ≅ V₃} {φ₄ : W.obj Q' ≅ V₄} {a : V₁ ⟶ V₂}
    {b : V₂ ⟶ V₄} {c : V₁ ⟶ V₃} {d : V₃ ⟶ V₄} (h : a ≫ b = c ≫ d) :
    W.preimage (φ₁.hom ≫ a ≫ φ₂.inv) ≫ W.preimage (φ₂.hom ≫ b ≫ φ₄.inv) =
      W.preimage (φ₁.hom ≫ c ≫ φ₃.inv) ≫ W.preimage (φ₃.hom ≫ d ≫ φ₄.inv) :=
  W.map_injective (by simp [reassoc_of% h])

theorem preimage_add [Preadditive D] [Preadditive E] [W.Additive] {P Q : D} {V₁ V₂ : E}
    (φ₁ : W.obj P ≅ V₁) (φ₂ : W.obj Q ≅ V₂) {a b c : V₁ ⟶ V₂} (h : c = a + b) :
    W.preimage (φ₁.hom ≫ c ≫ φ₂.inv) =
      W.preimage (φ₁.hom ≫ a ≫ φ₂.inv) + W.preimage (φ₁.hom ≫ b ≫ φ₂.inv) :=
  W.map_injective (by simp [h])

theorem preimage_smul {k : Type w} [CommRing k] [Preadditive D] [Preadditive E] [Linear k D]
    [Linear k E] [W.Additive] [W.Linear k] {P Q : D} {V₁ V₂ : E}
    (φ₁ : W.obj P ≅ V₁) (φ₂ : W.obj Q ≅ V₂) (c : k) {a b : V₁ ⟶ V₂} (h : b = c • a) :
    W.preimage (φ₁.hom ≫ b ≫ φ₂.inv) = c • W.preimage (φ₁.hom ≫ a ≫ φ₂.inv) :=
  W.map_injective (by simp [h])

end DiscValue

variable [BalancedBraided A] [Preadditive A] [Linear k A] [Preadditive D] [Linear k D]
  [Preadditive E] [Linear k E] [W.Full] [W.Faithful]

namespace DiscCocone

open DiscValue


variable (τ : DiscCocone k A E o) {obj : ∀ r, DiscEmbeddings o r → (Fin r → A) → D}
  (φ : ∀ r e X, W.obj (obj r e X) ≅ τ.value.obj e X)

/-- Renumbering of lifted values. -/
def liftRelabel {r : ℕ} (τ' : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ').precomp ⋙ DiscValue.lift φ r ⋙
      (Functor.whiskeringLeft _ _ D).obj (DiscTuple.relabel A τ') ≅ DiscValue.lift φ r :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => W.preimageIso (φ r _ _ ≪≫ ((τ.relabel τ').app e).app X ≪≫ (φ r e.as X).symm))
      fun f => preimage_square (((τ.relabel τ').hom.app e).naturality f))
    fun p => by
      ext X
      exact preimage_square (NatTrans.congr_app ((τ.relabel τ').hom.naturality p) X)

/-- Splitting of lifted values. -/
def liftFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ DiscValue.lift φ (r + 2) ≅
      DiscValue.lift φ (r + 1) ⋙ (Functor.whiskeringLeft _ _ D).obj (DiscTuple.merge A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => W.preimageIso
        (φ (r + 2) _ X ≪≫ ((τ.fuse r).app e).app X ≪≫ (φ (r + 1) e.as _).symm))
      fun f => preimage_square (((τ.fuse r).hom.app e).naturality f))
    fun p => by
      ext X
      exact preimage_square (NatTrans.congr_app ((τ.fuse r).hom.naturality p) X)

/-- Forgetting of lifted values. -/
def liftUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ DiscValue.lift φ r ≅
      DiscValue.lift φ (r + 1) ⋙ (Functor.whiskeringLeft _ _ D).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => W.preimageIso
        (φ r _ X ≪≫ ((τ.unit r).app e).app X ≪≫ (φ (r + 1) e.as _).symm))
      fun f => preimage_square (((τ.unit r).hom.app e).naturality f))
    fun p => by
      ext X
      exact preimage_square (NatTrans.congr_app ((τ.unit r).hom.naturality p) X)

omit [Preadditive D] [Linear k D] in
theorem lifts_relabelAt {r : ℕ} (τ' : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r)
    (X : Fin r → A) :
    Lifts φ (DiscValue.relabelAt (τ.liftRelabel φ τ') e X)
      (DiscValue.relabelAt (τ.relabel τ') e X) :=
  lifts_preimageIso _

omit [Preadditive D] [Linear k D] in
theorem lifts_fuseAt {r : ℕ} (e : DiscEmbeddings o (r + 1)) (X : Fin (r + 2) → A) :
    Lifts φ (DiscValue.fuseAt (τ.liftFuse φ) e X) (DiscValue.fuseAt τ.fuse e X) :=
  lifts_preimageIso _

omit [Preadditive D] [Linear k D] in
theorem lifts_unitAt {r : ℕ} (e : DiscEmbeddings o (r + 1)) (X : Fin r → A) :
    Lifts φ (DiscValue.unitAt (τ.liftUnit φ) e X) (DiscValue.unitAt τ.unit e X) :=
  lifts_preimageIso _

variable [W.Additive] [W.Linear k]

/-- A cocone lifted along a fully faithful linear functor. -/
def lift : DiscCocone k A D o where
  value := DiscValue.lift φ
  relabel := τ.liftRelabel φ
  fuse := τ.liftFuse φ
  unit := τ.liftUnit φ
  preservesColimits e X i :=
    haveI : PreservesColimitsOfSize.{v, v}
        ((DiscTuple.update X i ⋙ (DiscValue.lift φ _).obj ⟨e⟩) ⋙ W) :=
      haveI := τ.preservesColimits e X i
      preservesColimits_of_natIso (F := DiscTuple.update X i ⋙ (τ.value _).obj ⟨e⟩)
        (NatIso.ofComponents (fun a => φ _ e _) fun f => by simp [DiscValue.lift]).symm
    preservesColimits_of_reflects_of_preserves _ W
  additive e X i :=
    haveI := τ.additive e X i
    { map_add := fun {a b f g} => preimage_add _ _
        (Functor.map_add (DiscTuple.update X i ⋙ (τ.value _).obj ⟨e⟩) (f := f) (g := g)) }
  linear e X i :=
    haveI := τ.additive e X i
    haveI := τ.linear e X i
    { map_smul := fun {a b} f c => preimage_smul _ _ c
        (Functor.map_smul (R := k) (F := DiscTuple.update X i ⋙ (τ.value _).obj ⟨e⟩) c f) }
  relabel_one e X := Lifts.eq (τ.lifts_relabelAt φ _ e X) (lifts_cast _ _) (τ.relabel_one e X)
  relabel_mul τ₁ τ₂ e X := by
    refine Lifts.eq ?_ ?_ (τ.relabel_mul τ₁ τ₂ e X)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply Lifts.trans
  fuse_relabel τ₁ e X := by
    refine Lifts.eq ?_ ?_ (τ.fuse_relabel τ₁ e X)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply Lifts.trans
  unit_relabel τ₁ e X := by
    refine Lifts.eq ?_ ?_ (τ.unit_relabel τ₁ e X)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_unitAt
      | apply Lifts.trans
  fuse_fuse e a b c d T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_fuse e a b c d T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply Lifts.trans
  unit_unit e T := by
    refine Lifts.eq ?_ ?_ (τ.unit_unit e T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_unitAt
      | apply Lifts.trans
  fuse_unit e a b T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_unit e a b T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply lifts_unitAt
      | apply Lifts.trans
  fuse_assoc e a b c T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_assoc e a b c T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply lifts_mapIso
      | apply lifts_transportMotion
      | apply Lifts.trans
  fuse_unit_left e a T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_unit_left e a T)
    all_goals repeat' first
      | apply lifts_fuseAt
      | apply lifts_unitAt
      | apply lifts_mapIso
      | apply lifts_transportMotion
      | apply Lifts.trans
  fuse_unit_right e a T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_unit_right e a T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply lifts_unitAt
      | apply lifts_mapIso
      | apply lifts_transportMotion
      | apply Lifts.trans
  fuse_braiding e a b T := by
    refine Lifts.eq ?_ ?_ (τ.fuse_braiding e a b T)
    all_goals repeat' first
      | apply lifts_cast
      | apply lifts_relabelAt
      | apply lifts_fuseAt
      | apply lifts_mapIso
      | apply lifts_transportMotion
      | apply Lifts.trans
  turn_twist e a T :=
    Lifts.eq (lifts_transportMotion _ _ _ _ _) (lifts_mapIso _) (τ.turn_twist e a T)

omit τ φ in
/-- A cocone whose values are all isomorphic to images of a fully faithful linear functor comes
from one in its source. -/
theorem exists_lift [PreservesColimitsOfSize.{v, v} W] (τ : DiscCocone k A E o)
    (h : ∀ (r : ℕ) (e : DiscEmbeddings o r) (X : Fin r → A), W.essImage (τ.value.obj e X)) :
    ∃ σ : DiscCocone k A D o, Nonempty ((σ.postcomp W).Hom τ) := by
  choose obj hobj using h
  let φ := fun r e X => (hobj r e X).some
  have hφ {P Q : D} {V₁ V₂ : E} (φ₁ : W.obj P ≅ V₁) (φ₂ : W.obj Q ≅ V₂) (a : V₁ ⟶ V₂) :
      W.map (W.preimage (φ₁.hom ≫ a ≫ φ₂.inv)) ≫ φ₂.hom = φ₁.hom ≫ a := by simp
  refine ⟨τ.lift φ, ⟨{
    iso := fun r => NatIso.ofComponents
      (fun e => NatIso.ofComponents (fun X => φ r e.as X) fun f => hφ _ _ _) fun p => ?_
    relabel_comm := fun τ' => ?_
    fuse_comm := fun r => ?_
    unit_comm := fun r => ?_ }⟩⟩
  · ext X
    exact hφ _ _ _
  · ext e X
    exact (τ.lifts_relabelAt φ τ' e.as X).w
  · ext e X
    exact (τ.lifts_fuseAt φ e.as X).w
  · ext e X
    exact (τ.lifts_unitAt φ e.as X).w

end DiscCocone

end Canon

end
