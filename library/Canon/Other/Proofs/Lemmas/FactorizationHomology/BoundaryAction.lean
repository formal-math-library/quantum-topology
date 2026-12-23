import Canon.Other.Proofs.FactorizationHomology.BoundaryAction

/-!
# Naturality and uniqueness of the action at the marked interval

The isomorphisms for acting on the distinguished object are natural, moduli algebras are unique,
and so is the action on factorization homology.
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe w v u vE uE uD uS

/-- Two commuting squares side by side. -/
theorem comp_square {C : Type*} [Category C] {X X' Y Y' Z : C} {p : X ⟶ X'}
    {q' : X' ⟶ Y'} {q : X ⟶ Y}
    {p' : Y ⟶ Y'} {r' : Y' ⟶ Z} {r : Y ⟶ Z} (h : p ≫ q' = q ≫ p') (h' : p' ≫ r' = r) :
    p ≫ q' ≫ r' = q ≫ r := by
  rw [reassoc_of% h, h']

namespace DiscValue

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E]
  {M : Type*} [TopologicalSpace M] {o : SurfaceOrientation M} (F : DiscValue A E o) {r : ℕ}

@[reassoc]
theorem cast_natural {e e' : DiscEmbeddings o r} (he : e = e') {X Y : Fin r → A} (f : X ⟶ Y) :
    ((F r).obj ⟨e⟩).map f ≫ (F.cast he (rfl : Y = Y)).hom =
      (F.cast he (rfl : X = X)).hom ≫ ((F r).obj ⟨e'⟩).map f := by
  subst he
  simp [DiscValue.cast]

@[reassoc]
theorem cast_tuple_natural {e : DiscEmbeddings o r} {X X' Y Y' : Fin r → A} (hX : X = X')
    (hY : Y = Y') (u : X ⟶ Y) {v : X' ⟶ Y'} (h : u ≫ eqToHom hY = eqToHom hX ≫ v) :
    ((F r).obj ⟨e⟩).map u ≫ (F.cast rfl hY).hom =
      (F.cast rfl hX).hom ≫ ((F r).obj ⟨e⟩).map v := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  simp [h, DiscValue.cast]

theorem tuple_comp_eqToHom {X X' Y Y' : Fin r → A} (hX : X = X') (hY : Y = Y') (u : X ⟶ Y)
    (v : X' ⟶ Y') (h : ∀ i, u i ≫ eqToHom (congrFun hY i) = eqToHom (congrFun hX i) ≫ v i) :
    u ≫ eqToHom hY = eqToHom hX ≫ v := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact funext h

end DiscValue

namespace MarkedInterval.JoinCoconeIso

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{vE} E] [Preadditive E] [Linear k E] {S : Type uS} [TopologicalSpace S]
  {o : SurfaceOrientation S} {I : MarkedInterval o}
  {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E}

/-- Beside no discs the slide is that at the distinguished object. -/
theorem assocIso_empty (T : JoinCoconeIso I σ act) (a b : A) :
    T.assocIso (DiscEmbeddings.empty o) a b Fin.elim0 = T.tensorIso a b := by
  have hm : ∀ (e₁ : DiscEmbeddings o 1) (h : I.join 0 (DiscEmbeddings.empty o) = e₁)
      (p : Path ((DiscConfiguration.pair 0).precomp e₁)
        ((DiscConfiguration.relabel (swapFirst 0)).precomp (I.join 1 e₁))),
      (∀ t, p t = I.motionAt (DiscEmbeddings.empty o) t) →
      T.assocIso (DiscEmbeddings.empty o) a b Fin.elim0 =
        (act.obj b).mapIso (T.comparisonAt _ a Fin.elim0 ≪≫ σ.value.cast h rfl) ≪≫
          T.comparisonAt e₁ b _ ≪≫
          (DiscValue.relabelAt (σ.relabel (swapFirst 0)) _
            (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
          σ.value.cast rfl (DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
          (σ.value.transport p _).symm ≪≫
          DiscValue.fuseAt σ.fuse e₁ (Fin.cons a (Fin.cons b Fin.elim0)) ≪≫
          (T.comparisonAt _ (a ⊗ b) Fin.elim0 ≪≫ σ.value.cast h rfl).symm := by
    intro e₁ h p hp
    subst h
    obtain rfl : p = I.motionAt (DiscEmbeddings.empty o) := Path.ext (funext hp)
    simp [assocIso, DiscValue.cast]
  refine hm I.disc (I.join_zero_discs _) I.motion fun t => ?_
  rw [show DiscEmbeddings.empty o = (DiscConfiguration.drop 0).precomp I.disc from
    DiscEmbeddings.ext fun i => i.elim0]
  rfl

end MarkedInterval.JoinCoconeIso

namespace MarkedInterval.BoundaryAction

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{v} E] [Preadditive E] [Linear k E] {S : Type uS} [TopologicalSpace S]
  {o : SurfaceOrientation S} {I : MarkedInterval o}
  {σ : DiscCocone k A E o} (T : BoundaryAction I σ)

@[reassoc]
theorem markedValue_natural {a b : A} (f : a ⟶ b) :
    (T.act.map f).app σ.distinguished ≫ (T.insertion.markedValue b).hom =
      (T.insertion.markedValue a).hom ≫ ((σ.value 1).obj ⟨I.disc⟩).map
        (((DiscTuple.prepend A 0).map f).app Fin.elim0) := by
  have h := congrArg (fun t => (t.app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0)
    ((T.insertion.comparison 0).hom.naturality f)
  have h' : (T.act.map f).app σ.distinguished ≫
      (T.insertion.comparisonAt (DiscEmbeddings.empty o) b Fin.elim0).hom =
    (T.insertion.comparisonAt (DiscEmbeddings.empty o) a Fin.elim0).hom ≫
      ((σ.value 1).obj ⟨I.join 0 (DiscEmbeddings.empty o)⟩).map
        (((DiscTuple.prepend A 0).map f).app Fin.elim0) := h
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (σ.value.cast_natural (I.join_zero_discs _) _)

@[reassoc]
theorem comparisonAt_natural {r : ℕ} (e : DiscEmbeddings o r) {a b : A} (p : a ⟶ b)
    {X Y : Fin r → A} (u : X ⟶ Y) :
    (T.act.obj a).map (((σ.value r).obj ⟨e⟩).map u) ≫ (T.act.map p).app _ ≫
        (T.insertion.comparisonAt e b Y).hom =
      (T.insertion.comparisonAt e a X).hom ≫ ((σ.value (r + 1)).obj ⟨I.join r e⟩).map
        (((DiscTuple.prepend A r).obj a).map u ≫ ((DiscTuple.prepend A r).map p).app Y) := by
  have h₁ : (T.act.obj a).map (((σ.value r).obj ⟨e⟩).map u) ≫ (T.insertion.comparisonAt e a Y).hom =
      (T.insertion.comparisonAt e a X).hom ≫ ((σ.value (r + 1)).obj ⟨I.join r e⟩).map
        (((DiscTuple.prepend A r).obj a).map u) :=
    (((T.insertion.comparison r).hom.app a).app ⟨e⟩).naturality u
  have h₂ : (T.act.map p).app _ ≫ (T.insertion.comparisonAt e b Y).hom =
      (T.insertion.comparisonAt e a Y).hom ≫ ((σ.value (r + 1)).obj ⟨I.join r e⟩).map
        (((DiscTuple.prepend A r).map p).app Y) :=
    congrArg (fun t => (t.app ⟨e⟩).app Y) ((T.insertion.comparison r).hom.naturality p)
  refine (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)))
  exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm

/-- Two maps acting one after the other are their tensor product acting. -/
@[reassoc]
theorem tensorIso_natural {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    (T.act.obj b).map ((T.act.map f).app σ.distinguished) ≫ (T.act.map g).app _ ≫
        (T.insertion.tensorIso a' b').hom =
      (T.insertion.tensorIso a b).hom ≫ (T.act.map (f ⊗ₘ g)).app σ.distinguished := by
  let u : (Fin.cons a Fin.elim0 : Fin 1 → A) ⟶ Fin.cons a' Fin.elim0 :=
    ((DiscTuple.prepend A 0).map f).app Fin.elim0
  let w : (Fin.cons b (Fin.cons a Fin.elim0) : Fin 2 → A) ⟶ Fin.cons b' (Fin.cons a' Fin.elim0) :=
    ((DiscTuple.prepend A 1).obj b).map u ≫ ((DiscTuple.prepend A 1).map g).app _
  let w' : (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → A) ⟶ Fin.cons a' (Fin.cons b' Fin.elim0) :=
    Fin.cases f (Fin.cases g fun i => i.elim0)
  have hend : (DiscTuple.merge A 0).map w' =
      ((DiscTuple.prepend A 0).map (f ⊗ₘ g)).app Fin.elim0 :=
    funext (Fin.cases rfl fun i => i.elim0)
  have hswap : (fun i => w (swapFirst 0 i)) ≫
      eqToHom (DiscTuple.cons_swapFirst a' b' Fin.elim0).symm =
        eqToHom (DiscTuple.cons_swapFirst a b Fin.elim0).symm ≫ w' := by
    refine DiscValue.tuple_comp_eqToHom _ _ _ _ fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show (f ≫ 𝟙 a') ≫ 𝟙 a' = 𝟙 a ≫ f
      simp
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        show (𝟙 b ≫ g) ≫ 𝟙 b' = 𝟙 b ≫ g
        simp
      | succ i => exact i.elim0
  simp only [JoinCoconeIso.tensorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← (T.act.map g).naturality_assoc, ← Functor.map_comp_assoc, T.markedValue_natural f]
  refine (congrArg (· ≫ _) ((T.act.obj b).map_comp _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (T.comparisonAt_natural_assoc I.disc g u _).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine comp_square (((σ.relabel (swapFirst 0)).app ⟨_⟩).inv.naturality w) ?_
  refine comp_square (σ.value.cast_tuple_natural _ _ _ hswap) ?_
  refine comp_square (((σ.value 2).mapIso (asIso (X := FundamentalGroupoid.mk _) (Y := ⟨_⟩)
    (Path.Homotopic.Quotient.mk I.motion))).inv.naturality w') ?_
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  refine (comp_square (((σ.fuse 0).app ⟨I.disc⟩).hom.naturality w') ?_).trans
    (Category.assoc _ _ _).symm
  refine (congrArg (fun t => ((σ.value 1).obj ⟨I.disc⟩).map t ≫ _) hend).trans ?_
  refine (cancel_epi (T.insertion.markedValue (a ⊗ b)).hom).1 ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (T.insertion.markedValue (a' ⊗ b')).inv)
    (T.markedValue_natural (f ⊗ₘ g)).symm).trans (by simp))

/-- At the distinguished object the associativity of the action is that of the slide. -/
theorem μ_distinguished (a b : A) :
    letI := endofunctorMonoidalCategory E
    letI := T.monoidal
    (Functor.LaxMonoidal.μ T.act a b).app σ.distinguished = (T.insertion.tensorIso a b).hom := by
  refine (T.μ_value (DiscEmbeddings.empty o) a b Fin.elim0).trans (congrArg Iso.hom ?_)
  exact T.insertion.assocIso_empty a b

/-- Two algebras with evaluations are isomorphic compatibly with these. -/
theorem exists_iso_of_isEvaluation {B B' : Mon A}
    {ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished} (h : T.IsEvaluation B ev)
    {ev' : (T.act.obj B'.X).obj σ.distinguished ⟶ σ.distinguished} (h' : T.IsEvaluation B' ev') :
    ∃ φ : B ≅ B', (T.act.map φ.hom.hom).app σ.distinguished ≫ ev' = ev := by
  obtain ⟨hev, hu, hm⟩ := h
  obtain ⟨hev', hu', hm'⟩ := h'
  obtain ⟨f, hf⟩ := (hev' B.X).2 ev
  obtain ⟨g, hg⟩ := (hev B'.X).2 ev'
  simp only at hf hg
  have hcomp : ∀ {c d : A} (p : c ⟶ d) {Z : E} (q : (T.act.obj d).obj σ.distinguished ⟶ Z)
      {c' : A} (p' : c' ⟶ c), (T.act.map (p' ≫ p)).app σ.distinguished ≫ q =
        (T.act.map p').app σ.distinguished ≫ (T.act.map p).app σ.distinguished ≫ q :=
    fun p _ q _ p' => by simp
  have hfg : f ≫ g = 𝟙 _ := (hev B.X).1 (by simp [hf, hg])
  have hgf : g ≫ f = 𝟙 _ := (hev' B'.X).1 (by simp [hf, hg])
  have hη : η[B.X] ≫ f = η[B'.X] := (hev' _).1 (by simp [hf, hu, hu'])
  have hμ : μ[B.X] ≫ f = (f ⊗ₘ f) ≫ μ[B'.X] := (hev' _).1 (by
    show (T.act.map (μ[B.X] ≫ f)).app _ ≫ ev' = (T.act.map ((f ⊗ₘ f) ≫ μ[B'.X])).app _ ≫ ev'
    rw [hcomp, hf, hm, hcomp, hm', ← cancel_epi (T.insertion.tensorIso B.X B.X).hom,
        Iso.hom_inv_id_assoc,
      ← tensorIso_natural_assoc, Iso.hom_inv_id_assoc, ← (T.act.map f).naturality_assoc, hf,
      ← Functor.map_comp_assoc, hf])
  have : IsMonHom f := ⟨hη, hμ⟩
  exact ⟨Mon.mkIso' ⟨f, g, hfg, hgf⟩, hf⟩

/-- Two moduli algebras are isomorphic. -/
theorem nonempty_iso_of_isModuliAlgebra {B B' : Mon A} (h : T.IsModuliAlgebra B)
    (h' : T.IsModuliAlgebra B') : Nonempty (B ≅ B') :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨(T.exists_iso_of_isEvaluation h h').choose⟩

omit [Preadditive E] in
theorem comparison_transfer {X X' Y Z' W V : E} {p : X ⟶ Y} {p' : X' ⟶ Z'} {c : Y ≅ W}
    {c' : Z' ≅ W} {d : X ≅ V} {d' : X' ≅ V} {M : V ⟶ W} (h : p ≫ c.hom = d.hom ≫ M)
    (h' : p' ≫ c'.hom = d'.hom ≫ M) : p ≫ (c ≪≫ c'.symm).hom = (d ≪≫ d'.symm).hom ≫ p' := by
  rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% h, Category.assoc]
  refine congrArg (d.hom ≫ ·) ?_
  rw [← cancel_epi d'.hom, ← reassoc_of% h']
  simp

/-- The cocones made by two actions of one object are isomorphic. -/
def postcompIso (T T' : BoundaryAction I σ) (a : A) :
    haveI := (T.colinear.cocontinuousLinear_left a).additive
    haveI := (T.colinear.cocontinuousLinear_left a).linear
    haveI := (T.colinear.cocontinuousLinear_left a).preservesColimits
    haveI := (T'.colinear.cocontinuousLinear_left a).additive
    haveI := (T'.colinear.cocontinuousLinear_left a).linear
    haveI := (T'.colinear.cocontinuousLinear_left a).preservesColimits
    DiscCocone.Hom (σ.postcomp (T.act.obj a)) (σ.postcomp (T'.act.obj a)) where
  iso r := (T.insertion.comparison r).app a ≪≫ ((T'.insertion.comparison r).app a).symm
  relabel_comm {r} τ := by
    ext e X
    exact comparison_transfer (congrArg Iso.hom (T.insertion.comparison_relabel τ e.as a X))
      (congrArg Iso.hom (T'.insertion.comparison_relabel τ e.as a X))
  fuse_comm r := by
    ext e X
    obtain ⟨b, c, U, rfl⟩ : ∃ b c U, Fin.cons b (Fin.cons c U) = X :=
      ⟨X 0, X 1, fun i => X i.succ.succ, funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
    exact comparison_transfer (congrArg Iso.hom (T.insertion.comparison_fuse e.as a b c U))
      (congrArg Iso.hom (T'.insertion.comparison_fuse e.as a b c U))
  unit_comm r := by
    ext e X
    exact comparison_transfer (congrArg Iso.hom (T.insertion.comparison_unit e.as a X))
      (congrArg Iso.hom (T'.insertion.comparison_unit e.as a X))

section Universal

variable {D : PresentableLinearCategory.{w, v, uD} k} {τ : DiscCocone k A D o}

/-- On factorization homology two actions agree object by object. -/
theorem nonempty_act_iso (hτ : τ.IsFactorizationHomology) (T T' : BoundaryAction I τ) (a : A) :
    Nonempty (T.act.obj a ≅ T'.act.obj a) := by
  have := hτ D
  let Φ : D ⟶ D :=
    { functor := T.act.obj a
      additive := (T.colinear.cocontinuousLinear_left a).additive
      linear := (T.colinear.cocontinuousLinear_left a).linear
      preservesColimits := (T.colinear.cocontinuousLinear_left a).preservesColimits }
  let Φ' : D ⟶ D :=
    { functor := T'.act.obj a
      additive := (T'.colinear.cocontinuousLinear_left a).additive
      linear := (T'.colinear.cocontinuousLinear_left a).linear
      preservesColimits := (T'.colinear.cocontinuousLinear_left a).preservesColimits }
  exact ⟨((τ.postcompFunctor D).preimage (X := Φ) (Y := Φ') (postcompIso T T' a)).iso⟩

end Universal

end MarkedInterval.BoundaryAction

end Canon

end
