import Canon.Other.Proofs.Algebra.MoritaBicategory.Stellar

/-!
# Transfer along isomorphic and composite Morita contexts

Transferring a context along an identity gives the context back, transferring along a composite is
transferring twice, and isomorphic Morita contexts give isomorphic transfers. The isomorphisms are
given on pure tensors.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B C D : Alg2 k}

/-- Isomorphic contexts have isomorphic reverses. -/
noncomputable def symmIso {e e' : A ≌ B} (α : EquivalenceIso e e') :
    EquivalenceIso (AdjointEquivalence.symm e) (AdjointEquivalence.symm e') :=
  equivalenceIsoOfPairing α.invIso α.homIso fun n m => unitPairing_equivalenceIso α n m

/-- Isomorphic contexts give isomorphic contexts over the opposite algebras. -/
noncomputable def opContextIso {e e' : A ≌ B} (α : EquivalenceIso e e') :
    EquivalenceIso (opContext e) (opContext e') :=
  equivalenceIsoOfPairing (opIso α.homIso) (opIso α.invIso) fun m n => by
    obtain ⟨m, rfl⟩ := (opElt e.hom).surjective m
    obtain ⟨n, rfl⟩ := (opElt e.inv).surjective n
    refine (congrArg₂ (fun a b => counitPairing (opContext e') a b)
      (app_opMap α.homIso.hom m) (app_opMap α.invIso.hom n)).trans ?_
    rw [counitPairing_opContext, counitPairing_opContext, unitPairing_equivalenceIso]

/-- The conjugates of isomorphic contexts are isomorphic. -/
noncomputable def conjIso {s s' : A ≌ opp A} (α : EquivalenceIso s s') :
    EquivalenceIso (conjContext s) (conjContext s') :=
  equivalenceIsoOfPairing
    (isoMk ((toConj s).symm ≪≫ₗ appEquiv α.homIso ≪≫ₗ toConj s')
      (fun a m => by
        obtain ⟨m, rfl⟩ := (toConj s).surjective m
        simp [lact_toConj, appEquiv, app_ract])
      (fun m a => by
        obtain ⟨m, rfl⟩ := (toConj s).surjective m
        simp [ract_toConj, appEquiv, app_lact]))
    (isoMk ((toConjInv s).symm ≪≫ₗ appEquiv α.invIso ≪≫ₗ toConjInv s')
      (fun a n => by
        obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
        simp [lact_toConjInv, appEquiv, app_ract])
      (fun n a => by
        obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
        simp [ract_toConjInv, appEquiv, app_lact]))
    fun m n => by
      obtain ⟨m, rfl⟩ := (toConj s).surjective m
      obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
      simp [isoMk, appEquiv, counitPairing_toConj, unitPairing_equivalenceIso]

/-- `conjIso` has the values of the given isomorphism. -/
lemma app_conjIso_homIso {s s' : A ≌ opp A} (α : EquivalenceIso s s') (m : space s.hom) :
    app (conjIso α).homIso.hom (toConj s m) = toConj s' (app α.homIso.hom m) := by
  simp [conjIso, equivalenceIsoOfPairing, isoMk, appEquiv]

/-- The associator, as a linear map between the bimodules of the composites. -/
noncomputable def assocHom (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) :
    (AdjointEquivalence.trans (AdjointEquivalence.trans e e') e'').hom ≅
      (AdjointEquivalence.trans e (AdjointEquivalence.trans e' e'')).hom :=
  α_ e.hom e'.hom e''.hom

/-- The associator, as a linear map between the inverse bimodules of the composites. -/
noncomputable def assocInv (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) :
    (AdjointEquivalence.trans (AdjointEquivalence.trans e e') e'').inv ≅
      (AdjointEquivalence.trans e (AdjointEquivalence.trans e' e'')).inv :=
  (α_ e''.inv e'.inv e.inv).symm

/-- `assocHom` rebrackets pure tensors. -/
lemma app_assocHom (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) (p : space e''.hom) (n : space e'.hom)
    (m : space e.hom) :
    app (assocHom e e' e'').hom
        (transMk (AdjointEquivalence.trans e e') e'' p (transMk e e' n m)) =
      transMk e (AdjointEquivalence.trans e' e'') (transMk e' e'' p n) m :=
  app_associator_hom_cmk e.hom e'.hom e''.hom p n m

/-- `assocInv` rebrackets pure tensors. -/
lemma app_assocInv (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) (u : space e.inv) (v : space e'.inv)
    (w : space e''.inv) :
    app (assocInv e e' e'').hom
        (transMkInv (AdjointEquivalence.trans e e') e'' (transMkInv e e' u v) w) =
      transMkInv e (AdjointEquivalence.trans e' e'') u (transMkInv e' e'' v w) :=
  app_associator_inv_cmk e''.inv e'.inv e.inv u v w

/-- The pairing seen after rebracketing. -/
noncomputable def assocPairing (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) :=
  (counitPairing (AdjointEquivalence.trans e (AdjointEquivalence.trans e' e''))).compl₁₂
    (app (assocHom e e' e'').hom) (app (assocInv e e' e'').hom)

/-- Rebracketing preserves the pairings. -/
lemma assocPairing_eq (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) :
    assocPairing e e' e'' =
      counitPairing (AdjointEquivalence.trans (AdjointEquivalence.trans e e') e'') := by
  refine transMk_ext _ e'' fun p y => ?_
  refine transMkInv_ext _ e'' fun x z => ?_
  have h : ((assocPairing e e' e'').comp (transMk (AdjointEquivalence.trans e e') e'' p)).compl₂
      ((transMkInv (AdjointEquivalence.trans e e') e'').flip z) =
      ((counitPairing (AdjointEquivalence.trans (AdjointEquivalence.trans e e') e'')).comp
        (transMk (AdjointEquivalence.trans e e') e'' p)).compl₂
          ((transMkInv (AdjointEquivalence.trans e e') e'').flip z) := by
    refine transPairing_ext e e' fun n m u v => ?_
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.flip_apply, assocPairing,
      LinearMap.compl₁₂_apply, app_assocHom, app_assocInv, counitPairing_transMk, ract_transMk]
  exact LinearMap.congr_fun₂ h y x

/-- Rebracketing a composite of three contexts. -/
noncomputable def transAssoc (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) :
    EquivalenceIso (AdjointEquivalence.trans (AdjointEquivalence.trans e e') e'')
      (AdjointEquivalence.trans e (AdjointEquivalence.trans e' e'')) :=
  equivalenceIsoOfPairing (assocHom e e' e'') (assocInv e e' e'') fun z w =>
    LinearMap.congr_fun₂ (assocPairing_eq e e' e'') z w

/-- A composite of isomorphisms of contexts applies one after the other. -/
lemma app_trans_homIso {e e' e'' : A ≌ B} (α : EquivalenceIso e e') (β : EquivalenceIso e' e'')
    (z : space e.hom) :
    app (α.trans β).homIso.hom z = app β.homIso.hom (app α.homIso.hom z) := rfl

/-- A composite of isomorphisms of contexts applies one after the other on the inverses. -/
lemma app_trans_invIso {e e' e'' : A ≌ B} (α : EquivalenceIso e e') (β : EquivalenceIso e' e'')
    (z : space e.inv) :
    app (α.trans β).invIso.hom z = app β.invIso.hom (app α.invIso.hom z) := rfl

/-- The inverse rebracketing on pure tensors. -/
lemma app_transAssoc_symm_homIso (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) (p : space e''.hom)
    (n : space e'.hom) (m : space e.hom) :
    app (transAssoc e e' e'').symm.homIso.hom
        (transMk e (AdjointEquivalence.trans e' e'') (transMk e' e'' p n) m) =
      transMk (AdjointEquivalence.trans e e') e'' p (transMk e e' n m) :=
  (congrArg (app (assocHom e e' e'').inv) (app_assocHom e e' e'' p n m).symm).trans
    (app_inv_app_hom (assocHom e e' e'') _)

/-- The inverse rebracketing on pure tensors of the inverses. -/
lemma app_transAssoc_symm_invIso (e : A ≌ B) (e' : B ≌ C) (e'' : C ≌ D) (u : space e.inv)
    (v : space e'.inv) (w : space e''.inv) :
    app (transAssoc e e' e'').symm.invIso.hom
        (transMkInv e (AdjointEquivalence.trans e' e'') u (transMkInv e' e'' v w)) =
      transMkInv (AdjointEquivalence.trans e e') e'' (transMkInv e e' u v) w :=
  (congrArg (app (assocInv e e' e'').inv) (app_assocInv e e' e'' u v w).symm).trans
    (app_inv_app_hom (assocInv e e' e'') _)

section Whisker

variable {e e' : A ≌ B} {f f' : B ≌ C}

/-- Whiskering on the left changes the outer factor. -/
lemma app_whiskerLeft_homIso (e : A ≌ B) (β : EquivalenceIso f f') (n : space f.hom)
    (m : space e.hom) :
    app (β.whiskerLeft e).homIso.hom (transMk e f n m) = transMk e f' (app β.homIso.hom n) m :=
  app_whiskerLeft_cmk e.hom f.hom β.homIso.hom n m

/-- Whiskering on the left changes the outer factor of the inverse. -/
lemma app_whiskerLeft_invIso (e : A ≌ B) (β : EquivalenceIso f f') (u : space e.inv)
    (v : space f.inv) :
    app (β.whiskerLeft e).invIso.hom (transMkInv e f u v) =
      transMkInv e f' u (app β.invIso.hom v) :=
  app_whiskerRight_cmk f.inv e.inv β.invIso.hom u v

/-- Whiskering on the right changes the inner factor. -/
lemma app_whiskerRight_homIso (α : EquivalenceIso e e') (f : B ≌ C) (n : space f.hom)
    (m : space e.hom) :
    app (α.whiskerRight f).homIso.hom (transMk e f n m) = transMk e' f n (app α.homIso.hom m) :=
  app_whiskerRight_cmk e.hom f.hom α.homIso.hom n m

/-- Whiskering on the right changes the inner factor of the inverse. -/
lemma app_whiskerRight_invIso (α : EquivalenceIso e e') (f : B ≌ C) (u : space e.inv)
    (v : space f.inv) :
    app (α.whiskerRight f).invIso.hom (transMkInv e f u v) =
      transMkInv e' f (app α.invIso.hom u) v :=
  app_whiskerLeft_cmk f.inv e.inv α.invIso.hom u v

end Whisker

/-- The reverse of a composite is the composite of the reverses, by identity maps. -/
noncomputable def symmTrans (e : A ≌ B) (e' : B ≌ C) :
    EquivalenceIso (AdjointEquivalence.symm (AdjointEquivalence.trans e e'))
      (AdjointEquivalence.trans (AdjointEquivalence.symm e') (AdjointEquivalence.symm e)) :=
  equivalenceIsoOfPairing (Iso.refl _) (Iso.refl _) fun z w =>
    LinearMap.congr_fun₂ (transPairing_ext (AdjointEquivalence.symm e')
      (AdjointEquivalence.symm e)
      (φ := counitPairing (AdjointEquivalence.trans (AdjointEquivalence.symm e')
        (AdjointEquivalence.symm e)))
      (ψ := counitPairing (AdjointEquivalence.symm (AdjointEquivalence.trans e e')))
      fun n n' m' m => (counitPairing_transMk (AdjointEquivalence.symm e')
        (AdjointEquivalence.symm e) n n' m' m).trans
          (unitPairing_transMk e e' m' m n n').symm) z w

/-- `symmTrans` on a pure tensor. -/
lemma app_symmTrans_homIso (e : A ≌ B) (e' : B ≌ C) (u : space e.inv) (v : space e'.inv) :
    app (symmTrans e e').homIso.hom (transMkInv e e' u v) =
      transMk (AdjointEquivalence.symm e') (AdjointEquivalence.symm e) u v := rfl

/-- `symmTrans` on a pure tensor of the inverse. -/
lemma app_symmTrans_invIso (e : A ≌ B) (e' : B ≌ C) (n : space e'.hom) (m : space e.hom) :
    app (symmTrans e e').invIso.hom (transMk e e' n m) =
      transMkInv (AdjointEquivalence.symm e') (AdjointEquivalence.symm e) n m := rfl

/-- Over the opposite algebras a composite is the composite in the other order. -/
noncomputable def opTrans (e : A ≌ B) (e' : B ≌ C) :
    EquivalenceIso (opContext (AdjointEquivalence.trans e e'))
      (AdjointEquivalence.trans (opContext e') (opContext e)) :=
  equivalenceIsoOfPairing (opComp e.hom e'.hom).symm (opComp e'.inv e.inv).symm fun z w => by
    obtain ⟨z, rfl⟩ := (opElt (AdjointEquivalence.trans e e').hom).surjective z
    obtain ⟨w, rfl⟩ := (opElt (AdjointEquivalence.trans e e').inv).surjective w
    have h : (((counitPairing (AdjointEquivalence.trans (opContext e') (opContext e))).compl₁₂
          (app (opComp e.hom e'.hom).inv) (app (opComp e'.inv e.inv).inv)).compl₁₂
            (opElt (AdjointEquivalence.trans e e').hom).toLinearMap
            (opElt (AdjointEquivalence.trans e e').inv).toLinearMap) =
        (counitPairing (opContext (AdjointEquivalence.trans e e'))).compl₁₂
          (opElt (AdjointEquivalence.trans e e').hom).toLinearMap
          (opElt (AdjointEquivalence.trans e e').inv).toLinearMap := by
      refine transPairing_ext e e' fun n m u v => ?_
      refine Eq.trans ?_ (counitPairing_opContext (AdjointEquivalence.trans e e')
        (transMk e e' n m) (transMkInv e e' u v)).symm
      refine (congrArg₂ (fun a b => counitPairing
        (AdjointEquivalence.trans (opContext e') (opContext e)) a b)
          (app_opComp_inv_cmk e.hom e'.hom m n) (app_opComp_inv_cmk e'.inv e.inv v u)).trans ?_
      refine (counitPairing_transMk (opContext e') (opContext e) (opElt e.hom m) (opElt e'.hom n)
        (opElt e'.inv v) (opElt e.inv u)).trans ?_
      refine (congrArg (fun a => counitPairing (opContext e) a (opElt e.inv u))
        ((congrArg (ract (opBimodule e.hom) (opElt e.hom m))
          (counitPairing_opContext e' n v)).trans (ract_opElt e.hom m _))).trans ?_
      rw [counitPairing_opContext, unitPairing_transMk, LinearEquiv.symm_apply_apply,
        ← unitPairing_balance]
    exact LinearMap.congr_fun₂ h z w

/-- `opTrans` on a pure tensor. -/
lemma app_opTrans_homIso (e : A ≌ B) (e' : B ≌ C) (n : space e'.hom) (m : space e.hom) :
    app (opTrans e e').homIso.hom
        (opElt (AdjointEquivalence.trans e e').hom (transMk e e' n m)) =
      transMk (opContext e') (opContext e) (opElt e.hom m) (opElt e'.hom n) :=
  app_opComp_inv_cmk e.hom e'.hom m n

/-- `opTrans` on a pure tensor of the inverse. -/
lemma app_opTrans_invIso (e : A ≌ B) (e' : B ≌ C) (u : space e.inv) (v : space e'.inv) :
    app (opTrans e e').invIso.hom
        (opElt (AdjointEquivalence.trans e e').inv (transMkInv e e' u v)) =
      transMkInv (opContext e') (opContext e) (opElt e'.inv v) (opElt e.inv u) :=
  app_opComp_inv_cmk e'.inv e.inv v u

/-- The reverse of a composite over the opposite algebras. -/
noncomputable def symmOpTrans (e : A ≌ B) (e' : B ≌ C) :
    EquivalenceIso (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans e e')))
      (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext e))
        (AdjointEquivalence.symm (opContext e'))) :=
  (symmIso (opTrans e e')).trans (symmTrans (opContext e') (opContext e))

section Congr

variable {f f' : A ≌ B} {g : B ≌ C} {s : A ≌ opp A}

/-- Isomorphic contexts give isomorphic transfers. -/
noncomputable def transferCongr (α : EquivalenceIso f f') (s : A ≌ opp A) :
    EquivalenceIso (transferContext f s) (transferContext f' s) :=
  (((symmIso α).whiskerRight s).whiskerRight (AdjointEquivalence.symm (opContext f))).trans
    ((symmIso (opContextIso α)).whiskerLeft
      (AdjointEquivalence.trans (AdjointEquivalence.symm f') s))

/-- `transferCongr` changes the outer factors. -/
lemma app_transferCongr_homIso (α : EquivalenceIso f f') (y : space f.inv) (m : space s.hom)
    (x : space f.inv) :
    app (transferCongr α s).homIso.hom (transferMk f s y m x) =
      transferMk f' s (app α.invIso.hom y) m (app α.invIso.hom x) := by
  refine (congrArg (app ((symmIso (opContextIso α)).whiskerLeft
    (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)).homIso.hom)
      ((app_whiskerRight_homIso ((symmIso α).whiskerRight s)
        (AdjointEquivalence.symm (opContext f)) (opElt f.inv y) (cmk f.inv s.hom m x)).trans
      (congrArg (transMk (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
        (AdjointEquivalence.symm (opContext f)) (opElt f.inv y))
          (app_whiskerRight_homIso (symmIso α) s m x)))).trans ?_
  refine (app_whiskerLeft_homIso (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
    (symmIso (opContextIso α)) (opElt f.inv y) _).trans ?_
  exact congrArg (fun a => transMk (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
    (AdjointEquivalence.symm (opContext f')) a
      (transMk (AdjointEquivalence.symm f') s m (app α.invIso.hom x)))
    (app_opMap α.invIso.hom y)

end Congr

section Composite

variable (f : A ≌ B) (g : B ≌ C) (s : A ≌ opp A)

/-- The context `(f' ≫ s)`, preceded by the reverse of `g`. -/
noncomputable abbrev transferTransLeft : C ≌ opp A :=
  AdjointEquivalence.trans
    (AdjointEquivalence.trans (AdjointEquivalence.symm g) (AdjointEquivalence.symm f)) s

/-- The first step of `transferTrans`: the reverse of the composite is split on both sides. -/
noncomputable def transferTransSplit :
    EquivalenceIso (transferContext (AdjointEquivalence.trans f g) s)
      (AdjointEquivalence.trans (transferTransLeft f g s)
        (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext f))
          (AdjointEquivalence.symm (opContext g)))) :=
  (((symmTrans f g).whiskerRight s).whiskerRight
      (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans f g)))).trans
    ((symmOpTrans f g).whiskerLeft (transferTransLeft f g s))

/-- The second step of `transferTrans`: rebracketing. -/
noncomputable def transferTransJoin :
    EquivalenceIso
      (AdjointEquivalence.trans
        (AdjointEquivalence.trans (transferTransLeft f g s)
          (AdjointEquivalence.symm (opContext f))) (AdjointEquivalence.symm (opContext g)))
      (transferContext g (transferContext f s)) :=
  ((((transAssoc (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) s).whiskerRight
      (AdjointEquivalence.symm (opContext f))).trans
    (transAssoc (AdjointEquivalence.symm g) (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (opContext f)))).whiskerRight
        (AdjointEquivalence.symm (opContext g)))

/-- Transferring along a composite is transferring twice. -/
noncomputable def transferTrans :
    EquivalenceIso (transferContext (AdjointEquivalence.trans f g) s)
      (transferContext g (transferContext f s)) :=
  (transferTransSplit f g s).trans
    (((transAssoc (transferTransLeft f g s) (AdjointEquivalence.symm (opContext f))
      (AdjointEquivalence.symm (opContext g))).symm).trans (transferTransJoin f g s))

/-- `transferTransSplit` on a pure tensor. -/
lemma app_transferTransSplit_homIso (yf : space f.inv) (yg : space g.inv) (m : space s.hom)
    (xf : space f.inv) (xg : space g.inv) :
    app (transferTransSplit f g s).homIso.hom
        (transferMk (AdjointEquivalence.trans f g) s (transMkInv f g yf yg) m
          (transMkInv f g xf xg)) =
      transMk (transferTransLeft f g s)
        (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext f))
          (AdjointEquivalence.symm (opContext g)))
        (transMk (AdjointEquivalence.symm (opContext f)) (AdjointEquivalence.symm (opContext g))
          (opElt g.inv yg) (opElt f.inv yf))
        (transMk
          (AdjointEquivalence.trans (AdjointEquivalence.symm g) (AdjointEquivalence.symm f)) s
          m (transMk (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) xf xg)) := by
  have h₁ : app (symmOpTrans f g).homIso.hom
      (opElt (AdjointEquivalence.trans f g).inv (transMkInv f g yf yg)) =
      transMk (AdjointEquivalence.symm (opContext f)) (AdjointEquivalence.symm (opContext g))
        (opElt g.inv yg) (opElt f.inv yf) :=
    (congrArg (app (symmTrans (opContext g) (opContext f)).homIso.hom)
      (app_opTrans_invIso f g yf yg)).trans (app_symmTrans_homIso _ _ _ _)
  refine (congrArg (app ((symmOpTrans f g).whiskerLeft (transferTransLeft f g s)).homIso.hom)
    ((app_whiskerRight_homIso ((symmTrans f g).whiskerRight s)
      (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans f g)))
      (opElt (AdjointEquivalence.trans f g).inv (transMkInv f g yf yg))
      (transMk (AdjointEquivalence.symm (AdjointEquivalence.trans f g)) s m
        (transMkInv f g xf xg))).trans
      (congrArg (transMk (transferTransLeft f g s)
        (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans f g)))
        (opElt (AdjointEquivalence.trans f g).inv (transMkInv f g yf yg)))
          (app_whiskerRight_homIso (symmTrans f g) s m (transMkInv f g xf xg))))).trans ?_
  refine (app_whiskerLeft_homIso (transferTransLeft f g s) (symmOpTrans f g) _ _).trans ?_
  exact congrArg (fun a => transMk (transferTransLeft f g s)
    (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext f))
      (AdjointEquivalence.symm (opContext g))) a
    (transMk (AdjointEquivalence.trans (AdjointEquivalence.symm g) (AdjointEquivalence.symm f)) s
      m (transMk (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) xf xg))) h₁

/-- `transferTransJoin` on a pure tensor. -/
lemma app_transferTransJoin_homIso (yf : space f.inv) (yg : space g.inv) (m : space s.hom)
    (xf : space f.inv) (xg : space g.inv) :
    app (transferTransJoin f g s).homIso.hom
        (transMk (AdjointEquivalence.trans (transferTransLeft f g s)
            (AdjointEquivalence.symm (opContext f))) (AdjointEquivalence.symm (opContext g))
          (opElt g.inv yg) (transMk (transferTransLeft f g s)
            (AdjointEquivalence.symm (opContext f)) (opElt f.inv yf)
            (transMk (AdjointEquivalence.trans (AdjointEquivalence.symm g)
              (AdjointEquivalence.symm f)) s m
              (transMk (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) xf xg)))) =
      transferMk g (transferContext f s) yg (transferMk f s yf m xf) xg := by
  refine (app_whiskerRight_homIso _ (AdjointEquivalence.symm (opContext g)) (opElt g.inv yg)
    _).trans ?_
  refine congrArg (transMk _ (AdjointEquivalence.symm (opContext g)) (opElt g.inv yg)) ?_
  refine (congrArg (app (transAssoc (AdjointEquivalence.symm g)
    (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (opContext f))).homIso.hom)
    ((app_whiskerRight_homIso (transAssoc (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (opContext f)) (opElt f.inv yf) _).trans
      (congrArg (transMk (AdjointEquivalence.trans (AdjointEquivalence.symm g)
          (AdjointEquivalence.trans (AdjointEquivalence.symm f) s))
          (AdjointEquivalence.symm (opContext f)) (opElt f.inv yf))
        (app_assocHom (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) s m xf xg)))).trans ?_
  exact app_assocHom (AdjointEquivalence.symm g)
    (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
    (AdjointEquivalence.symm (opContext f)) (opElt f.inv yf)
    (transMk (AdjointEquivalence.symm f) s m xf) xg

/-- `transferTrans` on a pure tensor. -/
lemma app_transferTrans_homIso (yf : space f.inv) (yg : space g.inv) (m : space s.hom)
    (xf : space f.inv) (xg : space g.inv) :
    app (transferTrans f g s).homIso.hom
        (transferMk (AdjointEquivalence.trans f g) s (transMkInv f g yf yg) m
          (transMkInv f g xf xg)) =
      transferMk g (transferContext f s) yg (transferMk f s yf m xf) xg :=
  (congrArg (fun a => app (transferTransJoin f g s).homIso.hom
      (app (transAssoc (transferTransLeft f g s) (AdjointEquivalence.symm (opContext f))
        (AdjointEquivalence.symm (opContext g))).symm.homIso.hom a))
    (app_transferTransSplit_homIso f g s yf yg m xf xg)).trans
    ((congrArg (app (transferTransJoin f g s).homIso.hom)
      (app_transAssoc_symm_homIso _ _ _ _ _ _)).trans
        (app_transferTransJoin_homIso f g s yf yg m xf xg))

/-- `transferTransSplit` on a pure tensor of the inverse. -/
lemma app_transferTransSplit_invIso (yf : space f.hom) (yg : space g.hom) (n : space s.inv)
    (xf : space f.hom) (xg : space g.hom) :
    app (transferTransSplit f g s).invIso.hom
        (transferMkInv (AdjointEquivalence.trans f g) s (transMk f g yg yf) n
          (transMk f g xg xf)) =
      transMkInv (transferTransLeft f g s)
        (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext f))
          (AdjointEquivalence.symm (opContext g)))
        (transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm g)
          (AdjointEquivalence.symm f)) s
          (transMkInv (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) yg yf) n)
        (transMkInv (AdjointEquivalence.symm (opContext f)) (AdjointEquivalence.symm (opContext g))
          (opElt f.hom xf) (opElt g.hom xg)) := by
  have h₁ : app (symmOpTrans f g).invIso.hom
      (opElt (AdjointEquivalence.trans f g).hom (transMk f g xg xf)) =
      transMkInv (AdjointEquivalence.symm (opContext f)) (AdjointEquivalence.symm (opContext g))
        (opElt f.hom xf) (opElt g.hom xg) :=
    (congrArg (app (symmTrans (opContext g) (opContext f)).invIso.hom)
      (app_opTrans_homIso f g xg xf)).trans (app_symmTrans_invIso _ _ _ _)
  refine (congrArg (app ((symmOpTrans f g).whiskerLeft (transferTransLeft f g s)).invIso.hom)
    ((app_whiskerRight_invIso ((symmTrans f g).whiskerRight s)
      (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans f g)))
      (transMkInv (AdjointEquivalence.symm (AdjointEquivalence.trans f g)) s
        (transMk f g yg yf) n)
      (opElt (AdjointEquivalence.trans f g).hom (transMk f g xg xf))).trans
      (congrArg (fun a => transMkInv (transferTransLeft f g s)
        (AdjointEquivalence.symm (opContext (AdjointEquivalence.trans f g))) a
        (opElt (AdjointEquivalence.trans f g).hom (transMk f g xg xf)))
          (app_whiskerRight_invIso (symmTrans f g) s (transMk f g yg yf) n)))).trans ?_
  refine (app_whiskerLeft_invIso (transferTransLeft f g s) (symmOpTrans f g) _ _).trans ?_
  exact congrArg (transMkInv (transferTransLeft f g s)
    (AdjointEquivalence.trans (AdjointEquivalence.symm (opContext f))
      (AdjointEquivalence.symm (opContext g)))
    (transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm g) (AdjointEquivalence.symm f)) s
      (transMkInv (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) yg yf) n)) h₁

/-- `transferTransJoin` on a pure tensor of the inverse. -/
lemma app_transferTransJoin_invIso (yf : space f.hom) (yg : space g.hom) (n : space s.inv)
    (xf : space f.hom) (xg : space g.hom) :
    app (transferTransJoin f g s).invIso.hom
        (transMkInv (AdjointEquivalence.trans (transferTransLeft f g s)
            (AdjointEquivalence.symm (opContext f))) (AdjointEquivalence.symm (opContext g))
          (transMkInv (transferTransLeft f g s) (AdjointEquivalence.symm (opContext f))
            (transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm g)
              (AdjointEquivalence.symm f)) s
              (transMkInv (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) yg yf) n)
            (opElt f.hom xf)) (opElt g.hom xg)) =
      transferMkInv g (transferContext f s) yg (transferMkInv f s yf n xf) xg := by
  refine (app_whiskerRight_invIso _ (AdjointEquivalence.symm (opContext g)) _
    (opElt g.hom xg)).trans ?_
  refine congrArg (fun a => transMkInv _ (AdjointEquivalence.symm (opContext g)) a
    (opElt g.hom xg)) ?_
  refine (congrArg (app (transAssoc (AdjointEquivalence.symm g)
    (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (opContext f))).invIso.hom)
    ((app_whiskerRight_invIso (transAssoc (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) s)
      (AdjointEquivalence.symm (opContext f)) _ (opElt f.hom xf)).trans
      (congrArg (fun a => transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm g)
          (AdjointEquivalence.trans (AdjointEquivalence.symm f) s))
          (AdjointEquivalence.symm (opContext f)) a (opElt f.hom xf))
        (app_assocInv (AdjointEquivalence.symm g) (AdjointEquivalence.symm f) s yg yf n)))).trans ?_
  exact app_assocInv (AdjointEquivalence.symm g)
    (AdjointEquivalence.trans (AdjointEquivalence.symm f) s)
    (AdjointEquivalence.symm (opContext f)) yg
    (transMkInv (AdjointEquivalence.symm f) s yf n) (opElt f.hom xf)

end Composite

section Identity

variable (A)

/-- An element of an algebra in the bimodule of its identity context. -/
noncomputable def idElt : A ≃ₗ[k] space (Equivalence.id A).hom := LinearEquiv.refl k A

/-- An element of an algebra in the inverse bimodule of its identity context. -/
noncomputable def idEltInv : A ≃ₗ[k] space (Equivalence.id A).inv := LinearEquiv.refl k A

variable {A}

/-- The left action on the identity context is multiplication. -/
lemma lact_idElt (b a : A) : lact (Equivalence.id A).hom b (idElt A a) = idElt A (b * a) := rfl

/-- The right action on the identity context is multiplication. -/
lemma ract_idElt (a b : A) : ract (Equivalence.id A).hom (idElt A a) b = idElt A (a * b) := rfl

/-- The left action on the inverse identity context is multiplication. -/
lemma lact_idEltInv (b a : A) :
    lact (Equivalence.id A).inv b (idEltInv A a) = idEltInv A (b * a) := rfl

/-- The right action on the inverse identity context is multiplication. -/
lemma ract_idEltInv (a b : A) :
    ract (Equivalence.id A).inv (idEltInv A a) b = idEltInv A (a * b) := rfl

/-- The pairing of the identity context into the target is multiplication. -/
lemma counitPairing_id (a b : A) :
    counitPairing (Equivalence.id A) (idElt A a) (idEltInv A b) = a * b :=
  app_rightUnitor_hom_cmk (𝟙 A) a (idEltInv A b)

/-- The pairing of the identity context into the source is multiplication. -/
lemma unitPairing_id (a b : A) :
    unitPairing (Equivalence.id A) (idEltInv A a) (idElt A b) = a * b :=
  app_rightUnitor_hom_cmk (𝟙 A) a (idElt A b)

variable (s : A ≌ opp A)

/-- The outer factors acting on the middle one. -/
noncomputable def idTransferHom :
    space (transferContext (Equivalence.id A) s).hom →ₗ[k] space s.hom :=
  transferLift (Equivalence.id A)
    (LinearMap.mk₂ k (fun y m => ((ract s.hom) (lact s.hom (opLin A ((idEltInv A).symm y)) m)).comp
        (idEltInv A).symm.toLinearMap)
      (fun y y' m => by ext; simp) (fun c y m => by ext; simp) (fun y m m' => by ext; simp)
      (fun c y m => by ext; simp))
    (fun y m a x => by
      obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
      simp [lact_idEltInv, ract_mul, ract_lact])
    (fun y a m x => by
      obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
      simp [lact_idEltInv, lact_mul, opLin_mul])

/-- The outer factors acting on the middle one of the inverse. -/
noncomputable def idTransferInvHom :
    space (transferContext (Equivalence.id A) s).inv →ₗ[k] space s.inv :=
  transferLiftInv (Equivalence.id A)
    (LinearMap.mk₂ k (fun y n => ((ract s.inv) (lact s.inv ((idElt A).symm y) n)).comp
        ((opLin A).toLinearMap.comp (idElt A).symm.toLinearMap))
      (fun y y' n => by ext; simp) (fun c y n => by ext; simp) (fun y n n' => by ext; simp)
      (fun c y n => by ext; simp))
    (fun y a n x => by
      obtain ⟨y, rfl⟩ := (idElt A).surjective y
      simp [ract_idElt, lact_mul])
    (fun y n a x => by
      obtain ⟨x, rfl⟩ := (idElt A).surjective x
      simp [ract_idElt, ract_mul, ract_lact, opLin_mul])

/-- `idTransferHom` on a pure tensor. -/
@[simp] lemma idTransferHom_mk (y : A) (m : space s.hom) (x : A) :
    idTransferHom s (transferMk (Equivalence.id A) s (idEltInv A y) m (idEltInv A x)) =
      ract s.hom (lact s.hom (opLin A y) m) x := by
  refine (transferLift_transferMk (Equivalence.id A) _ _ _ (idEltInv A y) m (idEltInv A x)).trans ?_
  simp

/-- `idTransferInvHom` on a pure tensor. -/
@[simp] lemma idTransferInvHom_mk (y : A) (n : space s.inv) (x : A) :
    idTransferInvHom s (transferMkInv (Equivalence.id A) s (idElt A y) n (idElt A x)) =
      ract s.inv (lact s.inv y n) (opLin A x) := by
  refine (transferLiftInv_transferMkInv (Equivalence.id A) _ _ _ (idElt A y) n (idElt A x)).trans ?_
  simp

/-- The identity elements around a middle factor. -/
noncomputable def idTransferSymm :
    space s.hom →ₗ[k] space (transferContext (Equivalence.id A) s).hom :=
  ((transferMkMap (Equivalence.id A) s) (idEltInv A 1)).flip (idEltInv A 1)

/-- The identity elements around a middle factor of the inverse. -/
noncomputable def idTransferInvSymm :
    space s.inv →ₗ[k] space (transferContext (Equivalence.id A) s).inv :=
  ((transferMkInvMap (Equivalence.id A) s) (idElt A 1)).flip (idElt A 1)

/-- `idTransferSymm` surrounds an element by units. -/
@[simp] lemma idTransferSymm_apply (m : space s.hom) :
    idTransferSymm s m = transferMk (Equivalence.id A) s (idEltInv A 1) m (idEltInv A 1) := rfl

/-- `idTransferInvSymm` surrounds an element by units. -/
@[simp] lemma idTransferInvSymm_apply (n : space s.inv) :
    idTransferInvSymm s n = transferMkInv (Equivalence.id A) s (idElt A 1) n (idElt A 1) := rfl

/-- Transfer along an identity, on the bimodule. -/
noncomputable def transferIdHomIso :
    (transferContext (Equivalence.id A) s).hom ≅ s.hom :=
  isoMk
    (LinearEquiv.ofLinearMap (idTransferHom s) (idTransferSymm s)
      (LinearMap.ext fun m => by simp [show opLin A (1 : A) = 1 from rfl])
      (LinearMap.ext fun z => by
        induction z using transferMk_induction with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | mk y m x =>
          obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
          obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
          simp [transferMk_balance_right, transferMk_balance_left, lact_idEltInv]
        | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz']))
    (fun b z => by
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x =>
        obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
        obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
        simp [lact_transferMk, ract_idEltInv, opLin_mul, lact_mul, ract_lact]
      | add z z' hz hz' => simp only [map_add, hz, hz'])
    (fun z b => by
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x =>
        obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
        obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
        simp [ract_transferMk, ract_idEltInv, ract_mul]
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz'])

/-- Transfer along an identity, on the inverse bimodule. -/
noncomputable def transferIdInvIso :
    (transferContext (Equivalence.id A) s).inv ≅ s.inv :=
  isoMk
    (LinearEquiv.ofLinearMap (idTransferInvHom s) (idTransferInvSymm s)
      (LinearMap.ext fun n => by simp [show opLin A (1 : A) = 1 from rfl])
      (LinearMap.ext fun z => by
        induction z using transferMkInv_induction with
        | zero => exact (map_zero _).trans (map_zero _).symm
        | mk y n x =>
          obtain ⟨y, rfl⟩ := (idElt A).surjective y
          obtain ⟨x, rfl⟩ := (idElt A).surjective x
          simp [transferMkInv_balance_right, transferMkInv_balance_left, ract_idElt]
        | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz']))
    (fun b z => by
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x =>
        obtain ⟨y, rfl⟩ := (idElt A).surjective y
        obtain ⟨x, rfl⟩ := (idElt A).surjective x
        simp [lact_transferMkInv, lact_idElt, lact_mul, ract_lact]
      | add z z' hz hz' => simp only [map_add, hz, hz'])
    (fun z b => by
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x =>
        obtain ⟨y, rfl⟩ := (idElt A).surjective y
        obtain ⟨x, rfl⟩ := (idElt A).surjective x
        simp [ract_transferMkInv, lact_idElt, opLin_mul, ract_mul]
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz'])

/-- Transferring along an identity gives the context back. -/
noncomputable def transferId : EquivalenceIso (transferContext (Equivalence.id A) s) s :=
  equivalenceIsoOfPairing (transferIdHomIso s) (transferIdInvIso s) fun z w => by
    induction z using transferMk_induction with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
    | mk y m x =>
      induction w using transferMkInv_induction with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw']
      | mk y' n x' =>
        obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
        obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
        obtain ⟨y', rfl⟩ := (idElt A).surjective y'
        obtain ⟨x', rfl⟩ := (idElt A).surjective x'
        simp [transferIdHomIso, transferIdInvIso, isoMk, counitPairing_transferContext,
          unitPairing_id, counitPairing_id, lact_idEltInv, opLin_mul,
          counitPairing_balance, ract_lact, counitPairing_lact, ract_mul, mul_assoc]
        rw [← counitPairing_ract, ract_lact, ract_lact]

/-- `transferId` on a pure tensor. -/
lemma app_transferId_homIso (y : A) (m : space s.hom) (x : A) :
    app (transferId s).homIso.hom
        (transferMk (Equivalence.id A) s (idEltInv A y) m (idEltInv A x)) =
      ract s.hom (lact s.hom (opLin A y) m) x :=
  idTransferHom_mk s y m x

end Identity

end Canon.Alg2
