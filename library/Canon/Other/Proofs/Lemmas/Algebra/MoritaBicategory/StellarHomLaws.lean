import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom

/-!
# Unit and associativity laws for morphisms of stellar algebras

The unitors and associators of the composition of Morita contexts are 2-morphisms of stellar
algebras.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.StellarHom

open Alg2

variable {k : Type u} [CommRing k] {A B C D : Alg2 k} {S : StellarStructure A}
  {T : StellarStructure B} {U : StellarStructure C} {V : StellarStructure D}

/-- The left unitor of contexts is a 2-morphism from `id ∘ f` to `f`. -/
lemma transIdLeft_comp_iso (f : StellarHom S T) :
    (transferCongr (transIdLeft f.context) S.context).trans f.iso =
      ((StellarHom.id S).comp f).iso :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_trans_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
    | mk a y m b x =>
      obtain ⟨a, rfl⟩ := (idEltInv A).surjective a
      obtain ⟨b, rfl⟩ := (idEltInv A).surjective b
      refine (congrArg (app f.iso.homIso.hom)
        ((app_transferCongr_homIso (transIdLeft f.context) _ m _).trans
          (congrArg₂ (fun u v => transferMk f.context S.context u m v)
            (app_rightUnitor_hom_cmk f.context.inv a y)
            (app_rightUnitor_hom_cmk f.context.inv b x)))).trans ?_
      refine Eq.trans ?_ (app_compIso (StellarHom.id S) f (idEltInv A a) y m (idEltInv A b) x).symm
      refine congrArg (app f.iso.homIso.hom) ?_
      refine Eq.trans ?_ (congrArg (fun u => transferMk f.context S.context y u x)
        (app_transferId_homIso S.context a m b)).symm
      rw [transferMk_balance_right, transferMk_balance_left, LinearEquiv.symm_apply_apply]

/-- The right unitor of contexts is a 2-morphism from `f ∘ id` to `f`. -/
lemma transIdRight_comp_iso (f : StellarHom S T) :
    (transferCongr (transIdRight f.context) S.context).trans f.iso =
      (f.comp (StellarHom.id T)).iso :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_trans_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
    | mk y a m x b =>
      obtain ⟨a, rfl⟩ := (idEltInv B).surjective a
      obtain ⟨b, rfl⟩ := (idEltInv B).surjective b
      refine (congrArg (app f.iso.homIso.hom)
        ((app_transferCongr_homIso (transIdRight f.context) _ m _).trans
          (congrArg₂ (fun u v => transferMk f.context S.context u m v)
            (app_leftUnitor_hom_cmk f.context.inv y a)
            (app_leftUnitor_hom_cmk f.context.inv x b)))).trans ?_
      refine Eq.trans ?_ (app_compIso f (StellarHom.id T) y (idEltInv B a) m x (idEltInv B b)).symm
      refine Eq.trans ?_ (app_transferId_homIso T.context a _ b).symm
      rw [← app_lact, ← app_ract, lact_transferMk, ract_transferMk, LinearEquiv.symm_apply_apply]

/-- The associator of contexts is a 2-morphism between the two composites of three. -/
lemma transAssoc_comp_iso (f : StellarHom S T) (g : StellarHom T U) (h : StellarHom U V) :
    (transferCongr (transAssoc f.context g.context h.context) S.context).trans
        (f.comp (g.comp h)).iso = ((f.comp g).comp h).iso :=
  equivalenceIso_ext_hom fun z => LinearMap.congr_fun
    (transferMk_trans₃_ext
      (φ := app ((transferCongr (transAssoc f.context g.context h.context)
        S.context).trans (f.comp (g.comp h)).iso).homIso.hom)
      (ψ := app ((f.comp g).comp h).iso.homIso.hom) fun a b c m a' b' c' => by
      refine (congrArg (app (f.comp (g.comp h)).iso.homIso.hom)
        ((app_transferCongr_homIso (transAssoc f.context g.context h.context) _ m _).trans
          (congrArg₂ (fun u v => transferMk _ S.context u m v)
            (app_assocInv f.context g.context h.context a b c)
            (app_assocInv f.context g.context h.context a' b' c')))).trans ?_
      refine (app_compIso f (g.comp h) a _ m a' _).trans ?_
      refine (app_compIso g h b c _ b' c').trans ?_
      exact ((app_compIso (f.comp g) h _ c m _ c').trans
        (congrArg (fun u => app h.iso.homIso.hom (transferMk h.context U.context c u c'))
          (app_compIso f g a b m a' b'))).symm) z

end Canon.StellarHom
