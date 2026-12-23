import Canon.Other.Proofs.Algebra.MoritaBicategory.Transfer

/-!
# Morphisms of stellar structures

A 1-morphism of stellar algebras is a Morita context together with an isomorphism of the transferred
context with the context of the target that respects the two isomorphisms with the conjugates. A
2-morphism is an isomorphism of Morita contexts compatible with these isomorphisms. Identities,
composites and the cells relating them are constructed here.
-/

open CategoryTheory Bicategory

universe u

namespace Canon

open Alg2

variable {k : Type u} [CommRing k] {A B C D : Alg2 k}

/-- A 1-morphism of stellar algebras: a Morita context `f`, and an isomorphism from the transfer
along `f` of the context of the source to the context of the target which respects the
isomorphisms with the conjugates.


-/
structure StellarHom (S : StellarStructure A) (T : StellarStructure B) where
  /-- The Morita context. -/
  context : A ≌ B
  /-- The isomorphism of the transferred context with the context of the target. -/
  iso : EquivalenceIso (transferContext context S.context) T.context
  /-- The isomorphism respects the isomorphisms with the conjugates. -/
  swap_comp : iso.trans T.swap = (S.transferSwap context).trans (conjIso iso)

namespace StellarHom

variable {S : StellarStructure A} {T : StellarStructure B} {U : StellarStructure C}
  {V : StellarStructure D}

/-- A 2-morphism of 1-morphisms of stellar algebras: an isomorphism of the Morita contexts under
which the two isomorphisms with the context of the target correspond.

-/
@[ext]
structure Hom₂ (f g : StellarHom S T) where
  /-- The isomorphism of Morita contexts. -/
  iso : EquivalenceIso f.context g.context
  /-- The triangle with the two isomorphisms commutes. -/
  comp_iso : (transferCongr iso S.context).trans g.iso = f.iso

/-- The isomorphism with the conjugate of the target, on an element of the transfer. -/
lemma app_swap (f : StellarHom S T) (y : space f.context.inv) (m : space S.context.hom)
    (x : space f.context.inv) :
    app T.swap.homIso.hom (app f.iso.homIso.hom (transferMk f.context S.context y m x)) =
      toConj T.context (app f.iso.homIso.hom (transferMk f.context S.context x
        ((toConj S.context).symm (app S.swap.homIso.hom m)) y)) := by
  have h := congrArg
    (fun γ => app γ.homIso.hom (transferMk f.context S.context y m x)) f.swap_comp
  rw [app_trans_homIso, app_trans_homIso, StellarStructure.app_transferSwap_homIso,
    app_conjIso_homIso] at h
  exact h

/-- To respect the isomorphisms with the conjugates it is enough to do so on generators. -/
lemma swap_comp_of_app (f : A ≌ B) (φ : EquivalenceIso (transferContext f S.context) T.context)
    (h : ∀ y m x, app T.swap.homIso.hom (app φ.homIso.hom (transferMk f S.context y m x)) =
      toConj T.context (app φ.homIso.hom (transferMk f S.context x
        ((toConj S.context).symm (app S.swap.homIso.hom m)) y))) :
    φ.trans T.swap = (S.transferSwap f).trans (conjIso φ) :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_induction with
    | zero => simp
    | mk y m x =>
      rw [app_trans_homIso, app_trans_homIso, StellarStructure.app_transferSwap_homIso,
        app_conjIso_homIso, h]
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The transfer along the identity context respects the isomorphisms with the conjugates. -/
lemma id_swap_comp (S : StellarStructure A) :
    (transferId S.context).trans S.swap =
      (S.transferSwap (Equivalence.id A)).trans (conjIso (transferId S.context)) :=
  swap_comp_of_app _ _ fun y m x => by
    obtain ⟨y, rfl⟩ := (idEltInv A).surjective y
    obtain ⟨x, rfl⟩ := (idEltInv A).surjective x
    rw [app_transferId_homIso, app_transferId_homIso, app_ract, app_lact]
    obtain ⟨m', hm⟩ := (toConj S.context).surjective (app S.swap.homIso.hom m)
    rw [← hm, LinearEquiv.symm_apply_apply, lact_toConj, ract_toConj,
      LinearEquiv.symm_apply_apply, ract_lact]

/-- The identity 1-morphism of a stellar algebra: the identity context, with the canonical
isomorphism of the transfer along it with the context transferred.

-/
noncomputable def id (S : StellarStructure A) : StellarHom S S where
  context := Equivalence.id A
  iso := transferId S.context
  swap_comp := id_swap_comp S

/-- The isomorphism of a composite 1-morphism with the context of the target. -/
noncomputable def compIso (f : StellarHom S T) (g : StellarHom T U) :
    EquivalenceIso (transferContext (AdjointEquivalence.trans f.context g.context) S.context)
      U.context :=
  ((transferTrans f.context g.context S.context).trans (transferIso g.context f.iso)).trans g.iso

/-- The isomorphism of a composite on a generator: the inner isomorphism, then the outer one. -/
lemma app_compIso (f : StellarHom S T) (g : StellarHom T U) (yf : space f.context.inv)
    (yg : space g.context.inv) (m : space S.context.hom) (xf : space f.context.inv)
    (xg : space g.context.inv) :
    app (compIso f g).homIso.hom (transferMk (AdjointEquivalence.trans f.context g.context)
      S.context (transMkInv f.context g.context yf yg) m
        (transMkInv f.context g.context xf xg)) =
      app g.iso.homIso.hom (transferMk g.context T.context yg
        (app f.iso.homIso.hom (transferMk f.context S.context yf m xf)) xg) := by
  rw [compIso, app_trans_homIso, app_trans_homIso, app_transferTrans_homIso,
    app_transferIso_homIso]

end StellarHom

namespace Alg2

/-- The generators of a transfer along a composite. -/
lemma transferMk_trans_induction {f : A ≌ B} {g : B ≌ C} {s : A ≌ opp A}
    {motive : space (transferContext (AdjointEquivalence.trans f g) s).hom → Prop}
    (z : space (transferContext (AdjointEquivalence.trans f g) s).hom) (zero : motive 0)
    (mk : ∀ yf yg m xf xg, motive (transferMk (AdjointEquivalence.trans f g) s
      (transMkInv f g yf yg) m (transMkInv f g xf xg)))
    (add : ∀ z z', motive z → motive z' → motive (z + z')) : motive z := by
  induction z using transferMk_induction with
  | zero => exact zero
  | add z z' hz hz' => exact add _ _ hz hz'
  | mk y m x =>
    refine cmk_induction g.inv f.inv y
      (motive := fun y => motive (transferMk (AdjointEquivalence.trans f g) s y m x)) ?_ ?_ ?_
    · exact (congrArg motive (congrArg (fun φ => φ x) (LinearMap.map_zero₂
        (transferMkMap (AdjointEquivalence.trans f g) s) m))).mpr zero
    · intro yf yg
      refine cmk_induction g.inv f.inv x
        (motive := fun x => motive (transferMk (AdjointEquivalence.trans f g) s
          (transMkInv f g yf yg) m x)) ?_ (fun xf xg => mk yf yg m xf xg) ?_
      · exact (congrArg motive (map_zero (transferMkMap (AdjointEquivalence.trans f g) s
          (transMkInv f g yf yg) m))).mpr zero
      · intro a b ha hb
        exact (congrArg motive (map_add (transferMkMap (AdjointEquivalence.trans f g) s
          (transMkInv f g yf yg) m) a b)).mpr (add _ _ ha hb)
    · intro a b ha hb
      exact (congrArg motive (congrArg (fun φ => φ x) (LinearMap.map_add₂
        (transferMkMap (AdjointEquivalence.trans f g) s) a b m))).mpr (add _ _ ha hb)

/-- Linear maps out of a transfer along a triple composite agree if they agree on generators. -/
lemma transferMk_trans₃_ext {D : Alg2 k} {f : A ≌ B} {g : B ≌ C} {h : C ≌ D} {s : A ≌ opp A}
    {X : Type u} [AddCommGroup X] [Module k X]
    {φ ψ : space (transferContext
      (AdjointEquivalence.trans (AdjointEquivalence.trans f g) h) s).hom →ₗ[k] X}
    (heq : ∀ a b c m a' b' c',
      φ (transferMk _ s (transMkInv (AdjointEquivalence.trans f g) h (transMkInv f g a b) c) m
          (transMkInv (AdjointEquivalence.trans f g) h (transMkInv f g a' b') c')) =
      ψ (transferMk _ s (transMkInv (AdjointEquivalence.trans f g) h (transMkInv f g a b) c) m
          (transMkInv (AdjointEquivalence.trans f g) h (transMkInv f g a' b') c'))) : φ = ψ :=
  LinearMap.ext fun z => by
    induction z using transferMk_trans_induction with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | mk y c m x c' =>
      let T := AdjointEquivalence.trans f g
      let P : space T.inv →ₗ[k] space T.inv →ₗ[k] space (transferContext
          (AdjointEquivalence.trans T h) s).hom :=
        (((transferMkMap (AdjointEquivalence.trans T h) s).comp
          ((transMkInv T h).flip c)).flip m).compl₂ ((transMkInv T h).flip c')
      have key : P.compr₂ φ = P.compr₂ ψ :=
        transMkInv_ext f g fun a b => transMkInv_ext f g fun a' b' => heq a b c m a' b' c'
      exact LinearMap.congr_fun₂ key y x

/-- Left unitor of the composition of contexts. -/
noncomputable def transIdLeft (e : A ≌ B) :
    EquivalenceIso (AdjointEquivalence.trans (Equivalence.id A) e) e :=
  equivalenceIsoOfPairing (λ_ e.hom) (ρ_ e.inv) fun z w => LinearMap.congr_fun₂
    (f := (counitPairing e).compl₁₂ (app (λ_ e.hom).hom) (app (ρ_ e.inv).hom))
    (g := counitPairing (AdjointEquivalence.trans (Equivalence.id A) e))
    (transPairing_ext (Equivalence.id A) e fun m a b n => by
      obtain ⟨a, rfl⟩ := (idElt A).surjective a
      obtain ⟨b, rfl⟩ := (idEltInv A).surjective b
      rw [counitPairing_transMk, counitPairing_id]
      refine (congrArg₂ (fun x y => counitPairing e x y) (app_leftUnitor_hom_cmk e.hom m a)
        (app_rightUnitor_hom_cmk e.inv b n)).trans ?_
      rw [ract_mul, counitPairing_balance e (ract e.hom m a)]) z w

/-- Right unitor of the composition of contexts. -/
noncomputable def transIdRight (e : A ≌ B) :
    EquivalenceIso (AdjointEquivalence.trans e (Equivalence.id B)) e :=
  equivalenceIsoOfPairing (ρ_ e.hom) (λ_ e.inv) fun z w => LinearMap.congr_fun₂
    (f := (counitPairing e).compl₁₂ (app (ρ_ e.hom).hom) (app (λ_ e.inv).hom))
    (g := counitPairing (AdjointEquivalence.trans e (Equivalence.id B)))
    (transPairing_ext e (Equivalence.id B) fun a m n b => by
      obtain ⟨a, rfl⟩ := (idElt B).surjective a
      obtain ⟨b, rfl⟩ := (idEltInv B).surjective b
      rw [counitPairing_transMk, ract_idElt, counitPairing_id]
      refine (congrArg₂ (fun x y => counitPairing e x y) (app_rightUnitor_hom_cmk e.hom a m)
        (app_leftUnitor_hom_cmk e.inv n b)).trans ?_
      rw [counitPairing_ract, counitPairing_lact, mul_assoc]) z w

/-- Transfer along an identity isomorphism is the identity. -/
lemma transferCongr_refl (f : A ≌ B) (s : A ≌ opp A) :
    transferCongr (EquivalenceIso.refl f) s = EquivalenceIso.refl _ :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_induction with
    | zero => simp
    | mk y m x => rw [app_transferCongr_homIso]; rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Transfer along a composite isomorphism is the composite. -/
lemma transferCongr_trans {f f' f'' : A ≌ B} (α : EquivalenceIso f f')
    (β : EquivalenceIso f' f'') (s : A ≌ opp A) :
    transferCongr (α.trans β) s = (transferCongr α s).trans (transferCongr β s) :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_induction with
    | zero => simp
    | mk y m x =>
      rw [app_transferCongr_homIso, app_trans_homIso, app_transferCongr_homIso,
        app_transferCongr_homIso, app_trans_invIso, app_trans_invIso]
    | add z z' hz hz' => simp only [map_add, hz, hz']

end Alg2

namespace StellarHom

variable {S : StellarStructure A} {T : StellarStructure B} {U : StellarStructure C}
  {V : StellarStructure D}

/-- The isomorphism of a composite respects the isomorphisms with the conjugates. -/
lemma comp_swap_comp (f : StellarHom S T) (g : StellarHom T U) :
    (compIso f g).trans U.swap =
      (S.transferSwap (AdjointEquivalence.trans f.context g.context)).trans
        (conjIso (compIso f g)) :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_trans_induction with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | mk yf yg m xf xg =>
      rw [app_trans_homIso, app_trans_homIso, StellarStructure.app_transferSwap_homIso,
        app_conjIso_homIso, app_compIso, app_compIso, app_swap]
      rw [app_swap, LinearEquiv.symm_apply_apply]

/-- The composite of two 1-morphisms of stellar algebras: the composite context, with the
isomorphism of the first transferred along the second, followed by that of the second.

-/
noncomputable def comp (f : StellarHom S T) (g : StellarHom T U) : StellarHom S U where
  context := AdjointEquivalence.trans f.context g.context
  iso := compIso f g
  swap_comp := comp_swap_comp f g

/-- The condition on a 2-morphism, on a generator. -/
lemma Hom₂.app_iso {f g : StellarHom S T} (α : Hom₂ f g) (y : space f.context.inv)
    (m : space S.context.hom) (x : space f.context.inv) :
    app g.iso.homIso.hom (transferMk g.context S.context (app α.iso.invIso.hom y) m
      (app α.iso.invIso.hom x)) = app f.iso.homIso.hom (transferMk f.context S.context y m x) := by
  have h := congrArg (fun γ => app γ.homIso.hom (transferMk f.context S.context y m x)) α.comp_iso
  rw [app_trans_homIso, app_transferCongr_homIso] at h
  exact h

/-- Two 2-morphisms agree if their maps of bimodules agree. -/
lemma Hom₂.ext_homIso {f g : StellarHom S T} {α β : Hom₂ f g}
    (h : α.iso.homIso.hom = β.iso.homIso.hom) : α = β :=
  Hom₂.ext (equivalenceIso_ext_hom fun m => congrArg (fun φ => app φ m) h)

/-- The identity isomorphism satisfies the condition on 2-morphisms. -/
lemma Hom₂.id_comp_iso (f : StellarHom S T) :
    (transferCongr (EquivalenceIso.refl f.context) S.context).trans f.iso = f.iso :=
  by
    rw [transferCongr_refl]
    exact equivalenceIso_ext_hom fun _ => rfl

/-- The identity 2-morphism. -/
noncomputable def Hom₂.id (f : StellarHom S T) : Hom₂ f f where
  iso := EquivalenceIso.refl f.context
  comp_iso := Hom₂.id_comp_iso f

/-- The composite isomorphism satisfies the condition on 2-morphisms. -/
lemma Hom₂.trans_comp_iso {f g h : StellarHom S T} (α : Hom₂ f g) (β : Hom₂ g h) :
    (transferCongr (α.iso.trans β.iso) S.context).trans h.iso = f.iso :=
  by
    rw [transferCongr_trans]
    refine Eq.trans (equivalenceIso_ext_hom fun _ => ?_) α.comp_iso
    rw [app_trans_homIso, app_trans_homIso, ← app_trans_homIso (transferCongr β.iso S.context),
      β.comp_iso, app_trans_homIso]

/-- The composite of two 2-morphisms. -/
noncomputable def Hom₂.comp {f g h : StellarHom S T} (α : Hom₂ f g) (β : Hom₂ g h) : Hom₂ f h where
  iso := α.iso.trans β.iso
  comp_iso := Hom₂.trans_comp_iso α β

/-- Whiskering on the left preserves the condition on 2-morphisms. -/
lemma Hom₂.whiskerLeft_comp_iso (f : StellarHom S T) {g g' : StellarHom T U} (β : Hom₂ g g') :
    (transferCongr (β.iso.whiskerLeft f.context) S.context).trans (f.comp g').iso =
      (f.comp g).iso :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_trans_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
    | mk yf yg m xf xg =>
      refine (congrArg (app (compIso f g').homIso.hom)
        (app_transferCongr_homIso (β.iso.whiskerLeft f.context) _ _ _)).trans ?_
      rw [app_whiskerLeft_invIso, app_whiskerLeft_invIso]
      exact (app_compIso f g' _ _ _ _ _).trans
        ((β.app_iso _ _ _).trans (app_compIso f g _ _ _ _ _).symm)

/-- A composite with a 2-morphism in the second factor. -/
noncomputable def Hom₂.whiskerLeft (f : StellarHom S T) {g g' : StellarHom T U}
    (β : Hom₂ g g') : Hom₂ (f.comp g) (f.comp g') where
  iso := β.iso.whiskerLeft f.context
  comp_iso := Hom₂.whiskerLeft_comp_iso f β

/-- Whiskering on the right preserves the condition on 2-morphisms. -/
lemma Hom₂.whiskerRight_comp_iso {f f' : StellarHom S T} (α : Hom₂ f f') (g : StellarHom T U) :
    (transferCongr (α.iso.whiskerRight g.context) S.context).trans (f'.comp g).iso =
      (f.comp g).iso :=
  equivalenceIso_ext_hom fun z => by
    induction z using transferMk_trans_induction with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add z z' hz hz' =>
      exact (map_add _ z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add _ z z').symm)
    | mk yf yg m xf xg =>
      refine (congrArg (app (compIso f' g).homIso.hom)
        (app_transferCongr_homIso (α.iso.whiskerRight g.context) _ _ _)).trans ?_
      rw [app_whiskerRight_invIso, app_whiskerRight_invIso]
      exact (app_compIso f' g _ _ _ _ _).trans
        ((congrArg (fun a => app g.iso.homIso.hom (transferMk g.context T.context yg a xg))
          (α.app_iso _ _ _)).trans (app_compIso f g _ _ _ _ _).symm)

/-- A composite with a 2-morphism in the first factor. -/
noncomputable def Hom₂.whiskerRight {f f' : StellarHom S T} (α : Hom₂ f f')
    (g : StellarHom T U) : Hom₂ (f.comp g) (f'.comp g) where
  iso := α.iso.whiskerRight g.context
  comp_iso := Hom₂.whiskerRight_comp_iso α g

end StellarHom

end Canon
