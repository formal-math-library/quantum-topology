import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteLeftZigzag
import Canon.Lemmas.Links3.Proofs.TensorCat.FiniteTriples
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# The zigzag at the left adjoint of finite bimodule categories, from balanced functors

A zigzag of the proofs is a balanced functor with comparisons.  Along the unit, the associativity
equivalence and the counit it gives the identity of the left adjoint, as in an official adjunction.

## Main result

* `Published3.Links.FiniteAdjunctions.nonempty_left_zigzag`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory (middleAssocIso)

noncomputable section

universe w

namespace Published3.Links.FiniteAdjunctions

attribute [local instance] preservesFiniteColimits_tensorLeft preservesFiniteColimits_tensorRight

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k}

section Lineators

variable {E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k C D} {R : FinBimodCat k D E}
  {Q : FinBimodCat k C E}
  (T : Canon.BimoduleBalancedFunctor k C.toOther.carrier D.toOther.carrier E.toOther.carrier
    L.toOther.carrier R.toOther.carrier Q.toOther.carrier)

/-- The left lineators of a bimodule balanced functor of the proofs. -/
abbrev balancedLeftLinear (n : R.carrier) : (T.toFunctor.flip.obj n).LeftLinear C.carrier :=
  TensorCat.leftLinearOfLineator (T.toFunctor.flip.obj n) (fun a m => (T.leftIso a m n).symm)
    (fun {a a'} f m => by
      change (T.toFunctor.map (f ⊵ₗ m)).app n ≫ (T.leftIso a' m n).inv =
        (T.leftIso a m n).inv ≫ f ⊵ₗ (T.toFunctor.obj m).obj n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_left f m n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a {m m'} g => by
      change (T.toFunctor.map (a ⊴ₗ g)).app n ≫ (T.leftIso a m' n).inv =
        (T.leftIso a m n).inv ≫ a ⊴ₗ (T.toFunctor.map g).app n
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.leftIso_naturality_middle a g n), Iso.hom_inv_id,
        Category.comp_id])
    (fun a a' m => by
      change (T.leftIso (a ⊗ a') m n).inv ≫ (αₗ a a' ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (αₗ a a' m).hom).app n ≫ (T.leftIso a (a' ⊙ₗ m) n).inv ≫
          a ⊴ₗ (T.leftIso a' m n).inv
      rw [Iso.inv_comp_eq, reassoc_of% (T.leftIso_assoc a a' m n)]
      simp [← MonoidalLeftAction.actionHomRight_comp])
    (fun m => by
      change (T.leftIso (𝟙_ C.carrier) m n).inv ≫ (λₗ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.map (λₗ m).hom).app n
      rw [Iso.inv_comp_eq]
      exact (T.leftIso_unit m n).symm)

/-- The right lineators of a bimodule balanced functor of the proofs. -/
abbrev balancedRightLinear (m : L.carrier) : (T.toFunctor.obj m).RightLinear E.carrier :=
  TensorCat.rightLinearOfLineator (T.toFunctor.obj m) (fun n e => (T.rightIso m n e).symm)
    (fun n {e e'} f => by
      change (T.toFunctor.obj m).map (n ⊴ᵣ f) ≫ (T.rightIso m n e').inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).obj n ⊴ᵣ f
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_right m n f), Iso.hom_inv_id,
        Category.comp_id])
    (fun {n n'} g e => by
      change (T.toFunctor.obj m).map (g ⊵ᵣ e) ≫ (T.rightIso m n' e).inv =
        (T.rightIso m n e).inv ≫ (T.toFunctor.obj m).map g ⊵ᵣ e
      rw [Iso.eq_inv_comp, ← reassoc_of% (T.rightIso_naturality_middle m g e), Iso.hom_inv_id,
        Category.comp_id])
    (fun n e e' => by
      change (T.rightIso m n (e ⊗ e')).inv ≫ (αᵣ ((T.toFunctor.obj m).obj n) e e').hom =
        (T.toFunctor.obj m).map (αᵣ n e e').hom ≫ (T.rightIso m (n ⊙ᵣ e) e').inv ≫
          (T.rightIso m n e).inv ⊵ᵣ e'
      rw [Iso.inv_comp_eq, reassoc_of% (T.rightIso_assoc m n e e')]
      simp [← MonoidalRightAction.comp_actionHomLeft])
    (fun n => by
      change (T.rightIso m n (𝟙_ E.carrier)).inv ≫ (ρᵣ ((T.toFunctor.obj m).obj n)).hom =
        (T.toFunctor.obj m).map (ρᵣ n).hom
      rw [Iso.inv_comp_eq]
      exact (T.rightIso_unit m n).symm)

end Lineators

variable {M : FinBimodCat k C D}
  {N : FinBimodCat k D C} {MN : FinBimodCat k C C} {NM : FinBimodCat k D D}
  {cMN : FinBimodCat.Composite M N MN} {cNM : FinBimodCat.Composite N M NM}
  {η : FinBimodCat.regular C ⟶ MN} {ε : NM ⟶ FinBimodCat.regular D}

/-- The balanced functor of a zigzag at `M` is the associativity equivalence followed by the
counit on the second factor, with the lineators. -/
theorem exists_left_zigzag_comparison
    (z : Canon.BimoduleZigzagLeftData cMN.toOther cNM.toOther (FinBimodCat.toOtherFunctor η)
      (FinBimodCat.toOtherFunctor ε))
    {P Q : FinBimodCat k C D} (cP : FinBimodCat.Composite MN M P)
    (cQ : FinBimodCat.Composite M NM Q) {a : P ⟶ Q} {h₂ : Q ⟶ M}
    (ha : TensorCat.IsAssociator cMN.functor cP.functor
      cNM.functor cQ.functor a)
    (hh₂ : FinBimodCat.Composite.IsInduced cQ (FinBimodCat.Composite.rightUnit M) (𝟙 M) ε
      h₂) :
    ∃ κ : ∀ (p : MN.carrier) (x : M.carrier),
        (a ≫ h₂).toFunctor.obj
            ((cP.functor.functor.obj p).obj x) ≅
          ((TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor).functor.obj p).obj x,
      PrTensorLemmas.IsBalancedComparison cP.functor
          (TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor)
          (a ≫ h₂).toFunctor κ ∧
        (∀ (c : C.carrier) (p : MN.carrier) (x : M.carrier),
          (a ≫ h₂).toFunctor.map
                (δₗ (cP.functor.functor.flip.obj x) c p) ≫
              δₗ (a ≫ h₂).toFunctor c
                  ((cP.functor.functor.obj p).obj x) ≫ c ⊴ₗ (κ p x).hom =
            (κ (c ⊙ₗ p) x).hom ≫ (z.1.leftIso c p x).inv) ∧
        ∀ (p : MN.carrier) (x : M.carrier) (d : D.carrier),
          (a ≫ h₂).toFunctor.map
                (δᵣ (cP.functor.functor.obj p) x d) ≫
              δᵣ (a ≫ h₂).toFunctor
                  ((cP.functor.functor.obj p).obj x) d ≫ (κ p x).hom ⊵ᵣ d =
            (κ p (x ⊙ᵣ d)).hom ≫ (z.1.rightIso p x d).inv := by
  let R := TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor
  let : ∀ x : M.carrier, (R.functor.flip.obj x).LeftLinear C.carrier :=
    balancedLeftLinear (L := MN) (R := M) (Q := M) z.1
  let : ∀ p : MN.carrier, (R.functor.obj p).RightLinear D.carrier :=
    balancedRightLinear (L := MN) (R := M) (Q := M) z.1
  obtain ⟨-, -, -, -, ψ, ψn, ψβ, ψγ, ψl, ψr⟩ := ha
  obtain ⟨e₂, en, eb, el, er⟩ := hh₂
  obtain ⟨zm, zn, zx, zb, zc, zl, zr, -⟩ := z.2.2.2
  let Bp := cMN.functor
  let Bq := cNM.functor
  let K := h₂.toFunctor
  let a₀ := a.toFunctor
  let bP := cP.functor
  let bQ := cQ.functor
  let E : NM.carrier ⥤ D.carrier := ε.toFunctor
  let : E.LeftLinear D.carrier := ε.leftLinear
  let : E.RightLinear D.carrier := ε.rightLinear
  let e₂' : ∀ (m : M.carrier) (q : NM.carrier),
      K.obj ((bQ.functor.obj m).obj q) ≅ m ⊙ᵣ E.obj q := e₂
  let iso : ∀ (m : M.carrier) (n : N.carrier) (x : M.carrier),
      (R.functor.obj ((Bp.functor.obj m).obj n)).obj x ≅
        m ⊙ᵣ E.obj ((Bq.functor.obj n).obj x) := z.2.1
  have hφf : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : M.carrier),
      a₀.map ((bP.functor.map ((Bp.functor.map f).app n)).app x) ≫ (ψ m' n x).hom =
        (ψ m n x).hom ≫ (bQ.functor.map f).app ((Bq.functor.obj n).obj x) := fun f n x => by
    simpa using ψn f (𝟙 n) (𝟙 x)
  have hφg : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : M.carrier),
      a₀.map ((bP.functor.map ((Bp.functor.obj m).map g)).app x) ≫ (ψ m n' x).hom =
        (ψ m n x).hom ≫ (bQ.functor.obj m).map ((Bq.functor.map g).app x) := fun m _ _ g x => by
    simpa using ψn (𝟙 m) g (𝟙 x)
  have hφh : ∀ (m : M.carrier) (n : N.carrier) {x x' : M.carrier} (h : x ⟶ x'),
      a₀.map ((bP.functor.obj ((Bp.functor.obj m).obj n)).map h) ≫ (ψ m n x').hom =
        (ψ m n x).hom ≫ (bQ.functor.obj m).map ((Bq.functor.obj n).map h) :=
    fun m n _ _ h => by simpa using ψn (𝟙 m) (𝟙 n) h
  have hem : ∀ {m m' : M.carrier} (f : m ⟶ m') (q : NM.carrier),
      K.map ((bQ.functor.map f).app q) ≫ (e₂' m' q).hom =
        (e₂' m q).hom ≫ f ⊵ᵣ E.obj q := by
    intro m m' f q
    have h := en f (𝟙 q)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have heq : ∀ (m : M.carrier) {q q' : NM.carrier} (g : q ⟶ q'),
      K.map ((bQ.functor.obj m).map g) ≫ (e₂' m q').hom =
        (e₂' m q).hom ≫ m ⊴ᵣ E.map g := by
    intro m q q' g
    have h := en (𝟙 m) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  have heb : ∀ (m : M.carrier) (β : D.carrier) (q : NM.carrier),
      K.map (bQ.balancing m β q).hom ≫ (e₂' m (β ⊙ₗ q)).hom ≫ m ⊴ᵣ δₗ E β q =
        (e₂' (m ⊙ᵣ β) q).hom ≫ (αᵣ m β (E.obj q)).inv := by
    intro m β q
    refine (eb m β q).trans ?_
    refine congrArg ((e₂' (m ⊙ᵣ β) q).hom ≫ ·) ?_
    change (𝟙 (m ⊙ᵣ β)) ⊵ᵣ E.obj q ≫ (αᵣ m β (E.obj q)).inv = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact Category.id_comp _
  have hel : ∀ (c : C.carrier) (m : M.carrier) (q : NM.carrier),
      K.map (δₗ (bQ.functor.flip.obj q) c m) ≫ δₗ K c ((bQ.functor.obj m).obj q) ≫
          c ⊴ₗ (e₂' m q).hom =
        (e₂' (c ⊙ₗ m) q).hom ≫ (middleAssocIso c m (E.obj q)).hom := by
    intro c m q
    refine (el c m q).trans ?_
    refine congrArg ((e₂' (c ⊙ₗ m) q).hom ≫ ·) ?_
    change (𝟙 (c ⊙ₗ m)) ⊵ᵣ E.obj q ≫ (middleAssocIso c m (E.obj q)).hom = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact Category.id_comp _
  have her : ∀ (m : M.carrier) (q : NM.carrier) (d : D.carrier),
      K.map (δᵣ (bQ.functor.obj m) q d) ≫ δᵣ K ((bQ.functor.obj m).obj q) d ≫
          (e₂' m q).hom ⊵ᵣ d =
        (e₂' m (q ⊙ᵣ d)).hom ≫ m ⊴ᵣ δᵣ E q d ≫ (αᵣ m (E.obj q) d).hom :=
    fun m q d => er m q d
  refine (exists_comparison_of_triples Bp bP R
    (a ≫ h₂).toFunctor cMN.isRelativeDeligneProduct M.isFiniteAbelian.abelian
    cP.functor.isRightExactBilinear R.isRightExactBilinear (a ≫ h₂).isRightExactLinear
    MN.leftAction_bilinear.1 MN.rightAction_bilinear.1
    M.leftAction_bilinear.1 M.rightAction_bilinear.1
    cP.isBimoduleBalanced.2.1
    (fun {p p'} f x d => by
      change (z.1.toFunctor.map f).app (x ⊙ᵣ d) ≫ (z.1.rightIso p' x d).inv =
        (z.1.rightIso p x d).inv ≫ (z.1.toFunctor.map f).app x ⊵ᵣ d
      rw [Iso.eq_inv_comp, ← reassoc_of% (z.1.rightIso_naturality_left f x d), Iso.hom_inv_id,
        Category.comp_id])
    (fun m n x => K.mapIso (ψ m n x) ≪≫ e₂' m ((Bq.functor.obj n).obj x) ≪≫ (iso m n x).symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_).imp fun κ h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro m m' f n x
    have i₁ := congrArg K.map (hφf f n x)
    have i₂ := hem f ((Bq.functor.obj n).obj x)
    have i₃ : f ⊵ᵣ E.obj ((Bq.functor.obj n).obj x) ≫ (iso m' n x).inv =
        (iso m n x).inv ≫ (R.functor.map ((Bp.functor.map f).app n)).app x := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (zm f n x).symm
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m' n x).hom ≫ (e₂' m' _).hom ≫ (iso m' n x).inv =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom ≫ (iso m n x).inv) ≫ _
    simp only [Category.assoc]
    rw [reassoc_of% i₁, reassoc_of% i₂, i₃]
  · intro m n n' g x
    have i₁ := congrArg K.map (hφg m g x)
    have i₂ := heq m ((Bq.functor.map g).app x)
    have i₃ : m ⊴ᵣ E.map ((Bq.functor.map g).app x) ≫ (iso m n' x).inv =
        (iso m n x).inv ≫ (R.functor.map ((Bp.functor.obj m).map g)).app x := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (zn m g x).symm
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m n' x).hom ≫ (e₂' m _).hom ≫ (iso m n' x).inv =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom ≫ (iso m n x).inv) ≫ _
    simp only [Category.assoc]
    rw [reassoc_of% i₁, reassoc_of% i₂, i₃]
  · intro m n x x' h
    have i₁ := congrArg K.map (hφh m n h)
    have i₂ := heq m ((Bq.functor.obj n).map h)
    have i₃ : m ⊴ᵣ E.map ((Bq.functor.obj n).map h) ≫ (iso m n x').inv =
        (iso m n x).inv ≫ (R.functor.obj ((Bp.functor.obj m).obj n)).map h := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (zx m n h).symm
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m n x').hom ≫ (e₂' m _).hom ≫ (iso m n x').inv =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom ≫ (iso m n x).inv) ≫ _
    simp only [Category.assoc]
    rw [reassoc_of% i₁, reassoc_of% i₂, i₃]
  · intro m β n x
    let μ := μₗ (Bq.functor.flip.obj x) β n
    have i₁ : a₀.map ((bP.functor.map (Bp.balancing m β n).hom).app x) ≫
          (ψ m (β ⊙ₗ n) x).hom =
        (ψ (m ⊙ᵣ β) n x).hom ≫ (bQ.balancing m β ((Bq.functor.obj n).obj x)).hom ≫
          (bQ.functor.obj m).map μ := by
      have h : (bQ.functor.obj m).map (δₗ (Bq.functor.flip.obj x) β n) ≫
          (bQ.functor.obj m).map μ = 𝟙 _ :=
        ((bQ.functor.obj m).map_comp _ _).symm.trans
          ((congrArg (bQ.functor.obj m).map (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)).trans
            ((bQ.functor.obj m).map_id _))
      have h' := congrArg (· ≫ (bQ.functor.obj m).map μ) (ψβ m β n x)
      simp only [Category.assoc] at h'
      erw [h, Category.comp_id] at h'
      exact h'
    have i₂ := congrArg K.map i₁
    have i₃ := heq m μ
    have i₄ : K.map (bQ.balancing m β ((Bq.functor.obj n).obj x)).hom ≫
          (e₂' m (β ⊙ₗ (Bq.functor.obj n).obj x)).hom =
        (e₂' (m ⊙ᵣ β) ((Bq.functor.obj n).obj x)).hom ≫
          (αᵣ m β (E.obj ((Bq.functor.obj n).obj x))).inv ≫ m ⊴ᵣ μₗ E β _ := by
      rw [← reassoc_of% (heb m β ((Bq.functor.obj n).obj x)),
        ← MonoidalRightAction.actionHomRight_comp, Functor.LeftLinear.δₗ_comp_μₗ]
      simp
    have i₅ : (αᵣ m β (E.obj ((Bq.functor.obj n).obj x))).inv ≫ m ⊴ᵣ μₗ E β _ ≫
          m ⊴ᵣ E.map μ ≫ (iso m (β ⊙ₗ n) x).inv =
        (iso (m ⊙ᵣ β) n x).inv ≫ (R.functor.map (Bp.balancing m β n).hom).app x := by
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, Iso.eq_inv_comp, ← Category.assoc,
        ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
      exact (zb m β n x).symm
    simp only [Functor.map_comp] at i₂
    change K.map (a₀.map _) ≫ K.map (ψ m _ x).hom ≫ (e₂' m _).hom ≫ (iso m _ x).inv =
      (K.map (ψ (m ⊙ᵣ β) n x).hom ≫ (e₂' _ _).hom ≫ (iso (m ⊙ᵣ β) n x).inv) ≫ _
    simp only [Category.assoc]
    erw [reassoc_of% i₂]
    erw [reassoc_of% i₃]
    erw [reassoc_of% i₄]
    rw [i₅]
  · intro m n γ x
    have i₁ := congrArg K.map (ψγ m n γ x)
    have i₂ := heq m (Bq.balancing n γ x).hom
    have i₃ : m ⊴ᵣ E.map (Bq.balancing n γ x).hom ≫ (iso m n (γ ⊙ₗ x)).inv =
        (iso m (n ⊙ᵣ γ) x).inv ≫ (R.functor.map (δᵣ (Bp.functor.obj m) n γ)).app x ≫
          (R.balancing ((Bp.functor.obj m).obj n) γ x).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
      exact zc m n γ x
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m n (γ ⊙ₗ x)).hom ≫ (e₂' m _).hom ≫ (iso m n _).inv =
      (K.map (ψ m (n ⊙ᵣ γ) x).hom ≫ (e₂' m _).hom ≫ (iso m _ x).inv) ≫ _
    simp only [Functor.map_comp, Category.assoc] at i₁ ⊢
    rw [reassoc_of% i₁, reassoc_of% i₂, i₃]
  · intro c m n x
    let p := (Bp.functor.obj m).obj n
    let q := (Bq.functor.obj n).obj x
    have i₁ := congrArg K.map (ψl c m n x)
    have i₂ := δₗ_naturality_right K c (ψ m n x).hom
    have i₃ := hel c m q
    have i₄ : (middleAssocIso c m (E.obj q)).hom ≫ c ⊴ₗ (iso m n x).inv =
        (iso (c ⊙ₗ m) n x).inv ≫ (R.functor.map (δₗ (Bp.functor.flip.obj n) c m)).app x ≫
          δₗ (R.functor.flip.obj x) c p := by
      let A : c ⊙ₗ (R.functor.obj p).obj x ≅ c ⊙ₗ (m ⊙ᵣ E.obj q) :=
        ⟨c ⊴ₗ (iso m n x).hom, c ⊴ₗ (iso m n x).inv,
          MonoidalLeftAction.actionHomRight_hom_inv c (iso m n x),
          MonoidalLeftAction.actionHomRight_inv_hom c (iso m n x)⟩
      let L : c ⊙ₗ (R.functor.obj p).obj x ≅ (R.functor.obj (c ⊙ₗ p)).obj x := z.1.leftIso c p x
      have hzl : A ≪≫ (middleAssocIso c m (E.obj q)).symm =
          L ≪≫ ((R.functor.mapIso (Functor.LeftLinear.μₗIso (Bp.functor.flip.obj n) c m)).app x) ≪≫
            iso (c ⊙ₗ m) n x :=
        Iso.ext (zl c m n x)
      exact (congrArg Iso.inv hzl).trans (Category.assoc _ _ _)
    change K.map (a₀.map _) ≫ (K.map (δₗ a₀ c _) ≫ δₗ K c _) ≫
        c ⊴ₗ (K.map (ψ m n x).hom ≫ (e₂' m q).hom ≫ (iso m n x).inv) =
      (K.map (ψ (c ⊙ₗ m) n x).hom ≫ (e₂' _ q).hom ≫ (iso (c ⊙ₗ m) n x).inv) ≫ _
    simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp] at i₁ ⊢
    erw [← reassoc_of% i₂]
    erw [reassoc_of% i₁]
    erw [reassoc_of% i₃]
    rw [i₄]
  · intro m n x d
    let q := (Bq.functor.obj n).obj x
    have i₁ := congrArg K.map (ψr m n x d)
    have i₂ := δᵣ_naturality_left K (ψ m n x).hom d
    have i₃ := her m q d
    have i₄ := heq m (δᵣ (Bq.functor.obj n) x d)
    have i₅ : m ⊴ᵣ E.map (δᵣ (Bq.functor.obj n) x d) ≫ m ⊴ᵣ δᵣ E q d ≫
          (αᵣ m (E.obj q) d).hom ≫ (iso m n x).inv ⊵ᵣ d =
        (iso m n (x ⊙ᵣ d)).inv ≫ δᵣ (R.functor.obj ((Bp.functor.obj m).obj n)) x d := by
      let A : (R.functor.obj ((Bp.functor.obj m).obj n)).obj x ⊙ᵣ d ≅ (m ⊙ᵣ E.obj q) ⊙ᵣ d :=
        ⟨(iso m n x).hom ⊵ᵣ d, (iso m n x).inv ⊵ᵣ d,
          MonoidalRightAction.hom_inv_actionHomLeft (iso m n x) d,
          MonoidalRightAction.inv_hom_actionHomLeft (iso m n x) d⟩
      let e : E.obj q ⊗ d ≅ E.obj ((Bq.functor.obj n).obj (x ⊙ᵣ d)) :=
        Functor.RightLinear.μᵣIso E q d ≪≫
          E.mapIso (Functor.RightLinear.μᵣIso (Bq.functor.obj n) x d)
      let B : m ⊙ᵣ (E.obj q ⊗ d) ≅ m ⊙ᵣ E.obj ((Bq.functor.obj n).obj (x ⊙ᵣ d)) :=
        ⟨m ⊴ᵣ e.hom, m ⊴ᵣ e.inv, MonoidalRightAction.actionHomRight_hom_inv m e,
          MonoidalRightAction.actionHomRight_inv_hom m e⟩
      let Rt : (R.functor.obj ((Bp.functor.obj m).obj n)).obj x ⊙ᵣ d ≅
          (R.functor.obj ((Bp.functor.obj m).obj n)).obj (x ⊙ᵣ d) :=
        z.1.rightIso ((Bp.functor.obj m).obj n) x d
      have hzr : A ≪≫ (αᵣ m (E.obj q) d).symm ≪≫ B = Rt ≪≫ iso m n (x ⊙ᵣ d) :=
        Iso.ext (zr m n x d)
      rw [← MonoidalRightAction.actionHomRight_comp_assoc]
      exact ((Category.assoc _ _ _).symm.trans (congrArg Iso.inv hzr))
    change K.map (a₀.map _) ≫ (K.map (δᵣ a₀ _ d) ≫ δᵣ K _ d) ≫
        (K.map (ψ m n x).hom ≫ (e₂' m q).hom ≫ (iso m n x).inv) ⊵ᵣ d =
      (K.map (ψ m n (x ⊙ᵣ d)).hom ≫ (e₂' m _).hom ≫ (iso m n _).inv) ≫ _
    simp only [Functor.map_comp, Category.assoc, MonoidalRightAction.comp_actionHomLeft] at i₁ ⊢
    erw [← reassoc_of% i₂]
    erw [reassoc_of% i₁]
    erw [reassoc_of% i₃]
    erw [reassoc_of% i₄]
    rw [i₅]

/-- Along the unit, associativity and the counit the zigzag on `M` is the identity. -/
theorem nonempty_left_zigzag
    (z : Canon.BimoduleZigzagLeftData cMN.toOther cNM.toOther (FinBimodCat.toOtherFunctor η)
      (FinBimodCat.toOtherFunctor ε))
    {P Q : FinBimodCat k C D} (cP : FinBimodCat.Composite MN M P)
    (cQ : FinBimodCat.Composite M NM Q) {h₁ : M ⟶ P} {a : P ⟶ Q} {h₂ : Q ⟶ M}
    (hh₁ : FinBimodCat.Composite.IsInduced (FinBimodCat.Composite.leftUnit M) cP η (𝟙 M) h₁)
    (ha : TensorCat.IsAssociator cMN.functor cP.functor
      cNM.functor cQ.functor a)
    (hh₂ : FinBimodCat.Composite.IsInduced cQ (FinBimodCat.Composite.rightUnit M) (𝟙 M) ε h₂) :
    Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 M) := by
  obtain ⟨κ, ⟨κm, κx, κb⟩, κl, κr⟩ := exists_left_zigzag_comparison z cP cQ ha hh₂
  obtain ⟨e₁, en, eb, el, er⟩ := hh₁
  obtain ⟨-, -, -, -, -, -, -, tc, tm, tb, tl, tr⟩ := z.2.2.2
  let F := h₁.toFunctor
  let H := (a ≫ h₂).toFunctor
  let J : C.carrier ⥤ MN.carrier := η.toFunctor
  let : J.LeftLinear C.carrier := η.leftLinear
  let : J.RightLinear C.carrier := η.rightLinear
  let bP := cP.functor
  let R := TensorCat.BalancedFunctor.ofOther z.1.toBalancedFunctor
  let e₁' : ∀ (c : C.carrier) (m : M.carrier),
      F.obj (c ⊙ₗ m) ≅ (bP.functor.obj (J.obj c)).obj m := e₁
  let t : ∀ (c : C.carrier) (m : M.carrier),
      (R.functor.obj (J.obj c)).obj m ≅ c ⊙ₗ m := z.2.2.1
  refine IsInducedFunctor.nonempty_iso (F := 𝟙 (FinBimodCat.regular C)) (G := 𝟙 M)
    (b' := (FinBimodCat.Composite.leftUnit M).functor)
    (FinBimodCat.Composite.leftUnit M).isRelativeDeligneProduct M.isFiniteAbelian.abelian
    M.leftAction_bilinear.1 M.rightAction_bilinear.1
    M.leftAction_bilinear.1 M.rightAction_bilinear.1
    ⟨fun c m => H.mapIso (e₁' c m) ≪≫ κ (J.obj c) m ≪≫ t c m, ?_, ?_, ?_, ?_⟩
    (TensorCat.isInducedFunctor_id (FinBimodCat.Composite.leftUnit M).functor)
  · intro (c : C.carrier) (c' : C.carrier) m m' (f : c ⟶ c') g
    have i₁ := congrArg H.map (en f g)
    have i₂ := κx (J.obj c') g
    have i₃ := κm (J.map f) m
    have i₄ := tm c' g
    have i₅ := tc f m
    simp only [Functor.map_comp] at i₁
    change H.map (F.map (f ⊵ₗ m ≫ c' ⊴ₗ g)) ≫ H.map (e₁' c' m').hom ≫
        (κ (J.obj c') m').hom ≫ (t c' m').hom =
      (H.map (e₁' c m).hom ≫ (κ (J.obj c) m).hom ≫ (t c m).hom) ≫ f ⊵ₗ m ≫ c' ⊴ₗ g
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% i₁]
    erw [reassoc_of% i₂]
    erw [i₄]
    erw [reassoc_of% i₃]
    erw [reassoc_of% i₅]
    rfl
  · intro (c : C.carrier) (c' : C.carrier) m
    have i₁ : F.map (αₗ c c' m).hom ≫ (e₁' c (c' ⊙ₗ m)).hom =
        (e₁' (c ⊗ c') m).hom ≫ (bP.functor.map (δᵣ J c c')).app m ≫
          (bP.balancing (J.obj c) c' m).hom := by
      refine Eq.trans ?_ (eb c c' m)
      refine congrArg (F.map (αₗ c c' m).hom ≫ ·) ?_
      exact ((congrArg ((e₁' c (c' ⊙ₗ m)).hom ≫ ·)
        ((bP.functor.obj (J.obj c)).map_id _)).trans (Category.comp_id _)).symm
    have i₂ := congrArg H.map i₁
    have i₃ := κb (J.obj c) c' m
    have i₄ := κm (δᵣ J c c') m
    have i₅ : (R.functor.map (δᵣ J c c')).app m ≫ (R.balancing (J.obj c) c' m).hom ≫
        (t c (c' ⊙ₗ m)).hom = (t (c ⊗ c') m).hom ≫ (αₗ c c' m).hom := by
      have h : (R.functor.map (δᵣ J c c')).app m ≫ (R.functor.map (μᵣ J c c')).app m = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ]
        simp
      refine (congrArg ((R.functor.map (δᵣ J c c')).app m ≫ ·) (tb c c' m).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h).trans (Category.id_comp _))
    simp only [Functor.map_comp] at i₂
    change H.map (F.map (αₗ c c' m).hom) ≫ (H.map (e₁' c (c' ⊙ₗ m)).hom ≫
        (κ (J.obj c) (c' ⊙ₗ m)).hom ≫ (t c (c' ⊙ₗ m)).hom) ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ m) =
      (H.map (e₁' (c ⊗ c') m).hom ≫ (κ (J.obj (c ⊗ c')) m).hom ≫ (t (c ⊗ c') m).hom) ≫
        (𝟙 (c ⊗ c')) ⊵ₗ m ≫ (αₗ c c' m).hom
    simp only [MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.id_actionHomLeft,
      Category.comp_id, Category.id_comp, Category.assoc]
    erw [reassoc_of% i₂]
    erw [reassoc_of% i₃]
    erw [reassoc_of% i₄]
    exact congrArg (fun w => H.map _ ≫ (κ _ m).hom ≫ w) i₅
  · intro (c' : C.carrier) (c : C.carrier) m
    have i₁ := congrArg H.map (el c' c m)
    have i₂ := δₗ_naturality_right H c' (e₁' c m).hom
    have i₃ := κl c' (J.obj c) m
    have i₄ := κm (δₗ J c' c) m
    have i₅ : (R.functor.map (δₗ J c' c)).app m ≫ (z.1.leftIso c' (J.obj c) m).inv ≫
        c' ⊴ₗ (t c m).hom = (t (c' ⊗ c) m).hom ≫ (αₗ c' c m).hom := by
      have h : (R.functor.map (δₗ J c' c)).app m ≫ (R.functor.map (μₗ J c' c)).app m = 𝟙 _ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
        simp
      refine (congrArg (fun w => (R.functor.map (δₗ J c' c)).app m ≫
        (z.1.leftIso c' (J.obj c) m).inv ≫ w) (tl c' c m).symm).trans ?_
      refine (congrArg ((R.functor.map (δₗ J c' c)).app m ≫ ·)
        (Iso.inv_hom_id_assoc _ _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h).trans (Category.id_comp _))
    simp only [Functor.map_comp] at i₁
    change H.map (F.map (αₗ c' c m).hom) ≫
        (H.map (δₗ F c' (c ⊙ₗ m)) ≫ δₗ H c' (F.obj (c ⊙ₗ m))) ≫
          c' ⊴ₗ (H.map (e₁' c m).hom ≫ (κ (J.obj c) m).hom ≫ (t c m).hom) =
      (H.map (e₁' (c' ⊗ c) m).hom ≫ (κ (J.obj (c' ⊗ c)) m).hom ≫ (t (c' ⊗ c) m).hom) ≫
        (𝟙 (c' ⊗ c)) ⊵ₗ m ≫ (αₗ c' c m).hom
    simp only [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.id_comp, Category.assoc]
    erw [← reassoc_of% i₂]
    erw [reassoc_of% i₁]
    erw [reassoc_of% i₃]
    refine (congrArg (fun w => H.map _ ≫ H.map _ ≫ w) (Category.assoc _ _ _)).trans ?_
    erw [reassoc_of% i₄]
    exact congrArg (fun w => H.map _ ≫ (κ _ m).hom ≫ w) i₅
  · intro (c : C.carrier) m d
    have i₁ : F.map (middleAssocIso c m d).inv ≫ δᵣ F (c ⊙ₗ m) d ≫ (e₁' c m).hom ⊵ᵣ d =
        (e₁' c (m ⊙ᵣ d)).hom ≫ δᵣ (bP.functor.obj (J.obj c)) m d := by
      refine (er c m d).trans (congrArg ((e₁' c (m ⊙ᵣ d)).hom ≫ ·) ?_)
      exact (congrArg (· ≫ δᵣ (bP.functor.obj (J.obj c)) m d)
        ((bP.functor.obj (J.obj c)).map_id _)).trans (Category.id_comp _)
    have i₁' := congrArg H.map i₁
    have i₂ := δᵣ_naturality_left H (e₁' c m).hom d
    have i₃ := κr (J.obj c) m d
    have i₅ : (z.1.rightIso (J.obj c) m d).inv ≫ (t c m).hom ⊵ᵣ d =
        (t c (m ⊙ᵣ d)).hom ≫ (middleAssocIso c m d).inv := by
      refine (Iso.inv_comp_eq _).2 ?_
      refine ((congrArg (· ≫ (middleAssocIso c m d).inv) (tr c m d)).trans ?_).symm.trans
        (Category.assoc _ _ _)
      exact (Category.assoc _ _ _).trans ((congrArg ((t c m).hom ⊵ᵣ d ≫ ·)
        (middleAssocIso c m d).hom_inv_id).trans (Category.comp_id _))
    simp only [Functor.map_comp] at i₁'
    change H.map (F.map (middleAssocIso c m d).inv) ≫
        (H.map (δᵣ F (c ⊙ₗ m) d) ≫ δᵣ H (F.obj (c ⊙ₗ m)) d) ≫
          (H.map (e₁' c m).hom ≫ (κ (J.obj c) m).hom ≫ (t c m).hom) ⊵ᵣ d =
      (H.map (e₁' c (m ⊙ᵣ d)).hom ≫ (κ (J.obj c) (m ⊙ᵣ d)).hom ≫ (t c (m ⊙ᵣ d)).hom) ≫
        c ⊴ₗ 𝟙 (m ⊙ᵣ d) ≫ (middleAssocIso c m d).inv
    simp only [MonoidalLeftAction.actionHomRight_id, MonoidalRightAction.comp_actionHomLeft,
      Category.id_comp, Category.assoc]
    erw [← reassoc_of% i₂]
    erw [reassoc_of% i₁']
    erw [reassoc_of% i₃]
    refine (congrArg (H.map (e₁' c (m ⊙ᵣ d)).hom ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact congrArg
      (fun w => H.map (e₁' c (m ⊙ᵣ d)).hom ≫ (κ (J.obj c) (m ⊙ᵣ d)).hom ≫ w) i₅

end Published3.Links.FiniteAdjunctions
