import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.RightZigzag
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# The zigzag at the left adjoint, on generators

For bimodule categories `M : C → D` and `N : D → C`, a unit `η` into `M ⊠ N` and a counit `ε` out of
`N ⊠ M`, let the unit on the first factor, the associativity equivalence and the counit on the
second factor compose to the identity of `M`. The last two of these give a balanced functor out of
`(M ⊠ N, M)` that extends `(m ⊠ n, x) ↦ m ⊙ ε (n ⊠ x)`, and the isomorphism with the identity shows
that it sends `(η c, x)` to `c ⊙ x`. All twelve coherence laws of these comparisons hold.

## Main results

* `Published3.Links.BimoduleAdjunction.exists_bimoduleZigzagLeftData`: a zigzag at `M` isomorphic
  to the identity gives the comparisons on generators.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory (middleAssocIso)

open Canon.Bridge.PrTensorCells

universe u

namespace Published3.Links.BimoduleAdjunction

attribute [local instance] bimoduleCategory preservesFiniteColimits_tensorLeft_tens
  preservesFiniteColimits_tensorRight_tens tens_monoidalPreadditive tens_monoidalLinear

variable {k : Type u} [Field k] {C D : TensCat k} {M : BimodCatB C D} {N : BimodCatB D C}
  {MN : BimodCatB C C} {NM : BimodCatB D D} {cMN : BimodCatB.Composite M N MN}
  {cNM : BimodCatB.Composite N M NM} {η : BimodCatB.regular C ⟶ MN} {ε : NM ⟶ BimodCatB.regular D}
  {P Q : BimodCatB C D} {cP : BimodCatB.Composite MN M P} {cQ : BimodCatB.Composite M NM Q}
  {h₁ : M ⟶ P} {a : P ⟶ Q} {h₂ : Q ⟶ M}

/-- If the unit on the first factor, the associativity equivalence and the counit on the second
factor compose to the identity of `M`, the last two are a balanced functor with the comparisons and
the laws of a zigzag at `M`. -/
theorem exists_bimoduleZigzagLeftData
    (hh₁ : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofLeftAction M) cP η (𝟙 M) h₁)
    (ha : TensorCat.IsAssociator cMN.functor cP.functor cNM.functor cQ.functor a.toBimoduleFunctor)
    (hh₂ : BimodCatB.IsInducedFunctor cQ (BimodCatB.Composite.ofRightAction M) (𝟙 M) ε h₂)
    (θ : h₁ ≫ a ≫ h₂ ≅ 𝟙 M) :
    ∃ z : Canon.BimoduleZigzagLeftData (bimodComposite cMN) (bimodComposite cNM) (bimodHom η)
        (bimodHom ε), Canon.IsCocontinuousBilinear k z.1.toFunctor := by
  obtain ⟨-, -, -, -, ψ, ψn, ψβ, ψγ, ψl, ψr⟩ := ha
  obtain ⟨e₁, en₁, eb₁, el₁, er₁⟩ := hh₁
  obtain ⟨e₂, en, eb, el, er⟩ := hh₂
  let Bp := cMN.functor
  let Bq := cNM.functor
  let K := h₂.toBimoduleFunctor.toFunctor
  let a₀ := a.toBimoduleFunctor.toFunctor
  let F := h₁.toBimoduleFunctor.toFunctor
  let H := (a ≫ h₂).toBimoduleFunctor.toFunctor
  let bP := cP.functor
  let bQ := cQ.functor
  let E : NM.carrier ⥤ D.carrier := ε.toBimoduleFunctor.toFunctor
  let : E.LeftLinear D.carrier := ε.toBimoduleFunctor.leftLinear
  let : E.RightLinear D.carrier := ε.toBimoduleFunctor.rightLinear
  let J : C.carrier ⥤ MN.carrier := η.toBimoduleFunctor.toFunctor
  let : J.LeftLinear C.carrier := η.toBimoduleFunctor.leftLinear
  let : J.RightLinear C.carrier := η.toBimoduleFunctor.rightLinear
  let e₂' : ∀ (m : M.carrier) (q : NM.carrier),
      K.obj ((bQ.functor.obj m).obj q) ≅ m ⊙ᵣ E.obj q := e₂
  let e₁' : ∀ (c : C.carrier) (m : M.carrier),
      F.obj (c ⊙ₗ m) ≅ (bP.functor.obj (J.obj c)).obj m := e₁
  let t : ∀ m : M.carrier, H.obj (F.obj m) ≅ m := fun m =>
    ⟨θ.hom.1.app m, θ.inv.1.app m, congrArg (fun s => s.1.app m) θ.hom_inv_id,
      congrArg (fun s => s.1.app m) θ.inv_hom_id⟩
  let iso : ∀ (m : M.carrier) (n : N.carrier) (x : M.carrier),
      H.obj ((bP.functor.obj ((Bp.functor.obj m).obj n)).obj x) ≅
        m ⊙ᵣ E.obj ((Bq.functor.obj n).obj x) := fun m n x =>
    K.mapIso (ψ m n x) ≪≫ e₂' m ((Bq.functor.obj n).obj x)
  let triangle : ∀ (c : C.carrier) (m : M.carrier),
      H.obj ((bP.functor.obj (J.obj c)).obj m) ≅ c ⊙ₗ m := fun c m =>
    H.mapIso (e₁' c m).symm ≪≫ t (c ⊙ₗ m)
  have hψf : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : M.carrier),
      a₀.map ((bP.functor.map ((Bp.functor.map f).app n)).app x) ≫ (ψ m' n x).hom =
        (ψ m n x).hom ≫ (bQ.functor.map f).app ((Bq.functor.obj n).obj x) := fun f n x => by
    simpa using ψn f (𝟙 n) (𝟙 x)
  have hψg : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : M.carrier),
      a₀.map ((bP.functor.map ((Bp.functor.obj m).map g)).app x) ≫ (ψ m n' x).hom =
        (ψ m n x).hom ≫ (bQ.functor.obj m).map ((Bq.functor.map g).app x) := fun m _ _ g x => by
    simpa using ψn (𝟙 m) g (𝟙 x)
  have hψh : ∀ (m : M.carrier) (n : N.carrier) {x x' : M.carrier} (h : x ⟶ x'),
      a₀.map ((bP.functor.obj ((Bp.functor.obj m).obj n)).map h) ≫ (ψ m n x').hom =
        (ψ m n x).hom ≫ (bQ.functor.obj m).map ((Bq.functor.obj n).map h) :=
    fun m n _ _ h => by simpa using ψn (𝟙 m) (𝟙 n) h
  have hem : ∀ {m m' : M.carrier} (f : m ⟶ m') (q : NM.carrier),
      K.map ((bQ.functor.map f).app q) ≫ (e₂' m' q).hom = (e₂' m q).hom ≫ f ⊵ᵣ E.obj q := by
    intro m m' f q
    have h := en f (𝟙 q)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have heq : ∀ (m : M.carrier) {q q' : NM.carrier} (g : q ⟶ q'),
      K.map ((bQ.functor.obj m).map g) ≫ (e₂' m q').hom = (e₂' m q).hom ≫ m ⊴ᵣ E.map g := by
    intro m q q' g
    have h := en (𝟙 m) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  have z₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : M.carrier),
      H.map ((bP.functor.map ((Bp.functor.map f).app n)).app x) ≫ (iso m' n x).hom =
        (iso m n x).hom ≫ f ⊵ᵣ E.obj ((Bq.functor.obj n).obj x) := by
    intro m m' f n x
    have i₁ := congrArg K.map (hψf f n x)
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m' n x).hom ≫ (e₂' m' _).hom =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom) ≫ _
    rw [reassoc_of% i₁, hem, Category.assoc]
  have z₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : M.carrier),
      H.map ((bP.functor.map ((Bp.functor.obj m).map g)).app x) ≫ (iso m n' x).hom =
        (iso m n x).hom ≫ m ⊴ᵣ E.map ((Bq.functor.map g).app x) := by
    intro m n n' g x
    have i₁ := congrArg K.map (hψg m g x)
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m n' x).hom ≫ (e₂' m _).hom =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom) ≫ _
    rw [reassoc_of% i₁, heq, Category.assoc]
  have z₃ : ∀ (m : M.carrier) (n : N.carrier) {x x' : M.carrier} (h : x ⟶ x'),
      H.map ((bP.functor.obj ((Bp.functor.obj m).obj n)).map h) ≫ (iso m n x').hom =
        (iso m n x).hom ≫ m ⊴ᵣ E.map ((Bq.functor.obj n).map h) := by
    intro m n x x' h
    have i₁ := congrArg K.map (hψh m n h)
    simp only [Functor.map_comp] at i₁
    change K.map (a₀.map _) ≫ K.map (ψ m n x').hom ≫ (e₂' m _).hom =
      (K.map (ψ m n x).hom ≫ (e₂' m _).hom) ≫ _
    rw [reassoc_of% i₁, heq, Category.assoc]
  have heb : ∀ (m : M.carrier) (β : D.carrier) (q : NM.carrier),
      K.map (bQ.balancing m β q).hom ≫ (e₂' m (β ⊙ₗ q)).hom ≫ m ⊴ᵣ δₗ E β q =
        (e₂' (m ⊙ᵣ β) q).hom ≫ (αᵣ m β (E.obj q)).inv := by
    intro m β q
    refine (eb m β q).trans (congrArg ((e₂' (m ⊙ᵣ β) q).hom ≫ ·) ?_)
    change (𝟙 (m ⊙ᵣ β)) ⊵ᵣ E.obj q ≫ (αᵣ m β (E.obj q)).inv = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact Category.id_comp _
  have hel : ∀ (c : C.carrier) (m : M.carrier) (q : NM.carrier),
      K.map (δₗ (bQ.functor.flip.obj q) c m) ≫ δₗ K c ((bQ.functor.obj m).obj q) ≫
          c ⊴ₗ (e₂' m q).hom =
        (e₂' (c ⊙ₗ m) q).hom ≫ (middleAssocIso c m (E.obj q)).hom := by
    intro c m q
    refine (el c m q).trans (congrArg ((e₂' (c ⊙ₗ m) q).hom ≫ ·) ?_)
    change (𝟙 (c ⊙ₗ m)) ⊵ᵣ E.obj q ≫ (middleAssocIso c m (E.obj q)).hom = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact Category.id_comp _
  have her : ∀ (m : M.carrier) (q : NM.carrier) (d : D.carrier),
      K.map (δᵣ (bQ.functor.obj m) q d) ≫ δᵣ K ((bQ.functor.obj m).obj q) d ≫
          (e₂' m q).hom ⊵ᵣ d =
        (e₂' m (q ⊙ᵣ d)).hom ≫ m ⊴ᵣ δᵣ E q d ≫ (αᵣ m (E.obj q) d).hom :=
    fun m q d => er m q d
  have z₄ : ∀ (m : M.carrier) (β : D.carrier) (n : N.carrier) (x : M.carrier),
      H.map ((bP.functor.map (Bp.balancing m β n).hom).app x) ≫ (iso m (β ⊙ₗ n) x).hom =
        (iso (m ⊙ᵣ β) n x).hom ≫ (αᵣ m β (E.obj ((Bq.functor.obj n).obj x))).inv ≫
          m ⊴ᵣ (μₗ E β ((Bq.functor.obj n).obj x) ≫
            E.map (μₗ (Bq.functor.flip.obj x) β n)) := by
    intro m β n x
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
    simp only [Functor.map_comp] at i₂
    change K.map (a₀.map _) ≫ K.map (ψ m _ x).hom ≫ (e₂' m _).hom =
      (K.map (ψ (m ⊙ᵣ β) n x).hom ≫ (e₂' _ _).hom) ≫ _
    simp only [Category.assoc, MonoidalRightAction.actionHomRight_comp]
    erw [reassoc_of% i₂]
    erw [i₃]
    erw [reassoc_of% i₄]
  have z₅ : ∀ (m : M.carrier) (n : N.carrier) (γ : C.carrier) (x : M.carrier),
      (iso m (n ⊙ᵣ γ) x).hom ≫ m ⊴ᵣ E.map (Bq.balancing n γ x).hom =
        H.map ((bP.functor.map (δᵣ (Bp.functor.obj m) n γ)).app x) ≫
          H.map (bP.balancing ((Bp.functor.obj m).obj n) γ x).hom ≫
            (iso m n (γ ⊙ₗ x)).hom := by
    intro m n γ x
    have i₁ := congrArg K.map (ψγ m n γ x)
    have i₂ := heq m (Bq.balancing n γ x).hom
    change (K.map (ψ m (n ⊙ᵣ γ) x).hom ≫ (e₂' m _).hom) ≫ _ =
      K.map (a₀.map _) ≫ K.map (a₀.map _) ≫ K.map (ψ m n (γ ⊙ₗ x)).hom ≫ (e₂' m _).hom
    simp only [Functor.map_comp, Category.assoc] at i₁ ⊢
    rw [reassoc_of% i₁, i₂]
  have z₆ : ∀ (c : C.carrier) (m : M.carrier) (n : N.carrier) (x : M.carrier),
      c ⊴ₗ (iso m n x).hom ≫ (middleAssocIso c m (E.obj ((Bq.functor.obj n).obj x))).inv =
        (μₗ H c _ ≫ H.map (μₗ (bP.functor.flip.obj x) c ((Bp.functor.obj m).obj n))) ≫
          H.map ((bP.functor.map (μₗ (Bp.functor.flip.obj n) c m)).app x) ≫
            (iso (c ⊙ₗ m) n x).hom := by
    intro c m n x
    let p := (Bp.functor.obj m).obj n
    let q := (Bq.functor.obj n).obj x
    have i₁ := congrArg K.map (ψl c m n x)
    have i₂ := δₗ_naturality_right K c (ψ m n x).hom
    have i₃ := hel c m q
    let W : c ⊙ₗ H.obj ((bP.functor.obj p).obj x) ≅
        H.obj ((bP.functor.obj ((Bp.functor.obj (c ⊙ₗ m)).obj n)).obj x) :=
      (Functor.LeftLinear.μₗIso H c _ ≪≫
        H.mapIso (Functor.LeftLinear.μₗIso (bP.functor.flip.obj x) c p)) ≪≫
          H.mapIso
            ((bP.functor.mapIso (Functor.LeftLinear.μₗIso (Bp.functor.flip.obj n) c m)).app x)
    have i₄ : W.inv ≫ c ⊴ₗ (iso m n x).hom =
        (iso (c ⊙ₗ m) n x).hom ≫ (middleAssocIso c m (E.obj q)).hom := by
      change (K.map (a₀.map _) ≫ K.map (a₀.map _) ≫ K.map (δₗ a₀ c _) ≫ δₗ K c _) ≫
          c ⊴ₗ (K.map (ψ m n x).hom ≫ (e₂' m q).hom) =
        (K.map (ψ (c ⊙ₗ m) n x).hom ≫ (e₂' _ q).hom) ≫ _
      simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp] at i₁ ⊢
      erw [← reassoc_of% i₂]
      erw [reassoc_of% i₁]
      erw [i₃]
    rw [Iso.comp_inv_eq]
    rw [Iso.inv_comp_eq] at i₄
    refine i₄.trans ?_
    simp only [W, Iso.trans_hom, Category.assoc]
    rfl
  have z₇ : ∀ (m : M.carrier) (n : N.carrier) (x : M.carrier) (d : D.carrier),
      (iso m n x).hom ⊵ᵣ d ≫ (αᵣ m (E.obj ((Bq.functor.obj n).obj x)) d).inv ≫
          m ⊴ᵣ (μᵣ E ((Bq.functor.obj n).obj x) d ≫ E.map (μᵣ (Bq.functor.obj n) x d)) =
        (μᵣ H _ d ≫ H.map (μᵣ (bP.functor.obj ((Bp.functor.obj m).obj n)) x d)) ≫
          (iso m n (x ⊙ᵣ d)).hom := by
    intro m n x d
    let p := (Bp.functor.obj m).obj n
    let q := (Bq.functor.obj n).obj x
    have i₁ := congrArg K.map (ψr m n x d)
    have i₂ := δᵣ_naturality_left K (ψ m n x).hom d
    have i₃ := her m q d
    have i₄ := heq m (δᵣ (Bq.functor.obj n) x d)
    let W : H.obj ((bP.functor.obj p).obj x) ⊙ᵣ d ≅ H.obj ((bP.functor.obj p).obj (x ⊙ᵣ d)) :=
      Functor.RightLinear.μᵣIso H _ d ≪≫
        H.mapIso (Functor.RightLinear.μᵣIso (bP.functor.obj p) x d)
    let e : E.obj q ⊗ d ≅ E.obj ((Bq.functor.obj n).obj (x ⊙ᵣ d)) :=
      Functor.RightLinear.μᵣIso E q d ≪≫
        E.mapIso (Functor.RightLinear.μᵣIso (Bq.functor.obj n) x d)
    let V : (m ⊙ᵣ E.obj q) ⊙ᵣ d ≅ m ⊙ᵣ E.obj ((Bq.functor.obj n).obj (x ⊙ᵣ d)) :=
      (αᵣ m (E.obj q) d).symm ≪≫
        ⟨m ⊴ᵣ e.hom, m ⊴ᵣ e.inv, MonoidalRightAction.actionHomRight_hom_inv m e,
          MonoidalRightAction.actionHomRight_inv_hom m e⟩
    have i₅ : W.inv ≫ (iso m n x).hom ⊵ᵣ d = (iso m n (x ⊙ᵣ d)).hom ≫ V.inv := by
      change (K.map (a₀.map _) ≫ K.map (δᵣ a₀ _ d) ≫ δᵣ K _ d) ≫
          (K.map (ψ m n x).hom ≫ (e₂' m q).hom) ⊵ᵣ d =
        (K.map (ψ m n (x ⊙ᵣ d)).hom ≫ (e₂' m _).hom) ≫
          m ⊴ᵣ (E.map (δᵣ (Bq.functor.obj n) x d) ≫ δᵣ E q d) ≫ (αᵣ m (E.obj q) d).hom
      simp only [Functor.map_comp, Category.assoc, MonoidalRightAction.comp_actionHomLeft,
        MonoidalRightAction.actionHomRight_comp] at i₁ ⊢
      erw [← reassoc_of% i₂]
      erw [reassoc_of% i₁]
      erw [i₃]
      erw [reassoc_of% i₄]
    exact (Iso.eq_comp_inv V).1 (((Iso.inv_comp_eq W).1 i₅).trans (Category.assoc _ _ _).symm)
  have ht : ∀ {m m' : M.carrier} (f : m ⟶ m'),
      H.map (F.map f) ≫ (t m').hom = (t m).hom ≫ f := fun f => θ.hom.1.naturality f
  have htl : ∀ (c : C.carrier) (m : M.carrier),
      H.map (δₗ F c m) ≫ δₗ H c (F.obj m) ≫ c ⊴ₗ (t m).hom = (t (c ⊙ₗ m)).hom := fun c m =>
    (Category.assoc _ _ _).symm.trans ((θ.hom.2.1 c m).trans (Category.comp_id _))
  have htr : ∀ (m : M.carrier) (d : D.carrier),
      H.map (δᵣ F m d) ≫ δᵣ H (F.obj m) d ≫ (t m).hom ⊵ᵣ d = (t (m ⊙ᵣ d)).hom := fun m d =>
    (Category.assoc _ _ _).symm.trans ((θ.hom.2.2 m d).trans (Category.comp_id _))
  have z₈ : ∀ {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier),
      H.map ((bP.functor.map (J.map f)).app m) ≫ (triangle c' m).hom =
        (triangle c m).hom ≫ f ⊵ₗ m := by
    intro c c' f m
    have h : F.map (f ⊵ₗ m) ≫ (e₁' c' m).hom =
        (e₁' c m).hom ≫ (bP.functor.map (J.map f)).app m := by
      have h := en₁ f (𝟙 m)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h
    have h' : (bP.functor.map (J.map f)).app m ≫ (e₁' c' m).inv =
        (e₁' c m).inv ≫ F.map (f ⊵ₗ m) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    change H.map _ ≫ H.map (e₁' c' m).inv ≫ (t _).hom = (H.map (e₁' c m).inv ≫ (t _).hom) ≫ _
    rw [← Functor.map_comp_assoc, h', Functor.map_comp, Category.assoc, Category.assoc, ht]
  have z₉ : ∀ (c : C.carrier) {m m' : M.carrier} (f : m ⟶ m'),
      H.map ((bP.functor.obj (J.obj c)).map f) ≫ (triangle c m').hom =
        (triangle c m).hom ≫ c ⊴ₗ f := by
    intro c m m' f
    have h : F.map (c ⊴ₗ f) ≫ (e₁' c m').hom =
        (e₁' c m).hom ≫ (bP.functor.obj (J.obj c)).map f := by
      have h := en₁ (𝟙 c) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h
    have h' : (bP.functor.obj (J.obj c)).map f ≫ (e₁' c m').inv =
        (e₁' c m).inv ≫ F.map (c ⊴ₗ f) := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    change H.map _ ≫ H.map (e₁' c m').inv ≫ (t _).hom = (H.map (e₁' c m).inv ≫ (t _).hom) ≫ _
    rw [← Functor.map_comp_assoc, h', Functor.map_comp, Category.assoc, Category.assoc, ht]
  have z₁₀ : ∀ (c c' : C.carrier) (m : M.carrier),
      H.map ((bP.functor.map (μᵣ J c c')).app m) ≫ (triangle (c ⊗ c') m).hom ≫ (αₗ c c' m).hom =
        H.map (bP.balancing (J.obj c) c' m).hom ≫ (triangle c (c' ⊙ₗ m)).hom := by
    intro c c' m
    have h : F.map (αₗ c c' m).hom ≫ (e₁' c (c' ⊙ₗ m)).hom =
        (e₁' (c ⊗ c') m).hom ≫ (bP.functor.map (δᵣ J c c')).app m ≫
          (bP.balancing (J.obj c) c' m).hom := by
      refine Eq.trans ?_ (eb₁ c c' m)
      refine congrArg (F.map (αₗ c c' m).hom ≫ ·) ?_
      exact ((congrArg ((e₁' c (c' ⊙ₗ m)).hom ≫ ·)
        ((bP.functor.obj (J.obj c)).map_id _)).trans (Category.comp_id _)).symm
    have h₀ : (bP.functor.map (μᵣ J c c')).app m ≫ (bP.functor.map (δᵣ J c c')).app m = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ]
      simp
    have h' : (bP.functor.map (μᵣ J c c')).app m ≫ (e₁' (c ⊗ c') m).inv ≫ F.map (αₗ c c' m).hom =
        (bP.balancing (J.obj c) c' m).hom ≫ (e₁' c (c' ⊙ₗ m)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, Category.assoc, h,
        Iso.inv_hom_id_assoc, reassoc_of% h₀]
    change H.map _ ≫ (H.map (e₁' (c ⊗ c') m).inv ≫ (t _).hom) ≫ _ =
      H.map _ ≫ H.map (e₁' c (c' ⊙ₗ m)).inv ≫ (t _).hom
    rw [Category.assoc, ← ht, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      h', Functor.map_comp_assoc]
  have z₁₁ : ∀ (c' c : C.carrier) (m : M.carrier),
      (μₗ H c' _ ≫ H.map (μₗ (bP.functor.flip.obj m) c' (J.obj c))) ≫
          H.map ((bP.functor.map (μₗ J c' c)).app m) ≫
            (triangle (c' ⊗ c) m).hom ≫ (αₗ c' c m).hom =
        c' ⊴ₗ (triangle c m).hom := by
    intro c' c m
    have h : F.map (αₗ c' c m).hom ≫ δₗ F c' (c ⊙ₗ m) ≫ c' ⊴ₗ (e₁' c m).hom =
        (e₁' (c' ⊗ c) m).hom ≫ (bP.functor.map (δₗ J c' c)).app m ≫
          δₗ (bP.functor.flip.obj m) c' (J.obj c) :=
      el₁ c' c m
    let W : c' ⊙ₗ H.obj ((bP.functor.obj (J.obj c)).obj m) ≅
        H.obj ((bP.functor.obj (J.obj (c' ⊗ c))).obj m) :=
      (Functor.LeftLinear.μₗIso H c' _ ≪≫
        H.mapIso (Functor.LeftLinear.μₗIso (bP.functor.flip.obj m) c' (J.obj c))) ≪≫
          H.mapIso ((bP.functor.mapIso (Functor.LeftLinear.μₗIso J c' c)).app m)
    have h' : (bP.functor.map (δₗ J c' c)).app m ≫ δₗ (bP.functor.flip.obj m) c' (J.obj c) ≫
          c' ⊴ₗ (e₁' c m).inv =
        (e₁' (c' ⊗ c) m).inv ≫ F.map (αₗ c' c m).hom ≫ δₗ F c' (c ⊙ₗ m) := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h]
      simp
    have hW : W.inv ≫ c' ⊴ₗ (triangle c m).hom = (triangle (c' ⊗ c) m).hom ≫ (αₗ c' c m).hom := by
      change (H.map _ ≫ H.map _ ≫ δₗ H c' _) ≫ c' ⊴ₗ (H.map (e₁' c m).inv ≫ (t _).hom) =
        (H.map (e₁' (c' ⊗ c) m).inv ≫ (t _).hom) ≫ _
      have h₁ := congrArg H.map h'
      have h₂ := δₗ_naturality_right H c' (e₁' c m).inv
      simp only [Functor.map_comp] at h₁
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← ht]
      erw [← reassoc_of% h₂]
      erw [reassoc_of% h₁]
      rw [htl]
    refine (Category.assoc _ _ _).trans (((Iso.inv_comp_eq W).1 hW).trans ?_).symm
    simp only [W, Iso.trans_hom, Category.assoc]
    rfl
  have z₁₂ : ∀ (c : C.carrier) (m : M.carrier) (d : D.carrier),
      (μᵣ H _ d ≫ H.map (μᵣ (bP.functor.obj (J.obj c)) m d)) ≫ (triangle c (m ⊙ᵣ d)).hom =
        (triangle c m).hom ⊵ᵣ d ≫ (middleAssocIso c m d).hom := by
    intro c m d
    have h : F.map (middleAssocIso c m d).inv ≫ δᵣ F (c ⊙ₗ m) d ≫ (e₁' c m).hom ⊵ᵣ d =
        (e₁' c (m ⊙ᵣ d)).hom ≫ δᵣ (bP.functor.obj (J.obj c)) m d := by
      refine (er₁ c m d).trans (congrArg ((e₁' c (m ⊙ᵣ d)).hom ≫ ·) ?_)
      exact (congrArg (· ≫ δᵣ (bP.functor.obj (J.obj c)) m d)
        ((bP.functor.obj (J.obj c)).map_id _)).trans (Category.id_comp _)
    let W : H.obj ((bP.functor.obj (J.obj c)).obj m) ⊙ᵣ d ≅
        H.obj ((bP.functor.obj (J.obj c)).obj (m ⊙ᵣ d)) :=
      Functor.RightLinear.μᵣIso H _ d ≪≫
        H.mapIso (Functor.RightLinear.μᵣIso (bP.functor.obj (J.obj c)) m d)
    have h' : δᵣ (bP.functor.obj (J.obj c)) m d ≫ (e₁' c m).inv ⊵ᵣ d =
        (e₁' c (m ⊙ᵣ d)).inv ≫ F.map (middleAssocIso c m d).inv ≫ δᵣ F (c ⊙ₗ m) d := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h]
      simp
    have hW : W.inv ≫ (triangle c m).hom ⊵ᵣ d =
        (triangle c (m ⊙ᵣ d)).hom ≫ (middleAssocIso c m d).inv := by
      change (H.map _ ≫ δᵣ H _ d) ≫ (H.map (e₁' c m).inv ≫ (t _).hom) ⊵ᵣ d =
        (H.map (e₁' c (m ⊙ᵣ d)).inv ≫ (t _).hom) ≫ _
      have h₁ := congrArg H.map h'
      have h₂ := δᵣ_naturality_left H (e₁' c m).inv d
      simp only [Functor.map_comp] at h₁
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [← ht]
      erw [← reassoc_of% h₂]
      erw [reassoc_of% h₁]
      rw [htr]
    exact ((Iso.eq_comp_inv _).1 (((Iso.inv_comp_eq W).1 hW).trans
      (Category.assoc _ _ _).symm)).symm
  exact ⟨⟨(bimodComposite cP).postcomp (bimodHom (a ≫ h₂)), iso, triangle,
    z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈, z₉, z₁₀, z₁₁, z₁₂⟩,
    isCocontinuousBilinear_iff.1 (TensDual.isCocontinuousBilinear_comp
      cP.isRelativeDeligneKellyProduct.isCocontinuousBilinear
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom (a ≫ h₂)))⟩

end Published3.Links.BimoduleAdjunction
