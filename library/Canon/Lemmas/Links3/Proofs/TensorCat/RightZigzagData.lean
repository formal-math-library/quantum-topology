import Canon.BraidedDualizability.BimoduleAdjunction.Proofs.RightZigzag
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PostcompBimoduleBalanced

/-!
# The zigzag at the right adjoint, on generators

For bimodule categories `M : C → D` and `N : D → C`, a unit `η` into `M ⊠ N` and a counit `ε` out of
`N ⊠ M`, let `G` be a functor from `N ⊠ (M ⊠ N)` to `N` that after the associativity equivalence
becomes the counit on the first factor, and after the unit on the second factor the identity of `N`.
Then `G` gives a balanced functor out of `(N, M ⊠ N)` that extends `(y, m ⊠ n) ↦ ε (y ⊠ m) ⊙ n` and
sends `(n, η c)` to `n ⊙ c`. All twelve coherence laws of these comparisons hold.

## Main results

* `Published3.Links.BimoduleAdjunction.exists_bimoduleZigzagRightData`: a zigzag at `N` isomorphic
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
  {P Q : BimodCatB D C} {cP : BimodCatB.Composite N MN P} {cQ : BimodCatB.Composite NM N Q}
  {h₁ : N ⟶ P} {a : Q ⟶ P} {h₂ : P ⟶ N}

/-- If a functor becomes the counit on the first factor after the associativity equivalence `a`, and
the identity of `N` after the unit on the second factor, it is a balanced functor with the
comparisons and the laws of a zigzag at `N`. -/
theorem exists_bimoduleZigzagRightData
    (hh₁ : BimodCatB.IsInducedFunctor (BimodCatB.Composite.ofRightAction N) cP (𝟙 N) η h₁)
    (ha : TensorCat.IsAssociator cNM.functor cQ.functor cMN.functor cP.functor a.toBimoduleFunctor)
    (hh₂ : BimodCatB.IsInducedFunctor cQ (BimodCatB.Composite.ofLeftAction N) ε (𝟙 N) (a ≫ h₂))
    (θ : h₁ ≫ h₂ ≅ 𝟙 N) :
    ∃ z : Canon.BimoduleZigzagRightData (bimodComposite cMN) (bimodComposite cNM) (bimodHom η)
        (bimodHom ε), Canon.IsCocontinuousBilinear k z.1.toFunctor := by
  obtain ⟨-, -, -, -, ψ, ψn, ψγ, ψδ, ψl, ψr⟩ := ha
  obtain ⟨e₁, en₁, eb₁, el₁, er₁⟩ := hh₁
  obtain ⟨e₂, en, eb, el, er⟩ := hh₂
  let Bp := cMN.functor
  let Bq := cNM.functor
  let H := h₂.toBimoduleFunctor.toFunctor
  let a₀ := a.toBimoduleFunctor.toFunctor
  let F := h₁.toBimoduleFunctor.toFunctor
  let bP := cP.functor
  let bQ := cQ.functor
  let E : NM.carrier ⥤ D.carrier := ε.toBimoduleFunctor.toFunctor
  let : E.LeftLinear D.carrier := ε.toBimoduleFunctor.leftLinear
  let : E.RightLinear D.carrier := ε.toBimoduleFunctor.rightLinear
  let J : C.carrier ⥤ MN.carrier := η.toBimoduleFunctor.toFunctor
  let : J.LeftLinear C.carrier := η.toBimoduleFunctor.leftLinear
  let : J.RightLinear C.carrier := η.toBimoduleFunctor.rightLinear
  let e₂' : ∀ (q : NM.carrier) (n : N.carrier),
      H.obj (a₀.obj ((bQ.functor.obj q).obj n)) ≅ E.obj q ⊙ₗ n := e₂
  let e₁' : ∀ (n : N.carrier) (c : C.carrier),
      F.obj (n ⊙ᵣ c) ≅ (bP.functor.obj n).obj (J.obj c) := e₁
  let t : ∀ n : N.carrier, H.obj (F.obj n) ≅ n := fun n =>
    ⟨θ.hom.1.app n, θ.inv.1.app n, congrArg (fun s => s.1.app n) θ.hom_inv_id,
      congrArg (fun s => s.1.app n) θ.inv_hom_id⟩
  let iso : ∀ (y : N.carrier) (m : M.carrier) (n : N.carrier),
      H.obj ((bP.functor.obj y).obj ((Bp.functor.obj m).obj n)) ≅
        E.obj ((Bq.functor.obj y).obj m) ⊙ₗ n := fun y m n =>
    H.mapIso (ψ y m n).symm ≪≫ e₂' ((Bq.functor.obj y).obj m) n
  let triangle : ∀ (n : N.carrier) (c : C.carrier),
      H.obj ((bP.functor.obj n).obj (J.obj c)) ≅ n ⊙ᵣ c := fun n c =>
    H.mapIso (e₁' n c).symm ≪≫ t (n ⊙ᵣ c)
  have hψf : ∀ {y y' : N.carrier} (f : y ⟶ y') (m : M.carrier) (n : N.carrier),
      (ψ y m n).inv ≫ a₀.map ((bQ.functor.map ((Bq.functor.map f).app m)).app n) =
        (bP.functor.map f).app ((Bp.functor.obj m).obj n) ≫ (ψ y' m n).inv := fun f m n =>
    (CommSq.horiz_inv ⟨by simpa using (ψn f (𝟙 m) (𝟙 n)).symm⟩).w
  have hψg : ∀ (y : N.carrier) {m m' : M.carrier} (g : m ⟶ m') (n : N.carrier),
      (ψ y m n).inv ≫ a₀.map ((bQ.functor.map ((Bq.functor.obj y).map g)).app n) =
        (bP.functor.obj y).map ((Bp.functor.map g).app n) ≫ (ψ y m' n).inv := fun y _ _ g n =>
    (CommSq.horiz_inv ⟨by simpa using (ψn (𝟙 y) g (𝟙 n)).symm⟩).w
  have hψh : ∀ (y : N.carrier) (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n'),
      (ψ y m n).inv ≫ a₀.map ((bQ.functor.obj ((Bq.functor.obj y).obj m)).map h) =
        (bP.functor.obj y).map ((Bp.functor.obj m).map h) ≫ (ψ y m n').inv := fun y m _ _ h =>
    (CommSq.horiz_inv ⟨by simpa using (ψn (𝟙 y) (𝟙 m) h).symm⟩).w
  have heq : ∀ {q q' : NM.carrier} (f : q ⟶ q') (n : N.carrier),
      H.map (a₀.map ((bQ.functor.map f).app n)) ≫ (e₂' q' n).hom =
        (e₂' q n).hom ≫ E.map f ⊵ₗ n := by
    intro q q' f n
    have h := en f (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  have hen : ∀ (q : NM.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      H.map (a₀.map ((bQ.functor.obj q).map g)) ≫ (e₂' q n').hom =
        (e₂' q n).hom ≫ E.obj q ⊴ₗ g := by
    intro q n n' g
    have h := en (𝟙 q) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  have z₁ : ∀ {y y' : N.carrier} (f : y ⟶ y') (m : M.carrier) (n : N.carrier),
      H.map ((bP.functor.map f).app ((Bp.functor.obj m).obj n)) ≫ (iso y' m n).hom =
        (iso y m n).hom ≫ E.map ((Bq.functor.map f).app m) ⊵ₗ n := by
    intro y y' f m n
    change H.map _ ≫ H.map (ψ y' m n).inv ≫ (e₂' _ n).hom =
      (H.map (ψ y m n).inv ≫ (e₂' _ n).hom) ≫ _
    have i := congrArg H.map (hψf f m n)
    simp only [Functor.map_comp] at i
    rw [← reassoc_of% i, heq, Category.assoc]
  have z₂ : ∀ (y : N.carrier) {m m' : M.carrier} (g : m ⟶ m') (n : N.carrier),
      H.map ((bP.functor.obj y).map ((Bp.functor.map g).app n)) ≫ (iso y m' n).hom =
        (iso y m n).hom ≫ E.map ((Bq.functor.obj y).map g) ⊵ₗ n := by
    intro y m m' g n
    change H.map _ ≫ H.map (ψ y m' n).inv ≫ (e₂' _ n).hom =
      (H.map (ψ y m n).inv ≫ (e₂' _ n).hom) ≫ _
    have i := congrArg H.map (hψg y g n)
    simp only [Functor.map_comp] at i
    rw [← reassoc_of% i, heq, Category.assoc]
  have z₃ : ∀ (y : N.carrier) (m : M.carrier) {n n' : N.carrier} (h : n ⟶ n'),
      H.map ((bP.functor.obj y).map ((Bp.functor.obj m).map h)) ≫ (iso y m n').hom =
        (iso y m n).hom ≫ E.obj ((Bq.functor.obj y).obj m) ⊴ₗ h := by
    intro y m n n' h
    change H.map _ ≫ H.map (ψ y m n').inv ≫ (e₂' _ n').hom =
      (H.map (ψ y m n).inv ≫ (e₂' _ n).hom) ≫ _
    have i := congrArg H.map (hψh y m h)
    simp only [Functor.map_comp] at i
    rw [← reassoc_of% i, hen, Category.assoc]
  have heb : ∀ (q : NM.carrier) (d : D.carrier) (n : N.carrier),
      H.map (a₀.map (bQ.balancing q d n).hom) ≫ (e₂' q (d ⊙ₗ n)).hom =
        (e₂' (q ⊙ᵣ d) n).hom ≫ δᵣ E q d ⊵ₗ n ≫ (αₗ (E.obj q) d n).hom := by
    intro q d n
    refine Eq.trans (congrArg (H.map (a₀.map (bQ.balancing q d n).hom) ≫ ·) ?_) (eb q d n)
    change (e₂' q (d ⊙ₗ n)).hom = (e₂' q (d ⊙ₗ n)).hom ≫ E.obj q ⊴ₗ 𝟙 (d ⊙ₗ n)
    rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  have hel : ∀ (d : D.carrier) (q : NM.carrier) (n : N.carrier),
      H.map (a₀.map (δₗ (bQ.functor.flip.obj n) d q)) ≫ H.map (δₗ a₀ d _) ≫ δₗ H d _ ≫
          d ⊴ₗ (e₂' q n).hom =
        (e₂' (d ⊙ₗ q) n).hom ≫ δₗ E d q ⊵ₗ n ≫ (αₗ d (E.obj q) n).hom := by
    intro d q n
    refine Eq.trans (congrArg (H.map (a₀.map (δₗ (bQ.functor.flip.obj n) d q)) ≫ ·) ?_) (el d q n)
    exact (Category.assoc _ _ _).symm
  have her : ∀ (q : NM.carrier) (n : N.carrier) (c : C.carrier),
      H.map (a₀.map (δᵣ (bQ.functor.obj q) n c)) ≫ H.map (δᵣ a₀ _ c) ≫ δᵣ H _ c ≫
          (e₂' q n).hom ⊵ᵣ c =
        (e₂' q (n ⊙ᵣ c)).hom ≫ (middleAssocIso (E.obj q) n c).inv := by
    intro q n c
    refine (congrArg (H.map (a₀.map (δᵣ (bQ.functor.obj q) n c)) ≫ ·)
      (Category.assoc _ _ _).symm).trans ((er q n c).trans
        (congrArg ((e₂' q (n ⊙ᵣ c)).hom ≫ ·) ?_))
    change E.obj q ⊴ₗ 𝟙 (n ⊙ᵣ c) ≫ _ = _
    rw [MonoidalLeftAction.actionHomRight_id]
    exact Category.id_comp _
  have z₄ : ∀ (y : N.carrier) (γ : C.carrier) (m : M.carrier) (n : N.carrier),
      (iso (y ⊙ᵣ γ) m n).hom ≫ E.map (Bq.balancing y γ m).hom ⊵ₗ n =
        H.map (bP.balancing y γ ((Bp.functor.obj m).obj n)).hom ≫
          H.map ((bP.functor.obj y).map (μₗ (Bp.functor.flip.obj n) γ m)) ≫
            (iso y (γ ⊙ₗ m) n).hom := by
    intro y γ m n
    let μ := μₗ (Bp.functor.flip.obj n) γ m
    have h₀ : (bP.functor.obj y).map (δₗ (Bp.functor.flip.obj n) γ m) ≫
        (bP.functor.obj y).map μ = 𝟙 _ :=
      ((bP.functor.obj y).map_comp _ _).symm.trans
        ((congrArg (bP.functor.obj y).map (Functor.LeftLinear.δₗ_comp_μₗ _ _ _)).trans
          ((bP.functor.obj y).map_id _))
    have h : (ψ (y ⊙ᵣ γ) m n).hom ≫ (bP.balancing y γ ((Bp.functor.obj m).obj n)).hom ≫
          (bP.functor.obj y).map μ =
        a₀.map ((bQ.functor.map (Bq.balancing y γ m).hom).app n) ≫ (ψ y (γ ⊙ₗ m) n).hom := by
      have h := congrArg (· ≫ (bP.functor.obj y).map μ) (ψγ y γ m n)
      simp only [Category.assoc] at h
      erw [h₀, Category.comp_id] at h
      exact h.symm
    have i := congrArg H.map (CommSq.horiz_inv ⟨h⟩).w
    simp only [Functor.map_comp] at i
    change (H.map (ψ (y ⊙ᵣ γ) m n).inv ≫ (e₂' _ n).hom) ≫ _ =
      H.map _ ≫ H.map _ ≫ H.map (ψ y (γ ⊙ₗ m) n).inv ≫ (e₂' _ n).hom
    rw [Category.assoc, ← heq, reassoc_of% i]
  have z₅ : ∀ (y : N.carrier) (m : M.carrier) (d : D.carrier) (n : N.carrier),
      H.map ((bP.functor.obj y).map (Bp.balancing m d n).hom) ≫ (iso y m (d ⊙ₗ n)).hom ≫
          (αₗ (E.obj ((Bq.functor.obj y).obj m)) d n).inv ≫
            (μᵣ E ((Bq.functor.obj y).obj m) d ≫ E.map (μᵣ (Bq.functor.obj y) m d)) ⊵ₗ n =
        (iso y (m ⊙ᵣ d) n).hom := by
    intro y m d n
    let q := (Bq.functor.obj y).obj m
    let e : E.obj q ⊗ d ≅ E.obj ((Bq.functor.obj y).obj (m ⊙ᵣ d)) :=
      Functor.RightLinear.μᵣIso E q d ≪≫
        E.mapIso (Functor.RightLinear.μᵣIso (Bq.functor.obj y) m d)
    let V : E.obj q ⊙ₗ (d ⊙ₗ n) ≅ E.obj ((Bq.functor.obj y).obj (m ⊙ᵣ d)) ⊙ₗ n :=
      (αₗ (E.obj q) d n).symm ≪≫
        ⟨e.hom ⊵ₗ n, e.inv ⊵ₗ n, MonoidalLeftAction.hom_inv_actionHomLeft e n,
          MonoidalLeftAction.inv_hom_actionHomLeft e n⟩
    have i := congrArg H.map (CommSq.horiz_inv ⟨(ψδ y m d n).symm⟩).w
    have h : H.map ((bP.functor.obj y).map (Bp.balancing m d n).hom) ≫ (iso y m (d ⊙ₗ n)).hom =
        (iso y (m ⊙ᵣ d) n).hom ≫ V.inv := by
      change H.map _ ≫ H.map (ψ y m (d ⊙ₗ n)).inv ≫ (e₂' _ _).hom =
        (H.map (ψ y (m ⊙ᵣ d) n).inv ≫ (e₂' _ n).hom) ≫
          (E.map (δᵣ (Bq.functor.obj y) m d) ≫ δᵣ E q d) ⊵ₗ n ≫ (αₗ (E.obj q) d n).hom
      simp only [Functor.map_comp] at i
      rw [← reassoc_of% i, heb, reassoc_of% heq]
      simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
      rfl
    exact (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv V).1 h)
  have z₆ : ∀ (d : D.carrier) (y : N.carrier) (m : M.carrier) (n : N.carrier),
      d ⊴ₗ (iso y m n).hom ≫ (αₗ d (E.obj ((Bq.functor.obj y).obj m)) n).inv ≫
          (μₗ E d ((Bq.functor.obj y).obj m) ≫ E.map (μₗ (Bq.functor.flip.obj m) d y)) ⊵ₗ n =
        (μₗ H d _ ≫ H.map (μₗ (bP.functor.flip.obj ((Bp.functor.obj m).obj n)) d y)) ≫
          (iso (d ⊙ₗ y) m n).hom := by
    intro d y m n
    let q := (Bq.functor.obj y).obj m
    let p := (Bp.functor.obj m).obj n
    let W : d ⊙ₗ H.obj ((bP.functor.obj y).obj p) ≅ H.obj ((bP.functor.obj (d ⊙ₗ y)).obj p) :=
      Functor.LeftLinear.μₗIso H d _ ≪≫
        H.mapIso (Functor.LeftLinear.μₗIso (bP.functor.flip.obj p) d y)
    let e : d ⊗ E.obj q ≅ E.obj ((Bq.functor.obj (d ⊙ₗ y)).obj m) :=
      Functor.LeftLinear.μₗIso E d q ≪≫
        E.mapIso (Functor.LeftLinear.μₗIso (Bq.functor.flip.obj m) d y)
    let V : d ⊙ₗ (E.obj q ⊙ₗ n) ≅ E.obj ((Bq.functor.obj (d ⊙ₗ y)).obj m) ⊙ₗ n :=
      (αₗ d (E.obj q) n).symm ≪≫
        ⟨e.hom ⊵ₗ n, e.inv ⊵ₗ n, MonoidalLeftAction.hom_inv_actionHomLeft e n,
          MonoidalLeftAction.inv_hom_actionHomLeft e n⟩
    have h : W.inv ≫ d ⊴ₗ (iso y m n).hom = (iso (d ⊙ₗ y) m n).hom ≫ V.inv := by
      change (H.map _ ≫ δₗ H d _) ≫ d ⊴ₗ (H.map (ψ y m n).inv ≫ (e₂' q n).hom) =
        (H.map (ψ (d ⊙ₗ y) m n).inv ≫ (e₂' _ n).hom) ≫
          (E.map (δₗ (Bq.functor.flip.obj m) d y) ≫ δₗ E d q) ⊵ₗ n ≫ (αₗ d (E.obj q) n).hom
      have h₀ : δₗ (bP.functor.flip.obj p) d y ≫ d ⊴ₗ (ψ y m n).inv =
          (ψ (d ⊙ₗ y) m n).inv ≫ a₀.map ((bQ.functor.map (δₗ (Bq.functor.flip.obj m) d y)).app n) ≫
            a₀.map (δₗ (bQ.functor.flip.obj n) d q) ≫ δₗ a₀ d _ := by
        have h := ψl d y m n
        rw [Functor.map_comp, Category.assoc] at h
        rw [Iso.eq_inv_comp, ← reassoc_of% h]
        simp
        rfl
      have i₁ := congrArg H.map h₀
      have i₂ := δₗ_naturality_right H d (ψ y m n).inv
      simp only [Functor.map_comp] at i₁
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
        MonoidalLeftAction.comp_actionHomLeft]
      erw [← reassoc_of% i₂]
      erw [reassoc_of% i₁]
      erw [hel]
      erw [reassoc_of% heq]
      rfl
    exact (Iso.eq_comp_inv V).1 (((Iso.inv_comp_eq W).1 h).trans (Category.assoc _ _ _).symm)
  have z₇ : ∀ (y : N.carrier) (m : M.carrier) (n : N.carrier) (c : C.carrier),
      (iso y m n).hom ⊵ᵣ c ≫ (middleAssocIso (E.obj ((Bq.functor.obj y).obj m)) n c).hom =
        (μᵣ H _ c ≫ H.map (μᵣ (bP.functor.obj y) ((Bp.functor.obj m).obj n) c)) ≫
          H.map ((bP.functor.obj y).map (μᵣ (Bp.functor.obj m) n c)) ≫
            (iso y m (n ⊙ᵣ c)).hom := by
    intro y m n c
    let q := (Bq.functor.obj y).obj m
    let p := (Bp.functor.obj m).obj n
    let W : H.obj ((bP.functor.obj y).obj p) ⊙ᵣ c ≅
        H.obj ((bP.functor.obj y).obj ((Bp.functor.obj m).obj (n ⊙ᵣ c))) :=
      (Functor.RightLinear.μᵣIso H _ c ≪≫
        H.mapIso (Functor.RightLinear.μᵣIso (bP.functor.obj y) p c)) ≪≫
          H.mapIso ((bP.functor.obj y).mapIso (Functor.RightLinear.μᵣIso (Bp.functor.obj m) n c))
    have h : W.inv ≫ (iso y m n).hom ⊵ᵣ c =
        (iso y m (n ⊙ᵣ c)).hom ≫ (middleAssocIso (E.obj q) n c).inv := by
      change (H.map _ ≫ H.map _ ≫ δᵣ H _ c) ≫ (H.map (ψ y m n).inv ≫ (e₂' q n).hom) ⊵ᵣ c =
        (H.map (ψ y m (n ⊙ᵣ c)).inv ≫ (e₂' q _).hom) ≫ _
      have h₀ : (bP.functor.obj y).map (δᵣ (Bp.functor.obj m) n c) ≫ δᵣ (bP.functor.obj y) p c ≫
            (ψ y m n).inv ⊵ᵣ c =
          (ψ y m (n ⊙ᵣ c)).inv ≫ a₀.map (δᵣ (bQ.functor.obj q) n c) ≫ δᵣ a₀ _ c := by
        have h := ψr y m n c
        rw [Iso.eq_inv_comp, ← reassoc_of% h]
        simp
        rfl
      have i₁ := congrArg H.map h₀
      have i₂ := δᵣ_naturality_left H (ψ y m n).inv c
      simp only [Functor.map_comp] at i₁
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      erw [← reassoc_of% i₂]
      erw [reassoc_of% i₁]
      rw [her]
    refine (Iso.eq_comp_inv _).1 (((Iso.inv_comp_eq W).1 h).trans ?_)
    simp only [W, Iso.trans_hom, Category.assoc]
    rfl
  have ht : ∀ {n n' : N.carrier} (f : n ⟶ n'),
      H.map (F.map f) ≫ (t n').hom = (t n).hom ≫ f := fun f => θ.hom.1.naturality f
  have htl : ∀ (d : D.carrier) (n : N.carrier),
      H.map (δₗ F d n) ≫ δₗ H d (F.obj n) ≫ d ⊴ₗ (t n).hom = (t (d ⊙ₗ n)).hom := fun d n =>
    (Category.assoc _ _ _).symm.trans ((θ.hom.2.1 d n).trans (Category.comp_id _))
  have htr : ∀ (n : N.carrier) (c : C.carrier),
      H.map (δᵣ F n c) ≫ δᵣ H (F.obj n) c ≫ (t n).hom ⊵ᵣ c = (t (n ⊙ᵣ c)).hom := fun n c =>
    (Category.assoc _ _ _).symm.trans ((θ.hom.2.2 n c).trans (Category.comp_id _))
  have z₈ : ∀ {n n' : N.carrier} (f : n ⟶ n') (c : C.carrier),
      H.map ((bP.functor.map f).app (J.obj c)) ≫ (triangle n' c).hom =
        (triangle n c).hom ≫ f ⊵ᵣ c := by
    intro n n' f c
    have h : (e₁' n c).hom ≫ (bP.functor.map f).app (J.obj c) =
        F.map (f ⊵ᵣ c) ≫ (e₁' n' c).hom := by
      have h := en₁ f (𝟙 c)
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h.symm
    have i := congrArg H.map (CommSq.horiz_inv ⟨h⟩).w
    simp only [Functor.map_comp] at i
    change H.map _ ≫ H.map (e₁' n' c).inv ≫ (t _).hom = (H.map (e₁' n c).inv ≫ (t _).hom) ≫ _
    rw [← reassoc_of% i, ht, Category.assoc]
  have z₉ : ∀ (n : N.carrier) {c c' : C.carrier} (f : c ⟶ c'),
      H.map ((bP.functor.obj n).map (J.map f)) ≫ (triangle n c').hom =
        (triangle n c).hom ≫ n ⊴ᵣ f := by
    intro n c c' f
    have h : (e₁' n c).hom ≫ (bP.functor.obj n).map (J.map f) =
        F.map (n ⊴ᵣ f) ≫ (e₁' n c').hom := by
      have h := en₁ (𝟙 n) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h.symm
    have i := congrArg H.map (CommSq.horiz_inv ⟨h⟩).w
    simp only [Functor.map_comp] at i
    change H.map _ ≫ H.map (e₁' n c').inv ≫ (t _).hom = (H.map (e₁' n c).inv ≫ (t _).hom) ≫ _
    rw [← reassoc_of% i, ht, Category.assoc]
  have z₁₀ : ∀ (n : N.carrier) (c' c : C.carrier),
      H.map (bP.balancing n c' (J.obj c)).hom ≫ H.map ((bP.functor.obj n).map (μₗ J c' c)) ≫
          (triangle n (c' ⊗ c)).hom ≫ (αᵣ n c' c).hom =
        (triangle (n ⊙ᵣ c') c).hom := by
    intro n c' c
    have h : (e₁' (n ⊙ᵣ c') c).hom ≫ (bP.balancing n c' (J.obj c)).hom ≫
          (bP.functor.obj n).map (μₗ J c' c) =
        F.map (αᵣ n c' c).inv ≫ (e₁' n (c' ⊗ c)).hom := by
      have h : F.map (αᵣ n c' c).inv ≫ (e₁' n (c' ⊗ c)).hom ≫
            (bP.functor.obj n).map (δₗ J c' c) =
          (e₁' (n ⊙ᵣ c') c).hom ≫ (bP.functor.map (𝟙 (n ⊙ᵣ c'))).app _ ≫
            (bP.balancing n c' (J.obj c)).hom :=
        eb₁ n c' c
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      erw [← reassoc_of% h, ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have i := congrArg H.map (CommSq.horiz_inv ⟨h⟩).w
    simp only [Functor.map_comp] at i
    change H.map _ ≫ H.map _ ≫ (H.map (e₁' n (c' ⊗ c)).inv ≫ (t _).hom) ≫ _ =
      H.map (e₁' (n ⊙ᵣ c') c).inv ≫ (t _).hom
    simp only [Category.assoc] at i ⊢
    rw [← reassoc_of% i, reassoc_of% ht, Iso.inv_hom_id, Category.comp_id]
  have z₁₁ : ∀ (d : D.carrier) (n : N.carrier) (c : C.carrier),
      (μₗ H d _ ≫ H.map (μₗ (bP.functor.flip.obj (J.obj c)) d n)) ≫ (triangle (d ⊙ₗ n) c).hom =
        d ⊴ₗ (triangle n c).hom ≫ (middleAssocIso d n c).inv := by
    intro d n c
    let W : d ⊙ₗ H.obj ((bP.functor.obj n).obj (J.obj c)) ≅
        H.obj ((bP.functor.obj (d ⊙ₗ n)).obj (J.obj c)) :=
      Functor.LeftLinear.μₗIso H d _ ≪≫
        H.mapIso (Functor.LeftLinear.μₗIso (bP.functor.flip.obj (J.obj c)) d n)
    have h : F.map (middleAssocIso d n c).hom ≫ δₗ F d (n ⊙ᵣ c) ≫ d ⊴ₗ (e₁' n c).hom =
        (e₁' (d ⊙ₗ n) c).hom ≫ δₗ (bP.functor.flip.obj (J.obj c)) d n := by
      refine (el₁ d n c).trans (congrArg ((e₁' (d ⊙ₗ n) c).hom ≫ ·) ?_)
      change (bP.functor.map (𝟙 (d ⊙ₗ n))).app _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact Category.id_comp _
    have h' : δₗ (bP.functor.flip.obj (J.obj c)) d n ≫ d ⊴ₗ (e₁' n c).inv =
        (e₁' (d ⊙ₗ n) c).inv ≫ F.map (middleAssocIso d n c).hom ≫ δₗ F d (n ⊙ᵣ c) := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h]
      simp
    have hW : W.inv ≫ d ⊴ₗ (triangle n c).hom =
        (triangle (d ⊙ₗ n) c).hom ≫ (middleAssocIso d n c).hom := by
      change (H.map _ ≫ δₗ H d _) ≫ d ⊴ₗ (H.map (e₁' n c).inv ≫ (t _).hom) =
        (H.map (e₁' (d ⊙ₗ n) c).inv ≫ (t _).hom) ≫ _
      have h₁ := congrArg H.map h'
      have h₂ := δₗ_naturality_right H d (e₁' n c).inv
      simp only [Functor.map_comp] at h₁
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← ht]
      erw [← reassoc_of% h₂]
      erw [reassoc_of% h₁]
      rw [htl]
    exact ((Iso.comp_inv_eq _).2 (((Iso.inv_comp_eq W).1 hW).trans
      (Category.assoc _ _ _).symm)).symm
  have z₁₂ : ∀ (n : N.carrier) (c c' : C.carrier),
      (μᵣ H _ c' ≫ H.map (μᵣ (bP.functor.obj n) (J.obj c) c')) ≫
          H.map ((bP.functor.obj n).map (μᵣ J c c')) ≫
            (triangle n (c ⊗ c')).hom ≫ (αᵣ n c c').hom =
        (triangle n c).hom ⊵ᵣ c' := by
    intro n c c'
    let W : H.obj ((bP.functor.obj n).obj (J.obj c)) ⊙ᵣ c' ≅
        H.obj ((bP.functor.obj n).obj (J.obj (c ⊗ c'))) :=
      (Functor.RightLinear.μᵣIso H _ c' ≪≫
        H.mapIso (Functor.RightLinear.μᵣIso (bP.functor.obj n) (J.obj c) c')) ≪≫
          H.mapIso ((bP.functor.obj n).mapIso (Functor.RightLinear.μᵣIso J c c'))
    have h : F.map (αᵣ n c c').hom ≫ δᵣ F (n ⊙ᵣ c) c' ≫ (e₁' n c).hom ⊵ᵣ c' =
        (e₁' n (c ⊗ c')).hom ≫ (bP.functor.obj n).map (δᵣ J c c') ≫
          δᵣ (bP.functor.obj n) (J.obj c) c' :=
      er₁ n c c'
    have h' : (bP.functor.obj n).map (δᵣ J c c') ≫ δᵣ (bP.functor.obj n) (J.obj c) c' ≫
          (e₁' n c).inv ⊵ᵣ c' =
        (e₁' n (c ⊗ c')).inv ≫ F.map (αᵣ n c c').hom ≫ δᵣ F (n ⊙ᵣ c) c' := by
      rw [Iso.eq_inv_comp, ← reassoc_of% h]
      simp
    have hW : W.inv ≫ (triangle n c).hom ⊵ᵣ c' =
        (triangle n (c ⊗ c')).hom ≫ (αᵣ n c c').hom := by
      change (H.map _ ≫ H.map _ ≫ δᵣ H _ c') ≫ (H.map (e₁' n c).inv ≫ (t _).hom) ⊵ᵣ c' =
        (H.map (e₁' n (c ⊗ c')).inv ≫ (t _).hom) ≫ _
      have h₁ := congrArg H.map h'
      have h₂ := δᵣ_naturality_left H (e₁' n c).inv c'
      simp only [Functor.map_comp] at h₁
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [← ht]
      erw [← reassoc_of% h₂]
      erw [reassoc_of% h₁]
      rw [htr]
    refine (Category.assoc _ _ _).trans (((Iso.inv_comp_eq W).1 hW).trans ?_).symm
    simp only [W, Iso.trans_hom, Category.assoc]
    rfl
  exact ⟨⟨(bimodComposite cP).postcomp (bimodHom h₂), iso, triangle,
    z₁, z₂, z₃, z₄, z₅, z₆, z₇, z₈, z₉, z₁₀, z₁₁, z₁₂⟩,
    isCocontinuousBilinear_iff.1 (TensDual.isCocontinuousBilinear_comp
      cP.isRelativeDeligneKellyProduct.isCocontinuousBilinear
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom h₂))⟩

end Published3.Links.BimoduleAdjunction
