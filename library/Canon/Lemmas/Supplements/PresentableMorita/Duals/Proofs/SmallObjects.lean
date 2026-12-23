import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.StrictCore
import Canon.Lemmas.Supplements.PresentableMorita.Duals.CellDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafAlgebras

/-!
# Algebras with points from algebras of pointed objects

An algebra has one point up to equivalence.  So an algebra whose diagram comes from one of pointed
objects is, as an algebra with points, the image of a composite algebra of pointed objects.

## Main results

* `Supplements.exists_pointedAlgebra`
* `Supplements.PointedMorita.exists_object`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V} {n : ℕ}

/-- **Algebras have points**: a diagram of an algebra is that of an algebra of pointed objects. -/
theorem exists_pointedAlgebra (hn : 0 < n) (hq : InfinityCat.IsSymmetricMonoidal q)
    (h : IsPointedObjects q q' U) {a : NDelta.{u} n ⟶ V} (ha : a ≫ q = NDelta.cut.{u} n) :
    ∃ b : NDelta.{u} n ⟶ V', b ≫ U = a := by
  obtain ⟨-, ⟨hU, -⟩, hfib, hall, e, -, he, -⟩ := h
  let z : (NDelta.{u} n) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let z' : (DeltaN.{u} n)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have hz' : Limits.IsInitial z' := Limits.IsInitial.ofUniqueHom
    (fun Y => (show Y.unop ⟶ z'.unop from fun k => SimplexCategory.const _ _ 0).op)
    (fun Y f => Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  have hz : IsStronglyInitial z := fun n σ hσ => nerve_boundary_extension_of_isInitial hz' n σ hσ
  have hv : q.app _ (a.app _ z) = NFin.pt 0 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) z).trans
      ((NDelta.cut_pt _).trans (congrArg NFin.pt ?_))
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl
  have ho : q.app _ (U.app _ (V'.δ 1 e)) = NFin.pt 0 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋0⦌)) _).trans ?_
    rw [SSet.δ_naturality_apply, he]
    exact (NFin.fold 0).src_eq
  obtain ⟨g, h₁, h₀, -⟩ := (hq.isFinalOver_of_app_eq_zero hv).exists_edge_lift
    (y := U.app _ (V'.δ 1 e)) (SSet.Edge.id (NFin.pt.{u} 0)).edge
    ((SSet.Edge.id _).src_eq.trans ho.symm) ((SSet.Edge.id _).tgt_eq.trans hv.symm)
  obtain ⟨f, -, hf, -⟩ := hfib.2 _ g h₁
  obtain ⟨b, hb, -⟩ := hz.exists_lift hfib hall a (V'.δ 0 f)
    (by rw [SSet.δ_naturality_apply, hf, h₀])
  exact ⟨b, hb⟩

/-- Algebras along a functor that keeps families and coCartesian edges. -/
theorem exists_algebraSections_comp (C D : SymmetricMonoidalInfinityCategory.{u})
    {H : C.total ⟶ D.total} (hH : H ≫ D.proj = C.proj)
    (hc : ∀ e, IsCoCartesianEdge C.proj e → IsCoCartesianEdge D.proj (H.app _ e)) (n : ℕ) :
    ∃ Ψ : (algebraSections C n : SSet.{u}) ⟶ (algebraSections D n : SSet.{u}),
      Ψ ≫ (algebraSections D n).ι = (algebraSections C n).ι ≫ (ihom _).map H := by
  refine ⟨mapsOverMap (A := {a | ∀ e, NDelta.IsInertEdge e →
      IsCoCartesianEdge C.proj (a.app (op ⦋1⦌) e)}) (A' := {a | ∀ e,
        NDelta.IsInertEdge e → IsCoCartesianEdge D.proj (a.app (op ⦋1⦌) e)}) (𝟙 _) H
          (Category.id_comp _) hH fun a ha e he => hc _ (ha e he), (mapsOverMap_ι ..).trans ?_⟩
  rw [ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The diagram of a face of a cell. -/
theorem cellDiagram_face {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (hf : SimplexCategory.const ⦋0⦌ _ 0 ≫ f (Fin.last n) = SimplexCategory.const ⦋0⦌ _ 0)
    (x : (((gammaAmbient V n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    cellDiagram ((((gammaAmbient V n).obj (1 : ℕ)).map f.op).app _ x) =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map f) ≫ cellDiagram x := by
  have h : (SSet.stdSimplex.{u}.map (f (Fin.last n))).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋0⦌ _ 0)) = SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ _ 0) := congrArg SSet.stdSimplex.objEquiv.symm hf
  rw [cellDiagram, cellDiagram, ← h]
  rfl

/-- The diagram of a degenerate cell is that of the algebra. -/
theorem cellDiagram_toZero (K : Fin (n + 1) → SimplexCategory)
    (x : (((gammaAmbient V n).obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌) :
    cellDiagram ((((gammaAmbient V n).obj (1 : ℕ)).map (toZero K).op).app _ x) =
      NDelta.overProj _ ≫ (homVertexEquiv _ _).symm ((algValue (𝟙 V) n _).app _ x) := by
  have h := congrArg (· ≫ cellDiagram x) (overProj_comp_toOver_zero.{u} n)
  refine (cellDiagram_face (toZero K) (SimplexCategory.isTerminalZero.hom_ext _ _) x).trans
    ((congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans h).trans
      (Category.id_comp _)).symm).trans ?_)
  rfl

/-- The diagram of the identity of an object is, up to equivalence, that of its algebra. -/
theorem areNaturallyEquivalent_cellDiagram_toZero
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (ι : A ⟶ gammaAmbient V n)
    (K : Fin (n + 1) → SimplexCategory) (x : ((A.obj (1 : ℕ)).obj (op (zeroIndex (n + 1)))) _⦋0⦌)
    {B : SSet.{u}} [SSet.Quasicategory B] {f : V ⟶ B} {a : NDelta.{u} n ⟶ B}
    (h : AreNaturallyEquivalent ((homVertexEquiv _ _).symm ((algValue (𝟙 V) n _).app _
      (((ι.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app _ x)) ≫ f) a) :
    AreNaturallyEquivalent (cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _
      (((A.obj (1 : ℕ)).map (toZero K).op).app _ x)) ≫ f) (NDelta.overProj _ ≫ a) := by
  have e : ((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌)
      (((A.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌) x) =
        (((gammaAmbient V n).obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
          (((ι.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((ι.app (1 : ℕ)).naturality (toZero K).op)
      (op ⦋0⦌)) x
  rw [e, cellDiagram_toZero, Category.assoc]
  exact h.comp_left _

variable {W X : SSet.{u}} {w : W ⟶ V} {r : X ⟶ NFin.{u}} {J : X ⟶ W}

/-- Points with the same image in a square are in one component. -/
theorem π₀_mk_eq_of_square {B C D E : SSet.{u}} {φ : B ⟶ C} {g : C ⟶ E} {v : B ⟶ D} {ψ : D ⟶ E}
    (e : φ ≫ g = v ≫ ψ) (hg : Function.Injective (SSet.mapπ₀ g)) {x : B _⦋0⦌} {y : C _⦋0⦌}
    {b : D _⦋0⦌} (hx : SSet.mapπ₀ v (SSet.π₀.mk x) = SSet.π₀.mk b)
    (hy : SSet.π₀.mk (g.app _ y) = SSet.π₀.mk (ψ.app _ b)) :
    SSet.π₀.mk (φ.app _ x) = SSet.π₀.mk y :=
  hg ((congrArg (SSet.mapπ₀ · (SSet.π₀.mk x)) e).trans ((SSet.mapπ₀_comp_apply v ψ _).trans
    ((congrArg (SSet.mapπ₀ ψ) hx).trans hy.symm)))

/-- The value of a composite. -/
theorem app_app_eq_of_comp_eq {B C D : SSet.{u}} {f : B ⟶ C} {g : C ⟶ D} {k : B ⟶ D} (e : f ≫ g = k)
    (z : B _⦋0⦌) : g.app _ (f.app _ z) = k.app _ z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) z

section Objects

variable (P : PointedMorita q w n) (h : IsPointing q w) (hr : InfinityCat.IsSymmetricMonoidal r)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {ι : A ⟶ gammaAmbient X n}
  {Φ : A ⟶ P.pointed} (hΦ : Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J n)
  {g : P.pointedFold.core ⟶ (InfinityCat.core
    (algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n : SSet.{u}) : SSet.{u})}
  (hgP : g ▷ _ ≫ algebraFamily _ n = P.values)
  {Ψ : (algebraSections ⟨X, r, hr⟩ n : SSet.{u}) ⟶
    (algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n : SSet.{u})}
  (hΨ : Ψ ≫ (algebraSections _ n).ι = (algebraSections _ n).ι ≫ (ihom _).map (J ≫ w))

include hgP in
/-- The algebra of an object of the algebras with points. -/
theorem PointedMorita.comp_algebraSections : g ≫ (InfinityCat.core _).ι ≫ (algebraSections _ n).ι =
    ((underlyingSegalCounit (n + 1)).app (P.pointed.obj (1 : ℕ))).app _ ≫
      (P.pointedι.app (1 : ℕ)).app _ ≫ algValue w n _ := by
  rw [whiskerRight_comp_algebraFamily] at hgP
  exact MonoidalClosed.uncurry_injective ((cancel_epi (β_ _ _).hom).1 hgP)

include hΦ hgP hΨ in
/-- The algebras with points that come from algebras of pointed objects, as algebras. -/
theorem PointedMorita.map_comp_algebras {v : (A.obj (1 : ℕ)).obj (op (zeroIndex (n + 1))) ⟶
      (InfinityCat.core (algebraSections ⟨X, r, hr⟩ n : SSet.{u}) : SSet.{u})}
    (hv : (ι.app (1 : ℕ)).app (op (zeroIndex (n + 1))) ≫ algValue (J ≫ w) n _ =
      v ≫ (InfinityCat.core _).ι ≫ (algebraSections _ n).ι ≫ (ihom _).map (J ≫ w)) :
    ((underlyingSegal (n + 1)).map (Φ.app (1 : ℕ))).app (op (zeroIndex (n + 1))) ≫ g =
      (((underlyingSegalCounit (n + 1)).app (A.obj (1 : ℕ))).app (op (zeroIndex (n + 1))) ≫ v) ≫
        coreMap Ψ := by
  refine (cancel_mono ((InfinityCat.core _).ι ≫ (algebraSections _ n).ι)).1 ?_
  have e₁ := NatTrans.congr_app ((underlyingSegalCounit (n + 1)).naturality (Φ.app (1 : ℕ)))
    (op (zeroIndex (n + 1)))
  have e₂ := NatTrans.congr_app (NatTrans.congr_app hΦ (1 : ℕ)) (op (zeroIndex (n + 1)))
  have e₃ := gammaAmbientMap_comp_algValue (w := J) w (zeroIndex (n + 1))
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (P.comp_algebraSections h hgP))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e₂).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e₃).trans hv))))) ?_)
  simp only [Category.assoc]
  rw [coreMap_ι_assoc, hΨ]

omit h in
/-- The diagrams of algebras in one component are naturally equivalent. -/
theorem areNaturallyEquivalent_of_core_algebraSections
    {b b' : (InfinityCat.core (algebraSections ⟨X, r, hr⟩ n : SSet.{u}) : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk b = SSet.π₀.mk b') :
    AreNaturallyEquivalent ((homVertexEquiv _ _).symm b.1.1)
      ((homVertexEquiv _ _).symm b'.1.1) := by
  have := hr.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration r
  have := quasicategory_algebraSections ⟨X, r, hr⟩ n
  have := kanComplex_core (algebraSections ⟨X, r, hr⟩ n : SSet.{u})
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _ h
  exact areNaturallyEquivalent_of_edge_core (ε.map (coreMap (algebraSections _ n).ι))

include h in
/-- The space of algebras with points is a Kan complex. -/
theorem PointedMorita.kanComplex_pointedFold_core : SSet.KanComplex P.pointedFold.core :=
  kanComplex_underlyingSegal_obj _ _ (fun K => by
    obtain ⟨_, _⟩ := P.fibration_forget h (1 : ℕ) K
    exact HomotopicalAlgebra.isFibrant_of_fibration ((P.forget.app (1 : ℕ)).app K)) _

include hΦ hgP hΨ in
/-- **The algebras with points that come from algebras of pointed objects** are the images of
composite algebras of pointed objects. -/
theorem PointedMorita.exists_object (hg : ∀ (D : SSet.{u}) (s : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric r s → HasGoodRelativeTensorProducts s)
    (kA : ∀ K, SSet.KanComplex ((A.obj (1 : ℕ)).obj K)) (hι : IsAlgGammaEmbedding r ι)
    (hgE : InfinityCat.IsEquivalence g)
    (b : (InfinityCat.core (algebraSections ⟨X, r, hr⟩ n : SSet.{u}) : SSet.{u}) _⦋0⦌)
    (y : P.pointedFold.core _⦋0⦌)
    (hy : SSet.π₀.mk (g.app _ y) = SSet.π₀.mk ((coreMap Ψ).app _ b)) :
    ∃ x : ((underlyingSegal (n + 1)).obj (A.obj (1 : ℕ))).Obj,
      AreNaturallyEquivalent ((homVertexEquiv _ _).symm ((algValue (𝟙 X) n _).app _
        (((ι.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app _
          ((((underlyingSegalCounit (n + 1)).app (A.obj (1 : ℕ))).app _).app _ x))))
        ((homVertexEquiv _ _).symm b.1.1) ∧
      SSet.π₀.mk ((((underlyingSegal (n + 1)).map (Φ.app (1 : ℕ))).app
        (op (zeroIndex (n + 1)))).app _ x) = SSet.π₀.mk y := by
  obtain ⟨v, hv, hvv⟩ := exists_isWeakEquivalence_core_algebraSections hr hg hι
    (K := zeroIndex (n + 1)) rfl
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_underlyingSegalCounit_app_zeroIndex _ _
    kA).comp hv).bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨x, rfl⟩ := x.mk_surjective
  have e := P.map_comp_algebras h hr hΦ hgP hΨ (hvv (J ≫ w))
  have e₁ := hvv (𝟙 X)
  rw [(ihom _).map_id, Category.comp_id] at e₁
  have := P.kanComplex_pointedFold_core h
  have := quasicategory_algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n
  have := kanComplex_core (algebraSections ⟨V, q, h.isSymmetricMonoidal⟩ n : SSet.{u})
  have e₂ := app_app_eq_of_comp_eq e₁
    ((((underlyingSegalCounit (n + 1)).app (A.obj (1 : ℕ))).app (op (zeroIndex (n + 1)))).app _ x)
  refine ⟨x, ?_, π₀_mk_eq_of_square e
    ((SSet.isEquivalence_iff_isWeakEquivalence g).1 hgE).bijective_mapπ₀.1 hx hy⟩
  rw [e₂]
  exact areNaturallyEquivalent_of_core_algebraSections hr (b := v.app _ _) hx

end Objects

end Supplements

end
