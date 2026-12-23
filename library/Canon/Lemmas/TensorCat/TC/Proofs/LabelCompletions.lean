import Canon.Bridge.Proofs.PointedMorita.FlagCompletion
import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.TensorCat.TC.Labels

/-!
# Labels and the choice of the composite algebras

The labels of the 3-category of finite tensor categories are read off a completion of a part of the
composite algebras.  They do not depend on the functor of composite algebras that is chosen.

## Main results

* `ComparisonTheorems.TCPresentation.exists_hom_cellPart`: maps between parts on given objects and
  1-morphisms.
* `ComparisonTheorems.TCPresentation.IsLabelledTC.exists_completion`: the same labels, read off any
  functor of composite algebras.
-/

universe u w

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace ComparisonTheorems.TCPresentation

/-- A map that respects given classes of objects and of 1-morphisms restricts to the parts on
them. -/
theorem exists_hom_cellPart {n : ℕ} {B A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Q₀ : ((B.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop}
    {Q₁ : ((B.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop}
    {P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop}
    {P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop}
    (F : B ⟶ A) (h₀ : ∀ x, Q₀ x → P₀ (((F.app (1 : ℕ)).app _).app _ x))
    (h₁ : ∀ x, Q₁ x → P₁ (((F.app (1 : ℕ)).app _).app _ x)) :
    ∃ G : cellPart B Q₀ Q₁ ⟶ cellPart A P₀ P₁,
      G ≫ cellPart.inclusion A P₀ P₁ = cellPart.inclusion B Q₀ Q₁ ≫ F := by
  have hle k m : SSet.Subcomplex.range ((cellPart.level B Q₀ Q₁ k m).ι ≫ (F.app k).app m) ≤
      cellPart.level A P₀ P₁ k m := by
    rintro Δ _ ⟨s, rfl⟩ φ v
    have e {i : Fin n → SimplexCategory} (g : i ⟶ m.unop) :
        ((A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
            (((A.obj k).obj m).map v.op (((F.app k).app m).app Δ s.1)) =
          ((F.app (1 : ℕ)).app (op i)).app (op ⦋0⦌)
            (((B.map φ).app m ≫ (B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌)
              (((B.obj k).obj m).map v.op s.1)) := by
      have h : (F.app k).app m ≫ (A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op =
          ((B.map φ).app m ≫ (B.obj (1 : ℕ)).map g.op) ≫ (F.app (1 : ℕ)).app (op i) := by
        rw [Category.assoc, (F.app (1 : ℕ)).naturality, ← Category.assoc, ← Category.assoc]
        exact congrArg (fun t => t.app m ≫ (A.obj (1 : ℕ)).map g.op) (F.naturality φ).symm
      rw [← NatTrans.naturality_apply]
      exact congrArg (fun t => t.app (op ⦋0⦌) (((B.obj k).obj m).map v.op s.1)) h
    exact ⟨fun g => (congrArg P₀ (e g)).mpr (h₀ _ ((s.2 φ v).1 g)),
      fun g => (congrArg P₁ (e g)).mpr (h₁ _ ((s.2 φ v).2 g))⟩
  let G : cellPart B Q₀ Q₁ ⟶ cellPart A P₀ P₁ :=
    { app := fun k =>
        { app := fun m => SSet.Subcomplex.lift _ (hle k m)
          naturality := fun _ _ f => by
            ext Δ s
            exact Subtype.ext (congrArg (fun α => α.app Δ s.1) ((F.app k).naturality f)) }
      naturality := fun _ _ ψ => by
        ext m Δ s
        exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s.1) (F.naturality ψ)) }
  exact ⟨G, rfl⟩

variable {k : Type w} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {ι' : Y' ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

/-- A map over the maps into the powers of the rows keeps the algebras of points. -/
theorem IsEquivalentToAlgebra.map {e : Y ⟶ Y'} (he : e ≫ ι' = ι)
    {K : Fin (1 + 1 + 1) → SimplexCategory} {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {J : Fin 1 → SimplexCategory} {α : RexAlgebra.{w} k J} (h : IsEquivalentToAlgebra ι y α) :
    IsEquivalentToAlgebra ι' (((e.app (1 : ℕ)).app (op K)).app _ y) α := by
  subst he
  obtain ⟨y', g, hy, ha⟩ := h
  exact ⟨_, g, congrArg (SSet.mapπ₀ ((e.app (1 : ℕ)).app (op K))) hy, ha⟩

/-- The part on the finite tensor categories is the same for isomorphic functors of composite
algebras. -/
theorem exists_iso_tensorPart (e : Y ≅ Y') (he : e.hom ≫ ι' = ι) :
    ∃ E : tensorPart ι ≅ tensorPart ι',
      E.inv ≫ tensorPart.inclusion ι = tensorPart.inclusion ι' ≫ e.inv := by
  have he' := (Iso.inv_comp_eq e).2 he.symm
  obtain ⟨E, hE⟩ : ∃ E : tensorPart ι ⟶ tensorPart ι',
      E ≫ tensorPart.inclusion ι' = tensorPart.inclusion ι ≫ e.hom :=
    exists_hom_cellPart e.hom (fun _ ⟨C, h⟩ => ⟨C, h.map he⟩) fun _ ⟨C, D, M, h⟩ =>
      ⟨C, D, M, h.map he⟩
  obtain ⟨E', hE'⟩ : ∃ E' : tensorPart ι' ⟶ tensorPart ι,
      E' ≫ tensorPart.inclusion ι = tensorPart.inclusion ι' ≫ e.inv :=
    exists_hom_cellPart e.inv (fun _ ⟨C, h⟩ => ⟨C, h.map he'⟩) fun _ ⟨C, D, M, h⟩ =>
      ⟨C, D, M, h.map he'⟩
  refine ⟨⟨E, E', ?_, ?_⟩, hE'⟩
  · have h : (E ≫ E') ≫ tensorPart.inclusion ι = 𝟙 _ ≫ tensorPart.inclusion ι := by
      rw [Category.assoc, hE', ← Category.assoc, hE, Category.assoc, e.hom_inv_id,
        Category.comp_id, Category.id_comp]
    ext m K Δ s
    exact Subtype.ext (congrArg (fun α => ((α.app m).app K).app Δ s) h)
  · have h : (E' ≫ E) ≫ tensorPart.inclusion ι' = 𝟙 _ ≫ tensorPart.inclusion ι' := by
      rw [Category.assoc, hE, ← Category.assoc, hE', Category.assoc, e.inv_hom_id,
        Category.comp_id, Category.id_comp]
    ext m K Δ s
    exact Subtype.ext (congrArg (fun α => ((α.app m).app K).app Δ s) h)

/-- The algebras of cells do not depend on the choice of the composite algebras. -/
theorem HasAlgebra.comp_iso {T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {j : tensorPart ι' ⋙ underlyingSegal (1 + 1 + 1) ⟶ T}
    {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T}
    {e : Y' ⟶ Y} (he : e ≫ ι = ι') (E : tensorPart ι ≅ tensorPart ι')
    (hE : E.inv ≫ tensorPart.inclusion ι = tensorPart.inclusion ι' ≫ e)
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} {x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌}
    {J : Fin 1 → SimplexCategory} {α : RexAlgebra.{w} k J} (h : HasAlgebra ι' j a x α) :
    HasAlgebra ι (Functor.whiskerRight E.hom (underlyingSegal (1 + 1 + 1)) ≫ j) a x α := by
  obtain ⟨z, hz, hx⟩ := h
  have hU : (underlyingSegal (1 + 1 + 1)).map (E.inv.app (1 : ℕ)) ≫
      (underlyingSegal (1 + 1 + 1)).map (E.hom.app (1 : ℕ)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← NatTrans.comp_app, E.inv_hom_id, NatTrans.id_app]
    exact (underlyingSegal (1 + 1 + 1)).map_id _
  refine ⟨(((underlyingSegal (1 + 1 + 1)).map (E.inv.app (1 : ℕ))).app K).app (op ⦋0⦌) z, ?_, ?_⟩
  · have h₁ : (((underlyingSegalCounit (1 + 1 + 1)).app ((tensorPart ι).obj (1 : ℕ))).app K).app
        (op ⦋0⦌) ((((underlyingSegal (1 + 1 + 1)).map (E.inv.app (1 : ℕ))).app K).app (op ⦋0⦌) z) =
          ((E.inv.app (1 : ℕ)).app K).app (op ⦋0⦌)
            ((((underlyingSegalCounit (1 + 1 + 1)).app ((tensorPart ι').obj (1 : ℕ))).app K).app
              (op ⦋0⦌) z) :=
      congrArg (fun t => (t.app K).app (op ⦋0⦌) z)
        ((underlyingSegalCounit (1 + 1 + 1)).naturality (E.inv.app (1 : ℕ)))
    have h₂ (y : (((tensorPart ι').obj (1 : ℕ)).obj K) _⦋0⦌) :
        (((tensorPart.inclusion ι).app (1 : ℕ)).app K).app (op ⦋0⦌)
          (((E.inv.app (1 : ℕ)).app K).app (op ⦋0⦌) y) =
        ((e.app (1 : ℕ)).app K).app (op ⦋0⦌)
          ((((tensorPart.inclusion ι').app (1 : ℕ)).app K).app (op ⦋0⦌) y) :=
      congrArg (fun t => ((t.app (1 : ℕ)).app K).app (op ⦋0⦌) y) hE
    rw [h₁, h₂]
    exact hz.map he
  · refine hx.trans (congrArg (fun y => SSet.π₀.mk (((j.app (1 : ℕ)).app K).app (op ⦋0⦌) y)) ?_)
    exact (congrArg (fun t => (t.app K).app (op ⦋0⦌) z) hU).symm

/-- Let `A` be the 3-category of finite tensor categories, with labels of its objects and
1-morphisms.  The same labels are read off a completion of the part of any functor of composite
algebras on the finite tensor categories. -/
theorem IsLabelledTC.exists_completion {obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D →
      ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : IsLabelledTC A obj one)
    (hι : IsAlgRowsEmbedding (rexProj k) ι) :
    ∃ (T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ T)
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ T),
      (∀ m, IsCompletion (j.app m)) ∧ (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ C, HasAlgebra ι j a (obj C) (tensorAlgebra C)) ∧
          ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
            HasAlgebra ι j a (one M) (bimoduleAlgebra M) := by
  obtain ⟨-, Y', -, T, ι', -, j, -, a, ⟨⟨hι', -⟩, hj, -, ha⟩, hobj, hone⟩ := h
  obtain ⟨e, he⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hι k K.unop).1)
    (fun k K => (hι' k K.unop).1) fun k K => (hι k K.unop).2.trans (hι' k K.unop).2.symm
  obtain ⟨E, hE⟩ := exists_iso_tensorPart e he
  have he' : e.inv ≫ ι = ι' := (Iso.inv_comp_eq e).2 he.symm
  exact ⟨T, Functor.whiskerRight E.hom (underlyingSegal (1 + 1 + 1)) ≫ j, a,
    fun m => (hj m).comp_of_isIso ((underlyingSegal (1 + 1 + 1)).map (E.hom.app m)), ha,
    fun C => (hobj C).comp_iso he' E hE, fun M => (hone M).comp_iso he' E hE⟩

end ComparisonTheorems.TCPresentation
