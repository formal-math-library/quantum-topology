import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.MainEquivalence.Action.ExteriorAdjoint

/-!
# Right adjoints on exterior products

Let `s₀ : C₀ ⥤ S₀` and `s₁ : C₁ ⥤ S₁` be exact functors with right adjoints that agree on the
exterior products with the objects of a category `T`.  If the exterior products satisfy a Künneth
formula and generate, the right adjoints agree on exterior products, too.

## Main definitions and results

* `CategoryTheory.ExteriorProduct.rightComparison`: the comparison of right adjoints.
* `CategoryTheory.ExteriorProduct.isIso_rightComparison`: it is invertible.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick SatakeTheory.CoarseFunctor

noncomputable section

namespace CategoryTheory.ExteriorProduct

variable {T C₀ C₁ S₀ S₁ : Type*} [Category* T] [Category* C₀] [Category* C₁] [Category* S₀]
  [Category* S₁] {p : T ⥤ C₀ ⥤ C₁} {q : T ⥤ S₀ ⥤ S₁} {s₀ : C₀ ⥤ S₀} {s₁ : C₁ ⥤ S₁}
  (κ : p ⋙ (Functor.whiskeringRight _ _ _).obj s₁ ≅ q ⋙ (Functor.whiskeringLeft _ _ _).obj s₀)
  {r₀ : S₀ ⥤ C₀} (adj₀ : s₀ ⊣ r₀) {r₁ : S₁ ⥤ C₁} (adj₁ : s₁ ⊣ r₁)

/-- The exterior product of a counit with an object. -/
def counitProduct (N : T) (W : S₀) : s₁.obj ((p.obj N).obj (r₀.obj W)) ⟶ (q.obj N).obj W :=
  (κ.hom.app N).app (r₀.obj W) ≫ (q.obj N).map (adj₀.counit.app W)

theorem map_map_comp_counitProduct {N : T} {W W' : S₀} (g : W ⟶ W') :
    s₁.map ((p.obj N).map (r₀.map g)) ≫ counitProduct κ adj₀ N W' =
      counitProduct κ adj₀ N W ≫ (q.obj N).map g := by
  have h : s₁.map ((p.obj N).map (r₀.map g)) ≫ (κ.hom.app N).app (r₀.obj W') =
      (κ.hom.app N).app (r₀.obj W) ≫ (q.obj N).map (s₀.map (r₀.map g)) :=
    (κ.hom.app N).naturality (r₀.map g)
  rw [counitProduct, counitProduct, reassoc_of% h, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, adj₀.counit_naturality]

theorem map_app_comp_counitProduct {N N' : T} (f : N ⟶ N') (W : S₀) :
    s₁.map ((p.map f).app (r₀.obj W)) ≫ counitProduct κ adj₀ N' W =
      counitProduct κ adj₀ N W ≫ (q.map f).app W := by
  have h : s₁.map ((p.map f).app (r₀.obj W)) ≫ (κ.hom.app N').app (r₀.obj W) =
      (κ.hom.app N).app (r₀.obj W) ≫ (q.map f).app (s₀.obj (r₀.obj W)) :=
    congrArg (fun t => t.app (r₀.obj W)) (κ.hom.naturality f)
  rw [counitProduct, counitProduct, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- **Right adjoints and exterior products**: the exterior product with a value of the right adjoint
maps to the value at an exterior product. -/
def rightComparison : p ⋙ (Functor.whiskeringLeft S₀ C₀ C₁).obj r₀ ⟶
    q ⋙ (Functor.whiskeringRight S₀ S₁ C₁).obj r₁ where
  app N :=
    { app W := adj₁.homEquiv _ _ (counitProduct κ adj₀ N W)
      naturality W W' g := by
        refine (adj₁.homEquiv_naturality_left ((p.obj N).map (r₀.map g)) _).symm.trans (Eq.trans
          (congrArg _ (map_map_comp_counitProduct κ adj₀ g)) (adj₁.homEquiv_naturality_right _ _)) }
  naturality N N' f := by
    ext W
    exact (adj₁.homEquiv_naturality_left ((p.map f).app (r₀.obj W)) _).symm.trans (Eq.trans
      (congrArg _ (map_app_comp_counitProduct κ adj₀ f W)) (adj₁.homEquiv_naturality_right _ _))

variable [Preadditive C₀] [Preadditive C₁] [Preadditive S₀] [Preadditive S₁]
  [∀ M, (p.obj M).Additive] [∀ M, (q.obj M).Additive] [s₀.Additive] [s₁.Additive]

/-- Sums of exterior products of arrows go to sums of exterior products. -/
theorem map_sumMap_comp_counitProduct {N N' : T} {ι : Type*} (f : ι → (N ⟶ N')) {E : C₀} {W : S₀}
    (x : ι →₀ (E ⟶ r₀.obj W)) :
    (κ.inv.app N).app E ≫ s₁.map (sumMap p f E (r₀.obj W) x) ≫ counitProduct κ adj₀ N' W =
      sumMap q f (s₀.obj E) W
        (x.mapRange (fun φ => s₀.map φ ≫ adj₀.counit.app W) (by simp)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy,
      Finsupp.mapRange_add (by simp), map_add]
  | single i φ =>
    have h₁ : s₁.map ((p.map (f i)).app E) ≫ (κ.hom.app N').app E =
        (κ.hom.app N).app E ≫ (q.map (f i)).app (s₀.obj E) :=
      congrArg (fun t => t.app E) (κ.hom.naturality (f i))
    have h₂ : s₁.map ((p.obj N').map φ) ≫ (κ.hom.app N').app (r₀.obj W) =
        (κ.hom.app N').app E ≫ (q.obj N').map (s₀.map φ) := (κ.hom.app N').naturality φ
    have h₃ : (κ.inv.app N).app E ≫ (κ.hom.app N).app E = 𝟙 _ :=
      ((κ.app N).app E).inv_hom_id
    rw [Finsupp.mapRange_single, sumMap_single, sumMap_single, counitProduct, Functor.map_comp,
      Category.assoc, reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₃, Functor.map_comp]

section Bijective

variable {N N' : T} {E : C₀} {W : S₀}

/-- **Arrows to the exterior product** with a value of the right adjoint are arrows to the exterior
product, if arrows of exterior products are sums of exterior products of arrows. -/
theorem bijective_map_comp_counitProduct {ι : Type*} {f : ι → (N ⟶ N')}
    (hp : Function.Bijective (sumMap p f E (r₀.obj W)))
    (hq : Function.Bijective (sumMap q f (s₀.obj E) W)) :
    Function.Bijective fun φ : (p.obj N).obj E ⟶ (p.obj N').obj (r₀.obj W) =>
      (κ.inv.app N).app E ≫ s₁.map φ ≫ counitProduct κ adj₀ N' W := by
  have he : Function.Bijective fun φ : E ⟶ r₀.obj W => s₀.map φ ≫ adj₀.counit.app W := by
    have h : (fun φ => s₀.map φ ≫ adj₀.counit.app W) = (adj₀.homEquiv E W).symm :=
      funext fun φ => (adj₀.homEquiv_counit _ _ φ).symm
    exact h ▸ (adj₀.homEquiv E W).symm.bijective
  let e : (E ⟶ r₀.obj W) ≃+ (s₀.obj E ⟶ W) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun φ => s₀.map φ ≫ adj₀.counit.app W) fun x y => by rw [Functor.map_add,
      Preadditive.add_comp]) he
  have h : (fun φ : (p.obj N).obj E ⟶ (p.obj N').obj (r₀.obj W) =>
      (κ.inv.app N).app E ≫ s₁.map φ ≫ counitProduct κ adj₀ N' W) ∘ sumMap p f E (r₀.obj W) =
        sumMap q f (s₀.obj E) W ∘ Finsupp.mapRange.addEquiv e :=
    funext fun x => map_sumMap_comp_counitProduct κ adj₀ f x
  exact (Function.Bijective.of_comp_iff _ hp).1 (h ▸ hq.comp (AddEquiv.bijective _))

end Bijective

variable [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [HasCoproducts.{w} C₀]
  [HasShift C₁ ℤ] [HasZeroObject C₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [∀ M, (p.obj M).CommShift ℤ] {ι : T → T → Type*} (f : ∀ N M, ι N M → (N ⟶ M))

/-- The comparison is invertible at an object if arrows to its exterior products, from a family that
detects zero objects, are sums. -/
theorem isIso_rightComparison_app {M : T} {𝒩 : ObjectProperty T}
    (hp : ∀ N, 𝒩 N → ∀ E, factorsFiniteSums.{w} C₀ E → ∀ G,
      Function.Bijective (sumMap p (f N M) E G))
    (hq : ∀ N, 𝒩 N → ∀ E, factorsFiniteSums.{w} C₀ E → ∀ W,
      Function.Bijective (sumMap q (f N M) (s₀.obj E) W))
    (hgen : ∀ Z, (∀ N, 𝒩 N → ∀ E, factorsFiniteSums.{w} C₀ E →
      ∀ φ : (p.obj N).obj E ⟶ Z, φ = 0) → IsZero Z) (W : S₀) :
    IsIso (((rightComparison κ adj₀ adj₁).app M).app W) := by
  refine Triangulated.isIso_of_bijective_of_detects
    (ι := {x : T × C₀ // 𝒩 x.1 ∧ factorsFiniteSums.{w} C₀ x.2})
    (fun x => (p.obj x.1.1).obj x.1.2) (fun x n => ⟨⟨(x.1.1, x.1.2⟦n⟧), x.2.1,
      (factorsFiniteSums.{w} C₀).le_shift n _ x.2.2⟩, ⟨((p.obj _).commShiftIso n).app _⟩⟩)
    (fun Z h => hgen Z fun N hN E hE φ => h ⟨(N, E), hN, hE⟩ φ) _ fun ⟨⟨N, E⟩, hN, hE⟩ => ?_
  let i : s₁.obj ((p.obj N).obj E) ≅ (q.obj N).obj (s₀.obj E) := (κ.app N).app E
  have h : (fun φ => i.inv ≫ s₁.map φ ≫ counitProduct κ adj₀ M W) =
      (adj₁.homEquiv _ _).symm.trans i.homFromEquiv ∘
        fun φ => φ ≫ ((rightComparison κ adj₀ adj₁).app M).app W := funext fun φ =>
    congrArg (i.inv ≫ ·) (((adj₁.homEquiv_naturality_left_symm φ _).trans
      (congrArg (s₁.map φ ≫ ·) (Equiv.symm_apply_apply _ _))).symm)
  exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).1
    (h ▸ bijective_map_comp_counitProduct κ adj₀ (hp N hN E hE _) (hq N hN E hE W))

variable [HasZeroObject T] [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [HasShift S₁ ℤ] [HasZeroObject S₁] [∀ n : ℤ, (shiftFunctor S₁ n).Additive]
  [Pretriangulated S₁] [s₁.CommShift ℤ] [s₁.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) r₁]
  [∀ X, (p.flip.obj X).CommShift ℤ] [∀ X, (p.flip.obj X).IsTriangulated]
  [∀ X (J : Type w), PreservesColimitsOfShape (Discrete J) (p.flip.obj X)]
  [∀ X, (q.flip.obj X).CommShift ℤ] [∀ X, (q.flip.obj X).IsTriangulated]
  [∀ X (J : Type w), PreservesColimitsOfShape (Discrete J) (q.flip.obj X)]

/-- **The right adjoint keeps exterior products.** -/
theorem isIso_rightComparison {ℳ : ObjectProperty T} [ℳ.IsStableUnderShift ℤ]
    (hT : ∀ M, ℳ.localizingClosure.{w} M) {𝒩 : T → ObjectProperty T}
    (hp : ∀ M, ℳ M → ∀ N, 𝒩 M N → ∀ E, factorsFiniteSums.{w} C₀ E → ∀ G,
      Function.Bijective (sumMap p (f N M) E G))
    (hq : ∀ M, ℳ M → ∀ N, 𝒩 M N → ∀ E, factorsFiniteSums.{w} C₀ E → ∀ W,
      Function.Bijective (sumMap q (f N M) (s₀.obj E) W))
    (hgen : ∀ M, ℳ M → ∀ Z, (∀ N, 𝒩 M N → ∀ E, factorsFiniteSums.{w} C₀ E →
      ∀ φ : (p.obj N).obj E ⟶ Z, φ = 0) → IsZero Z) :
    IsIso (rightComparison κ adj₀ adj₁) := by
  let := adj₁.rightAdjointCommShift ℤ
  have := adj₁.commShift_of_leftAdjoint ℤ
  have := adj₁.isTriangulated_rightAdjoint
  have (M : T) (W : S₀) : IsIso (((rightComparison κ adj₀ adj₁).app M).app W) := by
    let τ : p.flip.obj (r₀.obj W) ⟶ q.flip.obj W ⋙ r₁ :=
      { app M := ((rightComparison κ adj₀ adj₁).app M).app W
        naturality M M' g :=
          congrArg (fun t => t.app W) ((rightComparison κ adj₀ adj₁).naturality g) }
    have hl : τ.shiftInvertible.IsLocalizing.{w} :=
      { isClosedUnderCoproducts := fun J =>
          τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J) }
    refine (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero T ℤ).app M)).1
      (hT M _ hl (fun M hM n => ?_) 0)
    have hM := ℳ.le_shift n _ hM
    exact isIso_rightComparison_app κ adj₀ adj₁ f (hp _ hM) (hq _ hM) (hgen _ hM) W
  have (M : T) : IsIso ((rightComparison κ adj₀ adj₁).app M) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.ExteriorProduct

end
