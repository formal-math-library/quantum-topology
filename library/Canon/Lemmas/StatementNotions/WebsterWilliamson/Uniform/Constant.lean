import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Germs
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Sheaves that are constant over a subset of a scheme

## Main definitions

* `WebsterWilliamson.IsConstantOver D`: the sheaves that have finite stalks and are locally constant
  over the subset `D` of a scheme.

## Main results

* The middle sheaf of an exact sequence of five sheaves is constant over `D`, if the others are.
-/

open CategoryTheory Limits Opposite ZeroObject ComposableArrows

noncomputable section

theorem CategoryTheory.ComposableArrows.Exact.comp {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] {n : ℕ} {X : ComposableArrows A n} (hX : X.Exact) (G : A ⥤ B)
    [G.PreservesZeroMorphisms] [G.PreservesHomology] : ComposableArrows.Exact (X ⋙ G) where
  zero i hi := (G.map_comp _ _).symm.trans ((congrArg G.map (hX.zero i hi)).trans (G.map_zero _ _))
  exact i hi := (hX.exact i hi).map G

namespace WebsterWilliamson

open QuotientStack Weil

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

/-- The sections of sheaves on a scheme. -/
abbrev sectionsAt (p : LisseEtale S F) :
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ ModuleCat.{0} R :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op p)

variable [IsAlgClosure k F]

/-- Finitely many étale neighbourhoods of a point contain a common one. -/
theorem exists_common_neighbourhood {P : GeometricPoint S F} {ι : Type*} [Finite ι]
    {Q : ι → GeometricPoint S F} (a : ∀ i, Q i ⟶ P) :
    ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ P), ∀ i, ∃ c : Q' ⟶ Q i, c ≫ a i = b := by
  classical
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let := Fintype.ofFinite ι
  obtain ⟨W, hW⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image fun i ↦ Over.mk (a i))
  refine ⟨W.left, W.hom, fun i ↦ ?_⟩
  obtain ⟨c⟩ := hW (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨c.left, Over.w c⟩

/-- The germs at a point of the sections on an étale neighbourhood. -/
def germTrans {P Q : GeometricPoint S F} (a : Q ⟶ P) :
    sectionsAt (R := R) Q.scheme ⟶ P.toPoint.sheafFiber where
  app K := germ K a
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun s ↦ germ_app φ a s)

/-- The germs at a point of the inverse images of sections. -/
def valueTrans {P : GeometricPoint S F} {q : LisseEtale S F} (g : P.scheme ⟶ q) :
    sectionsAt (R := R) q ⟶ P.toPoint.sheafFiber :=
  Functor.whiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).map g.op) ≫ germTrans (𝟙 P)

variable {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {P Q Q' : GeometricPoint S F}

theorem map_comp_germ (b : Q' ⟶ Q) (a : Q ⟶ P) : K.obj.map b.1.op ≫ germ K (b ≫ a) = germ K a :=
  ModuleCat.hom_ext (LinearMap.ext fun s ↦ germ_map K b a s)

theorem valueTrans_comp {q q' : LisseEtale S F} (g : P.scheme ⟶ q) (h : q ⟶ q') :
    (valueTrans (g ≫ h)).app K = K.obj.map h.op ≫ (valueTrans g).app K :=
  (congrArg (· ≫ germ K (𝟙 P)) (K.obj.map_comp h.op g.op)).trans (Category.assoc ..)

theorem exists_section {J : Type} [SmallCategory J] [FinCategory J]
    (X : J ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))
    [∀ j, Module.FinitePresentation R (P.toPoint.sheafFiber.obj (X.obj j) : ModuleCat.{0} R)] :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P)
      (σ : X ⋙ P.toPoint.sheafFiber ⟶ X ⋙ sectionsAt Q.scheme),
        σ ≫ Functor.whiskerLeft X (germTrans a) = 𝟙 _ := by
  choose Q a σ hσ using fun j ↦ exists_comp_germ_eq (𝟙 (P.toPoint.sheafFiber.obj (X.obj j)))
  obtain ⟨Q₁, b, hb⟩ := exists_common_neighbourhood a
  choose c hc using hb
  let τ j := σ j ≫ (X.obj j).obj.map (c j).1.op
  have hτ j : τ j ≫ germ (X.obj j) b = 𝟙 _ := by
    rw [Category.assoc, ← hc j, map_comp_germ, hσ]
  choose Q' d hd using fun α : Arrow J ↦ exists_comp_map_eq b
    (σ := P.toPoint.sheafFiber.map (X.map α.hom) ≫ τ α.right)
    (σ' := τ α.left ≫ (X.map α.hom).hom.app _) (by
      rw [Category.assoc, hτ, Category.comp_id, Category.assoc]
      exact ((congrArg (τ α.left ≫ ·) ((germTrans b).naturality (X.map α.hom))).trans
        ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) (hτ α.left)).trans
          (Category.id_comp _)))).symm)
  obtain ⟨Q₂, e, he⟩ := exists_common_neighbourhood d
  choose e' he' using he
  refine ⟨Q₂, e ≫ b, ⟨fun j ↦ τ j ≫ (X.obj j).obj.map e.1.op, fun j j' α ↦ ?_⟩, ?_⟩
  · have h₁ : (e' (Arrow.mk α)).1 ≫ (d (Arrow.mk α)).1 = e.1 :=
      congrArg Subtype.val (he' (Arrow.mk α))
    have h := hd (Arrow.mk α) (e' _).1
    rw [h₁] at h
    refine (Category.assoc ..).symm.trans (h.trans ((Category.assoc ..).trans ?_))
    exact (congrArg (τ j ≫ ·) ((X.map α).hom.naturality e.1.op).symm).trans
      (Category.assoc ..).symm
  · ext1
    ext1 j
    exact (Category.assoc ..).trans ((congrArg (τ j ≫ ·) (map_comp_germ e b)).trans (hτ j))

variable {p : LisseEtale S F}

variable (D : Set (PrimeSpectrum p.ring))

/-- The sheaves that have finite stalks and are locally constant over a subset `D` of a scheme: near
every point over `D` there is a map from the stalk to the sections that gives isomorphisms with the
stalks at all points over `D`. -/
def IsConstantOver : ObjectProperty (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) := fun K ↦
  ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ p), LisseEtale.IsEtale f → spectrumMap f P.prime ∈ D →
    Finite (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R) ∧
      ∃ (Q : GeometricPoint S F) (a : Q ⟶ P) (σ : P.toPoint.sheafFiber.obj K ⟶
        (sectionsAt Q.scheme).obj K), σ ≫ germ K a = 𝟙 _ ∧ ∀ (P' : GeometricPoint S F)
          (g : P'.scheme ⟶ Q.scheme), spectrumMap (g ≫ a.1 ≫ f) P'.prime ∈ D →
            IsIso (σ ≫ (valueTrans g).app K)

variable {D}

/-- Every map from the stalk to the sections that is inverse to the germs gives isomorphisms with
the stalks near the point. -/
theorem IsConstantOver.exists_isIso [IsNoetherianRing R] (h : IsConstantOver D K) {f : P.scheme ⟶ p}
    (hf : LisseEtale.IsEtale f) (hf' : spectrumMap f P.prime ∈ D) (a : Q ⟶ P)
    {σ : P.toPoint.sheafFiber.obj K ⟶ (sectionsAt Q.scheme).obj K} (hσ : σ ≫ germ K a = 𝟙 _) :
    ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q), ∀ (P' : GeometricPoint S F)
      (g : P'.scheme ⟶ Q'.scheme), spectrumMap (g ≫ b.1 ≫ a.1 ≫ f) P'.prime ∈ D →
        IsIso (σ ≫ (valueTrans (g ≫ b.1)).app K) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨h₀, Q₀, a₀, σ₀, hσ₀, h⟩ := h P f hf hf'
  have := Module.finitePresentation_of_finite R (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R)
  let W := IsCofiltered.min (Over.mk a) (Over.mk a₀)
  let c : W.left ⟶ Q := (IsCofiltered.minToLeft (Over.mk a) (Over.mk a₀)).left
  let c₀ : W.left ⟶ Q₀ := (IsCofiltered.minToRight (Over.mk a) (Over.mk a₀)).left
  have hc : c ≫ a = W.hom := Over.w (IsCofiltered.minToLeft (Over.mk a) (Over.mk a₀))
  have hc₀ : c₀ ≫ a₀ = W.hom := Over.w (IsCofiltered.minToRight (Over.mk a) (Over.mk a₀))
  obtain ⟨Q', b, hb⟩ := exists_comp_map_eq W.hom (σ := σ ≫ K.obj.map c.1.op)
    (σ' := σ₀ ≫ K.obj.map c₀.1.op) (by
      rw [Category.assoc, Category.assoc]
      nth_rw 1 [← hc]
      rw [← hc₀, map_comp_germ, map_comp_germ, hσ, hσ₀])
  refine ⟨Q', b ≫ c, fun P' g hg ↦ ?_⟩
  have h₁ : σ ≫ (valueTrans (g ≫ (b ≫ c).1)).app K =
      σ₀ ≫ (valueTrans (g ≫ b.1 ≫ c₀.1)).app K := by
    have h₂ := hb g =≫ germ K (𝟙 P')
    simp only [Category.assoc] at h₂
    refine (congrArg (σ ≫ ·) ((congrArg (fun g ↦ (valueTrans g).app K)
      (Category.assoc g b.1 c.1).symm).trans (valueTrans_comp ..))).trans (h₂.trans ?_)
    exact (congrArg (σ₀ ≫ ·) ((congrArg (fun g ↦ (valueTrans g).app K)
      (Category.assoc g b.1 c₀.1).symm).trans (valueTrans_comp ..))).symm
  rw [h₁]
  refine h P' _ (Eq.subst (motive := fun f ↦ spectrumMap f P'.prime ∈ D) ?_ hg)
  have h₂ : c.1 ≫ a.1 = c₀.1 ≫ a₀.1 := congrArg Subtype.val (hc.trans hc₀.symm)
  change g ≫ (b.1 ≫ c.1) ≫ a.1 ≫ f = _
  simp only [Category.assoc, reassoc_of% h₂]

theorem IsConstantOver.mono {D' : Set (PrimeSpectrum p.ring)} (h : IsConstantOver D K)
    (hD : D' ⊆ D) : IsConstantOver D' K := fun P f hf hf' ↦ by
  obtain ⟨h₀, Q, a, σ, hσ, h⟩ := h P f hf (hD hf')
  exact ⟨h₀, Q, a, σ, hσ, fun P' g hg ↦ h P' g (hD hg)⟩

theorem isConstantOver_of_isZero (h : ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ p),
    spectrumMap f P.prime ∈ D → IsZero (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R)) :
    IsConstantOver D K := fun P f _ hf ↦ by
  have := ModuleCat.subsingleton_of_isZero (h P f hf)
  exact ⟨inferInstance, P, 𝟙 P, 0, (h P f hf).eq_of_src _ _, fun P' g hg ↦
    ⟨0, (h P f hf).eq_of_src _ _, (h P' _ hg).eq_of_src _ _⟩⟩

/-- A map of sheaves that gives isomorphisms of the stalks over `D`. -/
theorem IsConstantOver.of_isIso (h : IsConstantOver D K)
    {K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (φ : K ⟶ K')
    (hφ : ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ p), spectrumMap f P.prime ∈ D →
      IsIso (P.toPoint.sheafFiber.map φ)) : IsConstantOver D K' := fun P f hf hf' ↦ by
  have := hφ P f hf'
  obtain ⟨h₀, Q, a, σ, hσ, h⟩ := h P f hf hf'
  have h₁ := (ConcreteCategory.isIso_iff_bijective (P.toPoint.sheafFiber.map φ)).1 this
  refine ⟨.of_surjective _ h₁.2, Q, a, inv (P.toPoint.sheafFiber.map φ) ≫ σ ≫ (sectionsAt _).map φ,
    ?_, fun P' g hg ↦ ?_⟩
  · have h₁ : (sectionsAt _).map φ ≫ germ K' a = germ K a ≫ P.toPoint.sheafFiber.map φ :=
      (germTrans a).naturality φ
    simp only [Category.assoc, h₁, reassoc_of% hσ, IsIso.inv_hom_id]
  · have h₁ := (valueTrans g).naturality φ
    have := hφ P' _ hg
    have := h P' g hg
    simp only [Category.assoc, h₁]
    rw [← Category.assoc σ]
    infer_instance

instance : (IsConstantOver (S := S) (F := F) (R := R) D).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isConstantOver_of_isZero fun P _ _ ↦
    P.toPoint.sheafFiber.map_isZero (isZero_zero _)⟩

/-- **The five lemma** for sheaves that are constant over a subset of a scheme. -/
instance [IsNoetherianRing R] :
    IsClosedUnderExact (IsConstantOver (S := S) (F := F) (R := R) D) where
  prop_of_exact {K₁ K₂ K₃ K₄ K₅ f₁ f₂ f₃ f₄} _ _ _ e₁ e₂ e₃ h₁ h₂ h₄ h₅ P f hf hf' := by
    let X := mk₄ f₁ f₂ f₃ f₄
    have hX : X.Exact := exact_of_δ₀ e₁.exact_toComposableArrows
      (exact_of_δ₀ e₂.exact_toComposableArrows e₃.exact_toComposableArrows)
    have h (j) (hj : j ≠ 2) : IsConstantOver D (X.obj j) := by
      fin_cases j
      exacts [h₁, h₂, (hj rfl).elim, h₄, h₅]
    have h₀ (j) : Finite (P.toPoint.sheafFiber.obj (X.obj j) : ModuleCat.{0} R) := by
      by_cases hj : j = 2
      · subst hj
        exact @ShortComplex.Exact.ab_finite _ ((e₂.map P.toPoint.sheafFiber).map (forget₂ _ Ab))
          (h₂ P f hf hf').1 (h₄ P f hf hf').1
      · exact (h j hj P f hf hf').1
    have h₃ (j) := Module.finitePresentation_of_finite R
      (P.toPoint.sheafFiber.obj (X.obj j) : ModuleCat.{0} R)
    obtain ⟨Q, a, σ, hσ⟩ := exists_section (P := P) X
    choose Q' b hb using fun j : {j : Fin 5 // j ≠ 2} ↦ (h j.1 j.2).exists_isIso hf hf' a
      (σ := σ.app j.1) congr(($hσ).app j.1)
    obtain ⟨Q₁, e, he⟩ := exists_common_neighbourhood b
    choose c hc using he
    refine ⟨h₀ 2, Q₁, e ≫ a, σ.app 2 ≫ K₃.obj.map e.1.op, ?_, fun P' g hg ↦ ?_⟩
    · exact (Category.assoc ..).trans ((congrArg (σ.app 2 ≫ ·) (map_comp_germ e a)).trans
        congr(($hσ).app 2))
    · let φ := σ ≫ Functor.whiskerLeft X (valueTrans (g ≫ e.1))
      have hφ (j) (hj : j ≠ 2) : IsIso (φ.app j) := by
        have h₂ : (c ⟨j, hj⟩).1 ≫ (b ⟨j, hj⟩).1 = e.1 := congrArg Subtype.val (hc ⟨j, hj⟩)
        have h₃ := hb ⟨j, hj⟩ P' (g ≫ (c ⟨j, hj⟩).1)
        rw [Category.assoc, reassoc_of% h₂, Category.assoc, h₂] at h₃
        exact h₃ hg
      have key : IsIso (φ.app 2) := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
        (hX.comp P.toPoint.sheafFiber) (hX.comp P'.toPoint.sheafFiber) φ
          (hφ 0 (by decide)).epi_of_iso (hφ 1 (by decide)) (hφ 3 (by decide))
            (hφ 4 (by decide)).mono_of_iso
      have h₂ : φ.app 2 = (σ.app 2 ≫ K₃.obj.map e.1.op) ≫ (valueTrans g).app K₃ :=
        (congrArg (σ.app 2 ≫ ·) (valueTrans_comp g e.1)).trans (Category.assoc ..).symm
      exact h₂ ▸ key

end WebsterWilliamson
