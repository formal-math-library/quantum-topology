import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingDiagram
import Canon.Lemmas.FurtherTheory.InfinityCat.KanValues
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.HigherCat.AlgDeltaUnique
import Canon.Lemmas.Supplements.PresentableMorita.Basic
import Canon.Lemmas.PointedMorita.Proofs.AlgebraChains

/-!
# Algebras with points are complete in the last direction

The algebras of a shape, with points, form an infinity-category.  In the last direction the Morita
category of algebras with points is, before completion, the classifying diagram of this
infinity-category, so it is a complete Segal space there.

## Main results

* `Supplements.nonempty_slice_last_iso`: uple spaces of chains of diagrams are classifying
  diagrams in the last direction.
* `Supplements.quasicategory_pointedAlgebras`
* `Supplements.PointedMorita.range_pointedι`
* `Supplements.PointedMorita.isCompleteSegalSpace_slice_last`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Supplements

/-! ## Chains in a part of a simplicial set -/

section Parts

/-- The chains of shape `D` in the part `A` of `X` that vary by equivalences. -/
abbrev chainsIn (D : SSet.{u}) {X : SSet.{u}} (A : X.Subcomplex) : ((ihom D).obj X).Subcomplex :=
  Subcomplex.range ((core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι)

/-- The chains in `A` embed in those in `X`. -/
theorem mono_chainsIn (D : SSet.{u}) {X : SSet.{u}} (A : X.Subcomplex) :
    Mono ((core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι) :=
  mono_comp _ _

/-- A map lands in a part if all its values do. -/
theorem exists_ihom_map_ι {D X : SSet.{u}} {A : X.Subcomplex} {m : SimplexCategoryᵒᵖ}
    (x : ((ihom D).obj X).obj m) (h : ∀ k (f : m ⟶ k) (d : D.obj k), x.app k f d ∈ A.obj k) :
    ∃ y : ((ihom D).obj (A : SSet.{u})).obj m, ((ihom D).map A.ι).app m y = x :=
  ⟨{  app := fun k f => ↾fun d => ⟨x.app k f d, h k f d⟩
      naturality := fun φ f => by
        refine ConcreteCategory.hom_ext _ _ fun d => Subtype.ext ?_
        exact ConcreteCategory.congr_hom (x.naturality φ f) d }, rfl⟩

/-- A map lands in the image of a monomorphism if all its values do. -/
theorem mem_range_ihom_map {D X X' : SSet.{u}} (j : X' ⟶ X) [Mono j] {m : SimplexCategoryᵒᵖ}
    (x : ((ihom D).obj X).obj m)
    (h : ∀ k (f : m ⟶ k) (d : D.obj k), x.app k f d ∈ (Subcomplex.range j).obj k) :
    x ∈ (Subcomplex.range ((ihom D).map j)).obj m := by
  obtain ⟨y, rfl⟩ := exists_ihom_map_ι x h
  have e : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  exact ⟨((ihom D).map (inv (Subcomplex.toRange j))).app m y,
    congrArg (fun t => ((ihom D).map t).app m y) e⟩

variable {X Y : SSet.{u}} (γ : X ⟶ Y) (A : Y.Subcomplex) (B : X.Subcomplex)

/-- The part of `X` over `A` with its vertices in `B`. -/
abbrev liftedPart : X.Subcomplex :=
  A.preimage γ ⊓ InfinityCat.fullSubcomplex X (B.obj (op ⦋0⦌))

variable {γ A B} [Quasicategory (A : SSet.{u})] [InnerFibration γ]

/-- The part of `X` over an infinity-category is one. -/
theorem quasicategory_liftedPart : Quasicategory (liftedPart γ A B : SSet.{u}) := by
  have : InnerFibration (A.fromPreimage γ) :=
    Straightening.innerFibration_of_isPullback (isPullback_fromPreimage γ A) inferInstance
  have : Quasicategory (A.preimage γ : SSet.{u}) :=
    quasicategory_of_innerFibration (A.fromPreimage γ)
  exact quasicategory_inf_fullSubcomplex _ _

/-- Chains in the part of `X` over `A` are chains in `A` whose members are lifted to `B`. -/
theorem chainsIn_liftedPart (D : SSet.{u}) (hB : leftFibrations (B.ι ≫ γ))
    (hc : Subcomplex.range ((core (liftedPart γ A B : SSet.{u})).ι ≫ (liftedPart γ A B).ι) ≤ B) :
    chainsIn D (liftedPart γ A B) = (chainsIn D A).preimage ((ihom D).map γ) ⊓
      ⨅ i : D _⦋0⦌, B.preimage (SSet.evalAt X i) := by
  refine le_antisymm (le_inf ?_ (le_iInf fun i => ?_)) ?_
  · rintro m _ ⟨y, rfl⟩
    let g : (liftedPart γ A B : SSet.{u}) ⟶ (A : SSet.{u}) :=
      Subcomplex.lift ((liftedPart γ A B).ι ≫ γ) (by rintro m _ ⟨y, rfl⟩; exact y.2.1)
    exact ⟨(coreMap ((ihom D).map g)).app _ y, rfl⟩
  · rintro m _ ⟨y, rfl⟩
    exact hc _ ⟨(coreMap (SSet.evalAt _ i)).app _ y, rfl⟩
  · rintro m x ⟨⟨z, hz⟩, hx⟩
    have hx' : ∀ i, (SSet.evalAt X i).app m x ∈ B.obj m := by
      rw [Subfunctor.iInf_obj] at hx
      exact Set.mem_iInter.1 hx
    obtain ⟨y, rfl⟩ : ∃ y, ((ihom D).map (liftedPart γ A B).ι).app m y = x := by
      refine exists_ihom_map_ι x fun k f d => ⟨?_, fun v => ?_⟩
      · have e : (z.1.app k f d).1 = γ.app k (x.app k f d) := congrArg (fun t => t.app k f d) hz
        exact (e ▸ (z.1.app k f d).2 : γ.app k (x.app k f d) ∈ A.obj k)
      · have e : X.map v.op (x.app k f d) =
            X.map (f ≫ v.op) ((SSet.evalAt X (D.map v.op d)).app m x) := by
          have h₁ := ConcreteCategory.congr_hom (x.naturality v.op f) d
          let a : D.obj m := D.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (D.map v.op d)
          have h₂ := ConcreteCategory.congr_hom (x.naturality (f ≫ v.op) (𝟙 m)) a
          have h₃ : D.map (f ≫ v.op) a = D.map v.op d := by
            rw [← Functor.map_comp_apply, show (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ f ≫ v.op =
              𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]
          exact h₁.symm.trans ((congrArg₂ (fun (g : m ⟶ op ⦋0⦌) b => x.app (op ⦋0⦌) g b)
            (Category.id_comp (f ≫ v.op)).symm h₃.symm).trans h₂)
        rw [e]
        exact B.map _ (hx' _)
    have := quasicategory_liftedPart (γ := γ) (A := A) (B := B)
    refine ⟨⟨y, fun e => ?_⟩, rfl⟩
    refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun i => ?_)
    let C := A.preimage (B.ι ≫ γ)
    have hg : leftFibrations (A.fromPreimage (B.ι ≫ γ)) :=
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (isPullback_fromPreimage (B.ι ≫ γ) A) hB
    let j : (C : SSet.{u}) ⟶ (liftedPart γ A B : SSet.{u}) := Subcomplex.lift (C.ι ≫ B.ι) (by
      rintro k _ ⟨b, rfl⟩
      exact ⟨b.2, fun v => B.map v.op b.1.2⟩)
    let ε := (SSet.evalAt (liftedPart γ A B : SSet.{u}) i).app _
      (((ihom D).obj (liftedPart γ A B : SSet.{u})).map e.op y)
    have hε : ε.1 ∈ B.obj _ := by
      have h : X.map e.op ((SSet.evalAt X i).app m
          (((ihom D).map (liftedPart γ A B).ι).app m y)) ∈ B.obj _ := B.map e.op (hx' i)
      rw [← NatTrans.naturality_apply] at h
      exact h
    let b : (C : SSet.{u}) _⦋1⦌ := ⟨⟨ε.1, hε⟩, ε.2.1⟩
    refine LocalizationExistence.isInvertibleEdge_app j (e := b) (hg.isInvertibleEdge_of_map ?_)
    have h := LocalizationExistence.isInvertibleEdge_app (SSet.evalAt (A : SSet.{u}) i)
      ((isInvertibleEdge_iff_edge _).1 (z.2 e))
    refine cast (congrArg _ (Subtype.ext ?_)) h
    exact congrArg (fun t => (SSet.evalAt Y i).app _ (((ihom D).obj Y).map e.op t)) hz

end Parts

/-! ## The last direction -/

section Slices

/-- All chains of diagrams in `C`, as a functor of the shape of the diagrams and the length of the
chains. -/
def chainDiagrams (n : ℕ) (C : SSet.{u}) :
    ((Fin n → SimplexCategory) × SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  (prodOpEquiv _).functor ⋙ ((NDelta.overFunctor.{u} n).op ⋙
    MonoidalClosed.internalHom.flip.obj C).prod SSet.stdSimplex.op ⋙
      Functor.uncurry.obj MonoidalClosed.internalHom.flip

/-- An embedding in a restriction along a functor is one in the restriction along an equal one. -/
theorem exists_embedding_of_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {s t : 𝒞 ⥤ 𝒟} (h : s = t)
    {F : 𝒞ᵒᵖ ⥤ SSet.{u}} {G : 𝒟ᵒᵖ ⥤ SSet.{u}} {R : ∀ d, (G.obj (op d)).Subcomplex}
    (ι : F ⟶ s.op ⋙ G)
    (hι : ∀ c, Mono (ι.app (op c)) ∧ Subcomplex.range (ι.app (op c)) = R (s.obj c)) :
    ∃ ι : F ⟶ t.op ⋙ G, ∀ c, Mono (ι.app (op c)) ∧
      Subcomplex.range (ι.app (op c)) = R (t.obj c) := by
  subst h
  exact ⟨ι, hι⟩

/-- **Uple spaces of chains of diagrams are classifying diagrams in the last direction.** -/
theorem nonempty_slice_last_iso {n : ℕ} {C : SSet.{u}} {Z : NUpleSimplicialSpace.{u} (n + 1)}
    (ι : Z ⟶ (algAmbient n).obj C)
    (A : ∀ I : Fin n → SimplexCategory, ((ihom (NDelta.over.{u} I)).obj C).Subcomplex)
    (hι : ∀ K : Fin (n + 1) → SimplexCategory, Mono (ι.app (op K)) ∧
      Subcomplex.range (ι.app (op K)) =
        chainsIn (SSet.stdSimplex.obj (K (Fin.last n))) (A ((initFunctor n).obj K)))
    (K : Fin (n + 1) → SimplexCategory) :
    Nonempty (Z.slice (Fin.last n) K ≅
      classifyingDiagram (A ((initFunctor n).obj K) : SSet.{u})) := by
  let s := HigherCat.sliceFunctor (Fin.last n) K
  let I := (initFunctor n).obj K
  have hI : s ⋙ initFunctor n = (Functor.const _).obj I := Functor.pi_ext _ _ fun t =>
    Bridge.sliceFunctor_comp_eval_of_ne (i := Fin.last n) (j := t.castSucc)
      (Fin.castSucc_lt_last t).ne K
  have hj : s ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last n) = 𝟭 _ :=
    Bridge.sliceFunctor_comp_eval_self (Fin.last n) K
  obtain ⟨ι', hι'⟩ := exists_embedding_of_eq (congrArg₂ Functor.prod' hI hj)
    (F := Z.slice (Fin.last n) K) (G := chainDiagrams n C)
    (R := fun a => chainsIn (SSet.stdSimplex.obj a.2) (A a.1))
    { app := fun c => ι.app (op (s.obj c.unop))
      naturality := fun _ _ f => ι.naturality (s.map f.unop).op } fun c => hι _
  let ι₀ : classifyingDiagram (A I : SSet.{u}) ⟶
      (Functor.prod' ((Functor.const _).obj I) (𝟭 _)).op ⋙ chainDiagrams n C :=
    { app := fun c => (core ((ihom (SSet.stdSimplex.obj c.unop)).obj (A I : SSet.{u}))).ι ≫
        (ihom _).map (A I).ι
      naturality := fun c c' f => by
        have e : (ihom (SSet.stdSimplex.{u}.obj c.unop)).map ((MonoidalClosed.pre
            ((NDelta.overFunctor.{u} n).map (𝟙 I))).app C) = 𝟙 _ := by
          rw [CategoryTheory.Functor.map_id, MonoidalClosed.pre_id]
          exact CategoryTheory.Functor.map_id _ _
        exact congrArg (fun t => ((core _).ι ≫ (ihom _).map (A I).ι) ≫ t ≫
          (MonoidalClosed.pre (SSet.stdSimplex.map f.unop)).app _) e.symm }
  have hm : ∀ c, Mono (ι₀.app c) := fun c => mono_chainsIn _ _
  obtain ⟨θ, -⟩ := exists_natIso_comp_eq ι' ι₀ hm fun c =>
    @InfinityCat.exists_iso_comp_eq_of_range_eq _ _ _ _ _ (hι' c.unop).1 (hm c) (hι' c.unop).2
  exact ⟨θ⟩

end Slices

/-! ## Diagrams of coCartesian edges -/

section Diagrams

/-- An edge of a product has a coCartesian value if its two sides do. -/
theorem isCoCartesianEdge_of_sides {K X V W : SSet.{u}} {w : W ⟶ V} (hw : IsCoCartesianFibration w)
    (Ψ : K ⊗ X ⟶ W) (k : K _⦋1⦌) (x : X _⦋1⦌)
    (h₁ : IsCoCartesianEdge w (Ψ.app _ ((K.σ 0 (K.δ 1 k), x) : (K ⊗ X) _⦋1⦌)))
    (h₂ : IsCoCartesianEdge w (Ψ.app _ ((k, X.σ 0 (X.δ 0 x)) : (K ⊗ X) _⦋1⦌))) :
    IsCoCartesianEdge w (Ψ.app _ ((k, x) : (K ⊗ X) _⦋1⦌)) := by
  let t : W _⦋2⦌ := Ψ.app _ ((K.σ 0 k, X.σ 1 x) : (K ⊗ X) _⦋2⦌)
  have hδ : ∀ (i : Fin 3) (k' : K _⦋1⦌) (x' : X _⦋1⦌), K.δ i (K.σ 0 k) = k' →
      X.δ i (X.σ 1 x) = x' → W.δ i t = Ψ.app _ ((k', x') : (K ⊗ X) _⦋1⦌) := by
    rintro i _ _ rfl rfl
    exact (δ_naturality_apply Ψ i _).symm
  rw [← hδ 1 k x (δ_comp_σ_succ_apply (n := 1) 0 k) (δ_comp_σ_self_apply (n := 1) (1 : Fin 2) x)]
  refine Straightening.isCoCartesianEdge_long hw t ?_ ?_
  · rw [hδ 2 (K.σ 0 (K.δ 1 k)) x
      (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) k)
      (δ_comp_σ_succ_apply (n := 1) (1 : Fin 2) x)]
    exact h₁
  · rw [hδ 0 k (X.σ 0 (X.δ 0 x)) (δ_comp_σ_self_apply (n := 1) 0 k)
      (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl x)]
    exact h₂

variable (G O N : SSet.{u}) {V W : SSet.{u}} (w : W ⟶ V)

/-- The diagrams of coCartesian edges. -/
abbrev coCartesianDiagrams : ((ihom O).obj ((ihom G).obj W ⊗ N)).Subcomplex :=
  Subcomplex.range ((ihom O).map ((ihom G).map (Straightening.leftPart w).ι ▷ N))

/-- The values of diagrams. -/
def diagramValue (W : SSet.{u}) : (G ⊗ O) ⊗ (ihom O).obj ((ihom G).obj W ⊗ N) ⟶ W :=
  (α_ _ _ _).hom ≫ G ◁ ((ihom.ev O).app _ ≫ fst _ _) ≫ (ihom.ev G).app W

variable {G O N}

/-- The values of a family of diagrams. -/
theorem whiskerLeft_comp_diagramValue {K : SSet.{u}} (t : K ⟶ (ihom O).obj ((ihom G).obj V ⊗ N)) :
    (G ⊗ O) ◁ t ≫ diagramValue G O N V = (α_ _ _ _).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry t ≫ fst _ _) := by
  rw [MonoidalClosed.uncurry_eq (MonoidalClosed.uncurry t ≫ _), MonoidalClosed.uncurry_eq t]
  rfl

/-- Families of diagrams are determined by their values and their projections. -/
theorem diagrams_ext {K : SSet.{u}} {t t' : K ⟶ (ihom O).obj ((ihom G).obj V ⊗ N)}
    (h₁ : (G ⊗ O) ◁ t ≫ diagramValue G O N V = (G ⊗ O) ◁ t' ≫ diagramValue G O N V)
    (h₂ : MonoidalClosed.uncurry t ≫ snd _ _ = MonoidalClosed.uncurry t' ≫ snd _ _) : t = t' := by
  rw [whiskerLeft_comp_diagramValue, whiskerLeft_comp_diagramValue, Iso.cancel_iso_hom_left] at h₁
  exact MonoidalClosed.uncurry_injective
    (CartesianMonoidalCategory.hom_ext _ _ (MonoidalClosed.uncurry_injective h₁) h₂)

/-- The values of the images of diagrams. -/
theorem diagramValue_comp : diagramValue G O N W ≫ w =
    (G ⊗ O) ◁ (ihom O).map ((ihom G).map w ▷ N) ≫ diagramValue G O N V := by
  ext m ⟨⟨g, o⟩, x⟩
  rfl

/-- The projections of the images of diagrams. -/
theorem uncurry_comp_map_snd {K : SSet.{u}} (t : K ⟶ (ihom O).obj ((ihom G).obj W ⊗ N)) :
    MonoidalClosed.uncurry (t ≫ (ihom O).map ((ihom G).map w ▷ N)) ≫ snd _ _ =
      MonoidalClosed.uncurry t ≫ snd _ _ := by
  rw [MonoidalClosed.uncurry_natural_right, Category.assoc, whiskerRight_snd]

variable {w}

/-- Diagrams whose edges have coCartesian values are diagrams of coCartesian edges. -/
theorem mem_coCartesianDiagrams {m : SimplexCategoryᵒᵖ}
    (s : ((ihom O).obj ((ihom G).obj W ⊗ N)).obj m)
    (h : ∀ (φ : m ⟶ op ⦋1⦌) (o : O _⦋1⦌) (g : G _⦋1⦌), IsCoCartesianEdge w
      ((diagramValue G O N W).app _ ((g, o), ((ihom O).obj ((ihom G).obj W ⊗ N)).map φ s))) :
    s ∈ (coCartesianDiagrams G O N w).obj m := by
  have key : ∀ k (φ : m ⟶ k) (o : O.obj k) k' (ψ : k ⟶ k') (g : G.obj k'),
      (s.app k φ o).1.app k' ψ g ∈ (Straightening.leftPart w).obj k' := fun k φ o k' ψ g e => by
    let χ : k ⟶ op ⦋1⦌ := ψ ≫ e.op
    have h₁ := ConcreteCategory.congr_hom ((s.app k φ o).1.naturality e.op ψ) g
    have h₂ := congrArg (fun t => t.1.app (op ⦋1⦌) (𝟙 (op ⦋1⦌)) (G.map e.op g))
      (ConcreteCategory.congr_hom (s.naturality χ φ) o)
    refine (Eq.trans ?_ (h₂.trans (Eq.trans ?_ h₁))) ▸ h (φ ≫ χ) (O.map χ o) (G.map e.op g)
    · exact congrArg (fun t : m ⟶ op ⦋1⦌ => (s.app (op ⦋1⦌) t (O.map χ o)).1.app (op ⦋1⦌) (𝟙 _)
        (G.map e.op g)) (Category.comp_id (φ ≫ χ))
    · exact congrArg (fun t : k ⟶ op ⦋1⦌ => (s.app k φ o).1.app (op ⦋1⦌) t (G.map e.op g))
        (Category.comp_id χ)
  have := FoundationalLemmas.Joyal.mono_whiskerRight
    (s := (ihom G).map (Straightening.leftPart w).ι) N
  refine mem_range_ihom_map _ _ fun k φ o => ?_
  obtain ⟨a, ha⟩ := exists_ihom_map_ι (s.app k φ o).1 (key k φ o)
  exact ⟨(a, (s.app k φ o).2), Prod.ext ha rfl⟩

/-- Diagrams of coCartesian edges have coCartesian values. -/
theorem isCoCartesianEdge_diagramValue {b : ((ihom O).obj ((ihom G).obj W ⊗ N)) _⦋1⦌}
    (hb : b ∈ (coCartesianDiagrams G O N w).obj (op ⦋1⦌)) (k : (G ⊗ O : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge w ((diagramValue G O N W).app _ (k, b)) := by
  obtain ⟨z, rfl⟩ := hb
  exact Straightening.isCoCartesianEdge_of_mem ((z.app _ (𝟙 _) k.2).1.app _ (𝟙 _) k.1).2

/-- A diagram that varies by equivalences consists of coCartesian edges if its members do. -/
theorem range_core_liftedPart_le [Quasicategory V] (hw : IsCoCartesianFibration w)
    (A : ((ihom O).obj ((ihom G).obj V ⊗ N)).Subcomplex) :
    Subcomplex.range ((core (liftedPart ((ihom O).map ((ihom G).map w ▷ N)) A
      (coCartesianDiagrams G O N w) : SSet.{u})).ι ≫ (liftedPart _ A _).ι) ≤
        coCartesianDiagrams G O N w := by
  rintro m _ ⟨s, rfl⟩
  refine mem_coCartesianDiagrams _ fun φ o g => isCoCartesianEdge_of_sides hw (diagramValue G O N W)
    (g, o) _ ?_ ?_
  · have := hw.1
    have : Quasicategory W := quasicategory_of_innerFibration w
    let k := (G ⊗ O : SSet.{u}).δ 1 ((g, o) : (G ⊗ O : SSet.{u}) _⦋1⦌)
    have h := (s.2 φ.unop).map
      ((liftedPart _ A _).ι ≫ lift (SSet.const k) (𝟙 _) ≫ diagramValue G O N W)
    refine cast (congrArg _ ?_)
      (isCoCartesianEdge_of_isInvertibleEdge hw.1 _ ((isInvertibleEdge_iff_edge _).1 h))
    let x := ((ihom O).obj ((ihom G).obj W ⊗ N)).map φ s.1.1
    exact congrArg (fun t => (diagramValue G O N W).app _ (t, x)) (const_app_one k x)
  · have h := s.1.2.2 (SimplexCategory.δ 0 ≫ φ.unop)
    rw [op_comp, Functor.map_comp_apply] at h
    exact isCoCartesianEdge_diagramValue ((coCartesianDiagrams G O N w).map
      (SimplexCategory.σ 0).op h) _

/-- The diagrams of coCartesian edges form a left fibration over the diagrams below. -/
theorem leftFibrations_coCartesianDiagrams (hw : IsCoCartesianFibration w) :
    leftFibrations ((coCartesianDiagrams G O N w).ι ≫ (ihom O).map ((ihom G).map w ▷ N)) := by
  have hl : leftFibrations ((Straightening.leftPart w).ι ≫ w) :=
    FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge
      (Straightening.isCoCartesianFibration_leftPart hw)
      (Straightening.isCoCartesianEdge_leftPart hw)
  have h := leftFibrations_ihom_map (FoundationalLemmas.SigmaInfinity.leftFibrations_whiskerRight
    (leftFibrations_ihom_map hl G) N) O
  have := FoundationalLemmas.Joyal.mono_whiskerRight
    (s := (ihom G).map (Straightening.leftPart w).ι) N
  refine (MorphismProperty.cancel_left_of_respectsIso leftHornInclusions.{u}.rlp
    (Subcomplex.toRange ((ihom O).map ((ihom G).map (Straightening.leftPart w).ι ▷ N))) _).1 ?_
  rw [Subcomplex.toRange_ι_assoc, ← CategoryTheory.Functor.map_comp, ← comp_whiskerRight,
    ← CategoryTheory.Functor.map_comp]
  exact h

end Diagrams

/-! ## Algebras with points -/

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- The infinity-category of the composite algebras of shape `I` with points. -/
abbrev pointedAlgebras (q : V ⟶ NFin.{u}) (w : W ⟶ V) (k : SegalGamma)
    (I : Fin n → SimplexCategory) : ((ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj W ⊗ NDelta.{u} n)).Subcomplex :=
  liftedPart ((ihom _).map ((ihom (gammaUnder.{u}.obj (op k))).map w ▷ NDelta.{u} n))
    ((compositeAlg (deltaPower.proj q n k) I).image ((ihom _).map (deltaPower q n k).ι))
    (coCartesianDiagrams _ _ _ w)

variable (h : IsPointing q w)

include h

/-- The composite algebras of a shape form an infinity-category. -/
theorem quasicategory_image_compositeAlg (k : SegalGamma) (I : Fin n → SimplexCategory) :
    Quasicategory ((compositeAlg (deltaPower.proj q n k) I).image
      ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι) : SSet.{u}) := by
  have := Bridge.innerFibration_deltaPower_proj h.isSymmetricMonoidal (n := n) k
  have : Quasicategory (compositeAlg (deltaPower.proj q n k) I : SSet.{u}) := by
    rw [← Bridge.predAlg_isComposite]
    exact quasicategory_inf_fullSubcomplex _ _
  have := mono_comp (compositeAlg (deltaPower.proj q n k) I).ι
    ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)
  rw [Subcomplex.image_eq_range]
  exact quasicategory_of_iso (asIso (Subcomplex.toRange _))

/-- The composite algebras of a shape with points form an infinity-category. -/
theorem quasicategory_pointedAlgebras (k : SegalGamma) (I : Fin n → SimplexCategory) :
    Quasicategory (pointedAlgebras q w k I : SSet.{u}) := by
  have := h.isCoCartesianFibration.1
  have := innerFibration_whiskerRight ((ihom (gammaUnder.{u}.obj (op k))).map w) (NDelta.{u} n)
  have := quasicategory_image_compositeAlg h k I
  exact quasicategory_liftedPart

/-- Chains of algebras with points are chains of composite algebras whose members have points. -/
theorem chainsIn_pointedAlgebras (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    chainsIn (SSet.stdSimplex.obj (K (Fin.last n)))
      (pointedAlgebras q w k ((initFunctor n).obj K)) =
        ((algLevel (deltaPower.proj q n k) ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map (deltaPower q n k).ι).app (op K))).preimage
            (((gammaAmbientMap w n).app k).app (op K)) ⊓ coCartesianMembers w n k K := by
  have := h.isCoCartesianFibration.1
  have := innerFibration_whiskerRight ((ihom (gammaUnder.{u}.obj (op k))).map w) (NDelta.{u} n)
  have := quasicategory_image_compositeAlg h k ((initFunctor n).obj K)
  have : Quasicategory V := by
    have := h.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
    exact quasicategory_of_innerFibration q
  refine (chainsIn_liftedPart (SSet.stdSimplex.obj (K (Fin.last n)))
    (leftFibrations_coCartesianDiagrams (O := NDelta.over.{u} ((initFunctor n).obj K))
      h.isCoCartesianFibration) (range_core_liftedPart_le h.isCoCartesianFibration
        ((compositeAlg (deltaPower.proj q n k) _).image ((ihom _).map (deltaPower q n k).ι)))).trans
          (congrArg₂ (fun a b => Subcomplex.preimage a _ ⊓ b) ?_ rfl)
  exact (Bridge.range_core_image _ _).symm

namespace PointedMorita

variable (P : PointedMorita q w n)

/-- The levels of the algebras with points consist of the chains of such algebras. -/
theorem range_pointedι (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    Subcomplex.range ((P.pointedι.app k).app (op K)) =
      chainsIn (SSet.stdSimplex.obj (K (Fin.last n)))
        (pointedAlgebras q w k ((initFunctor n).obj K)) := by
  rw [(P.isEmbedding_pointedι k K).2, (P.isEmbedding_plainι k K).2]
  exact (chainsIn_pointedAlgebras h k K).symm

/-- **Algebras with points are complete in the last direction**, that of the maps of algebras. -/
theorem isCompleteSegalSpace_slice_last (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    IsCompleteSegalSpace ((P.pointed.obj k).slice (Fin.last n) K) := by
  obtain ⟨e⟩ := nonempty_slice_last_iso (P.pointedι.app k) (fun I => pointedAlgebras q w k I)
    (fun K => ⟨(P.isEmbedding_pointedι k K).1, P.range_pointedι h k K⟩) K
  exact (@Checks.ClassifyingDiagram.isCompleteSegalSpace _
    (quasicategory_pointedAlgebras h k _)).of_iso e.symm

end PointedMorita

end Supplements

end
