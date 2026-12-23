import Canon.Models.FurtherTheory.FirstVertex.Localization
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedRectification.InvertibleEdge
import Canon.Lemmas.InfinityCat.DerivedRectification.Strings
import Canon.Lemmas.InfinityCat.DerivedRectification.Transformation

/-!
# The derived infinity-category as a localisation of fibrant complexes

The nerve of the category of simplices of the derived infinity-category maps to it by first
vertices, and this is a localisation.  The rectification sends it to the nerve of fibrant
complexes, and the comparison makes it inverse, up to equivalence, to the map from that nerve.
So the map from the nerve of fibrant complexes and chain maps to the derived infinity-category is
the localisation at the quasi-isomorphisms.

## Main results

* `InfinityCat.isLocalizationAt_derivedOfFibrant`
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory CochainComplex.HomComplex CobordismGeneral.Localisation
  CobordismGeneral.FirstVertex

noncomputable section

namespace InfinityCat

open DGNerve EnrichedDGCategory DerivedRectification

variable (A : Type u) [Category.{v} A] [Abelian A]

namespace DerivedRectification

variable {A}

/-- The homotopy starts at the first vertex map. -/
theorem ι₀_comparison :
    ι₀ ≫ comparison A = CobordismGeneral.FirstVertex.firstVertex (derivedInfinityCategory A) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Frame.simplex_ext rfl fun _ _ _ _ _ => HEq.rfl)

/-- The nerve of the first object functor is the first vertex map. -/
theorem nerveMap_firstObjectFunctor :
    nerveMapOfSmallHom (firstObjectFunctor A) =
      CobordismGeneral.FirstVertex.firstVertex (nerve (IsFibrantComplex A).FullSubcategory) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine CategoryTheory.Functor.ext (fun j => ?_) fun i j f => ?_
  · exact (congrArg (fun F : ComposableArrows _ (s.obj j).1.unop.len => F.obj 0)
      (s.map (homOfLE (Fin.zero_le j))).2).symm
  · have key : ∀ {x y x' y' : Fin ((s.obj 0).1.unop.len + 1)} (hx : x = x') (hy : y = y')
        (h : x ⟶ y) (h' : x' ⟶ y'), ((s.obj 0).2 : ComposableArrows _ _).map h =
          eqToHom (congrArg _ hx) ≫ ((s.obj 0).2 : ComposableArrows _ _).map h' ≫
            eqToHom (congrArg _ hy.symm) := by
      rintro x y _ _ rfl rfl h h'
      obtain rfl : h = h' := Subsingleton.elim _ _
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    change ((s.obj i).2 : ComposableArrows _ _).map _ ≫ eqToHom _ = _
    refine (congrArg (· ≫ _) (CategoryTheory.Functor.congr_hom
      (s.map (homOfLE (Fin.zero_le i))).2.symm _)).trans ?_
    have hij : (s.map (homOfLE (Fin.zero_le j))).1.unop.toOrderHom 0 =
        (s.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom
          ((s.map f).1.unop.toOrderHom 0) := by
      rw [Subsingleton.elim (homOfLE (Fin.zero_le j)) (homOfLE (Fin.zero_le i) ≫ f), s.map_comp]
      rfl
    refine Eq.trans ?_ (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _)
      (key rfl hij _ (homOfLE ((s.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom.monotone
        (Fin.zero_le _))))).symm
    have aux : ∀ {X V V' W Y U U' : (IsFibrantComplex A).FullSubcategory} (M : V ⟶ V')
        (a : X = V) (b : V' = W) (c : W = Y) (a' : X = U) (d : U = V) (e : V' = U') (b' : U' = Y),
        (eqToHom a ≫ M ≫ eqToHom b) ≫ eqToHom c =
          eqToHom a' ≫ (eqToHom d ≫ M ≫ eqToHom e) ≫ eqToHom b' := by
      intros
      subst_vars
      simp
    exact aux _ _ _ _ _ _ _ _

/-- The mixed cochain of a first vertex along an operator that keeps it is a
quasi-isomorphism. -/
theorem exists_mixedSeq_eq_ofHom {n l : ℕ} (σ : Simplex ℤ (ChainComplex A ℤ) n)
    (θ : Fin (l + 1) →o Fin (n + 1)) {a : Fin (n + 1)} (ha : a = 0) (hθ : θ 0 = 0)
    (c : Fin 0 → Fin (n + 1)) :
    ∃ φ : vertexComplex σ a ⟶ totalComplex (σ.map θ),
      QuasiIso φ ∧ mixedSeq σ θ a c = Cochain.ofHom φ := by
  subst ha
  have : QuasiIso (firstVertexSection σ) := (firstVertexEquiv σ).symm.quasiIso_hom
  have := quasiIso_restrictTotal σ θ hθ
  refine ⟨firstVertexSection σ ≫ restrictTotal σ θ, inferInstance, ?_⟩
  refine Cochain.ext _ _ fun p q hpq => ?_
  obtain rfl : p = q := by omega
  refine Eq.trans ?_ (Cochain.ofHom_v _ p).symm
  refine Eq.trans ?_ (mixed_v_restrictX σ OrderHom.id θ 0 (fun _ => 0) p p hpq).symm
  refine totalX_ext (σ.map θ) fun k d hd s _ => ?_
  refine (mixedSeq_v_component σ θ 0 c p p hpq hd.isMonotoneUpTo s).trans (Eq.trans ?_
    (mixed_v_component σ θ (r := 0) (v := fun _ => 0) p p hpq hd.isMonotoneUpTo rfl s).symm)
  refine entry_congr σ (fun i _ => ?_) _ _ _ _
  unfold append
  split_ifs with h
  · obtain rfl := Nat.le_zero.1 h
    rfl
  · rfl

/-- The identification with the reindexed totalisation is an isomorphism. -/
theorem isIso_toTotal {n l : ℕ} (σ : Simplex ℤ (ChainComplex A ℤ) n)
    (θ : Fin (l + 1) →o Fin (n + 1)) {z : Simplex ℤ (ChainComplex A ℤ) l} (h : z = σ.map θ) :
    IsIso (toTotal σ θ h) := by
  unfold toTotal
  infer_instance

/-- The comparison is an invertible transformation. -/
theorem areNaturallyEquivalent_firstVertex :
    AreNaturallyEquivalent (firstVertex (derivedInfinityCategory A))
      (nerveMapOfSmallHom (rectification A) ≫ derivedOfFibrant A) := by
  refine ⟨comparison A, ι₀_comparison, ι₁_comparison, fun k => ?_⟩
  refine isInvertibleEdge_mk' ?_
  let e : (nerve (derivedInfinityCategory A).Elements ⊗ (Δ[1] : SSet)) _⦋1⦌ :=
    yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
  rw [SSet.yonedaEquiv_comp]
  let F := chainFrame e.1
  have hvert : F.vertex 0 = 0 :=
    congrArg (fun f : e.1.obj 0 ⟶ e.1.obj 0 => f.1.unop.toOrderHom 0) (e.1.map_id 0)
  have hop : F.op 1 0 = 0 :=
    congrArg (fun f => f.1.unop.toOrderHom 0) (k.map_id 0)
  obtain ⟨φ, hφ, heq⟩ :=
    exists_mixedSeq_eq_ofHom F.base (F.op 1) hvert hop (F.vertex ∘ Fin.elim0)
  have := isIso_toTotal F.base (F.op 1) (F.simplex_eq 1)
  have hq : QuasiIso (φ ≫ toTotal F.base (F.op 1) (F.simplex_eq 1)) := inferInstance
  refine @isInvertibleEdge_of_value _ _ _ _ _ (φ ≫ toTotal F.base (F.op 1) (F.simplex_eq 1)) hq ?_
  refine (F.piece_false_true_eq (g := choice e.2) isChain_zero_one fun t => t.elim0).trans ?_
  rw [heq]
  exact (Cochain.ofHom_comp _ _).symm

end DerivedRectification

/-- The map from the nerve of fibrant complexes inverts the quasi-isomorphisms. -/
theorem isInvertibleEdge_derivedOfFibrant_app
    (e : (nerve (IsFibrantComplex A).FullSubcategory) _⦋1⦌)
    (he : QuasiIso (e : ComposableArrows (IsFibrantComplex A).FullSubcategory 1).hom.hom) :
    (derivedInfinityCategory A).IsInvertibleEdge ((derivedOfFibrant A).app _ e) :=
  @isInvertibleEdge_of_value _ _ _ _ _
    ((ChainComplex.cochainComplexEquivalence A).functor.map
      (e : ComposableArrows (IsFibrantComplex A).FullSubcategory 1).hom.hom)
    ((quasiIso_cochainComplexEquivalence_functor_map_iff _).2 he) rfl

/-- The map from the nerve of the category of fibrant complexes to the derived infinity-category
is the localisation at the quasi-isomorphisms. -/
theorem isLocalizationAt_derivedOfFibrant :
    IsLocalizationAt
      (nerveEdges ((HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).inverseImage
        (IsFibrantComplex A).ι)) (derivedOfFibrant A) := by
  let D := derivedInfinityCategory A
  let p := derivedOfFibrant A
  let R := rectification A
  obtain ⟨L, i, hL, hi⟩ := exists_isLocalizationAt
    (nerveEdges ((HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).inverseImage
      (IsFibrantComplex A).ι))
  have : Quasicategory L := hL
  have hD : Quasicategory D := inferInstance
  obtain ⟨g, hg⟩ := exists_extension hi hD p fun e he =>
    isInvertibleEdge_derivedOfFibrant_app A e he
  obtain ⟨q, hq⟩ := exists_extension (isLocalizationAt_firstVertex D) hL
    (nerveMapOfSmallHom R ≫ i) fun e he => hi.1 _ (quasiIso_rectification_map _ he)
  have hfv : NatEquiv (firstVertex D) (nerveMapOfSmallHom R ≫ p) :=
    natEquiv_of_areNaturallyEquivalent areNaturallyEquivalent_firstVertex
  have hDD : NatEquiv (q ≫ g) (𝟙 D) := by
    refine natEquiv_of_comp (isLocalizationAt_firstVertex D) hD ?_
    rw [Category.comp_id, ← Category.assoc]
    refine natEquiv_trans (natEquiv_comp_right hq g) ?_
    rw [Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left _ hg) (natEquiv_symm hfv)
  have hpq : NatEquiv (p ≫ q) i := by
    refine natEquiv_of_comp
      (isLocalizationAt_firstVertex (nerve (IsFibrantComplex A).FullSubcategory)) hL ?_
    rw [← Category.assoc, ← firstVertex_naturality, Category.assoc, ← nerveMap_firstObjectFunctor]
    refine natEquiv_trans (natEquiv_comp_left _ hq) ?_
    rw [← Category.assoc, elementsMap, nerveMap_comp_nerveMapOfSmallHom]
    exact natEquiv_symm (natEquiv_nerveMapOfSmallHom_comp hi.1 (stringComparison A)
      fun c => quasiIso_stringComparison_app c)
  have hLL : NatEquiv (g ≫ q) (𝟙 L) := by
    refine natEquiv_of_comp hi hL ?_
    rw [Category.comp_id, ← Category.assoc]
    exact natEquiv_trans (natEquiv_comp_right hg q) hpq
  exact isLocalizationAt_of_natEquiv inferInstance hD
    (isLocalizationAt_comp_of_isEquivalence hi
      ⟨hL, hD, q, areNaturallyEquivalent_of_natEquiv (natEquiv_symm hLL),
        areNaturallyEquivalent_of_natEquiv hDD⟩) hg

end InfinityCat
