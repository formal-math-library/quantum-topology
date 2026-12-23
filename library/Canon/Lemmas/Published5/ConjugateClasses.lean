/-
Classes of maps of nerves whose base point moves along any edge.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.PointedMaps
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ClassesComparison
import Canon.Lemmas.FurtherNotions.GradedExtension.ChartAlongEdge
import Canon.Lemmas.Published5.ConjugateExtension
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwoGroupNerve

/-!
# Classes of a map whose base point moves along any edge

Let `φ` be a map from the nerve of a group to the nerve of the Picard 2-group of a braided fusion
category. A homotopy from the realisation of `φ` to a based map may move the base point along any
edge. Such an edge carries an invertible module category, and the homotopy conjugates the classes of
the module categories on the loops by the class of that one. So the class of the based map depends
on the edge, unless the classes on the loops commute with all others.

* `Published5.ConjugateExtension.loopClass`: the class of the module category on a loop.
* `Published5.ConjugateExtension.IsClassAlongEdge`: the classes of based maps reached from `φ`.
* `Published5.ConjugateExtension.commute_loopClass`: if only one is reached, the classes on the
  loops commute with all others.
* `Published5.ConjugateExtension.exists_not_existsUnique`: a map from which more are reached.
-/

noncomputable section

namespace Published5.ConjugateExtension

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
  CartesianMonoidalCategory Opposite Simplicial AlgebraicTopology

open BimodClass FurtherTheory SemisimpleModuleCat

open scoped MonoidalLeftAction

universe w

section Classes

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

attribute [local instance] PicardClasses.group

section Data

variable {J : Type} [Category.{w + 2} J] (D : (picardTwoGroup k C).NerveData J)

/-- The Picard class on a morphism. -/
def classOn {a b : J} (f : a ⟶ b) : PicardClasses k C :=
  PicardClasses.mk (D.obj f)

/-- Composites go to products. -/
theorem classOn_comp {a b c : J} (f : a ⟶ b) (g : b ⟶ c) :
    classOn D (f ≫ g) = classOn D f * classOn D g :=
  (mk_mul_mk ⟨D.comp rfl, D.isComposite rfl⟩).symm

/-- Identities go to one. -/
theorem classOn_id (a : J) : classOn D (𝟙 a) = 1 := by
  have h := classOn_comp D (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  exact mul_eq_left.1 h.symm

end Data

section Homotopy

open scoped CategoryTheory.Prod

variable {J : Type} [Category.{w + 2} J] (K : nerve J ⊗ Δ[1] ⟶ picardNerve C)

/-- The Picard class on the edge over an object. -/
def vertical (j : J) : PicardClasses k C :=
  PicardClasses.mk ((show (picardTwoGroup k C).Simplex (Fin 2) from
    K.app (op ⦋1⦌) (FurtherNotions.verticalEdge (ComposableArrows.mk₀ j))).edge 0 1 (Fin.zero_le _))

/-- A homotopy conjugates the classes by those on its vertical edges. -/
theorem classOn_mul_vertical {i j : J} (f : i ⟶ j) :
    classOn (NerveData.ofMap (SSet.ι₀ ≫ K)) f * vertical K j =
      vertical K i * classOn (NerveData.ofMap (SSet.ι₁ ≫ K)) f := by
  let D := NerveData.ofMap (S := picardTwoGroup k C) (nerve.toCylinder J ≫ K)
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le (1 : Fin 2))
  have hv (a : J) : classOn D ((𝟙 a, u) : (a, (0 : Fin 2)) ⟶ (a, 1)) = vertical K a :=
    congrArg PicardClasses.mk (FurtherNotions.GradedExtension.obj_vertical K a)
  have h₀ : classOn D ((f, 𝟙 0) : (i, (0 : Fin 2)) ⟶ (j, 0)) =
      classOn (NerveData.ofMap (SSet.ι₀ ≫ K)) f :=
    congrArg (fun X => classOn X f) (FurtherNotions.GradedExtension.comap_sectL_ofMap K 0)
  have h₁ : classOn D ((f, 𝟙 1) : (i, (1 : Fin 2)) ⟶ (j, 1)) =
      classOn (NerveData.ofMap (SSet.ι₁ ≫ K)) f :=
    congrArg (fun X => classOn X f) (FurtherNotions.GradedExtension.comap_sectL_ofMap K 1)
  rw [← h₀, ← h₁, ← hv, ← hv, ← classOn_comp, ← classOn_comp]
  exact congrArg (classOn D) (Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) rfl)

end Homotopy

variable {G : Type (w + 2)} [Group G]

/-- The vertex of the nerve of a group. -/
abbrev vertex (G : Type (w + 2)) [Group G] : (nerve (SingleObj G)) _⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star G)

/-- The Picard class on a loop. -/
def loopClass (φ : nerve (SingleObj G) ⟶ picardNerve C) (g : G) : PicardClasses k C :=
  classOn (NerveData.ofMap (S := picardTwoGroup k C) φ)
    (show SingleObj.star G ⟶ SingleObj.star G from g)

/-- A homotopy conjugates it by the class on its vertical edge. -/
theorem loopClass_mul_vertical (K : nerve (SingleObj G) ⊗ Δ[1] ⟶ picardNerve C) (g : G) :
    loopClass (SSet.ι₀ ≫ K) g * vertical K (SingleObj.star G) =
      vertical K (SingleObj.star G) * loopClass (SSet.ι₁ ≫ K) g :=
  classOn_mul_vertical K _

/-- A based homotopy does not change it. -/
theorem loopClass_eq_of_homotopy {K : nerve (SingleObj G) ⊗ Δ[1] ⟶ picardNerve C}
    {φ : nerve (SingleObj G) ⟶ picardNerve C}
    (hK : (SSet.Subcomplex.ofSimplex (vertex G)).ι ▷ Δ[1] ≫ K =
      fst _ _ ≫ (SSet.Subcomplex.ofSimplex (vertex G)).ι ≫ φ) (g : G) :
    loopClass (SSet.ι₀ ≫ K) g = loopClass (SSet.ι₁ ≫ K) g := by
  have hv : vertical K (SingleObj.star G) = 1 := by
    refine Eq.trans ?_ (classOn_id (NerveData.ofMap (S := picardTwoGroup k C) φ) (SingleObj.star G))
    have h : K.app (op ⦋1⦌) (FurtherNotions.verticalEdge (vertex G)) =
        φ.app (op ⦋1⦌) ((nerve (SingleObj G)).σ 0 (vertex G)) :=
      ConcreteCategory.congr_hom (congr_app hK (op ⦋1⦌))
        ((⟨(nerve (SingleObj G)).σ 0 (vertex G),
          (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩⟩,
            SSet.stdSimplex.objEquiv.symm (𝟙 _)) : _ × _)
    refine congrArg (fun z => PicardClasses.mk
      ((show (picardTwoGroup k C).Simplex (Fin 2) from z).edge 0 1 (Fin.zero_le _)))
        (h.trans (congrArg (φ.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)))
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  simpa [hv] using loopClass_mul_vertical K g

/-- The class `c` contains a based map homotopic to `φ`, by a homotopy that moves the base point
along an edge. -/
def IsClassAlongEdge (φ : nerve (SingleObj G) ⟶ picardNerve C)
    (c : PointedHomotopyClasses (nerveClassifyingSpace G)
      (SSet.pointedRealization (picardPoint C))) : Prop :=
  let φ' : (nerveClassifyingSpace G).right ⟶ (SSet.pointedRealization (picardPoint C)).right :=
    SSet.toTop.map φ
  ∃ (f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C))
    (H : φ'.hom.Homotopy f.right.hom) (e : (picardNerve C) _⦋1⦌),
    (Quotient.functor PointedTopCat.homotopic).map f = c ∧
      ∀ t, H (t, (nerveClassifyingSpace G).pt) =
        SSet.simplexMap e (stdSimplexHomeomorphUnitInterval.symm t)

/-- Every class of invertible module categories is on an edge along which the base point moves. -/
theorem exists_isClassAlongEdge (φ : nerve (SingleObj G) ⟶ picardNerve C) (m : PicardClasses k C) :
    ∃ (ψ : {ψ : nerve (SingleObj G) ⟶ picardNerve C // ψ.app _ (vertex G) = picardPoint C})
      (f : nerveClassifyingSpace G ⟶ SSet.pointedRealization (picardPoint C)),
      f.right = SSet.toTop.map ψ.1 ∧
        IsClassAlongEdge φ ((Quotient.functor PointedTopCat.homotopic).map f) ∧
          ∀ g, loopClass φ g * m = m * loopClass ψ.1 g := by
  have := kanComplex_picardNerve C
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  induction m using Quot.ind with | _ M => ?_
  obtain ⟨e, h₀, h₁, hM⟩ := exists_edge_δ_eq (picardGroupoidPresentation (C := C))
    (φ.app _ (vertex G)) (picardPoint C) M
  obtain ⟨K, hK, hKe⟩ := FurtherNotions.exists_homotopy_along φ (vertex G) e h₀
  have hb : (SSet.ι₁ ≫ K).app _ (vertex G) = picardPoint C := by
    rw [← FurtherNotions.δ_zero_verticalEdge, hKe]
    exact h₁
  obtain ⟨H, hH⟩ := FurtherNotions.exists_homotopy_toTop hK rfl (vertex G)
  refine ⟨⟨SSet.ι₁ ≫ K, hb⟩, Under.homMk (SSet.toTop.map (SSet.ι₁ ≫ K)) (by
    ext
    exact (SSet.toTop_map_realizationPoint _ (vertex G)).trans
      (congrArg SSet.realizationPoint hb)), rfl, ⟨_, H, e, rfl, fun t =>
        (hH t).trans (by rw [hKe])⟩, fun g => ?_⟩
  have hv : vertical K (SingleObj.star G) = Quot.mk _ M := by
    rw [vertical, hKe]
    exact congrArg PicardClasses.mk hM
  rw [← hv]
  exact (congrArg (fun φ => loopClass φ g * _) hK).symm.trans (loopClass_mul_vertical K g)

/-- **Classes of a map whose base point moves along any edge.** If there is only one such class, the
classes on the loops commute with all classes. -/
theorem commute_loopClass {φ : nerve (SingleObj G) ⟶ picardNerve C}
    (h : ∃! c, IsClassAlongEdge φ c) (g : G) (m : PicardClasses k C) :
    loopClass φ g * m = m * loopClass φ g := by
  have := kanComplex_picardNerve C
  obtain ⟨ψ, f, hf, hψ, hφ⟩ := exists_isClassAlongEdge φ m
  obtain ⟨ψ₁, f₁, hf₁, hψ₁, hφ₁⟩ := exists_isClassAlongEdge φ 1
  obtain ⟨e, he⟩ := SSet.exists_quot_equiv_pointedHomotopyClasses (B := nerve (SingleObj G))
    (vertex G) (picardPoint C)
  have h₁ := e.injective (((he ψ f hf).trans (h.unique hψ hψ₁)).trans (he ψ₁ f₁ hf₁).symm)
  have h₂ : loopClass ψ.1 g = loopClass ψ₁.1 g :=
    congrArg (Quot.lift (fun ψ => loopClass ψ.1 g) fun ψ ψ' ⟨K, h₀, h₁, hK⟩ => by
      rw [← h₀, ← h₁, loopClass_eq_of_homotopy hK]) h₁
  have h₃ := hφ₁ g
  rw [mul_one, one_mul] at h₃
  rw [hφ, h₂, h₃]

end Classes

/-- **A map with more than one class along edges.** It sends the loops to the components of a
braided crossed extension. -/
theorem exists_not_existsUnique :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (_ : IsFusion ℂ C.carrier)
      (G : Type 2) (_ : Group G) (_ : Finite G) (X : BraidedGCrossedExtension ℂ G C.carrier),
      ∀ φ : nerve (SingleObj G) ⟶ picardNerve C,
        (∀ g : G, ((NerveData.ofMap (S := picardTwoGroup ℂ C) φ).obj
          (show SingleObj.star G ⟶ SingleObj.star G from g)).1 =
            X.gradedExtension.componentModule g) →
          ¬ ∃! c, IsClassAlongEdge φ c := by
  obtain ⟨C, hb, hf, G, hG, hG', X, g, s, hX⟩ := exists_not_isEquivalent_componentModule
  refine ⟨C, hb, hf, G, hG, hG', X, fun φ hφ h => hX ?_⟩
  let _ := PicardClasses.group (k := ℂ) (C := C)
  have hm (a b : G) : loopClass φ (a * b) = loopClass φ b * loopClass φ a :=
    classOn_comp (NerveData.ofMap (S := picardTwoGroup ℂ C) φ)
      (show SingleObj.star G ⟶ SingleObj.star G from b) (show SingleObj.star G ⟶ _ from a)
  have h₁ : loopClass φ (s * g * s⁻¹) = loopClass φ g := mul_left_cancel (a := loopClass φ s)
    (by rw [← hm, inv_mul_cancel_right, hm, commute_loopClass h])
  rw [← hφ, ← hφ]
  exact (FurtherTheory.PicardClosure.bimodClassOf_eq_iff _ _).1
    (congrArg (fun u => (PicardClasses.toSubgroup u).1.1) h₁)

end Published5.ConjugateExtension

end
