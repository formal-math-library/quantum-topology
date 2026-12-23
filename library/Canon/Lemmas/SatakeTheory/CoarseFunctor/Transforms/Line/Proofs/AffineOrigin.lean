import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.Compactification
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Isomorphisms

/-!
# The origin of affine space

The direct image of the unit crystal from the origin of affine space maps to the unit crystal, and
the cone of this map is zero at the origin.  The cohomology along the affine space of this direct
image is a shift of the unit crystal.

## Main result

* `SatakeTheory.Transforms.exists_originTriangle`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack
open CartesianMonoidalCategory (fst snd lift)
open AlgebraicGeometry (Spec IsClosedImmersion IsOpenImmersion IsSeparated IsProper Smooth
  LocallyOfFiniteType QuasiCompact)
open DerivedGeometry.ClosedSupport (pointRange)

namespace SatakeTheory.Transforms

variable (k : Type u) [Field k]

/-- The origin of affine space. -/
def affineOrigin (n : ℕ) : Over.mk (𝟙 (Spec (.of k))) ⟶ affineSpace k n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval 0)))
    ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext fun x => MvPolynomial.eval_C x))).trans (Spec.map_id _)))

variable [CharZero k]

open Crystals

variable {k}

omit [CharZero k] in
/-- Each prestack is its product with the base. -/
theorem isProduct_toFinal (X : ClassicalPrestack k) :
    IsProduct (BasedFunctor.id X.toBasedCategory) X.toFinal :=
  have : IsIso (base k).pointsProjection := inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat k))))
  have : IsIso (ClassicalPrestack.pointsMap (BasedFunctor.id X.toBasedCategory)) :=
    inferInstanceAs (IsIso (𝟙 _))
  IsPullback.of_horiz_isIso ⟨rfl⟩

/-- **Direct images along closed immersions** are zero along maps whose points lie off the closed
subscheme. -/
theorem IsDirectImage.isZero_pull {Z Q : Over (Spec (.of k))} {i : Z ⟶ Q} [IsClosedImmersion i.left]
    {M : Crystals (schemePoints Z)} {D : Crystals (schemePoints Q)}
    (hD : IsDirectImage (schemeMap i) M D) (hi : HasDirectImages (schemeMap i))
    {E : ClassicalPrestack k} (c : E.toBasedCategory ⥤ᵇ (schemePoints Q).toBasedCategory)
    (hc : ∀ z, Disjoint (pointRange (c.obj z)) (Set.range i.left)) :
    IsZero ((pull c).obj D) := by
  let U : Q.left.Opens :=
    ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let j : Over.mk (U.ι ≫ Q.hom) ⟶ Q := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hj : Set.range j.left = (Set.range i.left)ᶜ := AlgebraicGeometry.Scheme.Opens.range_ι U
  have h := isZero_pull_iff.1 (isZero_pull_of_disjoint hi hD j (hj ▸ disjoint_compl_left))
  exact isZero_pull_iff.2 fun y ⟨z, hz⟩ => h y (hz ▸ (range_ofFunctorMap_obj j).ge
    (show pointRange (c.obj z) ⊆ Set.range j.left from hj ▸ (hc z).subset_compl_right))

/-- **The cohomology of direct images from a point** of affine space. -/
theorem IsDirectImage.nonempty_cohomology_iso {n : ℕ}
    {o : Over.mk (𝟙 (Spec (.of k))) ⟶ affineSpace k n}
    {M : Crystals (schemePoints (Over.mk (𝟙 (Spec (.of k)))))}
    {D : Crystals (schemePoints (affineSpace k n))} (hD : IsDirectImage (schemeMap o) M D)
    (ho : HasDirectImages (schemeMap o))
    {R : Crystals (schemePoints (affineSpace k n)) ⥤ Crystals (base k)}
    (adj : pull (schemePoints (affineSpace k n)).toFinal ⊣ R) :
    Nonempty ((pull (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toFinal).obj (R.obj D) ≅
      M⟦-(2 * n : ℤ)⟧) := by
  let S : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let A := affineSpace k n
  have : Smooth S.hom := inferInstanceAs (Smooth (𝟙 _))
  have : QuasiCompact S.hom := inferInstanceAs (QuasiCompact (𝟙 _))
  have : IsProper S.hom := inferInstanceAs (IsProper (𝟙 _))
  obtain ⟨T, _, _, j, _, h⟩ := exists_compactification (k := k) n
  have : IsProper (snd T S).left := inferInstanceAs (IsProper (pullback.snd T.hom S.hom))
  have : IsProper (T ⊗ S).hom := inferInstanceAs (IsProper (pullback.fst T.hom S.hom ≫ T.hom))
  let s : S ⟶ A ⊗ S := lift o (𝟙 S)
  let z : S ⟶ T ⊗ S := lift (o ≫ j) (𝟙 S)
  have hz : s ≫ j ▷ S = z := by simp [s, z]
  have : IsClosedImmersion z.left := isClosedImmersion_left z
  have hz' := hasDirectImages_schemeMap z
  have := hz'.isRightAdjoint_pull
  have := (hasDirectImages_schemeMap (snd T S)).isRightAdjoint_pull
  let a := Adjunction.ofIsRightAdjoint (pull (schemeMap z))
  let b := Adjunction.ofIsRightAdjoint (pull (schemeMap (snd T S)))
  have hD' : IsDirectImage (schemeMap z) M _ := ⟨_, a.isUniversalArrowTo_unit M⟩
  have hP : IsProduct (schemeMap (fst A S)) (schemeMap (snd A S)) :=
    isProduct_schemeMap (IsPullback.of_hasPullback A.hom S.hom)
  have := hP.isLeftAdjoint_pull
  let c := Adjunction.ofIsLeftAdjoint (pull (schemeMap (snd A S)))
  have hS : IsSupportedOn (j ▷ S) ((pull (schemeMap z)).leftAdjoint.obj M) := fun K _ _ y hy =>
    isZero_pull_of_disjoint hz' hD' y (hy.mono_right (by
      rintro _ ⟨x, rfl⟩
      exact ⟨s.left x, by rw [← hz]; rfl⟩))
  obtain ⟨i⟩ := h S b c
  obtain ⟨e, -⟩ := exists_pull_id (f := schemeMap z) (g := schemeMap (snd T S)) (by
    rw [schemeMap_comp, show z ≫ snd T S = 𝟙 S by simp [z], schemeMap_id])
  let l := (a.comp b).leftAdjointUniq (Adjunction.id.ofNatIsoRight e.symm)
  have : IsOpenImmersion (j ▷ S).left := by
    rw [Over.whiskerRight_left]
    infer_instance
  have : Mono (j ▷ S) := Over.mono_of_mono_left _
  have sq₁ := (IsPullback.id_horiz s).paste_vert (IsKernelPair.id_of_mono (j ▷ S))
  rw [Category.comp_id, hz] at sq₁
  have : IsIso (fst A S) := ⟨lift (𝟙 A) (Over.mkIdTerminal.from A),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (Over.mkIdTerminal.hom_ext _ _), by simp⟩
  have sq₂ : IsPullback (𝟙 S) s o (fst A S) := .of_horiz_isIso
    ⟨(Category.id_comp o).trans (CartesianMonoidalCategory.lift_fst o (𝟙 S)).symm⟩
  obtain ⟨_, h₁⟩ := hD'.baseChange hz' (isCartesian_schemeMap sq₁)
  obtain ⟨_, h₂⟩ := hD.baseChange ho (isCartesian_schemeMap sq₂)
  obtain ⟨t, -⟩ := h₂.exists_iso h₁
  obtain ⟨r⟩ := (isProduct_toFinal _).nonempty_obj_iso (b := (schemePoints S).toFinal) hP adj c D
  exact ⟨r ≪≫ (pull (schemeMap (snd A S))).rightAdjoint.mapIso t ≪≫
    ((shiftFunctorCompIsoId _ (2 * n : ℤ) (-(2 * n)) (by simp)).app _).symm ≪≫
      (shiftFunctor _ (-(2 * n : ℤ))).mapIso ((i.app ⟨_, hS⟩).symm ≪≫ l.app M)⟩

variable (k)

/-- **The direct image from the origin** of affine space, and its cohomology. -/
theorem exists_originTriangle (n : ℕ) :
    ∃ (D C : Crystals (schemePoints (affineSpace k n))) (κ : D ⟶ 𝟙_ _) (p : 𝟙_ _ ⟶ C)
      (q : C ⟶ D⟦(1 : ℤ)⟧), Triangle.mk κ p q ∈ distTriang _ ∧
      IsZero ((pull (schemeMap (affineOrigin k n))).obj C) ∧
      (∀ {E : ClassicalPrestack k}
        (c : E.toBasedCategory ⥤ᵇ (schemePoints (affineSpace k n)).toBasedCategory),
        (∀ z, Disjoint (pointRange (c.obj z)) (Set.range (affineOrigin k n).left)) →
          IsZero ((pull c).obj D)) ∧
      ∀ {E W : ClassicalPrestack k}
        {u : E.toBasedCategory ⥤ᵇ (schemePoints (affineSpace k n)).toBasedCategory}
        {w : E.toBasedCategory ⥤ᵇ W.toBasedCategory}, IsProduct u w →
          ∀ {R : Crystals E ⥤ Crystals W}, (pull w ⊣ R) →
            Nonempty (R.obj ((pull u).obj D) ≅ (𝟙_ (Crystals W))⟦-(2 * n : ℤ)⟧) := by
  have : LocallyOfFiniteType (affineSpace k n).hom :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))).2
        (RingHom.finiteType_algebraMap.2 inferInstance)
  have : QuasiCompact (affineSpace k n).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsSeparated (affineSpace k n).hom := inferInstanceAs (IsSeparated (Spec.map _))
  let o := affineOrigin k n
  have : IsClosedImmersion o.left := isClosedImmersion_left o
  have ho := hasDirectImages_schemeMap o
  have := ho.isRightAdjoint_pull
  have hδ := (Adjunction.ofIsRightAdjoint (pull (schemeMap o))).isUniversalArrowTo_unit
    ((pull (schemeMap o)).obj (𝟙_ _))
  obtain ⟨κ, hκ⟩ := (hδ (𝟙_ _)).2 (𝟙 _)
  obtain ⟨C, p, q, hT⟩ := distinguished_cocone_triangle κ
  have hD : IsDirectImage (schemeMap o) _ _ := ⟨_, hδ⟩
  refine ⟨_, C, κ, p, q, hT, (isZero_pull_and_isIso_map hδ hκ hT).1,
    fun c hc => hD.isZero_pull ho c hc, fun {E W u w} h R adj => ?_⟩
  have := (isProduct_toFinal (schemePoints (affineSpace k n))).isLeftAdjoint_pull
  let a := Adjunction.ofIsLeftAdjoint (pull (schemePoints (affineSpace k n)).toFinal)
  obtain ⟨r⟩ := (isProduct_toFinal _).nonempty_obj_iso (b := W.toFinal) h a adj _
  obtain ⟨t⟩ := hD.nonempty_cohomology_iso ho a
  have := isIso_pointsProjection_base (k := k)
  have : IsIso (pointsMap (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toFinal) := this
  obtain ⟨g, -, hg⟩ := exists_inverse (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toFinal
  obtain ⟨e, -⟩ := exists_pull_id hg
  obtain ⟨v⟩ := nonempty_pull_shift_iso g (-(2 * n : ℤ))
  obtain ⟨v'⟩ := nonempty_pull_shift_iso W.toFinal (-(2 * n : ℤ))
  exact ⟨r.symm ≪≫ (pull W.toFinal).mapIso ((e.app _).symm ≪≫ (pull g).mapIso (t ≪≫
    (shiftFunctor _ _).mapIso (Functor.Monoidal.εIso (pull (schemeMap o))).symm) ≪≫ v) ≪≫ v'⟩

end SatakeTheory.Transforms

end
