import Canon.Lemmas.CobordismProgram.HalfDualizable.Endomorphism
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedInvariance
import Canon.Lemmas.StandardForms.AnySize.HalfDualizableMap
import Canon.Lemmas.StandardForms.AnySize.RightAdjoints

/-!
# Half dualizable objects and the monoidal structure, in any universe

A map of symmetric monoidal complete 2-fold Segal spaces induces a braided monoidal functor of the
homotopy categories, for all symmetric monoidal structures that the `Γ`-objects induce on them.  It
carries a duality to a duality and preserves right adjoints, which may be conjugated by isomorphisms
of their ends.  So the identity map shows that half dualizability reads the same in every induced
symmetric monoidal structure.

## Main results

* `StandardForms.AnySize.isHalfDualizable_iff_induced`: the symmetric monoidal structure.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram (coevaluation_comp_whiskerRight coevaluation_comp_whiskerRight_mate
  exists_related_evaluation_map isIso_mate_iff_exists_coevaluation
  isSymmetricMonoidal_truncationOne)

noncomputable section

namespace StandardForms.AnySize

/-- The condition of half dualizability for a morphism `S` of an object `x` of the homotopy category
of the truncation, in a given symmetric monoidal structure. -/
abbrev IsRelatedTwist (X : NUpleSimplicialSpace.{w} 2)
    [MonoidalCategory (hoCat ((truncation 1 1).obj X))]
    [BraidedCategory (hoCat ((truncation 1 1).obj X))] (x : hoCat ((truncation 1 1).obj X))
    (S : x ⟶ x) : Prop :=
  ∃ (y : hoCat ((truncation 1 1).obj X)) (p : ExactPairing x y),
    IsRightAdjointHom X ((β_ x y).hom ≫ p.evaluation') (p.coevaluation' ≫ S ▷ y)

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}

/-- A map of symmetric monoidal complete 2-fold Segal spaces carries an evaluation with a twisted
coevaluation as right adjoint to one again, whatever the induced symmetric monoidal structures. -/
theorem IsRelatedTwist.map (hC : IsSymmetricMonoidalComplete C)
    (hC' : IsSymmetricMonoidalComplete C') (Z : C ⟶ C')
    [m : MonoidalCategory (hoCat ((truncation 1 1).obj (C.obj (1 : ℕ))))]
    [s : SymmetricCategory (hoCat ((truncation 1 1).obj (C.obj (1 : ℕ))))]
    (h : Nonempty (@InducedComparisons _ (C ⋙ truncation 1 1) m s))
    [m' : MonoidalCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ))))]
    [s' : SymmetricCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ))))]
    (h' : Nonempty (@InducedComparisons _ (C' ⋙ truncation 1 1) m' s'))
    {x : hoCat ((truncation 1 1).obj (C.obj (1 : ℕ)))} {S : x ⟶ x}
    (hS : IsRelatedTwist (C.obj (1 : ℕ)) x S) :
    IsRelatedTwist (C'.obj (1 : ℕ)) ((hoCat.map ((truncation 1 1).map (Z.app (1 : ℕ)))).obj x)
      ((hoCat.map ((truncation 1 1).map (Z.app (1 : ℕ)))).map S) := by
  obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map (C ⋙ truncation 1 1)
    (C' ⋙ truncation 1 1) m s h (isSymmetricMonoidal_truncationOne hC.1) m' s' h'
    (Functor.whiskerRight Z (truncation 1 1))
  exact @exists_related_evaluation_map _ _ m s _ _ m' s' _ b
    (fun f g => IsRightAdjointHom (C.obj (1 : ℕ)) f g)
    (fun f g => IsRightAdjointHom (C'.obj (1 : ℕ)) f g) (.map (Z.app (1 : ℕ)))
    (isRightAdjointHom_conj_iso_of_complete hC') x S hS

/-- **The choice is harmless.** Half dualizability is the condition read in any symmetric monoidal
structure that the `Γ`-object induces on the homotopy category. -/
theorem isHalfDualizable_iff_induced (hC : IsSymmetricMonoidalComplete C)
    [m : MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) := by
  intro x'
  have hA : IsSymmetricMonoidal (C ⋙ truncation 1 1) := isSymmetricMonoidal_truncationOne hC.1
  have h₀ := hoSymmMonoidal_nonempty_comparisons hA
  have hid : hoCat.map ((truncation 1 1).map ((𝟙 C : C ⟶ C).app (1 : ℕ))) = 𝟭 _ := hoCat.map_id _
  constructor
  · rintro ⟨y, p, S, hS⟩
    have key := @IsRelatedTwist.map _ _ hC hC (𝟙 C) (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2 h₀
      m s h _ S.hom ⟨y, p, hS⟩
    rw [hid] at key
    obtain ⟨y', p', h'⟩ := key
    exact ⟨y', p', S, h'⟩
  · rintro ⟨y, p, S, hS⟩
    have key := @IsRelatedTwist.map _ _ hC hC (𝟙 C) m s h (hoSymmMonoidal hA).1
      (hoSymmMonoidal hA).2 h₀ _ S.hom ⟨y, p, hS⟩
    rw [hid] at key
    obtain ⟨y', p', h'⟩ := key
    exact ⟨y', p', S, h'⟩

/-! ### Other forms of the condition -/

/-- An object is half dualizable exactly when, for some dual, an evaluation has a right adjoint
whose endomorphism of the object under the duality is invertible. -/
theorem isHalfDualizable_iff_mate (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (_ : ExactPairing x' y)
        (f : 𝟙_ _ ⟶ x' ⊗ y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ ε_ x' y) f ∧
          IsIso ((λ_ x').inv ≫ (tensorRightHomEquiv (𝟙_ _) x' y x').symm f) := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  intro x'
  constructor
  · rintro ⟨y, p, S, hf⟩
    refine ⟨y, p, _, hf, ?_⟩
    refine (congrArg IsIso (?_ : _ = S.hom)).mpr S.isIso_hom
    rw [Iso.inv_comp_eq, Equiv.symm_apply_eq]
    exact (coevaluation_comp_whiskerRight p S.hom).symm
  · rintro ⟨y, p, f, hf, hs⟩
    refine ⟨y, p, asIso ((λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ _) _ y _).symm f), ?_⟩
    exact (congrArg (IsRightAdjointHom (C.obj (1 : ℕ)) _)
      (coevaluation_comp_whiskerRight_mate p f)).mpr hf

/-- An object is half dualizable exactly when, for some dual, some coevaluation is right adjoint to
some evaluation turned around by the braiding; the two need not satisfy the triangle identities with
each other. -/
theorem isHalfDualizable_iff_coevaluation (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p q : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation') q.coevaluation' := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  refine (isHalfDualizable_iff_mate hC x).trans ?_
  constructor
  · rintro ⟨y, p, f, hf, hs⟩
    obtain ⟨q, rfl⟩ := (isIso_mate_iff_exists_coevaluation p f).1 hs
    exact ⟨y, p, q, hf⟩
  · rintro ⟨y, p, q, hf⟩
    exact ⟨y, p, _, hf, (isIso_mate_iff_exists_coevaluation p _).2 ⟨q, rfl⟩⟩

/-! ### Isomorphic objects -/

/-- Isomorphic objects are half dualizable together. -/
theorem isHalfDualizable_of_iso (hC : IsSymmetricMonoidalComplete C)
    {x x₂ : (C.obj (1 : ℕ)).Obj}
    (e : (hoCat.mk (toTruncObj x₂) : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ≅
      hoCat.mk (toTruncObj x))
    (h : IsHalfDualizable hC x) : IsHalfDualizable hC x₂ := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  obtain ⟨y, p, q, hf⟩ := (isHalfDualizable_iff_coevaluation hC x).1 h
  refine (isHalfDualizable_iff_coevaluation hC x₂).2
    ⟨y, @exactPairingCongrLeft _ _ _ _ _ y p e, @exactPairingCongrLeft _ _ _ _ _ y q e, ?_⟩
  have h' := isRightAdjointHom_conj_iso_of_complete hC (whiskerRightIso e y) (Iso.refl _) hf
  refine (congrArg₂ (IsRightAdjointHom _) ?_ ?_).mp h'
  · change e.hom ▷ y ≫ ((β_ _ y).hom ≫ p.evaluation') ≫ 𝟙 _ =
      (β_ _ y).hom ≫ y ◁ e.hom ≫ p.evaluation'
    rw [Category.comp_id, BraidedCategory.braiding_naturality_left_assoc]
  · exact Category.id_comp _

/-- Half dualizability only depends on the path component of the object. -/
theorem isHalfDualizable_iff_of_π₀_eq (hC : IsSymmetricMonoidalComplete C)
    {x x₂ : (C.obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x₂) :
    IsHalfDualizable hC x ↔ IsHalfDualizable hC x₂ := by
  let φ := (C.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op
  have h' : SSet.π₀.mk (φ.app (op ⦋0⦌) x) = SSet.π₀.mk (φ.app (op ⦋0⦌) x₂) :=
    (SSet.mapπ₀_mk φ x).symm.trans ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ x₂))
  obtain ⟨e⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (X := (C ⋙ truncation 1 1).obj (1 : ℕ)) (x := toTruncObj x) (y := toTruncObj x₂) h'
  exact ⟨isHalfDualizable_of_iso hC e.symm, isHalfDualizable_of_iso hC e⟩

/-- **The space of half dualizable objects is a union of path components**: a simplex lies in it
exactly when some vertex of it is half dualizable. -/
theorem mem_halfDualizableCore_iff_exists (hC : IsSymmetricMonoidalComplete C)
    {Δ : SimplexCategoryᵒᵖ} (s : (C.obj (1 : ℕ)).core.obj Δ) :
    s ∈ (halfDualizableCore hC).obj Δ ↔
      ∃ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC ((C.obj (1 : ℕ)).core.map v.op s) := by
  refine ⟨fun h ↦ ⟨_, h (SimplexCategory.const ⦋0⦌ Δ.unop 0)⟩, fun ⟨v, hv⟩ w ↦ ?_⟩
  refine (isHalfDualizable_iff_of_π₀_eq hC ?_).1 hv
  rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
  exact π₀_mk_vertex_eq (K := (C.obj (1 : ℕ)).core) s _ _

/-! ### Invertible evaluations -/

/-- An invertible evaluation makes the object half dualizable. -/
theorem isHalfDualizable_of_isIso_evaluation (hC : IsSymmetricMonoidalComplete C)
    (x : (C.obj (1 : ℕ)).Obj) :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
    ∀ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
      IsIso p.evaluation' → IsHalfDualizable hC x := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  intro x' y p hp
  let i : x' ⊗ y ≅ 𝟙_ _ := β_ x' y ≪≫ asIso p.evaluation'
  refine (isHalfDualizable_iff_mate hC x).2 ⟨y, p, i.inv, isRightAdjointHom_iso hC i, ?_⟩
  show IsIso ((λ_ x').inv ≫ i.inv ▷ x' ≫ (α_ x' y x').hom ≫ x' ◁ p.evaluation' ≫ (ρ_ x').hom)
  infer_instance

end StandardForms.AnySize
