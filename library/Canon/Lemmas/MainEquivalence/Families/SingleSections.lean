import Canon.Lemmas.MainEquivalence.Families.ConstantValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.TupleColours

/-!
# Single sections among tuples of sections over one space

The objects of `constantFamily` in one position are the images of single sections
(`exists_ofSections_of_proj`), and the value of an edge of single sections is this edge
(`constantValues_pushHom_ofSections`).
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {B E Z : SSet.{w}} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The values of a single section are this section. -/
theorem constantValues_ofSections {d : SimplexCategoryᵒᵖ}
    (y : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}).obj d) :
    constantValues (isCorrespondenceSection_sectionsToSimplex (X := FinPtd.of 1) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z) (snd _ _ ≫ b) p b
      (pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _) y) =
      SubOperation.levelMap _ ≫ SSet.yonedaEquiv.symm y ≫ (underlying _).ι := by
  have hs : sectionsEvaluation p b = Z ◁ (underlying _).ι ≫ familiesMap p (b ▷ NFin.{w}) :=
    MonoidalClosed.uncurry_natural_left _ _
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [uncurry_eq_familiesMap, uncurry_eq_familiesMap, whiskerLeft_constantValues,
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, ← hs]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _ ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, partPoints.toSpace, lift_fst, partPoints.toIdentity,
        pullback.lift_snd_assoc, constantParts, pullback.lift_snd_assoc, lift_snd, whiskerLeft_fst]
    · rw [Category.assoc, partPoints.toSpace, lift_snd, constantParts, pullback.lift_fst_assoc,
        whiskerLeft_snd]
  · refine (constantValues_proj _).trans (Eq.trans ?_ (congrArg
      (SubOperation.levelMap _ ≫ SSet.yonedaEquiv.symm y ≫ ·) (fibre_ι_comp _ _)).symm)
    rw [SSet.comp_const, SSet.comp_const]
    exact congrArg nerveMap (SubOperation.toFinPtd_constChain (X := FinPtd.of 1) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) _)

/-- Sections over one space are determined by their values. -/
theorem eq_of_constantValues_eq {n : ℕ} {σ : ComposableArrows FinPtd.{w} n}
    {s s' : partPoints (constantOperations Z) σ ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
    (hs' : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s')
    (h : constantValues hs = constantValues hs') : s = s' := by
  have e := whiskerLeft_constantValues hs
  rw [h, whiskerLeft_constantValues] at e
  let r : partPoints (constantOperations Z) σ ⟶ Z ⊗ nerve (SubOperation (𝟭 FinPtd.{w}) σ) :=
    lift (pullback.snd _ _ ≫ snd _ _) (pullback.fst _ _)
  have hr : r ≫ constantParts Z σ = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, constantParts, pullback.lift_fst, lift_snd, Category.id_comp]
    · rw [Category.assoc, constantParts, pullback.lift_snd, comp_lift, lift_fst, lift_snd_assoc,
        pullback.condition, Category.id_comp, ← comp_lift, lift_fst_snd, Category.comp_id]
  have := r ≫= e
  rw [reassoc_of% hr, reassoc_of% hr] at this
  exact this.symm

/-- The part of a single position. -/
abbrev singlePart : SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) 0) :=
  ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩

/-- Families over the parts of one position are constant. -/
theorem hom_eq_singlePart {T : SSet.{w}}
    (V : nerve (SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) 0)) ⟶ T) :
    V = SubOperation.levelMap _ ≫
      SSet.yonedaEquiv.symm (V.app (op ⦋0⦌) (nerveEquiv.symm singlePart)) := by
  have hx : ∀ y : SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) 0), y = singlePart := by
    rintro ⟨i, j, l, h, h', r⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    obtain rfl := Subsingleton.elim (α := Fin 1) l 0
    exact congrArg (SubOperation.mk _ _ _ _ _) (Subsingleton.elim (α := Fin 1) r 0)
  have e : 𝟙 (nerve (SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) 0))) =
      SSet.const (nerveEquiv.symm singlePart) := by
    ext d F
    refine CategoryTheory.Functor.hext (fun i => hx _) fun i j f => ?_
    have key : ∀ {a b : SubOperation (𝟭 FinPtd.{w}) (constChain (FinPtd.of.{w} 1) 0)}
        (_ : a = singlePart) (_ : b = singlePart) (g : a ⟶ b), g ≍ 𝟙 singlePart := by
      rintro _ _ rfl rfl g
      exact heq_of_eq (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
    exact key (hx _) (hx _) _
  rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  exact (Category.id_comp V).symm.trans ((congrArg (· ≫ V) e).trans (SSet.const_comp _ _))

theorem constantValues_singlePart_mem
    {s : partPoints (constantOperations Z) (constChain (FinPtd.of.{w} 1) 0) ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p _ s) :
    (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm singlePart) ∈
      (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (constantValues_proj hs) (op ⦋0⦌))
    (nerveEquiv.symm singlePart)
  exact h.trans ((positionsVertex_eq singlePart).trans (congrArg nerveEquiv.symm
    (CategoryTheory.Functor.congr_obj (SubOperation.toFinPtd_constChain (X := FinPtd.of 1)
      (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) 0) singlePart)))

theorem sectionsToSimplex_eq_of_value {s : partPoints (constantOperations Z)
      (constChain (FinPtd.of.{w} 1) (unop (op ⦋0⦌)).len) ⟶ E}
    (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p _ s)
    (m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}).obj (op ⦋0⦌))
    (hm : m.1 = (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm singlePart)) :
    sectionsToSimplex (X := FinPtd.of 1) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z) p b
      (pullback.snd _ _ ≫ snd _ _) m = s := by
  refine eq_of_constantValues_eq _ hs ((constantValues_ofSections m).trans ?_)
  refine Eq.trans (congrArg (SubOperation.levelMap _ ≫ ·) ?_) (hom_eq_singlePart _).symm
  exact (SSet.yonedaEquiv_symm_comp m (underlying _).ι).trans (congrArg SSet.yonedaEquiv.symm hm)

/-- **The objects in one position are single sections.** -/
theorem exists_ofSections_of_proj (M : (constantFamily b p) _⦋0⦌)
    (hM : (constantFamily.proj b p).app _ M = nerveEquiv.symm (FinPtd.of.{w} 1)) :
    ∃ m, (constantFamily.ofSections b p).app (op ⦋0⦌) m = M := by
  obtain ⟨σ, s, hs⟩ := M
  have hσ : σ = constChain (FinPtd.of.{w} 1) 0 := hM
  clear hM
  subst hσ
  obtain ⟨m, hm⟩ : ∃ m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌,
      m.1 = (constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm singlePart) :=
    ⟨⟨_, constantValues_singlePart_mem hs⟩, rfl⟩
  exact ⟨m, congrArg (Sigma.mk _) (Subtype.ext (sectionsToSimplex_eq_of_value hs m hm))⟩

/-- The value of an edge of single sections is the edge. -/
theorem constantValues_pushHom_ofSections
    (d : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}).obj (op ⦋1⦌))
    (c : Fin 1) :
    (constantValues (isCorrespondenceSection_sectionsToSimplex (X := FinPtd.of 1) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z) (snd _ _ ≫ b) p b
      (pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _) d)).app (op ⦋1⦌)
        (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := constChain (FinPtd.of.{w} 1) 1) c)).edge =
      d.1 := by
  rw [constantValues_ofSections]
  have e : (SubOperation.levelMap (constChain (FinPtd.of.{w} 1) 1)).app (op ⦋1⦌)
      (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := constChain (FinPtd.of.{w} 1) 1) c)).edge =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w})) := by
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl
  exact congrArg Subtype.val ((congrArg ((SSet.yonedaEquiv.symm d).app (op ⦋1⦌)) e).trans
    (yonedaEquiv_symm_app_id d))

/-- The same for an edge that is equal to one of single sections. -/
theorem constantValues_pushHom_of_eq {X : (constantFamily b p) _⦋1⦌}
    {d : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}).obj (op ⦋1⦌)}
    (hX : X = (constantFamily.ofSections b p).app _ d) (c : Fin (X.1.obj 1).card) :
    (constantValues X.2.2).app (op ⦋1⦌)
        (nerve.edgeMk (pushHom (π := 𝟭 FinPtd.{w}) (σ := X.1) c)).edge = d.1 := by
  subst hX
  exact constantValues_pushHom_ofSections d c

theorem exists_position_of_eq {X : (constantFamily b p) _⦋1⦌}
    {d : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}).obj (op ⦋1⦌)}
    (hX : X = (constantFamily.ofSections b p).app _ d) (c : Fin (X.1.obj 1).card) :
    ∃ c' : Fin (X.1.obj 0).card,
      positionMap (𝟭 FinPtd.{w}) (X.1.map (homOfLE (Fin.zero_le 1))) c' = some c ∧
        ∀ a, a = c' := by
  subst hX
  refine ⟨(0 : Fin 1), ?_, fun a => Subsingleton.elim (α := Fin 1) _ _⟩
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

end SatakeTheory.MainEquivalence
