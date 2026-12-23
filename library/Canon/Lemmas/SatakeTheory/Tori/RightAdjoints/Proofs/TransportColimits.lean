import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.PointValues
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.PushedTensor

/-!
# Transport preserves small colimits in each variable

Let some objects of a family on correspondences with values in modules over dg algebras form a
coCartesian fibration.  Along an operator with one output, for which tuples of sections on the
operations have universal pushes to the output that preserve small colimits in each variable, so
does transport.  The pushes are left adjoints of pullback after the tensor product.

See more: Lurie, *Higher algebra*, 2.1.3 and 3.1.1.

## Main definitions and results

* `SatakeTheory.HasCocontinuousPush`, `SatakeTheory.HasOutputPush`: the conditions on a map of spaces
  and on the operations over an output.
* `SatakeTheory.exists_family_of_constant`: universal edges between families of sections.
* `SatakeTheory.preservesSmallColimits_of_carries_of_family`: transport with universal edges to values
  that preserve small colimits.
* `SatakeTheory.preservesSmallColimits_of_carries_of_constant`: transport of a family whose values at
  the inputs are constant but for one that preserves small colimits.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionBase)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

section Push

variable {S T : SSet.{u + 1}} {s : S ⟶ DGAlgebra k} {t : T ⟶ DGAlgebra k}

/-- Tuples of sections along a space have universal transformations to pullbacks along the map `g`
of spaces, which preserve small colimits in each variable. -/
def HasCocontinuousPush (g : S ⟶ T) (hg : g ≫ t = s) : Prop :=
  ∀ (K : SSet.{u + 1}) (r : ℕ) (F : Fin r → (K ⟶ (underlying
    (coCartesianSectionsProj (moduleFamilyProj k) (s ▷ NFin.{u + 1})) : SSet.{u + 1}))) (j : Fin r),
    SSet.PreservesSmallColimits.{u} (F j) →
    (∀ i ≠ j, ∃ y, AreNaturallyEquivalent (F i) (SSet.const y)) →
    ∃ N : K ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (t ▷ NFin.{u + 1})) :
      SSet.{u + 1}), SSet.PreservesSmallColimits.{u} N ∧ ∃ x pr u, IsUniversalTransformation
        (fun i => F i ≫ (underlying _).ι) (N ≫ (underlying _).ι) g hg x pr u

/-- The left adjoint of pullback after the tensor product gives such transformations. -/
theorem hasCocontinuousPush_dgPointsMap {X V : Prestack k} {φ : X ⟶ V}
    (hφ : Prestack.IsUniversallyLeftAdjointable φ) :
    HasCocontinuousPush (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) :=
  fun _ _ _ i hi hF => exists_isUniversalTransformation_of_constant hφ i hi hF

/-- **Pushes of tuples pulled back from spaces** preserve small colimits in each variable. -/
theorem HasCocontinuousPush.exists_isUniversalTransformation {g : S ⟶ T} {hg : g ≫ t = s}
    (h : HasCocontinuousPush g hg) {K : SSet.{u + 1}} {r : ℕ} {R : Fin r → SSet.{u + 1}}
    {b : ∀ i, R i ⟶ DGAlgebra k} (F : ∀ i, K ⟶ (underlying
      (coCartesianSectionsProj (moduleFamilyProj k) (b i ▷ NFin.{u + 1})) : SSet.{u + 1}))
    (f : ∀ i, S ⟶ R i) (hf : ∀ i, f i ≫ b i = s) (j : Fin r)
    (hj : SSet.PreservesSmallColimits.{u} (F j))
    (hj' : ∀ i ≠ j, ∃ y, AreNaturallyEquivalent (F i) (SSet.const y)) :
    ∃ N : K ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (t ▷ NFin.{u + 1})) :
      SSet.{u + 1}), SSet.PreservesSmallColimits.{u} N ∧ ∃ x pr u, IsUniversalTransformation
        (fun i => (F i ≫ (underlying _).ι) ≫ sectionsPullback (moduleFamilyProj k) (f i) (hf i))
        (N ≫ (underlying _).ι) g hg x pr u := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := innerFibration_moduleFamilyProj k
  let Q : ∀ i, (underlying (coCartesianSectionsProj (moduleFamilyProj k) (b i ▷ NFin.{u + 1})) :
      SSet.{u + 1}) ⟶
        underlying (coCartesianSectionsProj (moduleFamilyProj k) (s ▷ NFin.{u + 1})) := fun i =>
    fibreMap (sectionsPullback (moduleFamilyProj k) (f i) (hf i)) (sectionsPullback_proj _ _ _)
      (NFin.pt 1)
  have hQ : ∀ i, Q i ≫ (underlying _).ι =
      (underlying _).ι ≫ sectionsPullback (moduleFamilyProj k) (f i) (hf i) := fun i =>
    Straightening.fibreMap_ι _ _ _
  have hq : ∀ {S : SSet.{u + 1}} (s : S ⟶ DGAlgebra k), Quasicategory (underlying
      (coCartesianSectionsProj (moduleFamilyProj k) (s ▷ NFin.{u + 1})) : SSet.{u + 1}) :=
    fun _ => MarkedPair.quasicategory_sectionsAt hp
  obtain ⟨N, hN, x, pr, u, h⟩ := h K r (fun i => F i ≫ Q i) j
    (PresentableObj.preservesSmallColimits_comp hj ((preservesSmallColimits_iff _).2 fun J hJ =>
      preservesColimitsOfShape_fibre_sectionsPullback (f j) (hf j) rfl (Q j) (hQ j) hJ))
    fun i hi => by
      obtain ⟨y, hy⟩ := hj' i hi
      exact ⟨(Q i).app _ y, by rw [← const_comp]; exact hy.comp_right (Q i)⟩
  have e : (fun i => (F i ≫ Q i) ≫ (underlying _).ι) = fun i => (F i ≫ (underlying _).ι) ≫
      sectionsPullback (moduleFamilyProj k) (f i) (hf i) := funext fun i =>
    (Category.assoc _ _ _).trans ((F i ≫= hQ i).trans (Category.assoc _ _ _).symm)
  exact ⟨N, hN, x, pr, u, e ▸ h⟩

end Push

/-- Sections along a space as the value at the only position of a tuple. -/
theorem exists_comp_valueAt_eq {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}}
    {B E W L T : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u}}
    [Quasicategory (B ⊗ NFin.{u})] (hp : InnerFibration p) {σ₀ : ComposableArrows O 0}
    {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, r = s) {b : T ⟶ B}
    (j : positionPoints ω σ₀ r ⟶ T) (hj : j ≫ b = pullback.snd _ _ ≫ β)
    (hd : MarkedPair.Descends p (lift b (SSet.const (NFin.pt 1))) j)
    (N : L ⟶ (underlying (coCartesianSectionsProj p (b ▷ NFin.{u})) : SSet.{u}))
    (hN : SSet.PreservesSmallColimits.{v} N) :
    ∃ a : L ⟶ vertexSections ω β p σ₀, a ≫ valueAt ω β p σ₀ r = N ≫ positionSections p j hj ∧
      SSet.PreservesSmallColimits.{v} a := by
  have := isIso_valueAt ω β p σ₀ hr
  have := MarkedPair.quasicategory_sectionsOver hp (positionBase ω β σ₀ r)
  have := MarkedPair.quasicategory_sectionsOver hp (vertexBase ω β σ₀)
  have he := isEquivalence_positionSections j hj hp hd
  have := he.1
  refine ⟨(N ≫ positionSections p j hj) ≫ inv (valueAt ω β p σ₀ r), ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · exact PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp hN he.preservesSmallColimits)
      (isEquivalence_of_isIso (inv (valueAt ω β p σ₀ r))).preservesSmallColimits

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k)

/-- The operations over an output form a space with pushes, that preserve small colimits in each
variable, along a map to a space that gives the sections at the output. -/
def HasOutputPush {σ : ComposableArrows O 1} (c : Fin (π.obj (σ.obj 1)).card) : Prop :=
  ∃ (S T : SSet.{u + 1}) (s : S ⟶ DGAlgebra k) (t : T ⟶ DGAlgebra k) (g : S ⟶ T) (hg : g ≫ t = s)
    (I : S ≅ partSpace ω (startPart (σ := σ) c)) (J : partSpace ω (endPart (σ := σ) c) ⟶ T),
    HasCocontinuousPush g hg ∧ I.hom ≫ partSpace.base ω β _ = s ∧
      J ≫ t = partSpace.base ω β _ ∧
      MarkedPair.Descends (moduleFamilyProj k) (lift t (SSet.const (NFin.pt 1))) J ∧
      IsTransportedMap β (pushHom (σ := σ) c) t (I.inv ≫ g) J

variable {ω β} (hW : leftFibrations (lift ω β)) {Y Z : O} {f : Y ⟶ Z}

include hW in
/-- **Universal edges with values that preserve small colimits.** -/
theorem exists_family_of_constant {c : Fin (π.obj Z).card} (hc : ∀ c', c = c')
    (hpush : HasOutputPush ω β (σ := ComposableArrows.mk₁ f) c) {i : Fin (π.obj Y).card}
    (hi : positionMap π f i = some c)
    (a : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1}))
    (ha : SSet.PreservesSmallColimits.{u} (a ≫ valueAt ω β _ _ i))
    (ha' : ∀ i' ≠ i, positionMap π f i' = some c →
      ∃ y, AreNaturallyEquivalent (a ≫ valueAt ω β _ _ i') (SSet.const y)) :
    ∃ b : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} b ∧
        ∃ F : K ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k),
          F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
            snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
          ι₀ ≫ F = a ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = b ≫ toFamily _ _ _ _ ∧
          ∀ l : K _⦋0⦌, IsUniversalEdge ω β (moduleFamilyProj k)
            (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := innerFibration_moduleFamilyProj k
  obtain ⟨S, T, s₀, t₀, g, hg', I, J, hpush, hI, hJ, hJd, hJg⟩ := hpush
  let i₀ := (Finset.univ.filter fun i => positionMap π f i = some c).orderEmbOfFin rfl
  have hi₀ : StrictMono i₀ := i₀.strictMono
  have hr : ∀ i, positionMap π f i = some c ↔ i ∈ Set.range i₀ := by simp [i₀]
  obtain ⟨j, rfl⟩ := (hr i).1 hi
  have t := fun j => (exists_partTransport hW
    (toInput (π := π) (f := f) ((hr (i₀ j)).2 ⟨j, rfl⟩))).some
  have hg : ∀ i, (I.hom ≫ (t i).target) ≫ (PositionValue.ofPoints a (i₀ i)).base = s₀ := fun i =>
    (Category.assoc _ _ _).trans ((I.hom ≫= (t i).target_base).trans hI)
  obtain ⟨N, hN, x, pr, u, hu⟩ := hpush.exists_isUniversalTransformation
    (fun i => (PositionValue.ofPoints (σ₀ := ComposableArrows.mk₀ Y) a (i₀ i)).sections)
    (fun i => I.hom ≫ (t i).target) hg j
    (PositionValue.preservesSmallColimits_ofPoints (σ₀ := ComposableArrows.mk₀ Y) hp ha)
    fun i h => PositionValue.exists_const_ofPoints (σ₀ := ComposableArrows.mk₀ Y)
      (ha' _ (hi₀.injective.ne h) ((hr _).2 ⟨i, rfl⟩))
  obtain ⟨b, hb, hbc⟩ := exists_comp_valueAt_eq (σ₀ := ComposableArrows.mk₀ Z) hp hc J hJ hJd N hN
  let n : PositionValue (σ₀ := ComposableArrows.mk₀ Z) b c := ⟨T, t₀, J, hJ, N, hb⟩
  refine ⟨b, hbc, exists_family_of_spaces hW (fun c' => (hc c').symm) (card_leaves_startPart hi₀ hr)
    hi₀ (fun i => toInput ((hr (i₀ i)).2 ⟨i, rfl⟩))
    (fun i => PositionValue.ofPoints (σ₀ := ComposableArrows.mk₀ Y) a (i₀ i)) n hJd (J := I.inv)
    ((Iso.inv_comp_eq I).2 hI.symm) (MarkedPair.descends_of_isIso hp _)
    (g := fun i => I.hom ≫ (t i).target) hg (fun i => ?_) (g' := g) hg' hJg hu⟩
  refine ⟨t i, fst _ _ ≫ (t i).target, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans (fst _ _ ≫= (t i).target_base)
  · exact (ι₀_fst_assoc _ _).trans (I.inv_hom_id_assoc _).symm
  · exact (ι₁_fst_assoc _ _).trans (Category.comp_id _).symm

variable {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
  (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫
    correspondenceFamily.proj ω β (moduleFamilyProj k)))
  (hu : ∀ e : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌,
    IsUniversalEdge ω β (moduleFamilyProj k) e →
      (correspondenceFamily ω β (moduleFamilyProj k)).δ 1 e ∈ P →
        (correspondenceFamily ω β (moduleFamilyProj k)).δ 0 e ∈ P)

include hW hA hu in
/-- **Transport preserves small colimits** if universal edges lead to values that do. -/
theorem preservesSmallColimits_of_carries_of_family (hP : IsClosedUnderEquivalences P)
    {a : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι = a' ≫ toFamily _ _ _ _)
    (hF : ∃ b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet),
      SSet.PreservesSmallColimits.{u} b' ∧
        ∃ F : K ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k),
          F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
            snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
          ι₀ ≫ F = a' ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = b' ≫ toFamily _ _ _ _ ∧
          ∀ l : K _⦋0⦌, IsUniversalEdge ω β (moduleFamilyProj k)
            (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)))
    {b : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) : SSet.{u + 1})}
    (h : Carries ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b) :
    SSet.PreservesSmallColimits.{u} b := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ hW hp (hasPartitionExtensions_moduleFamilyProj k)
  obtain ⟨b', hb, F, hF, h₀, h₁, hFu⟩ := hF
  have hbP : ∀ l, (toFamily ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z)).app _
      (b'.app _ l) ∈ P := fun l => by
    have h := hu _ (hFu l) (by
      rw [δ_one_component, h₀, ← ha]
      exact (vertex_mem_fullSubcomplex_iff _).1 (a.app _ l).1.2)
    rwa [δ_zero_component, h₁] at h
  have hab : Carries ((InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj ω β
      (moduleFamilyProj k)) f a (Subcomplex.lift b' (range_le_fullSubcomplex _ hbP) ≫
        toFullFibre P _) :=
    carries_of_isUniversalEdge hW rfl hA hF (h₀.trans ha.symm) h₁ hFu
  have he := isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Z) hp
  have := he.1
  have := he.2.1
  have : Quasicategory (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) : SSet.{u + 1}) :=
    he.2.1
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (hab.unique hA h)).1 (PresentableObj.preservesSmallColimits_comp
      (Generation.preservesSmallColimits_of_comp_ι _ _ hb) he.preservesSmallColimits)

include hW hA hu in
/-- **Transports of families with constant values at all inputs but one** preserve small colimits if
the value there does. -/
theorem preservesSmallColimits_of_carries_of_constant (hP : IsClosedUnderEquivalences P)
    {c : Fin (π.obj Z).card} (hc : ∀ c', c = c')
    (hpush : HasOutputPush ω β (σ := ComposableArrows.mk₁ f) c) {i : Fin (π.obj Y).card}
    (hi : positionMap π f i = some c)
    {a : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι = a' ≫ toFamily _ _ _ _)
    (hv : SSet.PreservesSmallColimits.{u} (a' ≫ valueAt ω β _ _ i))
    (hv' : ∀ i' ≠ i, positionMap π f i' = some c →
      ∃ y, AreNaturallyEquivalent (a' ≫ valueAt ω β _ _ i') (SSet.const y))
    {b : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) : SSet.{u + 1})}
    (h : Carries ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b) :
    SSet.PreservesSmallColimits.{u} b :=
  preservesSmallColimits_of_carries_of_family hW hA hu hP ha
    (exists_family_of_constant hW hc hpush hi a' hv hv') h

end SatakeTheory

end
