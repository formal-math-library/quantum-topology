import Canon.Lemmas.InfinityCat.ProductColimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.TransportColimits

/-!
# Transport along operators whose outputs have one input preserves small colimits

Let some objects of a family on correspondences with values in modules over dg algebras form a
coCartesian fibration.  Along an operator each of whose outputs has exactly one input transport
preserves small colimits, if sections on the operations over each output have universal pushes to
the output that preserve small colimits.

See more: Lurie, *Higher algebra*, 2.1.3 and 3.1.1.

## Main results

* `SatakeTheory.exists_comp_valueAt`: sections over a tuple from sections along spaces.
* `SatakeTheory.preservesSmallColimits_of_carries_of_unary`: transport of a family whose values
  preserve small colimits.
-/

universe v u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionBase)

noncomputable section

namespace SatakeTheory

/-- **Sections along spaces as values at the positions of a tuple** preserve small colimits if they
do at each position. -/
theorem exists_comp_valueAt {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
    [Quasicategory L] [Quasicategory (B ⊗ NFin.{w})] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {p : E ⟶ B ⊗ NFin.{w}} (hp : InnerFibration p) {σ₀ : ComposableArrows O 0}
    {T : Fin (π.obj (σ₀.obj 0)).card → SSet.{w}} {b : ∀ r, T r ⟶ B}
    (j : ∀ r, positionPoints ω σ₀ r ⟶ T r) (hj : ∀ r, j r ≫ b r = pullback.snd _ _ ≫ β)
    (hd : ∀ r, MarkedPair.Descends p (lift (b r) (SSet.const (NFin.pt 1))) (j r))
    (N : ∀ r, L ⟶ (underlying (coCartesianSectionsProj p (b r ▷ NFin.{w})) : SSet.{w}))
    (hN : ∀ r, SSet.PreservesSmallColimits.{v} (N r)) :
    ∃ a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w}), SSet.PreservesSmallColimits.{v} a ∧
      ∀ r, a ≫ valueAt ω β p σ₀ r = N r ≫ positionSections p (j r) (hj r) := by
  have := isIso_lift_valueAt ω β p σ₀
  have := fun r => MarkedPair.quasicategory_sectionsOver hp (positionBase ω β σ₀ r)
  have he := fun r => isEquivalence_positionSections (j r) (hj r) hp (hd r)
  have := fun r => (he r).1
  obtain ⟨a, ha⟩ := exists_hom_vertexSections fun r => N r ≫ positionSections p (j r) (hj r)
  refine ⟨a, preservesSmallColimits_of_comp_iso (asIso (Pi.lift (valueAt ω β p σ₀))) ?_, ha⟩
  rw [asIso_hom, show a ≫ Pi.lift (valueAt ω β p σ₀) =
    Pi.lift fun r => N r ≫ positionSections p (j r) (hj r) from
      Pi.hom_ext _ _ fun r => by simp [ha]]
  exact (preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_pi_lift _ fun r =>
    (preservesSmallColimits_iff _).1
      (PresentableObj.preservesSmallColimits_comp (hN r) (he r).preservesSmallColimits) K hK

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} [Quasicategory K]
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  (hW : leftFibrations (lift ω β)) {Y Z : O} {f : Y ⟶ Z}
  (hpush : ∀ c, HasOutputPush ω β (σ := ComposableArrows.mk₁ f) c)
  (hi : ∀ c, ∃ i, ∀ i', positionMap π f i' = some c ↔ i' = i)

include hW hpush hi

/-- **Universal edges with values that preserve small colimits.** -/
theorem exists_family_of_unary
    (a : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1}))
    (ha : ∀ i, SSet.PreservesSmallColimits.{u} (a ≫ valueAt ω β _ _ i)) :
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
  have hq := isCoCartesianFamily_moduleFamilyProj k
  choose S T s₀ t₀ g hg' I J hpush hI hJ hJd hJg using hpush
  choose i hi using hi
  have t := fun c => (exists_partTransport hW
    (toInput (π := π) (f := f) ((hi c (i c)).2 rfl))).some
  have hg : ∀ c, ((I c).hom ≫ (t c).target) ≫ (PositionValue.ofPoints a (i c)).base = s₀ c :=
    fun c => (Category.assoc _ _ _).trans (((I c).hom ≫= (t c).target_base).trans (hI c))
  choose N hN x pr u hu using fun c => (hpush c).exists_isUniversalTransformation (r := 1)
    (fun _ => (PositionValue.ofPoints (σ₀ := ComposableArrows.mk₀ Y) a (i c)).sections)
    (fun _ => (I c).hom ≫ (t c).target) (fun _ => hg c) 0
    (PositionValue.preservesSmallColimits_ofPoints (σ₀ := ComposableArrows.mk₀ Y) hp (ha _))
    fun i h => (h (Subsingleton.elim _ _)).elim
  obtain ⟨b, hbc, hb⟩ := exists_comp_valueAt (σ₀ := ComposableArrows.mk₀ Z) hp J hJ hJd N hN
  refine ⟨b, hbc, ?_⟩
  obtain ⟨a₁, ha₁, hva⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Y)
    (σ₁ := startTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) a
  obtain ⟨b₁, hb₁, hvb⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Z)
    (σ₁ := endTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) b
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_isJoinedAt (a := a₁) (b := b₁) hW hq fun c => by
    let v := PositionValue.ofPoints (σ₀ := ComposableArrows.mk₀ Y) a (i c)
    have hm : StrictMono fun _ : Fin 1 => i c := Subsingleton.strictMono _
    let v₁ : PositionValue a₁ (i c) := ⟨v.space, v.base, v.map, v.map_base, v.sections,
      hva HEq.rfl HEq.rfl v.map_base _ _ v.valueAt_eq⟩
    let n₁ : PositionValue b₁ c := ⟨T c, t₀ c, J c, hJ c, N c,
      hvb HEq.rfl HEq.rfl (hJ c) _ _ (hb c)⟩
    refine isJoinedAt_of_spaces hq (card_leaves_startPart hm fun i' => (hi c i').trans (by simp))
      hm (fun _ => toInput ((hi c (i c)).2 rfl)) (fun _ => v₁) n₁ (hJd c) (J := (I c).inv)
      ((Iso.inv_comp_eq (I c)).2 (hI c).symm) (MarkedPair.descends_of_isIso hp _)
      (g := fun _ => (I c).hom ≫ (t c).target) (fun _ => hg c) (fun _ => ?_) (g' := g c) (hg' c)
      (hJg c) (hu c)
    refine ⟨t c, fst _ _ ≫ (t c).target, ?_, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans (fst _ _ ≫= (t c).target_base)
    · exact (ι₀_fst_assoc _ _).trans ((I c).inv_hom_id_assoc _).symm
    · exact (ι₁_fst_assoc _ _).trans (Category.comp_id _).symm
  exact ⟨F, hF, hF₀.trans ha₁, hF₁.trans hb₁, hFu⟩

/-- **Transports of families whose values preserve small colimits** preserve them. -/
theorem preservesSmallColimits_of_carries_of_unary
    {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
    (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)))
    (hu : ∀ e : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋1⦌,
      IsUniversalEdge ω β (moduleFamilyProj k) e →
        (correspondenceFamily ω β (moduleFamilyProj k)).δ 1 e ∈ P →
          (correspondenceFamily ω β (moduleFamilyProj k)).δ 0 e ∈ P)
    (hP : IsClosedUnderEquivalences P)
    {a : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) : SSet.{u + 1})}
    {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι = a' ≫ toFamily _ _ _ _)
    (hv : ∀ i, SSet.PreservesSmallColimits.{u} (a' ≫ valueAt ω β _ _ i))
    {b : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Z) : SSet.{u + 1})}
    (h : Carries ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) f a b) :
    SSet.PreservesSmallColimits.{u} b :=
  preservesSmallColimits_of_carries_of_family hW hA hu hP ha
    (exists_family_of_unary hW hpush hi a' hv) h

end SatakeTheory

end
