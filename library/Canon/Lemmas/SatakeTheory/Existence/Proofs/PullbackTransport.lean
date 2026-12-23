import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.OneSpace

/-!
# Transport along operators whose operations have the sections of the output

Let the values at the only input and at the only output of an operator be sections along spaces, and
let the space of its operations map to both.  If pullback to it from the space of the output is an
equivalence, transport along the operator is pullback of sections from the first space followed by
the inverse of this equivalence.

## Main results

* `SatakeTheory.exists_isUniversalTransformation_of_isEquivalence`: the universal transformation.
* `SatakeTheory.exists_family_of_isEquivalence`: the universal edges.
* `SatakeTheory.exists_carries_of_isEquivalence`: the transport.
-/

universe u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- An isomorphism over an identity is universal along an equivalence over the base. -/
theorem isUniversalOver_of_isIso_of_isEquivalence {C C' D : Type*} [Category* C] [Category* C']
    [Category* D] {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} [R.IsEquivalence] (hR : R ⋙ P = P')
    {a : D} {φ : a ⟶ a} (hφ : φ = 𝟙 a) {x : C} {y : C'} {θ : x ⟶ R.obj y} [IsIso θ]
    (hθ : P.IsHomLift φ θ) : IsUniversalOver P P' R φ (𝟙 a) θ := by
  subst hR hφ
  intro W g hg
  rw [Category.comp_id] at hg
  let f := R.preimage (inv θ ≫ g)
  have : P.IsHomLift (𝟙 a) (R.map f) := by
    rw [R.map_preimage]
    have := hθ
    rw [← Category.comp_id (𝟙 a)]
    infer_instance
  refine ⟨f, ⟨?_, by simp [f]⟩, fun f' hf => R.map_injective ?_⟩
  · exact IsHomLift.of_fac' (R ⋙ P) _ _ (IsHomLift.domain_eq P (𝟙 a) (R.map f))
      (IsHomLift.codomain_eq P (𝟙 a) (R.map f)) (IsHomLift.fac' P (𝟙 a) (R.map f))
  · rw [R.map_preimage]
    exact (IsIso.eq_inv_comp θ).2 hf.2

section Transformation

variable {B E K Y L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {k : K ⟶ B} {y : Y ⟶ B}

/-- **A natural equivalence to pullbacks along an equivalence** is a universal transformation with
one input. -/
theorem exists_isUniversalTransformation_of_isEquivalence [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (g : K ⟶ Y) (hg : g ≫ y = k)
    [(sectionsFunctor p g hg).IsEquivalence]
    {V V' : L ⟶ (underlying (coCartesianSectionsProj p (k ▷ NFin.{w})) : SSet.{w})}
    {N : L ⟶ sectionsOn p y} (hN : V' ≫ (underlying _).ι = N ≫ sectionsPullback p g hg)
    (h : AreNaturallyEquivalent V V') :
    ∃ (x : L ⟶ sectionsOn p k) (pr : Fin 1 → (L ⊗ Δ[1] ⟶ sectionsOn p k))
      (u : L ⊗ Δ[1] ⟶ sectionsOn p k),
      IsUniversalTransformation (fun _ => V ≫ (underlying _).ι) N g hg x pr u := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have hI := (hp.isCoCartesianFibration_familiesProj (g := k ▷ NFin.{w})).1
  have : Quasicategory (sectionsOn p k) :=
    quasicategory_of_innerFibration (coCartesianSectionsProj p (k ▷ NFin.{w}))
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr₃, hr₄⟩ := exists_isTransport_id hI (areNaturallyEquivalent_refl V)
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu₃, hu₄⟩ := exists_isTransport_id hI h
  have hρ : ∀ i : Fin 1, (Edge.id (NFin.pt 1)).edge = (NFin.rho.{w} 1 i).edge := fun i => by
    rw [NFin.rho, rho_one, nerve.edgeMk_id]
    rfl
  have hf : (Edge.id (NFin.pt 1)).edge = (NFin.fold.{w} 1).edge := by
    rw [NFin.fold, fold_one, nerve.edgeMk_id]
    rfl
  have hu₄' : ι₁ ≫ u = N ≫ sectionsPullback p g hg := hu₄.trans hN
  refine ⟨V ≫ (underlying _).ι, fun _ => r, u, fun _ => hr₃, fun _ => hr₄,
    fun i => hρ i ▸ ⟨hr₁, hr₂⟩, hu₃, hu₄', hf ▸ hu₁, fun l => ?_⟩
  let e := MapEdge.component u hu₃ hu₄' l
  have he : (coCartesianSectionsProj p (k ▷ NFin.{w})).app _ e.edge =
      ComposableArrows.mk₁ (FinPtd.fold.{w} 1) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hu₁, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply, hf]
    rfl
  have hs := IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := coCartesianSectionsProj p (k ▷ NFin.{w})) (e := e) (hu₂ l) (FinPtd.fold.{w} 1) he
  have : IsIso (FinPtd.fold.{w} 1) := by
    rw [fold_one]
    infer_instance
  have hi := Functor.IsStronglyCocartesian.isIso_of_base_isIso (sectionsIndex p k)
    (FinPtd.fold.{w} 1) (HomotopyCategory.homMk e.toTruncated)
  exact @isUniversalOver_of_isIso_of_isEquivalence _ _ _ _ _ _ _ _ _ _
    (sectionsFunctor_index p g hg) _ _ fold_one _ _ _ hi hs.toIsHomLift

end Transformation

section Transport

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  (hW : leftFibrations (lift ω β)) {Y Z : O} {f : Y ⟶ Z} {c : Fin (π.obj Z).card}
  (hc : ∀ c', c' = c) {i : Fin (π.obj Y).card} (hi : ∀ i', positionMap π f i' = some c ↔ i' = i)
  {a' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  (v : PositionValue a' i)
  {b' : K ⟶ (vertexSections ω β (moduleFamilyProj k) (ComposableArrows.mk₀ Z) : SSet.{u + 1})}
  (n : PositionValue b' c)
  (hn : MarkedPair.Descends (moduleFamilyProj k) (lift n.base (SSet.const (NFin.pt 1))) n.map)
  {T : SSet.{u + 1}} {t : T ⟶ DGAlgebra k}
  {J : partSpace ω (startPart (σ := ComposableArrows.mk₁ f) c) ⟶ T}
  (hJ : J ≫ t = partSpace.base ω β _)
  (hJd : MarkedPair.Descends (moduleFamilyProj k) (lift t (SSet.const (NFin.pt 1))) J)
  {g : T ⟶ v.space} (hg : g ≫ v.base = t)
  (hgv : IsTransportedMap β (toInput ((hi i).2 rfl)) v.base (J ≫ g) v.map)
  {g' : T ⟶ n.space} (hg' : g' ≫ n.base = t)
  (hgn : IsTransportedMap β (pushHom (σ := ComposableArrows.mk₁ f) c) n.base (J ≫ g') n.map)
  (hE : (sectionsFunctor (moduleFamilyProj k) g' hg').IsEquivalence)
  {V V' : K ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (t ▷ NFin.{u + 1})) :
    SSet.{u + 1})}
  (hV : V ≫ (underlying _).ι =
    (v.sections ≫ (underlying _).ι) ≫ sectionsPullback (moduleFamilyProj k) g hg)
  (hV' : V' ≫ (underlying _).ι =
    (n.sections ≫ (underlying _).ι) ≫ sectionsPullback (moduleFamilyProj k) g' hg')
  (h : AreNaturallyEquivalent V V')

include hW hc v n hn hJ hJd hgv hgn hE hV hV' h

/-- **Universal edges along an operator whose operations have the sections of the output.** -/
theorem exists_family_of_isEquivalence :
    ∃ F : K ⊗ Δ[1] ⟶ correspondenceFamily ω β (moduleFamilyProj k),
      F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
      ι₀ ≫ F = a' ≫ toFamily _ _ _ _ ∧ ι₁ ≫ F = b' ≫ toFamily _ _ _ _ ∧
      ∀ l : K _⦋0⦌, IsUniversalEdge ω β (moduleFamilyProj k)
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) := by
  have := hE
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  obtain ⟨x, pr, u, hu⟩ := exists_isUniversalTransformation_of_isEquivalence
    (isCoCartesianFibration_moduleFamilyProj k) g' hg' hV' h
  rw [hV] at hu
  have hm : StrictMono fun _ : Fin 1 => i := Subsingleton.strictMono _
  obtain ⟨a₁, ha₁, hva⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Y)
    (σ₁ := startTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) a'
  obtain ⟨b₁, hb₁, hvb⟩ := exists_cast_vertexSections (σ₀ := ComposableArrows.mk₀ Z)
    (σ₁ := endTuple (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl) b'
  let v₁ : PositionValue a₁ i := ⟨v.space, v.base, v.map, v.map_base, v.sections,
    hva HEq.rfl HEq.rfl v.map_base _ _ v.valueAt_eq⟩
  let n₁ : PositionValue b₁ c := ⟨n.space, n.base, n.map, n.map_base, n.sections,
    hvb HEq.rfl HEq.rfl n.map_base _ _ n.valueAt_eq⟩
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hj := isJoinedAt_of_spaces hq (card_leaves_startPart hm fun i' => (hi i').trans (by simp))
    hm (fun _ => toInput ((hi i).2 rfl)) (fun _ => v₁) n₁ hn hJ hJd (fun _ => hg) (fun _ => hgv)
    hg' hgn hu
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ :=
    exists_family_of_isJoinedAt (a := a₁) (b := b₁) hW hq fun c' => (hc c').symm ▸ hj
  exact ⟨F, hF, hF₀.trans ha₁, hF₁.trans hb₁, hFu⟩

/-- **Transport along an operator whose operations have the sections of the output.** -/
theorem exists_carries_of_isEquivalence
    {P : Set ((correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌)}
    (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)))
    (hend : ∀ e, IsUniversalEdge ω β (moduleFamilyProj k) e →
      (correspondenceFamily ω β (moduleFamilyProj k)).δ 1 e ∈ P →
        (correspondenceFamily ω β (moduleFamilyProj k)).δ 0 e ∈ P)
    {a : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫
      correspondenceFamily.proj ω β (moduleFamilyProj k)) (nerveEquiv.symm Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι = a' ≫ toFamily _ _ _ _) :
    ∃ b : K ⟶ (sectionsInto P (ComposableArrows.mk₀ Z) : SSet.{u + 1}),
      b ≫ (sectionsInto P _).ι = b' ∧
        Carries ((InfinityCat.fullSubcomplex _ P).ι ≫
          correspondenceFamily.proj ω β (moduleFamilyProj k)) f a (b ≫ toFullFibre P _) := by
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_isEquivalence hW hc hi v n hn hJ hJd hg hgv hg'
    hgn hE hV hV' h
  have hF₀' := hF₀.trans ha.symm
  have hb : ∀ l : K _⦋0⦌, (toFamily _ _ _ _).app _ (b'.app _ l) ∈ P := fun l => by
    have hl := hend _ (hFu l) ((MapEdge.component F hF₀' rfl l).src_eq ▸
      (vertex_mem_fullSubcomplex_iff _).1 (((fibre _ _).ι.app _ (a.app _ l)).2))
    exact (MapEdge.component F rfl hF₁ l).tgt_eq ▸ hl
  refine ⟨Subcomplex.lift b' (range_le_fullSubcomplex _ hb), Subcomplex.lift_ι _ _,
    carries_of_isUniversalEdge hW rfl hA hF hF₀' hF₁ hFu⟩

end Transport

end SatakeTheory

end
