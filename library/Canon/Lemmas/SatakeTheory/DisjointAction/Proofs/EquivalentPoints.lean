import Canon.Lemmas.InfinityCat.MarkedDescent.HomotopyInverse
import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.FamilyCarries
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.OneSpace

/-!
# Operators whose points are those of their inputs and of their outputs

Let an operator have one input for each output.  If the points over each of its operations are,
up to equivalence, the points over the identity of the input and those over the identity of the
output, then its functor on families of modules over these points is an equivalence.

## Main results

* `SatakeTheory.exists_isJoinedAt`: the sections over inputs and outputs from one category.
* `SatakeTheory.isEquivalence_of_isAssociatedFunctor`: the functor is an equivalence.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory DerivedGeometry
open LanglandsTheory.Sections (positionPoints positionBase)
open LanglandsTheory.Hecke (leafPart leafHom card_leaves_eq_one)
open MarkedPair (sectionsOver)

noncomputable section

namespace SatakeTheory

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

attribute [local instance] quasicategory_tensor_NFin

/-- **Sections descend along an equivalence of left fibrations and along its inverse.** -/
theorem exists_inverse_descends (hp : InnerFibration p) {X Y : SSet.{w}} {x : X ⟶ B} {y : Y ⟶ B}
    (hy : leftFibrations y) {e : X ⟶ Y} (he : IsEquivalenceOver x y e) :
    ∃ (g : Y ⟶ X) (_ : g ≫ x = y) (H : X ⊗ Δ[1] ⟶ X), H ≫ x = fst _ _ ≫ x ∧ ι₀ ≫ H = 𝟙 X ∧
      ι₁ ≫ H = e ≫ g ∧ MarkedPair.Descends p (lift y (SSet.const (NFin.pt 1))) e ∧
        MarkedPair.Descends p (lift x (SSet.const (NFin.pt 1))) g := by
  have hb : ∀ {X : SSet.{w}} (b : X ⟶ B), b ≫ lift (𝟙 B) (SSet.const (NFin.pt 1)) =
      lift b (SSet.const (NFin.pt 1)) := fun b => by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨hxy, g, hg, ⟨-, H, h₀, h₁, hH, -⟩, h⟩ := he
  obtain ⟨-, H', h₀', h₁', hH', -⟩ :=
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hy) h
  refine ⟨g, hg, H, by rw [hH, Category.id_comp], h₀, h₁, ?_, ?_⟩
  · exact hb y ▸ MarkedPair.descends_of_homotopyInverse hp e g
      (by rw [reassoc_of% hxy, reassoc_of% hg]) H' (by rw [reassoc_of% hH']) h₀' h₁' H
      (by rw [reassoc_of% hxy, reassoc_of% hH]) h₀ h₁
  · exact hb x ▸ MarkedPair.descends_of_homotopyInverse hp g e
      (by rw [reassoc_of% hg, reassoc_of% hxy]) H (by rw [reassoc_of% hH]) h₀ h₁ H'
      (by rw [reassoc_of% hg, reassoc_of% hH']) h₀' h₁'

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

omit [Quasicategory B] in
/-- **Sections over a tuple from categories equivalent to the sections at its positions.** -/
theorem exists_isEquivalence_vertexSections {σ₀ : ComposableArrows O 0} {I : Type} [Finite I]
    (e : I ≃ Fin (π.obj (σ₀.obj 0)).card) (hp : InnerFibration p) {S : I → SSet.{w}}
    (ρ : ∀ i, S i ⟶ sectionsOver p (positionBase ω β σ₀ (e i))) (hρ : ∀ i, IsEquivalence (ρ i)) :
    ∃ a : ∏ᶜ S ⟶ vertexSections ω β p σ₀, IsEquivalence a ∧
      ∀ i, a ≫ valueAt ω β p σ₀ (e i) = Pi.π S i ≫ ρ i := by
  obtain ⟨a, ha⟩ := exists_hom_vertexSections (ω := ω) (β := β) (p := p)
    (Equiv.piCongrLeft (fun r => ∏ᶜ S ⟶ sectionsOver p (positionBase ω β σ₀ r)) e
      fun i => Pi.π S i ≫ ρ i)
  have ha' : ∀ i, a ≫ valueAt ω β p σ₀ (e i) = Pi.π S i ≫ ρ i := fun i => by
    rw [ha, Equiv.piCongrLeft_apply_apply]
  refine ⟨a, ?_, ha'⟩
  have := isIso_lift_valueAt ω β p σ₀
  have := fun r => MarkedPair.quasicategory_sectionsOver hp (positionBase ω β σ₀ r)
  have := MarkedPair.quasicategory_sectionsOver hp (vertexBase ω β σ₀)
  have := fun i => (hρ i).1
  have hS : IsEquivalence (Pi.lift (Pi.π S)) := by
    rw [show Pi.lift (Pi.π S) = 𝟙 _ from Pi.hom_ext _ _ fun i => by simp]
    exact isEquivalence_of_isIso _
  have he : IsEquivalence (Pi.lift fun i => valueAt ω β p σ₀ (e i)) := by
    rw [show Pi.lift (fun i => valueAt ω β p σ₀ (e i)) = Pi.lift (valueAt ω β p σ₀) ≫
      (Pi.whiskerEquiv (f := fun i => (sectionsOver p (positionBase ω β σ₀ (e i)) : SSet.{w}))
        (g := fun r => (sectionsOver p (positionBase ω β σ₀ r) : SSet.{w})) e
          fun _ => Iso.refl _).inv from Pi.hom_ext _ _ fun i => by simp]
    exact isEquivalence_of_isIso _
  exact isEquivalence_of_factors hS he (Equiv.refl _) ρ hρ fun i => by
    rw [ha']
    exact areNaturallyEquivalent_refl _

/-- If the points over an operation correspond to those over the identities of its input and of its
output, values pulled back from the output are joined. -/
theorem isJoinedAt_of_inverse (hq : IsCoCartesianFamily p) {σ : ComposableArrows O 1}
    {c : Fin (π.obj (σ.obj 1)).card} (hc : (startPart (π := π) c).leaves.card = 1)
    {i : Fin (π.obj (σ.obj 0)).card}
    {f : startPart (σ := σ) c ⟶ inputPart i} (t : PartTransport ω β f)
    (T : PartTransport ω β (pushHom (σ := σ) c))
    (hT : MarkedPair.Descends p (lift (partSpace.base ω β (endPart c)) (SSet.const (NFin.pt 1)))
      T.target)
    {g : partSpace ω (inputPart i) ⟶ partSpace ω (startPart c)}
    (hg : g ≫ partSpace.base ω β _ = partSpace.base ω β _)
    {H : partSpace ω (startPart c) ⊗ Δ[1] ⟶ partSpace ω (startPart c)}
    (hH : H ≫ partSpace.base ω β _ = fst _ _ ≫ partSpace.base ω β _) (h₀ : ι₀ ≫ H = 𝟙 _)
    (h₁ : ι₁ ≫ H = t.target ≫ g) {L : SSet.{w}}
    {a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w})}
    {b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})}
    {V : L ⟶ (underlying (coCartesianSectionsProj p (partSpace.base ω β (endPart c) ▷ NFin.{w})) :
      SSet.{w})}
    (ha : a ≫ valueAt ω β p (startTuple σ) i = V ≫
      positionSections (σ₀ := startTuple σ) (r := i) p (g ≫ T.target)
      ((Category.assoc _ _ _).trans ((g ≫= T.target_base).trans hg)))
    (hb : b ≫ valueAt ω β p (endTuple σ) c = V ≫
      positionSections (σ₀ := endTuple σ) (r := c) p (𝟙 (partSpace ω (endPart c)))
        (Category.id_comp _)) :
    IsJoinedAt a b c := by
  have hI := (hq.1.isCoCartesianFibration_familiesProj
    (g := partSpace.base ω β (endPart c) ▷ NFin.{w})).1
  have : Quasicategory (underlying (coCartesianSectionsProj p
      (partSpace.base ω β (endPart c) ▷ NFin.{w})) : SSet.{w}) := quasicategory_fibre _ _
  obtain ⟨x, pr, u, hu⟩ := exists_isUniversalTransformation hq.1 (areNaturallyEquivalent_refl V)
  have e : V ≫ (underlying (coCartesianSectionsProj p
      (partSpace.base ω β (endPart c) ▷ NFin.{w}))).ι =
        (V ≫ (underlying _).ι) ≫ sectionsPullback p (𝟙 _) (Category.id_comp _) := by
    rw [sectionsPullback_id, Category.comp_id]
  refine isJoinedAt_of_spaces hq (r := 1) hc (i₀ := fun _ => i) (Subsingleton.strictMono _)
    (fun _ => f) (fun _ => ⟨_, _, _, _, V, ha⟩) ⟨_, _, _, _, V, hb⟩
    (MarkedPair.descends_id hq.1.1 _) T.target_base hT (g := fun _ => 𝟙 _)
    (fun _ => Category.id_comp _)
    (fun _ => ⟨t, H ≫ T.target, ?_, ?_, ?_⟩) (g' := 𝟙 _) (Category.id_comp _)
    ⟨T, fst _ _ ≫ T.target, ?_, ?_, ?_⟩ (x := x) (pr := pr) (u := u) ?_
  · rw [Category.assoc]
    exact (H ≫= T.target_base).trans hH
  · rw [reassoc_of% h₀, Category.comp_id]
  · exact (reassoc_of% h₁) _
  · rw [Category.assoc]
    exact fst _ _ ≫= T.target_base
  · rw [ι₀_fst_assoc, Category.comp_id]
  · rw [ι₁_fst_assoc, Category.comp_id]
  · convert hu using 1
    exact funext fun _ => e.symm

/-- Where every output has one input, the part over an output has one leaf. -/
theorem card_leaves_startPart_of_equiv {σ : ComposableArrows O 1}
    (e : Fin (π.obj (σ.obj 1)).card ≃ Fin (π.obj (σ.obj 0)).card)
    (f : ∀ c, startPart (σ := σ) c ⟶ inputPart (e c)) (c : Fin (π.obj (σ.obj 1)).card) :
    (startPart (π := π) c).leaves.card = 1 := by
  refine Finset.card_eq_one.2 ⟨e c, Finset.ext fun r => ?_⟩
  obtain ⟨c', rfl⟩ := e.surjective r
  have h := (f c').map_root
  rw [SubOperation.mem_leaves, Finset.mem_singleton, e.injective.eq_iff]
  exact ⟨fun h' => Option.some.inj (h.symm.trans h'), fun h' => h' ▸ h⟩

/-- **The sections over the inputs and over the outputs are joined** if the points over each
operation correspond to those over the identities of its input and of its output. -/
theorem exists_isJoinedAt (hW : leftFibrations (lift ω β)) (hq : IsCoCartesianFamily p)
    {σ : ComposableArrows O 1} (e : Fin (π.obj (σ.obj 1)).card ≃ Fin (π.obj (σ.obj 0)).card)
    (f : ∀ c, startPart (σ := σ) c ⟶ inputPart (e c)) (t : ∀ c, PartTransport ω β (f c))
    (ht : ∀ c, IsEquivalenceOver (partSpace.base ω β _) (partSpace.base ω β _) (t c).target)
    (T : ∀ c, PartTransport ω β (pushHom (σ := σ) c))
    (hT : ∀ c, IsEquivalenceOver (partSpace.base ω β _) (partSpace.base ω β _) (T c).target) :
    ∃ (L : SSet.{w}) (a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w}))
      (b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})),
      IsEquivalence a ∧ IsEquivalence b ∧ ∀ c, IsJoinedAt a b c := by
  have hp := hq.1.1
  choose g hg H hH h₀ h₁ _ hg' using fun c => exists_inverse_descends hp
    (leftFibrations_operationPoints hW _) (ht c)
  choose _ _ _ _ _ _ hT' _ using fun c => exists_inverse_descends hp
    (leftFibrations_operationPoints hW _) (hT c)
  let S : Fin (π.obj (σ.obj 1)).card → SSet.{w} := fun c =>
    underlying (coCartesianSectionsProj p (partSpace.base ω β (endPart c) ▷ NFin.{w}))
  have hTk : ∀ c, (T c).target ≫ lift (partSpace.base ω β (endPart c)) (SSet.const (NFin.pt 1)) =
      lift (partSpace.base ω β (startPart c)) (SSet.const (NFin.pt 1)) := fun c => by
    rw [comp_lift, SSet.comp_const]
    exact congrArg (lift · _) (T c).target_base
  have hgk : ∀ c, (g c ≫ (T c).target) ≫ partSpace.base ω β (endPart c) =
      partSpace.base ω β (inputPart (e c)) := fun c =>
    (Category.assoc _ _ _).trans ((g c ≫= (T c).target_base).trans (hg c))
  obtain ⟨a, hae, ha⟩ := exists_isEquivalence_vertexSections (ω := ω) (β := β) (p := p)
    (σ₀ := startTuple σ) e hp (S := S)
    (fun c => positionSections (σ₀ := startTuple σ) (r := e c) p (g c ≫ (T c).target) (hgk c))
    fun c => isEquivalence_positionSections (σ₀ := startTuple σ) (r := e c) _ (hgk c) hp
      ((hT' c).comp ((hTk c).symm ▸ hg' c))
  obtain ⟨b, hbe, hb⟩ := exists_isEquivalence_vertexSections (ω := ω) (β := β) (p := p)
    (σ₀ := endTuple σ) (Equiv.refl _) hp (S := S)
    (fun c => positionSections (σ₀ := endTuple σ) (r := c) p (𝟙 (partSpace ω (endPart c)))
      (Category.id_comp _))
    fun c => isEquivalence_positionSections (σ₀ := endTuple σ) (r := c) _ (Category.id_comp _) hp
      (MarkedPair.descends_id hp _)
  exact ⟨∏ᶜ S, a, b, hae, hbe, fun c => isJoinedAt_of_inverse hq
    (card_leaves_startPart_of_equiv e f c) (t c) (T c) (hT' c) (hg c)
    (hH c) (h₀ c) (h₁ c) (ha c) (hb c)⟩

section Modules

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}

/-- **The functor of an operator is an equivalence** if the points over each of its operations
correspond to those over the identities of its input and of its output. -/
theorem isEquivalence_of_isAssociatedFunctor (hW : leftFibrations (lift ω β))
    (hA : IsCoCartesianFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)))
    {σ : ComposableArrows O 1}
    (e : Fin (π.obj (σ.obj 1)).card ≃ Fin (π.obj (σ.obj 0)).card)
    (f : ∀ c, startPart (σ := σ) c ⟶ inputPart (e c)) (t : ∀ c, PartTransport ω β (f c))
    (ht : ∀ c, IsEquivalenceOver (partSpace.base ω β _) (partSpace.base ω β _) (t c).target)
    (T : ∀ c, PartTransport ω β (pushHom (σ := σ) c))
    (hT : ∀ c, IsEquivalenceOver (partSpace.base ω β _) (partSpace.base ω β _) (T c).target)
    {x y : (nerve O) _⦋0⦌} {s : Edge x y} (hs : s.edge = σ)
    {D : (fibre (correspondenceFamily.proj ω β (moduleFamilyProj k)) x : SSet.{u + 1}) ⟶ fibre _ y}
    (hD : IsAssociatedFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k)) s D) :
    IsEquivalence D := by
  obtain rfl : x = startTuple σ := hs ▸ s.src_eq.symm
  obtain rfl : y = endTuple σ := hs ▸ s.tgt_eq.symm
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨L, a, b, ha, hb, hab⟩ := exists_isJoinedAt hW hq e f t ht T hT
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_isJoinedAt hW hq hab
  let q := correspondenceFamily.proj ω β (moduleFamilyProj k)
  have := hA.1
  have : ∀ x, Quasicategory (tupleFibre ω β (moduleFamilyProj k) x : SSet.{u + 1}) :=
    fun x => quasicategory_fibre q x
  have hta := ha.comp (LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) (startTuple σ) hp)
  have htb := hb.comp (LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) (endTuple σ) hp)
  have hF' : IsTransport q s (a ≫ toFibre ω β (moduleFamilyProj k) (startTuple σ))
      (b ≫ toFibre ω β (moduleFamilyProj k) (endTuple σ)) F := by
    refine ⟨⟨hF.trans (congrArg (fun z => snd _ _ ≫ SSet.yonedaEquiv.symm z) hs.symm), fun l => ?_⟩,
      hF₀, hF₁⟩
    exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isInitialEdge hp (extendsFromSpines_of_leftFibration hW hp hpart)
          (isInitialEdge_of_isBoxInitial hW hp hpart _ fun c =>
            isBoxInitial_of_isUniversalValue hW _ c (hFu l c))))
  obtain ⟨h, hh, h₀, h₁⟩ := hD
  have hD' : IsTransport q s (a ≫ toFibre ω β (moduleFamilyProj k) (startTuple σ))
      ((a ≫ toFibre ω β (moduleFamilyProj k) (startTuple σ)) ≫ D)
      ((a ≫ toFibre ω β (moduleFamilyProj k) (startTuple σ)) ▷ Δ[1] ≫ h) := by
    refine ⟨⟨?_, fun l => ?_⟩, ?_, ?_⟩
    · rw [Category.assoc, hh.1, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hh.2 _
    · rw [ι₀_comp_assoc, h₀]
    · rw [ι₁_comp_assoc, h₁]
      exact (Category.assoc _ _ _).symm
  exact hta.of_comp_left (htb.of_areNaturallyEquivalent (hF'.areNaturallyEquivalent hA hD'))

end Modules

end SatakeTheory

end
