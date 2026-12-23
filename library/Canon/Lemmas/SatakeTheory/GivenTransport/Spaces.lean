import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.SatakeTheory.GivenTransport.Functors
import Canon.Lemmas.SatakeTheory.GivenTransport.OutputPositions
import Canon.Lemmas.SatakeTheory.GivenTransport.PulledTransformation
import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation
import Canon.Lemmas.SatakeTheory.GivenTransport.TransportedMap

/-!
# Families of sections over an operator from sections along spaces

Let the values at the inputs and at an output of an operator be sections along spaces `X i` and
`Y`, and let the operations over the output map to a space `K` with maps `g i` to `X i` and `g'` to
`Y`.  A transformation of sections along `K` from the tuple of the values at the inputs, pulled back
along the maps `g i`, to the value at the output, pulled back along `g'`, joins these values; values
joined at every output give arrows of a family on correspondences over the operator.

## Main definitions and results

* `SatakeTheory.IsJoinedAt`, `SatakeTheory.isJoinedAt_of_spaces`
* `SatakeTheory.exists_family_of_isJoinedAt`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsTheory
open LanglandsTheory.Hecke (leafPart leafHom card_leaves_eq_one)
open LanglandsTheory.Sections (positionPoints toParts)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W L : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- Sections along a space that are the value at a position, with their family. -/
theorem sectionsPullback_family_of_valueAt {σ₀ : ComposableArrows O 0}
    {r : Fin (π.obj (σ₀.obj 0)).card} {a : L ⟶ (vertexSections ω β p σ₀ : SSet.{w})} {X : SSet.{w}}
    {s : X ⟶ B} {j : positionPoints ω σ₀ r ⟶ X} {hj : j ≫ s = pullback.snd _ _ ≫ β}
    {V : L ⟶ (underlying (coCartesianSectionsProj p (s ▷ NFin.{w})) : SSet.{w})}
    (h : a ≫ valueAt ω β p σ₀ r = V ≫ positionSections p j hj) :
    positionPoints ω σ₀ r ◁ ((V ≫ (underlying (coCartesianSectionsProj p _)).ι) ≫
        sectionsPullback p j hj) ≫ familiesMap p _ =
      toParts ω σ₀ r ▷ L ≫ _ ◁ a ≫ vertexFamily ω β p σ₀ := by
  have e : positionPoints ω σ₀ r ◁ (V ≫ positionSections p j hj) ≫ MarkedPair.sectionFamily p _ _ =
      _ ◁ V ≫ j ▷ _ ≫ MarkedPair.sectionFamily p (s ▷ NFin.{w}) (NFin.pt 1) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, positionSections_family]
  rw [← whisker_exchange_assoc, ← valueAt_family, ← whiskerLeft_comp_assoc, h, e, sectionFamily_eq,
    ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_sectionsPullback_familiesMap]

/-- The pointed set of a universal arrow may be renamed. -/
theorem isUniversalOver_id_of_comp_eqToHom {C C' D : Type*} [Category* C] [Category* C']
    [Category* D] {P : C ⥤ D} {P' : C' ⥤ D} {R : C' ⥤ C} {a b b' : D} {φ : a ⟶ b} {φ' : a ⟶ b'}
    {x : C} {y : C'} {θ : x ⟶ R.obj y} (e : b = b') (hφ : φ ≫ eqToHom e = φ')
    (h : IsUniversalOver P P' R φ' (𝟙 b') θ) : IsUniversalOver P P' R φ (𝟙 b) θ := by
  subst e hφ
  simpa using h

variable [Quasicategory B] {σ : ComposableArrows O 1} {c : Fin (π.obj (σ.obj 1)).card} {r : ℕ}

attribute [local instance] quasicategory_tensor_NFin

/-- A universal transformation from the tuple of the values of `a` at the inputs of the output `c`,
transported to the operations over `c`, to the value of `b`. -/
structure JoiningTransformation (a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w}))
    (b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})) (c : Fin (π.obj (σ.obj 1)).card) where
  /-- The values at the inputs. -/
  input (i) : L ⟶ sectionsOn p (partSpace.base ω β (leafPart (ρ := σ) c i))
  /-- Their tuple over the operations over the output. -/
  tuple : L ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c))
  /-- The transports to the inputs. -/
  transport (i) : PartTransport ω β (leafHom (ρ := σ) c i)
  /-- The maps from the tuple to the transported values. -/
  proj (_ : Fin (startPart (π := π) c).leaves.card) :
    L ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c))
  /-- The value at the output. -/
  output : L ⟶ sectionsOn p (partSpace.base ω β (endPart (σ := σ) c))
  /-- The transport to the output. -/
  push : PartTransport ω β (pushHom (σ := σ) c)
  /-- The transformation. -/
  map : L ⊗ Δ[1] ⟶ sectionsOn p (partSpace.base ω β (startPart (σ := σ) c))
  input_proj (i) : input i ≫ coCartesianSectionsProj p _ =
    SSet.const (positionsVertex (leafPart c i))
  input_family (i) : partSpace ω (leafPart c i) ◁ input i ≫ familiesMap p _ =
    toParts ω (startTuple σ) ((startPart (π := π) c).leaves.orderEmbOfFin rfl i) ▷ L ≫
      _ ◁ a ≫ vertexFamily ω β p _
  proj_over (i) : proj i ≫ coCartesianSectionsProj p _ =
    snd _ _ ≫ partsPositions (partEdge (leafHom c i))
  isCoCartesianEdge (i) (l : L _⦋0⦌) : IsCoCartesianEdge (coCartesianSectionsProj p _)
    (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ proj i))
  ι₀_proj (i) : ι₀ ≫ proj i = tuple
  ι₁_proj (i) : ι₁ ≫ proj i = input i ≫ (transport i).restrict p
  output_proj : output ≫ coCartesianSectionsProj p _ = SSet.const (positionsVertex (endPart c))
  output_family : partSpace ω (endPart c) ◁ output ≫ familiesMap p _ =
    toParts ω (endTuple σ) c ▷ L ≫ _ ◁ b ≫ vertexFamily ω β p _
  map_over : map ≫ coCartesianSectionsProj p _ = snd _ _ ≫ partsPositions (partEdge (pushHom c))
  ι₀_map : ι₀ ≫ map = tuple
  ι₁_map : ι₁ ≫ map = output ≫ push.restrict p
  isUniversalOver (l : L _⦋0⦌) : IsUniversalOver (PartSections.index ω β p (startPart c))
    (PartSections.index ω β p (endPart c)) (push.pullFunctor p)
    ((SubOperation.toFinPtd σ).map (pushHom c)) (𝟙 _)
    (x := HomotopyCategory.mk (tuple.app _ l)) (y := HomotopyCategory.mk (output.app _ l))
    (HomotopyCategory.homMk (MapEdge.component map ι₀_map ι₁_map l).toTruncated)

/-- At the output `c` a universal transformation leads from the tuple of the values of `a` at its
inputs, transported to the operations over `c`, to the value of `b`. -/
def IsJoinedAt (a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w}))
    (b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})) (c : Fin (π.obj (σ.obj 1)).card) :
    Prop :=
  Nonempty (JoiningTransformation a b c)

/-- **Families of sections over an operator** whose values are joined at every output. -/
theorem exists_family_of_isJoinedAt (hW : leftFibrations (lift ω β)) (hq : IsCoCartesianFamily p)
    {a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w})}
    {b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})} (hab : ∀ c, IsJoinedAt a b c) :
    ∃ F : L ⊗ Δ[1] ⟶ correspondenceFamily ω β p,
      F ≫ correspondenceFamily.proj ω β p = snd _ _ ≫ SSet.yonedaEquiv.symm σ ∧
      ι₀ ≫ F = a ≫ toFamily ω β p _ ∧ ι₁ ≫ F = b ≫ toFamily ω β p _ ∧
      ∀ l : L _⦋0⦌,
        IsUniversalEdge ω β p (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ F)) := by
  have J (c) : JoiningTransformation a b c := (hab c).some
  obtain ⟨F, hF, hF₀, hF₁, hFl⟩ := exists_family_of_tuples hW hq (fun c => (J c).input_proj)
    (fun c => (J c).input_family) (fun c => (J c).transport) (fun c => (J c).proj)
    (fun c => (J c).proj_over) (fun c => (J c).isCoCartesianEdge) (fun c => (J c).ι₀_proj)
    (fun c => (J c).ι₁_proj) (fun c => (J c).output_proj) (fun c => (J c).output_family)
    (fun c => (J c).push) (fun c => (J c).map) (fun c => (J c).map_over) (fun c => (J c).ι₀_map)
    fun c => (J c).ι₁_map
  refine ⟨F, hF, hF₀, hF₁, fun l => ?_⟩
  obtain ⟨s', hs', hl, hs'c⟩ := hFl l
  rw [hl]
  intro c'
  obtain ⟨he, ξ, hξ, hv⟩ := hs'c c'
  exact isUniversalValue_of_iso hs' (J c').push he ξ hξ hv ((J c').isUniversalOver l)

/-- **Values that are sections along spaces are joined** by a universal transformation of sections
along a space to which the operations map. -/
theorem isJoinedAt_of_spaces (hq : IsCoCartesianFamily p)
    (hr : (startPart (π := π) c).leaves.card = r) {i₀ : Fin r → Fin (π.obj (σ.obj 0)).card}
    (hi₀ : StrictMono i₀) (f : ∀ i, startPart (σ := σ) c ⟶ inputPart (i₀ i))
    {a : L ⟶ (vertexSections ω β p (startTuple σ) : SSet.{w})} (v : ∀ i, PositionValue a (i₀ i))
    {b : L ⟶ (vertexSections ω β p (endTuple σ) : SSet.{w})} (n : PositionValue b c)
    (hn : MarkedPair.Descends p (lift n.base (SSet.const (NFin.pt 1))) n.map)
    {K : SSet.{w}} {k : K ⟶ B} {J : partSpace ω (startPart (σ := σ) c) ⟶ K}
    (hJ : J ≫ k = partSpace.base ω β _)
    (hJd : MarkedPair.Descends p (lift k (SSet.const (NFin.pt 1))) J)
    {g : ∀ i, K ⟶ (v i).space} (hg : ∀ i, g i ≫ (v i).base = k)
    (hgv : ∀ i, IsTransportedMap β (f i) (v i).base (J ≫ g i) (v i).map)
    {g' : K ⟶ n.space} (hg' : g' ≫ n.base = k)
    (hgn : IsTransportedMap β (pushHom (σ := σ) c) n.base (J ≫ g') n.map)
    {x : L ⟶ sectionsOn p k} {pr : Fin r → (L ⊗ Δ[1] ⟶ sectionsOn p k)}
    {u : L ⊗ Δ[1] ⟶ sectionsOn p k}
    (hu : IsUniversalTransformation
      (fun i => ((v i).sections ≫ (underlying _).ι) ≫ sectionsPullback p (g i) (hg i))
      (n.sections ≫ (underlying _).ι) g' hg' x pr u) : IsJoinedAt a b c := by
  obtain rfl : i₀ = (startPart (π := π) c).leaves.orderEmbOfFin hr :=
    Finset.orderEmbOfFin_unique hr (fun i => SubOperation.mem_leaves.2 (f i).map_root) hi₀
  subst hr
  have hv₁ : ∀ {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card} {X : SSet.{w}}
      {s : X ⟶ B} {j : positionPoints ω σ₀ r ⟶ X} (hj : j ≫ s = pullback.snd _ _ ≫ β)
      (V : L ⟶ (underlying (coCartesianSectionsProj p (s ▷ NFin.{w})) : SSet.{w})),
      ((V ≫ (underlying _).ι) ≫ sectionsPullback p j hj) ≫ coCartesianSectionsProj p _ =
        SSet.const (NFin.pt 1) := fun hj V => by
    rw [Category.assoc, sectionsPullback_proj, Category.assoc, fibre_ι_comp, SSet.comp_const]
  choose t h ht h₀ h₁ using hgv
  obtain ⟨t', h', ht', h₀', h₁'⟩ := hgn
  choose ϖ hϖ₀ hϖ₁ hϖ hϖl using fun i => exists_pulledTransformation hJ (hg i) (t i).target_base
    (v i).map_base (ht i) (h₀ i) (h₁ i) hq (hu.ι₀_proj i) (hu.ι₁_proj i) (hu.isCoCartesian i).1
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθl⟩ := exists_pulledTransformation hJ hg' t'.target_base n.map_base
    ht' h₀' h₁' hq hu.ι₀_eq hu.ι₁_eq hu.over
  exact ⟨{
    input := fun i => ((v i).sections ≫ (underlying _).ι) ≫ sectionsPullback p (v i).map _
    tuple := x ≫ sectionsPullback p J hJ
    transport := t
    proj := ϖ
    output := (n.sections ≫ (underlying _).ι) ≫ sectionsPullback p n.map _
    push := t'
    map := θ
    input_proj := fun i => (hv₁ (v i).map_base (v i).sections).trans (congrArg SSet.const
      (positionsVertex_of_card (leafPart c i) (card_leaves_eq_one _ rfl)).symm)
    input_family := fun i => by
      have e := sectionsPullback_family_of_valueAt (v i).valueAt_eq
      exact e
    proj_over := fun i => (hϖ i).trans (congrArg (snd _ _ ≫ ·) (partsPositions_leafHom c i).symm)
    isCoCartesianEdge := fun i l => (hϖl i l).1 ((hu.isCoCartesian i).2 l)
    ι₀_proj := hϖ₀
    ι₁_proj := hϖ₁
    output_proj := (hv₁ n.map_base n.sections).trans (congrArg SSet.const
      (positionsVertex_of_card (endPart c) (card_leaves_eq_one _ rfl)).symm)
    output_family := by
      have e := sectionsPullback_family_of_valueAt n.valueAt_eq
      exact e
    map_over := hθ.trans (congrArg (snd _ _ ≫ ·) (partsPositions_pushHom c).symm)
    ι₀_map := hθ₀
    ι₁_map := hθ₁
    isUniversalOver := fun l => isUniversalOver_id_of_comp_eqToHom _ (pushHom_fold c)
      ((hθl l).2 hJd hn (hu.universal l)) }⟩

end SatakeTheory

end
