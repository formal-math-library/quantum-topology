import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionComparison
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Proofs.BasicCovers

/-!
# Maps out of a disjoint union of affines

Let a prestack be covered by finitely many Zariski opens with initial points that meet only over
zero algebras.  Then maps from it to a derived stack are families of values at the initial points.

## Main results

* `SatakeTheory.isWeakEquivalence_precomp_union`: maps out of a union of two sieves.
* `SatakeTheory.isWeakEquivalence_precomp_isEmpty`: maps out of a prestack over zero algebras.
* `SatakeTheory.isWeakEquivalence_precomp_disjointCover`: maps out of a disjoint union of affines.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat InfinityCat.LeftLocalization
open DerivedGeometry

noncomputable section

namespace SatakeTheory

section Union

variable {B L L' : SSet.{u}} {W : Over B}

/-- Restriction of maps into a left fibration along a map of unions of two sieves is a weak
equivalence when it is one on the two sieves and on their intersections. -/
theorem isWeakEquivalence_precomp_union (hW : SSet.leftFibrations W.hom) (p : L ⟶ B)
    (σ : L' ⟶ L) {P₁ P₂ : Set (L _⦋0⦌)} {Q₁ Q₂ : Set (L' _⦋0⦌)}
    (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂)
    (h₁' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₁ → b ∈ Q₁)
    (h₂' : ∀ {a b : L' _⦋0⦌}, SSet.Edge a b → a ∈ Q₂ → b ∈ Q₂)
    (hQ₁ : ∀ z ∈ Q₁, σ.app _ z ∈ P₁) (hQ₂ : ∀ z ∈ Q₂, σ.app _ z ∈ P₂)
    (hσ₁ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₁)
      (show fullMap σ hQ₁ ≫ (fullSubcomplex L P₁).ι ≫ p =
        (fullSubcomplex L' Q₁).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₂ : HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ hQ₂)
      (show fullMap σ hQ₂ ≫ (fullSubcomplex L P₂).ι ≫ p =
        (fullSubcomplex L' Q₂).ι ≫ σ ≫ p from rfl) W.hom))
    (hσ₀ : HigherCat.IsWeakEquivalence (mapOver.precomp
      (fullMap (P := Q₁ ∩ Q₂) (Q := P₁ ∩ P₂) σ fun z hz => ⟨hQ₁ z hz.1, hQ₂ z hz.2⟩)
      (show _ ≫ (fullSubcomplex L (P₁ ∩ P₂)).ι ≫ p =
        (fullSubcomplex L' (Q₁ ∩ Q₂)).ι ≫ σ ≫ p from rfl) W.hom)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (fullMap (P := Q₁ ∪ Q₂) (Q := P₁ ∪ P₂) σ fun z hz => hz.imp (hQ₁ z) (hQ₂ z))
      (show _ ≫ (fullSubcomplex L (P₁ ∪ P₂)).ι ≫ p =
        (fullSubcomplex L' (Q₁ ∪ Q₂)).ι ≫ σ ≫ p from rfl) W.hom) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  let sq := bicartSq_fullSubcomplex h₁ h₂
  let sq' := bicartSq_fullSubcomplex h₁' h₂'
  have : Fibration (sieveRes p W.hom sq.le₁₂) := hW.fibration_precomp _ rfl
  have : Fibration (sieveRes (σ ≫ p) W.hom sq'.le₁₂) := hW.fibration_precomp _ rfl
  refine Export.isWeakEquivalence_of_isPullback_cospan hσ₁ hσ₂ hσ₀ ?_ ?_
    (isPullback_precomp_union p (q := W.hom) sq)
    (isPullback_precomp_union (σ ≫ p) (q := W.hom) sq') ?_ ?_
  all_goals
    simp only [sieveRes, SSet.ArrowRetraction.precomp_comp]
    apply precomp_congr
    rfl

end Union

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k)}

/-- Maps into a derived stack out of a prestack over zero algebras form a contractible space. -/
theorem isWeakEquivalence_precomp_isEmpty (hW : IsDerivedStack W) {Z E : SSet.{u + 1}}
    [IsEmpty (E _⦋0⦌)] {p : Z ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p)
    (hZ : ∀ z, Subsingleton (pointRing (animatedAlgebras.piZero k) p z)) (j : E ⟶ Z)
    {f : E ⟶ animatedAlgebras k} (hj : j ≫ p = f) :
    HigherCat.IsWeakEquivalence (mapOver.precomp j hj W.hom) := by
  have := animatedAlgebras.quasicategory k
  have h : Restricts (subι p (fullSubcomplex Z ∅)) W := by
    refine restricts_of_slices hp _ hW.1 fun z => ⟨fullSubcomplex _ ∅, ?_,
      restricts_empty_of_subsingleton hW _ (hZ z)⟩
    exact preimage_fullSubcomplex_eq _ _ fun _ => Iff.rfl
  have : IsEmpty ((fullSubcomplex Z ∅ : SSet.{u + 1}) _⦋0⦌) :=
    ⟨fun a => (vertex_mem_fullSubcomplex_iff a.1).1 a.2⟩
  obtain ⟨i⟩ := nonempty_hom_of_isEmpty (X := E) (fullSubcomplex Z ∅ : SSet.{u + 1})
  obtain ⟨i'⟩ := nonempty_hom_of_isEmpty (X := (fullSubcomplex Z ∅ : SSet.{u + 1})) E
  have : IsIso i := ⟨i', hom_ext_of_isEmpty_vertex _ _, hom_ext_of_isEmpty_vertex _ _⟩
  have e : mapOver.precomp j hj W.hom = restr (subι p (fullSubcomplex Z ∅)) W ≫
      mapOver.precomp i (hom_ext_of_isEmpty_vertex _ _) W.hom := by
    refine Eq.trans ?_ (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).symm
    exact precomp_congr (hom_ext_of_isEmpty_vertex _ _) _ _
  rw [e]
  exact (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
    h a (MorphismProperty.monomorphisms.infer_property a)).comp
      (isWeakEquivalence_precomp_leftAnodyne hW.1 i
        (fun _ _ q _ => HasLiftingProperty.of_left_iso i q) _)

/-- A vertex of a simplicial set with one simplex in each degree is left anodyne. -/
theorem leftAnodyne_const_of_subsingleton {Z : SSet.{u}} (hZ : ∀ d, Subsingleton (Z.obj d))
    (v : Z _⦋0⦌) : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Z) := by
  have : IsIso (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Z) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from Z, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => (hZ d).elim _ _⟩
  exact fun _ _ q _ => HasLiftingProperty.of_left_iso _ q

/-- **Maps out of a disjoint union of affines.** Let a prestack be covered by finitely many Zariski
opens with initial points that meet only over zero algebras.  Then restriction to these points is
a weak equivalence on maps into a derived stack. -/
theorem isWeakEquivalence_precomp_disjointCover [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hW : IsDerivedStack W) {L : SSet.{u + 1}}
    {p : L ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p) {J : Type (u + 1)} [Finite J]
    (σ : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ L) (P : J → Set (L _⦋0⦌))
    (hσ : ∀ j, σ.app _ j ∈ P j)
    (hv : ∀ j, SSet.leftAnodyne
      (SSet.const ⟨σ.app _ j, (vertex_mem_fullSubcomplex_iff _).2 (hσ j)⟩ :
        (Δ[0] : SSet.{u + 1}) ⟶ (fullSubcomplex L (P j) : SSet.{u + 1})))
    (hP : ∀ j, IsZariskiOpen (animatedAlgebras.piZero k) p (P j))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) p x) → ∃ j, x ∈ P j)
    (hdis : ∀ i j, i ≠ j → ∀ x ∈ P i ∩ P j,
      Subsingleton (pointRing (animatedAlgebras.piZero k) p x))
    {f : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ animatedAlgebras k} (hf : σ ≫ p = f) :
    HigherCat.IsWeakEquivalence (mapOver.precomp σ hf W.hom) := by
  classical
  subst hf
  have := animatedAlgebras.quasicategory k
  let K : SSet.{u + 1} := (Functor.const SimplexCategoryᵒᵖ).obj J
  have hK : ∀ {Q : Set (K _⦋0⦌)} {a b : K _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q := fun e h =>
    e.tgt_eq ▸ e.src_eq.symm ▸ h
  have hU : ∀ (T : Set J) {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ ⋃ j ∈ T, P j → b ∈ ⋃ j ∈ T, P j := by
    intro T a b e h
    obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 h
    exact Set.mem_iUnion₂.2 ⟨j, hj, (hP j).mem_of_edge e h⟩
  have zero : ∀ {Q : Set (K _⦋0⦌)} {R : Set (L _⦋0⦌)} (_ : Q = ∅)
      (_ : ∀ a b, SSet.Edge a b → a ∈ R → b ∈ R)
      (_ : ∀ x ∈ R, Subsingleton (pointRing (animatedAlgebras.piZero k) p x))
      (h : ∀ j ∈ Q, σ.app _ j ∈ R),
      HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ h)
        (show _ ≫ (fullSubcomplex L R).ι ≫ p = (fullSubcomplex K Q).ι ≫ σ ≫ p from rfl)
        W.hom) := by
    rintro Q R rfl hR h₀ h
    have : IsEmpty ((fullSubcomplex K ∅ : SSet.{u + 1}) _⦋0⦌) :=
      ⟨fun a => (vertex_mem_fullSubcomplex_iff a.1).1 a.2⟩
    exact isWeakEquivalence_precomp_isEmpty hW (SSet.leftHornInclusions.rlp.comp_mem _ _
      (leftFibrations_fullSubcomplex_ι R hR) hp)
      (fun z => h₀ z.1 ((vertex_mem_fullSubcomplex_iff _).1 z.2)) _ _
  -- the union of the opens of some labels
  have key : ∀ (T : Finset J) (Q : Set (K _⦋0⦌)) (R : Set (L _⦋0⦌)) (_ : Q = (T : Set J))
      (_ : R = ⋃ j ∈ (T : Set J), P j) (h : ∀ j ∈ Q, σ.app _ j ∈ R),
      HigherCat.IsWeakEquivalence (mapOver.precomp (fullMap σ h)
        (show _ ≫ (fullSubcomplex L R).ι ≫ p = (fullSubcomplex K Q).ι ≫ σ ≫ p from rfl) W.hom) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rintro Q R hQ rfl h
      exact zero (hQ.trans Finset.coe_empty) (fun a b => hU _) (by simp) h
    | insert i T hi ih =>
      rintro Q R hQ hR h
      obtain rfl : Q = {i} ∪ (T : Set J) := by rw [hQ, Finset.coe_insert, Set.insert_eq]
      obtain rfl : R = P i ∪ ⋃ j ∈ (T : Set J), P j := by
        rw [hR, Finset.coe_insert, Set.biUnion_insert]
      refine isWeakEquivalence_precomp_union hW.1 p σ (hP i).mem_of_edge (hU _) hK hK
        (by rintro j rfl; exact hσ j) (fun j hj => Set.mem_biUnion hj (hσ j)) ?_
        (ih _ _ rfl rfl _) (zero ?_ ?_ ?_ _)
      · let v : (fullSubcomplex K {i} : SSet.{u + 1}) _⦋0⦌ :=
          ⟨i, (vertex_mem_fullSubcomplex_iff _).2 rfl⟩
        refine isWeakEquivalence_precomp_of_comp_leftAnodyne hW.1 (SSet.const v) _
          (leftAnodyne_const_of_subsingleton (fun d => ⟨fun a b => Subtype.ext ?_⟩) v)
          ((SSet.const_comp v _).symm ▸ hv i) _ _
        exact (a.2 (SimplexCategory.const _ _ 0)).trans (b.2 (SimplexCategory.const _ _ 0)).symm
      · exact Set.eq_empty_of_forall_notMem fun j hj => hi (hj.1 ▸ hj.2)
      · exact fun a b e h => ⟨(hP i).mem_of_edge e h.1, hU _ e h.2⟩
      · rintro x ⟨hx, h⟩
        obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 h
        exact hdis i j (fun e => hi (e ▸ hj)) x ⟨hx, h⟩
  have hU₁ : Restricts (subι p (fullSubcomplex L (⋃ j, P j))) W :=
    restricts_iUnion_of_isZariskiOpen _ hW.1 (restricts_unitArrows_of_isDerivedStack hT hW)
      exists_edge_field hp P hP hcov
  have hK₁ : Restricts (subι (σ ≫ p) (fullSubcomplex K Set.univ)) W :=
    restricts_subι_of_univ _ fun _ => Set.mem_univ _
  have : Fintype J := Fintype.ofFinite J
  have h₁ := key (Finset.univ : Finset J) Set.univ (⋃ j, P j) (Finset.coe_univ (α := J)).symm
    (by simp) fun j _ => Set.mem_iUnion.2 ⟨j, hσ j⟩
  refine HigherCat.IsWeakEquivalence.of_comp_right (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
    hK₁ a (MorphismProperty.monomorphisms.infer_property a)) ?_
  have h₂ := (CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
    hU₁ a (MorphismProperty.monomorphisms.infer_property a)).comp h₁
  rw [SSet.ArrowRetraction.precomp_comp] at h₂ ⊢
  exact h₂

end SatakeTheory

end
