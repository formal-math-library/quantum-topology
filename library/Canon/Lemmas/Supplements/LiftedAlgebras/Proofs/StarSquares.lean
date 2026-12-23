import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.SpanDiagram.Partition
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.CartesianSquares
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Family
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Partitions

/-!
# Points of tuples

The points of a tuple of objects are the tuples of points of its members.

## Main results

* `Supplements.isCartesianSquare_leaves`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)

include h

/-- The fibres over a pointed set form a homotopy cartesian square. -/
theorem isCartesianSquare_fibre (c : NFin.{u} _⦋0⦌) :
    IsCartesianSquare (fibre (w ≫ q) c).ι (fibreMap w rfl c) w (fibre q c).ι := by
  have := h.base.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have : SSet.Quasicategory (fibre q c : SSet.{u}) := inferInstance
  refine .of_isPullback ⟨⟨(SSet.Subcomplex.lift_ι _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
    SSet.Subcomplex.lift s.fst (range_le_fibre _ _ _ ?_)) (fun s => rfl) (fun s => ?_)
      fun s m h₁ _ => (cancel_mono (fibre (w ≫ q) c).ι).1 h₁⟩⟩
    (isIsofibration_of_isCoCartesianFibration h.fibration)
  · rw [← Category.assoc, s.condition, Category.assoc, fibre_ι_comp, SSet.comp_const]
  · refine (cancel_mono (fibre q c).ι).1 (Eq.trans ?_ s.condition)
    rfl

variable {r : ℕ} {u : Star.{u} r ⟶ NFin.{u}} {T T' : SSet.{u}} {φ : Star.{u} r ⊗ T ⟶ W}
  {φ' : Star.{u} r ⊗ T' ⟶ V} {b : T ⟶ T'}

/-- **The points of a tuple of objects are the tuples of points of its members**, also in
families. -/
theorem isCartesianSquare_leaves {m : ℕ} {k : Fin r → ℕ}
    {α : ∀ i, FinPtd.of.{u} m ⟶ FinPtd.of (k i)} (hα : IsInertPartition α)
    (hc : u.app _ (Star.centre r) = NFin.pt m) (hl : ∀ i, u.app _ (Star.leaf i) = NFin.pt (k i))
    (he : ∀ i, ((Star.rayEdge i).map u).edge = ComposableArrows.mk₁ (α i))
    (hφw : φ ≫ w = _ ◁ b ≫ φ') (hφ' : φ' ≫ q = fst _ _ ≫ u)
    (hφe : ∀ e x, IsCoCartesianEdge (w ≫ q) (φ.app (op ⦋1⦌) (e, T.σ 0 x)))
    (hφe' : ∀ e x, IsCoCartesianEdge q (φ'.app (op ⦋1⦌) (e, T'.σ 0 x)))
    (hb : IsCartesianSquare (lift (SSet.const (Star.centre r)) (𝟙 T) ≫ φ) b w
      (lift (SSet.const (Star.centre r)) (𝟙 T') ≫ φ')) :
    IsCartesianSquare (Pi.lift fun i => lift (SSet.const (Star.leaf i)) (𝟙 T) ≫ φ) b
      (Limits.Pi.map fun _ => w)
      (Pi.lift fun i => lift (SSet.const (Star.leaf i)) (𝟙 T') ≫ φ') := by
  have hp := h.total.isCoCartesianFibration
  have hq := h.base.isCoCartesianFibration
  have := hp.1
  have := hq.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have : SSet.Quasicategory W := SSet.quasicategory_of_innerFibration (w ≫ q)
  -- families over the star as sections
  obtain ⟨a, ha⟩ := Star.exists_sections_hom (p := w ≫ q) (w := u) hp.1 φ
    (by rw [← Category.assoc, hφw, Category.assoc, hφ', whiskerLeft_fst_assoc])
    fun i t => by rw [Star.component_alongRay]; exact hφe _ _
  obtain ⟨s, hs⟩ := Star.exists_sections_hom (p := q) (w := u) hq.1 φ' hφ'
    fun i t => by rw [Star.component_alongRay]; exact hφe' _ _
  obtain ⟨P, hP⟩ := Star.exists_sections_hom (p := q) (w := u) hq.1
    (Star.family (𝟙 (Star.sections (w ≫ q) u)) ≫ w)
    (by rw [Category.assoc, Star.family_comp])
    fun i t => by
      have := Star.isCoCartesianEdge_component_family (𝟙 (Star.sections (w ≫ q) u)) i t
      rw [Star.component_alongRay] at this ⊢
      exact h.isCoCartesianEdge_app _ this
  have hPc {Y : SSet.{u}} (y : Y ⟶ Star.sections (w ≫ q) u) :
      Star.family (y ≫ P) = Star.family y ≫ w := by
    rw [Star.family_precomp, hP, ← Category.assoc, ← Star.family_precomp, Category.comp_id]
  have haP : a ≫ P = b ≫ s := Star.sections_hom_ext (by
    rw [hPc, ha, hφw, Star.family_precomp, hs])
  -- evaluation of sections
  have hev (x : (Star.{u} r) _⦋0⦌) : Star.evalVertex (w ≫ q) u x ≫ fibreMap w rfl _ =
      P ≫ Star.evalVertex q u x := by
    rw [← cancel_mono (fibre q _).ι, Category.assoc, Category.assoc, Star.comp_evalVertex_ι, hP,
      ← Category.assoc (lift _ _), ← Star.comp_evalVertex_ι, Category.id_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)
  have hcentre : IsCartesianSquare (Star.evalVertex (w ≫ q) u (Star.centre r) ≫ (fibre _ _).ι) P w
      (Star.evalVertex q u (Star.centre r) ≫ (fibre _ _).ι) := by
    have hE {X : SSet.{u}} {p : X ⟶ NFin.{u}} (hp : IsCoCartesianFibration p) :
        IsEquivalence (Star.evalVertex p u (Star.centre r)) := by
      have := hp.1
      have : SSet.Quasicategory (Star.sections p u) := quasicategory_coCartesianSections_point p _
      exact isEquivalence_of_trivialFibration _ fun m =>
        Star.trivialFibrations_evalVertex_centre hp _
          (MorphismProperty.monomorphisms.infer_property _)
    exact ((isCartesianSquare_fibre h _).paste_iff (hev _)).1
      (.of_isEquivalence (hev _) (hE hp) (hE hq))
  have hleaves : IsCartesianSquare
      (Star.evalLeaves (w ≫ q) u ≫ Limits.Pi.map fun _ => (fibre _ _).ι) P
      (Limits.Pi.map fun _ => w) (Star.evalLeaves q u ≫ Limits.Pi.map fun _ => (fibre _ _).ι) := by
    have hE {X : SSet.{u}} {p : X ⟶ NFin.{u}} (hp : InfinityCat.IsSymmetricMonoidal p) :
        IsEquivalence (Star.evalLeaves p u) := by
      have := hp.isCoCartesianFibration.1
      have : SSet.Quasicategory (Star.sections p u) := quasicategory_coCartesianSections_point p _
      obtain ⟨F, hF, hFe⟩ := hp.exists_partition hα.isInert hα.existsUnique
        (fun i => (Star.rayEdge i).map u) hc hl he
      exact isEquivalence_of_trivialFibration _ fun m =>
        Star.trivialFibrations_evalLeaves hp.isCoCartesianFibration F hF hFe _
          (MorphismProperty.monomorphisms.infer_property _)
    have hw : Star.evalLeaves (w ≫ q) u ≫ (Limits.Pi.map fun i => fibreMap w rfl _) =
        P ≫ Star.evalLeaves q u := Pi.hom_ext _ _ fun i => by
      rw [Star.evalLeaves, Star.evalLeaves, Category.assoc, Category.assoc, Limits.Pi.map_π,
        Pi.lift_π_assoc, Pi.lift_π, hev]
    exact ((IsCartesianSquare.pi fun i : Fin r =>
      isCartesianSquare_fibre h (u.app _ (Star.leaf i))).paste_iff hw).1
        (.of_isEquivalence hw (hE h.total) (hE h.base))
  have key : IsCartesianSquare a b P s := by
    refine (hcentre.paste_iff haP).2 ?_
    rwa [Star.comp_evalVertex_ι, Star.comp_evalVertex_ι, ha, hs]
  have hπ {X Y : SSet.{u}} {p : X ⟶ NFin.{u}} (y : Y ⟶ Star.sections p u) :
      y ≫ Star.evalLeaves p u ≫ (Limits.Pi.map fun _ => (fibre _ _).ι) =
        Pi.lift fun i => lift (SSet.const (Star.leaf i)) (𝟙 Y) ≫ Star.family y :=
    Pi.hom_ext _ _ fun i => by
      rw [Star.evalLeaves, Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
        Pi.lift_π, Star.comp_evalVertex_ι]
  have := (hleaves.paste_iff haP).1 key
  rwa [hπ, hπ, ha, hs] at this

end Supplements

end
