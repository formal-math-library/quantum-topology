import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation

/-!
# Sheaves at the positions of a tuple

Let a space over operations and animated algebras be a left fibration.  The sheaves of its family
over a tuple of colours are the families of quasi-coherent sheaves on the prestacks of points at the
positions of the tuple.

## Main definitions and results

* `SatakeTheory.positionPrestack`: the prestack of points at a position.
* `SatakeTheory.positionSheaf`: the sheaf at a position.
* `SatakeTheory.exists_hom_positionSheaf`, `SatakeTheory.positionSheaf_hom_ext`: sheaves over a tuple
  are families of sheaves at its positions.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat InfinityCat.MarkedPair LanglandsSpectral LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionBase positionOperation)

noncomputable section

namespace SatakeTheory

section Iso

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0}
  {r : Fin (π.obj (σ₀.obj 0)).card} {a : K ⟶ B}

/-- Sections along an isomorphic space are the sections at the position. -/
theorem isIso_positionSections_of_isIso (j : positionPoints ω σ₀ r ⟶ K) [IsIso j]
    (hj : j ≫ a = pullback.snd _ _ ≫ β) : IsIso (positionSections p j hj) := by
  obtain ⟨G, hG⟩ := exists_restrict (q := p) (g := fst _ Δ[0] ≫ positionBase ω β σ₀ r)
    (t := stdSimplex.obj₀Equiv.symm 0) (g' := a ▷ NFin.{w}) (t' := NFin.pt 1) (inv j) (by
      rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp, IsIso.inv_comp_eq,
        comp_lift_eq_positionBase j hj])
  refine ⟨G, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
  · rw [whiskerLeft_comp_sectionFamily (positionSections_family p j hj) hG, IsIso.inv_hom_id,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [whiskerLeft_comp_sectionFamily hG (positionSections_family p j hj), IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Iso

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W L : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a)) {σ₀ : ComposableArrows O 0}

variable (ω a) in
/-- The sheaves on the points over the operations, as a family over the operators. -/
abbrev operationSheaves : SSet.{u + 1} :=
  correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k)

/-- The projection of a full part of these sheaves to the operators. -/
abbrev fullPartProj (P : Set ((operationSheaves ω a) _⦋0⦌)) :
    (InfinityCat.fullSubcomplex (operationSheaves ω a) P : SSet.{u + 1}) ⟶ nerve O :=
  (InfinityCat.fullSubcomplex _ P).ι ≫ correspondenceFamily.proj _ _ _

/-- The prestack of the points at a position of a tuple. -/
abbrev positionPrestack (σ₀ : ComposableArrows O 0) (r : Fin (π.obj (σ₀.obj 0)).card) :
    Prestack k :=
  operationPrestack ω a hW (positionOperation σ₀ r)

/-- The dg points at a position are those of the prestack. -/
abbrev toPositionPrestack (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionPoints (pullback.fst a (toAnimated k) ≫ ω) σ₀ r ⟶
      (Prestack.dgPoints (positionPrestack hW σ₀ r) : SSet.{u + 1}) :=
  (operationDGPointsIso hW (positionOperation σ₀ r)).inv

omit [CharZero k] in
theorem toPositionPrestack_base (r : Fin (π.obj (σ₀.obj 0)).card) :
    toPositionPrestack hW r ≫ Prestack.dgPoints.algebra _ =
      pullback.snd _ _ ≫ pullback.snd a (toAnimated k) :=
  (Iso.inv_comp_eq _).2 (operationDGPointsIso_hom_base hW _).symm

/-- The sheaves over a tuple of colours. -/
abbrev sheavesOver (ω : W ⟶ nerve (Operation π)) (a : W ⟶ animatedAlgebras k)
    (σ₀ : ComposableArrows O 0) : SSet.{u + 1} :=
  vertexSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) σ₀

/-- Sheaves on the prestack of points at a position as sections at it. -/
abbrev ofPositionSheaf (r : Fin (π.obj (σ₀.obj 0)).card) :
    (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}) ⟶ sectionsOver (moduleFamilyProj k)
      (positionBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) σ₀ r) :=
  positionSections (moduleFamilyProj k) (toPositionPrestack hW r) (toPositionPrestack_base hW r)

instance isIso_ofPositionSheaf (r : Fin (π.obj (σ₀.obj 0)).card) : IsIso (ofPositionSheaf hW r) :=
  isIso_positionSections_of_isIso _ _

variable (σ₀) in
/-- **The sheaf at a position** of a sheaf over a tuple. -/
def positionSheaf (r : Fin (π.obj (σ₀.obj 0)).card) :
    sheavesOver ω a σ₀ ⟶ (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}) :=
  valueAt _ _ _ σ₀ r ≫ inv (ofPositionSheaf hW r)

@[reassoc]
theorem positionSheaf_ofPositionSheaf (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionSheaf hW σ₀ r ≫ ofPositionSheaf hW r = valueAt _ _ _ σ₀ r := by
  rw [positionSheaf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Sheaves over a tuple are determined by those at its positions. -/
theorem positionSheaf_hom_ext {F G : L ⟶ sheavesOver ω a σ₀}
    (h : ∀ r, F ≫ positionSheaf hW σ₀ r = G ≫ positionSheaf hW σ₀ r) : F = G :=
  vertexSections_hom_ext fun r => by rw [← positionSheaf_ofPositionSheaf hW, reassoc_of% h r]

/-- **Sheaves at the positions of a tuple are those of a sheaf over it.** -/
theorem exists_hom_positionSheaf
    (F : ∀ r, L ⟶ (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1})) :
    ∃ G : L ⟶ sheavesOver ω a σ₀, ∀ r, G ≫ positionSheaf hW σ₀ r = F r := by
  obtain ⟨G, hG⟩ := exists_hom_vertexSections (σ₀ := σ₀) fun r => F r ≫ ofPositionSheaf hW r
  refine ⟨G, fun r => ?_⟩
  rw [positionSheaf, ← Category.assoc, hG, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (σ₀) in
/-- **The sheaves over a tuple are the product of those at its positions.** -/
def isLimitPositionSheaf : IsLimit (Fan.mk (sheavesOver ω a σ₀) (positionSheaf hW σ₀)) :=
  Fan.IsLimit.mk _ (fun s => (exists_hom_positionSheaf hW s.proj).choose)
    (fun s r => (exists_hom_positionSheaf hW s.proj).choose_spec r)
    (fun s _ hm => positionSheaf_hom_ext hW fun r =>
      (hm r).trans ((exists_hom_positionSheaf hW s.proj).choose_spec r).symm)

/-- The value of a family of sheaves over a tuple at a position. -/
def positionValue (b : L ⟶ sheavesOver ω a σ₀) (r : Fin (π.obj (σ₀.obj 0)).card) :
    PositionValue b r where
  space := Prestack.dgPoints (positionPrestack hW σ₀ r)
  base := Prestack.dgPoints.algebra _
  map := toPositionPrestack hW r
  map_base := toPositionPrestack_base hW r
  sections := b ≫ positionSheaf hW σ₀ r
  valueAt_eq := ((Category.assoc _ _ _).trans
    (congrArg (b ≫ ·) (positionSheaf_ofPositionSheaf hW r))).symm

instance isIso_positionValue_map (b : L ⟶ sheavesOver ω a σ₀)
    (r : Fin (π.obj (σ₀.obj 0)).card) : IsIso (positionValue hW b r).map :=
  inferInstanceAs (IsIso (toPositionPrestack hW r))

end SatakeTheory

end
