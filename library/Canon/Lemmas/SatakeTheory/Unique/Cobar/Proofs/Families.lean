import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.Limits.SectionLimit
import Canon.Lemmas.SatakeTheory.Unique.Cobar.FamilyAdjunction
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Cobar

/-!
# Maps of families recovered from a regular object

Let `R`, `T` and `A` be families over `N` and `adj` an adjunction between `R` and `T` over `N`, all
with a common part `B`.  Two maps `R ⟶ A` over `N` that agree on `B` are equivalent as soon as
their composites with the right adjoint are, compatibly with the coaction in the homotopy category,
if the values of both maps are the limits of their cobar diagrams and the composites with the right
adjoint have discrete mapping spaces.

## Main result

* `SatakeTheory.FamilyAdjunction.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace SatakeTheory

open Words

/-! ### Words read backwards -/

namespace Words

theorem dropZeros_reverse {d : SimplexCategoryᵒᵖ} (l : List ((Δ[1] : SSet.{u}).obj d)) :
    dropZeros l.reverse = (dropZeros l).reverse :=
  List.filter_reverse

/-- The words read backwards. -/
def reverse : Words.{u} ⟶ Words :=
  ofLists (fun _ w => w.1.reverse) fun {d d'} θ w => by
    change dropZeros (dropZeros (w.1.map _)).reverse = _
    rw [← dropZeros_reverse, ← List.map_reverse]
    exact dropZeros_eq_self fun h => (mem_dropZeros.1 h).2 rfl

theorem reverse_val {d : SimplexCategoryᵒᵖ} (w : Words.{u}.obj d) :
    (reverse.app d w).1 = w.1.reverse :=
  dropZeros_eq_self fun h => w.2 (List.mem_reverse.1 h)

/-- The non-empty words read backwards. -/
def nonemptyReverse : (nonempty.{u} : SSet.{u}) ⟶ (nonempty.{u} : SSet.{u}) :=
  Subcomplex.lift (nonempty.ι ≫ reverse) (by
    rintro d _ ⟨w, rfl⟩
    change endSimplex d 1 ∈ (reverse.app d w.1).1
    rw [reverse_val]
    exact List.mem_reverse.2 w.2)

theorem nonemptyReverse_val {d : SimplexCategoryᵒᵖ} (w : (nonempty.{u} : SSet.{u}).obj d) :
    (nonemptyReverse.app d w).1.1 = w.1.1.reverse :=
  reverse_val w.1

theorem nonemptyReverse_nonemptyReverse :
    nonemptyReverse ≫ nonemptyReverse = 𝟙 (nonempty.{u} : SSet.{u}) := by
  ext d w
  refine Subtype.ext (Subtype.ext ?_)
  exact (nonemptyReverse_val _).trans
    ((congrArg List.reverse (nonemptyReverse_val w)).trans (List.reverse_reverse _))

/-- Reading backwards is an isomorphism of the non-empty words. -/
@[simps]
def reverseIso : (nonempty.{u} : SSet.{u}) ≅ (nonempty.{u} : SSet.{u}) where
  hom := nonemptyReverse
  inv := nonemptyReverse
  hom_inv_id := nonemptyReverse_nonemptyReverse
  inv_hom_id := nonemptyReverse_nonemptyReverse

end Words

variable {B R T N A : SSet.{u}} {i : B ⟶ R} {t : B ⟶ T} {p : R ⟶ N} {p' : T ⟶ N} {q : A ⟶ N}
  {j : B ⟶ A}

/-- The values of `Φ` are the limits, in the fibres, of their cobar diagrams. -/
def IsCobarLimit (q : A ⟶ N) (η : R ⊗ Δ[1] ⟶ R) (η₀ : ι₀ ≫ η = 𝟙 R) (Φ : R ⟶ A) : Prop :=
  ∀ (F : R _⦋0⦌) (s : N _⦋0⦌) (h : (nonempty.{u} : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
    (x : (fibre q s : SSet.{u}) _⦋0⦌), h ≫ (fibre q s).ι = powerCone η η₀ F ≫ Φ →
      x.1 = Φ.app _ F → IsFinalCone h x

namespace FamilyAdjunction

open MapsExtending

/-- The forgetful map to the sections. -/
abbrev toSections (i : B ⟶ R) (p : R ⟶ N) (q : A ⟶ N) (j : B ⟶ A) :
    MapsExtending i p q j ⟶ (sections q p : SSet.{u}) :=
  Subcomplex.homOfLE inf_le_left

/-- The powers of the unit on maps are those of the unit on the source, read backwards. -/
theorem family_fold (adj : FamilyAdjunction i t p p') {d : SimplexCategoryᵒᵖ}
    (l : List ((Δ[1] : SSet.{u}).obj d)) (r : R.obj d) (z : (MapsExtending i p q j).obj d) :
    (family i p q j).app d (r, fold (adj.unitMap q j) l z) =
      (family i p q j).app d (fold adj.unit l.reverse r, z) := by
  induction l generalizing r with
  | nil => rfl
  | cons t l ih =>
    refine (family_precomp adj.unit adj.unit_comp adj.comp_unit r _ t).trans ((ih _).trans ?_)
    rw [List.reverse_cons, fold, fold, List.foldr_append]
    rfl

/-- The cone of powers at a map, at an object of the source. -/
theorem powerCone_eval (adj : FamilyAdjunction i t p p') {Φ : R ⟶ A} (hΦ : Φ ≫ q = p)
    (hΦj : i ≫ Φ = j) (F : R _⦋0⦌) :
    nonemptyReverse ▷ Δ[1] ≫ CartesianMonoidalCategory.lift (SSet.const F) (𝟙 _) ≫
        R ◁ powerCone (adj.unitMap q j) (adj.ι₀_unitMap q j) (vertex Φ hΦ hΦj) ≫ family i p q j =
      powerCone adj.unit adj.ι₀_unit F ≫ Φ := by
  ext d ⟨w, t⟩
  let m := w.1.1.map fun s => minMap.app d (s, t)
  let v := (SSet.const (vertex Φ hΦ hΦj) : Words ⟶ _).app d w.1
  let f := (SSet.const F : Words ⟶ _).app d w.1
  have h₁ : (cap.app d ((nonemptyReverse.app d w).1, t)).1 = dropZeros m.reverse := by
    change dropZeros ((nonemptyReverse.app d w).1.1.map fun s => minMap.app d (s, t)) = _
    rw [nonemptyReverse_val, List.map_reverse]
  have h₂ : (family i p q j).app d (f, fold (adj.unitMap q j)
      (cap.app d ((nonemptyReverse.app d w).1, t)).1 v) =
        Φ.app d (fold adj.unit (cap.app d (w.1, t)).1 f) := by
    rw [h₁, fold_dropZeros (adj.ι₀_unitMap q j), family_fold, List.reverse_reverse]
    refine (congrArg (fun g : R ⊗ Words ⟶ A => g.app d (fold adj.unit m f, w.1))
      (whiskerLeft_const Φ hΦ hΦj)).trans ?_
    exact congrArg (Φ.app d) (fold_dropZeros adj.ι₀_unit m f).symm
  exact h₂

/-- The cone of powers at a map whose values are the limits of their cobar diagrams is a limit. -/
theorem isFinalCone_powerCone [Quasicategory N] (hq : IsCoCartesianFibration q)
    (adj : FamilyAdjunction i t p p') {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j)
    (h : IsCobarLimit q adj.unit adj.ι₀_unit Φ) :
    IsFinalCone (powerCone (adj.unitMap q j) (adj.ι₀_unitMap q j) (vertex Φ hΦ hΦj) ≫
      toSections i p q j) ((toSections i p q j).app _ (vertex Φ hΦ hΦj)) := by
  refine isFinalCone_sections fun F z hz hz' =>
    relativeLimitCones.isFinalOver_toDiagrams hq z fun s k x hk hx => ?_
  have e := (h F s (nonemptyReverse ▷ Δ[1] ≫ k) x (by
    rw [Category.assoc, hk, hz, ← adj.powerCone_eval hΦ hΦj]
    rfl) (by
    rw [hx, hz']
    exact congrArg (fun f : R ⟶ A => f.app _ F)
      (Equiv.symm_apply_apply _ _))).precomp_iso reverseIso
  rwa [reverseIso_hom, ← comp_whiskerRight_assoc, nonemptyReverse_nonemptyReverse, id_whiskerRight,
    Category.id_comp] at e

/-- **Comparison of maps of families by the cobar diagram.** -/
theorem areNaturallyEquivalentOver [Quasicategory N] (hq : IsCoCartesianFibration q)
    (adj : FamilyAdjunction i t p p') {Φ Ψ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦj : i ≫ Φ = j)
    (hΨ : Ψ ≫ q = p) (hΨj : i ≫ Ψ = j) (hΦl : IsCobarLimit q adj.unit adj.ι₀_unit Φ)
    (hΨl : IsCobarLimit q adj.unit adj.ι₀_unit Ψ) (G : Set (MapsExtending t p' q j _⦋0⦌))
    (hG : ∀ y ∈ G, (adj.direct q j).app _ ((adj.inverse q j).app _ y) ∈ G)
    (hGΦ : (adj.direct q j).app _ (vertex Φ hΦ hΦj) ∈ G)
    (hGΨ : (adj.direct q j).app _ (vertex Ψ hΨ hΨj) ∈ G)
    (hfill : ∀ y ∈ G, ∀ z ∈ G, ∀ (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u}) ⟶ (MapsExtending t p' q j).mapSpace y z),
      ∃ σ : Δ[n + 2] ⟶ (MapsExtending t p' q j).mapSpace y z, ∂Δ[n + 2].ι ≫ σ = β)
    (e : MapsExtending t p' q j _⦋1⦌)
    (e₁ : (MapsExtending t p' q j).δ 1 e = (adj.direct q j).app _ (vertex Φ hΦ hΦj))
    (e₀ : (MapsExtending t p' q j).δ 0 e = (adj.direct q j).app _ (vertex Ψ hΨ hΨj))
    (he : (MapsExtending t p' q j).IsInvertibleEdge e)
    (hsq : IsSquare e (adj.coaction hΨ hΨj) (adj.coaction hΦ hΦj)
      ((adj.direct q j).app _ ((adj.inverse q j).app _ e))) :
    AreNaturallyEquivalentOver q Φ Ψ := by
  have := hq.1
  obtain ⟨a, ha⟩ := exists_isInvertibleEdge_of_cobar (adj.direct q j) (adj.inverse q j)
    (adj.unitMap q j) (adj.ι₀_unitMap q j) (adj.ι₁_unitMap q j)
    {z | ∃ y ∈ G, (adj.inverse q j).app _ y = z}
    (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, hG y hy, rfl⟩)
    (by
      rintro _ ⟨y, -, rfl⟩
      exact adj.exists_retraction y)
    (by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact hfill _ (hG y hy) _ (hG z hz))
    ⟨_, hGΦ, rfl⟩ ⟨_, hGΨ, rfl⟩ e e₁ e₀ he
    (by
      rw [letter, adj.direct_unitMap, adj.direct_unitMap]
      exact hsq)
    (toSections i p q j) (isFinalCone_powerCone hq adj hΦ hΦj hΦl)
    (isFinalCone_powerCone hq adj hΨ hΨj hΨl)
  have key := FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge
    (sections q p).ι (homVertexEquiv R N p) (fibre_ι_comp _ _) ha
  have hs : ∀ {F : R ⟶ A} (hF : F ≫ q = p) (hFj : i ≫ F = j), (homVertexEquiv R A).symm
      ((sections q p).ι.app _ ((toSections i p q j).app _ (vertex F hF hFj))) = F := fun _ _ =>
    Equiv.symm_apply_apply _ _
  rwa [hs, hs] at key

end FamilyAdjunction

end SatakeTheory

end
