import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Families
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Unique.Cobar.UniversalShift

/-!
# Maps of families whose values are limits of their cobar diagrams

Let an adjunction between families with stable fibres be given, exact on the fibres.  If the values
of the right adjoint generate the fibres, the values of every exact map of families are the limits
of their cobar diagrams.

## Main results

* `SatakeTheory.FamilyAdjunction.isCobarLimit_of_generation`
* `SatakeTheory.FamilyAdjunction.isCobarLimit_of_isSplitMono`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open Words

/-- An edge with a retraction splits in the homotopy category. -/
theorem isSplitMono_homMk_of_triangle {Z : SSet.{u}} [Quasicategory Z] {x y : Z _⦋0⦌} (a : Edge x y)
    (τ : Δ[2] ⟶ Z) (h₂ : SSet.stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm a.edge)
    (h₁ : SSet.stdSimplex.δ 1 ≫ τ = SSet.const x) :
    IsSplitMono (HomotopyCategory.homMk a.toTruncated) := by
  have d₂ : Z.δ 2 (SSet.yonedaEquiv τ) = a.edge := by
    rw [← yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have d₁ : Z.δ 1 (SSet.yonedaEquiv τ) = (Edge.id x).edge := by
    rw [← yonedaEquiv_δ_comp, h₁]
    exact SSet.const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let r : Edge y x := Edge.mk (Z.δ 0 (SSet.yonedaEquiv τ))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) _).symm.trans
      ((congrArg (Z.δ 0) d₂).trans a.tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).symm.trans
      ((congrArg (Z.δ 0) d₁).trans (Edge.id x).tgt_eq))
  have S : Edge.CompStruct a r (Edge.id x) := Edge.CompStruct.mk (SSet.yonedaEquiv τ) d₂ rfl d₁
  exact ⟨⟨HomotopyCategory.homMk r.toTruncated,
    ((TwoCells.nonempty_compStruct_iff a r _).1 ⟨S⟩).trans
      (HomotopyCategory.homMk_id (V := (truncation 2).obj Z) x)⟩⟩

variable {B R T N A : SSet.{u}} {i : B ⟶ R} {t : B ⟶ T} {p : R ⟶ N} {p' : T ⟶ N} {q : A ⟶ N}

namespace FamilyAdjunction

variable (adj : FamilyAdjunction i t p p') (s : N _⦋0⦌)

/-- The unit on a fibre. -/
def fibreUnit : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ (fibre p s : SSet.{u}) :=
  Subcomplex.lift ((fibre p s).ι ▷ Δ[1] ≫ adj.unit) (range_le_fibre _ _ _ (by
    rw [Category.assoc, adj.unit_comp, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))

theorem ι₀_fibreUnit : ι₀ ≫ adj.fibreUnit s = 𝟙 _ := by
  rw [← cancel_mono (fibre p s).ι, Category.assoc, fibreUnit, Subcomplex.lift_ι, ι₀_comp_assoc,
    adj.ι₀_unit, Category.comp_id, Category.id_comp]

theorem fold_fibreUnit {d : SimplexCategoryᵒᵖ} (l : List ((Δ[1] : SSet.{u}).obj d))
    (z : (fibre p s : SSet.{u}).obj d) : (fold (adj.fibreUnit s) l z).1 = fold adj.unit l z.1 := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun y => adj.unit.app d (y, a)) ih

theorem ι₁_fibreUnit : ι₁ ≫ adj.fibreUnit s =
    fibreMap adj.left adj.left_comp s ≫ fibreMap adj.right adj.right_comp s := by
  rw [← cancel_mono (fibre p s).ι, Category.assoc, fibreUnit, Subcomplex.lift_ι, ι₁_comp_assoc,
    adj.ι₁_unit]
  rfl

/-- The triangle identity on a fibre. -/
theorem exists_fibre_triangle (z : (fibre p s : SSet.{u}) _⦋0⦌) :
    ∃ τ : Δ[2] ⟶ (fibre p' s : SSet.{u}),
      SSet.stdSimplex.δ 2 ≫ τ =
        (lift (SSet.const z) (𝟙 _) ≫ adj.fibreUnit s) ≫ fibreMap adj.left adj.left_comp s ∧
      SSet.stdSimplex.δ 1 ≫ τ = SSet.const ((fibreMap adj.left adj.left_comp s).app _ z) := by
  have face : ∀ i : Fin 3, SSet.stdSimplex.δ i ≫ lift (SSet.const z.1) (𝟙 _) ≫ adj.triangle =
      lift (SSet.const z.1) (𝟙 _) ≫ R ◁ SSet.stdSimplex.δ i ≫ adj.triangle := fun i => by
    rw [lift_whiskerLeft_assoc, comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp]
  refine ⟨Subcomplex.lift (lift (SSet.const z.1) (𝟙 _) ≫ adj.triangle) (range_le_fibre _ _ _ (by
    rw [Category.assoc, adj.triangle_comp, lift_fst_assoc, const_comp]
    exact congrArg SSet.const ((vertex_mem_fibre_iff p s z.1).1 z.2))), ?_, ?_⟩
  all_goals rw [← cancel_mono (fibre p' s).ι, Category.assoc, Subcomplex.lift_ι, face]
  · rw [adj.triangle_two]
    rfl
  · rw [adj.triangle_one, lift_fst_assoc, const_comp, const_comp]
    rfl

/-- The left adjoint splits the unit on the homotopy categories of the fibres. -/
theorem isSplitMono_map_unit (hR : IsStableCategory (fibre p s : SSet.{u}))
    (hT : IsStableCategory (fibre p' s : SSet.{u})) (x : StableHomotopy hR) :
    IsSplitMono ((StableHomotopy.map hR hT (fibreMap adj.left adj.left_comp s)).map
      ((StableHomotopy.natTrans (hC := hR) (hD := hR) (adj.fibreUnit s) (adj.ι₀_fibreUnit s)
        rfl).app x)) := by
  have := hR.quasicategory
  have := hT.quasicategory
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (fibre p s : SSet.{u})) x
  obtain ⟨τ, h₂, h₁⟩ := adj.exists_fibre_triangle s z
  exact isSplitMono_homMk_of_triangle ((MapEdge.component (adj.fibreUnit s) (adj.ι₀_fibreUnit s) rfl
    z).map (fibreMap adj.left adj.left_comp s)) τ
    (h₂.trans ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (SSet.yonedaEquiv_comp _ _)))) h₁

/-- **The values of exact maps of families are limits of their cobar diagrams** if the values of the
right adjoint generate. -/
theorem isCobarLimit_of_generation (hR : ∀ s, IsStableCategory (fibre p s : SSet.{u}))
    (hT : ∀ s, IsStableCategory (fibre p' s : SSet.{u}))
    (hA : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hl : ∀ s, SSet.IsRightExact (fibreMap adj.left adj.left_comp s))
    (hr : ∀ s, SSet.IsRightExact (fibreMap adj.right adj.right_comp s))
    {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦr : ∀ s, SSet.IsRightExact (fibreMap Φ hΦ s))
    (hgen : ∀ s (Q : ObjectProperty (StableHomotopy (hR s))), Q.IsTriangulated →
      Q.IsStableUnderRetracts → (∀ (x : StableHomotopy (hR s)) (y : StableHomotopy (hT s))
        (e : (StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)).obj x ⟶ y),
        (∀ z, Function.Bijective fun f : z ⟶ x =>
          (StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)).map f ≫ e) →
            Q x) → ∀ x, Q x) :
    IsCobarLimit q adj.unit adj.ι₀_unit Φ := by
  intro F s h x hh hx
  have hF : p.app _ F = s := by
    rw [← hΦ, NatTrans.comp_app_apply, ← hx]
    exact (vertex_mem_fibre_iff q s x.1).1 x.2
  let F' : (fibre p s : SSet.{u}) _⦋0⦌ := ⟨F, (vertex_mem_fibre_iff p s F).2 hF⟩
  obtain rfl : x = (fibreMap Φ hΦ s).app _ F' := Subtype.ext hx
  obtain rfl : h = powerCone (adj.fibreUnit s) (adj.ι₀_fibreUnit s) F' ≫ fibreMap Φ hΦ s := by
    rw [← cancel_mono (fibre q s).ι, hh]
    ext d w
    exact congrArg (Φ.app d) (adj.fold_fibreUnit s (cap.app d (w.1.1, w.2)).1
      ((SSet.const F' : Words ⟶ _).app d (cap.app d (w.1.1, w.2)))).symm
  let L := StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)
  have := (hR s).quasicategory
  have := (hT s).quasicategory
  have := (hA s).quasicategory
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact (hR s) (hT s) (hl s)
  exact isFinalCone_powerCone_of_generation (adj.ι₀_fibreUnit s) (hR s) (hA s)
    (by rw [ι₁_fibreUnit]; exact isRightExact_comp (hl s) (hr s)) (hΦr s)
    (fun x => ∃ (y : StableHomotopy (hT s)) (e : L.obj x ⟶ y),
      ∀ z, Function.Bijective fun f : z ⟶ x => L.map f ≫ e)
    (fun x ⟨y, e, he⟩ n => by
      have h' := adj.isSplitMono_map_unit s (hR s) (hT s) (x⟦n⟧)
      refine @isSplitMono_of_universal _ _ _ _ L _ _ _ (bijective_shift_of_universal L he n) _ _ ?_
      exact h')
    (fun Q h₁ h₂ h₃ => hgen s Q h₁ h₂ fun x y e he => h₃ x ⟨y, e, he⟩) F'

/-- The values of exact maps of families are limits of their cobar diagrams if all objects are
generated by those with a universal arrow, to which they have maps that split after the left
adjoint. -/
theorem isCobarLimit_of_isSplitMono (hR : ∀ s, IsStableCategory (fibre p s : SSet.{u}))
    (hT : ∀ s, IsStableCategory (fibre p' s : SSet.{u}))
    (hA : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hl : ∀ s, SSet.IsRightExact (fibreMap adj.left adj.left_comp s))
    (hr : ∀ s, SSet.IsRightExact (fibreMap adj.right adj.right_comp s))
    {Φ : R ⟶ A} (hΦ : Φ ≫ q = p) (hΦr : ∀ s, SSet.IsRightExact (fibreMap Φ hΦ s))
    (hfin : ∀ s (y : StableHomotopy (hT s)), ∃ (x : StableHomotopy (hR s))
      (e : (StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)).obj x ⟶ y),
        ∀ z, Function.Bijective fun f : z ⟶ x =>
          (StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)).map f ≫ e)
    (hsplit : ∀ s (Q : ObjectProperty (StableHomotopy (hR s))), Q.IsTriangulated →
      Q.IsStableUnderRetracts → (∀ z, ∃ (x : StableHomotopy (hR s)) (η : z ⟶ x), Q x ∧ IsSplitMono
        ((StableHomotopy.map (hR s) (hT s) (fibreMap adj.left adj.left_comp s)).map η)) →
          ∀ z, Q z) :
    IsCobarLimit q adj.unit adj.ι₀_unit Φ :=
  adj.isCobarLimit_of_generation hR hT hA hl hr hΦ hΦr fun s Q h₁ h₂ h₃ =>
    hsplit s Q h₁ h₂ fun z => by
      obtain ⟨x, e, he⟩ := hfin s ((StableHomotopy.map (hR s) (hT s) _).obj z)
      obtain ⟨η, hη⟩ := (he z).2 (𝟙 _)
      exact ⟨x, η, h₃ x _ e he, ⟨⟨e, hη⟩⟩⟩

end FamilyAdjunction

end SatakeTheory

end
