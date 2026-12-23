/-
The coCartesian 1-cells of families of locally presentable linear categories over inert maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.CoCartesianCells
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.PrTensor.Proofs.PrOp2.SymmetricMonoidal

/-!
# CoCartesian 1-cells over inert maps

A 1-cell of families of locally presentable linear categories whose edge is coCartesian is an
equivalence at every member that is the image of one index only.

## Main definitions and results

* `PrTensor.PrOp2.nerveProj`: the projection of the Duskin nerve of the bicategory of families to
  the nerve of the category of pointed finite sets.
* `ComparisonTheorems.TCPresentation.exists_inverse_of_isCoCartesianEdge`: 1-cells from one object whose
  edges are coCartesian over the same arrow differ by an equivalence.
* `PrTensor.PrOp2.exists_isEquivalence_of_isCoCartesianEdge`: the equivalence at a member.
-/

open ComparisonTheorems.TCPresentation CategoryTheory CategoryTheory.Limits InfinityCat Bicategory
open Opposite Simplicial Published2.DuskinNerve

universe u v w w'

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {x y z : B} {e : x ⟶ y} {e' : x ⟶ z}

/-- 1-cells from one object whose edges are coCartesian over the same arrow differ by an
equivalence. -/
theorem exists_inverse_of_isCoCartesianEdge (he : IsCoCartesianEdge p (cellEdge e))
    (he' : IsCoCartesianEdge p (cellEdge e')) {h : y ⟶ z} (κ : e ≫ h ≅ e') {s : (nerve D) _⦋0⦌}
    (hs : p.app _ (cellEdge h) = (nerve D).σ 0 s) :
    ∃ g : z ⟶ y, Nonempty (h ≫ g ≅ 𝟙 y) ∧ Nonempty (g ≫ h ≅ 𝟙 z) := by
  have hp : p.app _ (cellEdge e') = p.app _ (cellEdge e) := app_cellEdge_eq κ hs
  obtain ⟨σ, h₂, h₁, hσ⟩ := he'.exists_two_simplex (cellEdge e)
    ((δ_one_cellEdge e).trans (δ_one_cellEdge e').symm)
    ((nerve D).σ 1 (p.app _ (cellEdge e'))) (SSet.δ_comp_σ_succ_apply 1 _)
    ((SSet.δ_comp_σ_self_apply 1 _).trans hp)
  obtain ⟨g, hg⟩ := exists_cellEdge_eq (E := (duskinNerve B).δ 0 σ) (x := z) (y := y)
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₂).trans (δ_zero_cellEdge e')))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₁).trans (δ_zero_cellEdge e)))
  obtain ⟨θ, -⟩ := exists_cellTriangle_eq h₂ hg.symm h₁
  have hs' : p.app _ (cellEdge g) = (nerve D).σ 0 ((nerve D).δ 0 (p.app _ (cellEdge e'))) :=
    (congrArg (p.app _) hg).trans ((SSet.δ_naturality_apply p 0 σ).trans
      ((congrArg ((nerve D).δ 0) hσ).trans (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0)
        le_rfl _)))
  have key {a b : B} {f : a ⟶ b} {g : b ⟶ a} {s t : (nerve D) _⦋0⦌}
      (hf : p.app _ (cellEdge f) = (nerve D).σ 0 s) (hg : p.app _ (cellEdge g) = (nerve D).σ 0 t) :
      p.app _ (cellEdge (f ≫ g)) = p.app _ (cellEdge (𝟙 a)) := by
    have : s = p.app _ (cellVertex a) := (SSet.δ_comp_σ_succ_apply 0 s).symm.trans
      ((congrArg ((nerve D).δ 1) hf).symm.trans ((SSet.δ_naturality_apply p 1 _).symm.trans
        (congrArg (p.app _) (δ_one_cellEdge f))))
    rw [app_cellEdge_eq (Iso.refl (f ≫ g)) hg, hf, this, cellEdge_one, SSet.σ_naturality_apply]
  refine ⟨g, ?_, ?_⟩
  · exact ⟨(exists_whiskerLeftIso_eq he (key hs hs')
      ((α_ e h g).symm ≪≫ whiskerRightIso κ g ≪≫ θ ≪≫ (ρ_ e).symm)).choose⟩
  · exact ⟨(exists_whiskerLeftIso_eq he' (key hs' hs)
      ((α_ e' g h).symm ≪≫ whiskerRightIso θ h ≪≫ κ ≪≫ (ρ_ e').symm)).choose⟩

end ComparisonTheorems.TCPresentation

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] {X Y : PrOp2.{w} k} {C D : Pr.{w, w, w + 1} k}

/-- The functors of 1-cells between one-member families that are inverse to each other on one side
are so. -/
theorem Hom.nonempty_toFunctor_comp_iso {f : one C ⟶ one D} {g : one D ⟶ one C} (e : f ≫ g ≅ 𝟙 _) :
    Nonempty (toFunctor f ⋙ toFunctor g ≅ 𝟭 C) := by
  let P (C : Pr.{w, w, w + 1} k) : C ⥤ (one C).total :=
    Functor.pi' fun _ : Fin 1 => 𝟭 (C : Type (w + 1))
  let E (C : Pr.{w, w, w + 1} k) : (one C).total ⥤ C :=
    Pi.eval (fun _ : Fin 1 => (C : Type (w + 1))) 0
  have h : E D ⋙ P D = 𝟭 (one D).total := Functor.pi_ext _ _ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  let e₀ : f.functor ⋙ g.functor ≅ 𝟭 _ :=
    ⟨e.hom.natTrans, e.inv.natTrans, congrArg Hom₂.natTrans e.hom_inv_id,
      congrArg Hom₂.natTrans e.inv_hom_id⟩
  exact ⟨Functor.isoWhiskerLeft (P C) (Functor.isoWhiskerLeft f.functor
    (Functor.isoWhiskerRight (eqToIso h) (g.functor ⋙ E C)) ≪≫
      Functor.isoWhiskerRight e₀ (E C))⟩

variable (k) in
/-- The projection of the Duskin nerve of the bicategory of families to the nerve of the category of
pointed finite sets. -/
def nerveProj : duskinNerve (PrOp2.{w} k) ⟶ NFin.{w + 2} :=
  firstRow _ ≫ (rowsProj (proj.{w} k)).app (op fun _ => ⦋0⦌)

/-- The arrow below the edge of a 1-cell. -/
theorem nerveProj_app_cellEdge (f : X ⟶ Y) :
    (nerveProj.{w} k).app _ (cellEdge f) = ComposableArrows.mk₁ f.index :=
  (congrArg (((rowsProj (proj.{w} k)).app (op fun _ => ⦋0⦌)).app _) (firstRow_cellEdge f)).trans
    (rowsProj_app_cellEdge _ _ _)

/-- The edge of a 1-cell is coCartesian if that of the constant chain is. -/
theorem isCoCartesianEdge_nerveProj_iff {f : X ⟶ Y} :
    IsCoCartesianEdge (nerveProj.{w} k) (cellEdge f) ↔
      IsCoCartesianEdge ((rowsProj (proj.{w} k)).app (op fun _ => ⦋0⦌) :
        duskinNerve (Chains _ ⦋0⦌) ⟶ NFin) (cellEdge (Chains.const ⦋0⦌ f)) :=
  (isCoCartesianEdge_comp_iff_of_rlp (MorphismProperty.rlp_of_isIso _ _) _ _).trans
    (iff_of_eq (congrArg _ (firstRow_cellEdge f)))

/-- A 1-cell of families whose edge is coCartesian is an equivalence at a member that is the image
of one index only. -/
theorem exists_isEquivalence_of_isCoCartesianEdge {f : X ⟶ Y}
    (hf : IsCoCartesianEdge (nerveProj.{w} k) (cellEdge f)) {i : Fin X.size} {j : Fin Y.size}
    (h : ∀ i', f.index i' = some j ↔ i' = i) :
    ∃ E : X.cat i ⥤ Y.cat j, E.IsEquivalence ∧ IsCocontinuousLinear k E ∧
      f.functor ⋙ Pi.eval (fun j => (Y.cat j : Type (w + 1))) j =
        Pi.eval (fun i => (X.cat i : Type (w + 1))) i ⋙ E := by
  have hu {X Y : PrOp2.{w} k} {e : X ⟶ Y} (he : IsUniversalHom e) :
      IsCoCartesianEdge (nerveProj.{w} k) (cellEdge e) :=
    isCoCartesianEdge_nerveProj_iff.2 (he.isCoCartesianEdge (op fun _ => ⦋0⦌))
  obtain ⟨g, ⟨hg, hfg⟩, -⟩ := Hom.existsUnique_proj_comp_eq i (f ≫ Hom.proj Y j) fun i' => by
    change (f.index i').bind (fun j' => if j' = j then some (0 : Fin 1) else none) = _
    cases hi : f.index i' with
    | none => exact (if_neg fun e => Option.some_ne_none _ (((h i').2 e).symm.trans hi)).symm
    | some j' =>
      by_cases e : j' = j
      · rw [if_pos ((h i').1 (hi.trans (congrArg some e)))]
        exact if_pos e
      · rw [if_neg fun e' => e (Option.some_injective _ (hi.symm.trans ((h i').2 e')))]
        exact if_neg e
  have hfp : IsCoCartesianEdge (nerveProj.{w} k) (cellEdge (f ≫ Hom.proj Y j)) := by
    obtain ⟨k₂, k₀, k₁⟩ := δ_cellTriangle (Iso.refl (f ≫ Hom.proj Y j))
    exact k₁ ▸ IsCoCartesianEdge.comp_triangle (innerFibration_of_quasicategory_nerve _) _
      (k₂.symm ▸ hf) (k₀.symm ▸ hu (isUniversalHom_proj Y j))
  have hgi : g.index = 𝟙 _ := funext fun i' => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i' 0
    exact hg
  have hgs := (nerveProj_app_cellEdge g).trans ((congrArg _ hgi).trans (nerve.σ₀_mk₀_eq _).symm)
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isCoCartesianEdge (hu (isUniversalHom_proj X i)) hfp
    (eqToIso hfg) hgs
  obtain ⟨η'⟩ := Hom.nonempty_toFunctor_comp_iso η
  obtain ⟨ε'⟩ := Hom.nonempty_toFunctor_comp_iso ε
  refine ⟨Hom.toFunctor g, (CategoryTheory.Equivalence.mk _ _ η'.symm ε').isEquivalence_functor,
    Hom.isCocontinuousLinear_toFunctor g hg, ?_⟩
  exact congrArg (fun e : X ⟶ one (Y.cat j) => Hom.multi e) hfg.symm

end PrTensor.PrOp2
