/-
Sections on a disjoint union are the tensor products of sections on the summands.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ForgetPoints
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Section

/-!
# Sections on disjoint unions

The product of sections is the section which a tensor gives on a disjoint union, and it is the
only one.  Where evaluation at a curve and at its two restrictions is bijective, it identifies the
sections on the union with the tensor products of sections on the summands.

## Main results

* `FarTopology.ConformalBlocks.isSectionProduct_iff`: products are products, and unique.
* `FarTopology.ConformalBlocks.IsVacuaIdentification.labeledProduct_map`: the sections of a modular
  functor of vacua.
* `FarTopology.ConformalBlocks.bijective_sectionProduct`: bijectivity, from that of evaluation.
* `FarTopology.ConformalBlocks.exists_labeledProduct_equiv_of_bijective`: the equivalence.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

section General

variable {S T : MarkedSurface} {m n : ℕ}

variable (hN) in
/-- The value of a covariantly constant section at a curve, as a vacuum. -/
def vacuumValue (l : S.points → Weight N K) (c : PointedCurve S m) :
    flatSections hN l →ₗ[ℂ] vacua hN c l :=
  (sectionForm hN l c).codRestrict _ fun Φ => Φ.2.1 m c

/-- The value as a vacuum is the value of the family. -/
theorem coe_vacuumValue {l : S.points → Weight N K} (c : PointedCurve S m)
    (Φ : flatSections hN l) : (vacuumValue hN l c Φ).1 = Φ.1 m c :=
  rfl

variable {m₁ m₂ : ℕ} {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n}

/-- A split curve, its further points listed by the side, is made of its two restrictions and is
extended by the curve. -/
theorem IsSplit.exists_isUnion (hv : IsSplit c v) :
    ∃ c' : PointedCurve (S.union T) (m₁ + m₂), PointedCurve.IsUnion hv.left hv.right c' ∧
      IsExtension (finSumFinEquiv.symm.trans v).toEmbedding c' c := by
  have hpts : ∀ x, ∃ i : PointIndex (S.union T) (m₁ + m₂),
      c.point (i.map id (finSumFinEquiv.symm.trans v).toEmbedding) ∈
        connectedComponent (α := (S.union T).surface.carrier) x := fun x => by
    obtain ⟨i, hi⟩ := c.exists_point_mem x
    refine ⟨i.map id (finSumFinEquiv.symm.trans v).symm, ?_⟩
    rcases i with p | k
    · exact hi
    · show c.point (.inr ((finSumFinEquiv.symm.trans v) ((finSumFinEquiv.symm.trans v).symm k))) ∈ _
      rw [Equiv.apply_symm_apply]
      exact hi
  refine ⟨c.keepPoints _ hpts, ⟨(isPiece_inl S T).mdifferentiable c.complexStructure,
    (isPiece_inr S T).mdifferentiable c.complexStructure, fun k => ?_, fun k => ?_, fun i => ?_,
    fun i => ?_⟩, c.isExtension_keepPoints _ hpts⟩
  · show c.point (.inr (v (finSumFinEquiv.symm (Fin.castAdd m₂ k)))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact ((isPiece_inl S T).map_point hv.mem_range_inl_iff (.inr k)).symm
  · show c.point (.inr (v (finSumFinEquiv.symm (Fin.natAdd m₁ k)))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact ((isPiece_inr S T).map_point hv.mem_range_inr_iff (.inr k)).symm
  · refine .of_eq (funext fun x => ?_)
    have hi : (i.map (MarkedSurface.sumInl S T) (Fin.castAdd m₂)).map id
        (finSumFinEquiv.symm.trans v).toEmbedding =
        i.map (MarkedSurface.sumInl S T) (leftEmb v) := by
      rcases i with p | k
      · rfl
      · exact congrArg Sum.inr (congrArg v (finSumFinEquiv_symm_apply_castAdd k))
    show c.coord _ (Sum.inl x) = c.coord _ (Sum.inl x)
    rw [hi]
  · refine .of_eq (funext fun x => ?_)
    have hi : (i.map (MarkedSurface.sumInr S T) (Fin.natAdd m₁)).map id
        (finSumFinEquiv.symm.trans v).toEmbedding =
        i.map (MarkedSurface.sumInr S T) (rightEmb v) := by
      rcases i with p | k
      · rfl
      · exact congrArg Sum.inr (congrArg v (finSumFinEquiv_symm_apply_natAdd k))
    show c.coord _ (Sum.inr x) = c.coord _ (Sum.inr x)
    rw [hi]

variable {l : (S.union T).points → Weight N K} {l₁ : S.points → Weight N K}
  {l₂ : T.points → Weight N K} (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)

/-- **The product of sections is bijective** where the values at a split curve and at its two
restrictions determine and fill the sections. -/
theorem bijective_sectionProduct (hv : IsSplit c v) (h : Bijective (vacuumValue hN l c))
    (h₁ : Bijective (vacuumValue hN l₁ hv.left)) (h₂ : Bijective (vacuumValue hN l₂ hv.right)) :
    Bijective (sectionProduct (hN := hN) hl₁ hl₂) := by
  obtain ⟨E, hE⟩ := hv.exists_vacua_equiv (hN := hN) hl₁ hl₂
  have key : vacuumValue hN l c ∘ₗ sectionProduct hl₁ hl₂ =
      E.toLinearMap ∘ₗ TensorProduct.map (vacuumValue hN l₁ hv.left)
        (vacuumValue hN l₂ hv.right) := by
    refine TensorProduct.ext' fun Φ Ψ => Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, hE]
    simp only [coe_vacuumValue]
    rw [sectionProduct_apply hl₁ hl₂ hv, splitValue, LinearMap.comp_apply, TensorProduct.map_tmul,
      sectionForm_apply, sectionForm_apply]
  set e₁ := LinearEquiv.ofBijective (vacuumValue hN l₁ hv.left) h₁
  set e₂ := LinearEquiv.ofBijective (vacuumValue hN l₂ hv.right) h₂
  have hmap : Bijective (TensorProduct.map e₁.toLinearMap e₂.toLinearMap) :=
    (TensorProduct.congr e₁ e₂).bijective
  rw [show vacuumValue hN l₁ hv.left = e₁.toLinearMap from rfl,
    show vacuumValue hN l₂ hv.right = e₂.toLinearMap from rfl] at key
  refine (Bijective.of_comp_iff' h _).1 ?_
  rw [← LinearMap.coe_comp, key, LinearMap.coe_comp]
  exact E.bijective.comp hmap

end General

variable {X Y : MarkedSurface.Labeled (LevelLabel hN K)}

variable (X Y) in
/-- The product of sections on two labelled marked surfaces. -/
def labeledProduct : sectionSpace X ⊗[ℂ] sectionSpace Y →ₗ[ℂ] sectionSpace (X.sum Y) :=
  sectionProduct (l := labelWeight (X.sum Y)) (fun _ => rfl) fun _ => rfl

/-- **The product of two sections** is the only section that is their product. -/
theorem isSectionProduct_iff {Φ : sectionSpace X} {Φ' : sectionSpace Y}
    {Ψ : sectionSpace (X.sum Y)} :
    IsSectionProduct Φ Φ' Ψ ↔ labeledProduct X Y (Φ ⊗ₜ Φ') = Ψ := by
  have hp : IsSectionProduct Φ Φ' (labeledProduct X Y (Φ ⊗ₜ Φ')) := by
    intro m₁ m₂ c₁ c₂ c hc u₁ u₂ u a₁ a₂ a₃ a₄
    refine ((LinearMap.congr_fun (sectionProduct_apply_union (l := labelWeight (X.sum Y))
      (l₁ := labelWeight X) (l₂ := labelWeight Y) (fun _ => rfl) (fun _ => rfl) hc Φ Φ') _).trans
      (productForm_tprod _ _ _ _ _ _ _)).trans ?_
    congr 3
    · funext i
      rcases i with p | k
      · exact a₁ p
      · exact a₃ k
    · funext i
      rcases i with p | k
      · exact a₂ p
      · exact a₄ k
  refine ⟨fun h => Subtype.ext (funext fun n => funext fun c => ?_), fun h => h ▸ hp⟩
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit c
  obtain ⟨c', hc', hext⟩ := hv.exists_isUnion
  have heq : (labeledProduct X Y (Φ ⊗ₜ Φ')).1 (m₁ + m₂) c' = Ψ.1 (m₁ + m₂) c' := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    let u₁ : ∀ i, slModule hN (pointWeight hN (labelWeight X) i)
      | .inl p => u (.inl (MarkedSurface.sumInl _ _ p))
      | .inr k => u (.inr (Fin.castAdd m₂ k))
    let u₂ : ∀ i, slModule hN (pointWeight hN (labelWeight Y) i)
      | .inl p => u (.inl (MarkedSurface.sumInr _ _ p))
      | .inr k => u (.inr (Fin.natAdd m₁ k))
    exact (hp m₁ m₂ _ _ c' hc' u₁ u₂ u (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl).trans (h m₁ m₂ _ _ c' hc' u₁ u₂ u (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) fun _ => rfl).symm
  exact IsPropagation.eq_right hext ((labeledProduct X Y (Φ ⊗ₜ Φ')).2.1 n c) (Ψ.2.1 n c)
    ((labeledProduct X Y (Φ ⊗ₜ Φ')).2.2.1 _ _ _ c' c hext) (heq ▸ Ψ.2.2.1 _ _ _ c' c hext)

/-- **The sections of a modular functor of vacua on a disjoint union** are products. -/
theorem IsVacuaIdentification.labeledProduct_map {V : BordismB.ModularFunctor (LevelLabel hN K)}
    {e : SectionIdentification V} (he : IsVacuaIdentification V e) (x : V.obj (X.sum Y)) :
    labeledProduct X Y (TensorProduct.map (e X).toLinearMap (e Y).toLinearMap (V.unionIso X Y x)) =
      e (X.sum Y) x := by
  obtain ⟨t, rfl⟩ := (V.unionIso X Y).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction t with
  | zero => simp
  | tmul x y => exact isSectionProduct_iff.1 (he.2.1 X Y x y)
  | add s t hs ht => simp only [map_add, hs, ht]

/-- **Sections on a disjoint union are tensor products of sections**, where evaluation at the
pointed curves is bijective and the summands have pointed curves. -/
theorem exists_labeledProduct_equiv_of_bijective
    (hev : ∀ (Z : MarkedSurface) (l : Z.points → Weight N K) (m : ℕ) (c : PointedCurve Z m),
      Bijective (vacuumValue hN l c)) {m₁ m₂ : ℕ} (c₁ : PointedCurve X.toMarkedSurface m₁)
    (c₂ : PointedCurve Y.toMarkedSurface m₂) :
    ∃ E : sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y,
      ∀ Ψ, labeledProduct X Y (E Ψ) = Ψ := by
  obtain ⟨c, hc⟩ := PointedCurve.exists_isUnion c₁ c₂
  have hb : Bijective (labeledProduct X Y) :=
    bijective_sectionProduct _ _ hc.isSplit (hev _ _ _ _) (hev _ _ _ _) (hev _ _ _ _)
  exact ⟨(LinearEquiv.ofBijective _ hb).symm, (LinearEquiv.ofBijective _ hb).apply_symm_apply⟩

end FarTopology.ConformalBlocks

end
