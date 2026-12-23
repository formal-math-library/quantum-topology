/-
Pointed curves on a disjoint union, split into curves on the two summands.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.ProductForm
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Restrict

/-!
# Splitting pointed curves on disjoint unions

Every pointed curve on a disjoint union splits into its restrictions to the two summands, an
extension of curves into extensions of the restrictions, and the products of vacua of the two
restrictions are vacua of the curve.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsSplit`: numberings of the further points by the two sides.
* `FarTopology.ConformalBlocks.exists_isSplit`: every curve splits.
* `FarTopology.ConformalBlocks.IsSplit.exists_isExtension`: extensions split.
* `FarTopology.ConformalBlocks.IsSplit.exists_vacua_equiv`: products of vacua are vacua.
-/

open Set Filter Function Topology BordismB CFT LieAlgebra
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A map into a part is holomorphic when it is so as a map into the surface. -/
theorem IsPiece.mdifferentiable_of_comp {A W : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points} (h : IsPiece ι e)
    (C : ComplexStructure W.surface) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {g : X → A.surface.carrier}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M' := C.Curve) (ι ∘ g)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M' := (h.restrictStructure C).Curve) g := by
  intro x
  have : Nonempty (h.restrictStructure C).Curve := ⟨g x⟩
  have : Nonempty A.surface.carrier := ⟨g x⟩
  have hd := (StableMappingClass.Moduli.mdifferentiableOn_invFun (h.mdifferentiable C)
    h.isOpenEmbedding (ι (g x)) (mem_range_self _)).mdifferentiableAt
      (h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))
  exact (MDifferentiableAt.comp (M' := C.Curve) (M'' := (h.restrictStructure C).Curve)
    (g := invFun ι) (f := ι ∘ g) x hd
    (hg x)).congr_of_eventuallyEq
    (.of_forall fun y =>
    (leftInverse_invFun h.isOpenEmbedding.injective (g y)).symm)

variable {S T : MarkedSurface} {m₁ m₂ n : ℕ}

/-- The numbering `v` lists first the further points of the curve in the first summand and then
those in the second. -/
def IsSplit (c : PointedCurve (S.union T) n) (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n) : Prop :=
  (∀ k, c.point (.inr (v (.inl k))) ∈ range Sum.inl) ∧
    ∀ k, c.point (.inr (v (.inr k))) ∈ range Sum.inr

/-- Every pointed curve on a disjoint union splits. -/
theorem exists_isSplit (c : PointedCurve (S.union T) n) :
    ∃ (m₁ m₂ : ℕ) (v : Fin m₁ ⊕ Fin m₂ ≃ Fin n), IsSplit c v := by
  classical
  let p : Fin n → Prop := fun i => c.point (.inr i) ∈ range Sum.inl
  refine ⟨_, _, ((Fintype.equivFin {i // p i}).symm.sumCongr
    (Fintype.equivFin {i // ¬p i}).symm).trans (Equiv.sumCompl p),
    fun k => ((Fintype.equivFin {i // p i}).symm k).2, fun k => ?_⟩
  exact compl_range_inl.subset ((Fintype.equivFin {i // ¬p i}).symm k).2

/-- A curve made of two is split by the numbering which puts the first summand first. -/
theorem PointedCurve.IsUnion.isSplit {c₁ : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c) :
    IsSplit c finSumFinEquiv :=
  ⟨fun k => ⟨_, (h.2.2.1 k).symm⟩, fun k => ⟨_, (h.2.2.2.1 k).symm⟩⟩

variable {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n}

/-- The points in the first summand are those with numbers on the left. -/
theorem IsSplit.mem_range_inl_iff (hv : IsSplit c v) (i : Fin n) :
    c.point (.inr i) ∈ range Sum.inl ↔ i ∈ range (leftEmb v) := by
  refine ⟨fun hi => ?_, ?_⟩
  · obtain ⟨k | k, rfl⟩ := v.surjective i
    · exact ⟨k, rfl⟩
    · exact absurd hi (disjoint_right.1 isCompl_range_inl_range_inr.disjoint (hv.2 k))
  · rintro ⟨k, rfl⟩
    exact hv.1 k

/-- The points in the second summand are those with numbers on the right. -/
theorem IsSplit.mem_range_inr_iff (hv : IsSplit c v) (i : Fin n) :
    c.point (.inr i) ∈ range Sum.inr ↔ i ∈ range (rightEmb v) := by
  refine ⟨fun hi => ?_, ?_⟩
  · obtain ⟨k | k, rfl⟩ := v.surjective i
    · exact absurd hi (disjoint_left.1 isCompl_range_inl_range_inr.disjoint (hv.1 k))
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact hv.2 k

/-- The restriction of a split curve to the first summand. -/
def IsSplit.left (hv : IsSplit c v) : PointedCurve S m₁ :=
  (isPiece_inl S T).restrictCurve c (leftEmb v) hv.mem_range_inl_iff

/-- The restriction of a split curve to the second summand. -/
def IsSplit.right (hv : IsSplit c v) : PointedCurve T m₂ :=
  (isPiece_inr S T).restrictCurve c (rightEmb v) hv.mem_range_inr_iff

/-- Extensions of curves restrict to extensions on a part. -/
theorem IsPiece.isExtension_restrictCurve {A W : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points} (h : IsPiece ι e)
    {n n' k k' : ℕ} {c : PointedCurve W n} {c' : PointedCurve W n'} {i : Fin k ↪ Fin n}
    {i' : Fin k' ↪ Fin n'} {j : Fin n ↪ Fin n'} {j₁ : Fin k ↪ Fin k'}
    (hi : ∀ l, c.point (.inr l) ∈ range ι ↔ l ∈ range i)
    (hi' : ∀ l, c'.point (.inr l) ∈ range ι ↔ l ∈ range i')
    (hj : ∀ l, i' (j₁ l) = j (i l)) (hc : IsExtension j c c') :
    IsExtension j₁ (h.restrictCurve c i hi) (h.restrictCurve c' i' hi') := by
  refine ⟨h.mdifferentiable_of_comp c'.complexStructure
    (hc.1.comp (h.mdifferentiable c.complexStructure)), fun l => ?_⟩
  have hl : (l.map id j₁).map e i' = (l.map e i).map id j := by
    rcases l with a | l
    · rfl
    · exact congrArg Sum.inr (hj l)
  refine ⟨h.isOpenEmbedding.injective ?_, ?_⟩
  · rw [h.map_point hi', h.map_point hi, hl]
    exact (hc.2 (l.map e i)).1
  · have hco := (hc.2 (l.map e i)).2
    rw [← h.map_point hi l, ← hl] at hco
    exact hco.comp_tendsto (h.isOpenEmbedding.continuous.tendsto _)

/-- **An extension of split curves splits** into extensions of the restrictions. -/
theorem IsSplit.exists_isExtension {n' m₁' m₂' : ℕ} {c' : PointedCurve (S.union T) n'}
    {v' : Fin m₁' ⊕ Fin m₂' ≃ Fin n'} (hv : IsSplit c v) (hv' : IsSplit c' v')
    {j : Fin n ↪ Fin n'} (hc : IsExtension j c c') :
    ∃ (j₁ : Fin m₁ ↪ Fin m₁') (j₂ : Fin m₂ ↪ Fin m₂'),
      (∀ k, v' (.inl (j₁ k)) = j (v (.inl k))) ∧ (∀ k, v' (.inr (j₂ k)) = j (v (.inr k))) ∧
        IsExtension j₁ hv.left hv'.left ∧ IsExtension j₂ hv.right hv'.right := by
  have hpt : ∀ l, c'.point (.inr (j l)) = c.point (.inr l) := fun l => (hc.2 (.inr l)).1
  choose f₁ hf₁ using fun k => (hv'.mem_range_inl_iff _).1
    ((hpt (v (.inl k))).symm ▸ hv.1 k)
  choose f₂ hf₂ using fun k => (hv'.mem_range_inr_iff _).1
    ((hpt (v (.inr k))).symm ▸ hv.2 k)
  have hi₁ : Injective f₁ := fun a b hab => Sum.inl_injective (v.injective (j.injective
    ((hf₁ a).symm.trans ((congrArg (leftEmb v') hab).trans (hf₁ b)))))
  have hi₂ : Injective f₂ := fun a b hab => Sum.inr_injective (v.injective (j.injective
    ((hf₂ a).symm.trans ((congrArg (rightEmb v') hab).trans (hf₂ b)))))
  exact ⟨⟨f₁, hi₁⟩, ⟨f₂, hi₂⟩, hf₁, hf₂,
    (isPiece_inl S T).isExtension_restrictCurve _ _ hf₁ hc,
    (isPiece_inr S T).isExtension_restrictCurve _ _ hf₂ hc⟩

/-- A part of a curve made of two is an extension of the curve it was made of, with no further
point added. -/
theorem IsPiece.isExtension_refl_restrictCurve {A W : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points} (h : IsPiece ι e)
    {n k : ℕ} {c : PointedCurve W n} {c₁ : PointedCurve A k} {i : Fin k ↪ Fin n}
    (hi : ∀ l, c.point (.inr l) ∈ range ι ↔ l ∈ range i)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₁.complexStructure.Curve)
      (M' := c.complexStructure.Curve) ι)
    (hp : ∀ l, c.point (.inr (i l)) = ι (c₁.point (.inr l)))
    (hco : ∀ l, c.coord (l.map e i) ∘ ι =ᶠ[𝓝 (c₁.point l)] c₁.coord l) :
    IsExtension (Embedding.refl (Fin k)) c₁ (h.restrictCurve c i hi) := by
  refine ⟨h.mdifferentiable_of_comp c.complexStructure hd, fun l => ?_⟩
  have hl : l.map id (Embedding.refl (Fin k)) = l := by cases l <;> rfl
  rw [hl]
  refine ⟨h.isOpenEmbedding.injective ?_, hco l⟩
  rw [h.map_point hi]
  rcases l with a | l
  · exact (c.point_inl (e a)).trans ((h.coe_point a).trans (congrArg ι (c₁.point_inl a).symm))
  · exact hp l

/-- A curve made of two restricts to extensions of the two. -/
theorem PointedCurve.IsUnion.isExtension {c₁ : PointedCurve S m₁} {c₂ : PointedCurve T m₂}
    {c : PointedCurve (S.union T) (m₁ + m₂)} (h : PointedCurve.IsUnion c₁ c₂ c) :
    IsExtension (Embedding.refl (Fin m₁)) c₁ h.isSplit.left ∧
      IsExtension (Embedding.refl (Fin m₂)) c₂ h.isSplit.right :=
  ⟨(isPiece_inl S T).isExtension_refl_restrictCurve _ h.1 h.2.2.1 h.2.2.2.2.1,
    (isPiece_inr S T).isExtension_refl_restrictCurve _ h.2.1 h.2.2.2.1 h.2.2.2.2.2⟩

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The identification of modules of equal weights is the identity up to the equation. -/
theorem heq_moduleCast {w w' : Weight N K} (h : w = w') (x : slModule hN w) :
    HEq x (moduleCast hN h x) := by
  subst h
  rfl

variable {l : (S.union T).points → Weight N K}
  {l₁ : S.points → Weight N K} {l₂ : T.points → Weight N K}
  (hl₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (hl₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)

/-- **Products of vacua of the two restrictions are the vacua of a split curve.** -/
theorem IsSplit.exists_vacua_equiv (hv : IsSplit c v) :
    ∃ E : vacua hN hv.left l₁ ⊗[ℂ] vacua hN hv.right l₂ ≃ₗ[ℂ] vacua hN c l,
      ∀ φ ψ, (E (φ ⊗ₜ ψ)).1 = productForm hN hl₁ hl₂ v (φ.1 ⊗ₜ ψ.1) := by
  unfold vacua
  let := Classical.decEq (PointIndex S m₁)
  let := Classical.decEq (PointIndex T m₂)
  let := Classical.decEq (PointIndex (S.union T) n)
  let g₁ : hv.left.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inl y
  let g₂ : hv.right.complexStructure.Curve → c.complexStructure.Curve := fun y => Sum.inr y
  have hpt₁ : ∀ i, g₁ (hv.left.insertion.point i) =
      c.insertion.point (splitIndex S T v (.inl i)) := fun i => by
    rw [splitIndex_inl]
    exact (isPiece_inl S T).map_point hv.mem_range_inl_iff i
  have hpt₂ : ∀ i, g₂ (hv.right.insertion.point i) =
      c.insertion.point (splitIndex S T v (.inr i)) := fun i => by
    rw [splitIndex_inr]
    exact (isPiece_inr S T).map_point hv.mem_range_inr_iff i
  obtain ⟨E, hE⟩ := exists_dualAnnihilator_equiv_union hN c.insertion hv.left.insertion
    hv.right.insertion (splitIndex S T v) (g₁ := g₁) (g₂ := g₂)
    ((isPiece_inl S T).mdifferentiable c.complexStructure)
    ((isPiece_inr S T).mdifferentiable c.complexStructure)
    Sum.inl_injective Sum.inr_injective isCompl_range_inl_range_inr hpt₁ hpt₂
    (fun i => by rw [splitIndex_inl]; exact .of_eq rfl)
    (fun i => by rw [splitIndex_inr]; exact .of_eq rfl)
    (pointWeight hN l) (pointWeight hN l₁) (pointWeight hN l₂)
    (funext fun i => (pointWeight_splitIndex_inl hl₁ v i).symm)
    (funext fun i => (pointWeight_splitIndex_inr hl₂ v i).symm)
  refine ⟨E, fun φ ψ => PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)⟩
  exact (hE φ ψ _ _ w (fun i => heq_moduleCast _ _) fun i => heq_moduleCast _ _).trans
    (productForm_tprod hN hl₁ hl₂ v φ.1 ψ.1 w).symm

end FarTopology.ConformalBlocks

end
