/-
The exchange of two summands and the integers of morphisms for vacua modular functors.
-/
import Canon.TopologicalTheories.ConformalBlocks.VacuaModularFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.AssocImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Injective

/-!
# Exchanged summands and integers in the vacua

In a vacua modular functor the exchange of the two surfaces of a disjoint union exchanges the
factors, with scalar one, as it carries the one Lagrangian subgroup to the other.  Two morphisms
of one isotopy class differ by the anomaly `exp (-π i c s / 4)` of their integers.

## Main results

* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.hasSymmetricUnion`: the exchange.
* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.map_eq_smul_map_of_isotopyClass_eq`: the
  anomaly of the integers.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT AlgebraicTopology
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- Equal vectors identified with a third module are equal there. -/
theorem moduleCast_eq_of_heq {w₁ w₂ w : Weight N K} (e₁ : w₁ = w) (e₂ : w₂ = w)
    {x : slModule hN w₁} {y : slModule hN w₂} (h : HEq x y) :
    moduleCast hN e₁ x = moduleCast hN e₂ y :=
  eq_of_heq ((heq_moduleCast e₁ x).symm.trans (h.trans (heq_moduleCast e₂ y)))

section Swap

variable {S T : MarkedSurface} {n : ℕ}
  {φ : Morphism.MarkedDiffeo (S.union T) (T.union S)}
  (h₁ : ∀ x, φ.1 (Sum.inl x) = Sum.inr x) (h₂ : ∀ y, φ.1 (Sum.inr y) = Sum.inl y)

include h₁ h₂ in
/-- **The exchange of the summands carries the one Lagrangian subgroup to the other.** -/
theorem push_lagrangian_of_exchange :
    Morphism.push (Quot.mk _ φ) (S.union T).lagrangian = (T.union S).lagrangian := by
  have hc : ∀ {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
      (f : C(A, B)) (g : C(B, C)) (a : singularCohomologyB ℤ C ℤ 1),
      singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 g a) =
        singularCohomologyB.map ℤ ℤ 1 (g.comp f) a := fun f g a => by
    rw [singularCohomologyB.map_comp]; rfl
  let F : C((S.union T).surface.carrier, (T.union S).surface.carrier) := ⟨φ.1, φ.1.continuous⟩
  let i₁ : C(S.surface.carrier, (S.union T).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  let i₂ : C(T.surface.carrier, (S.union T).surface.carrier) := ⟨Sum.inr, continuous_inr⟩
  let j₁ : C(S.surface.carrier, (T.union S).surface.carrier) := ⟨Sum.inr, continuous_inr⟩
  let j₂ : C(T.surface.carrier, (T.union S).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  have e₁ : F.comp i₁ = j₁ := ContinuousMap.ext h₁
  have e₂ : F.comp i₂ = j₂ := ContinuousMap.ext h₂
  ext a
  change _ ∈ S.lagrangian ∧ _ ∈ T.lagrangian ↔ _ ∈ T.lagrangian ∧ _ ∈ S.lagrangian
  refine Iff.trans (and_congr ?_ ?_) and_comm
  · exact iff_of_eq (congrArg (· ∈ S.lagrangian) ((hc i₁ F a).trans
      (congrArg (fun G => singularCohomologyB.map ℤ ℤ 1 G a) e₁)))
  · exact iff_of_eq (congrArg (· ∈ T.lagrangian) ((hc i₂ F a).trans
      (congrArg (fun G => singularCohomologyB.map ℤ ℤ 1 G a) e₂)))

variable {c : PointedCurve (S.union T) n} {c' : PointedCurve (T.union S) n}
  (h : PointedCurve.IsImage φ c c') {k₁ k₂ : ℕ} {v : Fin k₁ ⊕ Fin k₂ ≃ Fin n}

include h₁ h₂ h in
/-- The preimage of a split curve under the exchange splits, the sides exchanged. -/
theorem IsSplit.exchange (hv : IsSplit c' v) : IsSplit c ((Equiv.sumComm _ _).trans v) := by
  constructor <;> intro k
  · exact h.symm.point_mem_range (A := S) (ι := Sum.inr) (ι' := Sum.inl)
      (fun x => φ.1.toEquiv.symm_apply_eq.2 (h₁ x).symm) (hv.2 k)
  · exact h.symm.point_mem_range (A := T) (ι := Sum.inl) (ι' := Sum.inr)
      (fun y => φ.1.toEquiv.symm_apply_eq.2 (h₂ y).symm) (hv.1 k)

variable {l : (S.union T).points → Weight N K} {l' : (T.union S).points → Weight N K}
  {l₁ : S.points → Weight N K} {l₂ : T.points → Weight N K}
  (ha₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (ha₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
  (hb₂ : ∀ p, l' (MarkedSurface.sumInl T S p) = l₂ p)
  (hb₁ : ∀ p, l' (MarkedSurface.sumInr T S p) = l₁ p)
  (hl : ∀ p : (S.union T).points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)

include h₁ h₂ in
/-- **The products of forms correspond** under the exchange. -/
theorem isPushforward_productForm_exchange (a : Module.Dual ℂ (StateSpace hN l₁ k₂))
    (b : Module.Dual ℂ (StateSpace hN l₂ k₁)) :
    IsPushforward hN φ l l' hl (productForm hN ha₁ ha₂ ((Equiv.sumComm _ _).trans v) (a ⊗ₜ b))
      (productForm hN hb₂ hb₁ v (b ⊗ₜ a)) := by
  intro w w' hw₁ hw₂
  rw [productForm_tprod, productForm_tprod, mul_comm]
  have hq : ∀ (q q' : (T.union S).points) (e : q = q'), HEq (w' (.inl q)) (w' (.inl q')) := by
    rintro q _ rfl
    exact HEq.rfl
  refine congrArg₂ (· * ·) (congrArg a (congrArg _ (funext fun i => ?_)))
    (congrArg b (congrArg _ (funext fun i => ?_)))
  · rcases i with p | k
    · refine moduleCast_eq_of_heq _ _ ?_
      refine (hq _ ⟨φ.1 (MarkedSurface.sumInl S T p),
        (φ.2.apply_mem_points_iff _).2 (MarkedSurface.sumInl S T p).2⟩
          (Subtype.ext (h₁ p).symm)).trans ?_
      exact (heq_moduleCast (hN := hN) (hl (MarkedSurface.sumInl S T p)) _).trans
        (heq_of_eq (hw₁ (MarkedSurface.sumInl S T p)))
    · exact congrArg _ (hw₂ _)
  · rcases i with p | k
    · refine moduleCast_eq_of_heq _ _ ?_
      refine (hq _ ⟨φ.1 (MarkedSurface.sumInr S T p),
        (φ.2.apply_mem_points_iff _).2 (MarkedSurface.sumInr S T p).2⟩
          (Subtype.ext (h₂ p).symm)).trans ?_
      exact (heq_moduleCast (hN := hN) (hl (MarkedSurface.sumInr S T p)) _).trans
        (heq_of_eq (hw₁ (MarkedSurface.sumInr S T p)))
    · exact congrArg _ (hw₂ _)

include h₁ h₂ h in
/-- **Products of sections correspond** under the exchange. -/
theorem isPushforward_sectionProduct_exchange (Φ : flatSections hN l₁) (Ψ : flatSections hN l₂) :
    IsPushforward hN φ l l' hl ((sectionProduct ha₁ ha₂ (Φ ⊗ₜ Ψ)).1 n c)
      ((sectionProduct hb₂ hb₁ (Ψ ⊗ₜ Φ)).1 n c') := by
  obtain ⟨k₁, k₂, v, hv'⟩ := exists_isSplit c'
  have hv := IsSplit.exchange h₁ h₂ h hv'
  rw [sectionProduct_apply _ _ hv, sectionProduct_apply _ _ hv']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  have e₁ : sectionForm hN l₁ hv.left Φ = sectionForm hN l₁ hv'.right Φ :=
    sectionForm_restrictCurve_eq (isPiece_inl S T) (isPiece_inr T S) h₁ h
      hv.mem_range_inl_iff hv'.mem_range_inr_iff Φ
  have e₂ : sectionForm hN l₂ hv.right Ψ = sectionForm hN l₂ hv'.left Ψ :=
    sectionForm_restrictCurve_eq (isPiece_inr S T) (isPiece_inl T S) h₂ h
      hv.mem_range_inr_iff hv'.mem_range_inl_iff Ψ
  rw [e₁, e₂]
  exact isPushforward_productForm_exchange h₁ h₂ ha₁ ha₂ hb₂ hb₁ hl _ _

end Swap

variable {X Y : Labeled (LevelLabel hN K)}

/-- **The exchange carries a product of sections to the exchanged product.** -/
theorem labeledProduct_exchange {f : X.sum Y ⟶ Y.sum X}
    {φ : Morphism.MarkedDiffeo (X.sum Y).toMarkedSurface (Y.sum X).toMarkedSurface}
    (hf : f.toMorphism = ⟨Quot.mk _ φ, 0⟩) (h₁ : ∀ x, φ.1 (Sum.inl x) = Sum.inr x)
    (h₂ : ∀ y, φ.1 (Sum.inr y) = Sum.inl y) (t : sectionSpace X ⊗[ℂ] sectionSpace Y)
    {Ξ : sectionSpace (Y.sum X)} (h : IsSectionImage f (labeledProduct X Y t) Ξ) :
    Ξ = labeledProduct Y X (TensorProduct.comm ℂ (sectionSpace X) (sectionSpace Y) t) := by
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  have himg : PointedCurve.IsImage φ (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' :=
    (c'.isImage_image ⟨φ.1.symm, φ.2.symm⟩).symm
  have hcl : Quot.mk _ φ = f.toMorphism.isotopyClass := by rw [hf]
  have e := h φ hcl n _ c' himg
  rw [ghostFactor_eq_one _ (by rw [← hcl]; exact push_lagrangian_of_exchange h₁ h₂)
    (by rw [hf])] at e
  rw [one_smul] at e
  refine ((isPushforward_iff _).1 e).trans ?_
  clear h e
  induction t with
  | zero => simp [map_zero]
  | tmul Φ Ψ =>
    rw [TensorProduct.comm_tmul]
    exact ((isPushforward_iff _).1 (isPushforward_sectionProduct_exchange (hN := hN)
      (l := labelWeight (X.sum Y)) (l' := labelWeight (Y.sum X)) (l₁ := labelWeight X)
      (l₂ := labelWeight Y) h₁ h₂ himg (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => congrArg LevelLabel.weight (f.preservesLabels φ hcl p)) Φ Ψ)).symm
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]

namespace IsVacuaModularFunctor

variable {W : BordismB.ModularFunctor (LevelLabel hN K)} (hW : IsVacuaModularFunctor W)

include hW in
/-- **The exchange of two summands exchanges the factors.** -/
theorem hasSymmetricUnion : HasSymmetricUnion W := by
  obtain ⟨e, he⟩ := hW
  intro X Y f φ hf h₁ h₂ z
  have h := he.1 _ _ f z
  rw [← he.labeledProduct_map] at h
  have key := (labeledProduct_exchange hf h₁ h₂ _ h).symm.trans
    (he.labeledProduct_map (W.map f z)).symm
  have key' := labeledProduct_injective Y X key
  rw [← TensorProduct.map_comm] at key'
  exact ((TensorProduct.congr (e Y) (e X)).injective key').symm

include hW in
/-- **Morphisms of one isotopy class differ by the anomaly of their integers.** -/
theorem map_eq_smul_map_of_isotopyClass_eq (f g : X ⟶ Y)
    (hfg : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass) (x : W.obj X) :
    W.map f x = Complex.exp (-((Real.pi : ℂ) * Complex.I * centralCharge N K *
      ((f.toMorphism.weight - g.toMorphism.weight : ℤ) : ℂ)) / 4) • W.map g x := by
  obtain ⟨e, hmap, -, -⟩ := hW
  refine (e Y).injective ((existsUnique_isSectionImage f (e X x)).unique (hmap X Y f x) ?_)
  intro φ hφ m c c' hc
  have hg := (isPushforward_iff _).1 (hmap X Y g x φ (hφ.trans hfg) m c c' hc)
  refine (isPushforward_iff _).2 ?_
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hg, ← map_smul, smul_smul,
    ghostFactor_of_isotopyClass_eq _ hfg]
  congr 4
  ring

end IsVacuaModularFunctor

end FarTopology.ConformalBlocks

end
