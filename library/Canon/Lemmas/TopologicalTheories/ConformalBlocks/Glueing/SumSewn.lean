/-
Products with a section on a surface left alone are sewn.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.PieceSewn
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Section

/-!
# Sewing on disjoint unions

Let a disjoint union be glued on one of its two surfaces, the collapse being the identity on the
other.  Products of sewn sections with a section of the other surface are sewn, with the same
factor: at a plumbed curve the other surface carries the curve it has in the curve which is
plumbed.

## Main results

* `FarTopology.ConformalBlocks.sectionProduct_apply_tprod`: values of products on pure tensors.
* `FarTopology.ConformalBlocks.isSewnAt_sectionProduct_left`,
  `FarTopology.ConformalBlocks.isSewnAt_sectionProduct_right`: products of sewn sections are sewn.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' T : MarkedSurface} {m₁ m₂ n : ℕ}

/-- **The value of a product of sections** on a pure tensor at a split curve. -/
theorem sectionProduct_apply_tprod {l : (S.union T).points → Weight N K}
    {l₁ : S.points → Weight N K} {l₂ : T.points → Weight N K}
    (hl₁ : ∀ p, l (sumInl S T p) = l₁ p) (hl₂ : ∀ p, l (sumInr S T p) = l₂ p)
    {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n} (hv : IsSplit c v)
    (Φ : flatSections hN l₁) (Θ : flatSections hN l₂)
    (u : ∀ i, slModule hN (pointWeight hN l i)) :
    (sectionProduct hl₁ hl₂ (Φ ⊗ₜ Θ)).1 n c (PiTensorProduct.tprod ℂ u) =
      Φ.1 m₁ hv.left (PiTensorProduct.tprod ℂ fun i =>
          moduleCast hN (pointWeight_map hl₁ (leftEmb v) i)
            (u (i.map (sumInl S T) (leftEmb v)))) *
        Θ.1 m₂ hv.right (PiTensorProduct.tprod ℂ fun i =>
          moduleCast hN (pointWeight_map hl₂ (rightEmb v) i)
            (u (i.map (sumInr S T) (rightEmb v)))) := by
  rw [sectionProduct_apply hl₁ hl₂ hv, splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  refine (productForm_tprod hN hl₁ hl₂ v _ _ u).trans ?_
  refine congrArg₂ (fun a b => Φ.1 m₁ hv.left (PiTensorProduct.tprod ℂ a) *
    Θ.1 m₂ hv.right (PiTensorProduct.tprod ℂ b)) (funext fun i => ?_) (funext fun i => ?_)
  · rcases i with a | a <;> rfl
  · rcases i with a | a <;> rfl

variable {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {f : ℂ → ℂ} {t : ℝ}
  {l₁ : S'.points → LevelLabel hN K} {l₂ : T.points → LevelLabel hN K}

section Left

variable {g' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  {G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) g' (S'.union T)}
  (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)

include hG in
/-- A glueing of the first surface restricts to it. -/
theorem isPieceGlueing_inl :
    IsPieceGlueing (isPiece_inl S T) (isPiece_inl S' T) G G' where
  collapse_map y := hG (Sum.inl y)
  mem_range_of_collapse := by
    rintro (y | b) ⟨x, hx⟩
    · exact mem_range_self y
    · exact absurd (hx.trans (hG (Sum.inr b))) Sum.inl_ne_inr

variable {c : PointedCurve (S.union T) n} {v : Fin m₁ ⊕ Fin m₂ ≃ Fin n}
  {l : (S'.union T).points → LevelLabel hN K}

include hG in
/-- A curve plumbed from a split curve is split in the same way. -/
theorem IsSplit.of_isPlumbed_left (hv : IsSplit c v) {c'' : PointedCurve (S'.union T) n}
    (hc : PointedCurve.IsPlumbed G' c t c'') : IsSplit c'' v :=
  ⟨fun k => ((isPieceGlueing_inl hG).point_mem_range_iff hc hv.mem_range_inl_iff _).2 ⟨k, rfl⟩,
    fun k => compl_range_inl.subset fun h => by
      obtain ⟨i, hi⟩ :=
        ((isPieceGlueing_inl hG).point_mem_range_iff hc hv.mem_range_inl_iff _).1 h
      exact Sum.inl_ne_inr (v.injective hi)⟩

include hG in
/-- The labels of the second surface stay. -/
theorem label_sumInr_of_left (hl₂ : ∀ b, l (sumInr S' T b) = l₂ b) (μ : LevelLabel hN K)
    (b : T.points) : G'.label l μ (sumInr S T b) = l₂ b :=
  (G'.label_collapse l μ _ _ (hG (Sum.inr b))).trans (hl₂ b)

include hG in
/-- **Products with a section of the second surface are sewn** from the products. -/
theorem isSewnAt_sectionProduct_left (hv : IsSplit c v)
    (hl₁ : ∀ a, l (sumInl S' T a) = l₁ a) (hl₂ : ∀ b, l (sumInr S' T b) = l₂ b)
    {Φ : sectionSpace (Labeled.mk S' l₁)} {Ψ : ∀ μ, sectionSpace (Labeled.mk S (G.label l₁ μ))}
    (H : IsSewnAt G γ f t l₁ hv.left Φ.1 fun μ => (Ψ μ).1)
    (Θ : sectionSpace (Labeled.mk T l₂)) :
    IsSewnAt G' γ f t l c
      (sectionProduct (l := labelWeight (Labeled.mk (S'.union T) l))
        (fun a => congrArg LevelLabel.weight (hl₁ a))
        (fun b => congrArg LevelLabel.weight (hl₂ b)) (Φ ⊗ₜ Θ)).1
      (fun μ => (sectionProduct (l := labelWeight (Labeled.mk (S.union T) (G'.label l μ)))
        (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inl hG).label_map hl₁ μ a))
        (fun b => congrArg LevelLabel.weight (label_sumInr_of_left hG hl₂ μ b))
        (Ψ μ ⊗ₜ Θ)).1) := by
  refine (isPieceGlueing_inl hG).isSewnAt_of_mul hl₁ hv.mem_range_inl_iff H fun c'' hc u' => ?_
  have hv'' := hv.of_isPlumbed_left hG hc
  refine ⟨_, sectionProduct_apply_tprod _ _ hv'' Φ Θ u', fun μ w hw hk => ?_⟩
  refine (sectionProduct_apply_tprod _ _ hv (Ψ μ) Θ w).trans ?_
  have hT : sectionForm hN _ hv''.right Θ = sectionForm hN _ hv.right Θ :=
    (isPropagation_sectionForm (isExtension_restrictCurve_of_collapse (isPiece_inr S T)
      (isPiece_inr S' T) (isPiece_inl S T) (fun x hx => hx.elim fun _ h => Sum.inl_ne_inr h)
      (fun x => hG (Sum.inr x)) hc hv.mem_range_inr_iff hv''.mem_range_inr_iff) Θ).eq_of_refl
  refine congrArg (_ * ·) ((congrArg (Θ.1 m₂ hv.right ∘ PiTensorProduct.tprod ℂ)
    (funext fun i => ?_)).trans (LinearMap.congr_fun hT _).symm)
  rcases i with b | k
  · have h := hw (sumInr S' T b) (sumInr S T b) (hG (Sum.inr b.1))
      fun ⟨a, ha⟩ => Sum.inl_ne_inr (congrArg Subtype.val ha)
    exact ((moduleCast_trans _ _ _).symm.trans (congrArg (moduleCast hN _) h) :)
  · exact congrArg (moduleCast hN rfl) (hk (v (.inr k))
      fun ⟨i, hi⟩ => Sum.inl_ne_inr (v.injective hi))

end Left

section Right

variable {g' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
  {G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) g' (T.union S')}
  (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)

include hG in
/-- A glueing of the second surface restricts to it. -/
theorem isPieceGlueing_inr :
    IsPieceGlueing (isPiece_inr T S) (isPiece_inr T S') G G' where
  collapse_map y := hG (Sum.inr y)
  mem_range_of_collapse := by
    rintro (b | y) ⟨x, hx⟩
    · exact absurd (hx.trans (hG (Sum.inl b))) Sum.inr_ne_inl
    · exact mem_range_self y

variable {c : PointedCurve (T.union S) n} {v : Fin m₂ ⊕ Fin m₁ ≃ Fin n}
  {l : (T.union S').points → LevelLabel hN K}

include hG in
/-- A curve plumbed from a split curve is split in the same way. -/
theorem IsSplit.of_isPlumbed_right (hv : IsSplit c v) {c'' : PointedCurve (T.union S') n}
    (hc : PointedCurve.IsPlumbed G' c t c'') : IsSplit c'' v :=
  ⟨fun k => compl_range_inr.subset fun h => by
      obtain ⟨i, hi⟩ :=
        ((isPieceGlueing_inr hG).point_mem_range_iff hc hv.mem_range_inr_iff _).1 h
      exact Sum.inr_ne_inl (v.injective hi),
    fun k => ((isPieceGlueing_inr hG).point_mem_range_iff hc hv.mem_range_inr_iff _).2 ⟨k, rfl⟩⟩

include hG in
/-- The labels of the first surface stay. -/
theorem label_sumInl_of_right (hl₂ : ∀ b, l (sumInl T S' b) = l₂ b) (μ : LevelLabel hN K)
    (b : T.points) : G'.label l μ (sumInl T S b) = l₂ b :=
  (G'.label_collapse l μ _ _ (hG (Sum.inl b))).trans (hl₂ b)

include hG in
/-- **Products with a section of the first surface are sewn** from the products. -/
theorem isSewnAt_sectionProduct_right (hv : IsSplit c v)
    (hl₂ : ∀ b, l (sumInl T S' b) = l₂ b) (hl₁ : ∀ a, l (sumInr T S' a) = l₁ a)
    {Φ : sectionSpace (Labeled.mk S' l₁)} {Ψ : ∀ μ, sectionSpace (Labeled.mk S (G.label l₁ μ))}
    (H : IsSewnAt G γ f t l₁ hv.right Φ.1 fun μ => (Ψ μ).1)
    (Θ : sectionSpace (Labeled.mk T l₂)) :
    IsSewnAt G' γ f t l c
      (sectionProduct (l := labelWeight (Labeled.mk (T.union S') l))
        (fun b => congrArg LevelLabel.weight (hl₂ b))
        (fun a => congrArg LevelLabel.weight (hl₁ a)) (Θ ⊗ₜ Φ)).1
      (fun μ => (sectionProduct (l := labelWeight (Labeled.mk (T.union S) (G'.label l μ)))
        (fun b => congrArg LevelLabel.weight (label_sumInl_of_right hG hl₂ μ b))
        (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inr hG).label_map hl₁ μ a))
        (Θ ⊗ₜ Ψ μ)).1) := by
  refine (isPieceGlueing_inr hG).isSewnAt_of_mul hl₁ hv.mem_range_inr_iff H fun c'' hc u' => ?_
  have hv'' := hv.of_isPlumbed_right hG hc
  refine ⟨_, (sectionProduct_apply_tprod _ _ hv'' Θ Φ u').trans (mul_comm _ _),
    fun μ w hw hk => ?_⟩
  refine (sectionProduct_apply_tprod _ _ hv Θ (Ψ μ) w).trans ((mul_comm _ _).trans ?_)
  have hT : sectionForm hN _ hv''.left Θ = sectionForm hN _ hv.left Θ :=
    (isPropagation_sectionForm (isExtension_restrictCurve_of_collapse (isPiece_inl T S)
      (isPiece_inl T S') (isPiece_inr T S) (fun x hx => hx.elim fun _ h => Sum.inr_ne_inl h)
      (fun x => hG (Sum.inl x)) hc hv.mem_range_inl_iff hv''.mem_range_inl_iff) Θ).eq_of_refl
  refine congrArg (_ * ·) ((congrArg (Θ.1 m₂ hv.left ∘ PiTensorProduct.tprod ℂ)
    (funext fun i => ?_)).trans (LinearMap.congr_fun hT _).symm)
  rcases i with b | k
  · have h := hw (sumInl T S' b) (sumInl T S b) (hG (Sum.inl b.1))
      fun ⟨a, ha⟩ => Sum.inr_ne_inl (congrArg Subtype.val ha)
    exact ((moduleCast_trans _ _ _).symm.trans (congrArg (moduleCast hN _) h) :)
  · exact congrArg (moduleCast hN rfl) (hk (v (.inl k))
      fun ⟨i, hi⟩ => Sum.inr_ne_inl (v.injective hi))

end Right

end FarTopology.ConformalBlocks

end
