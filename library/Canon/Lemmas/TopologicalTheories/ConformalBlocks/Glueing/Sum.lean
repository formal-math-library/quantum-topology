/-
The glueing isomorphisms respect disjoint unions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.SumSewn
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Equiv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Laws

/-!
# Glueing isomorphisms and disjoint unions

Identifications by sewing are fixed by one adapted curve with plumbed curves on which evaluation
is injective.  On a disjoint union glued on one of its two surfaces the products with a section of
the other surface are sewn, so the identification is the one of that surface tensored with the
identity.

## Main results

* `FarTopology.ConformalBlocks.glueing_sum_left`, `FarTopology.ConformalBlocks.glueing_sum_right`:
  the two laws on sections.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT CategoryTheory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- Products are the same for labellings which agree, compared through the identity. -/
theorem eq_labeledProduct_of_isSectionImage {S T : MarkedSurface}
    {a : S.points → LevelLabel hN K} {b : T.points → LevelLabel hN K}
    {l : (S.union T).points → LevelLabel hN K} (ha : ∀ x, l (sumInl S T x) = a x)
    (hb : ∀ x, l (sumInr S T x) = b x)
    (f : Labeled.mk (S.union T) l ⟶ (Labeled.mk S a).sum (Labeled.mk T b))
    (hf : f.toMorphism = Morphism.id (S.union T))
    (hid : ∀ Φ, IsSectionImage (𝟙 ((Labeled.mk S a).sum (Labeled.mk T b))) Φ Φ)
    (huniq : ∀ {Φ Ξ Ξ'}, IsSectionImage (𝟙 ((Labeled.mk S a).sum (Labeled.mk T b))) Φ Ξ →
      IsSectionImage (𝟙 ((Labeled.mk S a).sum (Labeled.mk T b))) Φ Ξ' → Ξ = Ξ')
    {t : sectionSpace (Labeled.mk S a) ⊗[ℂ] sectionSpace (Labeled.mk T b)} {Ξ}
    (h : IsSectionImage f (sectionProduct (l := labelWeight (Labeled.mk (S.union T) l))
      (fun x => congrArg LevelLabel.weight (ha x))
      (fun x => congrArg LevelLabel.weight (hb x)) t) Ξ) :
    Ξ = labeledProduct (Labeled.mk S a) (Labeled.mk T b) t := by
  obtain rfl : l = ((Labeled.mk S a).sum (Labeled.mk T b)).label := by
    funext x
    rcases x with ⟨x | x, hx⟩
    · exact ha ⟨x, Finset.inl_mem_disjSum.1 hx⟩
    · exact hb ⟨x, Finset.inr_mem_disjSum.1 hx⟩
  obtain rfl : f = 𝟙 ((Labeled.mk S a).sum (Labeled.mk T b)) := Labeled.Hom.ext hf
  exact huniq h (hid _)

variable {S S' T : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {γ : SewingFamily hN K}
  {E : ∀ l : S'.points → LevelLabel hN K,
    sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G.label l μ))}
  {n : ℕ} {l : S'.points → LevelLabel hN K} {w : T.points → LevelLabel hN K}

/-- Forms sewn from sections are sewn from equal sections. -/
theorem IsSewnAt.congr_right {A A' : MarkedSurface} {a b : A.points}
    {g₀ : Module.RaySpace (TangentSpace (𝓡 2) (a : A.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (b : A.surface.carrier))}
    {G₀ : A.Glueing a b g₀ A'} {f : ℂ → ℂ} {t : ℝ} {k : ℕ} {c : PointedCurve A k}
    {lu : A'.points → LevelLabel hN K} {Φ : FormFamily hN (labelWeight (Labeled.mk A' lu))}
    {Ψ Ψ' : ∀ μ, sectionSpace (Labeled.mk A (G₀.label lu μ))}
    (h : IsSewnAt G₀ γ f t lu c Φ fun μ => (Ψ μ).1) (e : Ψ' = Ψ) :
    IsSewnAt G₀ γ f t lu c Φ fun μ => (Ψ' μ).1 := by
  subst e
  exact h

section Left

variable {g' : Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (S.sumInl T q : (S.union T).surface.carrier))}
  {G' : (S.union T).Glueing (S.sumInl T p) (S.sumInl T q) g' (S'.union T)}
  {E' : ∀ l : (S'.union T).points → LevelLabel hN K,
    sectionSpace (Labeled.mk (S'.union T) l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk (S.union T) (G'.label l μ))}

/-- Sewing takes a product with a section of the second surface to the products. -/
theorem sewing_sectionProduct_left {l₁ : S'.points → LevelLabel hN K}
    {l₂ : T.points → LevelLabel hN K} {lu : (S'.union T).points → LevelLabel hN K}
    (hl₁ : ∀ a, lu (sumInl S' T a) = l₁ a) (hl₂ : ∀ b, lu (sumInr S' T b) = l₂ b)
    (hE : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1)
    {c : PointedCurve (S.union T) n} (hc : c.IsAdapted g')
    (hE' : IsSewnNear G' γ c (fun i : Σ l, sectionSpace (Labeled.mk (S'.union T) l) => i.1)
      (fun i => i.2.1) fun i μ => (E' i.1 i.2 μ).1)
    (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G' c t c')
    (hev : ∀ c' : PointedCurve (S'.union T) n,
      Injective (sectionForm hN (labelWeight (Labeled.mk (S'.union T) lu)) c'))
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (Ψ : sectionSpace (Labeled.mk S' l₁)) (Θ : sectionSpace (Labeled.mk T l₂)) :
    E' lu (sectionProduct (l := labelWeight (Labeled.mk (S'.union T) lu))
        (fun a => congrArg LevelLabel.weight (hl₁ a))
        (fun b => congrArg LevelLabel.weight (hl₂ b)) (Ψ ⊗ₜ Θ)) =
      fun ν => sectionProduct (l := labelWeight (Labeled.mk (S.union T) (G'.label lu ν)))
        (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inl hG).label_map hl₁ ν a))
        (fun b => congrArg LevelLabel.weight (label_sumInr_of_left hG hl₂ ν b))
        (E l₁ Ψ ν ⊗ₜ Θ) := by
  obtain ⟨X, hX⟩ : ∃ X : ∀ ν, sectionSpace (Labeled.mk (S.union T) (G'.label lu ν)), X =
      fun ν =>
    sectionProduct (l := labelWeight (Labeled.mk (S.union T) (G'.label lu ν)))
      (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inl hG).label_map hl₁ ν a))
      (fun b => congrArg LevelLabel.weight (label_sumInr_of_left hG hl₂ ν b))
      (E l₁ Ψ ν ⊗ₜ Θ) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Z, rfl⟩ := (E' lu).surjective X
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit c
  obtain ⟨f, hf, hft⟩ := hE _ hv.left
    ((isPieceGlueing_inl hG).isAdapted_restrictCurve hv.mem_range_inl_iff hc)
  obtain ⟨f', hf', hft'⟩ := hE'
  refine congrArg (E' lu) (congrFun (IsSewnNear.eq_of_injective (G := G') (γ := γ) (c := c)
    hpl (ι := Unit) (l := fun _ => lu)
    (fun _ c' _ h0 => hev c' (h0.trans (map_zero _).symm))
    (Φ := fun _ => sectionProduct (l := labelWeight (Labeled.mk (S'.union T) lu))
      (fun a => congrArg LevelLabel.weight (hl₁ a))
      (fun b => congrArg LevelLabel.weight (hl₂ b)) (Ψ ⊗ₜ Θ))
    (Φ' := fun _ => Z) (Ψ := fun _ ν => (E' lu Z ν).1) ⟨f, hf, ?_⟩ ⟨f', hf', ?_⟩) ())
  · filter_upwards [hft] with t ht _
    have h := isSewnAt_sectionProduct_left hG hv hl₁ hl₂ (Ψ := fun ν => E l₁ Ψ ν) (ht ⟨l₁, Ψ⟩) Θ
    exact h.congr_right hX
  · filter_upwards [hft'] with t ht _
    exact ht ⟨lu, Z⟩

/-- **The glueing isomorphisms respect disjoint unions, the glued surface first**, when they are
sewing and an adapted curve on the union has plumbed curves at which evaluation is injective. -/
theorem glueing_sum_left
    (hE : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1)
    {c : PointedCurve (S.union T) n} (hc : c.IsAdapted g')
    (hE' : IsSewnNear G' γ c (fun i : Σ l, sectionSpace (Labeled.mk (S'.union T) l) => i.1)
      (fun i => i.2.1) fun i μ => (E' i.1 i.2 μ).1)
    (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G' c t c')
    (hev : ∀ c' : PointedCurve (S'.union T) n, Injective (sectionForm hN
      (labelWeight ((Labeled.mk S' l).sum (Labeled.mk T w))) c'))
    (hid : ∀ (X : Labeled (LevelLabel hN K)) Φ, IsSectionImage (𝟙 X) Φ Φ)
    (huniq : ∀ {X : Labeled (LevelLabel hN K)} {Φ Ξ Ξ'}, IsSectionImage (𝟙 X) Φ Ξ →
      IsSectionImage (𝟙 X) Φ Ξ' → Ξ = Ξ')
    (P : ∀ X Y : Labeled (LevelLabel hN K),
      sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y)
    (hP : ∀ X Y Ψ, labeledProduct X Y (P X Y Ψ) = Ψ)
    (hG : ∀ y, G'.collapse y = Sum.map G.collapse id y)
    (ι : ∀ μ, Labeled.mk (S.union T)
      (G'.label ((Labeled.mk S' l).sum (Labeled.mk T w)).label μ) ⟶
        (Labeled.mk S (G.label l μ)).sum (Labeled.mk T w))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (S.union T))
    (Φ : sectionSpace ((Labeled.mk S' l).sum (Labeled.mk T w))) (μ : LevelLabel hN K)
    (Ξ : sectionSpace ((Labeled.mk S (G.label l μ)).sum (Labeled.mk T w)))
    (hΞ : IsSectionImage (ι μ)
      (E' ((Labeled.mk S' l).sum (Labeled.mk T w)).label Φ μ) Ξ) :
    P (Labeled.mk S (G.label l μ)) (Labeled.mk T w) Ξ =
      TensorProduct.map (LinearMap.proj μ ∘ₗ (E l).toLinearMap) LinearMap.id
        (P (Labeled.mk S' l) (Labeled.mk T w) Φ) := by
  have hL : ∀ μ x, G'.label ((Labeled.mk S' l).sum (Labeled.mk T w)).label μ (sumInl S T x) =
      G.label l μ x := (isPieceGlueing_inl hG).label_map fun _ => rfl
  have hR : ∀ μ x, G'.label ((Labeled.mk S' l).sum (Labeled.mk T w)).label μ (sumInr S T x) =
      w x := label_sumInr_of_left hG fun _ => rfl
  have key := sewing_sectionProduct_left (l₁ := l) (l₂ := w)
    (lu := ((Labeled.mk S' l).sum (Labeled.mk T w)).label) (fun _ => rfl) (fun _ => rfl)
    hE hc hE' hpl hev hG
  have hlin : ((LinearMap.proj μ).comp
        (E' ((Labeled.mk S' l).sum (Labeled.mk T w)).label).toLinearMap).comp
        (labeledProduct (Labeled.mk S' l) (Labeled.mk T w)) =
      (sectionProduct (l := labelWeight (Labeled.mk (S.union T)
          (G'.label ((Labeled.mk S' l).sum (Labeled.mk T w)).label μ)))
        (fun x => congrArg LevelLabel.weight (hL μ x))
        fun x => congrArg LevelLabel.weight (hR μ x)).comp
        (TensorProduct.map (LinearMap.proj μ ∘ₗ (E l).toLinearMap) LinearMap.id) :=
    TensorProduct.ext' fun Ψ Θ => congrFun (key Ψ Θ) μ
  replace hΞ := (congrArg (fun Ω => IsSectionImage (ι μ) Ω Ξ)
    ((congrArg (fun Ω => E' ((Labeled.mk S' l).sum (Labeled.mk T w)).label Ω μ)
      (hP (Labeled.mk S' l) (Labeled.mk T w) Φ).symm).trans
      (LinearMap.congr_fun hlin _))).mp hΞ
  refine (congrArg (P _ _) (eq_labeledProduct_of_isSectionImage (hL μ) (hR μ) (ι μ) (hι μ)
    (hid _) huniq hΞ)).trans ?_
  exact apply_labeledProduct (hP _ _) _

end Left

section Right

variable {g' : Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S p : (T.union S).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (T.sumInr S q : (T.union S).surface.carrier))}
  {G' : (T.union S).Glueing (T.sumInr S p) (T.sumInr S q) g' (T.union S')}
  {E' : ∀ l : (T.union S').points → LevelLabel hN K,
    sectionSpace (Labeled.mk (T.union S') l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk (T.union S) (G'.label l μ))}

/-- Sewing takes a product with a section of the first surface to the products. -/
theorem sewing_sectionProduct_right {l₁ : S'.points → LevelLabel hN K}
    {l₂ : T.points → LevelLabel hN K} {lu : (T.union S').points → LevelLabel hN K}
    (hl₁ : ∀ a, lu (sumInr T S' a) = l₁ a) (hl₂ : ∀ b, lu (sumInl T S' b) = l₂ b)
    (hE : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1)
    {c : PointedCurve (T.union S) n} (hc : c.IsAdapted g')
    (hE' : IsSewnNear G' γ c (fun i : Σ l, sectionSpace (Labeled.mk (T.union S') l) => i.1)
      (fun i => i.2.1) fun i μ => (E' i.1 i.2 μ).1)
    (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G' c t c')
    (hev : ∀ c' : PointedCurve (T.union S') n,
      Injective (sectionForm hN (labelWeight (Labeled.mk (T.union S') lu)) c'))
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (Ψ : sectionSpace (Labeled.mk S' l₁)) (Θ : sectionSpace (Labeled.mk T l₂)) :
    E' lu (sectionProduct (l := labelWeight (Labeled.mk (T.union S') lu))
        (fun b => congrArg LevelLabel.weight (hl₂ b))
        (fun a => congrArg LevelLabel.weight (hl₁ a)) (Θ ⊗ₜ Ψ)) =
      fun ν => sectionProduct (l := labelWeight (Labeled.mk (T.union S) (G'.label lu ν)))
        (fun b => congrArg LevelLabel.weight (label_sumInl_of_right hG hl₂ ν b))
        (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inr hG).label_map hl₁ ν a))
        (Θ ⊗ₜ E l₁ Ψ ν) := by
  obtain ⟨X, hX⟩ : ∃ X : ∀ ν, sectionSpace (Labeled.mk (T.union S) (G'.label lu ν)), X =
      fun ν =>
    sectionProduct (l := labelWeight (Labeled.mk (T.union S) (G'.label lu ν)))
      (fun b => congrArg LevelLabel.weight (label_sumInl_of_right hG hl₂ ν b))
      (fun a => congrArg LevelLabel.weight ((isPieceGlueing_inr hG).label_map hl₁ ν a))
      (Θ ⊗ₜ E l₁ Ψ ν) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Z, rfl⟩ := (E' lu).surjective X
  obtain ⟨m₂, m₁, v, hv⟩ := exists_isSplit c
  obtain ⟨f, hf, hft⟩ := hE _ hv.right
    ((isPieceGlueing_inr hG).isAdapted_restrictCurve hv.mem_range_inr_iff hc)
  obtain ⟨f', hf', hft'⟩ := hE'
  refine congrArg (E' lu) (congrFun (IsSewnNear.eq_of_injective (G := G') (γ := γ) (c := c)
    hpl (ι := Unit) (l := fun _ => lu)
    (fun _ c' _ h0 => hev c' (h0.trans (map_zero _).symm))
    (Φ := fun _ => sectionProduct (l := labelWeight (Labeled.mk (T.union S') lu))
      (fun b => congrArg LevelLabel.weight (hl₂ b))
      (fun a => congrArg LevelLabel.weight (hl₁ a)) (Θ ⊗ₜ Ψ))
    (Φ' := fun _ => Z) (Ψ := fun _ ν => (E' lu Z ν).1) ⟨f, hf, ?_⟩ ⟨f', hf', ?_⟩) ())
  · filter_upwards [hft] with t ht _
    have h := isSewnAt_sectionProduct_right hG hv hl₂ hl₁ (Ψ := fun ν => E l₁ Ψ ν) (ht ⟨l₁, Ψ⟩) Θ
    exact h.congr_right hX
  · filter_upwards [hft'] with t ht _
    exact ht ⟨lu, Z⟩

/-- **The glueing isomorphisms respect disjoint unions, the glued surface second**, when they are
sewing and an adapted curve on the union has plumbed curves at which evaluation is injective. -/
theorem glueing_sum_right
    (hE : ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1)
    {c : PointedCurve (T.union S) n} (hc : c.IsAdapted g')
    (hE' : IsSewnNear G' γ c (fun i : Σ l, sectionSpace (Labeled.mk (T.union S') l) => i.1)
      (fun i => i.2.1) fun i μ => (E' i.1 i.2 μ).1)
    (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G' c t c')
    (hev : ∀ c' : PointedCurve (T.union S') n, Injective (sectionForm hN
      (labelWeight ((Labeled.mk T w).sum (Labeled.mk S' l))) c'))
    (hid : ∀ (X : Labeled (LevelLabel hN K)) Φ, IsSectionImage (𝟙 X) Φ Φ)
    (huniq : ∀ {X : Labeled (LevelLabel hN K)} {Φ Ξ Ξ'}, IsSectionImage (𝟙 X) Φ Ξ →
      IsSectionImage (𝟙 X) Φ Ξ' → Ξ = Ξ')
    (P : ∀ X Y : Labeled (LevelLabel hN K),
      sectionSpace (X.sum Y) ≃ₗ[ℂ] sectionSpace X ⊗[ℂ] sectionSpace Y)
    (hP : ∀ X Y Ψ, labeledProduct X Y (P X Y Ψ) = Ψ)
    (hG : ∀ y, G'.collapse y = Sum.map id G.collapse y)
    (ι : ∀ μ, Labeled.mk (T.union S)
      (G'.label ((Labeled.mk T w).sum (Labeled.mk S' l)).label μ) ⟶
        (Labeled.mk T w).sum (Labeled.mk S (G.label l μ)))
    (hι : ∀ μ, (ι μ).toMorphism = Morphism.id (T.union S))
    (Φ : sectionSpace ((Labeled.mk T w).sum (Labeled.mk S' l))) (μ : LevelLabel hN K)
    (Ξ : sectionSpace ((Labeled.mk T w).sum (Labeled.mk S (G.label l μ))))
    (hΞ : IsSectionImage (ι μ)
      (E' ((Labeled.mk T w).sum (Labeled.mk S' l)).label Φ μ) Ξ) :
    P (Labeled.mk T w) (Labeled.mk S (G.label l μ)) Ξ =
      TensorProduct.map LinearMap.id (LinearMap.proj μ ∘ₗ (E l).toLinearMap)
        (P (Labeled.mk T w) (Labeled.mk S' l) Φ) := by
  have hL : ∀ μ x, G'.label ((Labeled.mk T w).sum (Labeled.mk S' l)).label μ (sumInl T S x) =
      w x := label_sumInl_of_right hG fun _ => rfl
  have hR : ∀ μ x, G'.label ((Labeled.mk T w).sum (Labeled.mk S' l)).label μ (sumInr T S x) =
      G.label l μ x := (isPieceGlueing_inr hG).label_map fun _ => rfl
  have key := sewing_sectionProduct_right (l₁ := l) (l₂ := w)
    (lu := ((Labeled.mk T w).sum (Labeled.mk S' l)).label) (fun _ => rfl) (fun _ => rfl)
    hE hc hE' hpl hev hG
  have hlin : ((LinearMap.proj μ).comp
        (E' ((Labeled.mk T w).sum (Labeled.mk S' l)).label).toLinearMap).comp
        (labeledProduct (Labeled.mk T w) (Labeled.mk S' l)) =
      (sectionProduct (l := labelWeight (Labeled.mk (T.union S)
          (G'.label ((Labeled.mk T w).sum (Labeled.mk S' l)).label μ)))
        (fun x => congrArg LevelLabel.weight (hL μ x))
        fun x => congrArg LevelLabel.weight (hR μ x)).comp
        (TensorProduct.map LinearMap.id (LinearMap.proj μ ∘ₗ (E l).toLinearMap)) :=
    TensorProduct.ext' fun Θ Ψ => congrFun (key Ψ Θ) μ
  replace hΞ := (congrArg (fun Ω => IsSectionImage (ι μ) Ω Ξ)
    ((congrArg (fun Ω => E' ((Labeled.mk T w).sum (Labeled.mk S' l)).label Ω μ)
      (hP (Labeled.mk T w) (Labeled.mk S' l) Φ).symm).trans
      (LinearMap.congr_fun hlin _))).mp hΞ
  refine (congrArg (P _ _) (eq_labeledProduct_of_isSectionImage (hL μ) (hR μ) (ι μ) (hι μ)
    (hid _) huniq hΞ)).trans ?_
  exact apply_labeledProduct (hP _ _) _

end Right

end FarTopology.ConformalBlocks

end
