import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections

/-!
# Sections that span the first cohomology of a bundle

Let a torsor on a curve with two charts and a representation give a family of vector bundles. The
first cohomology at a point of the parameters is spanned by sections over the overlap that extend to
the family, as many as its dimension.

## Main results

* `MainEquivalence.exists_range_sup_span_eq_top`
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

/-- A family that spans a vector space contains as many elements as the dimension of a quotient that
span the quotient. -/
theorem exists_sup_span_comp_eq_top {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : Submodule K V) [Module.Finite K (V ⧸ N)] {f : ι → V}
    (hf : Submodule.span K (Set.range f) = ⊤) : ∃ i : Fin (Module.finrank K (V ⧸ N)) → ι,
      N ⊔ Submodule.span K (Set.range (f ∘ i)) = ⊤ := by
  have hs : Submodule.span K (Set.range (N.mkQ ∘ f)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hf, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨b, hb, hb', -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (N.mkQ ∘ f))
  choose v hv using hb
  have hn := congrArg (fun W : Submodule K (V ⧸ N) ↦ Module.finrank K W) hs
  let e := finCongr (hn.trans (finrank_top K (V ⧸ N))).symm
  refine ⟨v ∘ e, (Submodule.map_mkQ_eq_top _ _).1 ?_⟩
  rw [Submodule.map_span, ← Set.range_comp]
  refine ((congrArg _ (e.surjective.range_comp (N.mkQ ∘ f ∘ v))).trans ?_).trans (hb'.trans hs)
  rw [← funext hv]
  rfl

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {n : ℕ} {c : Fin n → Fin n → H}

/-- Near a point the first cohomology of a bundle is spanned by as many sections over the overlap as
its dimension at this point. -/
theorem exists_range_sup_span_eq_top (hc : FDComod.IsComatrix (k := k) c) {κ₀ : Type u} [Field κ₀]
    [Algebra k κ₀] {f₀ : R →ₐ[k] κ₀} {T₀ : TwoChartTorsor H C κ₀}
    (h₀ : TwoChartTorsor.Hom f₀ T T₀) : ∃ b : Fin (Module.finrank κ₀
      (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0))) → T.P.rows c,
      LinearMap.range (T₀.cechBase c 0) ⊔
        Submodule.span κ₀ (Set.range fun i ↦ h₀.homOverlap.mapRows (b i)) = ⊤ := by
  let : Algebra R κ₀ := f₀.toRingHom.toAlgebra
  have : IsScalarTower k R κ₀ := IsScalarTower.of_algHom f₀
  obtain ⟨e, he⟩ := (show AffineTorsor.Hom (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k R κ₀) (AlgHom.id k C.A)) _ _ from h₀.homOverlap).exists_rowsEquiv hc
  have : Module.Finite κ₀ (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0)) := by
    obtain ⟨a, ψ, hψ⟩ := T₀.exists_surjective_coprod hc 0
    refine .of_surjective (Submodule.mkQ _ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp⟩⟩
  refine exists_sup_span_comp_eq_top _ (eq_top_iff.2 fun y _ ↦ ?_)
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using add_mem (hx trivial) (hy trivial)
  | tmul s x =>
    rw [he]
    exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self x))

end MainEquivalence
