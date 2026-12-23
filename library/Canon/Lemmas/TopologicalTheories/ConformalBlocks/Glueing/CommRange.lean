/-
Horizontal sewn sums over an interval extend sewing isomorphisms to the whole interval.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Equiv

/-!
# The range of a sewing

Let isomorphisms be sewing near an adapted curve.  If with one factor the sums sewn from vacua of
the curve are vacua of plumbed curves and horizontal in the parameter over an interval `(0, t₁)`,
then at each parameter of the interval, not only at small ones, every section is sewn from its
image with that factor.

## Main results

* `FarTopology.ConformalBlocks.isSewnAt_of_horizontalSums`: the range.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB BordismB.MarkedSurface CFT ModularFunctor Filter Set

namespace FarTopology.ConformalBlocks

/-- One smooth path has as values exactly the parameters of an interval. -/
theorem exists_contDiff_range_eq_Ioo {T : ℝ} (hT : 0 < T) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ range τ = Ioo 0 T := by
  have hpi := Real.pi_pos
  refine ⟨fun r => T * (1 / 2 + Real.arctan r / Real.pi),
    contDiff_const.mul (contDiff_const.add (Real.contDiff_arctan.div_const _)), ?_⟩
  refine Subset.antisymm (range_subset_iff.2 fun r => ?_) fun t ht => ?_
  · have h := Real.arctan_mem_Ioo r
    have ha : -(1 / 2) < Real.arctan r / Real.pi := by rw [lt_div_iff₀ hpi]; linarith [h.1]
    have hb : Real.arctan r / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith [h.2]
    exact ⟨mul_pos hT (by linarith), mul_lt_of_lt_one_right hT (by linarith)⟩
  · refine ⟨Real.tan (Real.pi * (t / T - 1 / 2)), ?_⟩
    have h1 : 0 < t / T := div_pos ht.1 hT
    have h2 : t / T < 1 := (div_lt_one hT).2 ht.2
    change T * (1 / 2 + Real.arctan (Real.tan (Real.pi * (t / T - 1 / 2))) / Real.pi) = t
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp
    ring

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points} {m : ℕ}

/-- **The range of a sewing**: with a factor whose sums are horizontal vacua over `(0, t₁)` the
given isomorphisms are sewn at each parameter below `t₁`. -/
theorem isSewnAt_of_horizontalSums {g : Module.RaySpace (TangentSpace (𝓡 2)
      (p : S.surface.carrier)) → Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (k : PointedCurve S m) (hk : k.IsAdapted g) (hp : HasFurtherPoints k)
    (E : ∀ l : S'.points → LevelLabel hN K, sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk S (G.label l μ)))
    (hE : IsSewingNear G γ k E) {h : ℂ → ℂ} (hh : IsSewingFactor h)
    (C : ℝ → PointedCurve S' m) {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hpl : ∀ t ∈ Ioo 0 t₁, PointedCurve.IsPlumbed G k t (C t))
    (hpath : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₁) →
      PointedCurve.IsSmoothPath fun r => C (τ r))
    (hsums : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₁) → ∀ l (Ψ : NodeVacua G l k),
      ∃ F, (∀ r, F r ∈ vacua hN (C (τ r)) (labelWeight (Labeled.mk S' l))) ∧
        IsHorizontal hN (fun r => C (τ r)) (labelWeight (Labeled.mk S' l)) F ∧
        ∀ r, IsSewnForm G γ h (τ r) l k Ψ (F r)) :
    ∀ t ∈ Ioo 0 t₁, ∀ l (Φ : sectionSpace (Labeled.mk S' l)),
      IsSewnAt G γ h t l k Φ.1 fun μ => (E l Φ μ).1 := by
  obtain ⟨τ, hτ, hrange⟩ := exists_contDiff_range_eq_Ioo ht₁
  have hτmem : ∀ r, τ r ∈ Ioo 0 t₁ := fun r => hrange ▸ mem_range_self r
  have hcover : ∀ t ∈ Ioo 0 t₁, ∃ r, τ r = t := fun t ht => by rwa [← hrange] at ht
  have hle : ∀ l : S'.points → LevelLabel hN K, ∃ r,
      Module.finrank ℂ (vacua hN (C (τ r)) (labelWeight (Labeled.mk S' l))) ≤
        Module.finrank ℂ (NodeVacua G l k) := fun l => by
    obtain ⟨t, hbd, ht⟩ :=
      ((eventually_finrank_vacua_le G k hp l).and (Ioo_mem_nhdsGT ht₁)).exists
    obtain ⟨r, rfl⟩ := hcover t ht
    exact ⟨r, hbd _ (hpl _ ht)⟩
  obtain ⟨E', hE'⟩ := exists_equiv_isSewnAt (G := G) (γ := γ) (h := h) (c := k)
    (path := fun r => C (τ r)) (τ := τ) (hpath τ hτ hτmem)
    (fun r => by
      obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion (hpath τ hτ hτmem) r
      obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (C (τ r))
      exact ⟨V, ℓ, σ, hV, hσ⟩)
    (fun d l => bijective_vacuumValue hN _ d) (hsums τ hτ hτmem) ht₁ hcover
    (fun r => hpl _ (hτmem r)) (fun l => bijective_vacuumValue hN _ k)
    (fun t c₁ c₂ h₁ h₂ => apply_eq_of_isPlumbed hk h₁ h₂) hγ hp hh hle
  have hnear : IsSewingNear G γ k E' := by
    refine ⟨h, hh, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT ht₁] with t ht i
    exact hE' t ht i.1 i.2
  rw [IsSewingNear.eq (PointedCurve.eventually_exists_isPlumbed G k hk hp)
    (fun l d Φ e => section_eq_of_apply_eq (c := d) (Φ' := 0) e) hE hnear]
  exact hE'

end FarTopology.ConformalBlocks

end
