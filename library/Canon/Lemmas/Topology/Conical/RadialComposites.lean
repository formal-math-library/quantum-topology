import Canon.Lemmas.Topology.Conical.RadialLimits

/-!
# Radial derivatives of composites

The composite of a map that has a radial derivative with a map of basics that is `C¹` along the
cone-locus has a radial derivative.  If the second map has such an inverse and the derivative
of the first one takes each value finitely often, then so does that of the composite.

## Main results

* `Topology.ConicallyContDiffAlong.exists_tendsto`: the rescaled images of the rays converge.
* `Topology.HasRadialDeriv.comp`: the derivative of the composite.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology

variable {Y Z E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup M] [NormedSpace ℝ M] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The rescaled images of the rays tend to the derivative. -/
theorem ConicallyContDiffAlong.exists_tendsto {W : Set (E × OpenCone Y)}
    {σ : E × OpenCone Y → F × OpenCone Z} (hσ : ConicallyContDiffAlong 1 E F W σ) :
    ∃ Dσ : (E × E) × OpenCone Y → F × OpenCone Z, ∀ x : (E × E) × OpenCone Y,
      (x.1.1, OpenCone.apex) ∈ W →
        Tendsto (fun q => (q.1, (((σ (q.2.1.1, OpenCone.apex)).1, (coneQuotient σ q).1),
          (coneQuotient σ q).2))) (𝓝[quotientDomain W] (0, x)) (𝓝[quotientDomain (σ '' W)]
            (0, (((σ (x.1.1, OpenCone.apex)).1, (Dσ x).1), (Dσ x).2))) := by
  obtain ⟨hc, hl, Dσ, -, hD⟩ := hσ
  refine ⟨fun x => ((Dσ x).1.2, (Dσ x).2), fun x hx => ?_⟩
  have hb : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => σ (q.2.1.1, OpenCone.apex))
      (𝓝[quotientDomain W] (0, x)) (𝓝 (σ (x.1.1, OpenCone.apex))) := by
    refine (hc _ hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun q hq => hq.2.1⟩)
    exact ((by fun_prop : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
      (q.2.1.1, (OpenCone.apex : OpenCone Y))).tendsto (0, x)).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => q.1) (𝓝[quotientDomain W] (0, x))
      (𝓝 0) := (continuous_fst.tendsto (0, x)).mono_left nhdsWithin_le_nhds
  have hq := (hD x hx).2
  refine tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds ((hb.fst_nhds.prodMk_nhds
    hq.fst_nhds).prodMk_nhds hq.snd_nhds), eventually_nhdsWithin_of_forall fun q hq =>
      ⟨hq.1, ⟨_, hq.2.1, Prod.ext rfl (hl _ hq.2.1)⟩, ⟨_, hq.2.2, ?_⟩⟩⟩
  exact ((coneQuotient_comp σ (id : F × OpenCone Z → F × OpenCone Z) q hq.1 (hl _ hq.2.1)).1).symm

/-- **Composites with maps that are `C¹` along the cone-locus have radial derivatives.** If such a
map has an inverse of the same kind, and the derivative takes each value finitely often, then so
does that of the composite. -/
theorem HasRadialDeriv.comp [CompactSpace Y] [T2Space Y] {U : Set (F × OpenCone Z)}
    {ψ : F × OpenCone Z → M} {A : F → F × OpenCone Z → M} (hψ : HasRadialDeriv U ψ A)
    {W : Set (E × OpenCone Y)} (hW : IsOpen W) {σ : E × OpenCone Y → F × OpenCone Z}
    (hσ : ConicallyContDiffAlong 1 E F W σ) (hσU : MapsTo σ W U) :
    ∃ D, HasRadialDeriv W (ψ ∘ σ) D ∧ ∀ g : F × OpenCone Z → E × OpenCone Y,
      ConicallyContDiffAlong 1 F E (σ '' W) g → (∀ x ∈ W, g (σ x) = x) →
        (∀ p, (p, OpenCone.apex) ∈ U → ∀ m, {w | A p w = m}.Finite) →
          ∀ p, (p, OpenCone.apex) ∈ W → ∀ m, {w | D p w = m}.Finite := by
  obtain ⟨Dσ, hD⟩ := hσ.exists_tendsto
  have ha (p) (hp : (p, OpenCone.apex) ∈ W) :
      ((σ (p, OpenCone.apex)).1, OpenCone.apex) = σ (p, OpenCone.apex) :=
    Prod.ext rfl (hσ.2.1 p hp).symm
  have hq (g : F × OpenCone Z → E × OpenCone Y) (q) (hq : q ∈ quotientDomain W) :=
    ConicallyContDiffAlong.coneQuotient_comp σ g q hq.1 (hσ.2.1 _ hq.2.1)
  refine ⟨fun p w => A (σ (p, OpenCone.apex)).1 (Dσ ((p, w.1), w.2)), fun x hx => ?_,
    fun g hg hgσ hA p hp m => ?_⟩
  · refine ((hψ (((σ (x.1.1, OpenCone.apex)).1, (Dσ x).1), (Dσ x).2) (ha _ hx ▸ hσU hx)).comp
      ((hD x hx).mono_right (nhdsWithin_mono _ ?_))).congr' ?_
    · exact fun q hq => ⟨hq.1, image_subset_iff.2 hσU hq.2.1, image_subset_iff.2 hσU hq.2.2⟩
    · refine eventually_nhdsWithin_of_forall fun q hq' => ?_
      simp only [Function.comp_apply, (hq (fun _ => (0, OpenCone.apex)) q hq').1,
        ha _ hq'.2.1]
  · obtain ⟨Dg, hDg⟩ := hg.exists_tendsto
    refine (hA _ (ha _ hp ▸ hσU hp) m).of_injOn (f := fun w => Dσ ((p, w.1), w.2)) (fun w hw => hw)
      (Function.LeftInverse.injective (g := fun w => Dg (((σ (p, OpenCone.apex)).1, w.1), w.2))
        fun w => ?_).injOn
    have := neBot_quotientDomain hW (x := ((p, w.1), w.2)) hp
    have h := ((hDg (((σ (p, OpenCone.apex)).1, (Dσ ((p, w.1), w.2)).1), (Dσ ((p, w.1), w.2)).2)
      (ha _ hp ▸ mem_image_of_mem σ hp)).comp (hD ((p, w.1), w.2) hp)).mono_right nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h.snd_nhds.fst_nhds.snd_nhds.prodMk_nhds h.snd_nhds.snd_nhds) ?_
    have h' : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => (q.2.1.2, q.2.2))
        (𝓝[quotientDomain W] (0, ((p, w.1), w.2))) (𝓝 (w.1, w.2)) :=
      ((by fun_prop : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        (q.2.1.2, q.2.2)).tendsto _).mono_left nhdsWithin_le_nhds
    refine h'.congr' (eventually_nhdsWithin_of_forall fun q hq' => Eq.trans ?_ (hq g q hq').2)
    have hs : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq'.1).ne'
    simp only [coneQuotient, Function.comp_apply, hgσ _ hq'.2.1, hgσ _ hq'.2.2]
    simp [coneRay, inv_smul_smul₀ hs, OpenCone.scale_scale, inv_mul_cancel₀ hq'.1.ne']

end Topology
