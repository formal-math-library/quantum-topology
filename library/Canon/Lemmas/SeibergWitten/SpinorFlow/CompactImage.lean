/-
The closure of surfaces in the compactified product of a line and a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.SeibergWitten.SpinorFlow.Follows

/-!
# The closure of surfaces

## Main results

* `EmbeddedContact.exists_of_mem_closure_image`: points of the closure of a part of a surface.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] {u : Parametrisation M}
  [CompactSpace u.Domain] [T1Space u.Domain] {C : u.Domain → Set M} {S : Set u.Domain}
  {x : EReal × M}

/-- A point of the closure of a part `S` of a surface is in the image of the closure of `S` or lies
at an end of the line, over a set to which the surface tends. -/
theorem exists_of_mem_closure_image (hu : ContinuousOn u.map u.interior)
    (hC : ∀ p ∈ u.punctures, IsCompact (C p) ∧ ∃ σ, TendsToEnd (fun _ => u.map) p σ (C p))
    (hS : S ⊆ u.interior) (hx : x ∈ closure (Prod.map Real.toEReal id '' (u.map '' S))) :
    (∃ z ∈ closure S, z ∈ u.interior ∧ Prod.map Real.toEReal id (u.map z) = x) ∨
      (x.1 = ⊤ ∨ x.1 = ⊥) ∧ ∃ p ∈ u.punctures, x.2 ∈ C p := by
  let g : u.Domain → EReal × M := fun z => Prod.map Real.toEReal id (u.map z)
  rw [image_image] at hx
  have h1 := comap_inf_principal_neBot_of_image_mem (mem_closure_iff_nhdsWithin_neBot.1 hx)
    (m := g) (s := S) self_mem_nhdsWithin
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (comap g (𝓝[g '' S] x) ⊓ 𝓟 S)
  let G := 𝓝 z ⊓ (comap g (𝓝[g '' S] x) ⊓ 𝓟 S)
  have hG : G.NeBot := hz
  have hGx : Tendsto g G (𝓝 x) :=
    (tendsto_comap.mono_left (inf_le_right.trans inf_le_left)).mono_right nhdsWithin_le_nhds
  have hGS : G ≤ 𝓝[S] z := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  by_cases hzi : z ∈ u.interior
  · refine .inl ⟨z, mem_closure_iff_nhdsWithin_neBot.2 (hG.mono hGS), hzi, ?_⟩
    have h2 : ContinuousAt g z :=
      (continuous_coe_real_ereal.prodMap continuous_id).continuousAt.comp
        (hu.continuousAt (u.isOpen_interior.mem_nhds hzi))
    exact tendsto_nhds_unique (h2.tendsto.mono_left inf_le_left) hGx
  · have hp : z ∈ u.punctures := not_not.1 hzi
    obtain ⟨hCz, σ, hσ⟩ := hC z hp
    have hGz : G ≤ 𝓝[≠] z := hGS.trans (nhdsWithin_mono z fun y hy e => hzi (e ▸ hS hy))
    refine .inr ⟨?_, z, hp, by_contra fun h => ?_⟩
    · have h2 := (continuous_fst.tendsto x).comp hGx
      have h3 (R : ℝ) : ∀ᶠ y in G, R < ((σ : ℤ) : ℝ) * (u.map y).1 :=
        ((hσ.height R).filter_mono hGz).mono fun y hy => hy 0 ⟨le_rfl, zero_le_one⟩
      rcases Int.units_eq_one_or σ with rfl | rfl
      · refine .inl (tendsto_nhds_unique h2 (EReal.tendsto_nhds_top_iff_real.2 fun R => ?_))
        exact (h3 R).mono fun y hy => EReal.coe_lt_coe_iff.2 (by simpa using hy)
      · refine .inr (tendsto_nhds_unique h2 (EReal.tendsto_nhds_bot_iff_real.2 fun R => ?_))
        exact (h3 (-R)).mono fun y hy => EReal.coe_lt_coe_iff.2 (by simpa using hy)
    · obtain ⟨N, N', hN, hN', hCN, hxN, hNN⟩ := SeparatedNhds.of_isCompact_isCompact hCz
        isCompact_singleton (disjoint_singleton_right.2 h)
      obtain ⟨y, hy, hy'⟩ := (((hσ.near (hN.mem_nhdsSet.2 hCN)).filter_mono hGz).and
        (((continuous_snd.tendsto x).comp hGx).eventually (hN'.mem_nhds (hxN rfl)))).exists
      exact disjoint_left.1 hNN (hy 0 ⟨le_rfl, zero_le_one⟩) hy'

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (y : M) → TangentSpace (𝓡 3) y} {K : Type*} [Finite K] {w : K → Parametrisation M}

omit [CompactSpace u.Domain] [T1Space u.Domain] in
/-- A point of the closure of a part of a framed surface. -/
theorem IsFramedSurface.exists_of_mem_closure_image (hα : IsContactForm o α)
    (hu : IsFramedSurface α ψ u) {𝒞 : Set (Set M)}
    (hC : ∀ p ∈ u.punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, u.IsEnd α p σ C m) (hS : S ⊆ u.interior)
    (hx : x ∈ closure (Prod.map Real.toEReal id '' (u.map '' S))) :
    (∃ z ∈ closure S, z ∈ u.interior ∧ Prod.map Real.toEReal id (u.map z) = x) ∨
      (x.1 = ⊤ ∨ x.1 = ⊥) ∧ ∃ C ∈ 𝒞, x.2 ∈ C := by
  obtain ⟨-, _, _, hu, -⟩ := hu
  choose! σ C hC m hm using hC
  refine (EmbeddedContact.exists_of_mem_closure_image hu.continuousOn (fun p hp => ⟨?_, σ p,
    (hm p hp).tendsToEnd hα⟩) hS hx).imp_right fun h => ⟨h.1, ?_⟩
  · obtain ⟨-, γ, T, c, hγ, h, -⟩ := hm p hp
    exact h ▸ isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩
  · obtain ⟨p, hp, h⟩ := h.2
    exact ⟨C p, hC p hp, h⟩

/-- A point of the closure of framed surfaces lies on one of them or at an end of the line. -/
theorem exists_of_mem_compactImage (hα : IsContactForm o α) (hw : ∀ k, IsFramedSurface α ψ (w k))
    {𝒞 : Set (Set M)} (hC : ∀ k, ∀ p ∈ (w k).punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, (w k).IsEnd α p σ C m)
    (hx : x ∈ SeibergWitten.SpinorFlow.compactImage w) :
    (∃ k, ∃ z ∈ (w k).interior, Prod.map Real.toEReal id ((w k).map z) = x) ∨
      (x.1 = ⊤ ∨ x.1 = ⊥) ∧ ∃ C ∈ 𝒞, x.2 ∈ C := by
  rw [SeibergWitten.SpinorFlow.compactImage, closure_iUnion_of_finite] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  refine ((hw k).exists_of_mem_closure_image hα (hC k) subset_rfl hk).imp_left fun h => ?_
  obtain ⟨z, -, hz, h⟩ := h
  exact ⟨k, z, hz, h⟩

/-- The points of framed surfaces over points near `q` are near those over `q`. -/
theorem eventually_fibre_subset (hα : IsContactForm o α) (hw : ∀ k, IsFramedSurface α ψ (w k))
    {q : ℝ × M} {U : Set (Σ k, (w k).Domain)} (hU : U ∈ 𝓝ˢ (fibre w q)) :
    ∀ᶠ q' in 𝓝 q, fibre w q' ⊆ U := by
  have h1 (k : K) : ∀ᶠ q' in 𝓝 q, ∀ z ∈ (w k).interior, (w k).map z = q' → ⟨k, z⟩ ∈ U := by
    let S := {z ∈ (w k).interior | (⟨k, z⟩ : Σ k, (w k).Domain) ∉ interior U}
    have h2 : q ∉ closure ((w k).map '' S) := fun h => by
      have hc : Continuous (Prod.map Real.toEReal id : ℝ × M → EReal × M) :=
        continuous_coe_real_ereal.prodMap continuous_id
      have hC (p) (hp : p ∈ (w k).punctures) : ∃ σ, ∃ C ∈ univ, ∃ m, (w k).IsEnd α p σ C m :=
        let ⟨σ, C, m, h, _⟩ := (hw k).2.2.2.2 p hp
        ⟨σ, C, mem_univ C, m, h⟩
      rcases (hw k).exists_of_mem_closure_image hα hC (sep_subset _ _)
        (image_closure_subset_closure_image hc (mem_image_of_mem _ h)) with h | h
      · obtain ⟨z, hz, hzi, he⟩ := h
        have hq : (w k).map z = q := (EReal.coe_injective.prodMap Function.injective_id) he
        obtain ⟨z', hz', hS⟩ := mem_closure_iff.1 hz _ (isOpen_interior.preimage
          (continuous_sigmaMk (σ := fun k => (w k).Domain) (i := k)))
            (subset_interior_iff_mem_nhdsSet.2 hU (show ⟨k, z⟩ ∈ fibre w q from ⟨hzi, hq⟩))
        exact hS.2 hz'
      · exact h.1.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with q' hq' z hz he
    by_contra hzU
    exact hq' (subset_closure ⟨z, ⟨hz, fun h => hzU (interior_subset h)⟩, he⟩)
  filter_upwards [eventually_all.2 h1] with q' hq' r hr using hq' r.1 r.2 hr.1 hr.2

end EmbeddedContact
