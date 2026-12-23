import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Isotopy

/-!
# Isotopies of the beta circles keep the manifold

An isotopy of the surface of a diagram extends at its end over the handlebody of the beta circles,
where it carries slabs to slabs. So the diagram of the pushed circles defines the same manifold.

## Main results

* `Floer.Heegaard.BoundsDiscSystem.of_homeomorph`;
* `Floer.Heegaard.PointedHeegaardDiagram.DefinesManifold.of_push`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A homeomorphism of the body keeping its boundary carries a disc system to one of the carried
curves. -/
theorem BoundsDiscSystem.of_homeomorph {m : ℕ} {V F : Set M} {c c' : Fin m → Set M}
    (hV : BoundsDiscSystem V F c) (h : V ≃ₜ V) (hF : ∀ v, (h v : M) ∈ F ↔ (v : M) ∈ F)
    (hc : ∀ i, Subtype.val '' (h '' (Subtype.val ⁻¹' c i)) = c' i) :
    BoundsDiscSystem V F c' := by
  classical
  obtain ⟨e, he, hdisj, hball⟩ := hV
  let f : M → M := fun x => if hx : x ∈ V then h ⟨x, hx⟩ else x
  let f' : M → M := fun x => if hx : x ∈ V then h.symm ⟨x, hx⟩ else x
  have hfv : ∀ v : V, f v = h v := fun v => dif_pos v.2
  have hfc : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict, show V.domRestrict f = fun v => (h v : M) from
      funext hfv]
    exact continuous_subtype_val.comp h.continuous
  have hf'c : ContinuousOn f' V := by
    rw [continuousOn_iff_continuous_domRestrict,
      show V.domRestrict f' = fun v => (h.symm v : M) from funext fun v => dif_pos v.2]
    exact continuous_subtype_val.comp h.symm.continuous
  have hmaps : ∀ x ∈ V, f x ∈ V := fun x hx => by rw [hfv ⟨x, hx⟩]; exact (h _).2
  have hleft : ∀ x ∈ V, f' (f x) = x := fun x hx => by
    simp only [f', dif_pos (hmaps x hx)]
    simp [f, dif_pos hx]
  have hright : ∀ y ∈ V, ∃ x ∈ V, f x = y := fun y hy =>
    ⟨h.symm ⟨y, hy⟩, (h.symm ⟨y, hy⟩).2, by rw [hfv, h.apply_symm_apply]⟩
  have hinj : InjOn f V := fun x hx y hy hxy => by rw [← hleft x hx, ← hleft y hy, hxy]
  have hsub : ∀ i w, e i w ∈ V := fun i w => (he i).2.1 (mem_range_self w)
  refine ⟨fun i => f ∘ e i, fun i => ⟨?_, range_subset_iff.2 fun w => hmaps _ (hsub i w),
    fun w => ?_, ?_⟩, fun i j hij => ?_, ?_⟩
  · exact (((hfc.comp_continuous (he i).1.continuous (hsub i))).isClosedEmbedding fun w w' hw =>
      (he i).1.injective (hinj (hsub i w) (hsub i w') hw)).isEmbedding
  · show f (e i w) ∈ F ↔ _
    rw [hfv ⟨_, hsub i w⟩, hF]
    exact (he i).2.2.1 w
  · show _ = c' i
    rw [← hc i, image_comp, (he i).2.2.2]
    have hcV : c i ⊆ V := (he i).2.2.2 ▸ (image_subset_range _ _).trans (he i).2.1
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h ⟨x, hcV hx⟩, ⟨⟨x, hcV hx⟩, hx, rfl⟩, (hfv ⟨x, hcV hx⟩).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, hfv v⟩
  · simp only [onFun, range_comp]
    refine disjoint_left.2 fun x ⟨a, ⟨w, hw⟩, ha⟩ ⟨b, ⟨w', hw'⟩, hb⟩ => ?_
    subst hw hw'
    exact disjoint_left.1 (hdisj hij) (mem_range_self w)
      ⟨w', hinj (hsub j w') (hsub i w) (hb.trans ha.symm)⟩
  · intro z hz
    change z ∈ slabComplement (fun i => f ∘ e i) V at hz
    show Nonempty (connectedComponentIn (slabComplement (fun i => f ∘ e i) V) z ≃ₜ _)
    have hset : slabComplement (fun i => f ∘ e i) V = f '' slabComplement e V := by
      ext y
      simp only [slabComplement, slabInterior, mem_sdiff, mem_iUnion, mem_image, comp_apply]
      constructor
      · rintro ⟨hy, hn⟩
        obtain ⟨x, hx, rfl⟩ := hright y hy
        exact ⟨x, ⟨hx, fun ⟨i, w, hw, e'⟩ => hn ⟨i, w, hw, congrArg f e'⟩⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
        exact ⟨hmaps x hx, fun ⟨i, w, hw, e'⟩ => hn ⟨i, w, hw, hinj (hsub i w) hx e'⟩⟩
    rw [hset] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    have hK : slabComplement e V ⊆ V := sdiff_subset
    obtain ⟨φ⟩ := hball x hx
    have heq : connectedComponentIn (f '' slabComplement e V) (f x) =
        f '' connectedComponentIn (slabComplement e V) x := by
      refine subset_antisymm ?_ ((hfc.mono hK).image_connectedComponentIn_subset hx)
      have h' := (hf'c.mono (image_subset_iff.2 fun y hy => hmaps y (hK hy))
        ).image_connectedComponentIn_subset (mem_image_of_mem f hx)
      rw [image_image, show (fun y => f' (f y)) '' slabComplement e V = slabComplement e V from
        (image_congr fun y hy => hleft y (hK hy)).trans (image_id' _), hleft x (hK hx)] at h'
      intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := connectedComponentIn_subset _ _ hy
      exact ⟨y₀, hleft y₀ (hK hy₀) ▸ h' (mem_image_of_mem f' hy), rfl⟩
    set C := connectedComponentIn (slabComplement e V) x
    have hCV : C ⊆ V := (connectedComponentIn_subset _ _).trans hK
    have : CompactSpace C := φ.symm.compactSpace
    have hC := ((hfc.mono hCV).domRestrict.isClosedEmbedding
      fun a b hab => Subtype.ext (hinj (hCV a.2) (hCV b.2) hab)).isEmbedding.toHomeomorph
    rw [range_domRestrict] at hC
    exact ⟨((Homeomorph.setCongr heq).trans hC.symm).trans φ⟩

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- Pushing the beta circles by an isotopy of the surface keeps the manifold. -/
theorem DefinesManifold.of_push {H H' : PointedHeegaardDiagram} (hM : H.DefinesManifold M)
    {Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface}
    (hΦ : Continuous fun p : ℝ × H.surface => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    {d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (hα : d.alpha = H.curves.alpha) (hβ : ∀ i, d.beta i = Φ 1 '' H.curves.beta i)
    (hc : H.IsCurveChange d H') : H'.DefinesManifold M := by
  obtain ⟨ι, U, V, hι, hs, hr, hU, hV⟩ := hM
  let σ : H.surface ≃ₜ ↥(U ∩ V) := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hσ : ∀ y, ((σ y : ↥(U ∩ V)) : M) = ι y := fun _ => rfl
  obtain ⟨h, hmem, hval⟩ := hs.isHandlebody_right.exists_homeomorph_eq_of_isotopy
    hs.inter_eq_boundary_right (Φ := fun t x => σ (Φ t (σ.symm x)))
    (σ.continuous.comp (hΦ.comp (continuous_fst.prodMk (σ.symm.continuous.comp continuous_snd))))
    (fun t => σ.bijective.comp ((Φ t).bijective.comp σ.symm.bijective))
    (funext fun x => by simp [h0])
  have hV' : BoundsDiscSystem V (U ∩ V) fun i => ι '' d.beta i := by
    refine hV.of_homeomorph h hmem fun i => ?_
    rw [hβ, image_image, image_image]
    have hb : ∀ y, ι y ∈ V := fun y => (hr.le (mem_range_self y)).2
    have hh : ∀ y, (h ⟨ι y, hb y⟩ : M) = ι (Φ 1 y) := fun y => by
      rw [hval ⟨ι y, hb y⟩ (hr.le (mem_range_self y)),
        show (⟨ι y, hr.le (mem_range_self y)⟩ : ↥(U ∩ V)) = σ y from Subtype.ext (hσ y).symm,
        σ.symm_apply_apply, hσ]
    ext x
    constructor
    · rintro ⟨v, ⟨y, hy, e⟩, rfl⟩
      exact ⟨y, hy, by rw [show v = ⟨ι y, hb y⟩ from Subtype.ext e.symm]; exact (hh y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨ι y, hb y⟩, ⟨y, hy, rfl⟩, hh y⟩
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hc
  refine ⟨ι, U, V, hι, hs, hr, ?_, hV'⟩
  show BoundsDiscSystem U (U ∩ V) fun i => ι '' d.alpha i
  rwa [hα]

end PointedHeegaardDiagram

end Canon.Floer.Heegaard
