import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport

/-!
# Boundary slopes under changes of the tube

A homeomorphism of exteriors that, on the boundary tori, keeps a slope carries a surface with
that boundary slope to another one.
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Canon

theorem IsEssentialSurface.image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {S : Set M} (h : IsEssentialSurface S) (e : M ≃ₜ N) : IsEssentialSurface (e '' S) := by
  have hc : ∀ x ∈ S, connectedComponentIn (e '' S) (e x) = e '' connectedComponentIn S x :=
    fun x hx => (e.image_connectedComponentIn hx).symm
  refine ⟨h.properlyEmbedded.image e, h.nonempty.image e, h.isPi1Injective.image e,
    h.isBoundaryIncompressible.image e, ?_, ?_, ?_, ?_⟩
  all_goals rintro _ ⟨x, hx, rfl⟩
  all_goals rw [hc x hx]
  · exact ⟨fun g => (h.not_projectivePlane x hx).false ((e.image _).trans g)⟩
  · rintro ⟨g⟩ hb
    refine h.sphere_not_boundsBall x hx ⟨(e.image _).trans g⟩ ?_
    simpa [← image_comp] using hb.image e.symm
  · rintro ⟨g⟩ f hf hfb hfc hb
    refine h.disc_not_boundsBall x hx ⟨(e.image _).trans g⟩ (e.symm ∘ f)
      (e.symm.isEmbedding.comp hf) ?_ ?_ ?_
    · rw [range_comp, ← image_manifoldBoundary (n := 3) e.symm]
      exact image_mono hfb
    · rw [image_comp, hfc, image_inter e.symm.injective, image_manifoldBoundary,
        ← image_comp, e.symm_comp_self, image_id]
    · have := hb.image e.symm
      rwa [image_union, ← image_comp, e.symm_comp_self, image_id, ← range_comp] at this
  · intro hs hd hp
    refine h.not_boundaryParallel x hx ⟨fun g => hs.false ((e.image _).symm.trans g)⟩
      ⟨fun g => hd.false ((e.image _).symm.trans g)⟩ ?_
    simpa [← image_comp] using hp.image e.symm

/-- An isotopy of the torus keeps the slopes of curves. -/
theorem Slope.IsRepresentedBy.image {s : Slope} {C : Set Torus} (h : s.IsRepresentedBy C)
    {ψ : Torus ≃ₜ Torus} (hψ : AreIsotopic (Homeomorph.refl Torus) ψ) :
    s.IsRepresentedBy (ψ '' C) := by
  obtain ⟨hC, rfl⟩ := h
  obtain ⟨c, hc, hr, hn⟩ := id hC
  refine ⟨⟨(ψ : C(Torus, Torus)).comp c, ψ.isEmbedding.comp hc, ?_, fun hnull => hn ?_⟩,
    (Quotient.sound (show AreAmbientIsotopic C (ψ '' C) from ⟨ψ, hψ, rfl⟩)).symm⟩
  · rw [ContinuousMap.coe_comp, range_comp, hr]
    rfl
  · have := hnull.comp_right (ψ.symm : C(Torus, Torus))
    rwa [show (ψ.symm : C(Torus, Torus)).comp ((ψ : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => ψ.symm_apply_apply _] at this

/-- The reversal of both factors of the torus keeps every slope `p / q`. -/
theorem Slope.IsRepresentedBy.inv {r : OnePoint ℚ} {C : Set Torus}
    (h : (Slope.ofRat r).IsRepresentedBy C) :
    (Slope.ofRat r).IsRepresentedBy (Homeomorph.inv Torus '' C) := by
  obtain ⟨p, q, hpq, hr⟩ : ∃ p q, ∃ hpq : IsCoprime p q, Slope.ofRat r = Slope.ofCoprime p q hpq := by
    cases r with
    | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
    | coe r => exact ⟨r.num, r.den, Rat.isCoprime_num_den r, rfl⟩
  rw [hr] at h ⊢
  obtain ⟨hC, e⟩ := h
  obtain ⟨c, hc, hcr, hn⟩ := id hC
  obtain ⟨φ, ⟨F, hF, hF0, hF1⟩, hφC⟩ :
      AreAmbientIsotopic C (range (torusCurve p q)) := Quotient.exact e
  let i := Homeomorph.inv Torus
  have hrange : i '' range (torusCurve p q) = range (torusCurve p q) := by
    rw [← range_comp, show i ∘ torusCurve p q = torusCurve p q ∘ fun z : Circle => z⁻¹ from
      funext fun z => by simp [i, torusCurve, inv_zpow], inv_surjective.range_comp]
  have hiso : AreAmbientIsotopic (i '' C) (range (torusCurve p q)) := by
    refine ⟨(i.trans φ).trans i, ⟨(((Homeomorph.refl I).prodCongr i).trans F).trans
      ((Homeomorph.refl I).prodCongr i), fun x => hF _, fun x => ?_, fun x => ?_⟩, ?_⟩
    · simp [hF0, i]
    · simp [hF1, i]
    · rw [← hrange, ← hφC, ← image_comp, ← image_comp]
      exact image_congr fun x _ => by simp [i]
  refine ⟨⟨(i : C(Torus, Torus)).comp c, i.isEmbedding.comp hc, ?_, fun hnull => hn ?_⟩,
    Quotient.sound hiso⟩
  · rw [ContinuousMap.coe_comp, range_comp, hcr]
    rfl
  · have := hnull.comp_right (i.symm : C(Torus, Torus))
    rwa [show (i.symm : C(Torus, Torus)).comp ((i : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => i.symm_apply_apply _] at this

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {τ : SolidTorus → X}
  {τ' : SolidTorus → Y}

/-- A homeomorphism of exteriors that carries the slope `s` on the boundary tori to `s'` carries
a surface of boundary slope `s` to one of boundary slope `s'`. -/
theorem HasBoundarySlope.image {hτ : IsTube τ} {S : Set (knotExterior τ)} {s s' : Slope}
    (h : HasBoundarySlope hτ S s) (hτ' : IsTube τ') (e : knotExterior τ ≃ₜ knotExterior τ')
    {ψ : Torus ≃ₜ Torus} (hψ : ∀ C, s.IsRepresentedBy C → s'.IsRepresentedBy (ψ '' C))
    (he : ∀ t, hτ'.isTubeFamily.boundaryTorus () (ψ t) =
      e (hτ.isTubeFamily.boundaryTorus () t)) :
    HasBoundarySlope hτ' (e '' S) s' where
  isEssentialSurface := h.isEssentialSurface.image e
  meets_torus := by
    obtain ⟨t, ht⟩ := h.meets_torus
    exact ⟨ψ t, _, ht, (he t).symm⟩
  isRepresentedBy := by
    have hpre : hτ'.isTubeFamily.boundaryTorus () ⁻¹' (e '' S) =
        ψ '' (hτ.isTubeFamily.boundaryTorus () ⁻¹' S) := by
      ext u
      obtain ⟨t, rfl⟩ := ψ.surjective u
      rw [mem_preimage, he, e.injective.mem_set_image, ψ.injective.mem_set_image, mem_preimage]
    rw [hpre]
    rintro _ ⟨t, ht, rfl⟩
    rw [← ψ.image_connectedComponentIn ht]
    exact hψ _ (h.isRepresentedBy t ht)
  isLocallyFlat := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hc, hcf⟩ := h.isLocallyFlat p hp
    refine ⟨e.symm.toOpenPartialHomeomorph.trans c, by simp [hc], fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image]
    simpa using hcf y (by simpa using hx)

end Canon

end
