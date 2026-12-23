import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Surgery does not see the directions of the components

Reversing components, with the tubes turned over, gives the same surgery with the same integers.
Hence presentations may be moved along unoriented isotopies, or read with oriented ones.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The identity or the symmetry `(t, z) ↦ (-t, z̄)` of the open solid torus. -/
def solidFlip (b : Bool) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  if b then (ContinuousLinearEquiv.neg ℝ).prodCongr Complex.conjCLE else .refl ℝ _

lemma solidFlip_polar (b : Bool) (t r u : ℝ) :
    solidFlip b (t, r * unitPoint u) =
      (if b then -t else t, r * unitPoint (if b then -u else u)) := by
  cases b <;> simp [solidFlip, unitPoint, ← Complex.exp_conj, Complex.conj_ofNat, Complex.exp_neg]

lemma solidFlip_zero (b : Bool) (t : ℝ) : solidFlip b (t, 0) = (if b then -t else t, 0) := by
  cases b <;> simp [solidFlip]

lemma periodic_comp_solidFlip {X : Type*} {g : ℝ × ℂ → X}
    (hg : ∀ t z, g (t + 1, z) = g (t, z)) (b : Bool) (t : ℝ) (z : ℂ) :
    g (solidFlip b (t + 1, z)) = g (solidFlip b (t, z)) := by
  cases b
  · simpa [solidFlip] using hg t z
  · simpa [solidFlip] using (hg (-(t + 1)) (starRingEnd ℂ z)).symm

namespace Link

variable {L : Link}

lemma image_reverseComponents_eq (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).image = L.image := by
  show ⋃ i : Fin L.numComponents, range (fun t => if r i then L.curve i (-t) else L.curve i t) =
    ⋃ i, range (L.curve i)
  refine iUnion_congr fun i => ?_
  cases r i
  · rfl
  · exact neg_surjective.range_comp (L.curve i)

/-- Reversing components turns the tubes of a gluing over, keeps its exterior map and runs the new
cores backwards along the reversed components. -/
theorem IsSurgeryGluing.exists_reverseComponents {f : Fin L.numComponents → ℤ}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (hg : L.IsSurgeryGluing o τ ψ σ)
    (hf : L.HasTubeFramings τ f) (r : Fin L.numComponents → Bool) :
    ∃ τ' σ', (L.reverseComponents r).HasTubeFramings τ' f ∧
      (L.reverseComponents r).IsSurgeryGluing o τ' ψ σ' ∧
      ∀ (i : Fin L.numComponents) t, σ' i (t, 0) = σ i (if r i then -t else t, 0) := by
  have hτ := hg.tubes
  have himg : (L.reverseComponents r).sphereImage = L.sphereImage := by
    simp only [sphereImage, image_reverseComponents_eq]
  have hτ' : (L.reverseComponents r).IsOpenTubeFamily
      fun (i : Fin L.numComponents) => τ i ∘ solidFlip (r i) :=
    { smooth := fun i => (hτ.smooth i).comp (solidFlip (r i)).contDiff
      periodic := fun i => periodic_comp_solidFlip (hτ.periodic i) (r i)
      deriv_bijective := fun i p => by
        rw [((hτ.smooth i).differentiable (by simp) _).hasFDerivAt.comp p
          (solidFlip (r i)).hasFDerivAt |>.fderiv]
        exact (hτ.deriv_bijective i _).comp (solidFlip (r i)).bijective
      eq_imp := fun i j p q e => by
        obtain ⟨hij, hz, k, hk⟩ := hτ.eq_imp i j _ _ e
        refine ⟨hij, ?_⟩
        subst hij
        cases hb : r i <;> simp [solidFlip, hb] at hz hk
        · exact ⟨hz, k, hk⟩
        · exact ⟨(starRingEnd ℂ).injective hz, -k, by push_cast; linarith⟩
      core := fun (i : Fin L.numComponents) t => by
        show τ i (solidFlip (r i) (t, 0)) = if r i then L.curve i (-t) else L.curve i t
        rw [solidFlip_zero, hτ.core]
        cases r i <;> rfl }
  refine ⟨fun (i : Fin L.numComponents) => τ i ∘ solidFlip (r i),
    fun (i : Fin L.numComponents) => σ i ∘ solidFlip (r i), ⟨?_, ?_⟩, ?_,
    fun i t => congrArg (σ i) (solidFlip_zero (r i) t)⟩
  · exact hτ'
  · intro (i : Fin L.numComponents)
    show ∃ h : AreDisjointLoops (fun t => if r i then L.curve i (-t) else L.curve i t)
      (fun t => τ i (solidFlip (r i) (t, 1))), Canon.linkingNumber h = f i
    obtain ⟨hd, hl⟩ := hf.2 i
    cases r i
    · exact ⟨hd, hl⟩
    · have e : (fun t => τ i (solidFlip true (t, 1))) = fun t => τ i (-t, 1) := by
        simp [solidFlip]
      have hd' : AreDisjointLoops (fun t => L.curve i (-t)) (fun t => τ i (-t, 1)) :=
        (hd.comp_neg_right.symm.comp_neg_right).symm
      simp only [if_true, e]
      refine ⟨hd', ?_⟩
      rw [← hl]
      exact congrArg round hd.gaussLinkingIntegral_comp_neg
  · exact
    { tubes := hτ'
      exterior_localDiffeomorph := fun q hq => hg.exterior_localDiffeomorph q (himg ▸ hq)
      exterior_injective := himg ▸ hg.exterior_injective
      exterior_oriented := fun x hx =>
        hg.exterior_oriented x (image_reverseComponents_eq r ▸ hx)
      solid_localDiffeomorph := fun i p =>
        ((solidFlip (r i)).toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := M)
          (hg.solid_localDiffeomorph i (solidFlip (r i) p))
      solid_periodic := fun i => periodic_comp_solidFlip (hg.solid_periodic i) (r i)
      gluing := fun (i : Fin L.numComponents) t u ρ hρ => by
        show σ i (solidFlip (r i) _) = ψ (toSphereThree (τ i (solidFlip (r i) _)))
        rw [solidFlip_polar, solidFlip_polar, hg.gluing _ _ _ _ hρ]
      core_eq_imp := fun (i : Fin L.numComponents) j s t e => by
        simp only [Function.comp_apply, solidFlip_zero] at e
        obtain ⟨hij, k, hk⟩ := hg.core_eq_imp i j _ _ e
        refine ⟨hij, ?_⟩
        subst hij
        cases hb : r i <;> simp [hb] at hk
        · exact ⟨k, hk⟩
        · exact ⟨-k, by push_cast; linarith⟩
      core_notMem := fun (i : Fin L.numComponents) t => by
        show σ i (solidFlip (r i) (t, 0)) ∉ _
        rw [himg, solidFlip_zero]
        exact hg.core_notMem i _
      cover := fun x => by
        rw [himg]
        refine (hg.cover x).imp id fun ⟨i, t, ht⟩ => ⟨i, if r i then -t else t, ?_⟩
        show σ i (solidFlip (r i) (_, 0)) = x
        rw [solidFlip_zero, ← ht]
        cases r i <;> simp }

/-- Reversing components turns the tubes of a gluing over and keeps its exterior map. -/
theorem IsSurgeryGluing.reverseComponents {f : Fin L.numComponents → ℤ}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (hg : L.IsSurgeryGluing o τ ψ σ)
    (hf : L.HasTubeFramings τ f) (r : Fin L.numComponents → Bool) :
    ∃ τ' σ', (L.reverseComponents r).HasTubeFramings τ' f ∧
      (L.reverseComponents r).IsSurgeryGluing o τ' ψ σ' :=
  let ⟨τ', σ', hf', hg', _⟩ := hg.exists_reverseComponents hf r
  ⟨τ', σ', hf', hg'⟩

/-- Surgery with the same integers gives the same manifold when components are reversed. -/
theorem IsIntegralSurgery.reverseComponents {f : Fin L.numComponents → ℤ}
    (h : L.IsIntegralSurgery f o) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).IsIntegralSurgery f o :=
  let ⟨_, ψ, _, hf, hg⟩ := h
  let ⟨τ', σ', hf', hg'⟩ := hg.reverseComponents hf r
  ⟨τ', ψ, σ', hf', hg'⟩

end Link

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- Unoriented isotopic framed links present the same manifolds. -/
theorem IsSurgeryPresentation.of_isIsotopicUnoriented (h : L'.IsSurgeryPresentation o)
    (hL : L.IsIsotopicUnoriented L') : L.IsSurgeryPresentation o := by
  obtain ⟨K, hK, hs⟩ := h
  exact ⟨K, hL.trans hK, hs⟩

/-- Reversing components gives a presentation of the same manifold. -/
theorem IsSurgeryPresentation.reverseComponents (h : L.IsSurgeryPresentation o)
    (r : Fin L.numComponents → Bool) : (L.reverseComponents r).IsSurgeryPresentation o :=
  h.of_isIsotopicUnoriented (L.isIsotopicUnoriented_reverseComponents r).symm

/-- A presentation may be read with isotopies that respect the directions. -/
theorem isSurgeryPresentation_iff_exists_isIsotopic : L.IsSurgeryPresentation o ↔
    ∃ K : SpatialFramedLink, L.IsIsotopic K ∧ K.toLink.IsIntegralSurgery K.framingNumber o := by
  refine ⟨fun ⟨K, ⟨r, hr⟩, hs⟩ => ?_, fun ⟨K, hK, hs⟩ => ⟨K, hK.isIsotopicUnoriented, hs⟩⟩
  obtain ⟨e, he⟩ := hr.reverseComponents_comp
  have h1 := he fun j => r (e.symm j)
  erw [reverseComponents_reverseComponents] at h1
  have hf : (fun i : Fin L.numComponents => r i ^^ ((fun j => r (e.symm j)) ∘ e) i) =
      fun _ => false :=
    funext fun i => show (r i ^^ r (e.symm (e i))) = false by
      erw [e.symm_apply_apply]; exact Bool.xor_self _
  erw [hf, reverseComponents_false] at h1
  refine ⟨_, h1, ?_⟩
  have h2 := hs.reverseComponents fun j => r (e.symm j)
  rwa [show (K.reverseComponents fun j => r (e.symm j)).framingNumber = K.framingNumber from
    funext (K.framingNumber_reverseComponents _)]

end SpatialFramedLink

end Canon
