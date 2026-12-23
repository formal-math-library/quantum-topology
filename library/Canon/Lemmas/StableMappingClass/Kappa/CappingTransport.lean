/-
The kappa classes of two cappings that differ by a diffeomorphism.
-/
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Powers
import Canon.Lemmas.StableMappingClass.Examples.CappedPushes
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.ExtensionClass.Transport
import Canon.Lemmas.StableMappingClass.Kappa.BundleTransport
import Canon.Lemmas.StableMappingClass.Kappa.Integral
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.StableMappingClass.Kappa

/-!
# Cappings that differ by a diffeomorphism have the same kappa classes

Let `h` be an orientation-preserving diffeomorphism of two capped surfaces which carries one
gluing to the other, up to a diffeomorphism `k` of the surface, and one marked point to the
other.  Conjugation by `h`, followed by that by the capped class of `k`, identifies the mapping
class groups of the capped surfaces compatibly with capping and forgetting, so it maps one universal bundle to the other
over the identity of the base and carries one vertical Euler class to the other.  As a bundle has
only one class of each degree, the classes of the two cappings are equal.

## Main results

* `StableMappingClass.exists_pointedModEquiv`: mapping classes of pointed surfaces along a
  diffeomorphism.
* `StableMappingClass.IsVerticalEulerClass.unique`: there is one vertical Euler class.
* `StableMappingClass.IsKappaClassOfBundle.eq_of_diffeomorph`: the classes of two cappings that
  differ by a diffeomorphism are equal.
-/

open Set Function groupCohomology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- Pulling back three times along maps that compose to one is pulling back along it. -/
private theorem map_map_map {k G G₁ G₂ K : Type} [CommRing k] [Group G] [Group G₁] [Group G₂]
    [Group K] {n : ℕ} (ψ : G →* G₁) (p : G₁ →* G₂) (f : G₂ →* K) (q : G →* K)
    (h : ∀ u, f (p (ψ u)) = q u) (a : groupCohomology (Rep.trivial k K k) n) :
    groupCohomology.map ψ (𝟙 (Rep.trivial k G k)) n (groupCohomology.map p
        (𝟙 (Rep.trivial k G₁ k)) n (groupCohomology.map f (𝟙 (Rep.trivial k G₂ k)) n a)) =
      groupCohomology.map q (𝟙 (Rep.trivial k G k)) n a := by
  obtain rfl : q = f.comp (p.comp ψ) := MonoidHom.ext fun u => (h u).symm
  exact (map_hom_comp ψ p _).trans (map_hom_comp _ f a)

section Conjugation

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] {oA : Manifold.Orientation (𝓡 2) A} {oB : Manifold.Orientation (𝓡 2) B}

/-- Conjugation by an orientation-preserving diffeomorphism that carries `a` to `b` carries the
diffeomorphisms of `(A, a)` to those of `(B, b)`. -/
theorem conjHomeo_mem_diffeoGroup_singleton (h : A ≃ₜ B) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm) (ho : oA.Preserves oB h) {a : A} {b : B}
    (hab : h a = b) {f : A ≃ₜ A} (hf : f ∈ Surface.diffeoGroup oA ({a} : Set A)) :
    Surface.conjHomeo h.symm f ∈ Surface.diffeoGroup oB ({b} : Set B) := by
  refine ⟨(Surface.conjHomeo_mem_diffeoGroup (⟨h.toEquiv, hs, hs'⟩ : A ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B).symm
    (Surface.preserves_diffeomorph_symm _ ho) (diffeoGroup_le_empty oA {a} hf)).1, ?_⟩
  have hfa : f a = a := by simpa using (show f '' {a} = {a} from hf.2)
  change (Surface.conjHomeo h.symm f : B → B) '' {b} = {b}
  simp [Surface.conjHomeo_apply, ← hab, hfa]

/-- Conjugation by an orientation-preserving diffeomorphism that carries `a` to `b` induces a
homomorphism of the mapping classes of `(A, a)` to those of `(B, b)`, which keeps what is trivial
without the marked point. -/
theorem exists_pointedModHom (h : A ≃ₜ B) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm) (ho : oA.Preserves oB h) {a : A} {b : B}
    (hab : h a = b) :
    ∃ F : Surface.Mod oA ({a} : Set A) →* Surface.Mod oB ({b} : Set B),
      (∀ (f : Surface.diffeoGroup oA ({a} : Set A)) (g : Surface.diffeoGroup oB ({b} : Set B)),
        (∀ y, (g : B ≃ₜ B) y = h ((f : A ≃ₜ A) (h.symm y))) →
          F (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      ∀ ψ, forgetMarked oA {a} ψ = 1 → forgetMarked oB {b} (F ψ) = 1 := by
  subst hab
  let Φ : A ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B := ⟨h.toEquiv, hs, hs'⟩
  have hΦ : oA.Preserves oB Φ := ho
  have hmem : ∀ {f : A ≃ₜ A}, f ∈ Surface.diffeoGroup oA (∅ : Set A) →
      Surface.conjHomeo h.symm f ∈ Surface.diffeoGroup oB (∅ : Set B) := fun {f} hf =>
    Surface.conjHomeo_mem_diffeoGroup Φ.symm (Surface.preserves_diffeomorph_symm Φ hΦ) hf
  have hmem' : ∀ {f : A ≃ₜ A}, f ∈ Surface.diffeoGroup oA ({a} : Set A) →
      Surface.conjHomeo h.symm f ∈ Surface.diffeoGroup oB ({h a} : Set B) := fun {f} hf =>
    conjHomeo_mem_diffeoGroup_singleton h hs hs' ho rfl hf
  have hiso : ∀ {P : Set A} {Q : Set B},
      (∀ {f : A ≃ₜ A}, f ∈ Surface.diffeoGroup oA P →
        Surface.conjHomeo h.symm f ∈ Surface.diffeoGroup oB Q) →
      ∀ {f : A ≃ₜ A},
        Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup oA P) f 1 →
          Surface.SmoothIsotopicThrough (𝓡 2) (Surface.diffeoGroup oB Q)
            (Surface.conjHomeo h.symm f) 1 := by
    rintro P Q hPQ f ⟨G, hG, hGs, rfl, hG1⟩
    refine ⟨fun t => Surface.conjHomeo h.symm (G t), fun t => hPQ (hG t), ?_, rfl,
      (congrArg (Surface.conjHomeo h.symm) hG1).trans (map_one _)⟩
    exact hs.comp (hGs.comp (contMDiff_fst.prodMk (hs'.comp contMDiff_snd)))
  let c : Surface.diffeoGroup oA ({a} : Set A) →* Surface.diffeoGroup oB ({h a} : Set B) :=
    ((Surface.conjHomeo h.symm).comp (Surface.diffeoGroup oA ({a} : Set A)).subtype).codRestrict _
      fun f => hmem' f.2
  refine ⟨QuotientGroup.map _ _ c fun f hf => hiso hmem' hf, fun f g hfg => ?_, fun ψ hψ => ?_⟩
  · exact congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun y => (hfg y).symm))
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ψ
    exact (QuotientGroup.eq_one_iff _).2 (hiso hmem ((QuotientGroup.eq_one_iff _).1 hψ))

/-- An orientation-preserving diffeomorphism identifies the mapping class groups of pointed
surfaces, compatibly with forgetting the point. -/
theorem exists_pointedModEquiv (h : A ≃ₜ B) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm) (ho : oA.Preserves oB h) {a : A} {b : B}
    (hab : h a = b) :
    ∃ F : Surface.Mod oA ({a} : Set A) ≃* Surface.Mod oB ({b} : Set B),
      (∀ (f : Surface.diffeoGroup oA ({a} : Set A)) (g : Surface.diffeoGroup oB ({b} : Set B)),
        (∀ y, (g : B ≃ₜ B) y = h ((f : A ≃ₜ A) (h.symm y))) →
          F (QuotientGroup.mk f) = QuotientGroup.mk g) ∧
      ∀ ψ, forgetMarked oA {a} ψ = 1 → forgetMarked oB {b} (F ψ) = 1 := by
  obtain ⟨F, hF, hF₁⟩ := exists_pointedModHom h hs hs' ho hab
  obtain ⟨G, hG, -⟩ := exists_pointedModHom h.symm hs' hs
    (Surface.preserves_diffeomorph_symm ⟨h.toEquiv, hs, hs'⟩ ho)
    (show h.symm b = a by rw [← hab, h.symm_apply_apply])
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩, hF, hF₁⟩
  · refine LeftInverse.injective (g := G) fun ψ => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ψ
    rw [hF f ⟨_, conjHomeo_mem_diffeoGroup_singleton h hs hs' ho hab f.2⟩ fun y => rfl]
    exact hG _ f fun y => by simp [Surface.conjHomeo_apply]
  · intro χ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective χ
    have hd := conjHomeo_mem_diffeoGroup_singleton h.symm hs' hs
      (Surface.preserves_diffeomorph_symm ⟨h.toEquiv, hs, hs'⟩ ho)
      (show h.symm b = a by rw [← hab, h.symm_apply_apply]) g.2
    exact ⟨QuotientGroup.mk ⟨_, hd⟩, hF _ g fun y => by simp [Surface.conjHomeo_apply]⟩

end Conjugation

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ}
  {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {x : A}

/-- For a surface with one boundary circle and genus at least one there is at most one vertical
Euler class of a capping: two left twists generating one kernel are equal. -/
theorem IsVerticalEulerClass.unique {oA : Manifold.Orientation (𝓡 2) A}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod oA ({x} : Set A)}
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    {ev ev' : groupCohomology (Rep.trivial ℚ (bundleGroup o oA x cap) ℚ) 2}
    (h : IsVerticalEulerClass o oA x cap ev) (h' : IsVerticalEulerClass o oA x cap ev') :
    ev = ev' := by
  obtain ⟨-, t, c, hl, hc, rfl⟩ := h
  obtain ⟨-, t', c', hl', hc', rfl⟩ := h'
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1
    (hc.2.2.2.1 ▸ hc'.2.2.2.1 ▸ Subgroup.mem_zpowers t' : t' ∈ Subgroup.zpowers t)
  obtain rfl := hl.eq_one_of_zpow hS hg hl'
  rw [zpow_one] at hc'
  rw [hc.unique hc']

/-- **Cappings that differ by a diffeomorphism have the same classes.**  If the diffeomorphism `h`
carries the marked point `x` to `x'` and the gluing `e` to `e'`, up to a diffeomorphism `k` of
`S`, then for genus at least two a class of the first capping and one of the second are equal. -/
theorem IsKappaClassOfBundle.eq_of_diffeomorph (hS : Surface.IsOfType S g 1 0)
    {Sg : Surface.ClosedOriented A g}
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set A)}
    {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    [IsManifold (𝓡 2) ∞ B] {Sg' : Surface.ClosedOriented B g} {x' : B}
    {cap' : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg'.orientation ({x'} : Set B)}
    {e : S → A} {e' : S → B} (hcap : IsPointedExtensionHom o Sg.orientation x cap e)
    (hcap' : IsPointedExtensionHom o Sg'.orientation x' cap' e')
    (h : A ≃ₜ B) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h) (hs' : ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm)
    (ho : Sg.orientation.Preserves Sg'.orientation h) (hx : h x = x')
    (k : Surface.diffeoGroup o (∅ : Set S))
    (he : ∀ p, h (e p) = e' ((k : S ≃ₜ S) p))
    {κ κ' : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (hκ : IsKappaClassOfBundle o Sg x cap i κ)
    (hκ' : IsKappaClassOfBundle o Sg' x' cap' i κ') : κ = κ' := by
  have := hS.t2Space
  have := hS.compactSpace
  have := Sg'.isOfType.t2Space
  have := Sg'.isOfType.compactSpace
  obtain ⟨F₀, hF, hF₀⟩ := exists_pointedModEquiv h hs hs' ho hx
  have hconj : ∀ φ, cap' (QuotientGroup.mk k * φ * (QuotientGroup.mk k)⁻¹) = F₀ (cap φ) := by
    intro φ
    obtain ⟨f, f', hf, hf', hfe, hfo⟩ := (hcap φ _).1 rfl
    obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Surface.diffeoGroup Sg'.orientation ({x'} : Set B),
        ∀ y, (f₁ : B ≃ₜ B) y = h ((f' : A ≃ₜ A) (h.symm y)) :=
      ⟨⟨_, conjHomeo_mem_diffeoGroup_singleton h hs hs' ho hx f'.2⟩, fun y => rfl⟩
    refine (hcap' _ _).2 ⟨k * f * k⁻¹, f₁, ?_, ?_, fun p => ?_, fun q hq => ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf]
    · rw [← hf', hF f' f₁ hf₁]
    · obtain ⟨p, rfl⟩ := (k : S ≃ₜ S).surjective p
      rw [hf₁, ← he, h.symm_apply_apply, hfe, he]
      change e' _ = e' ((k : S ≃ₜ S) ((f : S ≃ₜ S) ((k : S ≃ₜ S).symm ((k : S ≃ₜ S) p))))
      rw [Homeomorph.symm_apply_apply]
    · rw [hf₁, hfo, h.apply_symm_apply]
      rintro ⟨p, hp⟩
      exact hq ⟨(k : S ≃ₜ S) p, by rw [← he, hp, h.apply_symm_apply]⟩
  let F : Surface.Mod Sg.orientation ({x} : Set A) ≃* Surface.Mod Sg'.orientation ({x'} : Set B) :=
    F₀.trans (MulAut.conj (cap' (QuotientGroup.mk k))⁻¹)
  have hcomp : ∀ φ, cap' φ = F (cap φ) := fun φ => by
    simp [F, ← hconj, map_mul, map_inv, mul_assoc]
  have hF₁ : ∀ ψ, forgetMarked Sg.orientation {x} ψ = 1 →
      forgetMarked Sg'.orientation {x'} (F ψ) = 1 := fun ψ hψ => by
    simp [F, hF₀ ψ hψ]
  obtain ⟨-, -, -, -, ev, hev, r, ⟨hg, rfl⟩, T, hv, -, -, hT⟩ := hκ
  obtain ⟨e₁, he₁, hx₁, hcap₁, ev₁, hev₁, r₁, ⟨-, rfl⟩, T₁, hv₁, -, -, hT₁⟩ := hκ'
  obtain ⟨-, t, c, ht, hc, rfl⟩ := hev
  let c' : groupCohomology (Rep.trivial ℚ (Surface.Mod Sg'.orientation ({x'} : Set B)) ℚ) 2 :=
    groupCohomology.map F.symm.toMonoidHom (𝟙 _) 2 c
  have hc' : IsExtensionClass cap' t c' :=
    hc.map_mulEquiv (MulEquiv.refl _) F hcomp
  obtain rfl := hev₁.unique hS (by omega) ⟨⟨e₁, he₁, hx₁, hcap₁⟩, t, c', ht, hc', rfl⟩
  let Ψ : bundleGroup o Sg.orientation x cap →* bundleGroup o Sg'.orientation x' cap' :=
    (((MonoidHom.fst _ _).prod (F.toMonoidHom.comp (MonoidHom.snd _ _))).comp
      (bundleGroup o Sg.orientation x cap).subtype).codRestrict _ fun u => by
      change forgetMarked _ _ (cap' u.1.1) = forgetMarked _ _ (F u.1.2)
      have hu : forgetMarked _ _ (cap u.1.1) = forgetMarked _ _ u.1.2 := u.2
      have h1 := hF₁ (cap u.1.1 * u.1.2⁻¹) (by rw [map_mul, map_inv, hu, mul_inv_cancel])
      rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at h1
      rw [hcomp, h1]
  have hback : groupCohomology.map Ψ (𝟙 _) 2 (groupCohomology.map
      (bundlePoint o Sg'.orientation x' cap') (𝟙 _) 2 c') =
      groupCohomology.map (bundlePoint o Sg.orientation x cap) (𝟙 _) 2 c := by
    exact map_map_map Ψ _ _ _ (fun u => F.symm_apply_apply _) c
  have hK : IsKappaIntegral (bundleProj o Sg'.orientation x' cap')
      (groupCohomology.map (bundlePoint o Sg'.orientation x' cap') (𝟙 _) 2 c') g i κ :=
    IsKappaIntegral.push (ψ := Ψ) rfl (hback ▸ ⟨T, hv, hT⟩)
  obtain ⟨-, -, -, -, ι, -, -, -, -, -, -, -, -, -, -, hrange, hinj⟩ :=
    CappedPushes.exists_fibre hS Sg'.isOfType (by omega) he₁ hx₁ hcap₁ ht hc'.1 hc'.2.2.2.1
  have hne : (2 - 2 * (g : ℚ)) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  exact (existsUnique_isKappaIntegral (fun φ => ⟨⟨(φ, cap' φ), rfl⟩, rfl⟩) (by omega)
    ((MonoidHom.ofInjective (hinj hg)).trans (MulEquiv.subgroupCongr hrange))
    ⟨_, _, hne, hv₁⟩ i).unique hK ⟨T₁, hv₁, hT₁⟩

end StableMappingClass
