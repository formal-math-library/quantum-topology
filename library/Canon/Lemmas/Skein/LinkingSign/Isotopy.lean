/-
Linking transports and the push-off sign along isotopies of framed links.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Links
import Canon.Lemmas.Skein.IsotopyExtension.Stages
import Canon.Lemmas.Skein.LinkingSign.Carry

/-!
# The push-off sign along an isotopy

An isotopy of bands in a Hausdorff three-manifold is induced by an ambient isotopy (isotopy
extension), so its two ends are matched, point by point of the closed strips, by a
diffeomorphism of the manifold.  The diffeomorphism carries the linking transports of the first
end to those of the second, with the same push-off sign, and null-homologous centre lines to
null-homologous centre lines.  Isotopic framed links are joined by one isotopy of bands, which
starts at any family of bands of the first link; so the properties of having a family of bands
with a linking transport and of being null-homologous modulo two are invariant under isotopy,
and so is the push-off sign of a null-homologous link, once it is known to be the push-off sign
of each family of bands of the link.

## Main results

* `Skein.exists_diffeomorph_of_bandIsotopy`: the two ends of an isotopy of bands are matched
  by a diffeomorphism of the manifold.
* `Skein.IsBandFamily.exists_isLinkingTransport_of_isotopy`,
  `Skein.IsBandFamily.isNull_iff_of_isotopy`: linking transports with their push-off signs,
  and null-homologous centre lines, along an isotopy of bands.
* `Skein.FramedLink.IsotopicB.exists_isLinkingTransport`, `Skein.FramedLink.IsotopicB.isNull`:
  the two properties for isotopic framed links.
* `Skein.FramedLink.IsotopicB.pushOffSign_eq_of_forall`: isotopic null-homologous framed links
  have the same push-off sign, if the push-off sign of a null-homologous link is that of each
  of its families of bands.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ}

/-- **Isotopy extension for an isotopy of bands.**  The two ends of a smooth one-parameter
family of families of bands in a Hausdorff three-manifold are matched by a diffeomorphism of the
manifold, point by point of the closed strips. -/
theorem exists_diffeomorph_of_bandIsotopy (hE : Module.finrank ℝ E = 3)
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) :
    ∃ ψ : M ≃ₘ⟮I, I⟯ M, ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 → ψ (G 0 i p) = G 1 i p := by
  have hG' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => G p.1 i (p.2.1 / (2 * Real.pi), p.2.2) := fun i =>
    (hG i).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 / (2 * Real.pi), p.2.2))))
  obtain ⟨Φ, h1, -, -, hA⟩ := isotopyCarries_family hE
    (G := fun u i (x : ℝ × ℝ) => G u i (x.1 / (2 * Real.pi), x.2)) hG'
    fun u hu => (hband u hu).isTwistedBandFamily
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_forall_apply_eq_snd Φ h1 1
  refine ⟨ψ, fun i p hp => ?_⟩
  have h := hA (i, 2 * Real.pi * p.1, p.2) hp
  have e : 2 * Real.pi * p.1 / (2 * Real.pi) = p.1 :=
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
  simp only [e] at h
  rw [hψ, h]

namespace IsBandFamily

/-- **The push-off sign along an isotopy of bands.**  For a smooth one-parameter family of
families of bands in a Hausdorff three-manifold, every linking transport of the family at time
`0` gives a linking transport of the family at time `1` with the same push-off sign. -/
theorem exists_isLinkingTransport_of_isotopy (hE : Module.finrank ℝ E = 3)
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) (h0 : IsBandFamily I (G 0))
    (h1 : IsBandFamily I (G 1)) {τ : PathTransport ↥(coreSet (G 0))ᶜ ℤˣ}
    (hτ : IsLinkingTransport (G 0) τ) :
    ∃ τ' : PathTransport ↥(coreSet (G 1))ᶜ ℤˣ, IsLinkingTransport (G 1) τ' ∧
      h1.pushOffSign τ' = h0.pushOffSign τ := by
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_bandIsotopy hE hG hband
  obtain ⟨τ', hτ', hsign, -⟩ := h0.exists_isLinkingTransport_of_homeomorph h1 ψ.toHomeomorph
    (fun i s t ht => hψ i (s, t) ht) hτ
  exact ⟨τ', hτ', hsign⟩

/-- Along a smooth one-parameter family of families of bands in a Hausdorff three-manifold, the
centre lines at time `0` are null-homologous modulo two exactly when those at time `1` are. -/
theorem isNull_iff_of_isotopy (hE : Module.finrank ℝ E = 3) {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) (h0 : IsBandFamily I (G 0))
    (h1 : IsBandFamily I (G 1)) : h0.IsNull ↔ h1.IsNull := by
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_bandIsotopy hE hG hband
  constructor
  · intro h
    exact h.of_homeomorph h1 ψ.toHomeomorph fun i s => hψ i (s, 0) (by simp)
  · intro h
    refine h.of_homeomorph h0 ψ.symm.toHomeomorph fun i s => ?_
    rw [← hψ i (s, 0) (by simp)]
    exact ψ.symm_apply_apply _

end IsBandFamily

namespace FramedLink.IsotopicB

variable {L L' : FramedLink I M}

/-- **Having a linking transport is invariant under isotopy.**  If a framed link of a Hausdorff
three-manifold is swept out by a family of bands with a linking transport, so is every framed
link isotopic to it. -/
theorem exists_isLinkingTransport (hE : Module.finrank ℝ E = 3) (h : L.IsotopicB L')
    (hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L' : Set M) = bandSet b ∧ IsLinkingTransport b τ := by
  obtain ⟨n, b, hb, τ, hLb, hτ⟩ := hex
  obtain ⟨G, hG, hband, rfl, hG1⟩ := h.exists_band_family hE hb hLb
  obtain ⟨τ', hτ', -⟩ := IsBandFamily.exists_isLinkingTransport_of_isotopy hE hG
    (fun u _ => hband u) (hband 0) (hband 1) hτ
  exact ⟨n, G 1, hband 1, τ', hG1.symm, hτ'⟩

/-- **Being null-homologous modulo two is invariant under isotopy**, for framed links of a
Hausdorff three-manifold. -/
theorem isNull (hE : Module.finrank ℝ E = 3) (h : L.IsotopicB L') (hL : L.IsNull) :
    L'.IsNull := by
  intro n b hb hLb
  have h' : L'.IsotopicB L := Relation.EqvGen.symm _ _ h
  obtain ⟨G, hG, hband, rfl, hG1⟩ := h'.exists_band_family hE hb hLb
  exact (IsBandFamily.isNull_iff_of_isotopy hE hG (fun u _ => hband u) hb (hband 1)).2
    (hL _ _ (hband 1) hG1.symm)

/-- **The push-off sign is invariant under isotopy.**  Suppose that the push-off sign of every
null-homologous framed link is the push-off sign of each family of bands sweeping it out, for
each linking transport of the family.  Then isotopic framed links of a Hausdorff three-manifold,
one of which is null-homologous modulo two, have the same push-off sign. -/
theorem pushOffSign_eq_of_forall (hE : Module.finrank ℝ E = 3)
    (hW : ∀ K : FramedLink I M, K.IsNull → ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b), (K : Set M) = bandSet b →
      ∀ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ →
      K.pushOffSign = hb.pushOffSign τ)
    (h : L.IsotopicB L') (hL : L.IsNull) : L.pushOffSign = L'.pushOffSign := by
  by_cases hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ
  · obtain ⟨n, b, hb, τ, hLb, hτ⟩ := hex
    obtain ⟨G, hG, hband, rfl, hG1⟩ := h.exists_band_family hE hb hLb
    obtain ⟨τ', hτ', hsign⟩ := IsBandFamily.exists_isLinkingTransport_of_isotopy hE hG
      (fun u _ => hband u) hb (hband 1) hτ
    rw [hW L hL _ _ hb hLb τ hτ, hW L' (h.isNull hE hL) _ _ (hband 1) hG1.symm τ' hτ', hsign]
  · have h' : L'.IsotopicB L := Relation.EqvGen.symm _ _ h
    have hex' : ¬∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
        (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ),
        (L' : Set M) = bandSet b ∧ IsLinkingTransport b τ :=
      fun hc => hex (h'.exists_isLinkingTransport hE hc)
    rw [FramedLink.pushOffSign, dif_neg hex, FramedLink.pushOffSign, dif_neg hex']

end FramedLink.IsotopicB

end Skein
