/-
The push-off sign of a null-homologous framed link, read on any family of bands.
-/
import Canon.Lemmas.Skein.LinkingSign.CoreTubes
import Canon.Lemmas.Skein.LinkingSign.Isotopy
import Canon.Lemmas.Skein.LinkingSign.Presentation

/-!
# The push-off sign of a framed link is the push-off sign of each of its families of bands

The push-off sign of a framed link is defined by a choice of a family of bands sweeping out the
link and of a linking transport of that family.  For a link which is null-homologous modulo two
in an oriented three-manifold the choice does not matter, given that a linking transport of one
family of bands can be moved to any other family of bands with the same band set without
changing the push-off sign.

* `Skein.FramedLink.pushOffSign_eq_of_forall_bandSet_eq`: the push-off sign of a null-homologous
  framed link is the push-off sign of every family of bands sweeping it out, for every linking
  transport of the family, under the hypothesis that linking transports move between the
  families of bands of one band set.
* `Skein.FramedLink.pushOffSign_eq`: in an oriented three-manifold the push-off sign of a
  null-homologous framed link is the push-off sign of every family of bands sweeping it out, for
  every linking transport of the family.
* `Skein.FramedLink.IsotopicB.pushOffSign_eq`: isotopic null-homologous framed links of an
  oriented three-manifold have the same push-off sign.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The push-off sign of a null-homologous framed link, read on a family of bands.**  Let `L`
be a framed link in an oriented Hausdorff three-manifold which is null-homologous modulo two,
and suppose that a linking transport of a null family of bands can be moved to every other
family of bands with the same band set without changing the push-off sign.  Then the push-off sign of `L` is
the push-off sign of every family of bands sweeping out `L`, for every linking transport of the
family: the family and the transport chosen in the definition give the same sign, the push-off
sign of a null family being the same for all its linking transports. -/
theorem FramedLink.pushOffSign_eq_of_forall_bandSet_eq [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {L : FramedLink I M}
    (hL : L.IsNull)
    (hmove : ∀ (n n' : ℕ) (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hb' : IsBandFamily I b'), hb.IsNull → bandSet b = bandSet b' →
      ∀ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ →
      ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ' ∧
        hb'.pushOffSign τ' = hb.pushOffSign τ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hLb : (L : Set M) = bandSet b)
    {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ} (hτ : IsLinkingTransport b τ) :
    L.pushOffSign = hb.pushOffSign τ := by
  have hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ :=
    ⟨n, b, hb, τ, hLb, hτ⟩
  rw [FramedLink.pushOffSign, dif_pos hex]
  obtain ⟨hLc, hτc⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨τ', hτ', hsign⟩ := hmove _ _ b _ hb hex.choose_spec.choose_spec.choose
    (hL _ _ _ hLb) (hLb.symm.trans hLc) τ hτ
  rw [← hsign]
  exact IsBandFamily.pushOffSign_eq_of_isNull o hE _ (hL _ _ _ hLc) hτc hτ'

/-- **The push-off sign of a null-homologous framed link is well defined.**  In an oriented
Hausdorff three-manifold the push-off sign of a framed link which is null-homologous modulo two
is the push-off sign of every family of bands sweeping out the link, for every linking transport
of the family: a linking transport moves between the families of bands of one band set without
changing the push-off sign. -/
theorem FramedLink.pushOffSign_eq [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {L : FramedLink I M}
    (hL : L.IsNull) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hLb : (L : Set M) = bandSet b) {τ : PathTransport ↥(coreSet b)ᶜ ℤˣ}
    (hτ : IsLinkingTransport b τ) : L.pushOffSign = hb.pushOffSign τ :=
  FramedLink.pushOffSign_eq_of_forall_bandSet_eq o hE hL
    (fun _ _ _ _ hb hb' _ h _ hτ => hb.exists_isLinkingTransport_of_bandSet_eq o hE hb' h hτ)
    hb hLb hτ

/-- **The push-off sign is an isotopy invariant of null-homologous framed links.**  Isotopic
framed links of an oriented Hausdorff three-manifold, the first of them null-homologous modulo
two, have the same push-off sign. -/
theorem FramedLink.IsotopicB.pushOffSign_eq [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {L L' : FramedLink I M}
    (h : L.IsotopicB L') (hL : L.IsNull) : L.pushOffSign = L'.pushOffSign :=
  h.pushOffSign_eq_of_forall hE
    (fun _ hK _ _ hb hKb _ hτ => FramedLink.pushOffSign_eq o hE hK hb hKb hτ) hL

end Skein
