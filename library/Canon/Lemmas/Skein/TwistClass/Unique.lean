/-
The twist of a component of a framed oriented link is unique up to isotopy.
-/
import Canon.Lemmas.Manifold.Orientation.Family
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.FramingTwistAt
import Canon.Lemmas.Skein.IsotopyExtension.ThinCarries
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.RelTwist.Main
import Canon.Lemmas.Skein.SameBands.Directed
import Canon.Lemmas.Skein.ThinTwist
import Canon.Lemmas.Skein.TwistClass.Turn

/-!
# Uniqueness of the twist of a component

In an oriented three-manifold the link `L⁽¹⁾`, in which the framing of one component of a framed
oriented link `L` has one more positive full twist, is determined up to isotopy by `L` and the
component, and isotopic links have isotopic twists.

Two annuli which are twists of the same component may be parametrised with the same centre line.
Both then make one turn about it relative to the old annulus (`Skein.HasRelTwist`), so that thin
annuli about the centre line are carried one to the other by an ambient isotopy.

## Main results

* `Skein.OrientedFramedLink.isotopic_of_isotopyCarries`: links carried one to the other by an
  ambient isotopy are isotopic.
* `Skein.IsFramingTwistAt.mk_eq`: the twist of a component is unique up to isotopy.
* `Skein.IsFramingTwistAt.mk_eq_of_family`: isotopic links have isotopic twists.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {b b' : Fin n → ℝ × ℝ → M}

/-- An ambient isotopy as a family of maps with inverses. -/
theorem IsotopyCarries.exists_maps {α : Type*} {A : Set α} {f f' : α → M}
    (h : IsotopyCarries I A f f') :
    ∃ ψ χ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry ψ) ∧ (∀ u, ContMDiff I I ∞ (ψ u)) ∧
      (∀ u, ContMDiff I I ∞ (χ u)) ∧ (∀ u, LeftInverse (χ u) (ψ u)) ∧
      (∀ u, LeftInverse (ψ u) (χ u)) ∧ ψ 0 = id ∧ ∀ x ∈ A, ψ 1 (f x) = f' x := by
  obtain ⟨Φ, h1, h0, -, hA⟩ := h
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p => (Φ p).2 := contMDiff_snd.comp Φ.contMDiff
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p => (Φ.symm p).2 :=
    contMDiff_snd.comp Φ.symm.contMDiff
  refine ⟨fun u x => (Φ (u, x)).2, fun u x => (Φ.symm (u, x)).2, hF,
    fun u => hF.comp (contMDiff_const.prodMk contMDiff_id),
    fun u => hG.comp (contMDiff_const.prodMk contMDiff_id), fun u x => ?_, fun u x => ?_,
    funext fun x => congrArg Prod.snd (h0 x), fun x hx => congrArg Prod.snd (hA x hx)⟩
  · beta_reduce
    rw [show (u, (Φ (u, x)).2) = Φ (u, x) from Prod.ext (h1 (u, x)).symm rfl, Φ.symm_apply_apply]
  · have e := h1 (Φ.symm (u, x))
    rw [Φ.apply_symm_apply] at e
    beta_reduce
    rw [show (u, (Φ.symm (u, x)).2) = Φ.symm (u, x) from Prod.ext e rfl, Φ.apply_symm_apply]

/-- The image of a family of bands under a smooth map with a smooth inverse. -/
theorem IsBandFamily.comp_of_inverse (hb : IsBandFamily I b) {f g : M → M}
    (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g) (hgf : LeftInverse g f)
    (hfg : LeftInverse f g) : IsBandFamily I fun i p => f (b i p) :=
  hb.comp_of_injOn hf hgf.injective.injOn (fun x _ => injective_mfderiv_of_leftInverse
    (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _) hgf) fun x hx => by
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact isInteriorPoint_of_rightInverse (hf.mdifferentiable (by simp))
        (hg.mdifferentiable (by simp)) hgf hfg (hb.2.2.2.2 i s t ht)

/-- Two framed oriented links, the first of which is carried to the second by an ambient isotopy,
are isotopic. -/
theorem OrientedFramedLink.isotopic_of_isotopyCarries (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1}
      (fun x => b x.1 x.2) fun x => b' x.1 x.2) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩ := by
  obtain ⟨ψ, χ, hψ, hψu, hχu, h1, h2, h0, hA⟩ := h.exists_maps
  have hfam := fun u => hb.comp_of_inverse (hψu u) (hχu u) (h1 u) (h2 u)
  refine (isotopic_of_family hb (hfam 1) (F := fun u i p => ψ u (b i p)) (fun i => ?_)
    (fun u _ => hfam u) ?_ rfl).trans (isotopic_of_eqOn_strip (hfam 1) hb' fun i s t ht => ?_)
  · exact hψ.comp (contDiff_fst.contMDiff.prodMk ((hb.1 i).comp contDiff_snd.contMDiff))
  · simp only [h0, id]
  · exact (hA (i, s, t) ht).symm

variable [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {k : Fin n}
  {a a' : ℝ × ℝ → M}

/-- **The twist of a component is unique up to isotopy**: in an oriented three-manifold the link
`L⁽¹⁾` is determined by `L` and the component. -/
theorem IsFramingTwistAt.mk_eq (hE : Module.finrank ℝ E = 3) (h : IsFramingTwistAt o b k a)
    (h' : IsFramingTwistAt o b k a') :
    OrientedLinkClass.mk (update b k a) h.2.1 = OrientedLinkClass.mk (update b k a') h'.2.1 := by
  have hb := h.1
  -- the centre line of a twist parametrised as that of the component
  have key : ∀ {a : ℝ × ℝ → M} (h : IsFramingTwistAt o b k a), ∃ (G : ℝ × ℝ → M)
      (hG : IsBandFamily I (update b k G)), (∀ s, G (s, 0) = b k (s, 0)) ∧
        HasRelTwist o (fun i x => b i (x.1 / (2 * Real.pi), x.2))
          (fun i x => update b k G i (x.1 / (2 * Real.pi), x.2)) (Pi.single k 1) ∧
        OrientedLinkClass.mk (update b k a) h.2.1 = OrientedLinkClass.mk (update b k G) hG := by
    intro a h
    obtain ⟨G, hG, hGc, hGa, hGt⟩ := h.exists_hasRelTwist
    refine ⟨G, hG, hGc, hGt, OrientedLinkClass.mk_eq_of_bandSet_eq o hE h.2.1 hG ?_ ?_ ?_⟩
    · rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
      refine iUnion_congr fun i => ?_
      rcases eq_or_ne i k with rfl | hi
      · exact hGa.symm
      · rw [band, band, update_of_ne hi, update_of_ne hi]
    · refine fun i s _ => ⟨i, 1, ?_⟩
      rcases eq_or_ne i k with rfl | hi
      · obtain ⟨ρ, hρ, hc⟩ := h.2.2.1
        exact ⟨ρ, one_pos, hρ.strictMonoOn _, fun u _ => by simp [hGc, hc]⟩
      · exact ⟨id, one_pos, strictMono_id.strictMonoOn _, fun u _ => by simp [hi]⟩
    · refine fun i s _ => ⟨i, 1, ?_⟩
      rcases eq_or_ne i k with rfl | hi
      · obtain ⟨ρ, hρ, hc⟩ := h.exists_strictMono
        exact ⟨ρ, one_pos, hρ.strictMonoOn _, fun u _ => by simp [hGc, hc]⟩
      · exact ⟨id, one_pos, strictMono_id.strictMonoOn _, fun u _ => by simp [hi]⟩
  obtain ⟨G, hG, hGc, hGt, e⟩ := key h
  obtain ⟨G', hG', hGc', hGt', e'⟩ := key h'
  rw [e, e']
  refine Quotient.sound (OrientedFramedLink.isotopic_of_isotopyCarries hG hG' ?_)
  have hcore : ∀ {G : ℝ × ℝ → M}, (∀ s, G (s, 0) = b k (s, 0)) → ∀ (i : Fin n) (s : ℝ),
      update b k G i (s / (2 * Real.pi), 0) = b i (s / (2 * Real.pi), 0) := fun h i s => by
    rcases eq_or_ne i k with rfl | hi
    · rw [update_self, h]
    · rw [update_of_ne hi]
  have htype : ∀ {G : ℝ × ℝ → M}, IsBandFamily I (update b k G) → Diagram.MarkedDiagram.SameType
      (fun i x => update b k G i (x.1 / (2 * Real.pi), x.2))
        fun i x => b i (x.1 / (2 * Real.pi), x.2) := fun hG i => by
    have e1 : ∀ s : ℝ, (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := fun s => by
      field_simp
    refine iff_of_true (fun s u => ?_) fun s u => ?_
    · simp only [e1]
      exact hG.2.1 i _ u
    · simp only [e1]
      exact hb.2.1 i _ u
  obtain ⟨Φ, h1, h2, h3, h4⟩ := (hGt.thinCarries hE hb.isTwistedBandFamily.isTwistedBandGerm
    hG.isTwistedBandFamily.isTwistedBandGerm hG'.isTwistedBandFamily.isTwistedBandGerm (hcore hGc)
    (hcore hGc') (htype hG) (htype hG') hGt').isotopyCarries hE hG.isTwistedBandFamily
      hG'.isTwistedBandFamily
  refine ⟨Φ, h1, h2, h3, fun x hx => ?_⟩
  have h5 := h4 (x.1, 2 * Real.pi * x.2.1, x.2.2) hx
  simpa only [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] using h5

/-- **Isotopic links have isotopic twists**: the link `L⁽¹⁾` depends, up to isotopy, only on the
isotopy class of `L` and on the component. -/
theorem IsFramingTwistAt.mk_eq_of_family (hE : Module.finrank ℝ E = 3)
    {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) (h : IsFramingTwistAt o (F 0) k a)
    (h' : IsFramingTwistAt o (F 1) k a') :
    OrientedLinkClass.mk (update (F 0) k a) h.2.1 =
      OrientedLinkClass.mk (update (F 1) k a') h'.2.1 := by
  -- an ambient isotopy carries the first link to the second
  obtain ⟨Φ, g1, g2, g3, g4⟩ := isotopyCarries_family hE
    (G := fun u i x => F u i (x.1 / (2 * Real.pi), x.2)) (fun i => (hF i).comp
      (contDiff_fst.prodMk ((contDiff_snd.fst.div_const _).prodMk contDiff_snd.snd)).contMDiff)
    fun u hu => (hfam u hu).isTwistedBandFamily
  have g5 : ∀ i s t, |t| ≤ 1 → Φ (1, F 0 i (s, t)) = (1, F 1 i (s, t)) := fun i s t ht => by
    have := g4 (i, 2 * Real.pi * s, t) ht
    simpa only [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] using this
  set f : M → M := fun x => (Φ (1, x)).2 with hf
  have g6 : ∀ x, Φ (1, x) = (1, f x) := fun x => Prod.ext (g1 (1, x)) rfl
  obtain ⟨ψ, χ, hψ, hψu, hχu, h1, h2, h0, hA⟩ :=
    IsotopyCarries.exists_maps (A := univ) (f := id) (f' := f) ⟨Φ, g1, g2, g3, fun x _ => g6 x⟩
  have hψ1 : ψ 1 = f := funext fun x => hA x (mem_univ x)
  have hd : ∀ u x, Bijective (mfderiv I I (ψ u) x) := fun u x => by
    have e := surjective_mfderiv_of_rightInverse ((hψu u).mdifferentiable (by simp) _)
      ((hχu u).mdifferentiable (by simp) (ψ u x)) (h2 u)
    rw [h1 u x] at e
    exact ⟨injective_mfderiv_of_leftInverse ((hψu u).mdifferentiable (by simp) _)
      ((hχu u).mdifferentiable (by simp) _) (h1 u), e⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have ho : o.Preserves o f := hψ1 ▸ o.preserves_of_family hψ hd
    (h0 ▸ Manifold.Orientation.Preserves.id o) 1
  have hfam' : ∀ {c : Fin n → ℝ × ℝ → M}, IsBandFamily I c → IsBandFamily I fun i p => f (c i p) :=
    fun hc => hψ1 ▸ hc.comp_of_inverse (hψu 1) (hχu 1) (h1 1) (h2 1)
  -- the image of the first twist
  have hupd : (fun i p => f (update (F 0) k a i p)) =
      update (fun i p => f (F 0 i p)) k fun p => f (a p) := by
    funext i
    rcases eq_or_ne i k with rfl | hi
    · simp
    · simp [hi]
  have h'' : IsFramingTwistAt o (fun i p => f (F 0 i p)) k fun p => f (a p) := by
    obtain ⟨hb, hba, ⟨ρ, hρ, hc⟩, L, L', hL, hL', ht⟩ := h
    refine ⟨hfam' hb, hupd ▸ hfam' hba, ⟨ρ, hρ, fun s => congrArg f (hc s)⟩,
      ⟨_, n, _, hfam' hb, rfl⟩, ⟨_, n, _, hfam' hba, rfl⟩, rfl, by rw [← hupd]; rfl,
      ht.image (hψ1 ▸ hψu 1) (hψ1 ▸ (h1 1).injective) ho
        ((bandSet_comp f _).trans (congrArg (image f) hL.symm))
        ((bandSet_comp f _).trans (congrArg (image f) hL'.symm))⟩
  have h3 := h''.congr h'.1 fun i s t ht => (congrArg Prod.snd (g5 i s t ht)).symm
  refine Eq.trans (Quotient.sound (OrientedFramedLink.isotopic_of_isotopyCarries _ h3.2.1
    ⟨Φ, g1, g2, g3, fun ⟨i, s, t⟩ ht => ?_⟩)) (h3.mk_eq hE h')
  rcases eq_or_ne i k with rfl | hi
  · simp [g6]
  · simpa [hi] using g5 i s t ht

end Skein
