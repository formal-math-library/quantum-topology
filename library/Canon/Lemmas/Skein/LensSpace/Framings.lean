/-
Framings of the core of a tube: their cables are the images under the torus shell of the powers
of a curve of slope `(1, m)`.
-/
import Canon.Lemmas.Skein.LensSpace.CableShell
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Skein.Framing
import Canon.Skein.CableOf

/-!
# Framings of the core of a tube

Let `π : ℝ³ → M` be an orientation-preserving tube in an oriented three-manifold: a smooth
immersion whose fibres are the cosets of the integer translations along the first axis.  Its
core is the image of the first axis, a simple closed curve.

A framed link which is a framing of the core consists of one band.  Its band can be
parametrised so that its core is `s ↦ π (s, 0, 0)`; made thinner it lifts into the tube, to a
band modulo the translations whose core is the first axis
(`Skein.KCF.exists_isBandFamilyMod_of_isFramingOf`).  By
`Skein.KCF.exists_thread_eq_thread_shell` the framing is therefore, up to isotopy, the image
under the torus shell of the tube of the vertical band over a curve of slope `(1, m)` of the
torus, and the class of its `k`-th parallel cable is the image under the shell of the `k`-th
power of `(1, m)_T` (`Skein.KCF.exists_mk_eq_map_shell_pow`).

## Main results

* `Skein.thread_torusSlopeBand_eq_aeval`: threading a polynomial along the band over a curve of
  coprime slope of the torus evaluates the polynomial at the threaded element of that slope.
* `Skein.KCF.exists_isBandFamilyMod_of_isFramingOf`: a framing of the core of a tube is isotopic
  to the image of a band upstairs along the axis.
* `Skein.KCF.exists_mk_eq_map_shell_pow`: the classes of the cables of a framing of the core.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

section Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading a polynomial along the band over the curve of coprime slope `(p, q)` of the torus
gives the value of the polynomial at the threaded element `(p, q)_T`. -/
theorem thread_torusSlopeBand_eq_aeval {p q : ℤ} (h : IsCoprime p q) (P : R[X]) :
    threadFamily (thickenedOrientation Surface.torusOrientation) A
        (fun _ : Fin 1 => P) (fun _ => torusSlopeBand p q) =
      aeval (torusThreaded R A (p, q)) P := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  rw [torusSlopeBand_eq_verticalBand]
  rw [thread_verticalBand_const Surface.torusOrientation A (Torus.contMDiff_slopeParam p q)
    (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun _ => BoundarylessManifold.isInteriorPoint) 0 one_pos, range_slopeParam_eq_torusCurve,
    torusThreaded_of_isCoprime R A h]

end Torus

namespace KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The second basis vector is a unit normal field along the first axis. -/
theorem isAxisNormal_const :
    IsAxisNormal fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) :=
  ⟨contDiff_const, fun _ => rfl, fun _ => by simp, fun _ => by simp⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- The core of a tube, the image of the first axis, is a system of one core curve. -/
theorem isCoreSystem_axis {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π axisLattice) :
    Fibred.IsCoreSystem I fun (_ : Fin 1) (s : ℝ) => π !₂[s, 0, 0] := by
  have h1 := Fibred.isCoreSystem_of_isBandFamily
    (hπ.isBandFamily (isBandFamilyMod_flatBand isAxisNormal_const))
  have e : (fun (_ : Fin 1) (s : ℝ) => π (radialBand (fun p : ℝ × ℝ => p.2)
      (fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (s, 0))) =
      fun (_ : Fin 1) (s : ℝ) => π !₂[s, 0, 0] := by
    funext _ s
    rw [flatBand_axis]
  rw [← e]
  exact h1

/-- **Framings of the core of a tube lift into the tube.**  Let `π : ℝ³ → M` be an
orientation-preserving tube and `K` a framed link which is a framing of its core, the image of
the first axis.  Then `K` is isotopic to the framed link swept out by the image of a band
upstairs, modulo the integer translations along the axis, whose core is the first axis. -/
theorem exists_isBandFamilyMod_of_isFramingOf {o : Manifold.Orientation I M}
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) {K : FramedLink I M}
    (hK : K.IsFramingOf (range fun s : ℝ => π !₂[s, 0, 0])) :
    ∃ (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hF : IsBandFamilyMod axisLattice fun _ : Fin 1 => F),
      (∀ s, F (s, 0) = !₂[s, 0, 0]) ∧ K.IsotopicB (hπ.link hF) := by
  obtain ⟨-, -, n, b, hb, hKb, hC⟩ := hK
  -- the two core systems and the change of parameter
  have hc := Fibred.isCoreSystem_of_isBandFamily hb
  have hc' := isCoreSystem_axis hπ
  have hU : (⋃ i, range fun s : ℝ => b i (s, 0)) =
      ⋃ _ : Fin 1, range fun s : ℝ => π !₂[s, 0, 0] := by
    rw [iUnion_const, hC]
    ext x
    simp only [mem_iUnion, mem_range, mem_ofPred_eq]
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' hU
  have hcomp' : ∀ j s, π !₂[s, 0, 0] = b (τ j) (θ j s, 0) := hcomp
  have hcP : ∀ i (k : ℤ) (s : ℝ), b i (s + k, 0) = b i (s, 0) := fun i k s =>
    apply_add_int_of_periodic (hb.2.1 i) k s 0
  have hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s => by
    refine (hb.2.2.2.1 (τ j) (τ j) (θ j s) 0 (θ j (s + 1)) 0 (by simp) (by simp) ?_).2.2
    rw [← hcomp', ← hcomp']
    exact (hc'.2.1 j s).symm
  have hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ?_).2
    change π !₂[s, 0, 0] = π !₂[s', 0, 0]
    rw [hcomp' j, hcomp' j, hk, hcP]
  have hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k := fun j u => by
    obtain ⟨s, hs⟩ := hsub j (mem_range_self u)
    have hs' : π !₂[s, 0, 0] = b (τ j) (u, 0) := hs
    rw [hcomp' j] at hs'
    exact ⟨s, (hb.2.2.2.1 (τ j) (τ j) u 0 (θ j s) 0 (by simp) (by simp) hs'.symm).2.2⟩
  -- the band in the new parameter
  set b' : Fin 1 → ℝ × ℝ → M := fun j p => b (τ j) (θ j p.1, p.2) with hb'def
  have hb' : IsBandFamily I b' := Fibred.isBandFamily_reparam hb τ hθ hθ' hper hinj
  have hKb' : (K : Set M) = bandSet b' := by
    rw [hKb, hb'def, Fibred.bandSet_reparam hb.2.1 τ hsurj]
  have hcore' : ∀ s, b' 0 (s, 0) = π !₂[s, 0, 0] := fun s => (hcomp' 0 s).symm
  -- the lift of the thin band
  obtain ⟨ε, hε, hlift⟩ := CoreTube.exists_lift hπ ho (hb'.1 0) (hb'.2.1 0) hcore'
  set w : ℝ := min ε 1 with hwdef
  have hw : 0 < w := lt_min hε one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  obtain ⟨F, hF, hFper, hFax, hFπ⟩ := hlift w (by
    rw [abs_of_pos hw]
    exact min_le_left _ _)
  have hd : IsBandFamily I (thinBand w b') := hb'.thinBand hw hw1
  have hπe : ∀ q : EuclideanSpace ℝ (Fin 3), π (q + EuclideanSpace.single 0 1) = π q := fun q =>
    (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [one_smul]; abel⟩)
  have hstrip : ∀ (i : Fin 1) (s t : ℝ), |t| ≤ 1 → π (F (s, t)) = thinBand w b' i (s, t) :=
    fun i s t ht => by
      rw [hFπ s t ht, thinBand_apply, Subsingleton.elim i 0]
  have hb1 : IsBandFamily I fun (_ : Fin 1) (p : ℝ × ℝ) => π (F p) :=
    IsBandFamily.of_eqOn_strip hd (fun _ => hπ.1.comp hF.contMDiff)
      (fun _ s t => by rw [hFper, hπe]) hstrip
  have hBF := hπ.isBandFamilyMod_of_isBandFamily (b := fun _ : Fin 1 => F) (fun _ => hF) hb1
  refine ⟨F, hBF, hFax, ?_⟩
  have hset : (hπ.link hBF : Set M) = bandSet (thinBand w b') := by
    rw [hπ.coe_link hBF, ← bandSet_comp]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hstrip i s t ht).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hstrip i s t ht⟩
  exact (FramedLink.bandIsotopic_thinBand hb' hw hw1 hKb' hset).isotopic

variable {R : Type*} [CommRing R]

/-- **The cables of a framing of the core of a tube.**  Let `π : ℝ³ → M` be an
orientation-preserving tube, `N` a unit normal field along its axis and `K` a framing of the
core of the tube.  Then there is an integer `m`, the number of turns of `K` with respect to `N`,
such that for every `k` the class of a framed link made of `k` parallel copies of `K` is the
image under the torus shell of the tube of the `k`-th power of the threaded element `(1, m)_T`
of the skein algebra of the torus. -/
theorem exists_mk_eq_map_shell_pow (o : Manifold.Orientation I M) (A : Rˣ)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {N : ℝ → EuclideanSpace ℝ (Fin 3)} (hN : IsAxisNormal N) {K : FramedLink I M}
    (hK : K.IsFramingOf (range fun s : ℝ => π !₂[s, 0, 0])) :
    ∃ m : ℤ, ∀ (k : ℕ) (L : FramedLink I M), L.IsCableOf k K →
      SkeinModule.mk o R A L =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (shell π N)
          (torusThreaded R A (1, m) ^ k) := by
  obtain ⟨F, hF, hax, hiso⟩ := exists_isBandFamilyMod_of_isFramingOf hπ ho hK
  obtain ⟨m, hm⟩ := exists_thread_eq_thread_shell (R := R) o A hπ hF hax hN
  refine ⟨m, fun k L hL => ?_⟩
  obtain ⟨n', b'', hb'', hK'', rfl⟩ := hL
  have h1m : IsCoprime (1 : ℤ) m := isCoprime_one_left
  rw [← thread_X_pow o A (fun _ => k) b'', ← threadLink_eq o A _ hb'' hK'',
    threadLink_eq_of_isotopic o A _ hiso, threadLink_link_eq o A hπ _ hF, hm,
    ← SkeinModule.map_thread_comp (contMDiff_shell hπ hN) (injective_shell hπ hN)
      (preserves_shell hπ hN ho) _ (isBandFamily_torusSlopeBand h1m),
    thread_torusSlopeBand_eq_aeval A h1m, aeval_X_pow]

end KCF

end Skein
