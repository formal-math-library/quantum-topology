/-
Changing the framing of one component coloured by a Chebyshev polynomial multiplies the
threading by a power of the twist eigenvalue of the colour.
-/
import Canon.Lemmas.Skein.LensSpace.CableTriangular
import Canon.Lemmas.Skein.LensSpace.TorusChart
import Canon.Lemmas.Skein.SolidTorusJonesWenzl
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.ThreadFramedCurve

/-!
# Framings of a component coloured by a Chebyshev polynomial

In the skein module of the solid torus a full twist multiplies the class `S_e(α)` of the
Chebyshev polynomial of the core by `μ_e = (-1) ^ e A ^ (e (e + 2))`: the curve of slope
`(1, m)` of the boundary torus gives `S_e((1, m)_T) = μ_e ^ (-m) S_e((1, 0)_T)` there
(`Skein.solidTorusClass_aeval_threaded_one_chebyshevS`).

A tube `π : ℝ³ → M` is the cover of a chart of the open solid torus
(`Skein.Lens.exists_tubeCover_eq`), so two bands around its axis, threaded by `S_e`, differ in
the skein module of `M` by a power of `μ_e` whose exponent does not depend on `e`.  For two
families of bands of an oriented three-manifold which differ in one component only, of which
they have the same core, it follows that the threadings with `S_e` on that component and any
polynomials on the others differ by the same power of `μ_e`
(`Skein.exists_zpow_smul_thread_update_chebyshevS`).

## Main results

* `Skein.toLaurent_aeval_threaded_one_chebyshevS`,
  `Skein.solidTorusClass_aeval_threaded_one_chebyshevS`: the eigenvalue in the solid torus.
* `Skein.Lens.exists_tubeCover_eq`: a tube is the cover of a solid torus chart.
* `Skein.exists_zpow_smul_thread_chebyshevS_of_axis`: two bands around the axis of a tube.
* `Skein.exists_zpow_smul_thread_update_chebyshevS`: changing the framing of one component.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open QuantumTorus LaurentModel

/-! ### The eigenvalue of a full twist in the solid torus -/

section SolidTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- In the Laurent model `S_e` of the curve of slope `(1, m)` sends `a₁` to
`μ_e ^ (-m) a_(e + 1)`, where `μ_e = (-1) ^ e A ^ (e (e + 2))`. -/
theorem toLaurent_aeval_threaded_one_chebyshevS (m : ℤ) (e : ℕ) :
    toLaurent A (aeval (threaded A detForm (1, m)) (Chebyshev.S R e)) =
      ((((-1) ^ e * A ^ (e * (e + 2))) ^ (-m) : Rˣ) : R) • anti ((e : ℤ) + 1) := by
  have hc : ∀ j : ℕ, ((((-1) ^ j * A ^ (j * (j + 2))) ^ (-m) : Rˣ)) =
      (-1) ^ ((j : ℤ) * m) * A ^ (-(m * j * ((j : ℤ) + 2))) := fun j => by
    rw [mul_zpow, ← zpow_natCast, ← zpow_natCast A, ← zpow_mul, ← zpow_mul, mul_neg,
      neg_one_zpow_neg]
    congr 2
    push_cast
    ring
  induction e using Nat.twoStepInduction with
  | zero => simp [LaurentModel.toLaurent_one]
  | one =>
    rw [hc 1, Nat.cast_one, Chebyshev.S_one, aeval_X, LaurentModel.toLaurent_apply,
      rep_threaded_anti]
    norm_num [anti_zero, smul_smul, ← Units.val_mul, mul_assoc, ← zpow_add]
    congr 3
    simp only [← zpow_neg, ← zpow_add]
    ring_nf
  | more e ih0 ih1 =>
    have h2 : ((e + 2 : ℕ) : ℤ) = (e : ℤ) + 2 := by push_cast; ring
    have h1 : ((e + 1 : ℕ) : ℤ) = (e : ℤ) + 1 := by push_cast; ring
    rw [h2, Chebyshev.S_add_two, map_sub, map_mul, aeval_X, map_sub, LaurentModel.toLaurent_mul,
      ← h1, ih1, ih0, map_smul, rep_threaded_anti, h1, ← h2]
    simp only [hc, smul_add, smul_smul, ← Units.val_mul]
    have e1 : (-1 : Rˣ) ^ (((e + 1 : ℕ) : ℤ) * m) * A ^ (-(m * (e + 1 : ℕ) * (((e + 1 : ℕ) : ℤ) + 2))) *
        ((-1) ^ m * A ^ (-(1 * m)) * A ^ (-(2 * ((e : ℤ) + 1 + 1) * m))) =
        (-1) ^ (((e + 2 : ℕ) : ℤ) * m) * A ^ (-(m * (e + 2 : ℕ) * (((e + 2 : ℕ) : ℤ) + 2))) := by
      rw [show ((e + 2 : ℕ) : ℤ) * m = ((e + 1 : ℕ) : ℤ) * m + m by push_cast; ring,
        show -(m * (e + 2 : ℕ) * (((e + 2 : ℕ) : ℤ) + 2)) =
          -(m * (e + 1 : ℕ) * (((e + 1 : ℕ) : ℤ) + 2)) + -(1 * m) +
            -(2 * ((e : ℤ) + 1 + 1) * m) by push_cast; ring,
        zpow_add, zpow_add, zpow_add]
      ac_rfl
    have e0 : (-1 : Rˣ) ^ (((e + 1 : ℕ) : ℤ) * m) * A ^ (-(m * (e + 1 : ℕ) * (((e + 1 : ℕ) : ℤ) + 2))) *
        ((-1) ^ m * A ^ (-(1 * m)) * A ^ (2 * ((e : ℤ) + 1 + 1) * m)) =
        (-1) ^ ((e : ℤ) * m) * A ^ (-(m * e * ((e : ℤ) + 2))) := by
      have h3 : (-1 : Rˣ) ^ ((e : ℤ) * m) = (-1) ^ (((e + 1 : ℕ) : ℤ) * m + m) := by
        rw [show ((e + 1 : ℕ) : ℤ) * m + m = (e : ℤ) * m + 2 * m by push_cast; ring, zpow_add,
          (even_two_mul m).neg_one_zpow, mul_one]
      rw [h3, show -(m * e * ((e : ℤ) + 2)) =
          -(m * (e + 1 : ℕ) * (((e + 1 : ℕ) : ℤ) + 2)) + -(1 * m) +
            2 * ((e : ℤ) + 1 + 1) * m by push_cast; ring,
        zpow_add, zpow_add, zpow_add]
      ac_rfl
    rw [e1, e0, add_sub_cancel_right, add_sub_assoc]
    simp [h2]
    ring_nf

/-- **The eigenvalue of a full twist.**  In the skein module of the solid torus `S_e` of the
curve of slope `(1, m)` is `μ_e ^ (-m)` times `S_e` of the core, with
`μ_e = (-1) ^ e A ^ (e (e + 2))`. -/
theorem solidTorusClass_aeval_threaded_one_chebyshevS (m : ℤ) (e : ℕ) :
    solidTorusClass R A (aeval (threaded A detForm (1, m)) (Chebyshev.S R e)) =
      ((((-1) ^ e * A ^ (e * (e + 2))) ^ (-m) : Rˣ) : R) •
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R e)) := by
  apply solidTorusToLaurent_injective R A
  rw [map_smul, solidTorusToLaurent_class, solidTorusToLaurent_class,
    toLaurent_aeval_threaded_one_chebyshevS, toLaurent_aeval_chebyshevS]

end SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Lens

/-- **A tube is the cover of a solid torus chart.**  An orientation-preserving tube `π`, with
fibres the cosets of the integer translations along the first axis, is `Skein.Lens.tubeCover T`
for a smooth injective orientation-preserving map `T` of the open solid torus. -/
theorem exists_tubeCover_eq {o : Manifold.Orientation I M} {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π KCF.axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    ∃ T : (Circle × ℝ) × ℝ → M,
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ T ∧ Injective T ∧
        (thickenedOrientation annulusOrientation).Preserves o T ∧ tubeCover T = π := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hs := hasSmoothSections_solidCover hc
  have hfib : ∀ x y, solidCover (2 * Real.pi) x = solidCover (2 * Real.pi) y ↔ π x = π y :=
    fun x y => by rw [hπ.2.2.2, solidCover_eq_iff hc, div_self hc]
  set σ := surjInv hs.surjective with hσ
  have key : ∀ p, π (σ (solidCover (2 * Real.pi) p)) = π p := fun p =>
    (hfib _ _).1 (surjInv_eq hs.surjective _)
  have hsm : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) I ∞ (π ∘ σ) :=
    hs.contMDiff_of_comp (hπ.1.congr key)
  refine ⟨π ∘ σ, hsm, fun x y h => ?_, fun q => ?_, funext key⟩
  · rw [← surjInv_eq hs.surjective x, ← surjInv_eq hs.surjective y]
    exact (hfib _ _).2 h
  · obtain ⟨p, rfl⟩ := hs.surjective q
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (preserves_solidCover Real.two_pi_pos p) ?_ (hsm.mdifferentiableAt (by simp))
      ((contMDiff_solidCover _).mdifferentiableAt (by simp))
    rw [show (π ∘ σ) ∘ solidCover (2 * Real.pi) = π from funext key]
    exact ho p

end Lens

variable [T2Space M] {R : Type*} [CommRing R]

/-- **Two bands around the axis of a tube, threaded by `S_e`.**  Let `π` be an
orientation-preserving tube and `F`, `F'` bands modulo its period along the first axis.  There
is an integer `k` such that for every `e` threading `S_e` along the image of `F'` is
`((-1) ^ e A ^ (e (e + 2))) ^ k` times threading it along the image of `F`. -/
theorem exists_zpow_smul_thread_chebyshevS_of_axis (o : Manifold.Orientation I M) (A : Rˣ)
    {π : EuclideanSpace ℝ (Fin 3) → M} (hπ : IsLatticeCover I π KCF.axisLattice)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {F F' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => F)
    (hF' : IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => F')
    (hax : ∀ s, F (s, 0) = !₂[s, 0, 0]) (hax' : ∀ s, F' (s, 0) = !₂[s, 0, 0]) :
    ∃ k : ℤ, ∀ e : ℕ,
      threadFamily o A (fun _ : Fin 1 => Chebyshev.S R e) (fun _ p => π (F' p)) =
        ((((-1) ^ e * A ^ (e * (e + 2))) ^ k : Rˣ) : R) •
          threadFamily o A (fun _ : Fin 1 => Chebyshev.S R e) (fun _ p => π (F p)) := by
  obtain ⟨m, hm⟩ := KCF.exists_thread_eq_thread_shell (R := R) o A hπ hF hax KCF.isAxisNormal_const
  obtain ⟨m', hm'⟩ :=
    KCF.exists_thread_eq_thread_shell (R := R) o A hπ hF' hax' KCF.isAxisNormal_const
  obtain ⟨T, hT, hTinj, hTo, rfl⟩ := Lens.exists_tubeCover_eq hπ ho
  obtain ⟨⟨Υ, ⟨-, hΥ⟩, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A Υ hΥ
  set Ψ : SolidTorusSkein R A →ₗ[R] SkeinModule o R A :=
    (SkeinModule.map (thickenedOrientation annulusOrientation) o R A T).comp Φ.toLinearMap
    with hΨdef
  have hband : ∀ (j : ℤ) (P : R[X]),
      threadFamily o A (fun _ : Fin 1 => P)
          (fun _ p => KCF.shell (Lens.tubeCover T)
            (fun _ : ℝ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))
            (torusSlopeBand 1 j p)) =
        Ψ (solidTorusClass R A (aeval (threaded A detForm (1, j)) P)) := fun j P => by
    have hj : IsCoprime (1 : ℤ) j := isCoprime_one_left
    rw [Lens.shell_tubeCover hT hTinj hTo,
      ← SkeinModule.map_thread_comp (hT.comp Lens.contMDiff_shell) (hTinj.comp Lens.injective_shell)
        (fun x => Manifold.Orientation.PreservesAt.comp (hTo _) (Lens.preserves_shell x)
          (hT.mdifferentiableAt (by simp)) (Lens.contMDiff_shell.mdifferentiableAt (by simp)))
        _ (isBandFamily_torusSlopeBand hj),
      thread_torusSlopeBand_eq_aeval A hj,
      SkeinModule.map_comp hT hTinj hTo Lens.contMDiff_shell Lens.injective_shell
        Lens.preserves_shell, LinearMap.comp_apply, ← hΦ, ← Polynomial.aeval_algHom_apply Υ, hΥ]
    rfl
  refine ⟨m - m', fun e => ?_⟩
  rw [hm', hm, hband, hband, solidTorusClass_aeval_threaded_one_chebyshevS R A m',
    solidTorusClass_aeval_threaded_one_chebyshevS R A m, map_smul, map_smul, smul_smul,
    ← Units.val_mul, ← zpow_add, show m - m' + -m = -m' by ring]

/-- **Changing the framing of one component coloured by `S_e`.**  Let `c` and `c'` be families
of bands of an oriented three-manifold which differ in the component `a` only, of which they
have the same core.  There is an integer `k` such that, whatever polynomials `Q` colour the
other components and for every `e`, the threading with `S_e` on the component `a` along `c'` is
`((-1) ^ e A ^ (e (e + 2))) ^ k` times the threading along `c`. -/
theorem exists_zpow_smul_thread_update_chebyshevS (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (A : Rˣ) {n : ℕ} {c c' : Fin n → ℝ × ℝ → M}
    (hc : IsBandFamily I c) (hc' : IsBandFamily I c') (a : Fin n)
    (hne : ∀ i, i ≠ a → c' i = c i) (hcore : ∀ s, c' a (s, 0) = c a (s, 0)) :
    ∃ k : ℤ, ∀ (Q : Fin n → R[X]) (e : ℕ),
      threadFamily o A (update Q a (Chebyshev.S R e)) c' =
        ((((-1) ^ e * A ^ (e * (e + 2))) ^ k : Rˣ) : R) •
          threadFamily o A (update Q a (Chebyshev.S R e)) c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the other components and their complement
  have hrest : IsBandFamily I fun j => c (a.succAbove j) :=
    hc.reindex Fin.succAbove_right_injective
  set Lrest : FramedLink I M := ⟨bandSet fun j => c (a.succAbove j), m, _, hrest, rfl⟩
    with hLrest
  set U : TopologicalSpace.Opens M := ⟨(Lrest : Set M)ᶜ, Lrest.isClosed_coe.isOpen_compl⟩
    with hU
  have hcoreU : ∀ s, c a (s, 0) ∈ (U : Set M) := by
    rintro s ⟨j, s', t', ht', h⟩
    exact Fin.succAbove_ne a j (hc.2.2.2.1 _ _ s' t' s 0 ht' h0 h).1
  -- the tube along the core and the lifts of the two thin bands
  obtain ⟨π, hπ, ho, hπax, hπU⟩ := CoreTube.exists_isLatticeCover_tube o hE (hc.1 a) (hc.2.1 a)
    (fun s => hc.2.2.1 a s 0 h0) (fun s s' h => (hc.2.2.2.1 a a s 0 s' 0 h0 h0 h).2.2)
    (fun s => hc.2.2.2.2 a s 0 h0) U.isOpen hcoreU
  obtain ⟨ε, hε, hlift⟩ := CoreTube.exists_lift hπ ho (hc.1 a) (hc.2.1 a)
    fun s => (hπax s).symm
  obtain ⟨ε', hε', hlift'⟩ := CoreTube.exists_lift hπ ho (hc'.1 a) (hc'.2.1 a)
    fun s => (hcore s).trans (hπax s).symm
  set w : ℝ := min (min ε ε') 1 with hwdef
  have hw : 0 < w := lt_min (lt_min hε hε') one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  obtain ⟨F, hF, hFper, hFax, hFπ⟩ := hlift w (by
    rw [abs_of_pos hw]
    exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨F', hF', hF'per, hF'ax, hF'π⟩ := hlift' w (by
    rw [abs_of_pos hw]
    exact (min_le_left _ _).trans (min_le_right _ _))
  have hπe : ∀ q : EuclideanSpace ℝ (Fin 3), π (q + EuclideanSpace.single 0 1) = π q := fun q =>
    (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [one_smul]; abel⟩)
  have hmod : ∀ (d : Fin (m + 1) → ℝ × ℝ → M), IsBandFamily I (thinBand w d) →
      ∀ (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ G →
        (∀ s t, G (s + 1, t) = G (s, t) + EuclideanSpace.single 0 1) →
        (∀ s t, |t| ≤ 1 → π (G (s, t)) = d a (s, w * t)) →
        IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => G := fun d hd G hG hGper hGπ =>
    hπ.isBandFamilyMod_of_isBandFamily (b := fun _ : Fin 1 => G) (fun _ => hG)
      (IsBandFamily.of_eqOn_strip
        (hd.reindex (σ := fun _ : Fin 1 => a) fun i j _ => Subsingleton.elim i j)
        (fun _ => hπ.1.comp hG.contMDiff) (fun _ s t => by rw [hGper, hπe])
        fun _ s t ht => by rw [hGπ s t ht, thinBand_apply])
  have hBF := hmod c (hc.thinBand hw hw1) F hF hFper hFπ
  have hBF' := hmod c' (hc'.thinBand hw hw1) F' hF' hF'per hF'π
  -- in the complement of the other components
  have hπU' : ∀ q, π q ∈ U := fun q => hπU (mem_range_self q)
  have hπUc := CoreTube.isLatticeCover_codRestrict hπ U hπU'
  have hoU := CoreTube.preserves_codRestrict hπ.1 ho U hπU'
  obtain ⟨k, hk⟩ := exists_zpow_smul_thread_chebyshevS_of_axis (R := R) (o.restrictOpens U) A
    hπUc hoU hBF hBF' hFax hF'ax
  refine ⟨k, fun Q e => ?_⟩
  -- the spectators
  have hrestd : IsBandFamily I fun j => thinBand w c (a.succAbove j) :=
    (hc.thinBand hw hw1).reindex Fin.succAbove_right_injective
  have hdisj : Disjoint (range (Subtype.val : U → M))
      (bandSet fun j => thinBand w c (a.succAbove j)) := by
    rw [Subtype.range_coe_subtype]
    refine disjoint_left.2 fun x hxU hx => hxU ?_
    obtain ⟨j, s, t, ht, rfl⟩ := hx
    refine ⟨j, s, w * t, ?_, (thinBand_apply w c _ s t).symm⟩
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hw1
  obtain ⟨Λ, hΛ⟩ := KCF.exists_linearMap_thread_append (R := R) (A := A)
    (o := o.restrictOpens U) (o' := o) (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (o.restrictOpens_preserves U) hrestd hdisj fun j => Q (a.succAbove j)
  let E₁ : Fin (1 + m) ≃ Fin (m + 1) :=
    Equiv.ofBijective (Fin.addCases (fun _ : Fin 1 => a) a.succAbove) <| by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨fun i => ?_, by simp [add_comm]⟩
      rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
      · exact ⟨Fin.castAdd m 0, by simp⟩
      · exact ⟨Fin.natAdd 1 j, by simp⟩
  have key : ∀ (d : Fin (m + 1) → ℝ × ℝ → M) (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsBandFamily I d → (∀ i, i ≠ a → d i = c i) →
      (hG : IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => G) →
      (∀ s t, |t| ≤ 1 → π (G (s, t)) = d a (s, w * t)) →
      threadFamily o A (update Q a (Chebyshev.S R e)) d =
        Λ (threadFamily (o.restrictOpens U) A (fun _ : Fin 1 => Chebyshev.S R e)
          fun _ p => (⟨π (G p), hπU' (G p)⟩ : U)) := by
    intro d G hd hdc hG hGπ
    rw [hΛ 1 _ _ (hπUc.isBandFamily hG), ← thread_thinBand o A hd hw hw1,
      ← KCF.thread_comp_equiv E₁ (update Q a (Chebyshev.S R e)) (thinBand w d)]
    have hP : (fun i => update Q a (Chebyshev.S R e) (E₁ i)) =
        Fin.append (fun _ : Fin 1 => Chebyshev.S R e) fun j => Q (a.succAbove j) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp [E₁]
      | right j => simp [E₁]
    rw [hP]
    refine KCF.thread_congr_of_eqOn (fun i s t ht => ?_) _
    induction i using Fin.addCases with
    | left i => simp [E₁, hGπ s t ht, thinBand_apply]
    | right j =>
      simp [E₁, thinBand_apply, hdc _ (Fin.succAbove_ne a j)]
  rw [key c' F' hc' hne hBF' hF'π, key c F hc (fun _ _ => rfl) hBF hFπ, hk e, map_smul]

end Skein
