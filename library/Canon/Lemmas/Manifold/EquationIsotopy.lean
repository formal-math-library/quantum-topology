/-
Isotopies which follow a path of submanifolds of codimension two with their local equations.
-/
import Canon.Lemmas.Manifold.EquationCurves
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Lemmas.Manifold.TimeFlow

/-!
# Isotopies follow paths of local equations

Let `Z t` be a path of submanifolds of codimension two of a manifold, given by local equations
which depend on the time and are regular at each time.  If the equations do not depend on the time
outside a compact set, there is an isotopy with compact support which carries `Z 0` to `Z t` and the
equations of `Z t` to those of `Z 0`, up to factors and conjugation.

## Main results

* `Manifold.IsEquationSystem.exists_isotopy`: the isotopy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- Near a zero of a function which is regular at the time of the zero there is a field of speed one
along which the function is constant. -/
theorem exists_local_timeField {U : Set (ℝ × M)} (hU : IsOpen U) {f : ℝ × M → ℂ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ f U) {p : ℝ × M} (hp : p ∈ U)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f (p.1, y)) p.2)) :
    ∃ O ∈ 𝓝 p, ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun q => (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) O ∧
      ∀ q ∈ O, q ∈ U ∧ (Y q : ℝ × E).1 = 1 ∧ derivAlong Y f q = 0 ∧
        (HasDerivAt (fun t => f (t, q.2)) 0 q.1 → (Y q : ℝ × E).2 = 0) := by
  obtain ⟨g, hg, hgf⟩ : ∃ g : ℝ × M → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ g ∧
      ∀ᶠ q in 𝓝 p, g q = f q := by
    obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ).prod I) p).mem_iff.1
      (hU.mem_nhds hp)
    refine ⟨fun q => r q • f q, contMDiff_of_tsupport fun q hq => r.contMDiffAt.smul
      (hf.contMDiffAt (hU.mem_nhds (hr (tsupport_smul_subset_left (r : ℝ × M → ℝ) f hq)))), ?_⟩
    filter_upwards [r.eventuallyEq_one] with q hq
    simp [hq]
  -- the derivatives of the parts of the function
  have hgd : ∀ q, MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) g q := fun q =>
    hg.mdifferentiableAt (by simp)
  let D : ℝ × M → ℝ × E →L[ℝ] ℂ := fun q => mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) g q
  let F : Fin 3 → ℝ × M → ℝ := ![Prod.fst, fun q => (g q).re, fun q => (g q).im]
  have hF0 : ∀ q (v : ℝ × E), mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (F 0) q v = v.1 := fun q v =>
    congrArg (fun L : ℝ × E →L[ℝ] ℝ => L v) mfderiv_fst
  have hF1 : ∀ q (v : ℝ × E), mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (F 1) q v = (D q v).re :=
    fun q v => congrArg (fun L : ℝ × E →L[ℝ] ℝ => L v)
      (Complex.reCLM.hasMFDerivAt.comp q (hgd q).hasMFDerivAt).mfderiv
  have hF2 : ∀ q (v : ℝ × E), mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (F 2) q v = (D q v).im :=
    fun q v => congrArg (fun L : ℝ × E →L[ℝ] ℝ => L v)
      (Complex.imCLM.hasMFDerivAt.comp q (hgd q).hasMFDerivAt).mfderiv
  have hF : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (F l) := fun l => by
    fin_cases l
    · exact contMDiff_fst
    · exact Complex.reCLM.contDiff.contMDiff.comp hg
    · exact Complex.imCLM.contDiff.contMDiff.comp hg
  have hD : ∀ c : ℂ, ∃ u : E, D p (0, u) = c := fun c => by
    obtain ⟨u, hu⟩ := hs c
    have h1 : (fun y => f (p.1, y)) =ᶠ[𝓝 p.2] g ∘ fun y => (p.1, y) :=
      ((Continuous.prodMk_right p.1).continuousAt.eventually hgf).mono fun y hy => hy.symm
    have h2 := (hgd p).hasMFDerivAt.comp p.2
      ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) p.1 p.2).prodMk (hasMFDerivAt_id p.2))
    exact ⟨u, (congrArg (fun L : E →L[ℝ] ℂ => L u) (h1.mfderiv_eq.trans h2.mfderiv)).symm.trans hu⟩
  have hon : ∀ w : Fin 3 → ℝ, ∃ v : TangentSpace (𝓘(ℝ, ℝ).prod I) p,
      ∀ l, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (F l) p v = w l := fun w => by
    obtain ⟨u, hu⟩ := hD ((⟨w 1, w 2⟩ : ℂ) - D p (w 0, 0))
    have h3 : D p (w 0, u) = ⟨w 1, w 2⟩ := by
      have h : ((w 0, u) : ℝ × E) = (w 0, 0) + (0, u) := by simp
      rw [h, map_add, hu, add_sub_cancel]
    refine ⟨((w 0, u) : ℝ × E), fun l => ?_⟩
    fin_cases l
    · exact hF0 p _
    · exact (hF1 p _).trans (congrArg Complex.re h3)
    · exact (hF2 p _).trans (congrArg Complex.im h3)
  obtain ⟨O, hO, hZ⟩ := exists_local_fields_mfderiv_eq_single hF hon
  choose Z hZs hZ using hZ
  let T : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q := fun _ => ((1 : ℝ), (0 : E))
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (derivAlong T g) := fun q =>
    contMDiffAt_mfderiv_section isOpen_univ (mem_univ q) hg.contMDiffOn
      (contMDiff_timeField.contMDiffAt (x := q))
  refine ⟨O ∩ {q | q ∈ U ∧ ∀ᶠ r in 𝓝 q, g r = f r},
    inter_mem hO ((hU.eventually_mem hp).and hgf.eventually_nhds), fun q =>
      T q - ((derivAlong T g q).re • Z 1 q + (derivAlong T g q).im • Z 2 q), ?_, fun q hq => ?_⟩
  · refine (contMDiff_timeField.contMDiffOn.sub_section (ContMDiffOn.add_section
      (ContMDiffOn.smul_section ?_ (hZs 1)) (ContMDiffOn.smul_section ?_ (hZs 2)))).mono
        inter_subset_left
    · exact (Complex.reCLM.contDiff.contMDiff.comp hT).contMDiffOn
    · exact (Complex.imCLM.contDiff.contMDiff.comp hT).contMDiffOn
  · have h1 : ∀ l : Fin 3, l ≠ 0 → (Z l q : ℝ × E).1 = 0 := fun l hl =>
      (hF0 q (Z l q)).symm.trans ((hZ l q hq.1 0).trans (Pi.single_eq_of_ne hl.symm 1))
    have h2 : D q (Z 1 q) = 1 := Complex.ext
      ((hF1 q (Z 1 q)).symm.trans ((hZ 1 q hq.1 1).trans (Pi.single_eq_same 1 1)))
      ((hF2 q (Z 1 q)).symm.trans ((hZ 1 q hq.1 2).trans (Pi.single_eq_of_ne (by decide) 1)))
    have h3 : D q (Z 2 q) = Complex.I := Complex.ext
      ((hF1 q (Z 2 q)).symm.trans ((hZ 2 q hq.1 1).trans (Pi.single_eq_of_ne (by decide) 1)))
      ((hF2 q (Z 2 q)).symm.trans ((hZ 2 q hq.1 2).trans (Pi.single_eq_same 2 1)))
    refine ⟨hq.2.1, ?_, ?_, fun h => ?_⟩
    · change (1 : ℝ) - ((derivAlong T g q).re * (Z 1 q : ℝ × E).1 +
        (derivAlong T g q).im * (Z 2 q : ℝ × E).1) = 1
      rw [h1 1 (by decide), h1 2 (by decide), mul_zero, mul_zero, add_zero, sub_zero]
    · rw [← derivAlong_congr hq.2.2]
      have h4 : ∀ (L : ℝ × E →L[ℝ] ℂ) (u v w : ℝ × E), L v = 1 → L w = Complex.I →
          L (u - ((L u).re • v + (L u).im • w)) = 0 := fun L u v w hv hw => by
        rw [map_sub, map_add, map_smul, map_smul, hv, hw, Complex.real_smul, Complex.real_smul,
          mul_one, Complex.re_add_im, sub_self]
      exact h4 (D q) _ _ _ h2 h3
    · have h4 : derivAlong T g q = 0 := by
        have h5 := (hgd q).hasMFDerivAt.comp q.1 ((hasMFDerivAt_id q.1).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q.2 q.1))
        have h6 : (g ∘ fun t => (t, q.2)) =ᶠ[𝓝 q.1] fun t => f (t, q.2) :=
          (Continuous.prodMk_left q.2).continuousAt.eventually hq.2.2
        exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (h5.mfderiv.symm.trans
          (h6.mfderiv_eq.trans h.hasFDerivAt.hasMFDerivAt.mfderiv))).trans (one_smul ℝ 0)
      change (0 : E) - ((derivAlong T g q).re • (Z 1 q : ℝ × E).2 +
        (derivAlong T g q).im • (Z 2 q : ℝ × E).2) = 0
      rw [h4, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero, sub_zero]

variable [SigmaCompactSpace M] {ι : Type*} {Z : Set (ℝ × M)} {U : ι → Set (ℝ × M)}
  {f : ι → ℝ × M → ℂ} {K S : Set M}

namespace IsEquationSystem

/-- There is a field of speed one which multiplies the local equations by factors. -/
theorem exists_timeField (h : IsEquationSystem (𝓘(ℝ, ℝ).prod I) Z U f) (hZ : IsClosed Z)
    (hs : ∀ i p, p ∈ U i → p ∈ Z → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f i (p.1, y)) p.2))
    (hKS : ∀ p ∈ Z, ∃ i, p ∈ U i ∧ ∀ᶠ q in 𝓝 p, q.2 ∉ K ∨ q.2 ∈ S →
      HasDerivAt (fun t => f i (t, q.2)) 0 q.1) :
    ∃ W : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q,
      ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun q => (⟨q, W q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) ∧
      ∀ q, (W q : ℝ × E).1 = 1 ∧ (q.2 ∉ K ∨ q.2 ∈ S → (W q : ℝ × E).2 = 0) ∧
        ∀ i, q ∈ U i → IsScaledAt W (f i) q := by
  have hfs {i} {q : ℝ × M} (hq : q ∈ U i) :
      ∀ᶠ r in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (f i) r := by
    filter_upwards [(h.isOpen i).mem_nhds hq] with r hr
    exact (h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hr)
  have ht : ∀ q : ℝ × M, Convex ℝ {v : TangentSpace (𝓘(ℝ, ℝ).prod I) q |
      (v : ℝ × E).1 = 1 ∧ (q.2 ∉ K ∨ q.2 ∈ S → (v : ℝ × E).2 = 0)} :=
    fun q v hv w hw a b _ _ hab => ⟨by
      change a * (v : ℝ × E).1 + b * (w : ℝ × E).1 = 1
      rw [hv.1, hw.1, mul_one, mul_one, hab], fun hq => by
      change a • (v : ℝ × E).2 + b • (w : ℝ × E).2 = 0
      rw [hv.2 hq, hw.2 hq, smul_zero, smul_zero, add_zero]⟩
  obtain ⟨W, hW, hW1⟩ := exists_field_isScaledAt ht (P := fun q => {g | ∃ i, q ∈ U i ∧ g = f i})
    fun p => by
      by_cases hp : p ∈ Z
      · obtain ⟨i, hi, hiK⟩ := hKS p hp
        obtain ⟨O, hO, Y, hY, hYO⟩ := exists_local_timeField (I := I) (f := f i) (p := p)
          (h.isOpen i) (h.contMDiffOn i) hi (hs i p hi hp)
        refine ⟨interior (O ∩ {q | q.2 ∉ K ∨ q.2 ∈ S → HasDerivAt (fun t => f i (t, q.2)) 0 q.1}),
          interior_mem_nhds.2 (inter_mem hO hiK), Y,
          hY.mono (interior_subset.trans inter_subset_left), fun q hq => ?_⟩
        have hqO := hYO q (interior_subset hq).1
        refine ⟨⟨hqO.2.1, fun hq' => hqO.2.2.2 ((interior_subset hq).2 hq')⟩, ?_⟩
        rintro _ ⟨j, hj, rfl⟩
        refine IsScaledAt.of_isConformalAt ?_ (hfs hqO.1) (h.isConformalAt hj hqO.1) ⟨0, ?_⟩
        · filter_upwards [isOpen_interior.mem_nhds hq] with r hr
          exact hY.contMDiffAt (mem_of_superset (mem_interior_iff_mem_nhds.1 hr) inter_subset_left)
        · filter_upwards [isOpen_interior.mem_nhds hq] with r hr
          exact ⟨contMDiffAt_const, by simp [(hYO r (interior_subset hr).1).2.2.1]⟩
      · refine ⟨Zᶜ, hZ.isOpen_compl.mem_nhds hp, fun _ => ((1 : ℝ), (0 : E)),
          contMDiff_timeField.contMDiffOn, fun q hq => ⟨⟨rfl, fun _ => rfl⟩, ?_⟩⟩
        rintro _ ⟨i, hi, rfl⟩
        exact IsScaledAt.of_ne_zero (.of_forall contMDiff_timeField) (hfs hi)
          fun h0 => hq ((h.eq_zero_iff hi).1 h0)
  exact ⟨W, hW, fun q => ⟨(hW1 q).1.1, (hW1 q).1.2, fun i hi => (hW1 q).2 _ ⟨i, hi, rfl⟩⟩⟩

variable [I.Boundaryless]

/-- **Isotopies follow paths of local equations**: there is an isotopy with compact support which
carries the submanifold at the time zero, with its local equations, to that at the time `t`. -/
theorem exists_isotopy (h : IsEquationSystem (𝓘(ℝ, ℝ).prod I) Z U f) (hZ : IsClosed Z)
    (hs : ∀ i p, p ∈ U i → p ∈ Z → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f i (p.1, y)) p.2))
    (hK : IsCompact K) (hKS : ∀ p ∈ Z, ∃ i, p ∈ U i ∧ ∀ᶠ q in 𝓝 p, q.2 ∉ K ∨ q.2 ∈ S →
      HasDerivAt (fun t => f i (t, q.2)) 0 q.1) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧
      (∀ t x, x ∉ K ∨ x ∈ S → ψ t x = x) ∧ (∀ t x, (t, ψ t x) ∈ Z ↔ (0, x) ∈ Z) ∧
      ∀ t i j x, (t, ψ t x) ∈ U i → (0, x) ∈ U j →
        IsConformalAt I (fun y => f i (t, ψ t y)) (fun y => f j (0, y)) x := by
  obtain ⟨W, hW, hW1⟩ := h.exists_timeField hZ hs hKS
  obtain ⟨ψ, hψ, hψW, hψS⟩ := exists_isotopy_of_timeField hW (fun q => (hW1 q).1) hK
    fun q hq => (hW1 q).2.1 (.inl hq)
  have hcurve := h.isConformalAt_of_curves (X := W) (g := fun _ => 1) hZ
    (fun p hp => mem_iUnion.2 ((hKS p hp).imp fun _ h => h.1))
    (Φ := fun p : ℝ × M => (p.1, ψ p.1 p.2)) (contMDiff_fst.prodMk hψ.1) contMDiff_const
    (fun p i hi => (hW1 _).2.2 i hi) fun p => by simpa only [one_smul] using hψW p.2 p.1
  simp only [show ∀ x, ψ 0 x = x from fun x => by rw [hψ.2.1]; rfl] at hcurve
  exact ⟨ψ, hψ, fun t x hx => hψS x (fun t => (hW1 (t, x)).2.1 hx) t,
    fun t x => (hcurve t x).1, fun t i j x => (hcurve t x).2 i j⟩

end IsEquationSystem

end Manifold
