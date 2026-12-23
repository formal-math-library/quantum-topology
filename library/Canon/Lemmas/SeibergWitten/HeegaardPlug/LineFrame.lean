/-
Frames on the lines through the surface of a Heegaard plug.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames

/-!
# Frames on the lines through the surface

In the plug the lines through the surface are coordinates in which the one-form is the differential
of the time, and the two-form is the area of the surface. So there are metrics that fit to both and
whose quarter turn is the one of the surface.

## Main results

* `SeibergWitten.HeegaardPlug.IsSmoothChart.exists_frame`: frames in such coordinates.
* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_lineFrame`: frames in the plug.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Frames in coordinates** in which the one-form is the differential of the last one and the
two-form is an area of the planes: their metrics fit to both, and the quarter turn is the one of the
planes. -/
theorem IsSmoothChart.exists_frame {F : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hF : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F) (hα : IsSmoothForm (𝓡 3) α)
    (hη : ∀ p ∈ F.source, ∀ v : ℂ × ℝ,
      (η (F p) fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p v) = v.2)
    (h0 : ∀ p ∈ F.source, ∀ v : ℂ × ℝ, extDeriv (𝓡 3) α (F p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (0, 1), mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p v] = 0)
    (hpos : ∀ p ∈ F.source, 0 < extDeriv (𝓡 3) α (F p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (1, 0), mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (I, 0)]) :
    ∃ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f (F '' F.source) ∧
      ∀ p ∈ F.source, IsUnitAt α η f (F p) ∧ ∀ w : ℂ, TurnsTo η f (F p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (w, 0)) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (I * w, 0)) := by
  let m (p : ℂ × ℝ) : ℝ := pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F (extDeriv (𝓡 3) α) p
    (![(1, 0), (I, 0)] : Fin 2 → ℂ × ℝ)
  have hmα (p : ℂ × ℝ) : m p = extDeriv (𝓡 3) α (F p) ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (1, 0),
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (I, 0)] := by
    refine (pullback_apply _ _ _ _).trans (congrArg (extDeriv (𝓡 3) α (F p)) (funext fun i => ?_))
    fin_cases i <;> rfl
  have hms : ContDiffOn ℝ ∞ m F.source := fun p hp => by
    have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, ℂ × ℝ)) (f := F) (x := p)
      (η := extDeriv (𝓡 3) α) (eventually_of_mem (F.open_source.mem_nhds hp) fun q hq =>
        hF.contMDiffOn.contMDiffAt (F.open_source.mem_nhds hq)) (hα.extDeriv.contDiffWithinAt _)
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h1
    exact ((ContinuousAlternatingMap.apply ℝ (ℂ × ℝ) ℝ
      ![(1, 0), (I, 0)]).contDiff.comp_contDiffAt p h1).contDiffWithinAt
  have hm (p : ℂ × ℝ) (hp : p ∈ F.source) : 0 < m p := (hpos p hp).trans_eq (hmα p).symm
  let r (p : ℂ × ℝ) : ℝ := (√(m p))⁻¹
  have hr (p : ℂ × ℝ) (hp : p ∈ F.source) : r p ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (hm p hp))).ne'
  let e (p : ℂ × ℝ) : Fin 3 → ℂ × ℝ := ![(0, 1), (r p, 0), (r p * I, 0)]
  let w (k : Fin 3) (p : ℂ × ℝ) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p := e p k
  have hw : IsLocalFrameOn 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ w F.source := by
    have h1 (p : ℂ × ℝ) (hp : p ∈ F.source) : LinearIndependent ℝ (e p) := by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      rw [Fin.sum_univ_three] at hg
      have h2 := congrArg Prod.snd hg
      have h3 := congrArg (re ∘ Prod.fst) hg
      have h4 := congrArg (im ∘ Prod.fst) hg
      simp [e, hr p hp] at h2 h3 h4
      intro i
      fin_cases i
      exacts [h2, h3, h4]
    refine ⟨fun {p} hp => h1 p hp,
      fun {p} hp => ((h1 p hp).span_eq_top_of_card_eq_finrank' (by simp)).ge, fun k => ?_⟩
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    have h2 : ContDiffOn ℝ ∞ (fun p => (r p : ℂ)) F.source :=
      ofRealCLM.contDiff.comp_contDiffOn ((hms.sqrt fun p hp => (hm p hp).ne').inv fun p hp =>
        (Real.sqrt_pos.2 (hm p hp)).ne')
    fin_cases k
    exacts [contDiffOn_const, h2.prodMk contDiffOn_const,
      (h2.mul contDiffOn_const).prodMk contDiffOn_const]
  refine ⟨pushedFrame 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F w, hF.isLocalFrameOn_pushedFrame hw subset_rfl,
    fun p hp => ?_⟩
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p
  have hf (k : Fin 3) : pushedFrame 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F w k (F p) = D (e p k) :=
    pushedFrame_apply hp k
  have hηf : (fun k => η (F p) fun _ => pushedFrame 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F w k (F p)) =
      ![1, 0, 0] := by
    funext k
    rw [hf]
    refine (hη p hp _).trans ?_
    fin_cases k <;> rfl
  refine ⟨⟨fun a b => ?_, ?_⟩, fun v => ?_⟩
  · refine (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) α (F p)) _ a
      b).trans (congrArg (· ⬝ᵥ _) ?_)
    rw [hηf]
    simp only [hf]
    obtain ⟨B, hB⟩ := EmbeddedContact.exists_pairing (E := EuclideanSpace ℝ (Fin 3))
    have h1 : r p * (r p * m p) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hm p hp).le, inv_mul_cancel₀ (hm p hp).ne']
    funext k
    fin_cases k
    · have h2 : e p 1 = r p • (1, 0) := by simp [e]
      have h3 : e p 2 = r p • (I, 0) := by simp [e]
      change extDeriv (𝓡 3) α (F p) ![D (e p 1), D (e p 2)] = 1
      rw [h2, h3, map_smul, map_smul, ← h1, hmα]
      refine ((hB _ _ _).symm.trans ?_).trans (congrArg (fun t => r p * (r p * t)) (hB _ _ _))
      rw [map_smul, map_smul]
      rfl
    · exact (EmbeddedContact.form_swap _ _ _).trans (neg_eq_zero.2 (h0 p hp (e p 2)))
    · exact h0 p hp (e p 1)
  · rw [hηf]
    simp
  · have h1 (a : Fin 3 → ℝ) : ∑ k, a k • pushedFrame 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F w k (F p) =
        D (∑ k, a k • e p k) := by
      simp only [hf, map_sum, map_smul]
      rfl
    have h2 := hr p hp
    refine ⟨![0, v.re / r p, v.im / r p], (congrArg D ?_).trans (h1 _).symm,
      (congrArg D ?_).trans (h1 _).symm⟩
    · rw [Fin.sum_univ_three]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [e, h2]
    · rw [hηf, Fin.sum_univ_three]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [e, h2, cross_apply]

variable {X S : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}

/-- The two-form on the lines through the surface. -/
theorem IsPlugPair.extDeriv_strip (h : IsPlugPair E P u α η) {q : S × ℝ}
    (hq : q ∈ P.strip.source) (v w : ℂ × ℝ) : extDeriv (𝓡 3) α (P.strip q)
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q v,
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q w] =
      u * extDeriv 𝓘(ℝ, ℂ) μ q.1 ![v.1, w.1] := by
  rw [h.extDeriv_core (P.strip_target (P.strip.map_source hq))]
  refine congrArg (u * ·) ?_
  have h2 := congrArg (fun A => A ![v, w]) (P.extDeriv_strip q hq)
  simp only [pullback_apply, mfderiv_fst] at h2
  refine Eq.trans (congrArg _ ?_) (h2.trans (congrArg _ ?_)) <;>
  · funext j
    fin_cases j <;> rfl

/-- The one-form on the lines through the surface. -/
theorem IsPlugPair.coform_strip (h : IsPlugPair E P u α η) {q : S × ℝ}
    (hq : q ∈ P.strip.source) (v : ℂ × ℝ) : (η (P.strip q)
      fun _ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q v) = v.2 := by
  rw [h.coform_core _ (interior_subset (P.strip_target (P.strip.map_source hq)))]
  refine Eq.trans (congrArg (differential (𝓡 3) P.time (P.strip q)) (funext fun i => ?_))
    ((differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) _).trans
      (P.mfderiv_time_strip hq v))
  rw [Subsingleton.elim i 0]
  rfl

/-- The derivative of the inverse of a holomorphic chart is the multiplication by a number. -/
theorem exists_hasMFDerivAt_chartAt_symm {p : S} {z : ℂ} (hz : z ∈ (chartAt ℂ p).target) :
    ∃ d : ℂ, d ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm z
      (ContinuousLinearMap.mul ℝ ℂ d) := by
  have hφ : (chartAt ℂ p).MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) := mdifferentiable_chart p
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt
    ((mdifferentiable_chart (I := 𝓘(ℂ)) p).mdifferentiableAt ((chartAt ℂ p).map_target hz))
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm z
  have h1 (v : ℂ) : A 1 * B v = v := by
    have h1 := hφ.comp_symm_deriv hz
    rw [hA.mfderiv] at h1
    refine Eq.trans ?_ (congrArg (fun A => A v) h1)
    refine (mul_comm _ _).trans ((A.map_smul (B v) 1).symm.trans (congrArg A (mul_one _)))
  have h2 : A 1 ≠ 0 := left_ne_zero_of_mul_eq_one (h1 1)
  have h3 : B = ContinuousLinearMap.mul ℝ ℂ (A 1)⁻¹ := ContinuousLinearMap.ext fun v =>
    (inv_mul_cancel_left₀ h2 _).symm.trans (congrArg _ (h1 v))
  exact ⟨(A 1)⁻¹, inv_ne_zero h2, h3 ▸ (hφ.mdifferentiableAt_symm hz).hasMFDerivAt⟩

/-- **Frames on the lines through the surface**: their metrics fit to both one-forms, and the
quarter turn is the one of the surface. -/
theorem IsPlugPair.exists_lineFrame (h : IsPlugPair E P u α η) (hu : 0 < u)
    (hμ : IsAreaPrimitive a b c μ) (p₀ : S) : ∃ U ∈ 𝓝 p₀, IsOpen U ∧
      ∃ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f
          (P.strip '' (P.strip.source ∩ Prod.fst ⁻¹' U)) ∧
        ∀ q ∈ P.strip.source, q.1 ∈ U → IsUnitAt α η f (P.strip q) ∧ ∀ w : ℂ,
          TurnsTo η f (P.strip q)
            (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (w, (0 : ℝ)))
            (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q (I * w, (0 : ℝ))) := by
  let φ := chartAt ℂ p₀
  let F : OpenPartialHomeomorph (ℂ × ℝ) M := (φ.symm.prod (.refl ℝ)).trans P.strip
  have hFs (p : ℂ × ℝ) : p ∈ F.source ↔ p.1 ∈ φ.target ∧ (φ.symm p.1, p.2) ∈ P.strip.source := by
    simp [F]
  have hF : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map φ.symm id)
        (φ.target ×ˢ univ) := contMDiffOn_chart_symm.prodMap (contMDiff_id (M := ℝ)).contMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map φ id)
        (φ.source ×ˢ univ) := contMDiffOn_chart.prodMap (contMDiff_id (M := ℝ)).contMDiffOn
    have h3 : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F :=
      ⟨P.isSmoothChart_strip.contMDiffOn.comp (h1.mono inter_subset_left) inter_subset_right,
        h2.comp (P.isSmoothChart_strip.contMDiffOn_symm.mono inter_subset_left) inter_subset_right⟩
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
  have hD (p : ℂ × ℝ) (hp : p ∈ F.source) : ∃ d : ℂ, d ≠ 0 ∧ ∀ v : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p v = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip
        (φ.symm p.1, p.2) ((d * v.1, v.2) : ℂ × ℝ) := by
    obtain ⟨hz, hq⟩ := (hFs p).1 hp
    obtain ⟨d, hd0, hd⟩ := exists_hasMFDerivAt_chartAt_symm hz
    refine ⟨d, hd0, fun v => ?_⟩
    have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Prod.map φ.symm id) p
        ((ContinuousLinearMap.mul ℝ ℂ d).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
      have h1 := hd.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.2)
      rw [hd.mfderiv, mfderiv_id] at h1
      exact h1
    have h2 := ((P.isSmoothChart_strip.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt.comp p
      h1).mfderiv
    have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F p := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact congrArg (fun A => A v) (h3.trans h2)
  obtain ⟨f, hf, hfF⟩ : ∃ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f (F '' F.source) ∧
      ∀ p ∈ F.source, IsUnitAt α η f (F p) ∧ ∀ w : ℂ, TurnsTo η f (F p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (w, 0)) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) F p (I * w, 0)) := by
    refine hF.exists_frame h.isSmoothForm (fun p hp v => ?_) (fun p hp v => ?_) fun p hp => ?_ <;>
      obtain ⟨d, hd0, hd⟩ := hD p hp
    · rw [hd]
      exact h.coform_strip ((hFs p).1 hp).2 _
    · rw [hd, hd]
      refine (h.extDeriv_strip ((hFs p).1 hp).2 _ _).trans (mul_eq_zero_of_right u ?_)
      exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (mul_zero d)
    · rw [hd, hd]
      refine lt_of_lt_of_eq ?_ (h.extDeriv_strip ((hFs p).1 hp).2 _ _).symm
      have hq := ((hFs p).1 hp).2
      rw [P.strip_source] at hq
      have h1 := mul_pos hu (hμ.extDeriv_pos _ hq.1 d hd0)
      rw [← mul_one d, mul_left_comm, mul_one I] at h1
      exact h1
  have hF' (q : S × ℝ) (hq : q ∈ P.strip.source) (hqU : q.1 ∈ φ.source) :
      ∃ p ∈ F.source, (φ.symm p.1, p.2) = q := by
    have h1 : (φ.symm (φ q.1), q.2) = q := Prod.ext (φ.left_inv hqU) rfl
    exact ⟨(φ q.1, q.2), (hFs _).2 ⟨φ.map_source hqU, h1.symm ▸ hq⟩, h1⟩
  refine ⟨φ.source, φ.open_source.mem_nhds (mem_chart_source ℂ p₀), φ.open_source, f, hf.mono ?_,
    fun q hq hqU => ?_⟩
  · rintro _ ⟨q, ⟨hq, hqU⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hF' q hq hqU
    exact ⟨p, hp, rfl⟩
  · obtain ⟨p, hp, rfl⟩ := hF' q hq hqU
    refine ⟨(hfF p hp).1, fun w => ?_⟩
    obtain ⟨d, hd0, hd⟩ := hD p hp
    have h1 := (hfF p hp).2 (d⁻¹ * w)
    rw [hd, hd, mul_inv_cancel_left₀ hd0, mul_left_comm, mul_inv_cancel_left₀ hd0] at h1
    exact h1

end SeibergWitten.HeegaardPlug
