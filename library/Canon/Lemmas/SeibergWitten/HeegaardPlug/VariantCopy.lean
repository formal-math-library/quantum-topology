/-
Isometric copies of variants of the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# Copies of variants of the field of a plug

A diffeomorphism that moves nothing off the handles carries a variant of the field of a plug to one.
The zeros are turned only, so they stay simple.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCopy.isSimpleZero`: the zeros of a copy are simple.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.of_isCopy`: a copy of a variant is a variant.
-/

open Filter Manifold Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G G' : ExactField o}
  {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The coordinates of the space. -/
private def coordinates : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.re, v.1.im, v.2]
  invFun c := (⟨c 0, c 1⟩, c 2)
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by simp
  right_inv c := by ext i; fin_cases i <;> simp

namespace ExactField.IsCopy

variable (h : G.IsCopy G' Φ)
include h

/-- **The image of a simple zero is simple** if the space is only turned near it. -/
theorem isSimpleZero {s : SignType} {z : M} (hz : G.IsSimpleZero s z)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : ∀ᶠ y in 𝓝 z, ∀ v,
      mfderiv (𝓡 3) (𝓡 3) Φ y (G.vector v y) = G'.vector (R *ᵥ v) (Φ y)) :
    G'.IsSimpleZero s (Φ z) := by
  have h1 (v : Fin 3 → ℝ) : v ⬝ᵥ v = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) :=
    h.dotProduct_eq _ _ _ (hR.self_of_nhds v)
  have h2 : R.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact hv (dotProduct_self_eq_zero.1 (by rw [h1, hv0, dotProduct_zero]))
  have hRt : R * Rᵀ = 1 := by
    have h3 := (forall_dotProduct_self_iff (A := Rᵀ) (B := 1) (by simpa) (by simp)).1
      fun u v huv => by
        rw [transpose_transpose, transpose_one, one_mulVec] at huv
        rw [h1, huv]
    simpa using h3
  have hRt' : Rᵀ * R = 1 := mul_eq_one_comm.1 hRt
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hR
  have hf (y : M) (hy : y ∈ U) : G'.field (Φ y) = R *ᵥ G.field y := by
    have h3 := (h.mfderiv_field y).symm.trans (hU y hy _)
    rw [← G'.coord_vector (Φ y) (G'.field (Φ y)), h3, G'.coord_vector]
  obtain ⟨hz0, hz1, f, ρ, hfs, hf0, rfl, hρ, hfi, hfp⟩ := hz
  let Q : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := toLin'OfInv hRt' hRt
  refine ⟨(h.field_eq_zero_iff _).2 hz0, ?_, ?_⟩
  · have h3 : map G'.field (𝓝 (Φ (f 0))) = map Q (map G.field (𝓝 (f 0))) := by
      have h4 : map Φ (𝓝 (f 0)) = 𝓝 (Φ (f 0)) := Φ.toHomeomorph.map_nhds_eq _
      rw [← h4, Filter.map_map, Filter.map_map]
      exact map_congr (eventually_of_mem (hUo.mem_nhds hzU) hf)
    have h4 : map Q (𝓝 0) = 𝓝 (Q 0) :=
      Q.toContinuousLinearEquiv.toHomeomorph.map_nhds_eq 0
    rw [h3, ← map_zero Q, ← h4]
    exact map_mono hz1
  let B : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
    (coordinates.trans (Q.symm.trans coordinates.symm)).toContinuousLinearEquiv
  have hB (v : ℂ × ℝ) : R *ᵥ coordinates (B v) = coordinates v :=
    (congrArg Q (coordinates.apply_symm_apply _)).trans (Q.apply_symm_apply _)
  let φ : OpenPartialHomeomorph (ℂ × ℝ) M := (B.toHomeomorph.transOpenPartialHomeomorph
    (f.trans (.ofSet U hUo))).transHomeomorph Φ.toHomeomorph
  have hφ (p : ℂ × ℝ) : p ∈ φ.source ↔ B p ∈ f.source ∧ f (B p) ∈ U := .rfl
  have hφ' (y : M) (hy : y ∈ φ.target) : Φ.symm y ∈ U ∧ Φ.symm y ∈ f.target := hy
  refine ⟨φ, ρ, ⟨?_, ?_⟩, (hφ 0).2 (by simp [hf0, hzU]), congrArg (fun p => Φ (f p)) (map_zero B),
    hρ, fun y hy z hz hyz => ?_, fun p hp => ?_⟩
  · exact Φ.contMDiff.comp_contMDiffOn
      (hfs.contMDiffOn.comp B.contDiff.contMDiff.contMDiffOn fun p hp => ((hφ p).1 hp).1)
  · exact B.symm.contDiff.contMDiff.comp_contMDiffOn
      (hfs.contMDiffOn_symm.comp Φ.symm.contMDiff.contMDiffOn fun y hy => (hφ' y hy).2)
  · refine Φ.symm.injective (hfi (hφ' y hy).2 (hφ' z hz).2 (Q.injective ?_))
    refine (hf _ (hφ' y hy).1).symm.trans (Eq.trans ?_ (hf _ (hφ' z hz).1))
    exact (congrArg G'.field (Φ.apply_symm_apply y)).trans
      (hyz.trans (congrArg G'.field (Φ.apply_symm_apply z)).symm)
  obtain ⟨hp1, hp2⟩ := (hφ p).1 hp
  obtain ⟨h3, h4⟩ := hfp (B p) hp1
  have h5 := (Φ.contMDiff.mdifferentiableAt (x := f (B p)) (by simp)).hasMFDerivAt
  constructor
  · have h6 (w : TangentSpace (𝓡 3) (f (B p))) :
        mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) G'.field (Φ (f (B p))) (mfderiv (𝓡 3) (𝓡 3) Φ (f (B p)) w) =
          Q (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) G.field (f (B p)) w) := by
      have h7 := mfderiv_comp (f (B p)) (G'.contMDiff.mdifferentiableAt (x := Φ (f (B p)))
        (by simp)) h5.mdifferentiableAt
      have h8 := (Q.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp (f (B p))
        (G.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
          (eventually_of_mem (hUo.mem_nhds hp2) hf)
      exact congrArg (fun D => D w) (h7.symm.trans h8.mfderiv)
    have h7 (i : Fin 3) : mfderiv (𝓡 3) (𝓡 3) Φ (f (B p)) (G.vector (R i) (f (B p))) =
        G'.frame i (Φ (f (B p))) := by
      have h7 : R *ᵥ R i = Pi.single i 1 := by
        ext j
        exact (congrFun₂ hRt j i).trans (by simp [one_apply, Pi.single_apply])
      rw [hU _ hp2, h7]
      simp [vector, Pi.single_apply, ite_smul]
    have h8 : (of fun i => frameDeriv G'.frame i G'.field (φ p)) =
        R * (of fun i => frameDeriv G.frame i G.field (f (B p))) * Rᵀ := by
      ext i j
      have h8 : frameDeriv G'.frame i G'.field (φ p) =
          R *ᵥ ∑ k, R i k • frameDeriv G.frame k G.field (f (B p)) := by
        refine (congrArg _ (h7 i).symm).trans ((h6 _).trans (congrArg Q ?_))
        exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
      rw [of_apply, h8]
      simp [mul_apply, mulVec, dotProduct, mul_comm]
    rwa [h8, det_mul, det_mul, mul_right_comm, ← det_mul, hRt, det_one, one_mul]
  · intro v
    have h6 := (h5.comp p ((hfs.mdifferentiable.mdifferentiableAt hp1).hasMFDerivAt.comp p
      B.hasFDerivAt.hasMFDerivAt)).mfderiv
    refine (congrArg (fun D => D v) h6).trans ((congrArg _ (h4 (B v))).trans
      ((hU _ hp2 _).trans (congrArg (G'.vector · (φ p)) ?_)))
    have h7 (v : ℂ × ℝ) : ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] = ρ • coordinates v := by
      ext i
      fin_cases i <;> rfl
    exact (congrArg (R *ᵥ ·) (h7 (B v))).trans ((mulVec_smul _ _ _).trans
      ((congrArg (ρ • ·) (hB v)).trans (h7 v).symm))

/-- The trajectories of a copy are carried back to trajectories. -/
theorem isTrajectory_symm {γ : ℝ → M} (hγ : G'.IsTrajectory γ) :
    G.IsTrajectory (Φ.symm ∘ γ) := by
  have h1 (x : M) : mfderiv (𝓡 3) (𝓡 3) Φ.symm x (G'.vector (G'.field x) x) =
      G.vector (G.field (Φ.symm x)) (Φ.symm x) := by
    obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := Φ.surjective x
    have h1 := mfderiv_comp y (Φ.symm.contMDiff.mdifferentiableAt (x := Φ y) (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
    have h2 : Φ.symm ∘ Φ = id := funext Φ.symm_apply_apply
    rw [h2, mfderiv_id] at h1
    rw [← h.mfderiv_field]
    have h3 (z : M) (hz : z = y) :
        G.vector (G.field y) y = (G.vector (G.field z) z : EuclideanSpace ℝ (Fin 3)) := by rw [hz]
    exact (congrArg (fun D => D (G.vector (G.field y) y)) h1).symm.trans
      (h3 _ (Φ.symm_apply_apply y))
  refine fun t => ((Φ.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hγ t)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv (𝓡 3) (𝓡 3) Φ.symm (γ t)) (one_smul ℝ _)).trans ((h1 (γ t)).trans ?_)
  exact (one_smul ℝ _).symm

/-- The one-form stays the same near the points at which nothing moves. -/
theorem form_eq {x : M} (hx : ∀ᶠ y in 𝓝 x, Φ y = y) : G'.form x = G.form x := by
  have h1 : mfderiv (𝓡 3) (𝓡 3) Φ x = .id ℝ _ :=
    ((hasMFDerivAt_id x).congr_of_eventuallyEq hx).mfderiv
  ext v
  have h2 := h.form_apply x (v 0)
  have h3 (y : M) (hy : y = x) (u : EuclideanSpace ℝ (Fin 3)) :
      (G'.form y fun _ => u) = G'.form x fun _ => u := by rw [hy]
  have h4 : v = fun _ => v 0 := funext fun i => congrArg v (Fin.eq_zero i)
  rw [h4, ← h2, h1]
  exact (h3 _ hx.self_of_nhds _).symm

end ExactField.IsCopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A C : Set M}

/-- **A copy of a variant is a variant** if nothing moves off a part `C` of `A`, and the zeros are
turned only. -/
theorem PlugField.IsVariant.of_isCopy [SigmaCompactSpace M] (h : F.IsVariant A G E μ)
    (hG : G.IsCopy G' Φ) (ha : ∀ i, c.symm 0 ∉ range (a i)) (hC : IsClosed C) (hCA : C ⊆ A)
    (hΦ : ∀ x ∉ C, Φ x = x) (hF : ∀ x ∉ C, ∀ k, G'.frame k x = G.frame k x)
    (h0 : ∀ x, G.field x = 0 → Φ x = x ∧ ∃ R : Matrix (Fin 3) (Fin 3) ℝ, ∀ᶠ y in 𝓝 x, ∀ v,
      mfderiv (𝓡 3) (𝓡 3) Φ y (G.vector v y) = G'.vector (R *ᵥ v) (Φ y)) :
    F.IsVariant A G' E μ := by
  have hs {s : SignType} {z : M} (hz : G.IsSimpleZero s z) : G'.IsSimpleZero s z := by
    obtain ⟨h1, R, hR⟩ := h0 z hz.1
    exact h1 ▸ hG.isSimpleZero hz hR
  have hm {x : M} (hx : x ∈ F.middle) : Φ x = x :=
    hΦ x fun h1 => disjoint_left.1 h.disjoint (hCA h1) hx
  refine ⟨h.isClosed, h.handles_subset, h.disjoint, h.isProductAt_page,
    fun x hx k => (hF x (fun h1 => hx (hCA h1)) k).trans (h.frame_eq x hx k),
    fun x hx => (hG.form_eq ?_).trans (h.form_eq x hx), hG.hasMildZeros h.hasMildZeros,
    fun i => hs (h.isSimpleZero_lower i), fun i => hs (h.isSimpleZero_upper i), fun x hx => ?_,
    h.injective_zero, h.lt_integral, h.integral_short, fun γ hγ hγ0 ho hw => ?_⟩
  · exact eventually_of_mem (hC.isOpen_compl.mem_nhds fun h1 => hx (hCA h1)) hΦ
  · obtain ⟨y, rfl⟩ : ∃ y, Φ y = x := Φ.surjective x
    have hy := (hG.field_eq_zero_iff y).1 hx
    rw [(h0 y hy).1]
    exact h.eq_of_field_eq_zero y hy
  have hγt (t : ℝ) : Φ (Φ.symm (γ t)) = γ t := Φ.apply_symm_apply _
  have hmt {t : ℝ} (ht : Φ.symm (γ t) ∈ F.middle) : Φ.symm (γ t) = γ t :=
    (hm ht).symm.trans (hγt t)
  have hmr {x : M} (hx : x ∈ F.middle) : x ∈ range (Φ.symm ∘ γ) ↔ x ∈ range γ := by
    refine exists_congr fun t => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · exact (hmt ((show Φ.symm (γ t) = x from h1) ▸ hx)).symm.trans h1
    · exact Φ.symm_apply_eq.2 (h1.trans (hm hx).symm)
  have h1 : G.field (Φ.symm (γ 0)) ≠ 0 := by
    rwa [ne_eq, ← hG.field_eq_zero_iff, hγt]
  have h2 (t : ℝ) : Φ.symm (γ t) ∉ F.outside := fun h2 =>
    ho t (hmt (.inl (.inr h2)) ▸ h2)
  have h3 (t : ℝ) : F.winding (Φ.symm (γ t)) ≠ 0 := fun h3 => by
    obtain ⟨r, hr⟩ := (F.winding_eq_zero_iff _).1 h3
    exact hw t (hmt (.inr ⟨(r, 0), by simpa using (half_pos F.short.radius_pos).le, hr.symm⟩) ▸ h3)
  obtain ⟨i, j, p, hp, h4, h5, h6, h7, h8⟩ :=
    h.exists_mem_range (Φ.symm ∘ γ) (hG.isTrajectory_symm hγ) h1 h2 h3
  have hp0 : (p, 3 / 2) ∈ F.page.source := by
    rw [F.page_source]
    refine ⟨fun h9 => ha i (h9 ▸ hp.1), ?_⟩
    norm_num
  have hlim {l : Filter ℝ} {x : M} (hx : G.field x = 0) (hl : Tendsto (Φ.symm ∘ γ) l (𝓝 x)) :
      Tendsto γ l (𝓝 x) := by
    have h9 := (Φ.continuous.tendsto x).comp hl
    rwa [(h0 x hx).1, show Φ ∘ Φ.symm ∘ γ = γ from funext hγt] at h9
  refine ⟨i, j, p, hp, (hmr (.inl (.inl ⟨_, ⟨hp0, by norm_num⟩, rfl⟩))).1 h4,
    fun q hq hq2 hqγ => h5 q hq hq2 ((hmr (.inl (.inl ⟨q, ⟨hq, hq2⟩, rfl⟩))).2 hqγ),
    hlim (h.isSimpleZero_lower i).1 h6, hlim (h.isSimpleZero_upper j).1 h7, ?_⟩
  have h9 (t : ℝ) : G.density ((Φ.symm ∘ γ) t) = G'.density (γ t) := by
    rw [← hG.density_apply, Function.comp_apply, hγt]
  simpa only [h9] using h8

end SeibergWitten.HeegaardPlug
