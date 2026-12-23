import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BandRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FibreTransport

/-!
# Transport in families of bordisms cut by boxes

The part of a family of bordisms over a box whose ends lie inside the intervals of the grid, as
continuous functions of the parameter, has transports along every family of paths of parameters.
After an affine change of time the box is the unit cube. Near the ends of the cube the family
submerses onto the times, so it has a retraction keeping those times; the retraction keeps the
part over the open cube for nearby parameters.

## Main results

* `Canon.Bordism.IsBordismFamily.exists_fibreTransport`: the transports.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology unitInterval

namespace Canon.Bordism

namespace FibreTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]
  {S : Set (E × P)} {path : C(P × I, P)}

/-- A transport is moved along a fibrewise diffeomorphism of the ambient bundle. -/
theorem nonempty_preimage (Φ : FibreTransport S path) (hpath : ∀ s, path (s, 0) = s)
    {g g' : E × P → E} (hg : IsSmoothAlongFibres g univ) (hg' : IsSmoothAlongFibres g' univ)
    (hgg' : ∀ q : E × P, g (g' q, q.2) = q.1) (hg'g : ∀ q : E × P, g' (g q, q.2) = q.1) :
    Nonempty (FibreTransport ((fun q : E × P ↦ (g q, q.2)) ⁻¹' S) path) := by
  let g₁ : E × (P × I) → E := fun x ↦ g (x.1, x.2.1)
  have hg₁ : IsSmoothAlongFibres g₁ univ :=
    (hg.pullback (continuous_fst : Continuous fun y : P × I ↦ y.1)).mono fun _ _ ↦ trivial
  let D : Set (E × (P × I)) := (fun x ↦ (g₁ x, x.2)) ⁻¹' Φ.domain
  have hD : IsOpen D := Φ.isOpen_domain.preimage
    ((continuousOn_univ.1 hg₁.continuousOn).prodMk continuous_snd)
  let F : E × (P × I) → E := fun x ↦ Φ.toFun (g₁ x, x.2)
  have hF : IsSmoothAlongFibres F D :=
    Φ.isSmoothAlongFibres.comp (hg₁.mono (subset_univ _)) hD Φ.isOpen_domain fun x hx ↦ hx
  have hgp : IsSmoothAlongFibres (fun z : E × (P × I) ↦ g' (z.1, path z.2)) univ :=
    (hg'.pullback path.continuous).mono fun _ _ ↦ trivial
  have hT : IsSmoothAlongFibres (fun x ↦ g' (F x, path x.2)) D :=
    hgp.comp hF hD isOpen_univ (mapsTo_univ _ _)
  exact ⟨{
    toFun := fun x ↦ g' (F x, path x.2)
    domain := D
    isOpen_domain := hD
    isSmoothAlongFibres := hT
    mem_domain := fun q hq u ↦ Φ.mem_domain _ hq u
    mem := fun q hq u ↦ by
      show (g (g' (F (q.1, (q.2, u)), path (q.2, u)), path (q.2, u)), path (q.2, u)) ∈ S
      rw [hgg' (F (q.1, (q.2, u)), path (q.2, u))]
      exact Φ.mem _ hq u
    apply_zero := fun q hq ↦ by
      show g' (Φ.toFun (g q, (q.2, 0)), path (q.2, 0)) = q.1
      rw [Φ.apply_zero _ hq, hpath]
      exact hg'g q
    stationary := fun q hq hst u ↦ by
      show g' (Φ.toFun (g q, (q.2, u)), path (q.2, u)) = q.1
      rw [Φ.stationary _ hq hst u, hst]
      exact hg'g q
    injOn := fun s u e he e' he' heq ↦ by
      have h := congrArg (fun z ↦ g (z, path (s, u))) heq
      simp only [hgg'] at h
      have := congrArg (fun z ↦ g' (z, s)) (Φ.injOn s u he he' h)
      simpa [g₁, hg'g] using this
    injective_fibreDeriv := fun q hq u v hv hv0 ↦ by
      have hA : HasFDerivAt (fun e ↦ g (e, q.2)) (fibreDeriv g q) q.1 := hg.hasFDerivAt trivial
      have hB : HasFDerivAt (fun e ↦ Φ.toFun (e, (q.2, u)))
          (fibreDeriv Φ.toFun (g q, (q.2, u))) (g q) :=
        Φ.isSmoothAlongFibres.hasFDerivAt (Φ.mem_domain _ hq u)
      set z := F (q.1, (q.2, u))
      set b := path (q.2, u)
      have hC : HasFDerivAt (fun e ↦ g' (e, b)) (fibreDeriv g' (z, b)) z :=
        hg'.hasFDerivAt (q := (z, b)) trivial
      have hd : fibreDeriv (fun x ↦ g' (F x, path x.2)) (q.1, (q.2, u)) =
          (fibreDeriv g' (z, b)).comp
            ((fibreDeriv Φ.toFun (g q, (q.2, u))).comp (fibreDeriv g q)) :=
        (HasFDerivAt.comp (g := fun e ↦ g' (e, b)) q.1 hC
          (HasFDerivAt.comp (g := fun e ↦ Φ.toFun (e, (q.2, u))) q.1 hB hA)).fderiv
      have hC' := hg.hasFDerivAt (q := (g' (z, b), b)) trivial
      have hid := (HasFDerivAt.comp (g := fun e ↦ g (e, b)) z hC' hC).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq (Eventually.of_forall fun e ↦ hgg' (e, b)))
      rw [hd] at hv0
      have h₁ : fibreDeriv Φ.toFun (g q, (q.2, u)) (fibreDeriv g q v) = 0 := by
        have := DFunLike.congr_fun hid (fibreDeriv Φ.toFun (g q, (q.2, u)) (fibreDeriv g q v))
        simp only [ContinuousLinearMap.comp_apply] at this hv0
        rw [hv0, map_zero] at this
        exact this.symm
      have hmaps : MapsTo (fibreDeriv g q) (tangentConeAt ℝ
          {e | (e, q.2) ∈ (fun q : E × P ↦ (g q, q.2)) ⁻¹' S} q.1)
          (tangentConeAt ℝ {e | (e, q.2) ∈ S} (g q)) :=
        hA.hasFDerivWithinAt.mapsTo_tangent_cone.mono_right
          (tangentConeAt_mono (by rintro _ ⟨e, he, rfl⟩; exact he))
      have h₂ : fibreDeriv g q v = 0 := Φ.injective_fibreDeriv _ hq u _
        ((Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (hmaps hw) :
          _ ≤ (Submodule.span ℝ _).comap (fibreDeriv g q).toLinearMap) hv) h₁
      have hA' := hg'.hasFDerivAt (q := (g q, q.2)) trivial
      have hid' := (HasFDerivAt.comp (g := fun e ↦ g' (e, q.2)) q.1 hA' hA).unique
        ((hasFDerivAt_id q.1).congr_of_eventuallyEq
          (Eventually.of_forall fun e ↦ hg'g (e, q.2)))
      have := DFunLike.congr_fun hid' v
      rw [ContinuousLinearMap.comp_apply, h₂, map_zero] at this
      exact this.symm }⟩

end FibreTransport

variable {n l : ℕ} {k : Fin n → ℕ} {J : IntervalGrid k l} {M : Set (Point n l)} {N : ℕ}

/-- Transports in the part over the open unit cube of a family of bordisms whose intervals have
`0` and `1` in their interiors. -/
theorem IsBordismFamily.exists_fibreTransport_unit (hM : IsBordismFamily J M)
    (h₀ : ∀ i s, ∃ j, (0 : ℝ) ∈ Ioo ((J i).lo j s) ((J i).hi j s))
    (h₁ : ∀ i s, ∃ j, (1 : ℝ) ∈ Ioo ((J i).lo j s) ((J i).hi j s))
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M))
    (path : C(TopologicalSimplex l × I, TopologicalSimplex l))
    (hpath : ∀ s, path (s, 0) = s) :
    Nonempty (FibreTransport
      (inclPoint N ⁻¹' (M ∩ {p | ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1})) path) := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  set S := inclPoint N ⁻¹' M
  let K := inclPoint N ⁻¹' (M ∩ {p | ∀ i, p.1.2 i ∈ Icc (0 : ℝ) 1})
  have hKS : K ⊆ S := fun q hq ↦ hq.1
  let cube : Set ((Fin n → ℝ) × TopologicalSimplex l) :=
    (univ.pi fun _ ↦ Icc (0 : ℝ) 1) ×ˢ univ
  have hcube : cube ⊆ J.box := fun q hq i ↦ by
    obtain ⟨j, hj⟩ := h₀ i q.2
    obtain ⟨j', hj'⟩ := h₁ i q.2
    exact ⟨(((J i).monotone_lo _ (Fin.zero_le j)).trans_lt hj.1).trans_le (hq.1 i trivial).1,
      ((hq.1 i trivial).2.trans_lt hj'.2).trans_le ((J i).monotone_hi _ (Fin.le_last j'))⟩
  have hK : IsCompact K := by
    have hC := hM.proper cube
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_univ) hcube
    convert hC.image (((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd)
      using 1
    ext q
    constructor
    · rintro ⟨hq, hq'⟩
      refine ⟨inclPoint N q, ⟨hq, fun i _ ↦ hq' i, trivial⟩, Prod.ext ?_ rfl⟩
      show projLinear n N (inclPoint N q).1 = q.1
      rw [inclPoint_eq, projLinear_inclLinear]
    · rintro ⟨p, ⟨hp, hp', -⟩, rfl⟩
      show inclPoint N (projLinear n N p.1, p.2) ∈ M ∩ _
      rw [inclPoint_projLinear (hN p hp)]
      exact ⟨hp, fun i ↦ hp' i trivial⟩
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, ∀ s ∈ (univ : Set (TopologicalSimplex l)), ∀ i,
      (∃ j, u ∈ Ioo ((J i).lo j s) ((J i).hi j s)) ∧
        ∃ j, 1 - u ∈ Ioo ((J i).lo j s) ((J i).hi j s) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦
      eventually_all.2 fun i ↦ Eventually.and ?_ ?_
    · obtain ⟨j, hj⟩ := h₀ i s
      exact (((isOpen_lt ((J i).continuous_lo j |>.comp continuous_snd) continuous_fst).inter
        (isOpen_lt continuous_fst ((J i).continuous_hi j |>.comp continuous_snd))).eventually_mem
          hj).mono fun z hz ↦ ⟨j, hz⟩
    · obtain ⟨j, hj⟩ := h₁ i s
      have hu : Continuous fun z : ℝ × TopologicalSimplex l ↦ 1 - z.1 := by fun_prop
      exact (((isOpen_lt ((J i).continuous_lo j |>.comp continuous_snd) hu).inter
        (isOpen_lt hu ((J i).continuous_hi j |>.comp continuous_snd))).eventually_mem
          (x := ((0 : ℝ), s)) (by simpa using hj)).mono fun z hz ↦ ⟨j, hz⟩
  obtain ⟨c₀, hc₀, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set c := c₀ / 2
  have hc : 0 < c := half_pos hc₀
  have hcc : c < c₀ := half_lt_self hc₀
  let B : Fin n → Set ℝ := fun _ ↦ Iic c ∪ Ici (1 - c)
  have hband : ∀ q ∈ K, ∀ i, q.1.2 i ∈ B i →
      ∃ j, q.1.2 i ∈ Icc ((J i).lo j q.2) ((J i).hi j q.2) := by
    rintro q ⟨-, hq⟩ i hi
    have h01 : q.1.2 i ∈ Icc (0 : ℝ) 1 := hq i
    rcases hi with hi | hi
    · obtain ⟨⟨j, hj⟩, -⟩ := hball (y := q.1.2 i) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg h01.1]
        exact (mem_Iic.1 hi).trans_lt hcc) q.2 trivial i
      exact ⟨j, Ioo_subset_Icc_self hj⟩
    · obtain ⟨-, j, hj⟩ := hball (y := 1 - q.1.2 i) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 h01.2)]
        have := mem_Ici.1 hi
        linarith) q.2 trivial i
      rw [sub_sub_cancel] at hj
      exact ⟨j, Ioo_subset_Icc_self hj⟩
  have hτ : ∀ q ∈ K, ∀ w : Fin n → ℝ,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
        ∀ i, q.1.2 i ∈ B i → v.2 i = w i := by
    intro q hq w
    classical
    let A := Finset.univ.filter fun i ↦ q.1.2 i ∈ B i
    rcases A.eq_empty_or_nonempty with hA | hA
    · exact ⟨0, zero_mem _, fun i hi ↦
        absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) (hA ▸ Finset.notMem_empty i)⟩
    · set i₀ := A.min' hA
      obtain ⟨j, hj⟩ := hband q hq i₀ (Finset.mem_filter.1 (A.min'_mem hA)).2
      obtain ⟨e, he, hew⟩ := hM.submersive _ hq.1 i₀ j hj w
      rw [verticalTangent_inclPoint hN q] at he
      obtain ⟨v, hv, rfl⟩ := he
      exact ⟨v, hv, fun i hi ↦
        hew i (A.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))⟩
  obtain ⟨U, r, hr, hKU, hkeep⟩ :=
    hfam.exists_band_retraction B (fun _ ↦ isClosed_Iic.union isClosed_Ici) hK hKS hτ
  obtain ⟨η, hη, hmove⟩ := exists_pos_forall_dist_lt hK
    (Pr := fun x ↦ ∀ i, dist ((r (x.1.1, x.2.2)).2 i) (x.1.1.2 i) < c / 2) fun p hp t _ ↦ by
      refine eventually_all.2 fun i ↦ ?_
      have hr' : ContinuousAt (fun x : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) ×
          ℝ × TopologicalSimplex l ↦ r (x.1.1, x.2.2)) (p, t, p.2) :=
        ContinuousAt.comp (g := r) (f := fun x : (((Fin N → ℝ) × (Fin n → ℝ)) ×
            TopologicalSimplex l) × ℝ × TopologicalSimplex l ↦ (x.1.1, x.2.2))
          (hr.2.1.continuousOn.continuousAt (hr.1.mem_nhds (hKU hp))) (by fun_prop)
      have h₂ : ContinuousAt (fun x : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) ×
          ℝ × TopologicalSimplex l ↦ x.1.1.2 i) (p, t, p.2) := by fun_prop
      have hd : ContinuousAt (fun x : (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) ×
          ℝ × TopologicalSimplex l ↦ dist ((r (x.1.1, x.2.2)).2 i) (x.1.1.2 i)) (p, t, p.2) :=
        Filter.Tendsto.dist (continuousAt_pi.1 hr'.snd i) h₂
      refine hd.eventually (eventually_lt_nhds ?_)
      show dist ((r (p.1, p.2)).2 i) (p.1.2 i) < c / 2
      rw [hr.2.2.2 p (hKU hp) (hKS hp), dist_self]
      exact half_pos hc
  refine hr.exists_fibreTransport hK hKS hKU
    (T := inclPoint N ⁻¹' (M ∩ {p | ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1}))
    (fun q hq ↦ ⟨hq.1, fun i ↦ Ioo_subset_Icc_self (hq.2 i)⟩) hη ?_ path hpath
  intro q hq b hb hqb
  refine ⟨(hr.2.2.1 _ hqb).1, fun i ↦ ?_⟩
  show (r (q.1, b)).2 i ∈ Ioo (0 : ℝ) 1
  by_cases hi : q.1.2 i ∈ B i
  · rw [hkeep _ hqb i hi]
    exact hq.2 i
  · have hd := hmove q ⟨hq.1, fun i ↦ Ioo_subset_Icc_self (hq.2 i)⟩ 0 ⟨le_rfl, zero_le_one⟩ b
      hb i
    rw [Real.dist_eq, abs_lt] at hd
    simp only [B, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hi
    constructor <;> linarith

variable {I' : IntervalGrid k l} (a b : Fin n → C(TopologicalSimplex l, ℝ))
  (hab : ∀ i s, a i s < b i s)

/-- The affine change of time which takes `[a i s, b i s]` to `[0, 1]`. -/
noncomputable def AmbientMove.unitCube : AmbientMove n l where
  mix := .const _ 0
  shift := .const _ 0
  time i q := (q.1 - a i q.2) * (b i q.2 - a i q.2)⁻¹
  smooth_time i := IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ × ℝ ↦ (x.1 - x.2.1) * x.2.2) (by fun_prop)
    ((a i).continuous.prodMk (((b i).continuous.sub (a i).continuous).inv₀
      fun s ↦ (sub_pos.2 (hab i s)).ne')) univ
  deriv_time_pos i t s := by
    rw [(((hasDerivAt_id' t).sub_const (a i s)).mul_const (b i s - a i s)⁻¹).deriv, one_mul]
    exact inv_pos.2 (sub_pos.2 (hab i s))

/-- The part over a box whose ends are continuous functions lying inside the intervals has
transports along every family of paths starting at the identity. -/
theorem IsBordismFamily.exists_fibreTransport (hM : IsBordismFamily I' M)
    (hab : ∀ i s, a i s < b i s)
    (ha : ∀ i s, ∃ j, a i s ∈ Ioo ((I' i).lo j s) ((I' i).hi j s))
    (hb : ∀ i s, ∃ j, b i s ∈ Ioo ((I' i).lo j s) ((I' i).hi j s)) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∀ path : C(TopologicalSimplex l × I, TopologicalSimplex l),
      (∀ s, path (s, 0) = s) → Nonempty (FibreTransport
        (inclPoint N ⁻¹' (M ∩ {p | ∀ i, p.1.2 i ∈ Ioo (a i p.2) (b i p.2)})) path) := by
  set F := AmbientMove.unitCube a b hab
  let J : IntervalGrid k l := fun i ↦
    { lo := fun j s ↦ F.time i ((I' i).lo j s, s)
      hi := fun j s ↦ F.time i ((I' i).hi j s, s)
      continuous_lo := fun j ↦
        (F.continuous_time i).comp (((I' i).continuous_lo j).prodMk continuous_id)
      continuous_hi := fun j ↦
        (F.continuous_time i).comp (((I' i).continuous_hi j).prodMk continuous_id)
      lo_lt_hi := fun j s ↦ F.strictMono_time i s ((I' i).lo_lt_hi j s)
      monotone_lo := fun s ↦ (F.strictMono_time i s).monotone.comp ((I' i).monotone_lo s)
      monotone_hi := fun s ↦ (F.strictMono_time i s).monotone.comp ((I' i).monotone_hi s) }
  have hJ : F.MapsGrid I' J := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j s t _ h ↦
    ⟨(F.strictMono_time i s).le_iff_le.1 h.1, (F.strictMono_time i s).le_iff_le.1 h.2⟩⟩
  have hM' := hJ.isBordismFamily hM
  have htime : ∀ i s, F.time i (a i s, s) = 0 ∧ F.time i (b i s, s) = 1 := fun i s ↦
    ⟨by simp [F, AmbientMove.unitCube], mul_inv_cancel₀ (sub_pos.2 (hab i s)).ne'⟩
  obtain ⟨N₀, hN₀⟩ := hM'.exists_chart_le
  refine ⟨N₀, fun N hle path hpath ↦ ?_⟩
  obtain ⟨hN, hfam⟩ := hN₀ N hle
  obtain ⟨Φ⟩ := hM'.exists_fibreTransport_unit
    (fun i s ↦ by
      obtain ⟨j, hj⟩ := ha i s
      exact ⟨j, by rw [← (htime i s).1]; exact ⟨F.strictMono_time i s hj.1,
        F.strictMono_time i s hj.2⟩⟩)
    (fun i s ↦ by
      obtain ⟨j, hj⟩ := hb i s
      exact ⟨j, by rw [← (htime i s).2]; exact ⟨F.strictMono_time i s hj.1,
        F.strictMono_time i s hj.2⟩⟩) hN hfam path hpath
  let g : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (q.1.1, fun i ↦ F.time i (q.1.2 i, q.2))
  let g' : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦
    (q.1.1, fun i ↦ a i q.2 + q.1.2 i * (b i q.2 - a i q.2))
  have hg : IsSmoothAlongFibres g univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        (x.1.1, fun i ↦ (x.1.2 i - x.2.1 i) * x.2.2 i))
      (by fun_prop) (φ := fun s ↦ (fun i ↦ a i s, fun i ↦ (b i s - a i s)⁻¹))
      ((continuous_pi fun i ↦ (a i).continuous).prodMk (continuous_pi fun i ↦
        ((b i).continuous.sub (a i).continuous).inv₀ fun s ↦ (sub_pos.2 (hab i s)).ne')) univ
  have hg' : IsSmoothAlongFibres g' univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        (x.1.1, fun i ↦ x.2.1 i + x.1.2 i * (x.2.2 i - x.2.1 i)))
      (by fun_prop) (φ := fun s ↦ (fun i ↦ a i s, fun i ↦ b i s))
      ((continuous_pi fun i ↦ (a i).continuous).prodMk
        (continuous_pi fun i ↦ (b i).continuous)) univ
  have hd : ∀ i s, b i s - a i s ≠ 0 := fun i s ↦ (sub_pos.2 (hab i s)).ne'
  obtain ⟨Φ'⟩ := Φ.nonempty_preimage hpath hg hg'
    (fun q ↦ Prod.ext rfl (funext fun i ↦ by
      show (a i q.2 + q.1.2 i * (b i q.2 - a i q.2) - a i q.2) * (b i q.2 - a i q.2)⁻¹ = q.1.2 i
      rw [add_sub_cancel_left, mul_inv_cancel_right₀ (hd i q.2)]))
    (fun q ↦ Prod.ext rfl (funext fun i ↦ by
      show a i q.2 + (q.1.2 i - a i q.2) * (b i q.2 - a i q.2)⁻¹ * (b i q.2 - a i q.2) = q.1.2 i
      rw [inv_mul_cancel_right₀ (hd i q.2)]
      ring))
  have hset : (fun q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l ↦ (g q, q.2)) ⁻¹'
      (inclPoint N ⁻¹' (F.apply '' M ∩ {p | ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1})) =
      inclPoint N ⁻¹' (M ∩ {p | ∀ i, p.1.2 i ∈ Ioo (a i p.2) (b i p.2)}) := by
    ext q
    have happly : F.apply (inclPoint N q) = inclPoint N (g q, q.2) :=
      Prod.ext (Prod.ext (by simp [AmbientMove.apply, F, AmbientMove.unitCube, shiftMix_zero,
        inclPoint, g]) rfl) rfl
    refine and_congr ?_ (forall_congr' fun i ↦ ?_)
    · show inclPoint N (g q, q.2) ∈ F.apply '' M ↔ inclPoint N q ∈ M
      rw [← happly, F.apply_injective.mem_set_image]
    · show F.time i (q.1.2 i, q.2) ∈ Ioo (0 : ℝ) 1 ↔ q.1.2 i ∈ Ioo (a i q.2) (b i q.2)
      conv_lhs => rw [← (htime i q.2).1, ← (htime i q.2).2]
      exact and_congr (F.strictMono_time i q.2).lt_iff_lt (F.strictMono_time i q.2).lt_iff_lt
  exact ⟨hset ▸ Φ'⟩

end Canon.Bordism
