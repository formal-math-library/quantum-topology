import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Squashing the first coordinates of families of bordisms

The strength `u` squashing takes a coordinate `x` to `x / √(1 + (u x)²)`: it is the identity for
`u = 0` and takes values in `(-1, 1)` for `u = 1`. Applied to the first `d` coordinates of `ℝ^∞`
with a strength continuous in the parameter it carries families of bordisms to families of
bordisms, commuting with reindexing.

## Main definitions

* `Canon.Bordism.squashCoord`, `Canon.Bordism.squashFirst`
* `Canon.Bordism.BordismFamilyOfDim.squash`
-/

open CategoryTheory Set Filter
open scoped Topology ContDiff

namespace Canon.Bordism

/-- The coordinate `x` squashed with strength `u`. -/
noncomputable def squashCoord (u x : ℝ) : ℝ := x / √(1 + (u * x) ^ 2)

theorem squashCoord_zero (x : ℝ) : squashCoord 0 x = x := by simp [squashCoord]

theorem squashCoord_zero_right (u : ℝ) : squashCoord u 0 = 0 := by simp [squashCoord]

theorem abs_squashCoord_le (u x : ℝ) : |squashCoord u x| ≤ |x| := by
  rw [squashCoord, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_self (abs_nonneg x) (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))

theorem abs_squashCoord_one_lt (x : ℝ) : |squashCoord 1 x| < 1 := by
  have hpos : (0 : ℝ) < √(1 + (1 * x) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [squashCoord, abs_div, abs_of_pos hpos, div_lt_one hpos, one_mul, Real.lt_sqrt (abs_nonneg x),
    sq_abs]
  linarith

theorem hasDerivAt_squashCoord (u x : ℝ) :
    HasDerivAt (squashCoord u) (1 / ((1 + (u * x) ^ 2) * √(1 + (u * x) ^ 2))) x := by
  have hpos : (0 : ℝ) < 1 + (u * x) ^ 2 := by positivity
  have h : HasDerivAt (fun y : ℝ ↦ 1 + (u * y) ^ 2) (2 * (u * x) * u) x := by
    simpa using (((hasDerivAt_id x).const_mul u).pow 2).const_add 1
  refine (HasDerivAt.div (hasDerivAt_id x) (h.sqrt hpos.ne')
    (Real.sqrt_pos.2 hpos).ne').congr_deriv ?_
  have hs := Real.sq_sqrt hpos.le
  have hr : √(1 + (u * x) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [id]
  generalize √(1 + (u * x) ^ 2) = r at hs hr ⊢
  field_simp
  linear_combination (u * x) ^ 2 * hs

theorem deriv_squashCoord_pos (u x : ℝ) : 0 < deriv (squashCoord u) x := by
  rw [(hasDerivAt_squashCoord u x).deriv]
  positivity

theorem squashCoord_injective (u : ℝ) : Function.Injective (squashCoord u) :=
  (strictMono_of_deriv_pos fun x ↦ deriv_squashCoord_pos u x).injective

theorem contDiff_squashCoord : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ squashCoord p.1 p.2 :=
  contDiff_snd.div ((contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)).sqrt
      fun p ↦ (by positivity : (0 : ℝ) < 1 + (p.1 * p.2) ^ 2).ne')
    fun p ↦ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + (p.1 * p.2) ^ 2)).ne'

variable {D n m l : ℕ} {k : Fin n → ℕ} {d : ℕ} {u : C(TopologicalSimplex l, unitInterval)}

/-- The first `d` coordinates of `ℝ^∞` squashed with strength `u`, times and parameter kept. -/
noncomputable def squashFirst (d : ℕ) (u : C(TopologicalSimplex l, unitInterval))
    (p : Point n l) : Point n l :=
  ((fun j ↦ if j < d then squashCoord (u p.2) (p.1.1 j) else p.1.1 j, p.1.2), p.2)

theorem squashFirst_injective : Function.Injective (squashFirst (n := n) d u) := fun p q h ↦ by
  have hs : p.2 = q.2 :=
    show (squashFirst d u p).2 = (squashFirst d u q).2 from congrArg Prod.snd h
  have ht : p.1.2 = q.1.2 :=
    show (squashFirst d u p).1.2 = (squashFirst d u q).1.2 from
      congrArg (fun x : Point n l ↦ x.1.2) h
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ht) hs
  have hj := congrArg (fun x : Point n l ↦ x.1.1 j) h
  by_cases hjd : j < d
  · exact squashCoord_injective (u q.2 : ℝ) (by simpa [squashFirst, hjd, hs] using hj)
  · simpa [squashFirst, hjd] using hj

theorem continuous_squashFirst : Continuous (squashFirst (n := n) d u) := by
  refine ((continuous_pi fun j ↦ ?_).prodMk (by fun_prop)).prodMk continuous_snd
  by_cases hjd : j < d
  · simp only [if_pos hjd]
    exact contDiff_squashCoord.continuous.comp
      ((continuous_subtype_val.comp (u.continuous.comp continuous_snd)).prodMk (by fun_prop))
  · simp only [if_neg hjd]
    fun_prop

theorem exists_chart_image_squashFirst {M : Set (Point n l)}
    (hM : ∃ N : ℕ, (∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' M)) :
    ∃ N : ℕ, (∀ p ∈ squashFirst d u '' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' (squashFirst d u '' M)) := by
  obtain ⟨N, hzero, hfam⟩ := hM
  refine ⟨N, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ j hj
    simp [squashFirst, hzero p hp j hj, squashCoord_zero_right]
  let g : ((Fin N → ℝ) × (Fin n → ℝ)) × ℝ → (Fin N → ℝ) × (Fin n → ℝ) := fun x ↦
    (fun i ↦ if (i : ℕ) < d then squashCoord x.2 (x.1.1 i) else x.1.1 i, x.1.2)
  have hg : ContDiff ℝ ∞ g := ContDiff.prodMk (contDiff_pi.2 fun i ↦ by
    by_cases hi : (i : ℕ) < d
    · simp only [if_pos hi]
      exact contDiff_squashCoord.comp (contDiff_snd.prodMk (by fun_prop))
    · simp only [if_neg hi]
      fun_prop) (by fun_prop)
  let h : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l →
      (Fin N → ℝ) × (Fin n → ℝ) := fun q ↦ g (q.1, u q.2)
  have hh : IsSmoothAlongFibres h univ :=
    IsSmoothAlongFibres.of_contDiff_param hg (continuous_subtype_val.comp u.continuous) univ
  let c : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l → Fin N → ℝ := fun q i ↦
    if (i : ℕ) < d then deriv (squashCoord (u q.2)) (q.1.1 i) else 1
  have hc : ∀ q i, c q i ≠ 0 := fun q i ↦ by
    simp only [c]; split <;> simp [(deriv_squashCoord_pos _ _).ne']
  have hderiv : ∀ q, fibreDeriv h q = (ContinuousLinearMap.pi fun i ↦ c q i •
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).prod
        (ContinuousLinearMap.snd ℝ _ _) := fun q ↦ by
    refine HasFDerivAt.fderiv (HasFDerivAt.prodMk (hasFDerivAt_pi.2 fun i ↦ ?_) hasFDerivAt_snd)
    by_cases hi : (i : ℕ) < d
    · simp only [c, if_pos hi]
      exact (hasDerivAt_squashCoord _ _).differentiableAt.hasDerivAt.comp_hasFDerivAt q.1
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).hasFDerivAt
    · simp only [c, if_neg hi, one_smul]
      exact ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).hasFDerivAt
  have hinv : ∀ q ∈ univ, ∃ e : ((Fin N → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)),
      (e : _ →L[ℝ] _) = fibreDeriv h q := fun q _ ↦ by
    refine ⟨(LinearEquiv.ofInjectiveEndo _ ((injective_iff_map_eq_zero
      (fibreDeriv h q).toLinearMap).2 fun x hx ↦ ?_)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x ↦ rfl⟩
    have hx' : fibreDeriv h q x = 0 := hx
    rw [hderiv] at hx'
    refine Prod.ext (funext fun i ↦ ?_)
      (funext fun i ↦ congrFun (congrArg Prod.snd hx') i)
    exact (mul_eq_zero.1 (congrFun (congrArg Prod.fst hx') i)).resolve_left (hc q i)
  have key : ∀ q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l,
      squashFirst d u (inclPoint (n := n) N q) = inclPoint N (h q, q.2) := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < N <;> by_cases hjd : j < d <;>
      simp [squashFirst, inclPoint, h, g, hj, hjd, squashCoord_zero_right]
  have hincl : Function.Injective (inclPoint (n := n) (l := l) N) := fun q q' hqq ↦ by
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_)
      (congrArg (fun p : Point n l ↦ p.1.2) hqq)) (congrArg (fun p : Point n l ↦ p.2) hqq)
    simpa [inclPoint] using congrArg (fun p : Point n l ↦ p.1.1 i) hqq
  have hinj : InjOn (fun x ↦ (h x, x.2)) univ := fun q _ q' _ hqq ↦
    hincl (squashFirst_injective (d := d) (u := u) (by rw [key, key]; exact congrArg _ hqq))
  obtain ⟨G, hGs, hG, hG'⟩ := hh.exists_openPartialHomeomorph_of_injOn isOpen_univ hinv hinj
  convert hfam.image_openPartialHomeomorph G (hGs ▸ subset_univ _)
    (fun q _ ↦ by rw [hG]) ((hh.mono (subset_univ _)).congr G.open_source fun q _ ↦ by rw [hG])
    hG' using 1
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, rfl⟩ := exists_inclPoint (hzero p hp)
    exact ⟨q, hp, hincl (by rw [hG, ← key, hpx])⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, by rw [key, hG]⟩

theorem mapsTo_tangent_squashFirst {M : Set (Point n l)} {p : Point n l} {v : Ambient n}
    (hv : v ∈ tangentConeAt ℝ (fibre M p.2) p.1) :
    ((fun j ↦ if j < d then deriv (squashCoord (u p.2)) (p.1.1 j) * v.1 j else v.1 j, v.2) :
        Ambient n) ∈
      tangentConeAt ℝ (fibre (squashFirst d u '' M) p.2) (squashFirst d u p).1 := by
  obtain ⟨α, Fl, hFl, c, δ, hδ, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  have := hFl
  let f := squashCoord (u p.2)
  have hf : Continuous f := (contDiff_squashCoord.comp
    (contDiff_const.prodMk contDiff_id)).continuous
  let L : Ambient n → Ambient n := fun e ↦
    (fun j ↦ if j < d then f (p.1.1 j + e.1 j) - f (p.1.1 j) else e.1 j, e.2)
  have hL : Continuous L := (continuous_pi fun j ↦ by
    by_cases hj : j < d
    · simp only [if_pos hj]
      exact (hf.comp (by fun_prop)).sub continuous_const
    · simp only [if_neg hj]
      fun_prop).prodMk continuous_snd
  have hL0 : L 0 = 0 := Prod.ext (funext fun j ↦ by simp [L]) rfl
  refine mem_tangentConeAt_of_seq Fl c (fun a ↦ L (δ a)) (hL0 ▸ (hL.tendsto 0).comp hδ)
    (hmem.mono fun a ha ↦ ⟨(p.1 + δ a, p.2), ha, ?_⟩) ?_
  · refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    by_cases hj : j < d <;> simp [squashFirst, L, f, hj]
  have hcv : ∀ j, Tendsto (fun a ↦ c a * (δ a).1 j) Fl (𝓝 (v.1 j)) := fun j ↦
    (((continuous_apply j).comp continuous_fst).tendsto v).comp hlim
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j ↦ ?_) ((continuous_snd.tendsto v).comp hlim)
  by_cases hj : j < d
  · simp only [if_pos hj]
    have h0 : Tendsto (fun a ↦ p.1.1 j + (δ a).1 j) Fl (𝓝 (p.1.1 j)) := by
      simpa using tendsto_const_nhds.add
        ((((continuous_apply j).comp continuous_fst).tendsto (0 : Ambient n)).comp hδ)
    have hs : Tendsto (fun a ↦ dslope f (p.1.1 j) (p.1.1 j + (δ a).1 j)) Fl
        (𝓝 (deriv f (p.1.1 j))) := by
      simpa [Function.comp_def, dslope_same] using (continuousAt_dslope_same.2
        (hasDerivAt_squashCoord _ _).differentiableAt).tendsto.comp h0
    refine (hs.mul (hcv j)).congr fun a ↦ ?_
    have := sub_smul_dslope f (p.1.1 j) (p.1.1 j + (δ a).1 j)
    simp only [add_sub_cancel_left, smul_eq_mul] at this
    simp only [L, if_pos hj, smul_eq_mul, Pi.smul_apply, ← this]
    ring
  · simp only [if_neg hj]
    refine (hcv j).congr fun a ↦ ?_
    simp [L, hj]

/-- Squashing the first coordinates carries families of bordisms to families of bordisms. -/
theorem IsBordismFamilyOfDim.image_squashFirst {I : IntervalGrid k l} {M : Set (Point n l)}
    (hM : IsBordismFamilyOfDim D I M) (d : ℕ) (u : C(TopologicalSimplex l, unitInterval)) :
    IsBordismFamilyOfDim D I (squashFirst d u '' M) := by
  have hproper : ∀ K, IsCompact K → K ⊆ I.box →
      IsCompact (squashFirst d u '' M ∩ timeParam ⁻¹' K) := fun K hK hKI ↦ by
    convert (hM.proper K hK hKI).image (continuous_squashFirst (d := d) (u := u)) using 1
    exact (image_inter_preimage _ _ _).symm
  refine .intro (mem_box := ?_) (exists_chart := exists_chart_image_squashFirst hM.exists_chart)
           (isClosed := fun p hp hpb ↦ ?_) (proper := hproper) (bounded := ?_) (submersive := ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact hM.mem_box p hp
  · obtain ⟨K, hK, hKI, hKc⟩ := local_compact_nhds (I.isOpen_box.mem_nhds hpb)
    refine ((hproper K hKc hKI).isClosed.closure_subset ?_).1
    exact closure_mono (inter_subset_inter_right _ (preimage_mono interior_subset))
      (IsOpen.closure_inter (isOpen_interior.preimage continuous_timeParam)
        ⟨hp, mem_interior_iff_mem_nhds.2 hK⟩)
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.1 (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j)
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    refine le_trans ?_ (hC _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    show |if j < d then squashCoord (u p.2) (p.1.1 j) else p.1.1 j| ≤ |p.1.1 j|
    split
    · exact abs_squashCoord_le _ _
    · exact le_rfl
  · rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j hij w
    let S : Ambient n →ₗ[ℝ] Ambient n :=
      { toFun := fun v ↦
          (fun j ↦ if j < d then deriv (squashCoord (u p.2)) (p.1.1 j) * v.1 j else v.1 j, v.2)
        map_add' := fun v v' ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j < d <;> simp [hj, mul_add]) rfl
        map_smul' := fun c v ↦ Prod.ext (funext fun j ↦ by
          by_cases hj : j < d <;> simp [hj, mul_left_comm]) rfl }
    have hmap : verticalTangent M p ≤
        (verticalTangent (squashFirst d u '' M) (squashFirst d u p)).comap S :=
      Submodule.span_le.2 fun v hv ↦ Submodule.subset_span (mapsTo_tangent_squashFirst hv)
    exact ⟨S e, hmap he, hew⟩

namespace BordismFamilyOfDim

/-- A labelled family with the first `d` coordinates squashed. -/
noncomputable def squash (v : BordismFamilyOfDim D n m k l) (d : ℕ)
    (u : C(TopologicalSimplex l, unitInterval)) : BordismFamilyOfDim D n m k l where
  intervals := v.intervals
  part β := squashFirst d u '' v.part β
  isBordismFamily β := (v.isBordismFamily β).image_squashFirst d u
  disjoint _ _ hne := (disjoint_image_iff squashFirst_injective).2 (v.disjoint hne)

theorem squash_intervals (v : BordismFamilyOfDim D n m k l) (d : ℕ)
    (u : C(TopologicalSimplex l, unitInterval)) : (v.squash d u).intervals = v.intervals := rfl

theorem squash_eq_self (v : BordismFamilyOfDim D n m k l) (d : ℕ)
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 0) :
    v.squash d u = v := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ ?_)
  have h : squashFirst (n := n) d u = id := funext fun p ↦
    Prod.ext (Prod.ext (funext fun j ↦ by simp [squashFirst, hu, squashCoord_zero]) rfl) rfl
  show squashFirst d u '' v.part β = v.part β
  rw [h, image_id]

/-- After squashing with strength `1` the first `d` coordinates lie in `(-1, 1)`. -/
theorem abs_lt_one_of_mem_squash {v : BordismFamilyOfDim D n m k l}
    {u : C(TopologicalSimplex l, unitInterval)} (hu : ∀ s, (u s : ℝ) = 1) {β : Fin m}
    {p : Point n l} (hp : p ∈ (v.squash d u).part β) {j : ℕ} (hj : j < d) : |p.1.1 j| < 1 := by
  obtain ⟨q, -, rfl⟩ := hp
  show |if j < d then squashCoord (u q.2) (q.1.1 j) else q.1.1 j| < 1
  rw [if_pos hj, hu]
  exact abs_squashCoord_one_lt _

/-- Squashing commutes with reindexing. -/
theorem squash_reindex {m' : ℕ} {k' : Fin n → ℕ} {a b : SimplexCategory}
    (v : BordismFamilyOfDim D n m k b.len) (d : ℕ)
    (u : C(TopologicalSimplex b.len, unitInterval)) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (v.squash d u).reindex φ g f =
      (v.reindex φ g f).squash d (u.comp (TopologicalSimplex.map f)) := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  constructor
  · rintro ⟨hb, γ, hγ, q, hq, hqp⟩
    obtain ⟨⟨q₁, q₂⟩, rfl⟩ : ∃ q' : Point n b.len, q = q' := ⟨q, rfl⟩
    obtain rfl : q₂ = TopologicalSimplex.map f p.2 := congrArg Prod.snd hqp
    have ht : q₁.2 = p.1.2 := congrArg (fun x : Point n b.len ↦ x.1.2) hqp
    refine ⟨(q₁, p.2), ⟨?_, γ, hγ, hq⟩, Prod.ext ?_ rfl⟩
    · have hbox : timeParam p ∈ (v.intervals.reindex g f).box := hb
      simpa [timeParam, ht] using hbox
    · exact congrArg (fun x : Point n b.len ↦ x.1) hqp
  · rintro ⟨q, ⟨hb, γ, hγ, hq⟩, rfl⟩
    exact ⟨hb, γ, hγ, _, hq, rfl⟩

end BordismFamilyOfDim

end Canon.Bordism
