import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Reindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving families of bordisms by maps of the ambient space

A family of bordisms is moved by mixing each coordinate of `ℝ^∞` with the preceding one, by
translating the first coordinate, and by increasing changes of the times, all continuous in the
parameter. The result is a family of bordisms for every grid whose intervals come from inside the
old ones and whose box is the image of the old one.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

universe u

section Image

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- A smooth homeomorphism over the parameters carries fibrewise submanifolds to fibrewise
submanifolds. -/
theorem IsFibrewiseSubmanifold.image_openPartialHomeomorph (hS : IsFibrewiseSubmanifold d S)
    (G : OpenPartialHomeomorph (E × P) (E × P)) (hsub : S ⊆ G.source)
    (hfst : ∀ q ∈ G.source, (G q).2 = q.2)
    (hG : IsSmoothAlongFibres (fun q ↦ (G q).1) G.source)
    (hG' : IsSmoothAlongFibres (fun q ↦ (G.symm q).1) G.target) :
    IsFibrewiseSubmanifold d (G '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, L, hpΦ, hL, hfstΦ, hs, hs', hmem⟩ := hS p hp
  have hG2 : ∀ y ∈ G.target, (G.symm y).2 = y.2 := fun y hy ↦ by
    rw [← hfst _ (G.map_target hy), G.right_inv hy]
  have hΦ2 : ∀ y ∈ Φ.target, (Φ.symm y).2 = y.2 := fun y hy ↦ by
    rw [← hfstΦ _ (Φ.map_target hy), Φ.right_inv hy]
  refine ⟨G.symm.trans Φ, L, ⟨G.map_source (hsub hp), ?_⟩, hL,
    fun q hq ↦ (hfstΦ _ hq.2).trans (hG2 q hq.1), ?_, ?_, fun q hq ↦ ?_⟩
  · show G.symm (G p) ∈ Φ.source
    rwa [G.left_inv (hsub hp)]
  · have key : ∀ q ∈ (G.symm.trans Φ).source, ((G.symm q).1, q.2) = G.symm q := fun q hq ↦
      Prod.ext rfl (hG2 q hq.1).symm
    refine (hs.comp (hG'.mono fun q hq ↦ hq.1) (G.symm.trans Φ).open_source Φ.open_source
      fun q hq ↦ ?_).congr (G.symm.trans Φ).open_source fun q hq ↦ ?_
    · show ((G.symm q).1, q.2) ∈ Φ.source
      rw [key q hq]
      exact hq.2
    · show (Φ (G.symm q)).1 = (Φ ((G.symm q).1, q.2)).1
      rw [key q hq]
  · have key : ∀ q ∈ (G.symm.trans Φ).target, ((Φ.symm q).1, q.2) = Φ.symm q := fun q hq ↦
      Prod.ext rfl (hΦ2 q hq.1).symm
    refine (hG.comp (hs'.mono fun q hq ↦ hq.1) (G.symm.trans Φ).open_target G.open_source
      fun q hq ↦ ?_).congr (G.symm.trans Φ).open_target fun q hq ↦ ?_
    · show ((Φ.symm q).1, q.2) ∈ G.source
      rw [key q hq]
      exact hq.2
    · show (G (Φ.symm q)).1 = (G ((Φ.symm q).1, q.2)).1
      rw [key q hq]
  · refine Iff.trans ?_ (hmem _ hq.2)
    constructor
    · rintro ⟨p', hp', rfl⟩
      show G.symm (G p') ∈ S
      rwa [G.left_inv (hsub hp')]
    · exact fun h ↦ ⟨_, h, G.right_inv hq.1⟩

omit [FiniteDimensional ℝ E] in
/-- A map into a finite product is smooth along fibres when its components are. -/
theorem IsSmoothAlongFibres.pi {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → E × P → ℝ}
    {U : Set (E × P)} (hf : ∀ i, IsSmoothAlongFibres (f i) U) :
    IsSmoothAlongFibres (fun q i ↦ f i q) U := by
  have key : ∀ s : Finset ι,
      IsSmoothAlongFibres (fun q ↦ ∑ i ∈ s, f i q • (Pi.single i (1 : ℝ) : ι → ℝ)) U := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using IsSmoothAlongFibres.of_contDiff (P := P) (U := U)
        (g := fun _ : E ↦ (0 : ι → ℝ)) contDiff_const
    | insert i s his ih =>
      simp only [Finset.sum_insert his]
      simpa [Pi.add_def] using
        ((hf i).comp_left ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1))).add ih
  convert key Finset.univ using 1
  funext q j
  simp [Finset.sum_apply, Pi.single_apply]

end Image

variable {n m l : ℕ} {k : Fin n → ℕ}

/-- The end points of a grid are bounded. -/
theorem IntervalGrid.exists_abs_le (I : IntervalGrid k l) :
    ∃ R : ℝ, ∀ i s, |(I i).lo 0 s| ≤ R ∧ |(I i).hi (Fin.last _) s| ≤ R := by
  have hb : ∀ i, ∃ R : ℝ, ∀ s, |(I i).lo 0 s| ≤ R ∧ |(I i).hi (Fin.last _) s| ≤ R := fun i ↦ by
    have : CompactSpace (TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    obtain ⟨R, hR⟩ := (isCompact_range ((((I i).continuous_lo 0).abs.max
      ((I i).continuous_hi (Fin.last _)).abs))).bddAbove
    exact ⟨R, fun s ↦ max_le_iff.1 (hR ⟨s, rfl⟩)⟩
  choose R hR using hb
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  exact ⟨R', fun i s ↦ ⟨(hR i s).1.trans (hR' ⟨i, rfl⟩), (hR i s).2.trans (hR' ⟨i, rfl⟩)⟩⟩

/-- Mixing each coordinate of a sequence with the preceding one and translating the first. -/
def shiftMix (b w : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => (1 - b) * v 0 + w
  | j + 1 => (1 - b) * v (j + 1) + b * v j

theorem shiftMix_injective (b w : ℝ) : Function.Injective (shiftMix b w) := fun v v' h ↦ by
  rcases eq_or_ne b 1 with rfl | hb
  · funext j
    simpa [shiftMix] using congrFun h (j + 1)
  · have hb' : (1 : ℝ) - b ≠ 0 := sub_ne_zero.2 hb.symm
    funext j
    induction j with
    | zero => simpa [shiftMix, hb'] using congrFun h 0
    | succ j ih => simpa [shiftMix, hb', ih] using congrFun h (j + 1)

theorem shiftMix_zero (v : ℕ → ℝ) : shiftMix 0 0 v = v :=
  funext fun j ↦ by cases j <;> simp [shiftMix]

/-- The changes of the ambient space used to move families: a mixing of coordinates, a translation
and in each direction an increasing change of time, continuous in the parameter. -/
structure AmbientMove (n l : ℕ) where
  /-- The proportion of the preceding coordinate. -/
  mix : C(TopologicalSimplex l, unitInterval)
  /-- The translation of the first coordinate. -/
  shift : C(TopologicalSimplex l, ℝ)
  /-- The changes of time. -/
  time : Fin n → ℝ × TopologicalSimplex l → ℝ
  smooth_time : ∀ i, IsSmoothAlongFibres (time i) univ
  deriv_time_pos : ∀ i t s, 0 < deriv (fun r ↦ time i (r, s)) t

namespace AmbientMove

variable (F : AmbientMove n l)

theorem strictMono_time (i : Fin n) (s : TopologicalSimplex l) :
    StrictMono fun r ↦ F.time i (r, s) :=
  strictMono_of_deriv_pos (F.deriv_time_pos i · s)

theorem continuous_time (i : Fin n) : Continuous (F.time i) :=
  continuousOn_univ.1 (F.smooth_time i).continuousOn

/-- The change of times and parameters. -/
def timeMap (q : (Fin n → ℝ) × TopologicalSimplex l) : (Fin n → ℝ) × TopologicalSimplex l :=
  (fun i ↦ F.time i (q.1 i, q.2), q.2)

/-- The change of the ambient space. -/
def apply (p : Point n l) : Point n l :=
  ((shiftMix (F.mix p.2) (F.shift p.2) p.1.1, (F.timeMap (timeParam p)).1), p.2)

theorem timeParam_apply (p : Point n l) : timeParam (F.apply p) = F.timeMap (timeParam p) := rfl

theorem apply_injective : Function.Injective F.apply := fun p q h ↦ by
  have hs : p.2 = q.2 := show (F.apply p).2 = (F.apply q).2 from congrArg Prod.snd h
  refine Prod.ext (Prod.ext ?_ (funext fun i ↦ ?_)) hs
  · have := congrArg (fun x : Point n l ↦ x.1.1) h
    simp only [apply, hs] at this
    exact shiftMix_injective _ _ this
  · have := congrArg (fun x : Point n l ↦ x.1.2 i) h
    simp only [apply, timeMap, timeParam, hs] at this
    exact (F.strictMono_time i q.2).injective this

theorem continuous_timeMap : Continuous F.timeMap :=
  (continuous_pi fun i ↦ (F.continuous_time i).comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd

theorem continuous_apply' : Continuous F.apply := by
  have hb : Continuous fun p : Point n l ↦ (F.mix p.2 : ℝ) :=
    continuous_subtype_val.comp (F.mix.continuous.comp continuous_snd)
  have hv : ∀ j, Continuous fun p : Point n l ↦ p.1.1 j := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  refine ((continuous_pi fun j ↦ ?_).prodMk
    (continuous_fst.comp (F.continuous_timeMap.comp continuous_timeParam))).prodMk continuous_snd
  cases j with
  | zero =>
    exact (((continuous_const.sub hb).mul (hv 0)).add (F.shift.continuous.comp continuous_snd))
  | succ j => exact ((continuous_const.sub hb).mul (hv (j + 1))).add (hb.mul (hv j))

/-- A target grid for a move: its box is the image of the old box and times landing in one of its
intervals come from the interval with the same index. -/
structure MapsGrid (I J : IntervalGrid k l) : Prop where
  lo_zero : ∀ i s, (J i).lo 0 s = F.time i ((I i).lo 0 s, s)
  hi_last : ∀ i s, (J i).hi (Fin.last _) s = F.time i ((I i).hi (Fin.last _) s, s)
  mem_Icc : ∀ i j s t, t ∈ Ioo ((I i).lo 0 s) ((I i).hi (Fin.last _) s) →
    F.time i (t, s) ∈ Icc ((J i).lo j s) ((J i).hi j s) →
      t ∈ Icc ((I i).lo j s) ((I i).hi j s)

variable {F} {I J : IntervalGrid k l} {M : Set (Point n l)}

theorem MapsGrid.mem_box_iff (h : F.MapsGrid I J) (q : (Fin n → ℝ) × TopologicalSimplex l) :
    F.timeMap q ∈ J.box ↔ q ∈ I.box := by
  refine forall_congr' fun i ↦ ?_
  simp only [timeMap, h.lo_zero, h.hi_last]
  exact and_congr (F.strictMono_time i q.2).lt_iff_lt (F.strictMono_time i q.2).lt_iff_lt

theorem isCompact_timePreimage {K : Set ((Fin n → ℝ) × TopologicalSimplex l)}
    (hK : IsCompact K) {R : ℝ} (hR : ∀ i s, |(I i).lo 0 s| ≤ R ∧ |(I i).hi (Fin.last _) s| ≤ R) :
    IsCompact {q : (Fin n → ℝ) × TopologicalSimplex l |
      F.timeMap q ∈ K ∧ ∀ i, q.1 i ∈ Icc ((I i).lo 0 q.2) ((I i).hi (Fin.last _) q.2)} := by
  refine ((isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))).isCompact_univ
      ).of_isClosed_subset ?_ fun q hq ↦ ⟨fun i _ ↦ ?_, trivial⟩
  · refine (hK.isClosed.preimage F.continuous_timeMap).inter ?_
    show IsClosed {q : (Fin n → ℝ) × TopologicalSimplex l |
      ∀ i, q.1 i ∈ Icc ((I i).lo 0 q.2) ((I i).hi (Fin.last _) q.2)}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ (isClosed_le (((I i).continuous_lo 0).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter (isClosed_le
        ((continuous_apply i).comp continuous_fst)
        (((I i).continuous_hi _).comp continuous_snd))
  · obtain ⟨hl, hh⟩ := hq.2 i
    exact ⟨(neg_le_of_abs_le (hR i q.2).1).trans hl, hh.trans (le_of_abs_le (hR i q.2).2)⟩

theorem exists_chart_image {D : ℕ} (hM : IsBordismFamilyOfDim D I M) :
    ∃ N : ℕ, (∀ p ∈ F.apply '' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold D (inclPoint N ⁻¹' (F.apply '' M)) := by
  obtain ⟨N, hN⟩ := hM.exists_chart_le
  obtain ⟨hzero, -⟩ := hN N le_rfl
  obtain ⟨-, hfam⟩ := hN (N + 1) N.le_succ
  refine ⟨N + 1, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp [apply, shiftMix, hzero p hp (j + 1) (by omega), hzero p hp j (by omega)]
  let A : ℝ → (Fin (N + 1) → ℝ) → Fin (N + 1) → ℝ := fun b v i ↦ (1 - b) * v i +
    Fin.cases (b * (-1) ^ N * v (Fin.last N)) (fun j : Fin N ↦ b * v j.castSucc) i
  have hAinj : ∀ b ∈ Icc (0 : ℝ) 1, ∀ v, A b v = 0 → v = 0 := by
    intro b hb v hv
    rcases eq_or_ne b 1 with rfl | hb1
    · funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [A] using congrFun hv 0
      · simpa [A] using congrFun hv j.succ
    · have ha : 0 < 1 - b := sub_pos.2 (lt_of_le_of_ne hb.2 hb1)
      set q := -b / (1 - b) with hq
      have hrec : ∀ i : Fin (N + 1), v i = q ^ (i : ℕ) * v 0 := by
        intro i
        induction i using Fin.induction with
        | zero => simp
        | succ j ih =>
          have h : (1 - b) * v j.succ + b * v j.castSucc = 0 := by
            simpa [A] using congrFun hv j.succ
          have h' : v j.succ = q * v j.castSucc := by
            rw [hq]
            field_simp
            linarith
          rw [h', ih]
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
          ring
      have h0 : (1 - b) * v 0 + b * (-1) ^ N * v (Fin.last N) = 0 := by
        simpa [A] using congrFun hv 0
      rw [hrec (Fin.last N), Fin.val_last, mul_assoc, ← mul_assoc ((-1 : ℝ) ^ N), ← mul_pow,
        show (-1 : ℝ) * q = b / (1 - b) by rw [hq]; ring] at h0
      have hpos : 0 < (1 - b) + b * (b / (1 - b)) ^ N :=
        add_pos_of_pos_of_nonneg ha (mul_nonneg hb.1 (pow_nonneg (div_nonneg hb.1 ha.le) _))
      have hv0 : v 0 = 0 := by
        have : ((1 - b) + b * (b / (1 - b)) ^ N) * v 0 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hpos.ne'
      funext i
      simp [hrec i, hv0]
  let Lin : ℝ → (Fin (N + 1) → ℝ) →L[ℝ] Fin (N + 1) → ℝ := fun b ↦
    LinearMap.toContinuousLinearMap
      { toFun := A b
        map_add' := fun v v' ↦ funext fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [A] <;> ring
        map_smul' := fun c v ↦ funext fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [A] <;> ring }
  let e₀ : ℝ → Fin (N + 1) → ℝ := fun c i ↦ if i = 0 then c else 0
  let h : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l →
      (Fin (N + 1) → ℝ) × (Fin n → ℝ) := fun q ↦
    (A (F.mix q.2) q.1.1 + e₀ (F.shift q.2), fun i ↦ F.time i (q.1.2 i, q.2))
  have hh : IsSmoothAlongFibres h univ := by
    let g : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) → Fin (N + 1) → ℝ := fun x ↦
      A x.2.1 x.1.1 + e₀ x.2.2
    have hg : ContDiff ℝ ∞ g := contDiff_pi.2 fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [g, A, e₀, Fin.succ_ne_zero] <;> fun_prop
    have hp : Continuous fun s ↦ ((F.mix s : ℝ), F.shift s) :=
      (continuous_subtype_val.comp F.mix.continuous).prodMk F.shift.continuous
    have h₁ := (IsSmoothAlongFibres.of_contDiff_param hg hp univ).comp_left
      (ContinuousLinearMap.inl ℝ (Fin (N + 1) → ℝ) (Fin n → ℝ))
    have ht : ∀ i, IsSmoothAlongFibres
        (fun q : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l ↦
          F.time i (q.1.2 i, q.2)) univ := fun i ↦
      ((F.smooth_time i).comp_right isOpen_univ ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) (Fin n → ℝ)))).mono (fun _ _ ↦ trivial)
    have h₂ := (IsSmoothAlongFibres.pi ht).comp_left
      (ContinuousLinearMap.inr ℝ (Fin (N + 1) → ℝ) (Fin n → ℝ))
    have h₃ := h₁.add h₂
    simpa [h, g, Pi.add_def] using h₃
  have hderiv : ∀ q, fibreDeriv h q =
      ((Lin (F.mix q.2)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.pi fun i ↦ deriv (fun r ↦ F.time i (r, q.2)) (q.1.2 i) •
          (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) := by
    intro q
    refine HasFDerivAt.fderiv (HasFDerivAt.prodMk ?_ (hasFDerivAt_pi.2 fun i ↦ ?_))
    · exact ((Lin (F.mix q.2)).hasFDerivAt.comp q.1 hasFDerivAt_fst).add_const (e₀ (F.shift q.2))
    · exact (((F.smooth_time i).1 (q.1.2 i, q.2) trivial).differentiableAt (by simp)).hasDerivAt
        |>.comp_hasFDerivAt q.1 ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt
  have : Nonempty (((Fin (N + 1) → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
    ⟨0, stdSimplex.vertex 0⟩
  have hinv : ∀ q ∈ univ, ∃ e : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
      ((Fin (N + 1) → ℝ) × (Fin n → ℝ)), (e : _ →L[ℝ] _) = fibreDeriv h q := fun q _ ↦ by
    refine ⟨(LinearEquiv.ofInjectiveEndo _ ((injective_iff_map_eq_zero
      (fibreDeriv h q).toLinearMap).2 fun x hx ↦ ?_)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x ↦ rfl⟩
    have hx' : fibreDeriv h q x = 0 := hx
    rw [hderiv] at hx'
    refine Prod.ext (hAinj _ (F.mix q.2).2 _ (congrArg Prod.fst hx')) (funext fun i ↦ ?_)
    exact (mul_eq_zero.1 (congrFun (congrArg Prod.snd hx') i)).resolve_left
      (F.deriv_time_pos i _ _).ne'
  have hinj : InjOn (fun x ↦ (h x, x.2)) univ := fun q _ q' _ hqq' ↦ by
    have h2 : q.2 = q'.2 :=
      show ((fun x ↦ (h x, x.2)) q).2 = ((fun x ↦ (h x, x.2)) q').2 from congrArg Prod.snd hqq'
    have h1 := congrArg Prod.fst hqq'
    simp only [h, h2, Prod.mk.injEq] at h1
    refine Prod.ext (Prod.ext ?_ (funext fun i ↦ ?_)) h2
    · have := add_right_cancel h1.1
      refine sub_eq_zero.1 (hAinj _ (F.mix q'.2).2 _ ?_)
      rw [show A (F.mix q'.2) (q.1.1 - q'.1.1) = Lin (F.mix q'.2) (q.1.1 - q'.1.1) from rfl,
        map_sub]
      exact sub_eq_zero.2 this
    · exact (F.strictMono_time i q'.2).injective (congrFun h1.2 i)
  obtain ⟨G, hGs, hG, hG'⟩ := hh.exists_openPartialHomeomorph_of_injOn isOpen_univ hinv hinj
  convert hfam.image_openPartialHomeomorph G (hGs ▸ subset_univ _)
    (fun q _ ↦ by rw [hG]) ((hh.mono (subset_univ _)).congr G.open_source fun q _ ↦ by rw [hG])
    hG' using 1
  have key : ∀ q, inclPoint (n := n) (l := l) (N + 1) q ∈ M →
      F.apply (inclPoint (N + 1) q) = inclPoint (N + 1) (G q) := by
    intro q hq
    have hlast : q.1.1 (Fin.last N) = 0 := by
      simpa [inclPoint, Fin.last] using hzero _ hq N le_rfl
    rw [hG]
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    rcases j with _ | j
    · simp [apply, shiftMix, inclPoint, h, A, e₀, hlast]
    · by_cases hj : j < N
      · show (1 - (F.mix q.2 : ℝ)) * (inclPoint (N + 1) q).1.1 (j + 1) +
            (F.mix q.2 : ℝ) * (inclPoint (N + 1) q).1.1 j = _
        simp only [inclPoint, dif_pos (Nat.succ_lt_succ hj), dif_pos (Nat.lt_succ_of_lt hj)]
        exact (add_zero _).symm.trans (congrArg₂ (· + ·)
          (show _ = A (F.mix q.2) q.1.1 (Fin.succ ⟨j, hj⟩) from rfl)
          (show (0 : ℝ) = e₀ (F.shift q.2) (Fin.succ ⟨j, hj⟩) from
            (if_neg (Fin.succ_ne_zero _)).symm))
      · have h₀ : (inclPoint (N + 1) q).1.1 j = 0 := hzero _ hq j (not_lt.1 hj)
        have h₁ : (inclPoint (N + 1) q).1.1 (j + 1) = 0 := hzero _ hq (j + 1) (by omega)
        simp only [apply, shiftMix, h₀, h₁]
        simp [inclPoint, hj]
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, rfl⟩ := exists_inclPoint (n := n) (l := l) (N := N + 1) (p := p)
      fun j hj ↦ hzero p hp j (by omega)
    refine ⟨q, hp, ?_⟩
    rw [key q hp] at hpx
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) (congrArg (fun y : Point n l ↦ y.2) hpx)
    · simpa [inclPoint, j.is_le] using congrArg (fun y : Point n l ↦ y.1.1 j) hpx
    · exact congrArg (fun y : Point n l ↦ y.1.2) hpx
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, key q hq⟩

theorem mapsTo_tangent {p : Point n l} {v : Ambient n}
    (hv : v ∈ tangentConeAt ℝ (fibre M p.2) p.1) :
    ((shiftMix (F.mix p.2) 0 v.1,
      fun i ↦ deriv (fun r ↦ F.time i (r, p.2)) (p.1.2 i) * v.2 i) : Ambient n) ∈
      tangentConeAt ℝ (fibre (F.apply '' M) p.2) (F.apply p).1 := by
  obtain ⟨α, Fl, hFl, c, d, hd, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  have := hFl
  let L : Ambient n → ℕ → ℝ := fun e ↦ shiftMix (F.mix p.2) 0 e.1
  have hL : Continuous L := continuous_pi fun j ↦ by
    cases j <;> simp only [L, shiftMix] <;> fun_prop
  let d' : α → Ambient n := fun a ↦ (L (d a),
    fun i ↦ F.time i (p.1.2 i + (d a).2 i, p.2) - F.time i (p.1.2 i, p.2))
  refine mem_tangentConeAt_of_seq Fl c d' ?_ (hmem.mono fun a ha ↦ ?_) ?_
  · have : Continuous fun e : Ambient n ↦ ((L e,
        fun i ↦ F.time i (p.1.2 i + e.2 i, p.2) - F.time i (p.1.2 i, p.2)) : Ambient n) :=
      hL.prodMk (continuous_pi fun i ↦ ((F.continuous_time i).comp
        ((continuous_const.add ((continuous_apply i).comp continuous_snd)).prodMk
          continuous_const)).sub continuous_const)
    have h0 : ((L 0, fun i ↦ F.time i (p.1.2 i + (0 : Ambient n).2 i, p.2) -
        F.time i (p.1.2 i, p.2)) : Ambient n) = 0 :=
      Prod.ext (funext fun j ↦ by cases j <;> simp [L, shiftMix]) (funext fun i ↦ by simp)
    exact h0 ▸ (this.tendsto 0).comp hd
  · refine ⟨(p.1 + d a, p.2), ha, Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)) rfl⟩
    · cases j <;> simp [apply, L, d', shiftMix] <;> ring
    · simp [apply, d', timeMap, timeParam]
  · have hs : ∀ i, Tendsto (fun a ↦ dslope (fun r ↦ F.time i (r, p.2)) (p.1.2 i)
        (p.1.2 i + (d a).2 i)) Fl (𝓝 (deriv (fun r ↦ F.time i (r, p.2)) (p.1.2 i))) := by
      intro i
      have hdiff : DifferentiableAt ℝ (fun r ↦ F.time i (r, p.2)) (p.1.2 i) :=
        ((F.smooth_time i).1 (p.1.2 i, p.2) trivial).differentiableAt (by simp)
      have h1 : Tendsto (fun a ↦ p.1.2 i + (d a).2 i) Fl (𝓝 (p.1.2 i)) := by
        simpa using tendsto_const_nhds.add
          ((((continuous_apply i).comp continuous_snd).tendsto (0 : Ambient n)).comp hd)
      simpa [Function.comp_def, dslope_same] using
        (continuousAt_dslope_same.2 hdiff).tendsto.comp h1
    refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun i ↦ ?_)
    · have := (hL.tendsto v).comp hlim
      refine this.congr fun a ↦ funext fun j ↦ ?_
      cases j <;> simp [L, d', shiftMix] <;> ring
    · have := (hs i).mul ((((continuous_apply i).comp continuous_snd).tendsto v).comp hlim)
      refine this.congr fun a ↦ ?_
      have := sub_smul_dslope (fun r ↦ F.time i (r, p.2)) (p.1.2 i) (p.1.2 i + (d a).2 i)
      simp only [add_sub_cancel_left, smul_eq_mul] at this
      show _ = c a * (F.time i (p.1.2 i + (d a).2 i, p.2) - F.time i (p.1.2 i, p.2))
      rw [← this]
      simp
      ring

/-- A moved family of bordisms of any dimension is a family of bordisms of that dimension. -/
theorem MapsGrid.isBordismFamilyOfDim {D : ℕ} (h : F.MapsGrid I J)
    (hM : IsBordismFamilyOfDim D I M) : IsBordismFamilyOfDim D J (F.apply '' M) := by
  have hproper : ∀ K, IsCompact K → K ⊆ J.box →
      IsCompact (F.apply '' M ∩ timeParam ⁻¹' K) := by
    intro K hK hKJ
    obtain ⟨R, hR⟩ := I.exists_abs_le
    let K₀ := {q : (Fin n → ℝ) × TopologicalSimplex l |
      F.timeMap q ∈ K ∧ ∀ i, q.1 i ∈ Icc ((I i).lo 0 q.2) ((I i).hi (Fin.last _) q.2)}
    have hK₀box : K₀ ⊆ I.box := fun q hq ↦ (h.mem_box_iff q).1 (hKJ hq.1)
    have hK₀ : IsCompact K₀ := isCompact_timePreimage hK hR
    convert ((hM.proper K₀ hK₀ hK₀box).image F.continuous_apply') using 1
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hqK⟩
      exact ⟨q, ⟨hq, hqK, fun i ↦ Ioo_subset_Icc_self (hM.mem_box q hq i)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqK, -⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, hqK⟩
  refine
    .intro (mem_box := ?_)
      (exists_chart := exists_chart_image hM)
      (isClosed := fun p hp hpb ↦ ?_)
      (proper := hproper)
      (bounded := ?_)
      (submersive := ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact (h.mem_box_iff _).2 (hM.mem_box p hp)
  · obtain ⟨K, hK, hKJ, hKc⟩ := local_compact_nhds (J.isOpen_box.mem_nhds hpb)
    refine ((hproper K hKc hKJ).isClosed.closure_subset ?_).1
    exact closure_mono (inter_subset_inter_right _ (preimage_mono interior_subset))
      (IsOpen.closure_inter (isOpen_interior.preimage continuous_timeParam)
        ⟨hp, mem_interior_iff_mem_nhds.2 hK⟩)
  · have hb := Bornology.forall_isBounded_image_eval_iff.2 hM.bounded
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1 (hb j))
    obtain ⟨C', hC'⟩ := (isBounded_iff_forall_norm_le.1 (hb (j - 1)))
    have : CompactSpace (TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    obtain ⟨W, hW⟩ := (isCompact_range F.shift.continuous.abs).bddAbove
    refine isBounded_iff_forall_norm_le.2 ⟨C + C' + W, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    have hb₀ := (F.mix p.2).2.1
    have hb₁ := (F.mix p.2).2.2
    have h₁ : |p.1.1 j| ≤ C := hC _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h₂ : |p.1.1 (j - 1)| ≤ C' := hC' _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h₃ : |F.shift p.2| ≤ W := hW ⟨p.2, rfl⟩
    rw [abs_le] at h₁ h₂ h₃
    show |shiftMix _ _ p.1.1 j| ≤ _
    rw [abs_le]
    cases j with
    | zero => simp only [shiftMix]; constructor <;> nlinarith
    | succ j =>
      simp only [shiftMix, Nat.add_sub_cancel] at h₂ ⊢
      constructor <;> nlinarith
  · rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j
      (h.mem_Icc i j p.2 _ (hM.mem_box p hp i) hij)
      (fun i' ↦ w i' / deriv (fun r ↦ F.time i' (r, p.2)) (p.1.2 i'))
    let D : Ambient n →ₗ[ℝ] Ambient n :=
      { toFun := fun v ↦ (shiftMix (F.mix p.2) 0 v.1,
          fun i ↦ deriv (fun r ↦ F.time i (r, p.2)) (p.1.2 i) * v.2 i)
        map_add' := fun v v' ↦ Prod.ext (funext fun j ↦ by
          cases j <;> simp [shiftMix] <;> ring) (funext fun i ↦ by simp; ring)
        map_smul' := fun c v ↦ Prod.ext (funext fun j ↦ by
          cases j <;> simp [shiftMix] <;> ring) (funext fun i ↦ by simp; ring) }
    have hmap : verticalTangent M p ≤
        (verticalTangent (F.apply '' M) (F.apply p)).comap D :=
      Submodule.span_le.2 fun v hv ↦ Submodule.subset_span (mapsTo_tangent hv)
    refine ⟨D e, hmap he, fun i' hi' ↦ ?_⟩
    show deriv (fun r ↦ F.time i' (r, p.2)) (p.1.2 i') * e.2 i' = w i'
    rw [hew i' hi']
    field_simp [(F.deriv_time_pos i' (p.1.2 i') p.2).ne']

/-- A moved family of bordisms is a family of bordisms. -/
theorem MapsGrid.isBordismFamily (h : F.MapsGrid I J) (hM : IsBordismFamily I M) :
    IsBordismFamily J (F.apply '' M) :=
  have h' := h.isBordismFamilyOfDim (D := n)
    (.intro hM.mem_box hM.exists_chart hM.isClosed hM.proper hM.bounded hM.submersive)
  ⟨h'.mem_box, h'.exists_chart, h'.isClosed, h'.proper, h'.bounded, h'.submersive⟩

end AmbientMove

/-- A family of bordisms of dimension `D` moved to the grid to which the move maps its grid. -/
noncomputable def BordismFamilyOfDim.move {D : ℕ} (σ : BordismFamilyOfDim D n m k l)
    (F : AmbientMove n l) (J : IntervalGrid k l) (h : F.MapsGrid σ.intervals J) :
    BordismFamilyOfDim D n m k l where
  intervals := J
  part β := F.apply '' σ.part β
  isBordismFamily β := h.isBordismFamilyOfDim (σ.isBordismFamily β)
  disjoint _ _ hne := disjoint_image_of_injective F.apply_injective (σ.disjoint hne)

end Canon.Bordism
