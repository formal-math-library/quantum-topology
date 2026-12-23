import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SqueezedTwist

/-!
# The meetings of an isotopic left image with a squeezed twist of the right one

For a splitting pair the trivial pair is isolated among the pairs whose restrictions differ by
little relative to their distance from `1`. The squeezed twists are that near to the identity at
`1`, uniformly in time, and a reducible tuple is moved neither by an ambient isotopy nor by them.
So the irreducible meetings over all times form a compact set.

## Main results

* `Canon.CassonHeegaard.exists_eventually_eq_one_of_norm_sub_le`
* `Canon.CassonHeegaard.eventually_norm_squeezedTwist_sub_le`
* `Canon.CassonHeegaard.isCompact_squeezedTwist_meetings`
-/

noncomputable section

open Matrix Set Topology Filter Asymptotics
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

section Linearisation

open scoped Matrix.Norms.Operator

/-- Pairs near the trivial one whose restrictions differ by little relative to their size are
trivial. -/
theorem exists_eventually_eq_one_of_norm_sub_le (hdet : IsUnit (homologyMatrix wU wV).det) :
    ∃ ε > 0, ∀ᶠ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) in 𝓝 1,
      ‖entries (restriction wU p.1) - entries (restriction wV p.2)‖ ≤
        ε * ‖entries (restriction wV p.2) - entries (1 : SUTwoTuple (Fin g × Fin 2))‖ → p = 1 := by
  choose P D hP hPu hD hDs using fun j => exists_matrix_extension (wU j)
  choose Q E hQ hQu hE hEs using fun j => exists_matrix_extension (wV j)
  let z₀ : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) := 1
  let F : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := fun p j => P j p.1 - Q j p.2
  let H : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := fun p j => Q j p.2
  let F' : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ]
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
    ContinuousLinearMap.pi fun j => (D j).comp (.fst ℝ _ _) -
      (E j).comp (.snd ℝ _ _)
  let H' : (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ]
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
    ContinuousLinearMap.pi fun j =>
      (E j).comp (.snd ℝ _ _)
  have hF : HasFDerivAt F F' z₀ := hasFDerivAt_pi.2 fun j =>
    ((hD j).comp z₀ hasFDerivAt_fst).sub
      ((hE j).comp z₀ hasFDerivAt_snd)
  have hH : HasFDerivAt H H' z₀ := hasFDerivAt_pi.2 fun j =>
    (hE j).comp z₀ hasFDerivAt_snd
  have hinj : LinearMap.ker F'.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
    obtain ⟨h1, h2⟩ := eq_zero_of_homologyMatrix hdet (a := p.1) (b := p.2) fun j => by
      have := congrFun hp j
      simp [F', hDs, hEs, sub_eq_zero] at this
      simpa [zsmul_eq_mul] using this
    exact Prod.ext h1 h2
  obtain ⟨C, -, hC⟩ := F'.toLinearMap.exists_antilipschitzWith hinj
  have hF0 : F z₀ = 0 := funext fun j => by simp [F, z₀, hP, hQ]
  have hbig : (fun z => z - z₀) =O[𝓝 z₀] F := by
    have h1 : (fun z => F z - F' (z - z₀))
        =o[𝓝 z₀] fun z => z - z₀ := by
      have h := hF.isLittleO
      simp only [hF0, sub_zero] at h
      exact h
    have h2 : (fun z => z - z₀)
        =O[𝓝 z₀] fun z => F' (z - z₀) :=
      IsBigO.of_bound C (Eventually.of_forall fun z => hC.le_mul_norm (map_zero _) _)
    simpa using h2.trans (h1.trans_isBigO h2).right_isBigO_add
  have hsmall : (fun z => H z - H z₀)
      =O[𝓝 z₀] fun z => z - z₀ :=
    hH.isBigO_sub
  let L : (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ :=
    { toFun := fun X j r c => X j r c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun X hX =>
    funext fun j => Matrix.ext fun r c => congrFun (congrFun (congrFun hX j) r) c)
  obtain ⟨A, hA, hA'⟩ := hbig.exists_pos
  obtain ⟨B, hB, hB'⟩ := hsmall.exists_pos
  obtain ⟨K', hK'0, hK'⟩ :=
    SemilinearMapClass.bound_of_continuous L (LinearMap.continuous_of_finiteDimensional L)
  refine ⟨1 / (2 * A * (K + 1) * B * K'), by positivity, ?_⟩
  let c : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) →
      (Fin g → Matrix (Fin 2) (Fin 2) ℂ) × (Fin g → Matrix (Fin 2) (Fin 2) ℂ) := fun p =>
    (fun k => ↑(p.1 k), fun k => ↑(p.2 k))
  have hc : Tendsto c (𝓝 1) (𝓝 z₀) :=
    (show Continuous c by fun_prop).tendsto' 1 z₀ rfl
  filter_upwards [hc.eventually hA'.bound, hc.eventually hB'.bound] with p hp1 hp2 hle
  have eU : L (fun j => P j (c p).1) = entries (restriction wU p.1) :=
    funext fun j => funext fun r => funext fun s => by
      show P j (fun k => ↑(p.1 k)) r s = _
      rw [hPu]; rfl
  have eV : L (H (c p)) = entries (restriction wV p.2) :=
    funext fun j => funext fun r => funext fun s => by
      show Q j (fun k => ↑(p.2 k)) r s = _
      rw [hQu]; rfl
  have e1 : L (H z₀) = entries (1 : SUTwoTuple (Fin g × Fin 2)) :=
    funext fun j => funext fun r => funext fun s => by
      show Q j 1 r s = _
      rw [hQ]; rfl
  have hF1 : ‖F (c p)‖ ≤ (K + 1) * ‖entries (restriction wU p.1) - entries (restriction wV p.2)‖ :=
      by
    rw [← eU, ← eV, ← map_sub]
    exact (hK.le_mul_norm (map_zero L) (F (c p))).trans
      (mul_le_mul (by linarith) le_rfl (norm_nonneg _) (by positivity))
  have hH1 : ‖entries (restriction wV p.2) - entries (1 : SUTwoTuple (Fin g × Fin 2))‖ ≤
      K' * ‖H (c p) - H z₀‖ := by
    rw [← eV, ← e1, ← map_sub]
    exact hK' _
  have hz : ‖c p - z₀‖ ≤ 0 := by
    have h : ‖c p - z₀‖ ≤ A * ((K + 1) * (1 / (2 * A * (K + 1) * B * K') *
        (K' * (B * ‖c p - z₀‖)))) := by
      refine hp1.trans ?_
      gcongr
      refine hF1.trans ?_
      gcongr
      refine hle.trans ?_
      gcongr
      exact hH1.trans (by gcongr)
    have e : A * ((K + 1) * (1 / (2 * A * (K + 1) * B * K') *
        (K' * (B * ‖c p - z₀‖)))) = ‖c p - z₀‖ / 2 := by
      field_simp
    linarith
  obtain ⟨e1, e2⟩ := Prod.mk.inj (sub_eq_zero.1 (norm_le_zero_iff.1 hz))
  exact Prod.ext (funext fun k => Subtype.ext (congrFun e1 k))
    (funext fun k => Subtype.ext (congrFun e2 k))

end Linearisation

variable {d : ℝ} {hd : 0 < d ∧ d ≤ 1}

/-- The squeeze is continuous in time and the member. -/
theorem continuous_squeeze : Continuous fun p : ℝ × SUTwoGroup => squeeze d hd p.1 p.2 := by
  obtain ⟨F, hF, hFφ⟩ := (isSmoothValue_apply (κ := Unit) ()).squeeze (contDiff_const (c := d))
    contDiff_id fun _ => hd
  refine continuous_induced_rng.2 ?_
  have : (fun p : ℝ × SUTwoGroup => (squeeze d hd p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun p => Matrix.of (F (p.1, fun _ r c => (p.2 : Matrix (Fin 2) (Fin 2) ℂ) r c)) := by
    funext p
    ext r c
    exact (hFφ p.1 (fun _ => p.2) r c).symm
  rw [Function.comp_def, this]
  exact continuous_matrix fun r c => (continuous_apply c).comp ((continuous_apply r).comp
    (hF.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_pi fun r =>
      continuous_pi fun c => (continuous_subtype_val.comp continuous_snd).matrix_elem r c))))

/-- The squeeze of a continuously moving commutator is continuous. -/
theorem continuous_squeeze_commutator {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {a b : X → SUTwoGroup} (hf : Continuous f) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => squeeze d hd (f x) ⁅a x, b x⁆ := by
  simp only [commutatorElement_def]
  have h : Continuous fun x => a x * b x * (a x)⁻¹ * (b x)⁻¹ := by fun_prop
  exact (continuous_squeeze (d := d) (hd := hd)).comp₂ hf h

/-- The entries of a member of `SU(2)` are at most one. -/
theorem norm_apply_le_one (z : SUTwoGroup) (r c : Fin 2) :
    ‖(z : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 1 :=
  entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 z.2).1 r c

/-- Conjugation by an element near `1` moves by little relative to the distance from `1`. -/
theorem norm_conj_sub_apply_le (z x : SUTwoGroup) {a b : ℝ}
    (ha : ∀ r c, ‖(z : Matrix (Fin 2) (Fin 2) ℂ) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ a)
    (hb : ∀ r c, ‖(x : Matrix (Fin 2) (Fin 2) ℂ) r c - (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ b)
    (r c : Fin 2) :
    ‖((z * x * z⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) r c -
      (x : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 8 * a * b := by
  set Z : Matrix (Fin 2) (Fin 2) ℂ := ↑z
  set X : Matrix (Fin 2) (Fin 2) ℂ := ↑x
  set W : Matrix (Fin 2) (Fin 2) ℂ := ↑(z⁻¹ : SUTwoGroup)
  have hZW : Z * W = 1 := congrArg Subtype.val (mul_inv_cancel z)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 0)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have e : Z * X * W - X = ((Z - 1) * (X - 1) - (X - 1) * (Z - 1)) * W := by
    have h : (Z - 1) * (X - 1) - (X - 1) * (Z - 1) = Z * X - X * Z := by noncomm_ring
    rw [h, sub_mul, mul_assoc X Z W, hZW, mul_one]
  have hprod : ∀ {A B : Matrix (Fin 2) (Fin 2) ℂ} {p q : ℝ}, (∀ i j, ‖A i j‖ ≤ p) →
      (∀ i j, ‖B i j‖ ≤ q) → ∀ i j, ‖(A * B) i j‖ ≤ 2 * (p * q) := fun {A B p q} hA hB i j => by
    have hp : 0 ≤ p := (norm_nonneg _).trans (hA 0 0)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, two_mul]
    exact add_le_add (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hp)
      (mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hp)
  have hd' : ∀ i j, ‖((Z - 1) * (X - 1) - (X - 1) * (Z - 1)) i j‖ ≤ 4 * (a * b) := fun i j => by
    have h1 := hprod (A := Z - 1) (B := X - 1) ha hb i j
    have h2 := hprod (A := X - 1) (B := Z - 1) hb ha i j
    refine (norm_sub_le _ _).trans ?_
    linarith [mul_comm a b]
  change ‖(Z * X * W - X) r c‖ ≤ _
  rw [e]
  refine (hprod hd' (fun i j => norm_apply_le_one z⁻¹ i j) r c).trans ?_
  linarith

/-- Near `1` the squeezed twists move by little relative to the distance from `1`, uniformly in
time. -/
theorem eventually_norm_squeezedTwist_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : SUTwoTuple (Fin g × Fin 2) in 𝓝 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖entries (squeezedTwist d hd s x) - entries x‖ ≤
          ε * ‖entries x - entries (1 : SUTwoTuple (Fin g × Fin 2))‖ := by
  have hev : ∀ᶠ x : SUTwoTuple (Fin g × Fin 2) in 𝓝 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin g,
      ∀ r c, ‖(squeeze d hd s ⁅x (i, 0), x (i, 1)⁆ : Matrix (Fin 2) (Fin 2) ℂ) r c -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ ε / 8 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      eventually_all.2 fun i => eventually_all.2 fun r => eventually_all.2 fun c => ?_
    have hcont : Continuous fun q : SUTwoTuple (Fin g × Fin 2) × ℝ =>
        ‖(squeeze d hd q.2 ⁅q.1 (i, 0), q.1 (i, 1)⁆ : Matrix (Fin 2) (Fin 2) ℂ) r c -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ := by
      have h := continuous_squeeze_commutator (d := d) (hd := hd)
        (X := SUTwoTuple (Fin g × Fin 2) × ℝ) continuous_snd
        ((continuous_apply (i, (0 : Fin 2))).comp continuous_fst)
        ((continuous_apply (i, (1 : Fin 2))).comp continuous_fst)
      exact (((continuous_subtype_val.comp h).matrix_elem r c).sub continuous_const).norm
    refine (hcont.continuousAt.eventually (gt_mem_nhds ?_)).mono fun q hq => hq.le
    simp [squeeze_one]
    positivity
  filter_upwards [hev] with x hx s hs
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  simp only [Pi.sub_apply, entries]
  by_cases hj : (j.1 : ℕ) = 0
  · simp only [squeezedTwist, hj, if_true]
    refine (norm_conj_sub_apply_le _ _ (hx s hs j.1)
      (b := ‖entries x - entries (1 : SUTwoTuple (Fin g × Fin 2))‖) (fun r c => ?_) r c).trans
          (le_of_eq (by ring))
    exact ((norm_le_pi_norm ((entries x - entries (1 : SUTwoTuple (Fin g × Fin 2))) j r) c).trans
      (norm_le_pi_norm ((entries x - entries (1 : SUTwoTuple (Fin g × Fin 2))) j) r)).trans
          (norm_le_pi_norm _ j)
  · simp [squeezedTwist, hj]
    positivity

/-- The squeezed twists are continuous in time and the tuple. -/
theorem continuous_squeezedTwist :
    Continuous fun q : ℝ × SUTwoTuple (Fin g × Fin 2) => squeezedTwist d hd q.1 q.2 := by
  refine continuous_pi fun j => ?_
  by_cases hj : (j.1 : ℕ) = 0
  · have hsq := continuous_squeeze_commutator (d := d) (hd := hd)
      (X := ℝ × SUTwoTuple (Fin g × Fin 2)) continuous_fst
      ((continuous_apply (j.1, (0 : Fin 2))).comp continuous_snd)
      ((continuous_apply (j.1, (1 : Fin 2))).comp continuous_snd)
    simp only [squeezedTwist, if_pos hj]
    exact (hsq.mul ((continuous_apply j).comp continuous_snd)).mul hsq.inv
  · simp only [squeezedTwist, if_neg hj]
    exact (continuous_apply j).comp continuous_snd

/-- An ambient isotopy is continuous in time and the tuple. -/
theorem IsAmbientIsotopy.continuous_uncurry
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsAmbientIsotopy Φ) :
    Continuous fun q : ℝ × SUTwoTuple (Fin g × Fin 2) => entries (Φ q.1 q.2) := by
  obtain ⟨F, G, hF, -, hFG⟩ := hΦ.smooth
  have e : (fun q : ℝ × SUTwoTuple (Fin g × Fin 2) => entries (Φ q.1 q.2)) =
      fun q => Function.uncurry F (q.1, entries q.2) := funext fun q => ((hFG q.1 q.2).1).symm
  rw [e]
  exact hF.continuous.comp (continuous_fst.prodMk (continuous_pi fun j => continuous_pi fun r =>
    continuous_pi fun c => (continuous_subtype_val.comp
      ((continuous_apply j).comp continuous_snd)).matrix_elem r c))

/-- A reducible tuple is fixed by the squeezed twists. -/
theorem squeezedTwist_eq_self_of_not_isIrreducibleTuple {s : ℝ}
    {x : SUTwoTuple (Fin g × Fin 2)} (hx : ¬ IsIrreducibleTuple x) :
    squeezedTwist d hd s x = x := by
  funext j
  unfold squeezedTwist
  split_ifs
  · have hc : Commute (x (j.1, 0)) (x (j.1, 1)) := by
      by_contra hc
      exact hx ((isIrreducibleTuple_iff _).2 ⟨_, _, hc⟩)
    rw [commutatorElement_eq_one_iff_commute.2 hc, squeeze_one]
    simp
  · rfl

/-- The trivial tuple restricts to the trivial one. -/
theorem restriction_apply_one (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    restriction w (1 : SUTwoTuple (Fin g)) = 1 := by
  funext j
  simp [restriction, show FreeGroup.lift (1 : SUTwoTuple (Fin g)) = 1 from
    FreeGroup.ext_hom _ _ fun i => by simp]

/-- The irreducible meetings of an ambient isotopic left image with the squeezed twists of the right
one, over all times, form a compact set. -/
theorem isCompact_squeezedTwist_meetings (h : IsSplittingPair wU wV)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsAmbientIsotopy Φ) :
    IsCompact {q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      q.1.1 ∈ Icc 0 1 ∧ q.1.2 ∈ Icc 0 1 ∧ IsIrreducibleTuple q.2.1 ∧ IsIrreducibleTuple q.2.2 ∧
        Φ q.1.1 (restriction wU q.2.1) = squeezedTwist d hd q.1.2 (restriction wV q.2.2)} := by
  have := CharacterVariety.compactSpace_suTwo
  obtain ⟨C, hC, hCirr, hfix⟩ := hΦ.compactSupport
  have hone : ¬ IsIrreducibleTuple (1 : SUTwoTuple (Fin g × Fin 2)) := by
    rw [isIrreducibleTuple_iff]
    rintro ⟨i, j, hij⟩
    exact hij (Commute.refl 1)
  obtain ⟨ε, hε, hnear⟩ := exists_eventually_eq_one_of_norm_sub_le h.isUnit_det
  have hU : ∀ᶠ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) in 𝓝 1, restriction wU p.1 ∉ C :=
    (((continuous_restriction wU).comp continuous_fst).tendsto' 1 1
        (by simpa using restriction_apply_one wU)).eventually
      (hC.isClosed.isOpen_compl.mem_nhds fun h1 => hone (hCirr 1 h1))
  have hV : ∀ᶠ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) in 𝓝 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖entries (squeezedTwist d hd s (restriction wV p.2)) - entries (restriction wV p.2)‖ ≤
        ε * ‖entries (restriction wV p.2) - entries (1 : SUTwoTuple (Fin g × Fin 2))‖ :=
    (((continuous_restriction wV).comp continuous_snd).tendsto' 1 1
        (by simpa using restriction_apply_one wV)).eventually
            (eventually_norm_squeezedTwist_sub_le hε)
  have htriv : ∀ᶠ p : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) in 𝓝 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) 1,
        Φ t (restriction wU p.1) = squeezedTwist d hd s (restriction wV p.2) → p = 1 := by
    filter_upwards [hnear, hU, hV] with p hp hpU hpV t _ s hs e
    rw [hfix t _ hpU] at e
    exact hp (e ▸ hpV s hs)
  obtain ⟨O, hO, hOo, h1O⟩ := eventually_nhds_iff.1 htriv
  set S := {q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      entries (Φ q.1.1 (restriction wU q.2.1)) =
        entries (squeezedTwist d hd q.1.2 (restriction wV q.2.2))}
  have hcl : IsClosed S := by
    have hent : Continuous (entries (ι := Fin g × Fin 2)) :=
      continuous_pi fun j => continuous_pi fun r => continuous_pi fun c =>
        (continuous_subtype_val.comp (continuous_apply j)).matrix_elem r c
    have h1 : Continuous fun q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
        (q.1.1, restriction wU q.2.1) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_restriction wU).comp (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
        (q.1.2, restriction wV q.2.2) :=
      (continuous_snd.comp continuous_fst).prodMk
        ((continuous_restriction wV).comp (continuous_snd.comp continuous_snd))
    have h3 : Continuous fun q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
        entries (Φ q.1.1 (restriction wU q.2.1)) := hΦ.continuous_uncurry.comp' h1
    have h4 := (continuous_squeezedTwist (g := g) (d := d) (hd := hd)).comp' h2
    have h5 : Continuous fun q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
        entries (squeezedTwist d hd q.1.2 (restriction wV q.2.2)) := hent.comp' h4
    exact isClosed_eq h3 h5
  have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hO' : IsCompact Oᶜ := hOo.isClosed_compl.isCompact
  have hK : IsCompact (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Oᶜ) ∩ S) :=
    (hI.prod hO').inter_right hcl
  convert hK using 1
  ext ⟨⟨t, s⟩, p⟩
  constructor
  · rintro ⟨ht, hs, hu, -, e⟩
    refine ⟨⟨⟨ht, hs⟩, fun hpO => hone ?_⟩, congrArg entries e⟩
    obtain rfl : p = 1 := hO p hpO t ht s hs e
    rw [← restriction_apply_one wU]
    exact (isIrreducibleTuple_restriction_iff h.closure_range_left _).2 hu
  · rintro ⟨⟨⟨ht, hs⟩, hpO⟩, e⟩
    have e' : Φ t (restriction wU p.1) = squeezedTwist d hd s (restriction wV p.2) :=
      funext fun j => Subtype.ext (Matrix.ext fun r c => congrFun (congrFun (congrFun e j) r) c)
    have hu : IsIrreducibleTuple p.1 := by
      by_contra hu
      have hrU : ¬ IsIrreducibleTuple (restriction wU p.1) := fun h' =>
        hu ((isIrreducibleTuple_restriction_iff h.closure_range_left _).1 h')
      rw [hfix t _ fun h' => hrU (hCirr _ h')] at e'
      have hrV : ¬ IsIrreducibleTuple (restriction wV p.2) := fun h' =>
        hrU (e' ▸ isIrreducibleTuple_squeezedTwist h')
      obtain ⟨e1, e2⟩ := eq_one_of_not_isIrreducibleTuple h.closure_range_left
        h.closure_range_right h.isUnit_det
        (e'.trans (squeezedTwist_eq_self_of_not_isIrreducibleTuple hrV)) hu
      exact hpO (show p ∈ O from (Prod.ext e1 e2 : p = 1) ▸ h1O)
    refine ⟨ht, hs, hu, ?_, e'⟩
    by_contra hv
    have hrV : ¬ IsIrreducibleTuple (restriction wV p.2) := fun h' =>
      hv ((isIrreducibleTuple_restriction_iff h.closure_range_right _).1 h')
    rw [squeezedTwist_eq_self_of_not_isIrreducibleTuple hrV] at e'
    exact hrV (e' ▸ (hΦ.isIrreducibleTuple_iff t _).2
      ((isIrreducibleTuple_restriction_iff h.closure_range_left _).2 hu))

end Canon.CassonHeegaard

end
