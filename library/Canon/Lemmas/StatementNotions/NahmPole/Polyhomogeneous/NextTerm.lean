/-
Polyhomogeneity with the remainders bounded by the next term of the expansion.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Expansion
import Canon.Published3.NahmPole.Conormal

/-!
# The remainder is bounded by the next term

Mazzeo and Witten call a function polyhomogeneous at `y = 0` if it is conormal and has an asymptotic
expansion `∑ y^(γ_j) (log y)^p c_jp(x)`: after the terms of the first exponents the remainder is
bounded by the next term, with all its derivatives along `y ∂_y` and `∂ₓ`.  The library asks that
after the terms with `Re γ ≤ M` it is `O(y^M)`, for every `M`.  The two agree.

## Main definition

* `KapustinWitten.HasAsymptoticExpansion`: the asymptotic expansions of the source.

## Main result

* `KapustinWitten.isPolyhomogeneousOn_iff_hasAsymptoticExpansion`: the two forms agree.
-/

open Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Coord} {f : Coord → E}
  {U : Set (Fin 3 → ℝ)} {c : (Fin 3 → ℝ) → E × E} {q : ℂ × ℕ} {z z₀ : Coord}

/-- The derivative of a term. -/
theorem hasFDerivAt_expansionTerm (hc : DifferentiableAt ℝ c (Fin.init z)) (hz : 0 < z 3) :
    ∃ L : Coord →L[ℝ] E, HasFDerivAt (expansionTerm q c) L z ∧
      (∀ a : Fin 3, L (Pi.single a.castSucc 1) =
        expansionTerm q (fun x => fderiv ℝ c x (Pi.single a 1)) z) ∧
      z 3 • L (Pi.single 3 1) =
        expansionTerm q (fun x => (q.1.re • (c x).1 - q.1.im • (c x).2,
          q.1.im • (c x).1 + q.1.re • (c x).2)) z +
        expansionTerm (q.1, q.2 - 1) (fun x => (q.2 : ℝ) • c x) z := by
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z
  have hl := h3.log hz.ne'
  have hr := h3.rpow_const (p := q.1.re) (.inl hz.ne')
  have hc' := hc.hasFDerivAt.comp z tangentialProj.hasFDerivAt
  have h := (hr.mul (hl.pow q.2)).smul
    (((hl.const_mul q.1.im).cos.smul hc'.fst).sub ((hl.const_mul q.1.im).sin.smul hc'.snd))
  refine ⟨_, h, fun a => ?_, ?_⟩
  · have h4 : (Pi.single a.castSucc 1 : Coord) 3 = 0 :=
      Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from (Fin.castSucc_lt_last a).ne') _
    simp [expansionTerm, tangentialProj_apply, tangentialProj_tangential, h4]
  · simp [expansionTerm, tangentialProj_apply, tangentialProj_normal, Real.rpow_sub_one hz.ne']
    match_scalars <;> field_simp
    all_goals ring

/-- A term is smooth for `y > 0`. -/
theorem contDiffAt_expansionTerm (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U) (hx : Fin.init z ∈ U)
    (hz : 0 < z 3) : ContDiffAt ℝ ∞ (expansionTerm q c) z := by
  have h3 : ContDiffAt ℝ ∞ (fun w : Coord => w 3) z := (contDiff_apply ℝ ℝ 3).contDiffAt
  have hl := h3.log hz.ne'
  have hc' := (hc.contDiffAt (hU.mem_nhds hx)).comp z tangentialProj.contDiff.contDiffAt
  exact ((h3.rpow_const_of_ne hz.ne').mul (hl.pow q.2)).smul
    (((contDiffAt_const.mul hl).cos.smul hc'.fst).sub ((contDiffAt_const.mul hl).sin.smul hc'.snd))

/-- Near the boundary the logarithm is large. -/
theorem eventually_one_le_abs_log (h0 : z₀ 3 = 0) :
    ∀ᶠ z in 𝓝[upperPart] z₀, 1 ≤ |Real.log (z 3)| := by
  have h1 : Tendsto (fun z : Coord => z 3) (𝓝[upperPart] z₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0 ▸ (continuous_apply 3).continuousAt.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
  exact (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).eventually_ge_atTop 1

/-- A larger power of the logarithm. -/
theorem isBigO_log_pow (h0 : z₀ 3 = 0) (r : ℝ) {k k' : ℕ} (hk : k ≤ k') :
    (fun z : Coord => z 3 ^ r * |Real.log (z 3)| ^ k) =O[𝓝[upperPart] z₀]
      fun z => z 3 ^ r * |Real.log (z 3)| ^ k' :=
  (isBigO_refl _ _).mul (.of_bound' (by
    filter_upwards [eventually_one_le_abs_log h0] with z hz
    simpa using pow_le_pow_right₀ hz hk))

/-- **The order of a term**, with its power of the logarithm: all derivatives along the boundary and
`y ∂_y` are bounded by `y ^ (Re γ)` times a power of the logarithm. -/
theorem isBigO_conormalDeriv_expansionTerm (hU : IsOpen U) (h0 : z₀ 3 = 0) (hx : Fin.init z₀ ∈ U)
    (l : List (Fin 4)) : ∀ {c : (Fin 3 → ℝ) → E × E} (q : ℂ × ℕ), ContDiffOn ℝ ∞ c U →
      ∃ k : ℕ, conormalDeriv l (expansionTerm q c) =O[𝓝[upperPart] z₀]
        fun z => z 3 ^ q.1.re * |Real.log (z 3)| ^ k := by
  have hO := (hU.preimage tangentialProj.continuous).inter isOpen_upperPart
  have hev : tangentialProj ⁻¹' U ∩ upperPart ∈ 𝓝[upperPart] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hU.preimage tangentialProj.continuous).mem_nhds hx))
      self_mem_nhdsWithin
  induction l using List.reverseRecOn with
  | nil =>
    intro c q hc
    have hcb : (fun z : Coord => c (Fin.init z)) =O[𝓝[upperPart] z₀] fun _ => (1 : ℝ) :=
      (((hc.continuousOn.continuousAt (hU.mem_nhds hx)).comp
        tangentialProj.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have hcos : (fun z : Coord => Real.cos (q.1.im * Real.log (z 3))) =O[𝓝[upperPart] z₀]
        fun _ => (1 : ℝ) := .of_bound' (.of_forall fun z => by simpa using Real.abs_cos_le_one _)
    have hsin : (fun z : Coord => Real.sin (q.1.im * Real.log (z 3))) =O[𝓝[upperPart] z₀]
        fun _ => (1 : ℝ) := .of_bound' (.of_forall fun z => by simpa using Real.abs_sin_le_one _)
    have h1 := (isBigO_of_le (𝓝[upperPart] z₀) (f := fun z : Coord => z 3 ^ q.1.re *
      Real.log (z 3) ^ q.2) (g := fun z => z 3 ^ q.1.re * |Real.log (z 3)| ^ q.2)
        fun z => by simp).smul ((hcos.smul (isBigO_fst_prod'.trans hcb)).sub
          (hsin.smul (isBigO_snd_prod'.trans hcb)))
    exact ⟨q.2, h1.trans_eventuallyEq (.of_forall fun z => by simp)⟩
  | append_singleton l μ ih =>
    intro c q hc
    rw [conormalDeriv_append]
    have hd {z} (hz : z ∈ tangentialProj ⁻¹' U ∩ upperPart) :=
      hasFDerivAt_expansionTerm (q := q)
        ((hc.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)) hz.2
    induction μ using Fin.lastCases with
    | cast a =>
      have hμ : EqOn (conormalDeriv [a.castSucc] (expansionTerm q c))
          (expansionTerm q fun x => fderiv ℝ c x (Pi.single a 1)) (tangentialProj ⁻¹' U ∩ upperPart)
          := fun z hz => by
        obtain ⟨L, hL, h1, -⟩ := hd hz
        simp only [conormalDeriv, hL.fderiv, h1,
          if_neg (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne), one_smul]
      obtain ⟨k, hk⟩ := ih q ((hc.fderiv_of_isOpen hU le_rfl).clm_apply
        (contDiffOn_const (c := Pi.single a 1)))
      exact ⟨k, hk.congr' (eventually_of_mem hev (conormalDeriv_congr hO hμ l).symm) .rfl⟩
    | last =>
      have hc1 : ContDiffOn ℝ ∞ (fun x => (q.1.re • (c x).1 - q.1.im • (c x).2,
          q.1.im • (c x).1 + q.1.re • (c x).2)) U :=
        ((hc.fst.const_smul _).sub (hc.snd.const_smul _)).prodMk
          ((hc.fst.const_smul _).add (hc.snd.const_smul _))
      have hc2 : ContDiffOn ℝ ∞ (fun x => (q.2 : ℝ) • c x) U := hc.const_smul _
      obtain ⟨k, hk⟩ := ih q hc1
      obtain ⟨k', hk'⟩ := ih (q.1, q.2 - 1) hc2
      refine ⟨max k k', ((hk.trans (isBigO_log_pow h0 _ (le_max_left k k'))).add
        (hk'.trans (isBigO_log_pow h0 _ (le_max_right k k')))).congr'
          (eventually_of_mem hev fun z hz => ?_) .rfl⟩
      rw [← conormalDeriv_add hO (fun z hz => contDiffAt_expansionTerm hU hc1 hz.1 hz.2)
        (fun z hz => contDiffAt_expansionTerm hU hc2 hz.1 hz.2) l hz]
      refine conormalDeriv_congr hO (fun z hz => ?_) l hz
      obtain ⟨L, hL, -, h1⟩ := hd hz
      exact h1.symm.trans (by
        simp [conormalDeriv, hL.fderiv, show Fin.last 3 = (3 : Fin 4) from rfl])

/-- A finite sum of terms whose exponents have the real part `M`. -/
theorem isBigO_conormalDeriv_sum (hU : IsOpen U) (h0 : z₀ 3 = 0) (hx : Fin.init z₀ ∈ U)
    {c : ℂ × ℕ → (Fin 3 → ℝ) → E × E} (l : List (Fin 4)) {M : ℝ} (s : Finset (ℂ × ℕ))
    (hs : ∀ q ∈ s, q.1.re = M ∧ ContDiffOn ℝ ∞ (c q) U) :
    ∃ k : ℕ, conormalDeriv l (fun w => ∑ q ∈ s, expansionTerm q (c q) w) =O[𝓝[upperPart] z₀]
      fun z => z 3 ^ M * |Real.log (z 3)| ^ k := by
  classical
  have hO := (hU.preimage tangentialProj.continuous).inter isOpen_upperPart
  have hev : tangentialProj ⁻¹' U ∩ upperPart ∈ 𝓝[upperPart] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hU.preimage tangentialProj.continuous).mem_nhds hx))
      self_mem_nhdsWithin
  induction s using Finset.induction_on with
  | empty =>
    suffices h : conormalDeriv l (fun _ => (0 : E)) = fun _ => 0 from ⟨0, by simp [h, isBigO_zero]⟩
    induction l with
    | nil => rfl
    | cons μ l ih => funext w; simp [conormalDeriv, ih]
  | insert q s hq ih =>
    obtain ⟨k, hk⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨h1, h2⟩ := hs q (Finset.mem_insert_self q s)
    obtain ⟨k', hk'⟩ := isBigO_conormalDeriv_expansionTerm hU h0 hx l q h2
    rw [h1] at hk'
    refine ⟨max k' k, ((hk'.trans (isBigO_log_pow h0 _ (le_max_left k' k))).add
      (hk.trans (isBigO_log_pow h0 _ (le_max_right k' k)))).congr'
        (eventually_of_mem hev fun z hz => ?_) .rfl⟩
    simp only [Finset.sum_insert hq]
    exact (conormalDeriv_add hO (fun z hz => contDiffAt_expansionTerm hU h2 hz.1 hz.2)
      (fun z hz => ContDiffAt.sum fun q hq => contDiffAt_expansionTerm hU
        (hs q (Finset.mem_insert_of_mem hq)).2 hz.1 hz.2) l hz).symm

/-- Exponents with finitely many below each real part can be listed by their real parts. -/
theorem exists_enumeration {Γ : Set ℂ} (hΓ : Γ.Infinite)
    (h : ∀ M : ℝ, {z ∈ Γ | z.re ≤ M}.Finite) :
    ∃ γ : ℕ → ℂ, γ.Injective ∧ range γ = Γ ∧ Monotone fun j => (γ j).re := by
  let _ : LinearOrder Γ := LinearOrder.lift' (fun z : Γ => toLex (z.1.re, z.1.im)) fun z w h =>
    Subtype.ext (Complex.ext (congrArg (fun x => (ofLex x).1) h)
      (congrArg (fun x => (ofLex x).2) h))
  have hle {z w : Γ} (h : z ≤ w) : z.1.re ≤ w.1.re := by
    rcases (Prod.Lex.le_iff (x := toLex (z.1.re, z.1.im)) (y := toLex (w.1.re, w.1.im))).1 h
      with h | h
    exacts [h.le, h.1.le]
  have hfin (w : Γ) : (Iic w).Finite :=
    ((h w.1.re).preimage Subtype.val_injective.injOn).subset fun z hz => ⟨z.2, hle hz⟩
  let _ := LocallyFiniteOrder.ofFiniteIcc fun a b : Γ => (hfin b).subset Icc_subset_Iic_self
  have := hΓ.to_subtype
  have : NoMaxOrder Γ := ⟨fun w => by
    obtain ⟨z, hz⟩ := (hfin w).exists_notMem
    exact ⟨z, not_le.1 hz⟩⟩
  obtain ⟨w⟩ : Nonempty Γ := inferInstance
  obtain ⟨b, hb⟩ := (hfin w).exists_minimal nonempty_Iic
  have hb' (z : Γ) : b ≤ z := (le_total z w).elim
    (fun h => (le_total b z).elim id fun h' => hb.2 h h') fun h => le_trans hb.1 h
  let _ : OrderBot Γ := { bot := b, bot_le := hb' }
  let _ := LinearLocallyFiniteOrder.succOrder Γ
  let _ := LinearLocallyFiniteOrder.predOrder Γ
  let e := (orderIsoNatOfLinearSuccPredArch (ι := Γ)).symm
  refine ⟨fun n => e n, Subtype.val_injective.comp e.injective, ?_,
    fun i j hij => hle (e.monotone hij)⟩
  exact (range_comp _ _).trans (by rw [e.surjective.range_eq, image_univ, Subtype.range_coe])

/-- The series `∑ y ^ (γ j) (log y) ^ p c_jp(x)`, with `p < P j`, is an **asymptotic expansion** of
`f` at `y = 0` on `S`: after the terms of the first `N` exponents the remainder is bounded by the
next one, that is by `y ^ Re (γ N)` times a power of the logarithm, near each boundary point, and so
are all its derivatives along `y ∂_y` and `∂ₓ`.

See more: mazzeo-witten-nahm-pole-boundary p.40 -/
def HasAsymptoticExpansion (S : Set Coord) (f : Coord → E) (γ : ℕ → ℂ) (P : ℕ → ℕ)
    (c : ℕ → ℕ → (Fin 3 → ℝ) → E × E) : Prop :=
  ∀ (N : ℕ) (l : List (Fin 4)), ∀ z₀ ∈ S, z₀ 3 = 0 → ∃ (C : ℝ) (k : ℕ),
    ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀,
      ‖conormalDeriv l (fun w => f w - ∑ j ∈ Finset.range N, ∑ p ∈ Finset.range (P j),
        expansionTerm (γ j, p) (c j p) w) z‖ ≤ C * (z 3 ^ (γ N).re * |Real.log (z 3)| ^ k)

/-- Near a boundary point the part of `S` where `y > 0` is the upper half space. -/
theorem nhdsWithin_eq {W : Set Coord} (hW : IsOpen W) (hz : z₀ ∈ W) :
    𝓝[W ∩ {z | 0 ≤ z 3} ∩ {z | 0 < z 3}] z₀ = 𝓝[upperPart] z₀ := by
  have h : W ∩ {z : Coord | 0 ≤ z 3} ∩ {z | 0 < z 3} = W ∩ upperPart := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, show 0 ≤ z 3 from le_of_lt h.2⟩, h.2⟩⟩
  rw [h, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hz))]

/-- The bounds of the library from those of the source. -/
theorem isPolyhomogeneousOn_of_hasAsymptoticExpansion {W : Set Coord} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f (W ∩ {z | 0 ≤ z 3} ∩ {z | 0 < z 3})) {γ : ℕ → ℂ} {P : ℕ → ℕ}
    {c : ℕ → ℕ → (Fin 3 → ℝ) → E × E} (hγ : γ.Injective) (hm : Monotone fun j => (γ j).re)
    (ht : Tendsto (fun j => (γ j).re) atTop atTop)
    (hc : ∀ j p, ContDiffOn ℝ ∞ (c j p) {x | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}})
    (h : HasAsymptoticExpansion (W ∩ {z | 0 ≤ z 3}) f γ P c) :
    IsPolyhomogeneousOn (W ∩ {z | 0 ≤ z 3}) f := by
  classical
  let s (N : ℕ) : Finset (ℂ × ℕ) :=
    ((Finset.range N).sigma fun j => Finset.range (P j)).image fun x => (γ x.1, x.2)
  have hs (M : ℝ) : ∃ N, M < (γ N).re ∧
      {q ∈ {q : ℂ × ℕ | ∃ j, q.1 = γ j ∧ q.2 < P j} | q.1.re ≤ M} = s N := by
    obtain ⟨N, hN, hN'⟩ : ∃ N, M < (γ N).re ∧ ∀ j < N, (γ j).re ≤ M := by
      have h1 := (ht.eventually_gt_atTop M).exists
      exact ⟨Nat.find h1, Nat.find_spec h1, fun j hj => not_lt.1 (Nat.find_min h1 hj)⟩
    refine ⟨N, hN, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨j, h1, h2⟩, h3⟩
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨j, q.2⟩, Finset.mem_sigma.2
        ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 h2⟩, Prod.ext h1.symm rfl⟩)
      by_contra! h4
      rw [h1] at h3
      exact (hN.trans_le (hm h4)).not_ge h3
    · intro hq
      obtain ⟨⟨j, p⟩, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hj
      exact ⟨⟨j, rfl, hj.2⟩, hN' j hj.1⟩
  refine ⟨⟨W, hW, rfl⟩, hf, {q | ∃ j, q.1 = γ j ∧ q.2 < P j},
    fun q => c (γ.invFun q.1) q.2, fun M => ?_, fun q _ => hc _ _, fun M l z₀ hz₀ h0 => ?_⟩
  · obtain ⟨N, -, hN⟩ := hs M
    exact hN ▸ (s N).finite_toSet
  · obtain ⟨N, hN, hN'⟩ := hs M
    obtain ⟨C, k, hC⟩ := h N l z₀ hz₀ h0
    have hsum (w : Coord) : ∑ᶠ q ∈ {q ∈ {q : ℂ × ℕ | ∃ j, q.1 = γ j ∧ q.2 < P j} | q.1.re ≤ M},
        expansionTerm q (c (γ.invFun q.1) q.2) w =
          ∑ j ∈ Finset.range N, ∑ p ∈ Finset.range (P j), expansionTerm (γ j, p) (c j p) w := by
      rw [hN', finsum_mem_coe_finset, Finset.sum_image, Finset.sum_sigma]
      · simp only [Function.leftInverse_invFun hγ _]
      · rintro ⟨j, p⟩ _ ⟨j', p'⟩ _ h
        obtain rfl := hγ (congrArg Prod.fst h)
        obtain rfl : p = p' := congrArg Prod.snd h
        rfl
    simp only [hsum]
    obtain ⟨L, hL⟩ := exists_abs_log_pow_le k (sub_pos.2 hN) 1
    refine ⟨|C| * L, ?_⟩
    rw [nhdsWithin_eq hW hz₀.1] at hC ⊢
    have h1 : ∀ᶠ z : Coord in 𝓝[upperPart] z₀, z 3 < 1 := nhdsWithin_le_nhds
      ((continuous_apply 3).continuousAt.eventually_lt continuousAt_const (by simp [h0]))
    filter_upwards [hC, h1, self_mem_nhdsWithin] with z hz h1 (hy : 0 < z 3)
    calc _ ≤ C * (z 3 ^ (γ N).re * |Real.log (z 3)| ^ k) := hz
      _ ≤ |C| * (z 3 ^ (γ N).re * (L * z 3 ^ (-((γ N).re - M)))) :=
        mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left (hL _ hy h1.le) (by positivity))
          (by positivity) (abs_nonneg C)
      _ = |C| * L * (z 3 ^ (γ N).re * z 3 ^ (-((γ N).re - M))) := by ring
      _ = _ := by rw [← Real.rpow_add hy]; ring_nf

/-- Below all exponents of an expansion there is a real number. -/
theorem exists_lt_re {I : Set (ℂ × ℕ)} (h : ∀ M : ℝ, {q ∈ I | q.1.re ≤ M}.Finite) :
    ∃ a : ℝ, {q ∈ I | q.1.re ≤ a} = ∅ := by
  obtain ⟨a, ha⟩ := ((h 0).image fun q => q.1.re).bddBelow
  refine ⟨min a 0 - 1, eq_empty_of_forall_notMem fun q hq => ?_⟩
  have h1 : q.1.re ≤ min a 0 - 1 := hq.2
  have h2 : a ≤ q.1.re := ha ⟨q, ⟨hq.1, by linarith [min_le_right a 0]⟩, rfl⟩
  linarith [min_le_left a 0]

/-- The bounds of the source from those of the library. -/
theorem exists_hasAsymptoticExpansion {W : Set Coord} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f (W ∩ {z | 0 ≤ z 3} ∩ {z | 0 < z 3})) {I : Set (ℂ × ℕ)}
    {c : ℂ × ℕ → (Fin 3 → ℝ) → E × E} (hI : ∀ M : ℝ, {q ∈ I | q.1.re ≤ M}.Finite)
    (hc : ∀ q ∈ I, ContDiffOn ℝ ∞ (c q) {x | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}})
    (h : ∀ M : ℝ, ∀ l : List (Fin 4), ∀ z₀ ∈ W ∩ {z | 0 ≤ z 3}, z₀ 3 = 0 → ∃ C : ℝ,
      ∀ᶠ z in 𝓝[W ∩ {z | 0 ≤ z 3} ∩ {z | 0 < z 3}] z₀, ‖conormalDeriv l
        (fun w => f w - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ M}, expansionTerm q (c q) w) z‖ ≤ C * z 3 ^ M) :
    ∃ (γ : ℕ → ℂ) (P : ℕ → ℕ) (c : ℕ → ℕ → (Fin 3 → ℝ) → E × E), γ.Injective ∧
      (Monotone fun j => (γ j).re) ∧ Tendsto (fun j => (γ j).re) atTop atTop ∧
        (∀ j p, ContDiffOn ℝ ∞ (c j p) {x | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}}) ∧
          HasAsymptoticExpansion (W ∩ {z | 0 ≤ z 3}) f γ P c := by
  classical
  -- the exponents of the expansion, and the natural numbers, so that there are infinitely many
  let Γ : Set ℂ := Prod.fst '' I ∪ range ((↑) : ℕ → ℂ)
  have hΓ (M : ℝ) : {z ∈ Γ | z.re ≤ M}.Finite := by
    refine (((hI M).image Prod.fst).union ((finite_Iic ⌊M⌋₊).image ((↑) : ℕ → ℂ))).subset ?_
    rintro _ ⟨⟨q, hq, rfl⟩ | ⟨n, rfl⟩, hM⟩
    · exact .inl ⟨q, ⟨hq, hM⟩, rfl⟩
    · exact .inr ⟨n, Nat.le_floor (by simpa using hM), rfl⟩
  obtain ⟨γ, hγ, hγΓ, hm⟩ := exists_enumeration
    ((infinite_range_of_injective Nat.cast_injective).mono subset_union_right) hΓ
  have hP (j) : ∃ P, ∀ p, (γ j, p) ∈ I → p < P := by
    obtain ⟨P, hP⟩ := ((hI (γ j).re).image Prod.snd).bddAbove
    exact ⟨P + 1, fun p hp => Nat.lt_succ_of_le (hP ⟨_, ⟨hp, le_rfl⟩, rfl⟩)⟩
  choose P hP using hP
  refine ⟨γ, P, fun j p => if (γ j, p) ∈ I then c (γ j, p) else 0, hγ, hm, ?_, fun j p => ?_,
    fun N l z₀ hz₀ h0 => ?_⟩
  · refine tendsto_atTop.2 fun M => ?_
    rw [← Nat.cofinite_eq_atTop]
    exact ((hΓ M).preimage hγ.injOn).subset fun j hj =>
      ⟨hγΓ.le ⟨j, rfl⟩, (not_le.1 (show ¬ M ≤ (γ j).re from hj)).le⟩
  · by_cases hp : (γ j, p) ∈ I
    · simpa only [if_pos hp] using hc _ hp
    · simp only [if_neg hp]
      exact contDiffOn_const
  let B := (hI (γ N).re).toFinset
  have hB (q) : q ∈ B ↔ q ∈ I ∧ q.1.re ≤ (γ N).re := (hI (γ N).re).mem_toFinset
  let A := B.filter fun q => ∃ j < N, q.1 = γ j
  -- the terms before the exponent `γ N`
  have hA (w : Coord) : ∑ j ∈ Finset.range N, ∑ p ∈ Finset.range (P j),
      expansionTerm (γ j, p) (if (γ j, p) ∈ I then c (γ j, p) else 0) w =
        ∑ q ∈ A, expansionTerm q (c q) w := by
    have h1 (q : ℂ × ℕ) : expansionTerm q (if q ∈ I then c q else 0) w =
        if q ∈ I then expansionTerm q (c q) w else 0 := by
      split_ifs
      exacts [rfl, by simp [expansionTerm]]
    simp only [h1]
    rw [Finset.sum_sigma', ← Finset.sum_filter]
    refine Finset.sum_nbij (fun x => (γ x.1, x.2)) ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨j, p⟩ hj
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hj
      exact Finset.mem_filter.2 ⟨(hB _).2 ⟨hj.2, hm hj.1.1.le⟩, j, hj.1.1, rfl⟩
    · rintro ⟨j, p⟩ _ ⟨j', p'⟩ _ h
      obtain rfl := hγ (congrArg Prod.fst h)
      obtain rfl : p = p' := congrArg Prod.snd h
      rfl
    · rintro ⟨z, p⟩ hq
      obtain ⟨hq, j, hj, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      have hp := ((hB _).1 hq).1
      exact ⟨⟨j, p⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_sigma.2
        ⟨Finset.mem_range.2 hj, Finset.mem_range.2 (hP j p hp)⟩, hp⟩), rfl⟩
  -- the other terms with real part at most `Re (γ N)` have exactly this real part
  have hBA (q) (hq : q ∈ B \ A) : q.1.re = (γ N).re ∧
      ContDiffOn ℝ ∞ (c q) {x | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}} := by
    obtain ⟨hq, hqA⟩ := Finset.mem_sdiff.1 hq
    obtain ⟨hqI, hqN⟩ := (hB q).1 hq
    refine ⟨hqN.antisymm ?_, hc q hqI⟩
    obtain ⟨j, hj⟩ := hγΓ.ge (.inl ⟨q, hqI, rfl⟩)
    rw [← hj]
    exact hm (not_lt.1 fun h => hqA (Finset.mem_filter.2 ⟨hq, j, h, hj.symm⟩))
  have hU : {x | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}} = boundaryPart W := by
    ext x
    simp [boundaryPart, snoc_height]
  have hx : Fin.init z₀ ∈ boundaryPart W := by
    rw [boundaryPart, mem_ofPred_eq, ← h0]
    exact (Fin.snoc_init_self z₀).symm ▸ hz₀.1
  rw [hU] at hc hBA
  have hUo := isOpen_boundaryPart hW
  have hO := (hW.inter (hUo.preimage tangentialProj.continuous)).inter isOpen_upperPart
  have hev : W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart ∈ 𝓝[upperPart] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hW.inter
      (hUo.preimage tangentialProj.continuous)).mem_nhds ⟨hz₀.1, hx⟩)) self_mem_nhdsWithin
  obtain ⟨k, hk⟩ := isBigO_conormalDeriv_sum hUo h0 hx l (B \ A) hBA
  obtain ⟨C, hC⟩ := h (γ N).re l z₀ hz₀ h0
  simp only [finsum_mem_eq_finite_toFinset_sum _ (hI (γ N).re)] at hC
  simp only [hA]
  rw [nhdsWithin_eq hW hz₀.1] at hC ⊢
  have h1 : conormalDeriv l (fun w => f w - ∑ q ∈ B, expansionTerm q (c q) w) =O[𝓝[upperPart] z₀]
      fun z => z 3 ^ (γ N).re * |Real.log (z 3)| ^ 0 := by
    refine .of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with z hz (hy : 0 < z 3)
    simpa [abs_of_pos (Real.rpow_pos_of_pos hy _)] using hz
  obtain ⟨C', hC'⟩ := ((h1.trans (isBigO_log_pow h0 _ k.zero_le)).add hk).bound
  refine ⟨C', k, ?_⟩
  filter_upwards [hC', hev, self_mem_nhdsWithin] with z hz hzO (hy : 0 < z 3)
  rw [Real.norm_of_nonneg (by positivity)] at hz
  have hs (s : Finset (ℂ × ℕ)) (hs : s ⊆ B) (w) (hw : w ∈ W ∩ tangentialProj ⁻¹' boundaryPart W ∩
      upperPart) : ContDiffAt ℝ ∞ (fun w => ∑ q ∈ s, expansionTerm q (c q) w) w :=
    ContDiffAt.sum fun q hq =>
      contDiffAt_expansionTerm hUo (hc q ((hB q).1 (hs hq)).1) hw.1.2 hw.2
  have hf' (w) (hw : w ∈ W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart) : ContDiffAt ℝ ∞ f w :=
    hf.contDiffAt (mem_of_superset ((hW.inter isOpen_upperPart).mem_nhds ⟨hw.1.1, hw.2⟩)
      fun z hz => ⟨⟨hz.1, show 0 ≤ z 3 from le_of_lt hz.2⟩, hz.2⟩)
  refine (congrArg norm (.trans (congrArg (conormalDeriv l · z) (funext fun w => ?_))
    (conormalDeriv_add hO (fun w hw => (hf' w hw).sub (hs B subset_rfl w hw))
      (hs (B \ A) Finset.sdiff_subset) l hzO))).trans_le hz
  rw [← Finset.sum_sdiff (show A ⊆ B from Finset.filter_subset _ B)]
  abel

/-- **Polyhomogeneous functions as in the source**: they are conormal of some order and have an
asymptotic expansion, with exponents whose real parts tend to infinity and smooth coefficients. -/
theorem isPolyhomogeneousOn_iff_hasAsymptoticExpansion :
    IsPolyhomogeneousOn S f ↔ (∃ a, Published3.IsConormalOn ⊤ a S f) ∧
      ∃ (γ : ℕ → ℂ) (P : ℕ → ℕ) (c : ℕ → ℕ → (Fin 3 → ℝ) → E × E), γ.Injective ∧
        (Monotone fun j => (γ j).re) ∧ Tendsto (fun j => (γ j).re) atTop atTop ∧
          (∀ j p, ContDiffOn ℝ ∞ (c j p) {x | (Fin.snoc x 0 : Coord) ∈ S}) ∧
            HasAsymptoticExpansion S f γ P c := by
  constructor
  · rintro ⟨⟨W, hW, rfl⟩, hf, I, c, hI, hc, h⟩
    refine ⟨?_, exists_hasAsymptoticExpansion hW hf hI hc h⟩
    obtain ⟨a, ha⟩ := exists_lt_re hI
    refine ⟨a, ⟨W, hW, rfl⟩, hf, fun l _ z₀ hz₀ h0 => ?_⟩
    simpa only [ha, finsum_mem_empty, sub_zero] using h a l z₀ hz₀ h0
  · rintro ⟨⟨a, ⟨W, hW, rfl⟩, hf, -⟩, γ, P, c, hγ, hm, ht, hc, h⟩
    exact isPolyhomogeneousOn_of_hasAsymptoticExpansion hW hf hγ hm ht hc h

end KapustinWitten
