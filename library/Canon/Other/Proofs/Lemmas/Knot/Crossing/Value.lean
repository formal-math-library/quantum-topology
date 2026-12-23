import Canon.Other.Proofs.Lemmas.Knot.Chain.Closure
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Knot.LinkingReflection

/-!
# The pairing at a crossing

Two arcs whose shadows cross once, the first underneath, have one cross pairing up to the sign of
the crossing, and it is not zero: such a pair deforms to a straight one, the mirror image changes
the sign, and two squares linked once reduce to a straight pair.

## Main statements

* `Canon.ChainLinking.crossPairing_eq_sign`.
-/

noncomputable section

open Set Filter Function
open scoped Topology Matrix

namespace Canon.ChainLinking

/-- The arcs `U` and `O` rise through the height `m` (of the second coordinate) and cross there
once, `U` underneath; `O` comes from the lower left exactly if `o` holds. -/
structure IsCrossingPair (o : Bool) (ε m : ℝ) (U O : ℝ → V) : Prop where
  contDiff : ContDiff ℝ 1 U ∧ ContDiff ℝ 1 O
  depth_under : ∀ t, -1 < U t 2 ∧ U t 2 + ε < 1
  depth_over : ∀ t, -1 < O t 2 ∧ O t 2 + ε < 1
  ends_under : U 0 1 < m ∧ m < U 1 1
  ends_over : O 0 1 < m ∧ m < O 1 1
  sides : ∀ s t, U s 1 = O t 1 →
    (U s 1 < m → bif o then O t 0 < U s 0 else U s 0 < O t 0) ∧
    (m < U s 1 → bif o then U s 0 < O t 0 else O t 0 < U s 0) ∧
    (U s 1 = m → U s 0 = O t 0 ∧ U s 2 + ε < O t 2)

variable {o : Bool} {ε ε' m m' : ℝ} {U O U' O' γ : ℝ → V}

/-! ### An arc closed at a height -/

/-- The multiplicities of the curves of a closed arc. -/
def closedSign : Fin 7 → ℤ := ![1, -1, -1, -1, 1, 1, 1]

/-- An arc with the six segments that close it at `z = h`. -/
def closedArc (h : ℝ) (γ : ℝ → V) : Fin 7 → ℝ → V :=
  ![γ, segment !₂[0, -1, h] !₂[0, γ 1 1, h], segment !₂[0, γ 1 1, h] !₂[γ 1 0, γ 1 1, h],
    segment !₂[γ 1 0, γ 1 1, h] (γ 1), segment !₂[0, -1, h] !₂[0, γ 0 1, h],
    segment !₂[0, γ 0 1, h] !₂[γ 0 0, γ 0 1, h], segment !₂[γ 0 0, γ 0 1, h] (γ 0)]

lemma closeAt_single (h : ℝ) (γ : ℝ → V) :
    closeAt h (Finsupp.single γ 1) = family closedSign (closedArc h γ) := by
  simp [closeAt, boundary, leg, family, closedArc, closedSign, Fin.sum_univ_seven,
    Fin.sum_univ_three, Finsupp.single_neg]
  abel

lemma crossPairing_single (ε : ℝ) (U O : ℝ → V) :
    crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) =
      pairing (family closedSign (closedArc 1 (lift ε ∘ U)))
        (family closedSign (closedArc (-1) O)) := by
  rw [crossPairing_apply, mapChain_single, closeAt_single, closeAt_single]

/-- A point of a closed arc is at the height, or straight between the height and a point of the
arc, which is an end unless it is that point. -/
lemma closedArc_cases (h : ℝ) (γ : ℝ → V) (i : Fin 7) (s : ℝ) :
    closedArc h γ i s 2 = h ∨ ∃ t, closedArc h γ i s 0 = γ t 0 ∧ closedArc h γ i s 1 = γ t 1 ∧
      closedArc h γ i s 2 ∈ uIcc (γ t 2) h ∧
      (closedArc h γ i s 2 = γ t 2 ∨ t = 0 ∨ t = 1) := by
  have hu : ∀ a b : ℝ, a + flat s * (b - a) ∈ uIcc b a := fun a b => by
    obtain ⟨h0, h1⟩ := flat_mem_Icc s
    rcases le_total a b with hab | hab
    · rw [uIcc_of_ge hab]; constructor <;> nlinarith
    · rw [uIcc_of_le hab]; constructor <;> nlinarith
  fin_cases i
  · exact .inr ⟨s, rfl, rfl, left_mem_uIcc, .inl rfl⟩
  · exact .inl (by simp [closedArc, segment])
  · exact .inl (by simp [closedArc, segment])
  · exact .inr ⟨1, by simp [closedArc, segment], by simp [closedArc, segment],
      by simpa [closedArc, segment] using hu h (γ 1 2), .inr (.inr rfl)⟩
  · exact .inl (by simp [closedArc, segment])
  · exact .inl (by simp [closedArc, segment])
  · exact .inr ⟨0, by simp [closedArc, segment], by simp [closedArc, segment],
      by simpa [closedArc, segment] using hu h (γ 0 2), .inr (.inl rfl)⟩

lemma contDiff_uncurry_closedArc {Γ : ℝ → ℝ → V} (hΓ : ContDiff ℝ 1 (uncurry Γ)) (h : ℝ)
    (i : Fin 7) : ContDiff ℝ 1 (uncurry fun u => closedArc h (Γ u) i) := by
  have hp : ∀ c : ℝ, ContDiff ℝ 1 fun u => Γ u c := fun c =>
    hΓ.comp (contDiff_id.prodMk contDiff_const)
  have hk : ∀ (c : ℝ) (k : Fin 3), ContDiff ℝ 1 fun u => Γ u c k := fun c k =>
    (contDiff_piLp 2).1 (hp c) k
  have hv : ∀ f g : ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiff ℝ 1 fun u => (!₂[f u, g u, h] : V) := fun f g hf hg =>
    (contDiff_piLp 2).2 fun k => by fin_cases k <;> simp <;> fun_prop
  have hs : ∀ p q : ℝ → V, ContDiff ℝ 1 p → ContDiff ℝ 1 q →
      ContDiff ℝ 1 (uncurry fun u => segment (p u) (q u)) := fun p q h1 h2 =>
    (h1.comp contDiff_fst).add
      ((contDiff_flat.comp contDiff_snd).smul ((h2.comp contDiff_fst).sub (h1.comp contDiff_fst)))
  fin_cases i
  · exact hΓ
  · exact hs _ _ contDiff_const (hv _ _ contDiff_const (hk 1 1))
  · exact hs _ _ (hv _ _ contDiff_const (hk 1 1)) (hv _ _ (hk 1 0) (hk 1 1))
  · exact hs _ _ (hv _ _ (hk 1 0) (hk 1 1)) (hp 1)
  · exact hs _ _ contDiff_const (hv _ _ contDiff_const (hk 0 1))
  · exact hs _ _ (hv _ _ contDiff_const (hk 0 1)) (hv _ _ (hk 0 0) (hk 0 1))
  · exact hs _ _ (hv _ _ (hk 0 0) (hk 0 1)) (hp 0)

lemma continuous_deriv_uncurry {Γ : ℝ → ℝ → V} (hΓ : ContDiff ℝ 1 (uncurry Γ)) :
    Continuous fun p : ℝ × ℝ => deriv (Γ p.1) p.2 := by
  have e : ∀ x t, deriv (Γ x) t = fderiv ℝ (uncurry Γ) (x, t) (0, 1) := fun x t =>
    ((hΓ.differentiable one_ne_zero (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv
  simp only [e]
  exact (hΓ.continuous_fderiv one_ne_zero).clm_apply continuous_const

namespace IsCrossingPair

/-- The lifted lower arc, closed above, misses the upper one, closed below. -/
lemma closedArc_ne (hε : 0 < ε) (h : IsCrossingPair o ε m U O) (i j : Fin 7) (s t : ℝ) :
    closedArc 1 (lift ε ∘ U) i s ≠ closedArc (-1) O j t := fun e => by
  rcases closedArc_cases 1 (lift ε ∘ U) i s with hp | ⟨a, a0, a1, a2, a3⟩ <;>
    rcases closedArc_cases (-1) O j t with hq | ⟨b, b0, b1, b2, b3⟩ <;> rw [e] at *
  · linarith
  · rw [uIcc_of_ge (h.depth_over b).1.le] at b2
    linarith [b2.2, (h.depth_over b).2, h.depth_over b, h.depth_under 0]
  · simp only [comp_apply, lift_apply_two, uIcc_of_le (h.depth_under a).2.le] at a2
    linarith [a2.1, (h.depth_under a).1]
  · simp only [comp_apply, lift_apply_zero, lift_apply_one, lift_apply_two] at a0 a1 a3
    have hy : U a 1 = O b 1 := by rw [← a1, ← b1]
    have hx : U a 0 = O b 0 := by rw [← a0, ← b0]
    obtain ⟨h1, h2, h3⟩ := h.sides a b hy
    rcases lt_trichotomy (U a 1) m with hm | hm | hm
    · cases o <;> simp [hx] at h1 <;> linarith
    · have ha : closedArc (-1) O j t 2 = U a 2 + ε := by
        rcases a3 with a3 | rfl | rfl
        exacts [a3, absurd hm h.ends_under.1.ne, absurd hm h.ends_under.2.ne']
      have hb : closedArc (-1) O j t 2 = O b 2 := by
        rcases b3 with b3 | rfl | rfl
        exacts [b3, absurd (hy.symm.trans hm) h.ends_over.1.ne,
          absurd (hy.symm.trans hm) h.ends_over.2.ne']
      linarith [(h3 hm).2]
    · cases o <;> simp [hx] at h2 <;> linarith

lemma lt_one (h : IsCrossingPair o ε m U O) : ε < 1 := by
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one
    (((contDiff_piLp 2).1 h.contDiff.1 1).continuous.continuousOn)
    (show m ∈ Icc (U 0 1) (U 1 1) from ⟨h.ends_under.1.le, h.ends_under.2.le⟩)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one
    (((contDiff_piLp 2).1 h.contDiff.2 1).continuous.continuousOn)
    (show m ∈ Icc (O 0 1) (O 1 1) from ⟨h.ends_over.1.le, h.ends_over.2.le⟩)
  linarith [((h.sides s t (hs.trans ht.symm)).2.2 hs).2, (h.depth_under s).1, (h.depth_over t).2]

end IsCrossingPair

/-! ### Deforming a pair -/

/-- The cross pairing is constant along a deformation through crossing pairs. -/
lemma crossPairing_eq_of_deformation {e k : ℝ → ℝ} {A B : ℝ → ℝ → V} (he : ContDiff ℝ 1 e)
    (hA : ContDiff ℝ 1 (uncurry A)) (hB : ContDiff ℝ 1 (uncurry B))
    (he₀ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < e u)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsCrossingPair o (e u) (k u) (A u) (B u)) :
    crossPairing (e 0) (Finsupp.single (A 0) 1) (Finsupp.single (B 0) 1) =
      crossPairing (e 1) (Finsupp.single (A 1) 1) (Finsupp.single (B 1) 1) := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hA' : ContDiff ℝ 1 (uncurry fun u => lift (e u) ∘ A u) :=
    hA.add ((he.comp contDiff_fst).smul contDiff_const)
  have c := fun (hG : ℝ) {G : ℝ → ℝ → V} (g : ContDiff ℝ 1 (uncurry G)) (i : Fin 7) =>
    contDiff_uncurry_closedArc g hG i
  have hι : Continuous fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  simp only [crossPairing_single]
  exact pairing_eq_of_homotopy (X := Icc (0 : ℝ) 1)
    (Γ := fun x => closedArc 1 (lift (e x) ∘ A x)) (Δ := fun x => closedArc (-1) (B x))
    (fun i => (c 1 hA' i).continuous.comp hι)
    (fun i => (continuous_deriv_uncurry (c 1 hA' i)).comp hι)
    (fun i => (c (-1) hB i).continuous.comp hι)
    (fun i => (continuous_deriv_uncurry (c (-1) hB i)).comp hι)
    (fun x i => (c 1 hA' i).comp (contDiff_const.prodMk contDiff_id))
    (fun x i => (c (-1) hB i).comp (contDiff_const.prodMk contDiff_id))
    (fun x => by rw [← closeAt_single]; exact boundary_closeAt _ _)
    (fun x => by rw [← closeAt_single]; exact boundary_closeAt _ _)
    (fun x => (h x x.2).closedArc_ne (he₀ x x.2)) ⟨0, by simp⟩ ⟨1, by simp⟩

/-- The pairSlope of the straight pair of a handedness. -/
def pairSlope (o : Bool) : ℝ := bif o then -1 else 1

/-- The arc at depth `z` that follows the heights `y` on the line of pairSlope `a` through height
`m`. -/
def straightArc (a m z : ℝ) (y : ℝ → ℝ) (t : ℝ) : V := !₂[a * (y t - m), y t, z]

lemma isCrossingPair_straight (o : Bool) (hε : 0 < ε) (hε' : ε < 1) {y y' : ℝ → ℝ}
    (hy : ContDiff ℝ 1 y) (hy' : ContDiff ℝ 1 y') (h0 : y 0 < m ∧ m < y 1)
    (h1 : y' 0 < m ∧ m < y' 1) :
    IsCrossingPair o ε m (straightArc (pairSlope o) m (-(1 + ε) / 2) y)
      (straightArc (-pairSlope o) m ((1 - ε) / 2) y') where
  contDiff :=
    ⟨(contDiff_piLp 2).2 fun k => by fin_cases k <;> simp [straightArc] <;> fun_prop,
      (contDiff_piLp 2).2 fun k => by fin_cases k <;> simp [straightArc] <;> fun_prop⟩
  depth_under _ := by simp [straightArc]; constructor <;> linarith
  depth_over _ := by simp [straightArc]; constructor <;> linarith
  ends_under := by simpa [straightArc] using h0
  ends_over := by simpa [straightArc] using h1
  sides s t e := by
    simp [straightArc] at e ⊢
    cases o <;> simp [pairSlope] <;>
      refine ⟨fun hm => by linarith, fun hm => by linarith, fun hm => ⟨by linarith, by linarith⟩⟩

/-- Convex combinations keep strict inequalities. -/
lemma mix_lt_mix {a b c d u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h₁ : a < b) (h₂ : c < d) :
    (1 - u) * a + u * c < (1 - u) * b + u * d := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using h₁
  · nlinarith [hu.2]

namespace IsCrossingPair

/-- A pair has the pairing of the straight pair with its heights. -/
lemma crossPairing_eq_straight (hε : 0 < ε) (h : IsCrossingPair o ε m U O) :
    crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) =
      crossPairing ε (Finsupp.single (straightArc (pairSlope o) m (-(1 + ε) / 2) fun t => U t 1) 1)
        (Finsupp.single (straightArc (-pairSlope o) m ((1 - ε) / 2) fun t => O t 1) 1) := by
  have hs := isCrossingPair_straight o hε h.lt_one ((contDiff_piLp 2).1 h.contDiff.1 1)
    ((contDiff_piLp 2).1 h.contDiff.2 1) h.ends_under h.ends_over
  set U' := straightArc (pairSlope o) m (-(1 + ε) / 2) fun t => U t 1
  set O' := straightArc (-pairSlope o) m ((1 - ε) / 2) fun t => O t 1
  have hU' : ∀ t, U' t 1 = U t 1 := fun t => by simp [U', straightArc]
  have hO' : ∀ t, O' t 1 = O t 1 := fun t => by simp [O', straightArc]
  have hmix : ∀ {f g : ℝ → V}, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      ContDiff ℝ 1 (uncurry fun u t : ℝ => (1 - u) • f t + u • g t) := fun hf hg =>
    ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
      (contDiff_fst.smul (hg.comp contDiff_snd))
  have key := crossPairing_eq_of_deformation (o := o) (e := fun _ => ε) (k := fun _ => m)
    (A := fun u t : ℝ => (1 - u) • U t + u • U' t) (B := fun u t : ℝ => (1 - u) • O t + u • O' t)
    contDiff_const (hmix h.contDiff.1 hs.contDiff.1) (hmix h.contDiff.2 hs.contDiff.2)
    (fun _ _ => hε) fun u hu => by
      have y₁ : ∀ t, ((1 - u) • U t + u • U' t) 1 = U t 1 := fun t => by simp [hU']; ring
      have y₂ : ∀ t, ((1 - u) • O t + u • O' t) 1 = O t 1 := fun t => by simp [hO']; ring
      refine ⟨⟨(hmix h.contDiff.1 hs.contDiff.1).comp (contDiff_const.prodMk contDiff_id),
        (hmix h.contDiff.2 hs.contDiff.2).comp (contDiff_const.prodMk contDiff_id)⟩,
        fun t => ?_, fun t => ?_, by simpa [y₁] using h.ends_under,
        by simpa [y₂] using h.ends_over, fun s t e => ?_⟩
      · have := mix_lt_mix hu (h.depth_under t).1 (hs.depth_under t).1
        have := mix_lt_mix hu (h.depth_under t).2 (hs.depth_under t).2
        simp; constructor <;> linarith
      · have := mix_lt_mix hu (h.depth_over t).1 (hs.depth_over t).1
        have := mix_lt_mix hu (h.depth_over t).2 (hs.depth_over t).2
        simp; constructor <;> linarith
      · rw [y₁, y₂] at e
        obtain ⟨a1, a2, a3⟩ := h.sides s t e
        obtain ⟨b1, b2, b3⟩ := hs.sides s t (by rw [hU', hO', e])
        rw [hU'] at b1 b2 b3
        simp only [y₁]
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · cases o <;> simpa using mix_lt_mix hu (a1 hm) (b1 hm)
        · cases o <;> simpa using mix_lt_mix hu (a2 hm) (b2 hm)
        · have := mix_lt_mix hu (a3 hm).2 (b3 hm).2
          simp [(a3 hm).1, (b3 hm).1]
          linarith
  simpa using key

/-- Pairs of one handedness have one pairing. -/
theorem crossPairing_eq (hε : 0 < ε) (hε' : 0 < ε') (h : IsCrossingPair o ε m U O)
    (h' : IsCrossingPair o ε' m' U' O') :
    crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) =
      crossPairing ε' (Finsupp.single U' 1) (Finsupp.single O' 1) := by
  rw [h.crossPairing_eq_straight hε, h'.crossPairing_eq_straight hε']
  have hU := (contDiff_piLp 2).1 h.contDiff.1 1
  have hO := (contDiff_piLp 2).1 h.contDiff.2 1
  have hU' := (contDiff_piLp 2).1 h'.contDiff.1 1
  have hO' := (contDiff_piLp 2).1 h'.contDiff.2 1
  let mix : ℝ → ℝ → ℝ → ℝ := fun u a b => (1 - u) * a + u * b
  have hc : ∀ {f g : ℝ → ℝ} (a k : ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g → ContDiff ℝ 1 a →
      ContDiff ℝ 1 k → ∀ σ : ℝ, ContDiff ℝ 1
        (uncurry fun u => straightArc σ (k u) (a u) fun t => mix u (f t) (g t)) :=
    fun a k hf hg ha hk σ => (contDiff_piLp 2).2 fun i => by
      fin_cases i <;> simp [straightArc, mix, uncurry_def] <;> fun_prop
  have key := crossPairing_eq_of_deformation (o := o) (e := fun u => mix u ε ε')
    (k := fun u => mix u m m')
    (A := fun u => straightArc (pairSlope o) (mix u m m') (-(1 + mix u ε ε') / 2)
      fun t => mix u (U t 1) (U' t 1))
    (B := fun u => straightArc (-pairSlope o) (mix u m m') ((1 - mix u ε ε') / 2)
      fun t => mix u (O t 1) (O' t 1))
    (by simp only [mix]; fun_prop)
    (hc _ _ hU hU' (by simp only [mix]; fun_prop) (by simp only [mix]; fun_prop) _)
    (hc _ _ hO hO' (by simp only [mix]; fun_prop) (by simp only [mix]; fun_prop) _)
    (fun u hu => by simpa [mix] using mix_lt_mix hu hε hε') fun u hu =>
      isCrossingPair_straight o (by simpa [mix] using mix_lt_mix hu hε hε')
      (by simpa [mix] using mix_lt_mix hu h.lt_one h'.lt_one) (by simp only [mix]; fun_prop)
      (by simp only [mix]; fun_prop) ⟨mix_lt_mix hu h.ends_under.1 h'.ends_under.1,
        mix_lt_mix hu h.ends_under.2 h'.ends_under.2⟩
      ⟨mix_lt_mix hu h.ends_over.1 h'.ends_over.1, mix_lt_mix hu h.ends_over.2 h'.ends_over.2⟩
  simpa [mix] using key

end IsCrossingPair

/-! ### Linear maps -/

lemma toEuclideanCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (p : V) (i : Fin 3) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M p i = ∑ j, M i j * p j := by
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

lemma pairing_mapChain_matrix {C D : Chain} (hC : IsSmooth C) (hD : IsSmooth D)
    (hC0 : boundary C = 0) (hD0 : boundary D = 0) (h : Disjoint (points C) (points D))
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : 0 < M.det) :
    pairing (mapChain (Matrix.toEuclideanCLM (𝕜 := ℝ) M) C)
      (mapChain (Matrix.toEuclideanCLM (𝕜 := ℝ) M) D) = pairing C D := by
  refine pairing_mapChain_embedding hC hD hC0 hD0 h
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).contDiff (fun p q e => ?_) ?_
  · refine WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM.ne')) ?_)
    funext i
    simpa [toEuclideanCLM_apply, Matrix.mulVec, dotProduct] using congrArg (· i) e
  · convert hM using 2
    ext i j
    simp [ContinuousLinearMap.fderiv, toEuclideanCLM_apply]

lemma comp_segment (f : V →L[ℝ] V) (p q : V) : f ∘ segment p q = segment (f p) (f q) := by
  funext t
  simp [segment]

lemma add_comp_segment (w p q : V) :
    (fun x => x + w) ∘ segment p q = segment (p + w) (q + w) := by
  funext t
  simp [segment]
  abel

lemma isSmooth_single_segment (p q : V) : IsSmooth (Finsupp.single (segment p q) 1) :=
  fun _ hη => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hη)]
    exact ⟨contDiff_segment p q, range_segment_subset p q⟩

/-- The reflection in the plane `x = 0`. -/
def sideMirror : V →L[ℝ] V := Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

@[simp] lemma sideMirror_apply (p : V) : sideMirror p = !₂[-p 0, p 1, p 2] := by
  ext i
  fin_cases i <;> simp [sideMirror, toEuclideanCLM_apply, Fin.sum_univ_three]

lemma pairing_mapChain_sideMirror {C D : Chain} (hC : IsSmooth C) (hD : IsSmooth D)
    (hC0 : boundary C = 0) (hD0 : boundary D = 0) (h : Disjoint (points C) (points D)) :
    pairing (mapChain sideMirror C) (mapChain sideMirror D) = -pairing C D := by
  set R := Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hM : ⇑sideMirror = Link.zReflection ∘ R := by
    funext p
    ext i
    fin_cases i <;> simp [R, Link.zReflection, toEuclideanCLM_apply, Fin.sum_univ_three]
  have hR : pairing (mapChain R C) (mapChain R D) = pairing C D :=
    pairing_mapChain_matrix hC hD hC0 hD0 h (by simp [Matrix.det_fin_three])
  rw [hM, ← mapChain_mapChain, ← mapChain_mapChain, ← hR]
  set C' := mapChain R C
  set D' := mapChain R D
  have hC' : IsSmooth C' := hC.mapChain (R.contDiff.of_le le_top)
  have hD' : IsSmooth D' := hD.mapChain (R.contDiff.of_le le_top)
  rw [eq_family C', eq_family D', mapChain_family, mapChain_family, pairing_family,
    pairing_family, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_def, comp_def, gaussLinkingIntegral_zReflection
    ((hC' _ i.2).1.differentiable one_ne_zero) ((hD' _ j.2).1.differentiable one_ne_zero)]
  ring

/-- The mirror image changes the sign of the pairing of two straight arcs at a crossing. -/
lemma crossPairing_sideMirror {p q p' q' : V} (hε : 0 < ε)
    (h : IsCrossingPair o ε m (segment p q) (segment p' q')) :
    crossPairing ε (Finsupp.single (sideMirror ∘ segment p q) 1)
        (Finsupp.single (sideMirror ∘ segment p' q') 1) =
      -crossPairing ε (Finsupp.single (segment p q) 1) (Finsupp.single (segment p' q') 1) := by
  have hclose : ∀ (c : ℝ) (γ : ℝ → V), mapChain sideMirror (closeAt c (Finsupp.single γ 1)) =
      closeAt c (Finsupp.single (sideMirror ∘ γ) 1) := fun c γ => by
    rw [closeAt_single, closeAt_single, mapChain_family]
    congr 1
    funext i
    fin_cases i <;> simp [closedArc, comp_segment]
  have hl : lift ε ∘ ⇑sideMirror ∘ segment p q = ⇑sideMirror ∘ lift ε ∘ segment p q := by
    funext t
    ext i
    fin_cases i <;> simp [lift]
  have hd : Disjoint (points (closeAt 1 (Finsupp.single (lift ε ∘ segment p q) 1)))
      (points (closeAt (-1) (Finsupp.single (segment p' q') 1))) := by
    rw [closeAt_single, closeAt_single]
    refine Disjoint.mono (points_family_subset _ _) (points_family_subset _ _) ?_
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hx'
    exact h.closedArc_ne hε i j s t e.symm
  have hs := (isSmooth_single_segment p q).mapChain (contDiff_lift ε)
  rw [mapChain_single] at hs
  simp only [crossPairing_apply, mapChain_single, hl, ← hclose]
  exact pairing_mapChain_sideMirror (hs.closeAt 1) ((isSmooth_single_segment p' q').closeAt _)
    (boundary_closeAt _ _) (boundary_closeAt _ _) hd

/-! ### Two linked squares -/

open GridPolygon (quadCorner coord_mem_of_segment)

/-- The corners of the upright square. -/
private def uprightCorner : ℤ → V :=
  quadCorner !₂[0, 0, -1] !₂[0, 0, 1] !₂[2, 0, 1] !₂[2, 0, -1]

/-- The corners of the flat square. -/
private def flatCorner : ℤ → V :=
  quadCorner !₂[-1, -1, 0] !₂[-1, 1, 0] !₂[1, 1, 0] !₂[1, -1, 0]

/-- The translation that lifts the image of the upright square by a quarter. -/
private def shiftVector : V := !₂[0, -1 / 4, 1 / 2]

/-- The sides `p j` to `p (j + 1)`, one after the other. -/
private def sideLoop (p : ℤ → V) : ℝ → V := concat 4 fun j => segment (p j) (p (j + 1))

private lemma sideLoop_mem (p : ℤ → V) (t : ℝ) :
    sideLoop p t ∈ _root_.segment ℝ (p ⌊(4 : ℝ) * t⌋) (p (⌊(4 : ℝ) * t⌋ + 1)) := by
  rw [segment_eq_image']
  exact ⟨_, flat_mem_Icc _, rfl⟩

private lemma sideLoop_add (p : ℤ → V) (w : V) (t : ℝ) :
    sideLoop (fun j => p j + w) t = sideLoop p t + w := by
  simp [sideLoop, concat, segment]
  abel

private lemma squares_ne {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k n : ℤ) {x y : V}
    (hx : x ∈ _root_.segment ℝ (flatCorner k) (flatCorner (k + 1)))
    (hy : y ∈ _root_.segment ℝ (uprightCorner n) (uprightCorner (n + 1))) :
    y + u • shiftVector ≠ x := fun e => by
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  have e2 := congrArg (· 2) e
  simp [shiftVector] at e0 e1 e2
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have a0 := coord_mem_of_segment hx 0
  have a1 := coord_mem_of_segment hx 1
  have a2 := coord_mem_of_segment hx 2
  have b0 := coord_mem_of_segment hy 0
  have b1 := coord_mem_of_segment hy 1
  have b2 := coord_mem_of_segment hy 2
  obtain ⟨u0, u1⟩ := hu
  rcases hk with hk | hk | hk | hk <;> rcases hn with hn | hn | hn | hn <;>
    simp [flatCorner, uprightCorner, quadCorner, hk, hn, Int.add_emod k 1 4, Int.add_emod n 1 4]
      at a0 a1 a2 b0 b1 b2 <;>
    linarith

private lemma shifted_side_ne (j k : ℤ) (s t : ℝ) :
    segment (uprightCorner j + shiftVector) (uprightCorner (j + 1) + shiftVector) s ≠
      segment (flatCorner k) (flatCorner (k + 1)) t := fun e => by
  refine squares_ne (u := 1) (by simp) k j (x := segment (flatCorner k) (flatCorner (k + 1)) t)
    (y := segment (uprightCorner j) (uprightCorner (j + 1)) s) ?_ ?_ ?_
  · rw [segment_eq_image']; exact ⟨_, flat_mem_Icc t, rfl⟩
  · rw [segment_eq_image']; exact ⟨_, flat_mem_Icc s, rfl⟩
  · rw [← e, one_smul]
    exact congrFun (add_comp_segment shiftVector _ _) s

private lemma gauss_sideLoop :
    gaussLinkingIntegral (sideLoop fun j => uprightCorner j + shiftVector)
      (sideLoop flatCorner) = -1 := by
  have hmix : ∀ (p : ℤ → V) (u t : ℝ), u ∈ Icc (0 : ℝ) 1 →
      (1 - u) • GridPolygon.polygon 4 p t + u • sideLoop p t ∈
        _root_.segment ℝ (p ⌊(4 : ℝ) * t⌋) (p (⌊(4 : ℝ) * t⌋ + 1)) := fun p u t hu =>
    convex_segment _ _ (by simpa using GridPolygon.polygon_mem 4 p t) (sideLoop_mem p t)
      (by linarith [hu.2]) hu.1 (by ring)
  have hup : ∀ t, GridPolygon.uprightSquare t ∈ _root_.segment ℝ (uprightCorner ⌊(4 : ℝ) * t⌋)
      (uprightCorner (⌊(4 : ℝ) * t⌋ + 1)) := fun t => by
    simpa [GridPolygon.uprightSquare, GridPolygon.quad, uprightCorner] using
      GridPolygon.polygon_mem 4 uprightCorner t
  have hcd : ∀ p : ℤ → V, ContDiff ℝ 1 (sideLoop p) := fun p =>
    contDiff_concat (fun j => contDiff_segment _ _) fun j => by simp
  have hper : ∀ w : V, Periodic (sideLoop fun j => uprightCorner j + w) 1 := fun w =>
    periodic_concat fun j => by
      simp only [Nat.cast_ofNat, add_right_comm j 4 1,
        show ∀ i, uprightCorner (i + 4) = uprightCorner i from
          GridPolygon.periodic_quadCorner _ _ _ _]
  have hperF : Periodic (sideLoop flatCorner) 1 :=
    periodic_concat fun j => by
      simp only [Nat.cast_ofNat, add_right_comm j 4 1,
        show ∀ i, flatCorner (i + 4) = flatCorner i from GridPolygon.periodic_quadCorner _ _ _ _]
  have hsq := GridPolygon.areDisjointLoops_squares
  have hA : AreDisjointLoops GridPolygon.uprightSquare (sideLoop flatCorner) :=
    ⟨hsq.contDiff_left, hcd _, hsq.periodic_left, hperF, fun s t e =>
      squares_ne (u := 0) (by simp) _ _ (sideLoop_mem flatCorner t) (hup s) (by simpa using e)⟩
  have hB : AreDisjointLoops (sideLoop fun j => uprightCorner j + shiftVector)
      (sideLoop flatCorner) :=
    ⟨hcd _, hcd _, hper _, hperF, fun s t e => by
      rw [sideLoop_add] at e
      exact squares_ne (u := 1) (by simp) _ _ (sideLoop_mem flatCorner t)
        (sideLoop_mem uprightCorner s) (by simpa using e)⟩
  have h1 : linkingNumber hsq = linkingNumber hA :=
    GridPolygon.linkingNumber_eq_of_segments hsq hA fun u hu t s e =>
      squares_ne (u := 0) (by simp) _ _ (hmix flatCorner u t hu) (hup s) (by
        rw [zero_smul, add_zero]; exact e)
  have h2 : linkingNumber hA.symm = linkingNumber hB.symm :=
    GridPolygon.linkingNumber_eq_of_segments hA.symm hB.symm fun u hu t s e =>
      squares_ne hu _ _ (sideLoop_mem flatCorner s) (hmix uprightCorner u t hu) (by
        rw [sideLoop_add, smul_add] at e
        rw [e]
        change _ = (1 - u) • GridPolygon.polygon 4 uprightCorner t + _
        abel)
  rw [linkingNumber_comm hA, linkingNumber_comm hB, ← h1, GridPolygon.linkingNumber_squares] at h2
  rw [← linkingNumber_cast hB, ← h2]
  norm_num

private lemma pairing_sides :
    pairing (family (fun _ : Fin 4 => 1) fun i => segment
        (uprightCorner (i : ℕ) + shiftVector) (uprightCorner ((i : ℕ) + 1) + shiftVector))
      (family (fun _ : Fin 4 => 1) fun i => segment (flatCorner (i : ℕ))
        (flatCorner ((i : ℕ) + 1))) = -1 := by
  set p := fun j => segment (uprightCorner j + shiftVector) (uprightCorner (j + 1) + shiftVector)
  set q := fun j => segment (flatCorner j) (flatCorner (j + 1))
  have hne : ∀ j k s t, p j s ≠ q k t := shifted_side_ne
  have hp : ∀ j, ContDiff ℝ 1 (p j) := fun j => contDiff_segment _ _
  have hq : ∀ j, ContDiff ℝ 1 (q j) := fun j => contDiff_segment _ _
  have hF : ContDiff ℝ 1 (concat 4 q) := contDiff_concat hq fun j => by simp [q]
  have hne' : ∀ j s t, p j s ≠ concat 4 q t := fun j s t => hne j _ _ _
  have key : gaussLinkingIntegral (concat 4 p) (concat 4 q) =
      ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, gaussLinkingIntegral (p (j : ℤ)) (q (k : ℤ)) := by
    rw [gauss_concat four_pos hp (fun j => by simp [p]) hF hne']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← gauss_comm (hp _) hF (hne' _), gauss_concat four_pos hq (fun j => by simp [q]) (hp _)
      fun k s t => (hne _ k t s).symm]
    exact Finset.sum_congr rfl fun k _ => gauss_comm (hp _) (hq _) (hne _ _)
  rw [← gauss_sideLoop]
  refine Eq.trans ?_ key.symm
  simp [pairing_family, Fin.sum_univ_four, Finset.sum_range_succ, p, q]

/-- The map taking the shifted squares to arcs one above the other. -/
private def shear : V →L[ℝ] V :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 1, 1 / 2; -1, -1, -1 / 2; 0, 0, 1 / 2]

private lemma shear_apply (p : V) :
    shear p = !₂[-p 0 + p 1 + p 2 / 2, -p 0 - p 1 - p 2 / 2, p 2 / 2] := by
  ext i
  fin_cases i <;> simp [shear, toEuclideanCLM_apply, Fin.sum_univ_three] <;> ring

private lemma segment_apply (a b : V) (t : ℝ) (k : Fin 3) :
    segment a b t k = a k + flat t * (b k - a k) := by
  simp [segment]

/-- The straight pair cut out of the squares. -/
private lemma isCrossingPair_squares :
    IsCrossingPair false (1 / 4) (-1 / 2)
      (segment (shear (uprightCorner 3)) (shear (uprightCorner 4)))
      (segment (shear (flatCorner 2)) (shear (flatCorner 3))) where
  contDiff := ⟨contDiff_segment _ _, contDiff_segment _ _⟩
  depth_under t := by
    simp [segment_apply, shear_apply, uprightCorner, quadCorner]
    norm_num
  depth_over t := by
    simp [segment_apply, shear_apply, flatCorner, quadCorner]
    norm_num
  ends_under := by
    simp [shear_apply, uprightCorner, quadCorner]
    norm_num
  ends_over := by
    simp [shear_apply, flatCorner, quadCorner]
    norm_num
  sides s t e := by
    simp [segment_apply, shear_apply, uprightCorner, flatCorner, quadCorner] at e ⊢
    refine ⟨fun hm => by linarith, fun hm => by linarith, fun hm => ?_⟩
    exact ⟨by linarith, by norm_num⟩

private lemma crossPairing_squares :
    crossPairing (1 / 4) (Finsupp.single (segment (shear (uprightCorner 3))
        (shear (uprightCorner 4))) 1)
      (Finsupp.single (segment (shear (flatCorner 2)) (shear (flatCorner 3))) 1) = -1 := by
  set S := family (fun _ : Fin 4 => (1 : ℤ)) fun i =>
    segment (uprightCorner (i : ℕ)) (uprightCorner ((i : ℕ) + 1))
  set F := family (fun _ : Fin 4 => (1 : ℤ)) fun i =>
    segment (flatCorner (i : ℕ)) (flatCorner ((i : ℕ) + 1))
  have hS0 : boundary S = 0 := by
    simp [S, boundary_family, Fin.sum_univ_four, uprightCorner, quadCorner]
    abel
  have hF0 : boundary F = 0 := by
    simp [F, boundary_family, Fin.sum_univ_four, flatCorner, quadCorner]
    abel
  have hzero : ∀ i j : Fin 4, ¬(i = 3 ∧ j = 2) → crossPairing (1 / 4)
      (Finsupp.single
        (segment (shear (uprightCorner (i : ℕ))) (shear (uprightCorner ((i : ℕ) + 1)))) 1)
      (Finsupp.single (segment (shear (flatCorner (j : ℕ))) (shear (flatCorner ((j : ℕ) + 1)))) 1) =
        0 := fun i j hij => by
    refine crossPairing_eq_zero_of_above (isSmooth_single_segment _ _) (isSmooth_single_segment _ _)
      ?_ ?_ ?_
    all_goals intro x hx
    all_goals obtain ⟨γ, hγ, s, rfl⟩ := mem_points.1 hx
    all_goals rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hγ)]
    · obtain ⟨s0, s1⟩ := flat_mem_Icc s
      fin_cases i <;> simp [segment_apply, shear_apply, uprightCorner, quadCorner] <;>
        constructor <;> linarith
    · fin_cases j <;> simp [segment_apply, shear_apply, flatCorner, quadCorner]
    · intro y hy e0 e1
      obtain ⟨δ, hδ, t, rfl⟩ := mem_points.1 hy
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hδ)] at e0 e1 ⊢
      obtain ⟨s0, s1⟩ := flat_mem_Icc s
      obtain ⟨t0, t1⟩ := flat_mem_Icc t
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hij
        | (simp [segment_apply, shear_apply, uprightCorner, flatCorner, quadCorner] at e0 e1 ⊢
           linarith)
  have h1 : crossPairing (1 / 4) (mapChain shear S) (mapChain shear F) =
      crossPairing (1 / 4) (Finsupp.single (segment (shear (uprightCorner 3))
          (shear (uprightCorner 4))) 1)
        (Finsupp.single (segment (shear (flatCorner 2)) (shear (flatCorner 3))) 1) := by
    have hS : mapChain shear S = ∑ i : Fin 4, Finsupp.single
        (segment (shear (uprightCorner (i : ℕ))) (shear (uprightCorner ((i : ℕ) + 1)))) 1 := by
      simp only [S, mapChain_family, comp_segment]; rfl
    have hF : mapChain shear F = ∑ i : Fin 4, Finsupp.single
        (segment (shear (flatCorner (i : ℕ))) (shear (flatCorner ((i : ℕ) + 1)))) 1 := by
      simp only [F, mapChain_family, comp_segment]; rfl
    rw [hS, hF]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single (3 : Fin 4), Finset.sum_eq_single (2 : Fin 4)]
    · norm_num
    · exact fun j _ hj => hzero 3 j fun h => hj h.2
    · simp
    · exact fun i _ hi => Finset.sum_eq_zero fun j _ => hzero i j fun h => hi h.1
    · simp
  rw [← h1, crossPairing_apply, mapChain_mapChain, closeAt_of_boundary_eq_zero (by
    rw [boundary_mapChain, hS0, Finsupp.mapDomain_zero]), closeAt_of_boundary_eq_zero (by
    rw [boundary_mapChain, hF0, Finsupp.mapDomain_zero])]
  have hT : lift (1 / 4) ∘ shear = shear ∘ fun x : V => x + shiftVector := by
    funext x
    ext k
    fin_cases k <;> simp [lift, shear_apply, shiftVector] <;> ring
  rw [hT, ← mapChain_mapChain]
  have hS' : mapChain (fun x : V => x + shiftVector) S = family (fun _ : Fin 4 => 1) fun i =>
      segment (uprightCorner (i : ℕ) + shiftVector)
        (uprightCorner ((i : ℕ) + 1) + shiftVector) := by
    simp [S, mapChain_family, add_comp_segment]
  rw [hS', shear, pairing_mapChain_matrix
    (isSmooth_family fun i => ⟨contDiff_segment _ _, range_segment_subset _ _⟩)
    (isSmooth_family fun i => ⟨contDiff_segment _ _, range_segment_subset _ _⟩)]
  · exact pairing_sides
  · simp [boundary_family, Fin.sum_univ_four, uprightCorner, quadCorner]
    abel
  · exact hF0
  · refine Disjoint.mono (points_family_subset _ _) (points_family_subset _ _) ?_
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, e⟩ := mem_iUnion.1 hx'
    exact shifted_side_ne _ _ s t e.symm
  · simp [Matrix.det_fin_three]

/-- All crossings of one handedness have one pairing: the sign of the crossing. -/
theorem crossPairing_eq_sign {o : Bool} {ε m : ℝ} {U O : ℝ → V} (hε : 0 < ε)
    (h : IsCrossingPair o ε m U O) :
    crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) = bif o then 1 else -1 := by
  have hb := isCrossingPair_squares
  have hmir : IsCrossingPair true (1 / 4) (-1 / 2)
      (sideMirror ∘ segment (shear (uprightCorner 3)) (shear (uprightCorner 4)))
      (sideMirror ∘ segment (shear (flatCorner 2)) (shear (flatCorner 3))) := by
    refine ⟨⟨sideMirror.contDiff.comp hb.contDiff.1, sideMirror.contDiff.comp hb.contDiff.2⟩,
      ?_, ?_, ?_, ?_, fun s t e => ?_⟩
    · simpa using hb.depth_under
    · simpa using hb.depth_over
    · simpa using hb.ends_under
    · simpa using hb.ends_over
    · simpa using hb.sides s t (by simpa using e)
  cases o
  · rw [h.crossPairing_eq hε (by norm_num) hb, crossPairing_squares]; rfl
  · rw [h.crossPairing_eq hε (by norm_num) hmir, crossPairing_sideMirror (by norm_num) hb,
      crossPairing_squares]
    simp

end Canon.ChainLinking
