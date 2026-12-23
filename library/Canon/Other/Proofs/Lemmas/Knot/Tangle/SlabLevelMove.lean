import Canon.Other.Proofs.Lemmas.Analysis.HorizontalMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabLevelMap
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabMap

/-!
# Moves along the levels of the slab

A smooth family of diffeomorphisms of space from the identity that keeps the levels, the line of
sight and the order of the first coordinate carries slab bands with the line of sight at their
ends to homotopic bands. Such a move brings graphs over the level near one of them onto the
vertical lines at the standard places.

## Main definitions

* `Canon.IsLevelMove`, `Canon.levelConj`

## Main results

* `Canon.IsSlabBand.exists_moved`, `Canon.exists_levelMove`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function
open Real (smoothTransition)

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A family of maps of space from the identity that keep the levels, the line of sight and the
order of the first coordinate on each level, injective with their differentials. -/
structure IsLevelMove (M : ℝ → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × E => M p.1 p.2
  apply_zero : ∀ x, M 0 x = x
  apply_two : ∀ s x, M s x 2 = x 2
  injective : ∀ s, Injective (M s)
  injective_fderiv : ∀ s x, Injective (fderiv ℝ (M s) x)
  lt_of_lt : ∀ s x y, x 2 = y 2 → x 0 < y 0 → M s x 0 < M s y 0
  fderiv_sight : ∀ s x, fderiv ℝ (M s) x sightVector = sightVector

lemma IsLevelMove.contDiff_one {M : ℝ → E → E} (hM : IsLevelMove M) (s : ℝ) :
    ContDiff ℝ ∞ (M s) :=
  hM.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- A move carries a band with the line of sight at its ends to a homotopic band. -/
theorem IsSlabBand.exists_moved (h : IsSlabBand e γ W)
    (hsight : ∀ i (b : Fin 2), W (.inl i) ((b : ℕ) : ℝ) = sightVector) {M : ℝ → E → E}
    (hM : IsLevelMove M) :
    ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
      (∀ i (b : Fin 2), W' (.inl i) ((b : ℕ) : ℝ) = sightVector) ∧
      slabFramedPoints γ' W' = pushFramedPoint (M 1) '' slabFramedPoints γ W := by
  have hd : ∀ s, Differentiable ℝ (M s) := fun s => (hM.contDiff_one s).differentiable (by simp)
  have hband : ∀ u, IsSlabBand e (fun c t => M u (γ c t))
      fun c t => fderiv ℝ (M u) (γ c t) (W c t) := fun u => by
    refine h.map (Φ := fun _ => M u) (fun c t _ => (hM.contDiff_one u).contDiffAt)
      (fun _ x => hM.apply_two u x) (fun c t _ => hM.injective_fderiv u _)
      (fun c d s _ t _ he => hM.injective u he) ⟨fun p => rfl, fun j k hjk => ?_, fun j k hjk => ?_⟩
      fun i b => ?_
    · refine hM.lt_of_lt u _ _ ?_ (h.bottom_strictMono hjk)
      simp [h.end_height, tangleBoundaryPoint]
    · refine hM.lt_of_lt u _ _ ?_ (h.top_strictMono hjk)
      simp [h.end_height, tangleBoundaryPoint]
    · rw [hsight, hM.fderiv_sight]
      simp [sightVector]
  have hF : IsSlabFamily e (fun c p => γ c p.2) fun c p => W c p.2 :=
    ⟨fun c => (h.smooth c).comp contDiff_snd.contDiffOn fun _ hp => hp.2,
      fun c => (h.smooth_field c).comp contDiff_snd.contDiffOn fun _ hp => hp.2, fun _ => h⟩
  refine ⟨_, _, hband 1, ⟨_, _, hF.map (Φ := fun _ q => M q.1 q.2)
    (fun c p _ => hM.contDiff.contDiffAt) hband, fun c t _ => ⟨⟨hM.apply_zero _, ?_⟩, rfl, rfl⟩⟩,
    fun i b => by rw [hsight, hM.fderiv_sight], ?_⟩
  · show fderiv ℝ (fun x => M 0 x) (γ c t) (W c t) = W c t
    rw [show (fun x => M 0 x) = id from funext hM.apply_zero, fderiv_id]
    rfl
  · ext x
    simp only [slabFramedPoints, mem_iUnion, mem_image, pushFramedPoint]
    exact ⟨fun ⟨d, t, ht, he⟩ => ⟨_, ⟨d, t, ht, rfl⟩, he⟩,
      fun ⟨_, ⟨d, t, ht, rfl⟩, he⟩ => ⟨d, t, ht, he⟩⟩

/-- A family of maps of space seen after a stretch of the levels. -/
def levelConj (p q : ℝ) (M : ℝ → E → E) (s : ℝ) (x : E) : E :=
  !₂[M s !₂[x 0, x 1, (x 2 - q) / p] 0, M s !₂[x 0, x 1, (x 2 - q) / p] 1, x 2]

/-- A move seen after a stretch of the levels is a move, and acts on framed points as it did. -/
theorem IsLevelMove.conj {M : ℝ → E → E} (hM : IsLevelMove M) {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    IsLevelMove (levelConj p q M) ∧ ∀ s x,
      pushFramedPoint (levelConj p q M s) (levelPoint (fun z => p * z + q) x) =
        levelPoint (fun z => p * z + q) (pushFramedPoint (M s) x) := by
  let L : E →L[ℝ] E := (EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0] +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 1, 0] +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), 0, p]
  let L' : E →L[ℝ] E := (EuclideanSpace.proj (0 : Fin 3)).smulRight !₂[(1 : ℝ), 0, 0] +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight !₂[(0 : ℝ), 1, 0] +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight !₂[(0 : ℝ), 0, p⁻¹]
  have hL : ∀ v, L v = !₂[v 0, v 1, p * v 2] := fun v => by
    ext i; fin_cases i <;> simp [L, mul_comm]
  have hL' : ∀ v, L' v = !₂[v 0, v 1, p⁻¹ * v 2] := fun v => by
    ext i; fin_cases i <;> simp [L', mul_comm]
  have hLL : ∀ v, L' (L v) = v := fun v => by
    rw [hL, hL']; ext i; fin_cases i <;> simp [hp]
  have hLinj : Injective L := LeftInverse.injective hLL
  have hL'inj : Injective L' := fun v w h => by
    have h2 := congrArg L h
    rw [hL', hL', hL, hL] at h2
    ext i
    have := congrArg (fun z : E => z i) h2
    fin_cases i <;> simpa [hp] using this
  set T : E → E := fun x => L' x + !₂[0, 0, -q / p]
  have hT : ∀ x, T x = !₂[x 0, x 1, (x 2 - q) / p] := fun x => by
    ext i; fin_cases i <;> simp [T, hL']
    field_simp
    ring
  have heq : ∀ s, levelConj p q M s = fun x => L (M s (T x)) + !₂[0, 0, q] := fun s => by
    funext x
    ext i
    fin_cases i <;> simp [levelConj, hL, hT, hM.apply_two]
    field_simp
    ring
  have hdT : ∀ x, HasFDerivAt T L' x := fun x => L'.hasFDerivAt.add_const _
  have hd : ∀ s x, fderiv ℝ (levelConj p q M s) x = L.comp ((fderiv ℝ (M s) (T x)).comp L') :=
    fun s x => by
      rw [heq]
      exact ((L.hasFDerivAt.comp x (((hM.contDiff_one s).differentiable
        (by simp) _).hasFDerivAt.comp x (hdT x))).add_const _).fderiv
  have hsmooth : ContDiff ℝ ∞ fun r : ℝ × E => L (M r.1 (T r.2)) + !₂[0, 0, q] :=
    (L.contDiff.comp (hM.contDiff.comp (contDiff_fst.prodMk
      ((L'.contDiff.add contDiff_const).comp contDiff_snd)))).add contDiff_const
  refine ⟨⟨?_, fun x => ?_, fun s x => by simp [levelConj], fun s x y he => ?_, fun s x => ?_,
    fun s x y h2 h0 => ?_, fun s x => ?_⟩, fun s x => ?_⟩
  · simp only [heq]
    exact hsmooth
  · ext i
    rw [heq]
    fin_cases i <;> simp [hM.apply_zero, hL, hT]
    field_simp
    ring
  · rw [heq] at he
    exact hL'inj (add_right_cancel (hM.injective s (hLinj (add_right_cancel he))))
  · rw [hd]
    exact hLinj.comp ((hM.injective_fderiv s _).comp hL'inj)
  · simp only [levelConj, Matrix.cons_val_zero, PiLp.toLp_apply]
    exact hM.lt_of_lt s _ _ (by simp [h2]) (by simpa using h0)
  · rw [hd]
    have e1 : L' sightVector = sightVector := by
      rw [hL']; ext i; fin_cases i <;> simp [sightVector]
    simp only [ContinuousLinearMap.coe_comp, comp_apply, e1, hM.fderiv_sight]
    rw [hL]; ext i; fin_cases i <;> simp [sightVector]
  · have e1 : T !₂[x.1 0, x.1 1, p * x.1 2 + q] = x.1 := by
      rw [hT]; ext i; fin_cases i <;> simp [hp]
    have hdf : ∀ z, deriv (fun z : ℝ => p * z + q) z = p := fun z => by simp
    have e2 : L' !₂[x.2 0, x.2 1, p * x.2 2] = x.2 := by
      rw [← hL, hLL]
    refine Prod.ext ?_ ?_
    · simp only [pushFramedPoint, levelPoint, heq, e1]
      ext i; fin_cases i <;> simp [hL, hM.apply_two]
    · simp only [pushFramedPoint, levelPoint, hdf, hd, ContinuousLinearMap.coe_comp, comp_apply,
        e1, e2, hL]

/-- **Graphs onto vertical lines.** Graphs over the level in the order of their first coordinates
are moved near a level onto the vertical lines at the standard places. -/
theorem exists_levelMove {k : ℕ} {c : ℝ} {q : Fin k → ℝ → E} (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hm : StrictMono fun j => q j c 0) {w : ℝ} (hw : 0 < w) :
    ∃ M : ℝ → E → E, IsLevelMove M ∧ (∀ s x, w ≤ |x 2 - c| → M s x = x) ∧
      ∀ᶠ z in 𝓝 c, ∀ j : Fin k,
        M 1 !₂[q j z 0, q j z 1, z] = !₂[((j : ℕ) : ℝ) + 1, 0, z] := by
  classical
  have hsh : ContDiff ℝ ∞ fun y : ℝ => y + c := contDiff_id.add contDiff_const
  obtain ⟨φ, C, hφ, -, hC, hφout, hφ0, hφbij, hφd, hφ1, -⟩ := exists_horizontal_move isClosed_univ
    (mem_univ (0 : ℝ)) isOpen_univ (mem_univ (0 : ℝ)) (W := univ)
    (g := fun j y => q j (y + c) 0) (g' := fun (j : Fin k) _ => ((j : ℕ) : ℝ) + 1)
    (fun j => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
      ((hq j).comp hsh)).contDiffOn)
    (fun j => contDiffOn_const) (by simpa using hm)
    (fun i j hij => by simpa using hij) (half_pos hw)
  rw [univ_prod_univ, univ_prod_univ, contDiffOn_univ] at hφ
  nth_rw 1 [nhdsWithin_univ] at hφ1
  simp only [univ_prod_univ, mem_univ, true_implies, fderivWithin_univ] at hφd hφout
  -- the shift along the line of sight
  let θ : ContDiffBump (0 : ℝ) := ⟨w / 4, w / 2, by linarith, by linarith⟩
  let b : ∀ j : Fin k, ContDiffBump (((j : ℕ) : ℝ) + 1) := fun _ =>
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set H : ℝ → ℝ → ℝ → ℝ := fun s u y =>
    smoothTransition s * θ y * ∑ j, b j u * -q j (y + c) 1
  have hH : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => H r.1 r.2.1 r.2.2 := by
    refine ((smoothTransition.contDiff.comp contDiff_fst).mul
      (θ.contDiff.comp (contDiff_snd.comp contDiff_snd))).mul (ContDiff.sum fun j _ =>
      ((b j).contDiff.comp (contDiff_fst.comp contDiff_snd)).mul ?_)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp
      ((hq j).comp (hsh.comp (contDiff_snd.comp contDiff_snd)))).neg
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun r : ℝ × E => r.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  set u : ℝ → E → ℝ := fun s x => φ s (x 0, x 2 - c)
  set M : ℝ → E → E := fun s x => !₂[u s x, x 1 + H s (u s x) (x 2 - c), x 2]
  have hu : ContDiff ℝ ∞ fun r : ℝ × E => u r.1 r.2 :=
    hφ.comp (contDiff_fst.prodMk ((hp 0).prodMk ((hp 2).sub contDiff_const)))
  have hMs : ContDiff ℝ ∞ fun r : ℝ × E => M r.1 r.2 := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    exacts [hu, (hp 1).add (hH.comp (contDiff_fst.prodMk (hu.prodMk ((hp 2).sub contDiff_const)))),
      hp 2]
  have hmono : ∀ s y, StrictMono fun x => φ s (x, y) := fun s y =>
    strictMono_of_deriv_pos fun x => by
      have h1 : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      have h2 := ((hφ.comp (contDiff_prodMk_right s)).differentiable (by simp) (x, y)).hasFDerivAt
      rw [show deriv (fun x => φ s (x, y)) x = _ from (h2.comp_hasDerivAt x h1).deriv]
      exact hφd s (x, y)
  refine ⟨M, ⟨hMs, fun x => ?_, fun s x => by simp [M], fun s x y he => ?_, fun s x v v' he => ?_,
    fun s x y h2 h0 => ?_, fun s x => ?_⟩, fun s x hx => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [M, u, H, hφ0, smoothTransition.zero]
  · have e0 := congrArg (fun z : E => z 0) he
    have e1 := congrArg (fun z : E => z 1) he
    have e2 := congrArg (fun z : E => z 2) he
    simp [M] at e0 e1 e2
    have hx0 : x 0 = y 0 := (hmono s (x 2 - c)).injective (by simpa [u, e2] using e0)
    rw [e0, e2, add_left_inj] at e1
    ext i
    fin_cases i <;> assumption
  · -- the differential is triangular
    have hline : ∀ w' : E, HasDerivAt (fun r : ℝ => x + r • w') w' 0 := fun w' => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w').const_add x
    have hcoord : ∀ (f : E → ℝ), DifferentiableAt ℝ f x → ∀ w', fderiv ℝ f x w' =
        deriv (fun r : ℝ => f (x + r • w')) 0 := fun f hf w' =>
      ((hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline w') (by simp)).deriv).symm
    have hMd : DifferentiableAt ℝ (M s) x :=
      (hMs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have hud : DifferentiableAt ℝ (u s) x :=
      (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have hc : ∀ i w', fderiv ℝ (M s) x w' i = fderiv ℝ (fun z => M s z i) x w' := fun i w' =>
      congrArg (fun L => L w') (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        hMd.hasFDerivAt).fderiv).symm
    have hpr : ∀ i w', fderiv ℝ (fun z : E => z i) x w' = w' i := fun i w' =>
      congrArg (fun L => L w') (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv
    have hv : fderiv ℝ (M s) x (v - v') = 0 := by rw [map_sub, he, sub_self]
    set d := v - v' with hd
    have e2 : d 2 = 0 := by
      rw [← hpr 2 d, show (fun z : E => z 2) = fun z => M s z 2 from funext fun z => by simp [M],
        ← hc, hv]
      rfl
    have hu0 : fderiv ℝ (u s) x d = 0 := by
      rw [show u s = fun z => M s z 0 from funext fun z => by simp [M], ← hc, hv]
      rfl
    have e0 : d 0 = 0 := by
      have h1 : HasDerivAt (fun r : ℝ => ((x + r • d) 0, (x + r • d) 2 - c)) (d 0, (0 : ℝ)) 0 := by
        simpa [e2] using (((hasDerivAt_id (0 : ℝ)).mul_const (d 0)).const_add (x 0)).prodMk
          (hasDerivAt_const (0 : ℝ) (x 2 - c))
      have h2 := ((hφ.comp (contDiff_prodMk_right s)).differentiable (by simp)
        (x 0, x 2 - c)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
      rw [hcoord _ hud] at hu0
      rw [show deriv (fun r : ℝ => u s (x + r • d)) 0 = _ from h2.deriv,
        show ((d 0, (0 : ℝ)) : ℝ × ℝ) = d 0 • ((1 : ℝ), (0 : ℝ)) by simp, map_smul] at hu0
      exact (smul_eq_zero.1 hu0).resolve_right (hφd s _).ne'
    have e1 : d 1 = 0 := by
      have h := hc 1 d
      rw [hv] at h
      have hg : (fun z : E => M s z 1) = fun z => z 1 + H s (u s z) (z 2 - c) :=
        funext fun z => by simp [M]
      have hHd : DifferentiableAt ℝ (fun r : ℝ × ℝ => H s r.1 r.2) (u s x, x 2 - c) :=
        (hH.comp (contDiff_prodMk_right s)).differentiable (by simp) _
      have hz : HasFDerivAt (fun z : E => z 2 - c) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.sub_const c
      have h2 := hHd.hasFDerivAt.comp x (hud.hasFDerivAt.prodMk hz)
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).fun_add h2
      rw [hg, show fderiv ℝ (fun z : E => z 1 + H s (u s z) (z 2 - c)) x = _ from h3.fderiv] at h
      simpa [hu0, e2, Prod.mk_zero_zero, map_zero] using h.symm
    have : d = 0 := by ext i; fin_cases i <;> assumption
    exact sub_eq_zero.1 this
  · simpa [M, u, h2] using hmono s (y 2 - c) h0
  · -- the line of sight moves with the second coordinate alone
    have h1 : HasDerivAt (fun r : ℝ => M s (x + r • sightVector)) sightVector 0 := by
      have e : (fun r : ℝ => M s (x + r • sightVector)) = fun r => M s x + r • sightVector :=
        funext fun r => by
          ext i
          fin_cases i <;> simp [M, u, sightVector]
          ring
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const sightVector).const_add (M s x)
    have hMd : DifferentiableAt ℝ (M s) x :=
      (hMs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have h2 := hMd.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).smul_const sightVector).const_add x) (by simp)
    simpa using h2.unique h1
  · have hy : x 2 - c ∉ Metric.closedBall (0 : ℝ) (w / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith
    have hφx : φ s (x 0, x 2 - c) = x 0 := hφout s (x 0, x 2 - c) fun h => hy (hC h).2.2
    have hθ : θ (x 2 - c) = 0 := θ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; show w / 2 ≤ _; linarith)
    ext i
    fin_cases i <;> simp [M, u, H, hφx, hθ]
  · have h0 : Tendsto (fun z => z - c) (𝓝 c) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' _ _ (sub_self c)
    filter_upwards [h0.eventually hφ1, h0.eventually θ.eventuallyEq_one] with z hz hθ j
    have h1 : u 1 !₂[q j z 0, q j z 1, z] = ((j : ℕ) : ℝ) + 1 := by simpa [u] using hz j
    have hb : ∀ i, b i (((j : ℕ) : ℝ) + 1) = if i = j then 1 else 0 := fun i => by
      split_ifs with h
      · subst h
        exact (b i).one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      · refine (b i).zero_of_le_dist ?_
        rw [Real.dist_eq, add_sub_add_right_eq_sub]
        show (1 : ℝ) / 2 ≤ _
        have : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (i : ℕ)| := by
          exact_mod_cast Int.one_le_abs (z := ((j : ℕ) : ℤ) - (i : ℕ))
            (sub_ne_zero.2 fun e => h (Fin.ext (Int.ofNat.inj e).symm))
        linarith
    ext i
    fin_cases i <;> simp [M, h1, H, hθ, hb, smoothTransition.one]

end Canon
