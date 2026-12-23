/-
A generically immersed tight curve with a given cycle of steps.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.CycleCurve
import Canon.Lemmas.QuantumTrace.SLn.Tighten.LiftedLoop
import Canon.Lemmas.QuantumTrace.SLn.Tighten.RoundedChord
import Canon.Lemmas.Surface.NormalRealisation.Rounding
import Canon.QuantumTrace.SLn.Monodromy

/-!
# Generic tight curves with given steps

For a cycle of steps without turns, chords in general position are rounded at the edges to a
generically immersed closed curve which runs through the steps: it is tight, and it is cut at the
edges into pieces with these steps.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.exists_genericTightLoop`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

/-- Chords in general position have a radius: the two ends of a chord keep twice that distance
from the other chords of their triangle, and are twice as high above each other's side. -/
theorem exists_chordRadius {F : Type*} {m : ℕ} {f : Fin m → F} {a b : Fin m → Fin 3}
    {σ : Fin m → ℝ} (hab : ∀ j, a j ≠ b j) (hσ : IsParams σ) :
    ∃ r : ℝ, 0 < r ∧ (∀ j, r ≤ chordStop b σ j (a j + 2) / 2) ∧
      ∀ i j, i ≠ j → f i = f j → ∀ θ ∈ Icc (0 : ℝ) 1,
        2 * r < dist (chordStart a σ j) (chordSpot (chordStart a σ i) (chordStop b σ i) θ) ∧
        2 * r < dist (chordStop b σ j) (chordSpot (chordStart a σ i) (chordStop b σ i) θ) := by
  classical
  have key : ∀ p : Fin m × Fin m, ∃ d : ℝ, 0 < d ∧ d ≤ chordStop b σ p.2 (a p.2 + 2) / 2 ∧
      (p.1 ≠ p.2 → ∀ θ ∈ Icc (0 : ℝ) 1,
        d ≤ dist (chordStart a σ p.2) (chordSpot (chordStart a σ p.1) (chordStop b σ p.1) θ) ∧
        d ≤ dist (chordStop b σ p.2) (chordSpot (chordStart a σ p.1) (chordStop b σ p.1) θ)) := by
    rintro ⟨i, j⟩
    have hh := half_pos ((isChordEnds hab hσ j).right_pos)
    by_cases hij : i = j
    · exact ⟨_, hh, le_rfl, fun hne => absurd hij hne⟩
    -- the end is not on the other chord
    have hsep : ∀ X, X = chordStart a σ j ∨ X = chordStop b σ j → ∃ d : ℝ, 0 < d ∧
        ∀ θ ∈ Icc (0 : ℝ) 1,
          d ≤ dist X (chordSpot (chordStart a σ i) (chordStop b σ i) θ) := by
      intro X hX
      obtain ⟨θ, hθ, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
        (show ContinuousOn (fun θ : ℝ => dist X (chordSpot (chordStart a σ i) (chordStop b σ i) θ))
          (Icc 0 1) by unfold chordSpot; fun_prop)
      refine ⟨_, dist_pos.2 fun he => ?_, fun θ' hθ' => hmin hθ'⟩
      have hI := isChordEnds hab hσ i
      have hJ := isChordEnds hab hσ j
      rcases hX with rfl | rfl
      · rcases hI.eq_or_eq_of_mem_side (he ▸ hJ.left_mem) (i := a j + 2) (he ▸ hJ.left_side)
          with h1 | h1
        · exact chordStart_ne hσ (Ne.symm hij) (he.trans h1)
        · exact chordStart_ne_chordStop hσ j i (he.trans h1)
      · rcases hI.eq_or_eq_of_mem_side (he ▸ hJ.right_mem) (i := b j + 2) (he ▸ hJ.right_side)
          with h1 | h1
        · exact chordStart_ne_chordStop hσ i j (he.trans h1).symm
        · exact chordStop_ne hσ (Ne.symm hij) (he.trans h1)
    obtain ⟨d₁, hd₁, h₁⟩ := hsep _ (Or.inl rfl)
    obtain ⟨d₂, hd₂, h₂⟩ := hsep _ (Or.inr rfl)
    exact ⟨min (chordStop b σ j (a j + 2) / 2) (min d₁ d₂), lt_min hh (lt_min hd₁ hd₂),
      min_le_left _ _, fun _ θ hθ =>
        ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (h₁ θ hθ),
          ((min_le_right _ _).trans (min_le_right _ _)).trans (h₂ θ hθ)⟩⟩
  choose g hg hgh hgd using key
  obtain ⟨r, hr, hle⟩ := exists_pos_forall_le g hg
  refine ⟨r / 3, by linarith, fun j => ?_, fun i j hij _ θ hθ => ?_⟩
  · have h1 := (hle (j, j)).trans (hgh (j, j))
    simp only at h1
    linarith
  · obtain ⟨h1, h2⟩ := hgd (i, j) hij θ hθ
    have h3 := hle (i, j)
    exact ⟨by linarith, by linarith⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

variable {m : ℕ} [NeZero m] {f : Fin m → F} {a b : Fin m → Fin 3}

/-- **A generic tight curve through given steps.**  For a cycle of steps without turns there is a
generically immersed closed curve which is tight and is cut into pieces with these steps. -/
theorem IsSmooth.exists_genericTightLoop {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hc : IsStepCycle lam.side f a b) :
    ∃ (β : C(AddCircle (1 : ℝ), S)) (γ : ℝ → S) (t : ℕ → ℝ) (y : ℕ → ℝ → Fin 3 → ℝ),
      IsGenericLoop (𝓡∂ 2) β ∧ (∀ s : ℝ, γ s = β (s : AddCircle (1 : ℝ))) ∧
      lam.IsLiftedLoop γ m t (fun i => f (cycleIdx m i)) (fun i => a (cycleIdx m i))
        (fun i => b (cycleIdx m i)) y ∧
      lam.IsTightLoop β (List.ofFn fun j => (f j, a j, decide (b j = a j + 2))) := by
  classical
  obtain ⟨σ, hσ, hgen⟩ := hc.exists_generalPosition
  have hab := hc.ne
  set P : Fin m → Fin 3 → ℝ := chordStart a σ with hP
  set Q : Fin m → Fin 3 → ℝ := chordStop b σ with hQ
  have hPQ := fun j => isChordEnds hab hσ j
  have hnext := hc.next_ne
  -- the whiskers
  have hwhisk : ∀ j, ∃ (w : ℝ → S) (y z : ℝ → Fin 3 → ℝ), lam.IsCrossingArc w ∧
      lam.IsWhiskerLift (f j) (b j) (1 - σ (next j)) w y ∧
      lam.IsWhiskerLift (f (next j)) (a (next j)) (σ (next j)) (fun x => w (-x)) z := by
    intro j
    have h2 := hσ.2 (next j)
    obtain ⟨w, y, z, hw, hy, hz⟩ := h.exists_whisker (hnext j) (hc.next_side j)
      (τ := 1 - σ (next j)) (by linarith [h2.2]) (by linarith [h2.1])
    rw [sub_sub_cancel] at hz
    exact ⟨w, y, z, hw, hy, hz⟩
  choose w Y Z hw hY hZ using hwhisk
  set prv : Fin m → Fin m := fun j => (finRotate m).symm j with hprv
  have hnp : ∀ j, next (prv j) = j := fun j => (finRotate m).apply_symm_apply j
  set Z' : Fin m → ℝ → Fin 3 → ℝ := fun j => Z (prv j) with hZ'def
  have hZ' : ∀ j, lam.IsWhiskerLift (f j) (a j) (σ j) (fun x => w (prv j) (-x)) (Z' j) := by
    intro j
    have h1 := hZ (prv j)
    rwa [hnp j] at h1
  -- radius and size
  obtain ⟨r, hr, hrh, hrd⟩ := exists_chordRadius (f := f) hab hσ
  have key : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (HalfArc.IsData (a j) (P j) (Q j) (Z' j) ε ∧ ∀ u ∈ Icc (0 : ℝ) ε, dist (Z' j u) (P j) < r ∧
        dist (P j + (Z' j u (a j + 2) / Q j (a j + 2)) • (Q j - P j)) (P j) < r) ∧
      (HalfArc.IsData (b j) (Q j) (P j) (Y j) ε ∧ ∀ u ∈ Icc (0 : ℝ) ε, dist (Y j u) (Q j) < r ∧
        dist (Q j + (Y j u (b j + 2) / P j (b j + 2)) • (P j - Q j)) (Q j) < r) := by
    intro j
    obtain ⟨δ₁, hδ₁, h₁⟩ := HalfArc.exists_pos_forall_isData (hPQ j).left_mem (hPQ j).right_mem
      (hPQ j).left_side (hPQ j).right_pos (hZ' j).contDiffOn (hZ' j).zero
      (fun x hx => ((hZ' j).lift x hx).1) (hZ' j).pos (hZ' j).deriv_pos hr
    obtain ⟨δ₂, hδ₂, h₂⟩ := HalfArc.exists_pos_forall_isData (hPQ j).right_mem (hPQ j).left_mem
      (hPQ j).right_side (hPQ j).left_pos (hY j).contDiffOn (hY j).zero
      (fun x hx => ((hY j).lift x hx).1) (hY j).pos (hY j).deriv_pos hr
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε h1 h2 =>
      ⟨h₁ ε h1 (h2.trans (min_le_left _ _)), h₂ ε h1 (h2.trans (min_le_right _ _))⟩⟩
  choose δ hδ hall using key
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le δ hδ
  set ε := min ε₀ (1 / 4) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε' : ε ≤ 1 / 4 := min_le_right _ _
  have hD := fun j => hall j ε hε ((min_le_left _ _).trans (hle j))
  -- the arcs
  set L : Fin m → ℝ → Fin 3 → ℝ := fun j =>
    HalfArc.fullArc (a j) (b j) (P j) (Q j) (Z' j) (Y j) ε with hL
  have hface : ∀ j, lam.IsFaceArc (f j) (L j) (fun x => w (prv j) (-x)) (w j) (ε / 4) := by
    intro j
    have hk := (hD j).1.1
    have hl := (hD j).2.1
    refine ⟨by linarith, by linarith, fun s hs => HalfArc.fullArc_mem hk hl hs,
      fun s hs => HalfArc.contDiffAt_fullArc hk hl hs,
      fun s hs => HalfArc.deriv_fullArc_ne_zero hk hl hs,
      fun s hs => HalfArc.fullArc_pos hk hl hs, (hw _).comp_neg, hw _,
      fun s hs hmem => ?_, fun s hs hmem => ?_⟩
    · obtain ⟨hy, hlift⟩ := (hZ' j).lift s ⟨hs.1, by linarith [hs.2]⟩
      rw [← hlift]
      exact congrArg _ (Subtype.ext (HalfArc.fullArc_of_le_quarter hk hs.2))
    · obtain ⟨hy, hlift⟩ := (hY j).lift (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [← hlift]
      exact congrArg _ (Subtype.ext (HalfArc.fullArc_of_ge_quarter hk hs.1))
  set α : Fin m → ℝ → S := fun j =>
    lam.faceCurve (f j) (L j) (fun x => w (prv j) (-x)) (w j) with hα
  have hjoin : IsCycleJoin α (ε / 4) := by
    refine ⟨by linarith, by linarith, fun j x hx => ?_⟩
    rw [abs_lt] at hx
    have hp : prv (next j) = j := (finRotate m).symm_apply_apply j
    simp only [hα]
    rw [(hface j).faceCurve_of_ge (by linarith [hx.1]),
      (hface (next j)).faceCurve_of_le hx.2.le, hp]
    simp
  have hL0 : ∀ j, L j 0 = P j := fun j => HalfArc.fullArc_zero (hD j).1.1
  have hL1 : ∀ j, L j 1 = Q j := fun j => HalfArc.fullArc_one (hD j).1.1 (hD j).2.1
  have hαL : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, ∃ hm : L j x ∈ idealTriangle,
      lam.faceMap (f j) ⟨L j x, hm⟩ = α j x := fun j x hx =>
    ⟨(hface j).mem x hx, ((hface j).faceCurve_eq_faceMap hx).symm⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  -- the curve
  set G : ℝ → S := cycleCurve α with hG
  set γ : ℝ → S := fun s => G (m * s) with hγ
  have hGper : ∀ u, G (u + m) = G u := cycleCurve_add_natCast α
  have hγper : Function.Periodic γ 1 := fun s => by
    show G (m * (s + 1)) = G (m * s)
    rw [mul_add, mul_one, hGper]
  -- near every time the curve is an arc
  have hloc : ∀ s : ℝ, ∀ k : ℤ, (m : ℝ) * s ∈ Ioo ((k : ℝ) - ε / 4) (k + 1 + ε / 4) →
      γ =ᶠ[𝓝 s] fun x => α (cycleIdx m k) (m * x - k) := by
    intro s k hs
    filter_upwards [(continuous_const_mul (m : ℝ)).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hs)] with x hx
    exact cycleCurve_eq hjoin k hx
  have hfl : ∀ s : ℝ, (m : ℝ) * s ∈ Ioo ((⌊(m : ℝ) * s⌋ : ℝ) - ε / 4)
      (⌊(m : ℝ) * s⌋ + 1 + ε / 4) := fun s =>
    ⟨by linarith [Int.floor_le ((m : ℝ) * s)], by linarith [Int.lt_floor_add_one ((m : ℝ) * s)]⟩
  -- smooth, regular
  have hsm : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) ≠ 0 := by
    intro s
    set k := ⌊(m : ℝ) * s⌋
    have hev := hloc s k (hfl s)
    have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => (m : ℝ) * x - k :=
      contMDiff_iff_contDiff.2 (by fun_prop)
    have hαsm := (hface (cycleIdx m k)).contMDiff h
    refine ⟨((hαsm.comp hφ) s).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq]
    have hne := (hface (cycleIdx m k)).mfderiv_ne_zero h ((m : ℝ) * s - k)
    intro h0
    apply hne
    have hcomp := mfderiv_comp s (g := α (cycleIdx m k)) (f := fun x : ℝ => (m : ℝ) * x - k)
      (hαsm.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α (cycleIdx m k)) ((m : ℝ) * s - k))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (m : ℝ) * x - k) s (1 : ℝ)) = 0 :=
      (DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h0
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => (m : ℝ) * x - k) s (1 : ℝ) = (m : ℝ) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun x : ℝ => (m : ℝ) * x - k) s 1 = _
      rw [fderiv_apply_one_eq_deriv, deriv_sub_const, deriv_const_mul_field, deriv_id'', mul_one]
    rw [h2] at h1
    set D := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α (cycleIdx m k)) ((m : ℝ) * s - k) with hD'
    have h4 : D (m : ℝ) = (m : ℝ) • D (1 : ℝ) :=
      ((congrArg D (mul_one (m : ℝ)).symm).trans (D.map_smul (m : ℝ) (1 : ℝ)))
    exact ContinuousLinearMap.ext_ring
      ((smul_eq_zero.1 (h4.symm.trans h1)).resolve_left hm0.ne')
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun s => (hsm s).1.continuousAt
  set β : C(AddCircle (1 : ℝ), S) :=
    ⟨hγper.lift, continuous_coinduced_dom.2 hcont⟩ with hβ
  have hβγ : ∀ s : ℝ, β (s : AddCircle (1 : ℝ)) = γ s := fun s => rfl
  -- a point of the curve: the face, the place and the parameter of its arc
  have hpt : ∀ s : ℝ, ∃ (j : Fin m) (x : ℝ), x ∈ Ico (0 : ℝ) 1 ∧ γ s = α j x ∧
      (∀ (s' : ℝ) (j' : Fin m) (x' : ℝ), (∃ k : ℤ, (m : ℝ) * s' = k + x' ∧ cycleIdx m k = j') →
        j = j' → x = x' → (s : AddCircle (1 : ℝ)) = s') ∧
      ∃ k : ℤ, (m : ℝ) * s = k + x ∧ cycleIdx m k = j := by
    intro s
    refine ⟨cycleIdx m ⌊(m : ℝ) * s⌋, (m : ℝ) * s - ⌊(m : ℝ) * s⌋,
      ⟨by linarith [Int.floor_le ((m : ℝ) * s)], by linarith [Int.lt_floor_add_one ((m : ℝ) * s)]⟩,
      rfl, ?_, ⟨_, by ring, rfl⟩⟩
    rintro s' j' x' ⟨k, hk, rfl⟩ hjj rfl
    have hval := congrArg Fin.val hjj
    simp only [cycleIdx] at hval
    have h1 := Int.emod_nonneg ⌊(m : ℝ) * s⌋ (Int.natCast_ne_zero.2 (NeZero.ne m))
    have h2 := Int.emod_nonneg k (Int.natCast_ne_zero.2 (NeZero.ne m))
    have h3 : ⌊(m : ℝ) * s⌋ % (m : ℤ) = k % (m : ℤ) := by omega
    obtain ⟨q, hq⟩ := Int.ModEq.dvd h3
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-q, ?_⟩)
    have hq' : (k : ℝ) - ⌊(m : ℝ) * s⌋ = m * q := by exact_mod_cast hq
    apply mul_left_cancel₀ hm0.ne'
    rw [zsmul_eq_mul, Int.cast_neg, mul_one, mul_sub, hk]
    linarith
  -- two arcs meet only inside their chords
  have hmeet : ∀ (j i : Fin m) (x y : ℝ), x ∈ Ico (0 : ℝ) 1 → y ∈ Ico (0 : ℝ) 1 → α j x = α i y →
      (j = i ∧ x = y) ∨ (j ≠ i ∧ x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ f j = f i ∧
        L j x = L i y) := by
    intro j i x y hx hy he
    obtain ⟨hmx, ex⟩ := hαL j x ⟨hx.1, hx.2.le⟩
    obtain ⟨hmy, ey⟩ := hαL i y ⟨hy.1, hy.2.le⟩
    have he' := ex.trans (he.trans ey.symm)
    have hinterior : ∀ (j i : Fin m) (x y : ℝ) (hmx : L j x ∈ idealTriangle)
        (hmy : L i y ∈ idealTriangle), x ∈ Ioo (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        lam.faceMap (f j) ⟨L j x, hmx⟩ = lam.faceMap (f i) ⟨L i y, hmy⟩ →
        f j = f i ∧ L j x = L i y ∧ y ∈ Ioo (0 : ℝ) 1 := by
      intro j i x y hmx hmy hx hy he
      obtain ⟨hf, hpt⟩ := lam.eq_of_faceMap_eq_of_pos ((hface j).pos x hx) he
      have hpt' : L j x = L i y := congrArg Subtype.val hpt
      refine ⟨hf, hpt', ?_⟩
      rcases hy.1.eq_or_lt with h0 | h0
      · have := (hface j).pos x hx (a i + 2)
        rw [hpt', ← h0, hL0] at this
        exact absurd (this.trans_eq (hPQ i).left_side) (lt_irrefl _)
      rcases hy.2.eq_or_lt with h1 | h1
      · have := (hface j).pos x hx (b i + 2)
        rw [hpt', h1, hL1] at this
        exact absurd (this.trans_eq (hPQ i).right_side) (lt_irrefl _)
      exact ⟨h0, h1⟩
    by_cases hx0 : 0 < x
    · obtain ⟨hf, hLe, hy'⟩ := hinterior j i x y hmx hmy ⟨hx0, hx.2⟩ ⟨hy.1, hy.2.le⟩ he'
      by_cases hji : j = i
      · subst hji
        refine Or.inl ⟨rfl, HalfArc.injOn_fullArc (hD j).1.1 (hD j).2.1 (fun u hu => ?_)
          ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hLe⟩
        have h3 := (dist_le_pi_dist (Y j u) (Q j) (a j + 2)).trans_lt (((hD j).2.2 u hu).1)
        rw [Real.dist_eq, abs_lt] at h3
        linarith [hrh j, h3.1]
      · exact Or.inr ⟨hji, ⟨hx0, hx.2⟩, hy', hf, hLe⟩
    · obtain rfl : x = 0 := le_antisymm (not_lt.1 hx0) hx.1
      by_cases hy0 : 0 < y
      · exact absurd (hinterior i j y 0 hmy hmx ⟨hy0, hy.2⟩ ⟨le_rfl, zero_le_one⟩ he'.symm).2.2.1
          (lt_irrefl _)
      obtain rfl : y = 0 := le_antisymm (not_lt.1 hy0) hy.1
      rcases lam.faceMap_eq_faceMap_iff.1 he' with ⟨hf, hpt⟩ | ⟨k, l, -, -, hk, hl, -, h2⟩
      · left
        have hpt' : L j 0 = L i 0 := congrArg Subtype.val hpt
        rw [hL0, hL0] at hpt'
        exact ⟨by_contra fun hne => chordStart_ne hσ hne hpt', rfl⟩
      · exfalso
        simp only [hL0] at hk hl h2
        obtain rfl := side_unique (hPQ j).left_mem hk (hPQ j).left_side
        obtain rfl := side_unique (hPQ i).left_mem hl (hPQ i).left_side
        simp only [hP, chordStart, sideAt_self, sideAt_add_one] at h2
        linarith [(hσ.2 j).2, (hσ.2 i).2]
  -- where two different arcs meet they are on their chords
  have hon : ∀ (j i : Fin m) (x y : ℝ), j ≠ i → f j = f i → x ∈ Ioo (0 : ℝ) 1 →
      y ∈ Ioo (0 : ℝ) 1 → L j x = L i y →
      (∃ θ ∈ Icc (0 : ℝ) 1, L j x = chordSpot (P j) (Q j) θ) ∧
        ∀ᶠ z in 𝓝 x, ∃ θ : ℝ, L j z = chordSpot (P j) (Q j) θ := by
    intro j i x y hji hf hx hy he
    have honj := fun z (hz : z ∈ Icc (0 : ℝ) 1) =>
      fullArc_near_or_on (hD j).1.1 (hD j).2.1 (hD j).1.2 (hD j).2.2 hz
    have honi := fullArc_near_or_on (hD i).1.1 (hD i).2.1 (hD i).1.2 (hD i).2.2
      (Ioo_subset_Icc_self hy)
    -- the point is within `r` of the other chord
    obtain ⟨θ, hθ, hd⟩ : ∃ θ ∈ Icc (0 : ℝ) 1,
        dist (L j x) (chordSpot (P i) (Q i) θ) < r := by
      rw [he]
      rcases honi with h1 | h1 | ⟨θ, hθ, h1⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by simpa [chordSpot] using h1⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by simpa [chordSpot] using h1⟩
      · exact ⟨θ, hθ, by
          show dist (L i y) _ < r
          rw [show L i y = chordSpot (P i) (Q i) θ from h1, dist_self]
          exact hr⟩
    obtain ⟨hfarP, hfarQ⟩ := hrd i j (Ne.symm hji) hf.symm θ hθ
    have hP' : r < dist (L j x) (P j) := by
      have := dist_triangle_left (P j) (chordSpot (P i) (Q i) θ) (L j x)
      linarith
    have hQ' : r < dist (L j x) (Q j) := by
      have := dist_triangle_left (Q j) (chordSpot (P i) (Q i) θ) (L j x)
      linarith
    refine ⟨?_, ?_⟩
    · rcases honj x (Ioo_subset_Icc_self hx) with h1 | h1 | h1
      · exact absurd h1 (not_lt.2 hP'.le)
      · exact absurd h1 (not_lt.2 hQ'.le)
      · exact h1
    · have hct : ContinuousAt (L j) x := ((hface j).contDiffAt x hx).continuousAt
      filter_upwards [Ioo_mem_nhds hx.1 hx.2,
        (hct.dist continuousAt_const).eventually (lt_mem_nhds hP'),
        (hct.dist continuousAt_const).eventually (lt_mem_nhds hQ')] with z hz hzP hzQ
      rcases honj z (Ioo_subset_Icc_self hz) with h1 | h1 | ⟨θ, -, h1⟩
      · exact absurd h1 (not_lt.2 hzP.le)
      · exact absurd h1 (not_lt.2 hzQ.le)
      · exact ⟨θ, h1⟩
  refine ⟨β, γ, fun i => (i : ℝ) / m, fun i s => L (cycleIdx m i) (m * s - i),
    ⟨fun s => (hsm s).1, fun s => (hsm s).2, ?_, ?_⟩, fun s => rfl, ?_, ?_⟩
  · -- no triple points
    intro u v z huv hvz
    induction u using QuotientAddGroup.induction_on with | H u => ?_
    induction v using QuotientAddGroup.induction_on with | H v => ?_
    induction z using QuotientAddGroup.induction_on with | H z => ?_
    change γ u = γ v at huv
    change γ v = γ z at hvz
    obtain ⟨j₁, x₁, hx₁, e₁, hu₁, hk₁⟩ := hpt u
    obtain ⟨j₂, x₂, hx₂, e₂, hu₂, hk₂⟩ := hpt v
    obtain ⟨j₃, x₃, hx₃, e₃, hu₃, hk₃⟩ := hpt z
    rcases hmeet j₁ j₂ x₁ x₂ hx₁ hx₂ (e₁.symm.trans (huv.trans e₂)) with ⟨h1, h2⟩ | h12
    · exact Or.inl (hu₁ _ _ _ hk₂ h1 h2)
    rcases hmeet j₂ j₃ x₂ x₃ hx₂ hx₃ (e₂.symm.trans (hvz.trans e₃)) with ⟨h1, h2⟩ | h23
    · exact Or.inr (Or.inl (hu₂ _ _ _ hk₃ h1 h2))
    rcases hmeet j₁ j₃ x₁ x₃ hx₁ hx₃ (e₁.symm.trans ((huv.trans hvz).trans e₃)) with
      ⟨h1, h2⟩ | h13
    · exact Or.inr (Or.inr (hu₁ _ _ _ hk₃ h1 h2))
    exfalso
    obtain ⟨n12, hx1, hy2, f12, l12⟩ := h12
    obtain ⟨n23, -, hy3, f23, l23⟩ := h23
    obtain ⟨n13, -, -, -, -⟩ := h13
    obtain ⟨⟨θ₁, hθ₁, c1⟩, -⟩ := hon j₁ j₂ x₁ x₂ n12 f12 hx1 hy2 l12
    obtain ⟨⟨θ₂, hθ₂, c2⟩, -⟩ := hon j₂ j₃ x₂ x₃ n23 f23 hy2 hy3 l23
    obtain ⟨⟨θ₃, hθ₃, c3⟩, -⟩ := hon j₃ j₂ x₃ x₂ n23.symm f23.symm hy3 hy2 l23.symm
    exact hgen j₁ j₂ j₃ n12 n13 n23 f12 f23
      ⟨(⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩, ⟨θ₃, hθ₃⟩), c1.symm.trans (l12.trans c2),
        c2.symm.trans (l23.trans c3)⟩
  · -- transverse double points
    intro u v huv he
    rw [hβγ, hβγ] at he
    obtain ⟨j₁, x₁, hx₁, e₁, hu₁, k₁, hk₁, hkj₁⟩ := hpt u
    obtain ⟨j₂, x₂, hx₂, e₂, -, k₂, hk₂, hkj₂⟩ := hpt v
    rcases hmeet j₁ j₂ x₁ x₂ hx₁ hx₂ (e₁.symm.trans (he.trans e₂)) with
      ⟨h1, h2⟩ | ⟨n12, hx1, hy2, f12, l12⟩
    · exact absurd (hu₁ _ _ _ ⟨k₂, hk₂, hkj₂⟩ h1 h2) huv
    obtain ⟨⟨θ₁, -, c1⟩, on1⟩ := hon j₁ j₂ x₁ x₂ n12 f12 hx1 hy2 l12
    obtain ⟨⟨θ₂, -, c2⟩, on2⟩ := hon j₂ j₁ x₂ x₁ n12.symm f12.symm hy2 hx1 l12.symm
    -- the path of the triangle through a point of an arc
    have hpath : ∀ {s : ℝ} {j : Fin m} {x : ℝ} {k : ℤ}, x ∈ Ioo (0 : ℝ) 1 → (m : ℝ) * s = k + x →
        cycleIdx m k = j →
        ContDiffAt ℝ ∞ (fun z => L j (m * z - k)) s ∧
        deriv (fun z => L j (m * z - k)) s = (m : ℝ) • deriv (L j) x ∧
        ∀ᶠ z in 𝓝 s, ∃ hm : L j (m * z - k) ∈ idealTriangle,
          β (z : AddCircle (1 : ℝ)) = lam.faceMap (f j) ⟨L j (m * z - k), hm⟩ := by
      intro s j x k hx hs hk
      have hval : (m : ℝ) * s - k = x := by rw [hs]; ring
      have hin : ContDiffAt ℝ ∞ (fun z : ℝ => (m : ℝ) * z - k) s := by fun_prop
      have hLx := (hface j).contDiffAt x hx
      refine ⟨ContDiffAt.comp (g := L j) s (by rw [hval]; exact hLx) hin, ?_, ?_⟩
      · have hd : HasDerivAt (fun z : ℝ => (m : ℝ) * z - k) (m : ℝ) s := by
          simpa using ((hasDerivAt_id s).const_mul (m : ℝ)).sub_const (k : ℝ)
        exact ((hLx.differentiableAt (by simp)).hasDerivAt.scomp_of_eq s hd hval.symm).deriv
      · have hI : (m : ℝ) * s ∈ Ioo ((k : ℝ) - ε / 4) (k + 1 + ε / 4) := by
          rw [hs]
          constructor <;> linarith [hx.1, hx.2]
        filter_upwards [hloc s k hI, hin.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (show (m : ℝ) * s - k ∈ Ioo (0 : ℝ) 1 by rw [hval]; exact hx))]
          with z hz hz'
        obtain ⟨hm', e⟩ := hαL j _ (Ioo_subset_Icc_self hz')
        refine ⟨hm', ?_⟩
        rw [hβγ, hz, hk, e]
    obtain ⟨hN₁, hd₁, hν₁⟩ := hpath hx1 hk₁ hkj₁
    obtain ⟨hN₂, hd₂, hν₂⟩ := hpath hy2 hk₂ hkj₂
    rw [← f12] at hν₂
    have hv1 : (m : ℝ) * u - k₁ = x₁ := by rw [hk₁]; ring
    have hv2 : (m : ℝ) * v - k₂ = x₂ := by rw [hk₂]; ring
    refine h.linearIndependent_velocity (f j₁) hN₁ hN₂ (fun i => ?_) ?_ hν₁ hν₂ ?_
    · show 0 < L j₁ (m * u - k₁) i
      rw [hv1]
      exact (hface j₁).pos x₁ hx1 i
    · show L j₂ (m * v - k₂) = L j₁ (m * u - k₁)
      rw [hv1, hv2, l12]
    · obtain ⟨c₁, hc₁⟩ := exists_deriv_eq_smul (hPQ j₁)
        (((hface j₁).contDiffAt x₁ hx1).differentiableAt (by simp)) on1
      obtain ⟨c₂, hc₂⟩ := exists_deriv_eq_smul (hPQ j₂)
        (((hface j₂).contDiffAt x₂ hy2).differentiableAt (by simp)) on2
      have hne₁ : c₁ ≠ 0 := fun h0 => (hface j₁).deriv_ne_zero x₁ hx1 (by rw [hc₁, h0, zero_smul])
      have hne₂ : c₂ ≠ 0 := fun h0 => (hface j₂).deriv_ne_zero x₂ hy2 (by rw [hc₂, h0, zero_smul])
      have hind := LinearIndependent.pair_iff.1 (IsChordEnds.linearIndependent_of_meet (hPQ j₁)
        (hPQ j₂) (chordStart_ne hσ n12.symm) (chordStart_ne_chordStop hσ j₂ j₁)
        (c1.symm.trans (l12.trans c2)))
      rw [hd₁, hd₂, hc₁, hc₂, LinearIndependent.pair_iff]
      intro p q hpq
      rw [smul_smul, smul_smul, smul_smul, smul_smul] at hpq
      obtain ⟨h1, h2⟩ := hind _ _ hpq
      simp [hm0.ne', hne₁] at h1
      simp [hm0.ne', hne₂] at h2
      exact ⟨h1, h2⟩
  · -- the cut
    have hiv : ∀ (i : ℕ) (s : ℝ), s ∈ Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m) →
        (m : ℝ) * s - i ∈ Icc (0 : ℝ) 1 := by
      intro i s hs
      have h1 := (div_le_iff₀ hm0).1 hs.1
      have h2 := (le_div_iff₀ hm0).1 hs.2
      push_cast at h2
      constructor <;> linarith
    refine ⟨hcont, hγper, NeZero.pos m, fun i => ?_, ?_, ?_, ?_, fun i => ?_, fun i s hs => ?_,
      fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by push_cast; linarith) hm0
    · simp [hm0.ne']
    · have := cycleIdx_add_mul (m := m) 0 1
      simp only [one_mul, zero_add] at this
      simp [this]
    · have := cycleIdx_add_mul (m := m) 0 1
      simp only [one_mul, zero_add] at this
      simp [this]
    · have hA : ContinuousOn (L (cycleIdx m i)) (Icc 0 1) :=
        HalfArc.continuousOn_fullArc (hD _).1.1 (hD _).2.1
      exact hA.comp (Continuous.continuousOn (by fun_prop)) fun s hs => hiv i s hs
    · obtain ⟨hm', e⟩ := hαL (cycleIdx m i) _ (hiv i s hs)
      refine ⟨hm', e.trans ?_⟩
      have h1 := (hiv i s hs)
      show α (cycleIdx m i) (m * s - i) = G (m * s)
      rw [hG, cycleCurve_eq hjoin (i : ℤ) (u := m * s) ⟨by push_cast; linarith [h1.1],
        by push_cast; linarith [h1.2]⟩]
      norm_cast
    · show L (cycleIdx m i) (m * ((i : ℝ) / m) - i) _ = 0
      rw [mul_div_cancel₀ _ hm0.ne', sub_self, hL0]
      exact (hPQ _).left_side
    · show L (cycleIdx m i) (m * (((i + 1 : ℕ) : ℝ) / m) - i) _ = 0
      rw [mul_div_cancel₀ _ hm0.ne']
      push_cast
      rw [add_sub_cancel_left, hL1]
      exact (hPQ _).right_side
    · have h1 := next_cycleIdx (m := m) (i : ℤ)
      push_cast
      rw [← h1]
      exact ⟨hnext _, hc.next_side _⟩
    · have := cycleIdx_add_mul (m := m) 0 1
      simp only [one_mul, zero_add] at this
      simp [this, hm0.ne']
  · -- tight
    refine ⟨?_, fun i => (i : ℝ) / m, fun i s => ⟨L (cycleIdx m i) (projIcc 0 1 zero_le_one (m * s - i)),
        (hface _).mem _ (projIcc 0 1 zero_le_one _).2⟩, ?_, fun i hi => ?_⟩
    · simp [List.ofFn_eq_nil_iff, NeZero.ne m]
    · simp [hm0.ne']
    rw [List.length_ofFn] at hi
    have hexit : ∀ j, exitSide (a j) (decide (b j = a j + 2)) = b j := by
      intro j
      have := hab j
      revert this
      generalize a j = A
      generalize b j = B
      revert A B
      decide
    have hidx : cycleIdx m (i : ℤ) = ⟨i, hi⟩ := cycleIdx_natCast hi
    have hnexti : (⟨(i + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = next ⟨i, hi⟩ := by
      rw [← hidx, next_cycleIdx]
      apply Fin.ext
      simp only [cycleIdx]
      norm_cast
    simp only [List.getElem_ofFn, List.length_ofFn, hnexti, hexit, ← hidx]
    have hiv : ∀ s ∈ Icc ((i : ℝ) / m) (((i + 1 : ℕ) : ℝ) / m),
        (m : ℝ) * s - i ∈ Icc (0 : ℝ) 1 := by
      intro s hs
      have h1 := (div_le_iff₀ hm0).1 hs.1
      have h2 := (le_div_iff₀ hm0).1 hs.2
      push_cast at h2
      constructor <;> linarith
    have hA : ContinuousOn (L (cycleIdx m i)) (Icc 0 1) :=
      HalfArc.continuousOn_fullArc (hD _).1.1 (hD _).2.1
    refine ⟨div_lt_div_of_pos_right (by push_cast; linarith) hm0, ?_, ?_, fun s hs k => ?_, ?_, ?_,
      fun s hs => ?_, hc.next_side _, hnext _⟩
    · exact (Continuous.subtype_mk (hA.comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))
        fun s => (projIcc 0 1 zero_le_one _).2) _).continuousOn
    · intro s hs s' hs' he
      have he' : L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * s - i)) =
          L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * s' - i)) := congrArg Subtype.val he
      rw [projIcc_of_mem _ (hiv s hs), projIcc_of_mem _ (hiv s' hs')] at he'
      have := HalfArc.injOn_fullArc (hD _).1.1 (hD _).2.1 (fun u hu => by
        have h3 := (dist_le_pi_dist (Y (cycleIdx m i) u) (Q (cycleIdx m i))
          (a (cycleIdx m i) + 2)).trans_lt (((hD _).2.2 u hu).1)
        rw [Real.dist_eq, abs_lt] at h3
        linarith [hrh (cycleIdx m i), h3.1]) (hiv s hs) (hiv s' hs') he'
      exact mul_left_cancel₀ hm0.ne' (sub_left_inj.1 this)
    · show 0 < L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * s - i)) k
      have h1 := (div_lt_iff₀ hm0).1 hs.1
      have h2 := (lt_div_iff₀ hm0).1 hs.2
      push_cast at h2
      rw [projIcc_of_mem _ (hiv s (Ioo_subset_Icc_self hs))]
      exact (hface _).pos _ ⟨by linarith, by linarith⟩ k
    · show L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * ((i : ℝ) / m) - i)) _ = 0
      rw [mul_div_cancel₀ _ hm0.ne', sub_self, projIcc_left, hL0]
      exact (hPQ _).left_side
    · show L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * (((i + 1 : ℕ) : ℝ) / m) - i)) _ = 0
      rw [mul_div_cancel₀ _ hm0.ne']
      push_cast
      rw [add_sub_cancel_left, show max (0 : ℝ) (min 1 1) = 1 by norm_num, hL1]
      exact (hPQ _).right_side
    · rw [hβγ]
      obtain ⟨hm', e⟩ := hαL (cycleIdx m i) _ (hiv s hs)
      refine Eq.trans (congrArg _ (Subtype.ext ?_)) (e.trans ?_)
      · show L (cycleIdx m i) (projIcc (0 : ℝ) 1 zero_le_one (m * s - i)) = _
        rw [projIcc_of_mem _ (hiv s hs)]
      · show α (cycleIdx m i) (m * s - i) = G (m * s)
        rw [hG, cycleCurve_eq hjoin (i : ℤ) (u := m * s) ⟨by push_cast; linarith [(hiv s hs).1],
          by push_cast; linarith [(hiv s hs).2]⟩]
        norm_cast

end IdealTriangulation

end Surface
