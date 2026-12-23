import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingChart
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussInsertion
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussPlaces
import Canon.Other.Proofs.Lemmas.Knot.Virtual.PlaneKink
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart
import Canon.Other.Proofs.Lemmas.Knot.Virtual.TopPiece

/-!
# A first move made by an isotopy

A Gauss diagram that loses an arrow by a first move to that of a link on a surface is the diagram
of an isotopic link: beside a free parameter on the circle where the arrow sits, the projection
gets a small kink, with the height and the side that the arrow asks for.

## Main result

* `Canon.GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_addKink`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A Gauss diagram that goes to that of a link by a first move is the diagram of an isotopic
link. -/
theorem GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_addKink {G H : GaussDiagram}
    {S : ClosedOrientedManifold 2} {M : SurfaceLink S} (hG : G.IsGaussDiagramOf M)
    (h : H.IsFirstMove G) : ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  obtain ⟨hgen, v, hv, hdouble, harr⟩ := isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨a, b, e, i, l, r, he, hsign, hlr, hlr1, hout, hins⟩ := h.exists_window hv
  have hfree : ∀ t ∈ Icc l r, ¬M.IsDoublePoint (i, t) := fun t ht hd => by
    obtain ⟨x, hx⟩ := (hdouble _).1 hd
    obtain ⟨hc, k, hk⟩ := hx
    exact hout x hc k (show (v x).2 + k ∈ _ by rw [← show t = (v x).2 + k from hk]; exact ht)
  set t₀ := (l + r) / 2 with ht₀
  obtain ⟨R, ψ, hR, hψ⟩ := hgen.exists_isSideChart
    (hfree t₀ ⟨by rw [ht₀]; linarith, by rw [ht₀]; linarith⟩) false
  set ε := min (R / 4) ((r - l) / 8) with hεdef
  have hεR : ε ≤ R / 4 := min_le_left _ _
  have hεw : ε ≤ (r - l) / 8 := min_le_right _ _
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨κ, D, c, hκs, hκd, hD, hκout, hκin, hc, hcε, hκc, hκinj, hsgn⟩ :=
    exists_plane_kink (σ := if H.isPositive a = b then 1 else -1) (by split_ifs <;> norm_num) hε
  have hball : ∀ {u : ℝ}, |u| < R → κ u ∈ ball (0 : ℝ × ℝ) R := fun {u} hu => by
    rw [mem_ball_zero_prod]
    rcases lt_or_ge |u| ε with h | h
    · obtain ⟨-, h1, h2⟩ := hκin u h
      constructor <;> linarith
    · rw [hκout u h]
      exact ⟨by simpa using hR, hu⟩
  have haxis : ∀ {u : ℝ}, |u| < R → ψ (0, u) = M.shadow i (t₀ + u) := fun {u} hu => by
    simpa [SurfaceLink.sideSign] using (hψ.axis u hu).symm
  -- the new projection of the component
  let u₀ : ℝ → ℝ := fun x => x - t₀ - round (x - t₀)
  let P' : ℝ → S.carrier := fun x => if |u₀ x| < ε then ψ (κ (u₀ x)) else M.shadow i x
  have hround : ∀ {x : ℝ} {k : ℤ}, |x + k - t₀| < 1 / 2 → u₀ x = x + k - t₀ := fun {x k} hk => by
    have h1 := abs_sub_round (x - t₀)
    have h2 : |((round (x - t₀) + k : ℤ) : ℝ)| < 1 := by
      rw [abs_lt] at hk ⊢
      rw [abs_le] at h1
      push_cast
      constructor <;> linarith
    rw [← Int.cast_abs] at h2
    norm_cast at h2
    have := Int.abs_lt_one_iff.1 h2
    simp only [u₀, show round (x - t₀) = -k by omega]
    push_cast
    ring
  have hP'in : ∀ {x : ℝ} {k : ℤ}, |x + k - t₀| < 3 * ε → P' x = ψ (κ (x + k - t₀)) :=
      fun {x k} hk => by
    have hu : u₀ x = x + k - t₀ := hround (by linarith)
    simp only [P', hu]
    split_ifs with h
    · rfl
    · rw [hκout _ (not_lt.1 h), haxis (by linarith)]
      rw [show t₀ + (x + k - t₀) = x + k by ring, M.shadow_add_int]
  have hP'out : ∀ {x : ℝ}, (∀ k : ℤ, ε ≤ |x + k - t₀|) → P' x = M.shadow i x := fun {x} hx => by
    refine if_neg (not_lt.2 ((hx (-round (x - t₀))).trans_eq (congrArg abs ?_)))
    simp only [u₀]
    push_cast
    ring
  -- every parameter is in the kink or away from it, with room
  have hzone : ∀ x : ℝ, (∃ k : ℤ, |x + k - t₀| < 3 * ε) ∨
      ∀ᶠ y in 𝓝 x, ∀ k : ℤ, ε ≤ |y + k - t₀| := by
    intro x
    by_cases hx : ∃ k : ℤ, |x + k - t₀| < 3 * ε
    · exact .inl hx
    · push Not at hx
      refine .inr ?_
      filter_upwards [ball_mem_nhds x hε] with y hy k
      rw [mem_ball, Real.dist_eq] at hy
      have h1 := abs_sub_abs_le_abs_sub (x + k - t₀) (y + k - t₀)
      rw [show x + k - t₀ - (y + k - t₀) = -(y - x) by ring, abs_neg] at h1
      linarith [hx k]
  have hκψ : ∀ {u : ℝ}, |u| < R → ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ (fun y => ψ (κ y)) u := fun hu =>
    (hψ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hball hu))).comp _
      hκs.contMDiff.contMDiffAt
  have hshift : ∀ (k : ℤ) (x : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ℝ => y + k - t₀) x :=
    fun k x => ((contDiff_id.add contDiff_const).sub contDiff_const).contMDiff.contMDiffAt
  have hnearP : ∀ {x : ℝ} {k : ℤ}, |x + k - t₀| < 3 * ε →
      P' =ᶠ[𝓝 x] fun y => ψ (κ (y + k - t₀)) := fun {x k} hk => by
    have hc : ContinuousAt (fun y : ℝ => |y + k - t₀|) x :=
      (Continuous.continuousAt (by fun_prop))
    filter_upwards [hc.eventually_lt continuousAt_const hk] with y hy
    exact hP'in hy
  have hP's : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ P' := fun x => by
    rcases hzone x with ⟨k, hk⟩ | hfar
    · exact ((hκψ (by linarith)).comp x (hshift k x)).congr_of_eventuallyEq (hnearP hk)
    · exact (M.contMDiff_shadow i x).congr_of_eventuallyEq (hfar.mono fun y hy => hP'out hy)
  have hP'per : Periodic P' 1 := fun x => by
    have hu : u₀ (x + 1) = u₀ x := by
      simp only [u₀, show x + 1 - t₀ = x - t₀ + 1 by ring, round_add_one]
      push_cast
      ring
    simp only [P', hu, show M.shadow i (x + 1) = M.shadow i x by simpa using M.shadow_add_int i x 1]
  have heq : ∀ t ∈ Icc (t₀ + ε) (t₀ - ε + 1), P' t = M.shadow i t := fun t ht => by
    refine hP'out fun k => ?_
    rw [le_abs]
    rcases lt_or_ge k 0 with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      exact .inr (by linarith [ht.2])
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      exact .inl (by linarith [ht.1])
  -- a point off the axis is not under the link
  have honly : ∀ {z : ℝ × ℝ}, z ∈ ball (0 : ℝ × ℝ) R → ∀ j x, M.shadow j x = ψ z →
      z.1 = 0 ∧ j = i ∧ ∃ k : ℤ, t₀ + z.2 = x + k := fun {z} hz j x hx => by
    obtain ⟨h0, h1, k, hk⟩ := hψ.only j x z hz hx
    exact ⟨h0, h1, k, by simpa [SurfaceLink.sideSign] using hk⟩
  -- the isotopy
  let K : ℝ × ℝ → S.carrier := fun p => ψ ((1 - p.1) • (0, p.2 - t₀) + p.1 • κ (p.2 - t₀))
  have hu : ∀ {t : ℝ}, t ∈ Icc (t₀ - ε) (t₀ + ε) → |t - t₀| ≤ ε := fun ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKz : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (t₀ - ε) (t₀ + ε) →
      |((1 - s) • (0, t - t₀) + s • κ (t - t₀) : ℝ × ℝ).1| ≤ ε ∧
        |((1 - s) • (0, t - t₀) + s • κ (t - t₀) : ℝ × ℝ).2| ≤ ε := fun {s t} hs ht => by
    have hκε : |(κ (t - t₀)).1| ≤ ε ∧ |(κ (t - t₀)).2| ≤ ε := by
      rcases lt_or_eq_of_le (hu ht) with h | h
      · exact (hκin _ h).2
      · rw [hκout _ h.ge]; exact ⟨by simpa using hε.le, h.le⟩
    have hmix : ∀ p q : ℝ, |p| ≤ ε → |q| ≤ ε → |(1 - s) * p + s * q| ≤ ε := fun p q hp hq => by
      rw [abs_le] at hp hq ⊢
      constructor <;> nlinarith [hs.1, hs.2]
    exact ⟨by simpa using hmix 0 _ (by simpa using hε.le) hκε.1,
      by simpa using hmix _ _ (hu ht) hκε.2⟩
  have hKball : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (t₀ - ε) (t₀ + ε) →
      ((1 - s) • (0, t - t₀) + s • κ (t - t₀) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) R := fun hs ht =>
    mem_ball_zero_prod.2 ⟨(hKz hs ht).1.trans_lt (by linarith),
      (hKz hs ht).2.trans_lt (by linarith)⟩
  have hKend : ∀ {t : ℝ}, |t - t₀| = ε → ∀ s, K (s, t) = M.shadow i t := fun {t} ht s => by
    simp only [K, hκout _ ht.ge, ← add_smul, sub_add_cancel, one_smul]
    rw [haxis (by rw [ht]; linarith), add_sub_cancel]
  obtain ⟨γ, hγ, hiso, hγ1, hγout, -, hγup⟩ :=
    hgen.exists_isIsotopic_of_topPiece i (A := t₀ - 3 * ε) (a' := t₀ - 2 * ε) (a := t₀ - ε)
      (b := t₀ + ε) (b' := t₀ + 2 * ε) (B := t₀ + 3 * ε) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (!b)
      (fun t ht hd => absurd hd (hfree t ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      (fun t ht q hq hno => by
        have hb : |t - t₀| < R := (hu ht).trans_lt (by linarith)
        obtain ⟨-, hqi, k, hk⟩ := honly (z := (0, t - t₀))
          (mem_ball_zero_prod.2 ⟨by simpa using hR, hb⟩) q.1 q.2
          (by rw [← hq, haxis hb, add_sub_cancel])
        exact absurd (show q.2 + k ∈ Icc (t₀ - 3 * ε) (t₀ + 3 * ε) from
          ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hno hqi k))
      (fun x hx y hy hxy hs => by
        have hb : |x - t₀| < R := (hu hx).trans_lt (by linarith)
        obtain ⟨-, -, k, hk⟩ := honly (z := (0, x - t₀))
          (mem_ball_zero_prod.2 ⟨by simpa using hR, hb⟩) i y
          (by rw [← hs, haxis hb, add_sub_cancel])
        have h1 : (0 : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith
        have h2 : ((-k : ℤ) : ℝ) < 1 := by push_cast; linarith [hx.1, hy.2]
        norm_cast at h1 h2
        omega)
      hP's hP'per (fun t ht => heq t ⟨ht.1, ht.2⟩) K
      ((hψ.contMDiffOn.continuousOn).comp
        (f := fun p : ℝ × ℝ => (1 - p.1) • (0, p.2 - t₀) + p.1 • κ (p.2 - t₀))
        (Continuous.continuousOn (((continuous_const.sub continuous_fst).smul
          (continuous_const.prodMk (continuous_snd.sub continuous_const))).add
          (continuous_fst.smul (hκs.continuous.comp (continuous_snd.sub continuous_const)))))
        fun p hp => hKball hp.1 hp.2)
      (fun p hp u hu' he => by
        obtain ⟨-, -, k, hk⟩ := honly (hKball hp.1 hp.2) i u he
        have hz := abs_le.1 (hKz hp.1 hp.2).2
        have hu'' : u + k < t₀ + 2 * ε ∧ t₀ - 2 * ε < u + k := by constructor <;> linarith
        have h1 : -(1 : ℝ) < k ∧ (k : ℝ) < 1 := by
          rcases hu' with h | h <;> constructor <;> linarith [h.1, h.2]
        have : k = 0 := by
          obtain ⟨h1, h2⟩ := h1
          norm_cast at h1 h2
          omega
        subst this
        simp only [Int.cast_zero, add_zero] at hu''
        rcases hu' with h | h <;> linarith [h.1, h.2])
      (fun t ht => by
        simp only [K, sub_zero, one_smul, zero_smul, add_zero]
        rw [haxis ((hu ht).trans_lt (by linarith)), add_sub_cancel])
      (fun t ht => by
        simp only [K, sub_self, one_smul, zero_smul, zero_add]
        exact ((hP'in (k := 0) (by simpa using (hu ht).trans_lt (by linarith))).trans
          (by simp)).symm)
      (fun s _ => hKend (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]) s)
      (fun s _ => hKend (by rw [add_sub_cancel_left, abs_of_pos hε]) s)
  let M' : SurfaceLink S := ⟨M.numComponents, γ, hγ⟩
  let Q : Fin M.numComponents × ℝ → Prop := fun p => p.1 = i ∧ ∃ k : ℤ, |p.2 + k - t₀| < ε
  have hshin : ∀ {x : ℝ} {k : ℤ}, |x + k - t₀| < 3 * ε →
      M'.shadow i x = ψ (κ (x + k - t₀)) := fun {x k} hk => by
    show (γ i x).1 = _
    rw [hγ1, update_self, hP'in hk]
  have hsev : ∀ {p : Fin M.numComponents × ℝ}, ¬Q p →
      (p.1 = i ∧ ∃ k : ℤ, |p.2 + k - t₀| < 3 * ε) ∨
        ∀ᶠ y in 𝓝 p.2, M'.shadow p.1 y = M.shadow p.1 y := fun {p} hp => by
    by_cases hpi : p.1 = i
    · rcases hzone p.2 with h | h
      · exact .inl ⟨hpi, h⟩
      · exact .inr (h.mono fun y hy => by
          show (γ p.1 y).1 = _
          rw [hγ1, hpi, update_self, hP'out hy])
    · exact .inr (.of_forall fun y => by
        show (γ p.1 y).1 = _
        rw [hγ1, update_of_ne hpi])
  have hsold : ∀ {p : Fin M.numComponents × ℝ}, ¬Q p → M'.shadow p.1 p.2 = M.shadow p.1 p.2 :=
    fun {p} hp => by
    show (γ p.1 p.2).1 = _
    rw [hγ1]
    by_cases hpi : p.1 = i
    · rw [hpi, update_self, hP'out fun k => not_lt.1 fun h => hp ⟨hpi, k, h⟩]
    · rw [update_of_ne hpi]
  have hcur : ∀ {x : ℝ} {k : ℤ}, |x + k - t₀| < 3 * ε →
      HasDerivAt (fun y => κ (y + k - t₀)) (D (x + k - t₀)) x ∧
      (M'.shadowVelocity i x : EuclideanSpace ℝ (Fin 2)) =
        curveVelocity (𝓡 2) (ψ ∘ fun y => κ (y + k - t₀)) x := fun {x k} hk => by
    refine ⟨?_, ?_⟩
    · have := HasDerivAt.comp_add_const (f := κ) x ((k : ℝ) - t₀)
        (f' := D (x + k - t₀)) (by rw [← add_sub_assoc]; exact hκd _)
      simpa [add_sub_assoc] using this
    have hev : M'.shadow i =ᶠ[𝓝 x] fun y => ψ (κ (y + k - t₀)) := by
      filter_upwards [hnearP hk] with y hy
      show (γ i y).1 = _
      rw [hγ1, update_self, hy]
    rw [SurfaceLink.shadowVelocity, curveVelocity, curveVelocity, hev.mfderiv_eq]
    rfl
  have hmd : ∀ {u : ℝ}, |u| < R → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (κ u) := fun hu =>
    (hψ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hball hu))).mdifferentiableAt (by simp)
  have hbij : ∀ {u : ℝ}, |u| < R → Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ψ (κ u)) :=
    fun hu => bijective_differential_plane
      (linearIndependent_of_isPositiveFrame (hψ.positive _ (hball hu)))
  -- what the kink meets
  set t₁ := t₀ - c with ht₁
  set t₂ := t₀ + c with ht₂
  have hQold : ∀ {p q : Fin M.numComponents × ℝ}, Q p → ¬Q q →
      M'.shadow q.1 q.2 ≠ M'.shadow p.1 p.2 := by
    rintro ⟨j, x⟩ q ⟨hj, k, hk⟩ hq he
    obtain rfl : j = i := hj
    rw [hsold hq, hshin (show |x + k - t₀| < 3 * ε by linarith)] at he
    exact (hκin _ hk).1 (honly (hball (by linarith)) _ _ he).1
  have hQmeet : ∀ {p q : Fin M.numComponents × ℝ}, Q p → Q q →
      M'.shadow p.1 p.2 = M'.shadow q.1 q.2 → ¬SameParam p q →
      (SameParam (i, t₁) p ∧ SameParam (i, t₂) q) ∨
        (SameParam (i, t₂) p ∧ SameParam (i, t₁) q) := by
    rintro ⟨j, x⟩ ⟨j', y⟩ ⟨hj, k, hk⟩ ⟨hj', m, hm⟩ he hne
    obtain rfl : j = i := hj
    obtain rfl : j' = j := hj'
    dsimp only at hk hm he ⊢
    rw [hshin (show |x + k - t₀| < 3 * ε by linarith),
      hshin (show |y + m - t₀| < 3 * ε by linarith)] at he
    rcases hκinj _ _ hk hm (hψ.injOn (hball (by linarith)) (hball (by linarith)) he) (fun h =>
      hne ⟨rfl, k - m, by push_cast; linarith⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨⟨rfl, -k, by push_cast; linarith⟩, ⟨rfl, -m, by push_cast; linarith⟩⟩
    · exact .inl ⟨⟨rfl, -k, by push_cast; linarith⟩, ⟨rfl, -m, by push_cast; linarith⟩⟩
  have hQ₁ : Q (i, t₁) := ⟨rfl, 0, by simp [t₁, abs_of_pos hc, hcε]⟩
  have hQ₂ : Q (i, t₂) := ⟨rfl, 0, by simp [t₂, abs_of_pos hc, hcε]⟩
  have hcR : |c| < R := by rw [abs_of_pos hc]; linarith
  have hcR' : |(-c)| < R := by rwa [abs_neg]
  have hs₁ : M'.shadow i t₁ = ψ (κ (-c)) := by
    rw [hshin (k := 0) (by simp [t₁, abs_of_pos hc]; linarith)]; simp [t₁]
  have hs₂ : M'.shadow i t₂ = ψ (κ c) := by
    rw [hshin (k := 0) (by simp [t₂, abs_of_pos hc]; linarith)]; simp [t₂]
  have h₁₂ : ¬SameParam (i, t₁) ((i, t₂) : Fin M.numComponents × ℝ) := by
    rintro ⟨-, k, hk⟩
    have h0 : (0 : ℝ) < k := by simp only [t₁, t₂] at hk; linarith
    have h1 : (k : ℝ) < 1 := by simp only [t₁, t₂] at hk; linarith
    norm_cast at h0 h1
    omega
  have hvel : ∀ {j : Fin M.numComponents} {x : ℝ},
      (∀ᶠ y in 𝓝 x, M'.shadow j y = M.shadow j y) →
        M'.shadowVelocity j x = M.shadowVelocity j x := fun {j x} hev => by
    have hev' : M'.shadow j =ᶠ[𝓝 x] M.shadow j := hev
    have hmf := hev'.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 2)
    exact DFunLike.congr_fun hmf (1 : ℝ)
  -- an old double point is away from the kink and keeps its velocity
  have hnotQ : ∀ {p : Fin M.numComponents × ℝ}, M.IsDoublePoint p →
      ¬Q p ∧ M'.shadowVelocity p.1 p.2 = M.shadowVelocity p.1 p.2 := fun {p} hp => by
    have hno : ∀ k : ℤ, p.1 = i → ¬|p.2 + k - t₀| < 3 * ε := fun k hpi hk => by
      rw [abs_lt] at hk
      exact hfree (p.2 + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩
        (M.isDoublePoint_congr ⟨hpi, k, rfl⟩ hp)
    have hQp : ¬Q p := fun ⟨hpi, k, hk⟩ => hno k hpi (by linarith)
    refine ⟨hQp, ?_⟩
    rcases hsev hQp with ⟨hpi, k, hk⟩ | hev
    · exact absurd hk (hno k hpi)
    · exact hvel hev
  -- the sign of the crossing of the kink, in both orders
  have hpos := hψ.positive _ (hball hcR)
  have hsigns : LinearIndependent ℝ ![M'.shadowVelocity i t₁, M'.shadowVelocity i t₂] ∧
      (IsPositiveFrame (S.orientation.orient (M'.shadow i t₁))
          (planeFrame (M'.shadowVelocity i t₁) (M'.shadowVelocity i t₂)) ↔
        0 < (D (-c)).1 * (D c).2 - (D (-c)).2 * (D c).1) ∧
      (IsPositiveFrame (S.orientation.orient (M'.shadow i t₂))
          (planeFrame (M'.shadowVelocity i t₂) (M'.shadowVelocity i t₁)) ↔
        0 < (D c).1 * (D (-c)).2 - (D c).2 * (D (-c)).1) := by
    obtain ⟨hd₁, hv₁⟩ := hcur (x := t₁) (k := 0) (by simp [t₁, abs_of_pos hc]; linarith)
    obtain ⟨hd₂, hv₂⟩ := hcur (x := t₂) (k := 0) (by simp [t₂, abs_of_pos hc]; linarith)
    have e₁ : t₁ + ((0 : ℤ) : ℝ) - t₀ = -c := by simp [t₁]
    have e₂ : t₂ + ((0 : ℤ) : ℝ) - t₀ = c := by simp [t₂]
    rw [e₁] at hd₁
    rw [e₂] at hd₂
    have hdet : (D (-c)).1 * (D c).2 - (D (-c)).2 * (D c).1 ≠ 0 := fun h => by simp [h] at hsgn
    have hdet' : (D c).1 * (D (-c)).2 - (D c).2 * (D (-c)).1 ≠ 0 := fun h => hdet (by linarith)
    rw [hv₁, hv₂, hs₁, hs₂]
    have p₁ : IsPositiveMapAt ψ (κ (-c)) := hψ.positive _ (hball hcR')
    have p₂ : IsPositiveMapAt ψ (κ c) := hψ.positive _ (hball hcR)
    have A := isPositiveFrame_comp_plane (f := ψ) (t := t₁) (u := t₂)
      (γ := fun y => κ (y + ((0 : ℤ) : ℝ) - t₀)) (η := fun y => κ (y + ((0 : ℤ) : ℝ) - t₀))
      (e₁.symm ▸ hmd hcR') (e₁.symm ▸ hbij hcR') hd₁ hd₂ (by simp only [e₁, e₂, hκc]) hdet
    have B := isPositiveFrame_comp_plane (f := ψ) (t := t₂) (u := t₁)
      (γ := fun y => κ (y + ((0 : ℤ) : ℝ) - t₀)) (η := fun y => κ (y + ((0 : ℤ) : ℝ) - t₀))
      (e₂.symm ▸ hmd hcR) (e₂.symm ▸ hbij hcR) hd₂ hd₁ (by simp only [e₁, e₂, hκc]) hdet'
    simp only [e₁, e₂] at A B
    exact ⟨A.1, A.2.trans (iff_true_left p₁), B.2.trans (iff_true_left p₂)⟩
  have hgen' : M'.IsGeneric := by
    refine ⟨fun j x => ?_, fun p q s hp hq hs hpq hps => ?_, fun p q hp hq hne hpq => ?_⟩
    · by_cases hin : j = i ∧ ∃ k : ℤ, |x + k - t₀| < 3 * ε
      · obtain ⟨hji, k, hk⟩ := hin
        obtain ⟨hd, hv⟩ := hcur hk
        have hR' : |x + k - t₀| < R := by linarith
        rw [hji, hv, curveVelocity_comp_plane (γ := fun y => κ (y + k - t₀)) (t := x) (hmd hR') hd]
        exact fun h0 => hD _ ((hbij hR').injective (h0.trans (map_zero _).symm))
      · rcases hsev (p := (j, x))
          (fun hq => hin ⟨hq.1, hq.2.imp fun k hk => by linarith⟩) with h | h
        · exact absurd h hin
        · rw [hvel h]
          exact hgen.immersed j x
    · by_contra! hne
      obtain ⟨hpq', hps', hqs'⟩ := hne
      have hd : ∀ {y z : Fin M.numComponents × ℝ}, y.2 ∈ Ico (0 : ℝ) 1 → z.2 ∈ Ico (0 : ℝ) 1 →
          y ≠ z → ¬SameParam y z := fun hy hz h he => h (M.eq_of_sameParam_of_mem hy hz he)
      by_cases hQp : Q p
      · have hQq : Q q := by_contra fun h => hQold hQp h hpq.symm
        have hQs : Q s := by_contra fun h => hQold hQp h hps.symm
        rcases hQmeet hQp hQq hpq (hd hp hq hpq') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hQmeet hQp hQs hps (hd hp hs hps') with ⟨h3, h4⟩ | ⟨h3, h4⟩
        exacts [hd hq hs hqs' (h2.symm.trans h4), h₁₂ (h1.trans h3.symm),
          h₁₂ (h3.trans h1.symm), hd hq hs hqs' (h2.symm.trans h4)]
      · have hQq : ¬Q q := fun h => hQold h hQp hpq
        have hQs : ¬Q s := fun h => hQold h hQp hps
        rw [hsold hQp, hsold hQq] at hpq
        rw [hsold hQp, hsold hQs] at hps
        rcases hgen.double p q s hp hq hs hpq hps with h | h | h
        exacts [hpq' h, hps' h, hqs' h]
    · have hne' : ¬SameParam p q := fun he => hne (M.eq_of_sameParam_of_mem hp hq he)
      by_cases hQp : Q p
      · have hQq : Q q := by_contra fun h => hQold hQp h hpq.symm
        rcases hQmeet hQp hQq hpq hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← M'.shadowVelocity_eq_of_sameParam h1, ← M'.shadowVelocity_eq_of_sameParam h2]
          exact hsigns.1
        · rw [← M'.shadowVelocity_eq_of_sameParam h1, ← M'.shadowVelocity_eq_of_sameParam h2]
          exact LinearIndependent.pair_symm_iff.1 hsigns.1
      · have hQq : ¬Q q := fun h => hQold h hQp hpq
        rw [hsold hQp, hsold hQq] at hpq
        rw [(hnotQ (M.isDoublePoint_of_shadow_eq hpq.symm fun h => hne' h.symm)).2,
          (hnotQ (M.isDoublePoint_of_shadow_eq hpq hne')).2]
        exact hgen.transverse p q hp hq hne hpq
  -- the diagram
  let w : Fin H.numArrows × Bool → Fin M.numComponents × ℝ := fun y =>
    if hy : y.1 = a then (i, if y.2 = b then t₁ else t₂)
    else v (((he y.1).2 hy).choose, y.2)
  have hw : ∀ x, w (Prod.map e id x) = v x := fun ⟨k, d⟩ => by
    have hk : e k ≠ a := (he _).1 ⟨k, rfl⟩
    simp [w, hk]
  have hwa : w (a, b) = (i, t₁) := by simp [w]
  have hwa' : w (a, !b) = (i, t₂) := by simp [w]
  have hvd : ∀ x, M.IsDoublePoint (v x) := fun x =>
    (hdouble _).2 ⟨x, rfl, 0, by simp⟩
  refine ⟨M', hiso, GaussDiagram.isGaussDiagramOf_iff_followsParameters.2
    ⟨hgen', w, hins w t₁ t₂ hw hwa hwa' (by linarith) (by linarith) (by linarith),
      fun p => ⟨fun hd => ?_, ?_⟩, fun k => ?_⟩⟩
  · obtain ⟨q, -, hne, he⟩ := hd
    by_cases hQp : Q p
    · have hQq : Q q := by_contra fun h => hQold hQp h he
      rcases hQmeet hQp hQq he.symm (fun h => hne ⟨h.symm.1, h.symm.2⟩) with ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨(a, b), hwa.symm ▸ h⟩, ⟨(a, !b), hwa'.symm ▸ h⟩]
    · have hQq : ¬Q q := fun h => hQold h hQp he.symm
      rw [hsold hQp, hsold hQq] at he
      obtain ⟨x, hx⟩ := (hdouble p).1 (M.isDoublePoint_of_shadow_eq he hne)
      exact ⟨Prod.map e id x, (hw x).symm ▸ hx⟩
  · rintro ⟨⟨k, d⟩, hx⟩
    refine M'.isDoublePoint_congr hx ?_
    by_cases hk : k = a
    · subst hk
      rcases Bool.eq_or_eq_not d b with rfl | rfl
      · rw [hwa]
        exact M'.isDoublePoint_of_shadow_eq (q := (i, t₂))
          (show M'.shadow i t₂ = M'.shadow i t₁ by rw [hs₁, hs₂, hκc]) fun h => h₁₂ h.symm
      · rw [hwa']
        exact M'.isDoublePoint_of_shadow_eq (q := (i, t₁))
          (show M'.shadow i t₁ = M'.shadow i t₂ by rw [hs₁, hs₂, hκc]) h₁₂
    · obtain ⟨x, rfl⟩ := (he k).2 hk
      rw [show ((e x, d) : Fin H.numArrows × Bool) = Prod.map e id (x, d) from rfl, hw]
      obtain ⟨q, hq, hne, hqe⟩ := hvd (x, d)
      have hqd : M.IsDoublePoint q :=
        M.isDoublePoint_of_shadow_eq hqe.symm fun h => hne ⟨h.symm.1, h.symm.2⟩
      refine ⟨q, hq, hne, ?_⟩
      rw [hsold (hnotQ hqd).1, hsold (hnotQ (hvd (x, d))).1, hqe]
  · by_cases hk : k = a
    · subst hk
      have hup := hγup t₁ ⟨by linarith, by linarith⟩ t₂ ⟨by linarith, by linarith⟩ (by linarith)
      have hsw : M'.shadow i t₁ = M'.shadow i t₂ := by rw [hs₁, hs₂, hκc]
      obtain ⟨-, hs12, hs21⟩ := hsigns
      cases b
      · simp only [Bool.not_false] at hwa'
        rw [hwa, hwa']
        simp only [Bool.not_false, ↓reduceIte] at hup
        refine ⟨hsw.symm, hup, ?_⟩
        rw [hs21]
        rcases hb : H.isPositive k <;> simp [hb] at hsgn ⊢ <;> linarith
      · simp only [Bool.not_true] at hwa'
        rw [hwa, hwa']
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hup
        refine ⟨hsw, hup, ?_⟩
        rw [hs12]
        rcases hb : H.isPositive k <;> simp [hb] at hsgn ⊢ <;> linarith
    · obtain ⟨x, rfl⟩ := (he k).2 hk
      rw [show ((e x, true) : Fin H.numArrows × Bool) = Prod.map e id (x, true) from rfl,
        show ((e x, false) : Fin H.numArrows × Bool) = Prod.map e id (x, false) from rfl, hw, hw]
      obtain ⟨h1, h2, h3⟩ := harr x
      obtain ⟨hQt, hVt⟩ := hnotQ (hvd (x, true))
      obtain ⟨hQf, hVf⟩ := hnotQ (hvd (x, false))
      have hfar : ∀ d, (v (x, d)).1 = i → ∀ m : ℤ,
          (v (x, d)).2 + m ∉ Icc (t₀ - 3 * ε) (t₀ + 3 * ε) := fun d hd m hm =>
        hfree _ ⟨by linarith [hm.1], by linarith [hm.2]⟩
          (M.isDoublePoint_congr ⟨hd, m, rfl⟩ (hvd (x, d)))
      rw [hsold hQt, hsold hQf, hVt, hVf, ← hsign x]
      exact ⟨h1, (hγout _ _ _ _ (hfar false) (hfar true)).2 h2, h3⟩

end Canon
