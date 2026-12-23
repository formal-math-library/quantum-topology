/-
A vertex with straight edges to the wall in negative order.
-/
import Canon.Lemmas.Skein.SLnCut.VertexTurns

/-!
# A vertex with edges to the wall

Edges fanning out of a vertex straight to the wall.  When their ends are in negative order, the
web is isotopic to one with edges along nested turns, so it has the value of the vertex relation.

## Main definitions

* `Skein.WallTangle.rayCurve`: edges to the wall with a common profile.
* `Skein.WallTangle.spreadStar`: edges that are level next to the wall.

## Main results

* `Skein.WallTangle.isFan_ray`: rays form a fan.
* `Skein.WallTangle.IsBase.mk_plug_spread_neg`: the value in negative order.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n m : ℕ}

/-- The edge to the wall from the point `(c, y₀)` with the profile `φ`, spreading by `D` and with
the height `H`. -/
def rayCurve (c y₀ D : ℝ) (φ H : ℝ → ℝ) (u : ℝ) : ModelVec :=
  (!₂[c * (1 - u), y₀ + D * φ u], H u)

/-- Rays depend smoothly on smooth parameters. -/
theorem contDiff_ray {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {C Y D F H U : P → ℝ}
    (hC : ContDiff ℝ ∞ C) (hY : ContDiff ℝ ∞ Y) (hD : ContDiff ℝ ∞ D) (hF : ContDiff ℝ ∞ F)
    (hH : ContDiff ℝ ∞ H) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ fun p => ((!₂[C p * (1 - U p), Y p + D p * F p], H p) : ModelVec) := by
  refine ContDiff.prodMk ?_ hH
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hC.mul (contDiff_const.sub hU)
  · exact hY.add (hD.mul hF)

/-- The velocity of a ray. -/
theorem hasDerivAt_ray {c y₀ D : ℝ} {φ H : ℝ → ℝ} {u : ℝ} (hφ : DifferentiableAt ℝ φ u)
    (hH : DifferentiableAt ℝ H u) :
    HasDerivAt (rayCurve c y₀ D φ H) ((!₂[-c, D * deriv φ u], deriv H u) : ModelVec) u := by
  refine HasDerivAt.prodMk ?_ hH.hasDerivAt
  have h : HasDerivAt (fun u => ![c * (1 - u), y₀ + D * φ u]) ![-c, D * deriv φ u] u :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(((hasDerivAt_id u).const_sub 1).const_mul c).congr_deriv (by simp),
        (hφ.hasDerivAt.const_mul D).const_add y₀⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt u h

/-- **Edges with a common profile and different spreads form a fan.** -/
theorem isFan_ray {c y₀ : ℝ} {D : Fin m → ℝ} {φ : ℝ → ℝ} {H : Fin m → ℝ → ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 3) (hD : Function.Injective D) (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    (hφpos : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < φ u) (hφd : deriv φ 0 ≠ 0)
    (hH : ∀ a, ContDiff ℝ ∞ (H a)) (hH0 : ∀ a a', H a 0 = H a' 0)
    (hH1 : Function.Injective fun a => H a 1)
    (hy : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, |y₀ + D a * φ u| ≤ 3)
    (hh : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, |H a u| ≤ 3) :
    IsFan (fun a => rayCurve c y₀ (D a) φ (H a))
      (fun a u => ((!₂[-c, D a * deriv φ u], deriv (H a) u) : ModelVec)) where
  deriv a u := hasDerivAt_ray (hφ.differentiable (by simp) u) ((hH a).differentiable (by simp) u)
  smooth a := contDiff_ray contDiff_const contDiff_const contDiff_const hφ (hH a) contDiff_id
  common a a' := by simp [rayCurve, hφ0, hH0 a a']
  pos a u hu := mul_pos hc.1 (sub_pos.2 hu.2)
  wall a := show c * (1 - 1) = 0 by ring
  mem_box a u hu := by
    refine ⟨mul_nonneg hc.1.le (sub_nonneg.2 hu.2), fun l => ?_, hh a u hu⟩
    fin_cases l
    · show |c * (1 - u)| ≤ 3
      rw [abs_of_nonneg (mul_nonneg hc.1.le (sub_nonneg.2 hu.2))]
      nlinarith [hc.1, hc.2, hu.1]
    · exact hy a u hu
  velocity a u _ h := hc.1.ne' (neg_eq_zero.1 (congrArg (fun z => z 0) h))
  injective a a' u hu u' _ he := by
    have hx : c * (1 - u) = c * (1 - u') := congrArg (fun z => z.1 0) he
    obtain rfl : u = u' := by linarith [mul_left_cancel₀ hc.1.ne' hx]
    rcases hu.1.lt_or_eq with hpos | hz
    · have hY : y₀ + D a * φ u = y₀ + D a' * φ u := congrArg (fun z => z.1 1) he
      exact .inl ⟨hD (mul_right_cancel₀ (hφpos u ⟨hpos, hu.2⟩).ne' (add_left_cancel hY)), rfl⟩
    · exact .inr ⟨hz.symm, hz.symm⟩
  rays a a' hne r _ h := by
    have h1 : -c = r * -c := congrArg (fun z => z 0) h
    have h2 : D a' * deriv φ 0 = r * (D a * deriv φ 0) := congrArg (fun z => z 1) h
    obtain rfl : r = 1 := mul_right_cancel₀ (neg_ne_zero.2 hc.1.ne') (by rw [one_mul, ← h1])
    exact hne (hD (mul_right_cancel₀ hφd (by linarith)))
  height := hH1

/-- The heights of edges that are level next to the wall. -/
def spreadProfile (u : ℝ) : ℝ :=
  smoothTransition (5 / 2 - 12 * (1 - u))

/-- The spreading profile is smooth. -/
theorem contDiff_spreadProfile : ContDiff ℝ ∞ spreadProfile :=
  smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The spreading profile starts at zero. -/
theorem spreadProfile_zero : spreadProfile 0 = 0 :=
  smoothTransition.zero_of_nonpos (by norm_num)

/-- The spreading profile ends at one. -/
theorem spreadProfile_one : spreadProfile 1 = 1 :=
  smoothTransition.one_of_one_le (by norm_num)

/-- The spreading profile takes values in the unit interval. -/
theorem spreadProfile_mem (u : ℝ) : spreadProfile u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The edge `a` of `Skein.WallTangle.spreadStar`. -/
def spreadCurve (n : ℕ) (h : Fin n → ℝ) (a : Fin n) : ℝ → ModelVec :=
  rayCurve 1 0 (-strandPos n a) (fun u => fan (2 * u)) fun u => h a * spreadProfile u

/-- Edges from a vertex that end on the wall at the heights `h`, level next to it, with the states
`st`. -/
def spreadStar (n : ℕ) (b : Bool) (h : Fin n → ℝ) (st : Fin n → Fin n) : Data n 0 n :=
  bandTangle b (spreadCurve n h) st st

/-- The rescaled profile at a vertex is smooth. -/
theorem contDiff_fan_mul (k : ℝ) : ContDiff ℝ ∞ fun u => fan (k * u) :=
  contDiff_fan.comp (contDiff_const.mul contDiff_id)

/-- The rescaled profile has velocity `k` at the vertex. -/
theorem deriv_fan_mul (k : ℝ) : deriv (fun u => fan (k * u)) 0 = k := by
  have h : HasDerivAt fan 1 (k * 0) := by rw [mul_zero]; exact hasDerivAt_fan_zero
  exact ((h.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul k)).congr_deriv (by ring)).deriv

/-- The reversed positions of the strands, shrunk, stay within `[-1, 1]`. -/
theorem abs_neg_strandPos_mul_le (a : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |-strandPos n a * x| ≤ 1 := by
  rw [abs_mul, abs_neg, abs_of_nonneg hx.1]
  exact mul_le_one₀ (abs_strandPos_lt_one a).le hx.1 hx.2

/-- The spread star with distinct bounded heights is a tangle. -/
theorem isTangle_spreadStar {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {b : Bool} {h : Fin n → ℝ}
    (hh : ∀ a, |h a| ≤ 3) (hinj : Function.Injective h) (st : Fin n → Fin n) :
    IsTangle side line (spreadStar n b h st) := by
  refine (isFan_ray ⟨one_pos, by norm_num⟩ (neg_injective.comp (strandPos_injective n))
    (contDiff_fan_mul 2) (by simp [fan_zero]) (fun u hu => fan_pos (by linarith [hu.1]))
    (by rw [deriv_fan_mul]; norm_num) (fun a => contDiff_const.mul contDiff_spreadProfile)
    (fun a a' => by simp [spreadProfile_zero]) (by simpa [spreadProfile_one] using hinj)
    (fun a u hu => ?_) fun a u _ => ?_).isTangle
  · rw [zero_add]
    exact (abs_neg_strandPos_mul_le a (fan_mem (by linarith [hu.1]))).trans (by norm_num)
  · obtain ⟨p0, p1⟩ := spreadProfile_mem u
    rw [abs_mul, abs_of_nonneg p0]
    exact (mul_le_of_le_one_right (abs_nonneg _) p1).trans (hh a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ} {line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- Fans with the same edges give the same web. -/
theorem IsBase.plug_band_eq (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    {b : Bool} {g g' h h' : Fin n → ℝ → ModelVec} {sA sB : Fin n → Fin n} (hg : IsFan g g')
    (hh : IsFan h h') (heq : ∀ a, EqOn (g a) (h a) (Icc 0 1))
    (hT : IsTangle (fun i => (loc i).2) line (bandTangle b g sA sB))
    (hT' : IsTangle (fun i => (loc i).2) line (bandTangle b h sA sB)) :
    hB.plug s hT = hB.plug s hT' := by
  have hf : frames (bandTangle b g sA sB) = frames (bandTangle b h sA sB) := by
    rw [frames_band hg.deriv fun a u hu => hg.zero_le a hu,
      frames_band hh.deriv fun a u hu => hh.zero_le a hu]
    refine iUnion_congr fun a => iUnion₂_congr fun u hu => ?_
    rw [heq a hu, (uniqueDiffOn_Icc one_pos u hu).eq_deriv _ (hg.deriv a u).hasDerivWithinAt
      ((hh.deriv a u).hasDerivWithinAt.congr (fun x hx => heq a hx) (heq a hu))]
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · show webFrames c _ = webFrames c _
    rw [hB.webFrames_plug hT, hB.webFrames_plug hT', hf]
  · show webVertices _ = webVertices _
    rw [hB.webVertices_plug hT, hB.webVertices_plug hT']
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [vertices]
    · have : NeZero n := ⟨hn.ne'⟩
      rw [hg.vertices_band, hh.vertices_band, heq 0 (left_mem_Icc.2 zero_le_one)]
  · show webStates _ _ l = webStates _ _ l
    rw [hB.webStates_plug hT, hB.webStates_plug hT', hg.states_band, hh.states_band]
    simp only [fun a => heq a (right_mem_Icc.2 (zero_le_one' ℝ))]

/-- **A vertex with edges to the wall in negative order.** -/
theorem IsBase.mk_plug_spread_neg (hB : IsBase o ψ f n c e loc δ line) (hn : 0 < n)
    (s : Fin nE → Bool → Fin n) (b : Bool) (st : Fin n → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line (spreadStar n b (fun a => -strandPos n a) st))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∑ σ : Equiv.Perm (Fin n), vertexWeight v σ * ∏ a, capWeight v (σ (Fin.rev a)) (st a)) •
        StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  set sd : Fin 0 → Bool := fun i => (loc i).2
  have hE : IsTangle sd line
      (bandTangle b (fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u)) st st) :=
    (isFan_vertexCurve ⟨le_rfl, by norm_num⟩).isTangle
  -- move the vertex along the turns
  let G₁ : ℝ → Fin n → ℝ → ModelVec := fun r a u =>
    vertexCurve n ((1 - r) * (-11 / 8) + r * 1) a (uTime ((1 - r) * (-11 / 8) + r * 1) u)
  have hG₁ : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle sd line (bandTangle b (G₁ r) st st) := fun r hr =>
    (isFan_vertexCurve ⟨by linarith [hr.1], by linarith [hr.2]⟩).isTangle
  have hG₁s : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G₁ p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 1) := fun a =>
    (contDiff_vertexCurve (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const))
      ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).add ((contDiff_const.sub
          (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
            (contDiff_fst.mul contDiff_const))).mul contDiff_snd)) a).contDiffOn
  have hM : IsTangle sd line
      (bandTangle b (fun a u => vertexCurve n 1 a (uTime 1 u)) st st) :=
    (isFan_vertexCurve ⟨by norm_num, le_rfl⟩).isTangle
  -- then straighten the edges
  let φ : ℝ → ℝ → ℝ := fun r u => (1 - r) / 8 * fan (4 * u) + r * fan (2 * u)
  let K : ℝ → Fin n → ℝ → ℝ := fun r a u =>
    (1 - r) * (-1 + (1 + (1 - strandPos n a / 8 * fan (4 * u))) * endProfile (1 + u / 2)) +
      r * (-strandPos n a * spreadProfile u)
  let G₂ : ℝ → Fin n → ℝ → ModelVec := fun r a =>
    rayCurve ((1 + r) / 2) (1 - r) (-strandPos n a) (φ r) (K r a)
  have hφ : ∀ r, ContDiff ℝ ∞ (φ r) := fun r =>
    (contDiff_const.mul (contDiff_fan_mul 4)).add (contDiff_const.mul (contDiff_fan_mul 2))
  have hG₂f : ∀ r ∈ Icc (0 : ℝ) 1, IsFan (G₂ r) fun a u =>
      ((!₂[-((1 + r) / 2), -strandPos n a * deriv (φ r) u], deriv (K r a) u) : ModelVec) := by
    intro r hr
    refine isFan_ray ⟨by linarith [hr.1], by linarith [hr.2]⟩
      (neg_injective.comp (strandPos_injective n)) (hφ r) (by simp [φ, fan_zero]) (fun u hu => ?_)
      ?_ (fun a => ?_) (fun a a' => ?_) ?_ (fun a u hu => ?_) (fun a u hu => ?_)
    · have h4 := fan_pos (show 0 < 4 * u by linarith [hu.1])
      have h2 := fan_pos (show 0 < 2 * u by linarith [hu.1])
      show 0 < (1 - r) / 8 * fan (4 * u) + r * fan (2 * u)
      rcases hr.2.lt_or_eq with h | rfl
      · nlinarith [hr.1]
      · linarith
    · rw [show deriv (φ r) 0 = (1 - r) / 8 * 4 + r * 2 from ?_]
      · linarith [hr.1]
      have hd : ∀ k : ℝ, HasDerivAt (fun u => fan (k * u)) k 0 := fun k =>
        ((contDiff_fan_mul k).differentiable (by simp) 0).hasDerivAt.congr_deriv (deriv_fan_mul k)
      exact (((hd 4).const_mul ((1 - r) / 8)).add ((hd 2).const_mul r)).deriv
    · exact (contDiff_const.mul (contDiff_const.add ((contDiff_const.add (contDiff_const.sub
        (contDiff_const.mul (contDiff_fan_mul 4)))).mul (contDiff_endProfile.comp
          (contDiff_const.add (contDiff_id.div_const 2)))))).add
        (contDiff_const.mul (contDiff_const.mul contDiff_spreadProfile))
    · simp [K, fan_zero, spreadProfile_zero, endProfile_of_le (show (1 : ℝ) ≤ 19 / 16 by norm_num)]
    · intro a a' h
      simp only [K, spreadProfile_one, fan_of_one_le (show (1 : ℝ) ≤ 4 * 1 by norm_num),
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, endProfile_end] at h
      refine strandPos_injective n ?_
      have h' : (strandPos n a - strandPos n a') * ((1 - r) / 8 + r) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h' with e | e <;> linarith [hr.1, hr.2]
    · obtain ⟨a0, a1⟩ := fan_mem (show 0 ≤ 4 * u by linarith [hu.1])
      obtain ⟨b0, b1⟩ := fan_mem (show 0 ≤ 2 * u by linarith [hu.1])
      have hm : φ r u ∈ Icc (0 : ℝ) 1 := by
        show (1 - r) / 8 * fan (4 * u) + r * fan (2 * u) ∈ Icc (0 : ℝ) 1
        rw [mem_Icc]
        constructor <;> nlinarith [hr.1, hr.2]
      refine (abs_add_le _ _).trans ?_
      have := abs_neg_strandPos_mul_le a hm
      rw [abs_of_nonneg (show 0 ≤ 1 - r by linarith [hr.2])]
      linarith [hr.1]
    · obtain ⟨e0, e1⟩ := endProfile_mem (1 + u / 2)
      obtain ⟨q0, q1⟩ := abs_le.1 ((abs_neg_strandPos_mul_le a (spreadProfile_mem u)))
      obtain ⟨p0, p1⟩ := abs_le.1
        (abs_neg_strandPos_mul_le a (fan_mem (show 0 ≤ 4 * u by linarith [hu.1])))
      refine abs_interp_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hr <;>
        nlinarith
  have hG₂ : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle sd line (bandTangle b (G₂ r) st st) :=
    fun r hr => (hG₂f r hr).isTangle
  have hG₂s : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G₂ p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    intro a
    have hF : ∀ k : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => fan (k * p.2) := fun k =>
      (contDiff_fan_mul k).comp contDiff_snd
    exact (contDiff_ray ((contDiff_const.add contDiff_fst).div_const 2)
      (contDiff_const.sub contDiff_fst) contDiff_const
      ((((contDiff_const.sub contDiff_fst).div_const 8).mul (hF 4)).add (contDiff_fst.mul (hF 2)))
      (((contDiff_const.sub contDiff_fst).mul (contDiff_const.add ((contDiff_const.add
        (contDiff_const.sub (contDiff_const.mul (hF 4)))).mul (contDiff_endProfile.comp
          (contDiff_const.add (contDiff_snd.div_const 2)))))).add
        (contDiff_fst.mul (contDiff_const.mul (contDiff_spreadProfile.comp contDiff_snd))))
      contDiff_snd).contDiffOn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have heq : ∀ a : Fin n, EqOn (fun u => vertexCurve n 1 a (uTime 1 u)) (G₂ 0 a) (Icc 0 1) := by
    intro a u hu
    have ht : uTime 1 u = 1 + u / 2 := by rw [uTime]; ring
    have ht1 : (1 : ℝ) ≤ 1 + u / 2 := by linarith [hu.1]
    have hW : fanSize n 1 a (1 + u / 2) = 1 - strandPos n a / 8 * fan (4 * u) := by
      rw [fanSize, show 8 * (1 + u / 2 - 1) = 4 * u by ring]
    show vertexCurve n 1 a (uTime 1 u) = G₂ 0 a u
    refine Prod.ext ?_ ?_
    · ext l
      fin_cases l
      · show uX 0 (fanSize n 1 a (uTime 1 u)) (uTime 1 u) = (1 + 0) / 2 * (1 - u)
        rw [ht, uX_of_abs_ge (ht1.trans (le_abs_self _)), turnX_eq_of_ge ht1]
        ring
      · show fanSize n 1 a (uTime 1 u) * uY (uTime 1 u) =
          1 - 0 + -strandPos n a * ((1 - 0) / 8 * fan (4 * u) + 0 * fan (2 * u))
        rw [ht, uY_of_ge ht1, hW]
        ring
    · show fanHeight n 1 a (uTime 1 u) =
        (1 - 0) * (-1 + (1 + (1 - strandPos n a / 8 * fan (4 * u))) * endProfile (1 + u / 2)) +
          0 * (-strandPos n a * spreadProfile u)
      rw [ht, fanHeight, hW]
      ring
  refine (hB.mk_plug_band_congr s hG₂ hG₂s (g₀ := G₂ 0)
    (g₁ := spreadCurve n fun a => -strandPos n a)
    rfl (funext fun a => ?_) (hG₂ 0 h01) hT).symm.trans ?_
  · simp [G₂, φ, K, spreadCurve]
  rw [← hB.plug_band_eq s (isFan_vertexCurve ⟨by norm_num, le_rfl⟩) (hG₂f 0 h01) heq hM
    (hG₂ 0 h01), ← hB.mk_plug_band_congr s hG₁ hG₁s
      (g₀ := fun a u => vertexCurve n (-11 / 8) a (uTime (-11 / 8) u)) (by simp [G₁]) (by simp [G₁])
      hE hM, hB.mk_plug_vertexCurve hn s b st st hE h₀]

end WallTangle

end Skein
