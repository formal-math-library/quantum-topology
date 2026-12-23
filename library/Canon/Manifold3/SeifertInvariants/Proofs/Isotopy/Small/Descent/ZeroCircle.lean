/-
A top circle that misses the dividing circle and does not separate is met at each turn.
-/
import Canon.Lemmas.Jordan.SimpleLoopPeriod
import Canon.Lemmas.Jordan.TorusCrossings
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ZeroPieces

/-!
# A zero circle

The circle of a top disc that misses the dividing circle lies in one part. If it does not separate
the level, it is an essential simple loop of the torus of that part, and having winding zero it
runs once along the vector `(β, -α)`. So a piece of winding `n` in the part meets it `|n|` times at
least.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_circle_of_disjoint`
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- The point of the torus over a point of the plane. -/
private def torusExp (z : ℂ) : Circle × Circle :=
  (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))

namespace LevelFrame

variable {L A A' D F : Set M} {α β : Fin 3 → ℤ} (Φ : LevelFrame L A A' D F α β)

/-- For each part there is the other one, which with it makes up the top side, along the
dividing disc. -/
theorem exists_other_part {i : Fin 3} (hi : i ≠ 0) : ∃ j : Fin 3, IsClosed (Φ.part j) ∧
    Φ.part i ∪ Φ.part j = A' ∧ Φ.part i ∩ Φ.part j = A' ∩ F := by
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨2, Φ.isClosed_part 2 (by decide), Φ.union_part, Φ.inter_part⟩
  · exact ⟨1, Φ.isClosed_part 1 (by decide), by rw [union_comm]; exact Φ.union_part,
      by rw [inter_comm]; exact Φ.inter_part⟩

/-- An injective circle in a part off the dividing disc whose image in the torus of the part is
null homotopic separates the level. -/
theorem not_isPreconnected_of_nullhomotopic {i : Fin 3} (hi : i ≠ 0) (hL : IsClosed L)
    {G : M → Circle × Circle} (hG : ContinuousOn G (Φ.part i ∩ L))
    (hG1 : ∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F) (hGi : InjOn G ((Φ.part i ∩ L) \ F))
    (hGu : G '' (Φ.part i ∩ L) = univ) {c : C(Circle, M)} (hc : Injective c)
    (hmem : ∀ z, c z ∈ (Φ.part i ∩ L) \ F) {δ : C(Circle, Circle × Circle)}
    (hδ : ∀ z, δ z = G (c z)) (hnull : δ.Nullhomotopic) : ¬IsPreconnected (L \ range c) := by
  have hemb : IsEmbedding δ := (δ.continuous.isClosedEmbedding fun z w h => hc
    (hGi (hmem z) (hmem w) ((hδ z).symm.trans (h.trans (hδ w))))).isEmbedding
  have hbd := (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hemb).2
    (Torus.loopClass_eq_zero_iff.2 hnull)
  have hsep := hbd.not_isPreconnected_compl_torus
  obtain ⟨j, hj, hun, hint⟩ := Φ.exists_other_part hi
  -- the two sides in the torus, the puncture in the second
  have h1 : (1 : Circle × Circle) ∈ (range δ)ᶜ := by
    rintro ⟨z, hz⟩
    exact (hmem z).2 ((hG1 _ (hmem z).1).1 (by rw [← hδ, hz]))
  obtain ⟨U, V, hU, hV, hcov, hUne, h1V, hUV⟩ : ∃ U V : Set (Circle × Circle), IsOpen U ∧
      IsOpen V ∧ (range δ)ᶜ ⊆ U ∪ V ∧ ((range δ)ᶜ ∩ U).Nonempty ∧ (1 : Circle × Circle) ∈ V ∧
      ¬((range δ)ᶜ ∩ (U ∩ V)).Nonempty := by
    obtain ⟨U, V, hU, hV, hcov, hu, hv, huv⟩ : ∃ U V : Set (Circle × Circle), IsOpen U ∧
        IsOpen V ∧ (range δ)ᶜ ⊆ U ∪ V ∧ ((range δ)ᶜ ∩ U).Nonempty ∧
        ((range δ)ᶜ ∩ V).Nonempty ∧ ¬((range δ)ᶜ ∩ (U ∩ V)).Nonempty := by
      by_contra hcon
      refine hsep fun U V hU hV h h' h'' => by_contra fun hn => hcon ⟨U, V, hU, hV, h, h', h'', hn⟩
    rcases hcov h1 with h | h
    · exact ⟨V, U, hV, hU, by rwa [union_comm], hv, h, by rwa [inter_comm V]⟩
    · exact ⟨U, V, hU, hV, hcov, hu, h, huv⟩
  have hP : IsClosed (Φ.part i ∩ L) := (Φ.isClosed_part i hi).inter hL
  intro hpre
  -- a point of the part off the circle goes off the image
  have hoff : ∀ x ∈ Φ.part i ∩ L, x ∉ range c → G x ∈ (range δ)ᶜ := by
    rintro x hx hxc ⟨z, hz⟩
    rw [hδ] at hz
    have hxF : x ∉ F := fun h => (hmem z).2 ((hG1 _ (hmem z).1).1 (hz.trans ((hG1 x hx).2 h)))
    exact hxc ⟨z, hGi (hmem z) ⟨hx, hxF⟩ hz⟩
  have hpull : ∀ y ∈ (range δ)ᶜ, ∃ x ∈ Φ.part i ∩ L, x ∈ L \ range c ∧ G x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hGu.ge (mem_univ y)
    exact ⟨x, hx, ⟨hx.2, fun ⟨z, hz⟩ => hy ⟨z, by rw [hδ, hz]⟩⟩, rfl⟩
  obtain ⟨x, ⟨-, hxc⟩, ⟨hxP, hxV⟩, hx2⟩ := isPreconnected_closed_iff.1 hpre
    ((Φ.part i ∩ L) ∩ G ⁻¹' Vᶜ) ((Φ.part j ∩ L) ∪ ((Φ.part i ∩ L) ∩ G ⁻¹' Uᶜ))
    (hG.preimage_isClosed_of_isClosed hP hV.isClosed_compl)
    ((hj.inter hL).union (hG.preimage_isClosed_of_isClosed hP hU.isClosed_compl))
    (fun x hx => by
      rcases hun.ge (Φ.level_subset hx.1).2 with h | h
      · by_cases hVx : G x ∈ V
        · exact Or.inr (Or.inr ⟨⟨h, hx.1⟩, fun hUx => hUV ⟨_, hoff x ⟨h, hx.1⟩ hx.2, hUx, hVx⟩⟩)
        · exact Or.inl ⟨⟨h, hx.1⟩, hVx⟩
      · exact Or.inr (Or.inl ⟨h, hx.1⟩))
    (by
      obtain ⟨u, hu, huU⟩ := hUne
      obtain ⟨x, hx, hxc, rfl⟩ := hpull u hu
      exact ⟨x, hxc, hx, fun hV => hUV ⟨_, hu, huU, hV⟩⟩)
    (by
      obtain ⟨x, hx, hxc, hx1⟩ := hpull 1 h1
      exact ⟨x, hxc, Or.inr ⟨hx, fun hU => hUV ⟨_, h1, by rwa [← hx1], h1V⟩⟩⟩)
  rcases hx2 with hxj | ⟨-, hxU⟩
  · refine hxV ?_
    rw [(hG1 x hxP).2 (hint.le ⟨hxP.1, hxj.1⟩).2]
    exact h1V
  · exact (hcov (hoff x hxP hxc)).elim hxU hxV

/-- **A circle of winding zero is met often.** An injective circle in a part off the dividing disc
that does not separate the level and bounds a disc in the top side is met at least `|n|` times by
every piece of turning `n` in that part. -/
theorem natAbs_turning_le_encard_inter_range {i : Fin 3} (hi : i ≠ 0) (hL : IsClosed L)
    {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ}
    (hW : ContinuousOn W (Φ.part i)) (hW1 : ∀ x ∈ Φ.part i ∩ F, W x = 1)
    (hG : ContinuousOn G (Φ.part i ∩ L)) (hG1 : ∀ x ∈ Φ.part i ∩ L, G x = 1 ↔ x ∈ F)
    (hGi : InjOn G ((Φ.part i ∩ L) \ F)) (hGu : G '' (Φ.part i ∩ L) = univ)
    (hR : ContinuousOn R (Φ.part i ∩ L)) (hR0 : ∀ x ∈ Φ.part i ∩ F ∩ L, R x = 0)
    (hWR : ∀ x ∈ Φ.part i ∩ L,
      W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i)
    (hcop : IsCoprime (α i) (β i)) {f : C(closedBall (0 : ℂ) 1, M)} (hf : ∀ z, f z ∈ A')
    (hfi : Injective (f ∘ Circle.toClosedBall))
    (hmem : ∀ z, f (Circle.toClosedBall z) ∈ (Φ.part i ∩ L) \ F)
    (hns : IsPreconnected (L \ range (f ∘ Circle.toClosedBall))) {γ : ℝ → M}
    (hγ : Continuous γ) {t₁ t₂ : ℝ} (hp : Φ.IsPiece γ i t₁ t₂) (hinj : InjOn γ (Ioo t₁ t₂))
    {n : ℤ} (hn : HasWinding W γ t₁ t₂ n) :
    (n.natAbs : ℕ∞) ≤ (γ '' Ioo t₁ t₂ ∩ range (f ∘ Circle.toClosedBall)).encard := by
  classical
  set c : C(Circle, M) := f.comp Circle.toClosedBall
  let δ : C(Circle, Circle × Circle) :=
    ⟨fun z => G (c z), hG.comp_continuous c.continuous fun z => (hmem z).1⟩
  obtain ⟨F₁, hF₁⟩ := Circle.exists_lift (ContinuousMap.fst.comp δ)
  obtain ⟨F₂, hF₂⟩ := Circle.exists_lift (ContinuousMap.snd.comp δ)
  set d₁ := Circle.degree (ContinuousMap.fst.comp δ) with hd₁
  set d₂ := Circle.degree (ContinuousMap.snd.comp δ) with hd₂
  -- the winding is zero
  obtain ⟨j, hjc, hun, hint⟩ := Φ.exists_other_part hi
  let W' : M → Circle := fun x => if x ∈ Φ.part i then W x else 1
  have hW' : ContinuousOn W' A' := by
    rw [← hun]
    refine ContinuousOn.union_of_isClosed (hW.congr fun x hx => if_pos hx)
      ((continuousOn_const (c := (1 : Circle))).congr fun x hx => ?_) (Φ.isClosed_part i hi) hjc
    simp only [W']
    split_ifs with h
    exacts [hW1 x ⟨h, (hint.le ⟨h, hx⟩).2⟩, rfl]
  let w : C(Circle, Circle) := ⟨fun z => W (c z), hW.comp_continuous c.continuous fun z =>
    (hmem z).1.1⟩
  have hw : w.Nullhomotopic := by
    let k : C(closedBall (0 : ℂ) 1, Circle) :=
      ⟨fun z => W' (f z), hW'.comp_continuous f.continuous hf⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    rw [show w = k.comp Circle.toClosedBall from
      ContinuousMap.ext fun z => (if_pos (hmem z).1.1).symm]
    exact ((id_nullhomotopic _).comp_left Circle.toClosedBall).comp_right k
  have hrel : α i * d₁ + β i * d₂ = 0 := by
    rw [← Circle.degree_eq_zero_iff_nullhomotopic] at hw
    rw [← hw]
    refine (Circle.degree_eq_of_lift
      (F := fun s => 2 * π * R (c (Circle.exp s)) + α i * F₁ s + β i * F₂ s) ?_ (fun s => ?_)
      (t := 0) ?_).symm
    · exact ((continuous_const.mul (hR.comp_continuous (c.continuous.comp Circle.exp.continuous)
        fun s => (hmem _).1)).add (by fun_prop)).add (by fun_prop)
    · rw [Circle.exp_add, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_intCast_mul, hF₁, hF₂]
      exact (hWR _ (hmem (Circle.exp s)).1).symm
    · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.lift_add_two_pi F₁.continuous hF₁,
        Circle.lift_add_two_pi F₂.continuous hF₂]
      push_cast
      ring
  -- once along the vector
  obtain ⟨u, v, huv⟩ := hcop
  set e : ℤ := v * d₁ - u * d₂
  have he₁ : d₁ = e * β i := by simp only [e]; linear_combination (-d₁) * huv + u * hrel
  have he₂ : d₂ = e * -α i := by simp only [e]; linear_combination (-d₂) * huv + v * hrel
  have he0 : e ≠ 0 := fun h0 => by
    refine Φ.not_isPreconnected_of_nullhomotopic hi hL hG hG1 hGi hGu (c := c) hfi hmem
      (δ := δ) (fun z => rfl) (Torus.loopClass_eq_zero_iff.1 ?_) hns
    ext l
    fin_cases l
    · show Circle.degree _ = 0
      rw [← hd₁, he₁, h0, zero_mul]
    · show Circle.degree _ = 0
      rw [← hd₂, he₂, h0, zero_mul]
  set θ : ℝ → ℂ := fun s =>
    ((F₁ (2 * π * s) / (2 * π) : ℝ) : ℂ) + ((F₂ (2 * π * s) / (2 * π) : ℝ) : ℂ) * Complex.I
  have hπ : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hθG : ∀ s, torusExp (θ s) = G (c (Circle.exp (2 * π * s))) := fun s => by
    refine Prod.ext ?_ ?_
    · show Circle.exp (2 * π * (θ s).re) = _
      simp only [θ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, mul_div_cancel₀ _ hπ]
      exact hF₁ _
    · show Circle.exp (2 * π * (θ s).im) = _
      simp only [θ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, mul_div_cancel₀ _ hπ]
      exact hF₂ _
  have hθ1 : θ 1 = θ 0 + ((d₁ : ℂ) + d₂ * Complex.I) := by
    simp only [θ, mul_one, mul_zero]
    rw [show (2 * π : ℝ) = 0 + 2 * π by ring, Circle.lift_add_two_pi F₁.continuous hF₁,
      Circle.lift_add_two_pi F₂.continuous hF₂]
    simp only [zero_add, add_div, mul_div_assoc, div_self hπ, mul_one]
    push_cast
    ring
  have hper : ∀ (z : ℂ) (m k : ℤ),
      torusExp (z + (m + k * Complex.I)) = torusExp z := fun z m k => by
    simp [torusExp, exp_two_pi_add_intCast]
  have hexp : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      c (Circle.exp (2 * π * s)) = c (Circle.exp (2 * π * t)) → s = t := by
    intro s hs t ht h
    obtain ⟨q, hq⟩ := exists_int_of_exp_eq (hfi h)
    have : q = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(q : ℝ)| < 1 by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))
    simpa [this] using hq
  have hsimple : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ m k : ℤ,
      θ s = θ t + (m + k * Complex.I) → s = t := fun s hs t ht m k h =>
    hexp s hs t ht (hGi (hmem _) (hmem _)
      ((hθG s).symm.trans ((congrArg torusExp h).trans ((hper _ m k).trans (hθG t)))))
  have hθc : Continuous θ := by fun_prop
  have he : e = 1 ∨ e = -1 := by
    refine Jordan.eq_one_or_neg_one_of_simple_loop hθc.continuousOn (p := β i) (q := -α i) rfl
      (fun h => ?_) he0 ?_ hsimple
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      simp [h1, h2] at huv
    · rw [hθ1, he₁, he₂]
      push_cast
      ring
  -- the piece in the torus
  have hmem' := hp.mapsTo
  have hGc := hG.comp hγ.continuousOn hmem'
  obtain ⟨φ₁, hφ₁, hφG₁⟩ := exists_real_lift hp.lt.le hGc.fst
  obtain ⟨φ₂, hφ₂, hφG₂⟩ := exists_real_lift hp.lt.le hGc.snd
  set φ : ℝ → ℂ := fun t => ⟨φ₁ t, φ₂ t⟩
  have hφ : ContinuousOn φ (Icc t₁ t₂) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hφ₁.prodMk hφ₂)
  have hφG : ∀ t ∈ Icc t₁ t₂, torusExp (φ t) = G (γ t) := fun t ht =>
    (Prod.ext (hφG₁ t ht) (hφG₂ t ht)).symm
  have hl := left_mem_Icc.2 hp.lt.le
  have hr := right_mem_Icc.2 hp.lt.le
  have hends : torusExp (φ t₂) = torusExp (φ t₁) := by
    rw [hφG _ hr, hφG _ hl]
    exact ((hG1 _ (hmem' hr)).2 hp.end_mem).trans ((hG1 _ (hmem' hl)).2 hp.start_mem).symm
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (congrArg Prod.fst hends)
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq (congrArg Prod.snd hends)
  have hwin : n = α i * m + β i * k := by
    obtain ⟨ψ, hψ, hψW, hψn⟩ := hn
    have hd := eq_of_intValued isPreconnected_Icc
      (f := fun t => ψ t - (R (γ t) + α i * (φ t).re + β i * (φ t).im))
      (hψ.sub (((hR.comp hγ.continuousOn hmem').add
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hφ))).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hφ))))
      (fun t ht => by
        obtain ⟨q, hq⟩ := exists_int_of_exp_eq (s := ψ t)
          (t := R (γ t) + α i * (φ t).re + β i * (φ t).im) (by
            have h := hWR _ (hmem' ht)
            have h' : G (γ t) = torusExp (φ t) := (hφG t ht).symm
            rw [← hψW t ht, h, h', torusExp, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
              ← Circle.exp_add, ← Circle.exp_add]
            congr 1
            ring)
        exact ⟨q, by linarith⟩) hl hr
    rw [hR0 _ ⟨⟨(hmem' hl).1, hp.start_mem⟩, (hmem' hl).2⟩,
      hR0 _ ⟨⟨(hmem' hr).1, hp.end_mem⟩, (hmem' hr).2⟩, hm, hk] at hd
    exact_mod_cast (show (n : ℝ) = α i * m + β i * k by rw [← hψn]; linarith)
  have hpar : ∀ t ∈ Icc (0 : ℝ) 1, t₁ + (t₂ - t₁) * t ∈ Icc t₁ t₂ :=
    fun t ht => ⟨by nlinarith [hp.lt, ht.1], by nlinarith [hp.lt, ht.2]⟩
  have hb := Jordan.natAbs_det_le_encard_congr (α := θ) (β := fun t => φ (t₁ + (t₂ - t₁) * t))
    (a := (d₁, d₂)) (b := (m, k)) hθc.continuousOn (hφ.comp (by fun_prop) hpar) hθ1
    (by
      show φ (t₁ + (t₂ - t₁) * 1) = φ (t₁ + (t₂ - t₁) * 0) + _
      rw [mul_one, add_sub_cancel, mul_zero, add_zero]
      exact Complex.ext (by simp [hm]) (by simp [hk]))
    (by
      rw [he₁, he₂]
      rcases he with h | h <;> rw [h]
      · simpa using (IsCoprime.symm ⟨u, v, huv⟩).neg_right
      · simpa using (IsCoprime.symm ⟨u, v, huv⟩).neg_left)
  rw [show (d₁ * k - d₂ * m).natAbs = n.natAbs by
    rw [show d₁ * k - d₂ * m = e * n by rw [hwin, he₁, he₂]; ring, Int.natAbs_mul]
    rcases he with h | h <;> simp [h]] at hb
  refine hb.trans ?_
  set S := {q : ℝ × ℝ | q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧
    ∃ a b : ℤ, θ q.1 = φ (t₁ + (t₂ - t₁) * q.2) + (a + b * Complex.I)}
  have hS : ∀ q ∈ S, t₁ + (t₂ - t₁) * q.2 ∈ Ioo t₁ t₂ ∧
      γ (t₁ + (t₂ - t₁) * q.2) = c (Circle.exp (2 * π * q.1)) := by
    rintro q ⟨-, h2, a, b, hab⟩
    have hq := hpar q.2 (Ico_subset_Icc_self h2)
    have heq : G (γ (t₁ + (t₂ - t₁) * q.2)) = G (c (Circle.exp (2 * π * q.1))) := by
      rw [← hθG, hab, hper, hφG _ hq]
    rcases h2.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, add_zero] at heq
      exact absurd ((hG1 _ (hmem _).1).1 (heq.symm.trans ((hG1 _ (hmem' hl)).2 hp.start_mem)))
        (hmem _).2
    · have hin : t₁ + (t₂ - t₁) * q.2 ∈ Ioo t₁ t₂ :=
        ⟨by nlinarith [hp.lt], by nlinarith [hp.lt, h2.2]⟩
      exact ⟨hin, hGi ⟨hmem' (Ioo_subset_Icc_self hin), hp.notMem _ hin⟩ (hmem _) heq⟩
  have hin : InjOn (fun q : ℝ × ℝ => γ (t₁ + (t₂ - t₁) * q.2)) S := by
    intro q hq q' hq' h
    refine Prod.ext ?_ (mul_left_cancel₀ (sub_ne_zero.2 hp.lt.ne')
      (add_left_cancel (hinj (hS q hq).1 (hS q' hq').1 h)))
    exact hexp _ hq.1 _ hq'.1 ((hS q hq).2.symm.trans (h.trans (hS q' hq').2))
  rw [← hin.encard_image]
  refine encard_le_encard ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨mem_image_of_mem _ (hS q hq).1, ⟨_, (hS q hq).2.symm⟩⟩

end LevelFrame

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {L A A' D F E E' : Set M}

namespace LevelBlocks

omit [CompactSpace M] in
/-- **The zero circle.** A top circle that misses the dividing circle and does not separate is met
by a simple curve, in the part of the circle, at least as often as the pieces of the curve turn. -/
theorem exists_circle_of_disjoint (X : LevelBlocks o L A A') (hE' : IsSideDisc L A' E')
    (hns : IsPreconnected (L \ E')) (Φ : LevelFrame L A A' D F X.α X.β)
    (hoff : Disjoint (F ∩ L) (E' ∩ L)) :
    ∀ γ : ℝ → M, Continuous γ → Periodic γ 1 → InjOn γ (Ico 0 1) →
      ∃ (i : Fin 3) (W : M → Circle), i ≠ 0 ∧ Φ.IsPartTurn i W ∧
        ∀ t₁ t₂ n, Φ.IsPiece γ i t₁ t₂ → HasWinding W γ t₁ t₂ n →
          (n.natAbs : ℕ∞) ≤ (γ '' Ioo t₁ t₂ ∩ (E' ∩ L)).encard := by
  intro γ hγ hper hinj
  obtain ⟨⟨⟨f, hf, hfE, hfL⟩, -⟩, hsub⟩ := hE'
  set k : C(closedBall (0 : ℂ) 1, M) := ⟨f, hf.continuous⟩
  set c : C(Circle, M) := k.comp Circle.toClosedBall
  have hc : range c = E' ∩ L := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨hfE ▸ mem_range_self _, hfL.ge (show ‖((Circle.toClosedBall z : closedBall (0 : ℂ) 1)
        : ℂ)‖ = 1 from Circle.norm_coe z)⟩
    · obtain ⟨z, rfl⟩ := hfE.ge hx.1
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 (hfL.le hx.2)⟩, congrArg f (Subtype.ext rfl)⟩
  have hcA : ∀ z, c z ∈ A' ∧ c z ∈ L ∧ c z ∉ F := fun z => by
    have hz := hc.le (mem_range_self z)
    exact ⟨hsub hz.1, hz.2, fun h => disjoint_left.1 hoff ⟨h, hz.2⟩ hz⟩
  -- the part of the circle
  obtain ⟨i, hi, hci⟩ : ∃ i : Fin 3, i ≠ 0 ∧ ∀ z, c z ∈ Φ.part i := by
    by_cases h : ∀ z, c z ∈ Φ.part 1
    · exact ⟨1, by decide, h⟩
    refine ⟨2, by decide, fun z => by_contra fun h2 => ?_⟩
    obtain ⟨w, hw⟩ := not_forall.1 h
    have hcov : ∀ z, c z ∈ Φ.part 1 ∪ Φ.part 2 := fun z => Φ.union_part.ge (hcA z).1
    obtain ⟨x, ⟨z', rfl⟩, hx⟩ := isPreconnected_closed_iff.1 (isPreconnected_range c.continuous) _ _
      (Φ.isClosed_part 1 (by decide)) (Φ.isClosed_part 2 (by decide))
      (range_subset_iff.2 hcov) ⟨_, mem_range_self z, (hcov z).resolve_right h2⟩
      ⟨_, mem_range_self w, (hcov w).resolve_left hw⟩
    exact (hcA z').2.2 (Φ.inter_part.le hx).2
  obtain ⟨W, G, R, hW, hW1, hG, hG1, hGi, hGu, -, hR, hR0, hWR, hlift⟩ := Φ.exists_partMap hi
  have hL : IsClosed L := X.image_level ▸ X.map.isClosedMap _
    (isClosed_singleton.preimage (X.blocks.contMDiff_height X.ε).continuous)
  have hone : ∀ {t₁ t₂ : ℝ}, Φ.IsPiece γ i t₁ t₂ → InjOn γ (Ioo t₁ t₂) := by
    intro t₁ t₂ hp s hs t ht hst
    have hlen : t₂ ≤ t₁ + 1 := not_lt.1 fun hb =>
      hp.notMem (t₁ + 1) ⟨by linarith, hb⟩ (hper t₁ ▸ hp.start_mem)
    have hfr : ∀ r, γ (Int.fract r) = γ r := fun r => by
      have := hper.sub_int_mul_eq ⌊r⌋ (x := r)
      rwa [mul_one, Int.self_sub_floor] at this
    obtain ⟨q, hq⟩ := Int.fract_eq_fract.1 (hinj ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((hfr s).trans (hst.trans (hfr t).symm)))
    have : q = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(q : ℝ)| < 1 by
        rw [← hq, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))
    rw [this, Int.cast_zero] at hq
    linarith
  refine ⟨i, W, hi, ⟨hW, hW1, hlift⟩, fun t₁ t₂ n hp ht => ?_⟩
  rw [← hc]
  exact Φ.natAbs_turning_le_encard_inter_range hi hL hW hW1 hG hG1 hGi hGu hR hR0 hWR
    (X.blocks.isCoprime i) (f := k) (fun z => hsub (hfE ▸ mem_range_self z))
    (fun z w h => Subtype.ext (congrArg
      (fun x : closedBall (0 : ℂ) 1 => (x : ℂ)) (hf.injective h)))
    (fun z => ⟨⟨hci z, (hcA z).2.1⟩, (hcA z).2.2⟩)
    (by
      rw [show range (⇑k ∘ ⇑Circle.toClosedBall) = range c from rfl, hc, sdiff_inter,
        Set.sdiff_self, union_empty]
      exact hns) hγ hp (hone hp) ht

end LevelBlocks

end Manifold3.SeifertIsotopy

end
