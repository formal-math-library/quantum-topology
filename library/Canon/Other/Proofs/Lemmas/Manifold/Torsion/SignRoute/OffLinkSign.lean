import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffCoresSign
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.AuxiliaryCut

/-!
# The signed monomial of the torsion off the cores

Let an auxiliary circle link each of `n + 1` cores once. The sign of the real torsion of the faces
off the cores and the circle is fixed on the line of the circle. Cutting the faces off the cores
along the circle, the torsion of the circle and the relation of Torres then give the sign of the
faces off the cores: the sign of their real torsion times their twisted torsion is
`(-1) ^ (n + 1)` times a monomial times the function of the link of the cores.

## Main results

* `Canon.BasedChainComplex.torsion_weightTwist_eq`
* `Canon.BasedChainComplex.sign_mul_torsion_eq_off_link`,
  `Canon.BasedChainComplex.exists_exponent_sign_mul_torsion_eq_off_link`
* `Canon.BasedChainComplex.dense_exp_two_mul_sum_ne_one`
-/

noncomputable section

open Complex Filter Topology Finset Module

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}

/-- A formula for the torsion twisted by weights at generic parameters holds at every parameter
at which the twisted complex is acyclic. -/
theorem torsion_weightTwist_eq {off : σ → Prop} [DecidablePred off] (hd : IsSquareZero deg d)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) {m : ℕ} {g : Fin m → σ → σ → ℝ}
    (hg : ∀ i r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g i r t + g i t s = g i r t' + g i t' s)
    {f : (Fin m → ℂ) → ℂ} (hf : Continuous f) {ε : ℤˣ} {v : Fin m → ℤ}
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ h : (ofFaces (fun s : Subtype off => deg s) _ (hd.off_weightTwist hup hg u)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {u₀ : Fin m → ℂ}
    (h₀ : (ofFaces (fun s : Subtype off => deg s) _ (hd.off_weightTwist hup hg u₀)).IsAcyclic) :
    h₀.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u₀ i) * f u₀ := by
  classical
  let Acy : (Fin m → ℂ) → Prop := fun u =>
    (ofFaces (fun s : Subtype off => deg s) _ (hd.off_weightTwist hup hg u)).IsAcyclic
  let T : (Fin m → ℂ) → ℂ := fun u => if h : Acy u then IsAcyclic.torsion h else 0
  have hfam : ∀ u₀, Acy u₀ → (∀ᶠ u in 𝓝 u₀, Acy u) ∧ ContinuousAt T u₀ := fun u₀ h₀ => by
    obtain ⟨hev, G, hG, hTG⟩ := eventually_isAcyclic_and_tendsto_torsion u₀
      (fun u (r s : Subtype off) => weightTwist d g u r s)
      (fun r s => (continuous_const.mul (continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul continuous_const)))).continuousAt)
      (fun u => hd.off_weightTwist hup hg u) h₀
    refine ⟨hev, hG.congr ?_⟩
    filter_upwards [hev, hTG] with u hu hGu
    exact ((dif_pos hu).trans (hGu hu)).symm
  have := eq_of_generic (T := T) (Acy := Acy) hf (fun u h => (hfam u h).1) (fun u h => (hfam u h).2)
    (fun u hu h => by simp only [T, dif_pos h]; exact hgen u hu h) h₀
  simpa only [T, dif_pos (show Acy u₀ from h₀)] using this

/-- Where the sum of the parameters is not a multiple of `π I` is dense. -/
theorem dense_exp_two_mul_sum_ne_one (n : ℕ) :
    Dense {u : Fin (n + 1) → ℂ | exp (2 * ∑ i, u i) ≠ 1} := by
  intro u
  refine mem_closure_of_tendsto (f := fun t : ℝ => fun j => u j + t) (b := 𝓝[≠] (0 : ℝ))
    ((Continuous.tendsto' (by fun_prop) 0 u (by simp)).mono_left nhdsWithin_le_nhds) ?_
  have hsum : ∀ t : ℝ, ∑ i, (u i + t) = ∑ i, u i + ((n + 1 : ℕ) : ℂ) * t := fun t => by
    simp [Finset.sum_add_distrib]
  by_cases h : exp (2 * ∑ i, u i) = 1
  · refine eventually_nhdsWithin_of_forall fun t ht e => ht ?_
    rw [hsum, mul_add, exp_add, h, one_mul, ← ofReal_natCast, ← ofReal_mul, ← ofReal_ofNat,
      ← ofReal_mul, ← ofReal_exp, ofReal_eq_one, Real.exp_eq_one_iff] at e
    simp only [mul_eq_zero, two_ne_zero, Nat.cast_eq_zero, Nat.succ_ne_zero, false_or] at e
    exact e
  · have hc : ContinuousAt (fun t : ℝ => exp (2 * (∑ i, u i + ((n + 1 : ℕ) : ℂ) * t))) 0 := by
      fun_prop
    refine ((hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds).mono
      fun t ht => ?_
    show exp (2 * ∑ i, (u i + t)) ≠ 1
    rwa [hsum]

variable {off onU off' : σ → Prop} [DecidablePred off] [DecidablePred onU] [DecidablePred off']

open Classical in
/-- The sign of the real torsion off `n + 1` cores times the torsion twisted by their weights is
`(-1) ^ (n + 1)` times a monomial times the function `f₀` of their link, when a further circle
links each of them once and `f` is the function of the larger link. -/
theorem sign_mul_torsion_eq_off_link [DecidableEq σ] (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hdeg₃ : ∀ s, deg s ≤ 3)
    (haug : ∀ t, deg t = 1 → ∑ x with deg x = 0, d x t = 0)
    (hU : ∀ s, onU s → off s) (hoff' : ∀ s, off' s ↔ off s ∧ ¬onU s)
    (hclosed : ∀ r s, onU s → d r s ≠ 0 → onU r) (hUdeg : ∀ s, onU s → deg s ≤ 1)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) (hup' : ∀ r s, off' r → d r s ≠ 0 → off' s)
    {n : ℕ} (V : Fin (n + 1) → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0 ∧ ¬off x)
    (hVcover : ∀ x, deg x = 0 → ¬off x → ∃! b, x ∈ V b)
    (hA : ∀ b t, deg t = 1 → ¬off t → ∑ x ∈ V b, d x t = 0)
    (tail : {s : Subtype onU // deg s = 1} ≃ {s : Subtype onU // deg s = 0})
    (next : Equiv.Perm {s : Subtype onU // deg s = 1}) (hnext : ∀ x y, next.SameCycle x y)
    (e₀ : {s : Subtype onU // deg s = 1}) (η : {s : Subtype onU // deg s = 1} → ℤˣ)
    (hdU : ∀ v e, d v.1.1 e.1.1 =
      (if tail (next e) = v then (η e : ℤ) else 0) - if tail e = v then (η e : ℤ) else 0)
    (g : Fin (n + 2) → σ → σ → ℝ)
    (hg : ∀ i r t t' s, off' r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g i r t + g i t s = g i r t' + g i t' s)
    (At : Fin (n + 1) → ℤ) (hAt : ∀ a : Fin (n + 1),
      ∑ e, g a.castSucc (tail e).1.1 e.1.1 = At a)
    (hwind : ∀ a : Fin (n + 1),
      ∑ e, g a.castSucc (tail (next e)).1.1 e.1.1 = At a + 1)
    (μ : σ → ℝ) (hμ : ∀ s, μ s ≠ 0 → deg s = 3) (hcyc : ∀ r, ∑ s, (d r s : ℝ) * μ s = 0)
    (hsurfU : ∀ (a : Fin (n + 1)) r, onU r → deg r = 1 →
      weightedChain d 1 (weightedChain d (g a.castSucc) μ) r = 0)
    (hcoreU : ∀ e : {s : Subtype onU // deg s = 1},
      weightedChain d 1 (weightedChain d (g (Fin.last (n + 1))) μ) e.1.1 = ((η e : ℤ) : ℝ))
    (hext : ∀ a b : Fin (n + 1), ∃ (k : ℝ) (u : σ → σ → ℝ) (φ : σ → ℝ) (e : σ → ℝ),
      (∀ t, off' t → e t = 0) ∧
      (∀ x t t' s, x ∈ V b → d x t ≠ 0 → d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 →
        u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s, x ∈ V b → d x t ≠ 0 → off' t → d t s ≠ 0 →
        g a.castSucc t s + k * g (Fin.last (n + 1)) t s = u t s + (φ s - φ t)) ∧
      (∀ t, deg t = 1 → (∃ x ∈ V b, d x t ≠ 0) →
        weightedChain d 1 (weightedChain d (g (Fin.last (n + 1))) μ) t = -1 * e t) ∧
      ∑ x ∈ V b, ∑ t with deg t = 1, weighted d u x t * e t = if a = b then 1 else 0)
    (hbQ : (offComplex (hd.off_real hup)).HomologyBasis)
    (b₀ : (offComplex (hd.off_real hup)).betti 0 = 0)
    (b₁ : (offComplex (hd.off_real hup)).betti 1 = n)
    (b₂ : (offComplex (hd.off_real hup)).betti 2 = n + 1)
    (b₃ : (offComplex (hd.off_real hup)).betti 3 = 1)
    (arc : Fin n → σ → ℝ) (harc : ∀ a r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) =
      (if b = a.castSucc then 1 else 0) - if b = Fin.last n then 1 else 0)
    (z : ∀ i, Fin ((offComplex (hd.off_real hup)).betti i) →
      (offComplex (hd.off_real hup)).cycles i)
    (hz : ∀ i j, (offComplex (hd.off_real hup)).homologyMk i (z i j) = hbQ i j)
    (z₁ : ∀ j, (z 1 j).1 = offChain _ 1 (arc (j.cast b₁)))
    (z₂ : ∀ j, (z 2 j).1 = offChain _ 2 (weightedChain d (g (j.cast b₂).castSucc) μ))
    (z₃ : ∀ j, (z 3 j).1 = offChain _ 3 μ)
    {f : (Fin (n + 2) → ℂ) → ℂ} (hf : Continuous f) {ε : ℤˣ} {v : Fin (n + 2) → ℤ}
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ h : (ofFaces (fun s : Subtype off' => deg s) _ (hd.off_weightTwist hup' hg u)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {gf : ℂ → ℂ} (hgf : Continuous gf) (hgf₀ : gf 0 = 1)
    (hline : ∀ u, f (Pi.single (Fin.last (n + 1)) u) = (exp u - exp (-u)) ^ n * gf u)
    {f₀ : (Fin (n + 1) → ℂ) → ℂ}
    (htorres : ∀ w : Fin (n + 1) → ℂ, (∀ i, exp (2 * w i) ≠ 1) →
      f (Fin.snoc w 0) = (exp (∑ i, w i) - exp (-∑ i, w i)) * f₀ w)
    {w : Fin (n + 1) → ℂ} (hw : ∀ i, exp (2 * w i) ≠ 1) (hN : exp (2 * ∑ i, w i) ≠ 1)
    (hq : IsSquareZero (fun s : Subtype off => deg s)
      fun r s => weightTwist d (fun a : Fin (n + 1) => g a.castSucc) w r s)
    (hF : (ofFaces (fun s : Subtype off => deg s) _ hq).IsAcyclic) :
    ((SignType.sign ((offComplex (hd.off_real hup)).signRefinedTorsion hbQ) : ℤ) : ℂ) *
        hF.torsion =
      (-1) ^ (n + 1) * exp (∑ i, ((v i.castSucc - 1 - 2 * At i : ℤ) : ℂ) * w i) * f₀ w := by
  have hQ : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ) := hd.off_real hup
  have hQ' : IsSquareZero (fun s : Subtype off' => deg s) fun r s => (d r s : ℝ) :=
    hd.off_real hup'
  have hA0 : IsSquareZero (fun s : Subtype onU => deg s) fun r s => (d r s : ℝ) := fun r s h => by
    have := hUdeg _ s.2
    simp only at h
    omega
  have hS : ∀ i r, off' r → deg r = 1 →
      weightedChain d 1 (weightedChain d (g i) μ) r = 0 := fun i r hr h1 =>
    weightedChain_one_weightedChain hdeg hup' hd (hg i) (i := 1)
      (fun r _ _ => (weightedChain_one μ r).trans (hcyc r)) hr h1
  have hsurface : ∀ (a : Fin (n + 1)) r, off r → deg r = 1 →
      weightedChain d 1 (weightedChain d (g a.castSucc) μ) r = 0 := fun a r hr h1 => by
    by_cases h : onU r
    · exact hsurfU a r h h1
    · exact hS _ r ((hoff' r).2 ⟨hr, h⟩) h1
  have hμ0 : ∀ r, off r → deg r = 2 → weightedChain d 1 μ r = 0 := fun r _ _ =>
    (weightedChain_one μ r).trans (hcyc r)
  obtain ⟨hbA, p, core, bA₀, bA₁, hpk, hck, hp, hcore, hcirc⟩ :=
    exists_circle_basis_sign_mul_torsion hA0 hUdeg tail next hnext e₀ η hdU
  have hp₁ : ∑ k, (p : (offComplex hA0).Chains 0) k = 1 := by
    simp only [hpk]
    exact ((faceEquiv (fun s : Subtype onU => deg s) 0).sum_comp
      fun x => if x = tail (next e₀) then (1 : ℝ) else 0).trans (by simp)
  have hsUA : offChain hA0 1 (weightedChain d 1 (weightedChain d (g (Fin.last (n + 1))) μ)) =
      (core : (offComplex hA0).Chains 1) := funext fun k => (hcoreU _).trans (hck k).symm
  obtain ⟨b₁', b₂', hbQ', arc', surface', harc', hsurface', b₀', b₃', harcC, hsurfC, hμC, hone',
      -, hsl, hsL, hpos⟩ :=
    exists_homologyBasis_off_circle hU hoff' hclosed hUdeg hdeg₃ hdeg hup hup' hQ hA0 hQ' haug V hV
      hVcover bA₀ bA₁ hbA p core hp₁ hp hcore hbQ b₀ b₁ b₂ b₃ arc
      (fun a => weightedChain d (g a.castSucc) μ) μ harc hsurface hμ0
      (fun j => (congrArg _ (Subtype.ext (z₁ j).symm)).trans (hz 1 j))
      (fun j => (congrArg _ (Subtype.ext (z₂ j).symm)).trans (hz 2 j))
      (fun j => (congrArg _ (Subtype.ext (z₃ j).symm)).trans (hz 3 j))
      hone (weightedChain d (g (Fin.last (n + 1))) μ) (hS _) hsUA
  have hsurf : ∀ i, surface' i = weightedChain d (g i) μ := fun i => by
    cases i using Fin.lastCases with
    | last => exact hsL
    | cast a => exact hsl a
  -- the sign off the cores and the circle
  let z' : ∀ i, Fin ((offComplex hQ').betti i) → (offComplex hQ').cycles i := fun i => match i with
    | 0 => fun j => (j.cast b₀').elim0
    | 1 => fun j => ⟨_, offChain_mem_cycles hQ' hdeg hup' (harc' (j.cast b₁'))⟩
    | 2 => fun j => ⟨_, offChain_mem_cycles hQ' hdeg hup' (hsurface' (j.cast b₂'))⟩
    | 3 => fun _ => ⟨_, offChain_mem_cycles hQ' hdeg hup'
        fun r hr hi => hμ0 r ((hoff' r).1 hr).1 hi⟩
    | i + 4 => fun j => ((j.cast (eq_of_rank_eq_zero ((offComplex hQ').rank_eq_zero (i + 4)
        (Nat.lt_of_le_of_lt (Finset.sup_le fun (s : Subtype off') _ => hdeg₃ s)
          (by omega)))).2.1)).elim0
  have hz' : ∀ i j, (offComplex hQ').homologyMk i (z' i j) = hbQ' i j
    | 0, j => (j.cast b₀').elim0
    | 1, j => harcC j
    | 2, j => hsurfC j
    | 3, j => hμC j
    | i + 4, j => ((j.cast (eq_of_rank_eq_zero ((offComplex hQ').rank_eq_zero (i + 4)
        (Nat.lt_of_le_of_lt (Finset.sup_le fun (s : Subtype off') _ => hdeg₃ s)
          (by omega)))).2.1)).elim0
  have hsign : (SignType.sign ((offComplex hQ').signRefinedTorsion hbQ') : ℤ) * (ε : ℤ) =
      (-1) ^ (n + 2) :=
    sign_mul_eq_of_linking_one hd hdeg hdeg₃ hup' (Nat.succ_ne_zero n) g hg μ hμ hcyc V
      (fun b x hx => (hV b x hx).1) (fun b t ht htoff => by
        by_cases ho : off t
        · refine Finset.sum_eq_zero fun x hx => by_contra fun hne => (hV b x hx).2 (hU x ?_)
          exact hclosed x t (not_not.1 fun hn => htoff ((hoff' t).2 ⟨ho, hn⟩)) hne
        · exact hA b t ht ho)
      hext hbQ' arc' harc' (fun a b => (hone' a b).trans (if_congr eq_comm rfl rfl)) z' hz'
      b₀' b₁' b₂' b₃' (fun _ => rfl)
      (fun j => congrArg (offChain hQ' 2) (hsurf _)) (fun _ => rfl) hf hgen hgf hgf₀ hline
  -- the complexes twisted at the point
  let a : σ → σ → ℂ := fun r s => weightTwist d (fun a : Fin (n + 1) => g a.castSucc) w r s
  let u₀ : Fin (n + 2) → ℂ := Fin.snoc w 0
  have hu₀ : ∀ r s, weightTwist d g u₀ r s = a r s := fun r s => by
    simp [a, u₀, weightTwist, Fin.sum_univ_castSucc]
  have ha : ∀ r s, a r s ≠ 0 → d r s ≠ 0 := fun r s h e => h (by simp [a, weightTwist, e])
  have hAF : IsSquareZero (fun s : Subtype onU => deg s) fun r s => a r s := fun r s h => by
    have := hUdeg _ s.2
    simp only at h
    omega
  have hQ'F : IsSquareZero (fun s : Subtype off' => deg s) fun r s => a r s := by
    simpa only [hu₀] using hd.off_weightTwist hup' hg u₀
  let wt : {s : Subtype onU // deg s = 1} → ℂ := fun e =>
    exp (2 * ∑ i : Fin (n + 1), w i * (g i.castSucc (tail e).1.1 e.1.1 : ℂ))
  let wh : {s : Subtype onU // deg s = 1} → ℂ := fun e =>
    exp (2 * ∑ i : Fin (n + 1), w i * (g i.castSucc (tail (next e)).1.1 e.1.1 : ℂ))
  obtain ⟨hiff, hτU⟩ := hcirc a wt wh hAF fun x e => by
    show weightTwist d _ w x.1.1 e.1.1 = _
    rw [weightTwist, hdU]
    by_cases h₁ : tail (next e) = x <;> by_cases h₂ : tail e = x <;>
      simp [wt, wh, h₁, h₂]
  set c : ℂ := 2 * ∑ i, (At i : ℂ) * w i
  have hwt : ∏ e, wt e = exp c := by
    simp only [wt, c, ← exp_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg exp (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Finset.mul_sum, ← ofReal_sum, hAt, ofReal_intCast, mul_comm]
  have hwh : ∏ e, wh e = exp c * exp (2 * ∑ i, w i) := by
    simp only [wh, c, ← exp_sum, ← exp_add, ← mul_add, ← Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine congrArg exp (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Finset.mul_sum, ← ofReal_sum, hwind, ofReal_add, ofReal_intCast, ofReal_one]
    ring
  have hAc : (ofFaces _ _ hAF).IsAcyclic := hiff.2 fun e => hN (mul_left_cancel₀ (exp_ne_zero c)
    (by rw [mul_one, ← hwh, e, hwt]))
  have hclosed' : ∀ r s, onU s → a r s ≠ 0 → onU r := fun r s hs h => hclosed r s hs (ha r s h)
  have hQ'c : (ofFaces _ _ hQ'F).IsAcyclic :=
    (isAcyclic_iff_of_sub (offSplit deg hU hoff') (submatrix_offSplit hU hoff' hclosed' hq hAF hQ'F)
      hAc).1 hF
  obtain ⟨_, hcut⟩ := sign_mul_torsion_off_circle hU hoff' hclosed hdeg₃ hQ hA0 hQ' hpos ha
    (hQF := hq) hAc hQ'c
  have htor : hQ'c.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u₀ i) * f u₀ := by
    have key : ∀ (b : Subtype off' → Subtype off' → ℂ) (hb : IsSquareZero
        (fun s : Subtype off' => deg s) b) (h : (ofFaces _ b hb).IsAcyclic),
        b = (fun r s : Subtype off' => weightTwist d g u₀ r s) →
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u₀ i) * f u₀ := by
      rintro b hb h rfl
      exact torsion_weightTwist_eq hd hup' hg hf hgen h
    exact key _ _ hQ'c (funext₂ fun r s => (hu₀ r s).symm)
  rw [sign_mul_torsion_eq_of_auxiliary (T := fun u => ((ε : ℤ) : ℂ) *
      exp (∑ i, (v i : ℂ) * u i) * f u) (Acy := fun _ => True) (v := v) (ε := ε) (a := -c)
    (f₀ := f₀ w) hf (fun _ _ => Eventually.of_forall fun _ => trivial)
    (fun _ _ => Continuous.continuousAt (by fun_prop)) (fun _ _ _ => rfl) hsign (w := w) trivial
    (hcut.trans (by rw [htor])) ?_ (htorres w hw) hN]
  · congr 2
    simp only [c, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine congrArg exp (Finset.sum_congr rfl fun i _ => ?_)
    push_cast
    ring
  · rw [hτU hAc, hwh, hwt, ← mul_sub_one, mul_inv, ← exp_neg, neg_div, div_eq_mul_inv]

open Classical in
/-- The signed torsion off the cores, for weights that are linking exponents: on a dense set it
is `(-1) ^ (n + 1)` times one monomial times the function of the link. -/
theorem exists_exponent_sign_mul_torsion_eq_off_link [DecidableEq σ] (hd : IsSquareZero deg d)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hdeg₃ : ∀ s, deg s ≤ 3)
    (haug : ∀ t, deg t = 1 → ∑ x with deg x = 0, d x t = 0)
    (hU : ∀ s, onU s → off s) (hoff' : ∀ s, off' s ↔ off s ∧ ¬onU s)
    (hclosed : ∀ r s, onU s → d r s ≠ 0 → onU r) (hUdeg : ∀ s, onU s → deg s ≤ 1)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s) (hup' : ∀ r s, off' r → d r s ≠ 0 → off' s)
    {n : ℕ} (V : Fin (n + 1) → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0 ∧ ¬off x)
    (hVcover : ∀ x, deg x = 0 → ¬off x → ∃! b, x ∈ V b)
    (hA : ∀ b t, deg t = 1 → ¬off t → ∑ x ∈ V b, d x t = 0)
    (tail : {s : Subtype onU // deg s = 1} ≃ {s : Subtype onU // deg s = 0})
    (next : Equiv.Perm {s : Subtype onU // deg s = 1}) (hnext : ∀ x y, next.SameCycle x y)
    (e₀ : {s : Subtype onU // deg s = 1}) (η : {s : Subtype onU // deg s = 1} → ℤˣ)
    (hdU : ∀ v e, d v.1.1 e.1.1 =
      (if tail (next e) = v then (η e : ℤ) else 0) - if tail e = v then (η e : ℤ) else 0)
    (g : Fin (n + 2) → σ → σ → ℝ)
    (hg : ∀ i r t t' s, off' r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g i r t + g i t s = g i r t' + g i t' s)
    (At : Fin (n + 1) → ℤ) (hAt : ∀ a : Fin (n + 1),
      ∑ e, g a.castSucc (tail e).1.1 e.1.1 = At a)
    (hwind : ∀ a : Fin (n + 1),
      ∑ e, g a.castSucc (tail (next e)).1.1 e.1.1 = At a + 1)
    (μ : σ → ℝ) (hμ : ∀ s, μ s ≠ 0 → deg s = 3) (hcyc : ∀ r, ∑ s, (d r s : ℝ) * μ s = 0)
    (hsurfU : ∀ (a : Fin (n + 1)) r, onU r → deg r = 1 →
      weightedChain d 1 (weightedChain d (g a.castSucc) μ) r = 0)
    (hcoreU : ∀ e : {s : Subtype onU // deg s = 1},
      weightedChain d 1 (weightedChain d (g (Fin.last (n + 1))) μ) e.1.1 = ((η e : ℤ) : ℝ))
    (hext : ∀ a b : Fin (n + 1), ∃ (k : ℝ) (u : σ → σ → ℝ) (φ : σ → ℝ) (e : σ → ℝ),
      (∀ t, off' t → e t = 0) ∧
      (∀ x t t' s, x ∈ V b → d x t ≠ 0 → d t s ≠ 0 → d x t' ≠ 0 → d t' s ≠ 0 →
        u x t + u t s = u x t' + u t' s) ∧
      (∀ x t s, x ∈ V b → d x t ≠ 0 → off' t → d t s ≠ 0 →
        g a.castSucc t s + k * g (Fin.last (n + 1)) t s = u t s + (φ s - φ t)) ∧
      (∀ t, deg t = 1 → (∃ x ∈ V b, d x t ≠ 0) →
        weightedChain d 1 (weightedChain d (g (Fin.last (n + 1))) μ) t = -1 * e t) ∧
      ∑ x ∈ V b, ∑ t with deg t = 1, weighted d u x t * e t = if a = b then 1 else 0)
    (hbQ : (offComplex (hd.off_real hup)).HomologyBasis)
    (b₀ : (offComplex (hd.off_real hup)).betti 0 = 0)
    (b₁ : (offComplex (hd.off_real hup)).betti 1 = n)
    (b₂ : (offComplex (hd.off_real hup)).betti 2 = n + 1)
    (b₃ : (offComplex (hd.off_real hup)).betti 3 = 1)
    (arc : Fin n → σ → ℝ) (harc : ∀ a r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) =
      (if b = a.castSucc then 1 else 0) - if b = Fin.last n then 1 else 0)
    (z : ∀ i, Fin ((offComplex (hd.off_real hup)).betti i) →
      (offComplex (hd.off_real hup)).cycles i)
    (hz : ∀ i j, (offComplex (hd.off_real hup)).homologyMk i (z i j) = hbQ i j)
    (z₁ : ∀ j, (z 1 j).1 = offChain _ 1 (arc (j.cast b₁)))
    (z₂ : ∀ j, (z 2 j).1 = offChain _ 2 (weightedChain d (g (j.cast b₂).castSucc) μ))
    (z₃ : ∀ j, (z 3 j).1 = offChain _ 3 μ)
    {f : (Fin (n + 2) → ℂ) → ℂ} (hf : Continuous f) {ε : ℤˣ} {v : Fin (n + 2) → ℤ}
    (hgen : ∀ u, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ h : (ofFaces (fun s : Subtype off' => deg s) _ (hd.off_weightTwist hup' hg u)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    {gf : ℂ → ℂ} (hgf : Continuous gf) (hgf₀ : gf 0 = 1)
    (hline : ∀ u, f (Pi.single (Fin.last (n + 1)) u) = (exp u - exp (-u)) ^ n * gf u)
    {f₀ : (Fin (n + 1) → ℂ) → ℂ}
    (htorres : ∀ w : Fin (n + 1) → ℂ, (∀ i, exp (2 * w i) ≠ 1) →
      f (Fin.snoc w 0) = (exp (∑ i, w i) - exp (-∑ i, w i)) * f₀ w)
    (G : σ → σ → Fin (n + 1) → ℤ)
    (hG : ∀ a r s, off r → d r s ≠ 0 → g (Fin.castSucc a) r s = G r s a) :
    ∃ k : Fin (n + 1) → ℤ, ∀ u ∈ {u : Fin (n + 1) → ℂ | exp (2 * ∑ i, u i) ≠ 1},
      (∀ i, exp (2 * u i) ≠ 1) →
      ∀ (hq : IsSquareZero (fun s : Subtype off => deg s)
          (twist (fun r s : Subtype off => d r s) fun r s => exponentChar u (G r s) : _ → _ → ℂ))
        (hF : (ofFaces _ _ hq).IsAcyclic),
        ((SignType.sign ((offComplex (hd.off_real hup)).signRefinedTorsion hbQ) : ℤ) : ℂ) *
            hF.torsion =
          (-1) ^ (n + 1) * exp (∑ i, (k i : ℂ) * u i) * f₀ u := by
  refine ⟨fun i => v i.castSucc - 1 - 2 * At i, fun u hN hw hq hF => ?_⟩
  have key : ∀ (a : Subtype off → Subtype off → ℂ) (ha : IsSquareZero
      (fun s : Subtype off => deg s) a) (h : (ofFaces _ a ha).IsAcyclic),
      a = (fun r s : Subtype off => weightTwist d (fun a : Fin (n + 1) => g a.castSucc) u r s) →
        ((SignType.sign ((offComplex (hd.off_real hup)).signRefinedTorsion hbQ) : ℤ) : ℂ) *
            h.torsion =
          (-1) ^ (n + 1) * exp (∑ i, ((v i.castSucc - 1 - 2 * At i : ℤ) : ℂ) * u i) * f₀ u := by
    rintro a ha h rfl
    exact sign_mul_torsion_eq_off_link hd hdeg hdeg₃ haug hU hoff' hclosed hUdeg hup hup' V hV
      hVcover hA tail next hnext e₀ η hdU g hg At hAt hwind μ hμ hcyc hsurfU hcoreU hext hbQ b₀ b₁
      b₂ b₃ arc harc hone z hz z₁ z₂ z₃ hf hgen hgf hgf₀ hline htorres hw hN ha h
  refine key _ hq hF (funext₂ fun r s => ?_)
  simp only [twist, weightTwist, coe_exponentChar]
  by_cases h : d r s = 0
  · simp [h]
  · refine congrArg (fun x => _ * exp (2 * x)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hG i r s r.2 h, ofReal_intCast, mul_comm]

end Canon.BasedChainComplex

end
