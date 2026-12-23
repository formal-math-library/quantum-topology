/-
Turning over the part of a link in a box changes the code as `flipped` does.
-/
import Canon.Lemmas.StandardForms.TuraevGenusZero.Cut
import Canon.Lemmas.StandardForms.TuraevGenusZero.HalfTurn.AxisTurn
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PresentsTurnOver

/-!
# The half turn of one side of a two-cut

A link that meets the boundary of a box only on the first coordinate axis may have the part in
the box turned over by a half turn about that axis.  The turned link is isotopic to the link, and
its code is the code with the crossings in the box turned over.

* `StandardForms.TuraevGenusZero.boxFlip`: the plane map that reflects a rectangle.
* `StandardForms.TuraevGenusZero.isDiagramOf_flipped`: the main result.
-/

open scoped Manifold ContDiff Topology
open Diagram Filter

noncomputable section

namespace StandardForms.TuraevGenusZero

/-- Two functions with equal absolute values have derivatives with equal absolute values. -/
theorem abs_hasDerivAt_eq {g h : ℝ → ℝ} {g' h' t : ℝ} (hg : HasDerivAt g g' t)
    (hh : HasDerivAt h h' t) (he : ∀ s, |g s| = |h s|) : |g'| = |h'| := by
  have hsq : (fun s => g s * g s) = fun s => h s * h s :=
    funext fun s => by rw [← abs_mul_abs_self (g s), he s, abs_mul_abs_self]
  have e := (hg.fun_mul hg).unique (hsq ▸ hh.fun_mul hh)
  rcases eq_or_ne (g t) 0 with h0 | h0
  · have h0' : h t = 0 := by simpa [h0] using (he t).symm
    have t1 := (hasDerivAt_iff_tendsto_slope.1 hg).abs
    have t2 := (hasDerivAt_iff_tendsto_slope.1 hh).abs
    refine tendsto_nhds_unique (t1.congr fun s => ?_) t2
    simp [slope_def_field, abs_div, he s, h0, h0']
  · have e' : g t * g' = h t * h' := by linarith
    have e'' := congrArg abs e'
    rw [abs_mul, abs_mul, ← he t] at e''
    exact mul_left_cancel₀ (abs_ne_zero.2 h0) e''

open Classical in
/-- The map of the plane that reflects the rectangle `|x| < K`, `|y| < R` in the first axis and
is the identity elsewhere. -/
def boxFlip (K R : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if |q 0| < K ∧ |q 1| < R then planeFlip q else q

/-- Reflecting the rectangle twice is the identity. -/
theorem boxFlip_boxFlip (K R : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    boxFlip K R (boxFlip K R q) = q := by
  by_cases h : |q 0| < K ∧ |q 1| < R
  · have e : boxFlip K R q = planeFlip q := if_pos h
    rw [e]
    have h' : |planeFlip q 0| < K ∧ |planeFlip q 1| < R := by simpa [planeFlip_apply] using h
    rw [boxFlip, if_pos h']
    ext i
    fin_cases i <;> simp [planeFlip_apply]
  · simp [boxFlip, if_neg h]

/-- Reflecting the rectangle is injective. -/
theorem boxFlip_injective (K R : ℝ) : Function.Injective (boxFlip K R) :=
  Function.LeftInverse.injective (boxFlip_boxFlip K R)

section Turned

variable {k : ℕ} {K R : ℝ}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {P : PlaneDiagram k}

/-- The shadow of the turned link is the shadow of the link with the rectangle reflected. -/
theorem vertProj_axisTurn (hK : 0 ≤ K) (hR : 0 < R) {v : EuclideanSpace ℝ (Fin 3)}
    (h : InBox K R v ∨ OutBox K R v ∨ (v 1 = 0 ∧ v 2 = 0)) :
    vertProj (axisTurn K R Real.pi v) = boxFlip K R (vertProj v) := by
  rcases h with h | h | ⟨h1, h2⟩
  · rw [axisTurn_pi_of_inBox hR h, vertProj_rotX_pi, boxFlip,
      if_pos (show |vertProj v 0| < K ∧ |vertProj v 1| < R by simpa [vertProj] using ⟨h.1, h.2.1⟩)]
  · rw [axisTurn_of_outBox hK hR _ h, boxFlip, if_neg]
    rintro ⟨a, b⟩
    simp only [vertProj, Matrix.cons_val_zero, Matrix.cons_val_one] at a b
    rcases h with h | h <;> linarith
  · rw [axisTurn_of_axis _ h1 h2, boxFlip]
    split
    · ext i
      fin_cases i <;> simp [planeFlip_apply, vertProj, h1]
    · rfl

/-- The turn keeps the absolute value of the second coordinate. -/
theorem abs_axisTurn_apply_one (hK : 0 ≤ K) (hR : 0 < R) {v : EuclideanSpace ℝ (Fin 3)}
    (h : InBox K R v ∨ OutBox K R v ∨ (v 1 = 0 ∧ v 2 = 0)) :
    |axisTurn K R Real.pi v 1| = |v 1| := by
  rcases h with h | h | ⟨h1, h2⟩
  · simp [axisTurn_pi_of_inBox hR h]
  · rw [axisTurn_of_outBox hK hR _ h]
  · rw [axisTurn_of_axis _ h1 h2]

variable (hK : 0 ≤ K) (hR : 0 < R) (hL' : ∀ i t, L' i t = axisTurn K R Real.pi (L i t))

include hK hR hL' in
/-- The shadow of the turned link is immersed when the shadow of the link is. -/
theorem vertProj_deriv_ne_zero (hP : P.IsProjectionOf L)
    (hL : ∀ i t, InBox K R (L i t) ∨ OutBox K R (L i t) ∨ (L i t 1 = 0 ∧ L i t 2 = 0))
    (i : Fin k) (t : ℝ) : vertProj (deriv (L' i) t) ≠ 0 := by
  intro h0
  have hd : ∀ (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (j : Fin 3), HasDerivAt (fun s => M i s j) (deriv (M i) t j) t := fun M j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((M.contDiff i).differentiable (by simp) t).hasDerivAt
  have a0 : deriv (L' i) t 0 = 0 := by
    simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have a1 : deriv (L' i) t 1 = 0 := by
    simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  have b0 : deriv (L i) t 0 = 0 := by
    have e : (fun s => L i s 0) = fun s => L' i s 0 :=
      funext fun s => by rw [hL' i s, axisTurn_apply_zero]
    rw [(hd L 0).unique (e ▸ hd L' 0), a0]
  have b1 : deriv (L i) t 1 = 0 := by
    have e := abs_hasDerivAt_eq (hd L' 1) (hd L 1) fun s => by
      rw [hL' i s, abs_axisTurn_apply_one hK hR (hL i s)]
    simpa [a1] using e.symm
  refine P.deriv_ne_zero i t ?_
  rw [show P i = fun s => vertProj (L i s) from funext (hP.1 i),
    deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
  ext j
  fin_cases j <;> simp [vertProj, b0, b1]

include hR hL' in
/-- In the box the velocity of the shadow is reflected. -/
theorem vertProj_deriv_of_inBox (hP : P.IsProjectionOf L) {i : Fin k} {t : ℝ}
    (h : InBox K R (L i t)) : vertProj (deriv (L' i) t) = planeFlip (deriv (P i) t) := by
  have hc : ∀ j : Fin 3, ContinuousAt (fun s => |L i s j|) t := fun j =>
    (((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := ∞) (i := j)).comp
      (L.contDiff i)).continuous.abs).continuousAt
  have hev : (fun s => vertProj (L' i s)) =ᶠ[𝓝 t] fun s => planeFlip (P i s) := by
    filter_upwards [(hc 0).eventually_lt continuousAt_const h.1,
      (hc 1).eventually_lt continuousAt_const h.2.1,
      (hc 2).eventually_lt continuousAt_const h.2.2] with s s0 s1 s2
    rw [hP.1 i s, hL' i s, axisTurn_pi_of_inBox hR ⟨s0, s1, s2⟩, vertProj_rotX_pi]
  rw [← deriv_vertProj_comp ((L'.contDiff i).differentiable (by simp) t), hev.deriv_eq]
  exact (planeFlip.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((P.contDiff i).differentiable (by simp) t).hasDerivAt).deriv

include hK hR hL' in
/-- Beyond the support the velocity of the shadow is kept. -/
theorem vertProj_deriv_of_outBox (hP : P.IsProjectionOf L) {i : Fin k} {t : ℝ}
    (h : OutBox K R (L i t)) : vertProj (deriv (L' i) t) = deriv (P i) t := by
  have hc : ∀ j : Fin 3, ContinuousAt (fun s => |L i s j|) t := fun j =>
    (((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := ∞) (i := j)).comp
      (L.contDiff i)).continuous.abs).continuousAt
  have hev : (fun s => vertProj (L' i s)) =ᶠ[𝓝 t] P i := by
    have h' : ∀ᶠ s in 𝓝 t, OutBox K R (L i s) := by
      rcases h with h | h
      · exact (continuousAt_const.eventually_lt (hc 0) h).mono fun s hs => Or.inl hs
      · exact (continuousAt_const.eventually_lt (hc 1) h).mono fun s hs => Or.inr hs
    filter_upwards [h'] with s hs
    rw [hP.1 i s, hL' i s, axisTurn_of_outBox hK hR _ hs]
  rw [← deriv_vertProj_comp ((L'.contDiff i).differentiable (by simp) t), hev.deriv_eq]

end Turned

/-- **The half turn of one side of a two-cut.**  If the code `D` is placed on the shadow of `L`,
the crossings with `S c = true` in the box, the others beyond the support of the half turn, and
`L` is elsewhere only on the axis, then `D` with these crossings turned over is a diagram of
`L`. -/
theorem isDiagramOf_flipped {k : ℕ} {D : PD} {o : D.Orientation}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {P : PlaneDiagram k} {comp : D.Dart → Fin k} {par : D.Dart → ℝ}
    (hP : P.IsProjectionOf L) (hm : D.IsMarking o P comp par)
    {S : D.Crossing → Bool} (hS : IsPlanarPairing (flipEdge D S))
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    (hL : ∀ i t, InBox K R (L i t) ∨ OutBox K R (L i t) ∨ (L i t 1 = 0 ∧ L i t 2 = 0))
    (hin : ∀ c, S c = true → InBox K R (L (comp (c, 0)) (par (c, 0))) ∧
      InBox K R (L (comp (c, 1)) (par (c, 1))))
    (hout : ∀ c, S c = false → OutBox K R (L (comp (c, 0)) (par (c, 0))) ∧
      OutBox K R (L (comp (c, 1)) (par (c, 1)))) :
    (flipped D S hS).IsDiagramOf (flipOrientation o S hS) L := by
  obtain ⟨L', hiso, hL'⟩ := exists_axisTurned_link K R L
  -- the shadow
  have hsh : ∀ i t, vertProj (L' i t) = boxFlip K R (P i t) := fun i t => by
    rw [hL', hP.1, vertProj_axisTurn hK hR (hL i t)]
  have hiff : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) ↔ P i s = P j t := fun i j s t => by
    rw [hsh, hsh, (boxFlip_injective K R).eq_iff]
  -- every parameter point of a double point is one of the marked ones
  have hmk : ∀ i j s t, P i s = P j t → ¬ SameParam i j s t → ∃ c,
      P (comp (c, 0)) (par (c, 0)) = P i s ∧
      (L i s = L (comp (c, 0)) (par (c, 0)) ∨ L i s = L (comp (c, 1)) (par (c, 1))) := by
    intro i j s t h hne
    obtain ⟨c, -, hc⟩ := hm.bijOn.2.2 (show P i s ∈ P.crossings from ⟨i, j, s, t, rfl, h.symm, hne⟩)
    have hc' : P (comp (c, 0)) (par (c, 0)) = P i s := hc
    refine ⟨c, hc', ?_⟩
    rcases P.no_triple hc'.symm (hm.apply_eq c) with h' | h' | h'
    · exact Or.inl (PlaneDiagram.link_apply_eq_of_sameParam L h')
    · exact absurd h' (hm.not_sameParam c)
    · exact Or.inr (PlaneDiagram.link_apply_eq_of_sameParam L h')
  have hkind : ∀ i j s t, P i s = P j t → ¬ SameParam i j s t →
      InBox K R (L i s) ∧ InBox K R (L j t) ∨ OutBox K R (L i s) ∧ OutBox K R (L j t) := by
    intro i j s t h hne
    obtain ⟨c, hc, h1⟩ := hmk i j s t h hne
    obtain ⟨c', hc', h2⟩ := hmk j i t s h.symm fun h' => hne h'.symm
    obtain rfl : c = c' := hm.bijOn.injOn trivial trivial (hc.trans (h.trans hc'.symm))
    cases hcS : S c
    · exact Or.inr ⟨by rcases h1 with e | e <;> rw [e] <;> simp [hout c hcS],
        by rcases h2 with e | e <;> rw [e] <;> simp [hout c hcS]⟩
    · exact Or.inl ⟨by rcases h1 with e | e <;> rw [e] <;> simp [hin c hcS],
        by rcases h2 with e | e <;> rw [e] <;> simp [hin c hcS]⟩
  -- the diagram of the turned link
  have himm := vertProj_deriv_ne_zero hK hR hL' hP hL
  have htrans : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L' i) s), vertProj (deriv (L' j) t)] := by
    intro i j s t h hne
    have hP' := (hiff i j s t).1 h
    have hind := P.transversal hP' hne
    rcases hkind i j s t hP' hne with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [vertProj_deriv_of_inBox hR hL' hP hi, vertProj_deriv_of_inBox hR hL' hP hj]
      have e : ![planeFlip (deriv (P i) s), planeFlip (deriv (P j) t)] =
          planeFlip.toLinearEquiv.toLinearMap ∘ ![deriv (P i) s, deriv (P j) t] := by
        funext m
        fin_cases m <;> rfl
      rw [e]
      exact hind.map' _ planeFlip.toLinearEquiv.ker
    · rwa [vertProj_deriv_of_outBox hK hR hL' hP hi, vertProj_deriv_of_outBox hK hR hL' hP hj]
  have htriple : ∀ i j l s t u, vertProj (L' i s) = vertProj (L' j t) →
      vertProj (L' j t) = vertProj (L' l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := fun i j l s t u h h' =>
    P.no_triple ((hiff i j s t).1 h) ((hiff j l t u).1 h')
  have hproj := PlaneDiagram.isProjectionOf_ofLink L' himm htrans htriple
  set Q := PlaneDiagram.ofLink L' himm htrans htriple
  have hQ : ∀ i s, Q i s = boxFlip K R (P i s) := hsh
  have hQd : ∀ i s, deriv (Q i) s = vertProj (deriv (L' i) s) := fun i s =>
    deriv_vertProj_comp ((L'.contDiff i).differentiable (by simp) s)
  have hmem : ∀ i t, Q i t ∈ Q.crossings ↔ P i t ∈ P.crossings := by
    intro i t
    constructor
    · rintro ⟨a, b, s, u, h1, h2, hne⟩
      exact ⟨a, b, s, u, (hiff a i s t).1 h1, (hiff b i u t).1 h2, hne⟩
    · rintro ⟨a, b, s, u, h1, h2, hne⟩
      exact ⟨a, b, s, u, (hiff a i s t).2 h1, (hiff b i u t).2 h2, hne⟩
  have hcr : Q.crossings = boxFlip K R '' P.crossings := by
    ext p
    constructor
    · rintro ⟨a, b, s, u, h1, h2, hne⟩
      exact ⟨P a s, ⟨a, b, s, u, rfl, (hiff b a u s).1 (h2.trans h1.symm), hne⟩,
        (hQ a s).symm.trans h1⟩
    · rintro ⟨q, ⟨a, b, s, u, h1, h2, hne⟩, rfl⟩
      exact ⟨a, b, s, u, by rw [hQ, h1], by rw [hQ, h2], hne⟩
  -- the marking
  refine ⟨Q, ⟨fun d => comp (flipDart S d), fun d => par (flipDart S d), ?_⟩, L', hiso, hproj⟩
  have h3 : (-1 : ZMod 4) = 3 := by decide
  have hf0 : ∀ c : D.Crossing, flipDart S (c, 0) = (c, 0) := fun c => by simp [flipDart]
  have hc1 : ∀ c, comp (flipDart S (c, 1)) = comp (c, 1) := fun c => by
    cases hc : S c <;> simp [flipDart, hc, h3]
    exact hm.comp_opp (c, 1)
  have hp1 : ∀ c, par (flipDart S (c, 1)) = par (c, 1) := fun c => by
    cases hc : S c <;> simp [flipDart, hc, h3]
    exact hm.par_opp (c, 1)
  refine ⟨fun (d : D.Dart) => ?_, fun (c : D.Crossing) => ⟨?_, ?_⟩, fun (c : D.Crossing) => ?_,
    fun (c : D.Crossing) => ?_, ?_, fun (d : D.Dart) hd => ?_, ?_⟩
  · have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
    have e : flipDart S ((d.1, d.2 + 2) : D.Dart) = D.opp (flipDart S d) := by
      obtain ⟨c, i⟩ := d
      simp only [flipDart, Diagram.PD.opp]
      cases S c <;> simp [key]
    show comp (flipDart S ((d.1, d.2 + 2) : D.Dart)) = comp (flipDart S d) ∧
      par (flipDart S ((d.1, d.2 + 2) : D.Dart)) = par (flipDart S d)
    rw [e]
    exact ⟨hm.comp_opp _, hm.par_opp _⟩
  · show Q (comp (flipDart S (c, 0))) (par (flipDart S (c, 0))) =
      Q (comp (flipDart S (c, 1))) (par (flipDart S (c, 1)))
    rw [hf0, hc1, hp1, hQ, hQ]
    exact congrArg _ (hm.apply_eq c)
  · show ¬ SameParam (comp (flipDart S (c, 0))) (comp (flipDart S (c, 1)))
      (par (flipDart S (c, 0))) (par (flipDart S (c, 1)))
    rw [hf0, hc1, hp1]
    exact hm.not_sameParam c
  · show (D.isOver (flipDart S (c, 1)) ^^ S c) = true ↔
      Q.IsOver (comp (flipDart S (c, 1))) (par (flipDart S (c, 1)))
    have hne : ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
      fun h' => hm.not_sameParam c h'.symm
    have hP01 := (hm.apply_eq c).symm
    have hQ01 := (hiff _ _ _ _).2 hP01
    have hodd : D.isOver (flipDart S (c, 1)) = D.oddOver c := by
      cases hc : S c <;> simp [flipDart, hc, h3, D.isOver_eq c 3, PD.oddOver]
    rw [hc1, hp1, hodd, hproj.2 _ _ _ _ hQ01 hne, hL', hL']
    have hodd' := hm.oddOver_iff c
    rw [hP.2 _ _ _ _ hP01 hne] at hodd'
    cases hc : S c
    · rw [axisTurn_of_outBox hK hR _ (hout c hc).1, axisTurn_of_outBox hK hR _ (hout c hc).2,
        Bool.xor_false]
      exact hodd'
    · rw [axisTurn_pi_of_inBox hR (hin c hc).1, axisTurn_pi_of_inBox hR (hin c hc).2,
        rotX_pi_apply_two, rotX_pi_apply_two, neg_lt_neg_iff]
      have hz : L (comp (c, 1)) (par (c, 1)) 2 ≠ L (comp (c, 0)) (par (c, 0)) 2 := fun e =>
        hne (L.injective (eq_of_vertProj_eq_of_apply_two_eq (by rw [← hP.1, ← hP.1, hP01]) e))
      cases ho : D.oddOver c <;> simp [ho] at hodd' ⊢
      · exact lt_of_le_of_ne hodd' hz
      · exact hodd'.le
  · show o.out (flipDart S (c, 0)) = o.out (flipDart S (c, 1)) ↔ 0 < planeDet
      (deriv (Q (comp (flipDart S (c, 0)))) (par (flipDart S (c, 0))))
      (deriv (Q (comp (flipDart S (c, 1)))) (par (flipDart S (c, 1))))
    rw [hf0, hc1, hp1, hQd, hQd]
    cases hc : S c
    · rw [vertProj_deriv_of_outBox hK hR hL' hP (hout c hc).1,
        vertProj_deriv_of_outBox hK hR hL' hP (hout c hc).2]
      simpa [flipDart, hc] using hm.out_eq_iff c
    · rw [vertProj_deriv_of_inBox hR hL' hP (hin c hc).1,
        vertProj_deriv_of_inBox hR hL' hP (hin c hc).2, planeDet_planeFlip, Left.neg_pos_iff]
      have hne := P.planeDet_deriv_ne_zero (hm.apply_eq c) (hm.not_sameParam c)
      have hiffc := hm.out_eq_iff c
      have hfl : o.out (flipDart S (c, 1)) = !o.out (c, 1) := by
        simp only [flipDart, hc, if_true, h3]
        exact o.out_opp (c, 1)
      rw [hfl]
      constructor
      · intro h1
        refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) hne
        rw [hiffc.2 h2] at h1
        cases h0 : o.out (c, 1) <;> rw [h0] at h1 <;> simp at h1
      · intro h1
        have h2 : o.out (c, 0) ≠ o.out (c, 1) := fun h2 => lt_asymm h1 (hiffc.1 h2)
        revert h2
        cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
  · have hf : (fun c : (flipped D S hS).Crossing =>
        Q (comp (flipDart S (c, 0))) (par (flipDart S (c, 0)))) =
        boxFlip K R ∘ fun c : D.Crossing => P (comp (c, 0)) (par (c, 0)) := by
      funext c
      erw [hf0]
      exact hQ _ _
    show Set.BijOn (fun c : (flipped D S hS).Crossing =>
      Q (comp (flipDart S (c, 0))) (par (flipDart S (c, 0)))) Set.univ Q.crossings
    rw [hf, hcr]
    exact ((boxFlip_injective K R).injOn.bijOn_image).comp hm.bijOn
  · obtain ⟨δ, hδ, hs, hfree⟩ := hm.2.2.2.2.2.1 (flipDart S d) hd
    refine ⟨δ, hδ, ?_, fun θ hθ => fun h' => hfree θ hθ ((hmem _ _).1 h')⟩
    show SameParam (comp (flipDart S (flipEdge D S d))) (comp (flipDart S d))
      (par (flipDart S (flipEdge D S d))) (par (flipDart S d) + δ)
    rw [flipEdge, flipDart_flipDart]
    exact hs
  · show D.loops = Nat.card {i : Fin k // ∀ t, Q i t ∉ Q.crossings}
    rw [hm.loops_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr (hmem i t).symm)

end StandardForms.TuraevGenusZero

end
