import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicCircle
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Skein.FiniteType
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchProjection

/-!
# Singular knots from the crossings of a projection

Bringing the branches of some positive crossings of a projection of a knot to one height gives a
singular knot whose resolutions project to the code switched at subsets of these crossings. So
an invariant of order less than their number has alternating sum zero over these switches.
-/

noncomputable section

open Finset Function
open scoped ContDiff

namespace Canon

/-- Velocities with independent shadows are independent. -/
lemma linearIndependent_of_planeCross_shadow_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (h : Link.planeCross (u 0, u 1) (v 0, v 1) ≠ 0) : LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  have e₀ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have e₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  simp at e₀ e₁
  simp only [Link.planeCross] at h
  exact ⟨(mul_eq_zero.1 (show x * (u 0 * v 1 - u 1 * v 0) = 0 by
      linear_combination v 1 * e₀ - v 0 * e₁)).resolve_right h,
    (mul_eq_zero.1 (show y * (u 0 * v 1 - u 1 * v 0) = 0 by
      linear_combination u 0 * e₁ - u 1 * e₀)).resolve_right h⟩

/-- The triple product with a vertical vector is its height times the cross product of the
shadows. -/
lemma tripleProduct_vertical (u v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    tripleProduct u v (r • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) =
      r * Link.planeCross (u 0, u 1) (v 0, v 1) := by
  simp [tripleProduct, Matrix.det_fin_three, Link.planeCross]
  ring

/-- The shadow of a knot in general position meets itself only at the two visits of a crossing. -/
lemma exists_crossing_of_meet {D : LinkDiagram} {K : Knot} (hg : K.1.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin K.1.numComponents × ℝ}
    (hinj : Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ K.1.IsDoublePoint p)
    (hmeet : ∀ c, K.1.shadow (strand (c, true)).1 (strand (c, true)).2 =
      K.1.shadow (strand (c, false)).1 (strand (c, false)).2)
    (i : Fin K.1.numComponents) {s t : ℝ} (h : K.1.shadow i s = K.1.shadow i t)
    (hne : (s : UnitAddCircle) ≠ t) :
    ∃ c b, (s : UnitAddCircle) = (strand (c, b)).2 ∧
      (t : UnitAddCircle) = (strand (c, !b)).2 := by
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hp : Periodic (K.1.shadow i) 1 := fun t => by simp [Link.shadow, K.1.periodic i t]
  have hfr : ∀ x : ℝ, ((Int.fract x : ℝ) : UnitAddCircle) = x := fun x =>
    (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
      ⟨⌊x⌋, by rw [zsmul_eq_mul, mul_one, Int.fract]; ring⟩)
  have hs : ∀ x, K.1.shadow i (Int.fract x) = K.1.shadow i x := fun x =>
    apply_eq_of_unitAddCircle_eq hp (hfr x)
  obtain ⟨⟨c, b⟩, hx⟩ := (hrange (i, Int.fract s)).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
    (i, Int.fract t), ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, fun ⟨_, k, hk⟩ => hne <|
      (hfr s).symm.trans (((QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨-k, by simp only at hk; rw [zsmul_eq_mul, mul_one, hk]; push_cast; ring⟩)).trans (hfr t)),
    by simp only [hs]; exact h.symm⟩
  refine ⟨c, b, by rw [hx, hfr], ?_⟩
  have hmem := fun x => ((hrange (strand x)).1 ⟨x, rfl⟩).1
  have hpair : K.1.shadow i (strand (c, !b)).2 = K.1.shadow i (Int.fract s) := by
    have h₁ := hmeet c
    rw [Subsingleton.elim (strand (c, true)).1 i, Subsingleton.elim (strand (c, false)).1 i] at h₁
    rw [show Int.fract s = (strand (c, b)).2 from (congrArg Prod.snd hx).symm]
    cases b <;> simp [h₁]
  rcases hg.double (i, Int.fract s) (i, (strand (c, !b)).2) (i, Int.fract t)
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (hmem _) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    hpair.symm (by simp only [hs]; exact h) with e | e | e
  · exact absurd (hinj (a₁ := (c, b)) (a₂ := (c, !b))
      (hx.trans (e.trans (Prod.ext (Subsingleton.elim _ _) rfl)))) (by simp)
  · exact absurd ((hfr s).symm.trans ((congrArg (fun x : ℝ => (x : UnitAddCircle))
      (congrArg Prod.snd e)).trans (hfr t))) hne
  · rw [show (strand (c, !b)).2 = Int.fract t from congrArg Prod.snd e, hfr]

/-- Heights over finitely many visits of crossings: at those of `T` the upper branch is `a` above
the lower one, elsewhere nothing changes. -/
lemma exists_heights {m : ℕ} {f₀ : ℝ → ℝ} (hc : ContDiff ℝ ∞ f₀) (hp : Periodic f₀ 1)
    (θ : Fin m × Bool → ℝ) (hθ : ∀ x y, (θ x : UnitAddCircle) = θ y → x = y) (T : Finset (Fin m)) :
    ∃ f : (Fin m → ℝ) → ℝ → ℝ, (∀ a, ContDiff ℝ ∞ (f a)) ∧ (∀ a, Periodic (f a) 1) ∧
      (∀ a c b, f a (θ (c, b)) =
        if c ∈ T ∧ b = true then a c + f₀ (θ (c, false)) else f₀ (θ (c, b))) ∧
      ∀ σ : Fin m → ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => f (fun c => q.1 * σ c) q.2 := by
  have hbump : ∀ x, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧ β (θ x) = 1 ∧
      ∀ y, y ≠ x → β (θ y) = 0 := by
    intro x
    obtain ⟨β, h1, h2, h3, h4⟩ := exists_periodic_bump (F := θ '' {y | y ≠ x})
      (Set.toFinite _) (s := θ x) (by
        rintro _ ⟨y, hy, rfl⟩ ⟨k, hk⟩
        refine hy (hθ y x ?_)
        exact (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr
          ⟨-k, by rw [zsmul_eq_mul, mul_one, hk]; push_cast; ring⟩))
    exact ⟨β, h1, h2, h3, fun y hy => h4 _ ⟨y, hy, rfl⟩⟩
  choose β hβc hβp hβ1 hβ0 using hbump
  refine ⟨fun a t => f₀ t + ∑ c ∈ T, (a c + f₀ (θ (c, false)) - f₀ (θ (c, true))) * β (c, true) t,
    fun a => hc.add (ContDiff.sum fun c _ => contDiff_const.mul (hβc _)),
    fun a t => by simp [hp t, fun x => hβp x t], fun a c b => ?_, fun σ => ?_⟩
  · by_cases h : c ∈ T ∧ b = true
    · obtain ⟨hcT, rfl⟩ := h
      simp only [hcT, true_and, if_true]
      rw [sum_eq_single c (fun d _ hd => by rw [hβ0 _ _ (by simp [Ne.symm hd]), mul_zero])
        (absurd hcT), hβ1]
      ring
    · simp only [if_neg h]
      rw [sum_eq_zero fun d hd => ?_, add_zero]
      rw [hβ0 _ _ fun e => h (by simp only [Prod.mk.injEq] at e; exact ⟨e.1 ▸ hd, e.2⟩), mul_zero]
  · exact (hc.comp contDiff_snd).add (ContDiff.sum fun c _ =>
      (((contDiff_fst.mul contDiff_const).add contDiff_const).sub contDiff_const).mul
        ((hβc _).comp contDiff_snd))

/-- For positive crossings `T` of a projection of a knot there is a singular knot with a double
point for each element of `T`, whose resolution with signs `ε` projects to the code switched at
the crossings with negative sign. -/
theorem exists_singularKnot_of_crossings {D : LinkDiagram} {K : Knot}
    (hD : D.IsProjectionOf K.1) (T : Finset (Fin D.numCrossings))
    (hT : ∀ c ∈ T, D.isPositive c = true) :
    ∃ (S : SingularKnot) (e : T ≃ S.doublePoints), ∀ ε : S.doublePoints → ℤˣ,
      ∃ K' : Knot, S.IsResolution ε K'.type ∧
        (D.switchSet ((univ.filter fun c : T => ε (e c) = -1).map
          (Embedding.subtype _))).IsProjectionOf K'.1 := by
  classical
  obtain ⟨hg, strand, hinj, hrange, hcross, hedge, hfree⟩ := hD
  have hmem : ∀ x, (strand x).2 ∈ Set.Ico (0 : ℝ) 1 ∧ K.1.IsDoublePoint (strand x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hone : K.1.numComponents = 1 := K.2
  have hsub : Subsingleton (Fin K.1.numComponents) := by rw [hone]; infer_instance
  let i₀ : Fin K.1.numComponents := ⟨0, by omega⟩
  let θ : Fin D.numCrossings × Bool → ℝ := fun x => (strand x).2
  have hθ : ∀ x, strand x = (i₀, θ x) := fun x => Prod.ext (Subsingleton.elim _ _) rfl
  have hθinj : Injective θ := fun x y h => hinj (by rw [hθ x, hθ y, h])
  have hθc : ∀ x y, (θ x : UnitAddCircle) = θ y → x = y := fun x y h => hθinj
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using (hmem x).1)
      (by simpa using (hmem y).1)).1 h)
  set γ := K.1.curve i₀ with hγ
  have hγc : ContDiff ℝ ∞ γ := K.1.smooth i₀
  have hγp : Periodic γ 1 := K.1.periodic i₀
  let sh : ℝ → ℝ × ℝ := fun t => (γ t 0, γ t 1)
  have hsh : K.1.shadow i₀ = sh := rfl
  have hshp : Periodic sh 1 := fun t => by simp [sh, hγp t]
  have hcoe : ∀ {f : ℝ → ℝ × ℝ}, Periodic f 1 → ∀ {x y : ℝ},
      (x : UnitAddCircle) = y → f x = f y := fun hf _ _ h => apply_eq_of_unitAddCircle_eq hf h
  have hmeet : ∀ s t : ℝ, sh s = sh t → (s : UnitAddCircle) ≠ t →
      ∃ c b, (s : UnitAddCircle) = θ (c, b) ∧ (t : UnitAddCircle) = θ (c, !b) := fun s t h hne =>
    exists_crossing_of_meet hg hinj hrange (fun c => (hcross c).1) i₀ h hne
  let z : Fin D.numCrossings × Bool → ℝ := fun x => γ (θ x) 2
  -- the heights: at a crossing of `T` both branches at the lower one, then apart by `a`
  obtain ⟨f, hfc, hfp, hfv, hfj⟩ := exists_heights (f₀ := fun t => γ t 2)
    (contDiff_euclidean.1 hγc 2) (fun t => by simp [hγp t]) θ hθc T
  -- the curve
  let P : (Fin D.numCrossings → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) := fun a t =>
    !₂[(sh t).1, (sh t).2, f a t]
  have hPc : ∀ a, ContDiff ℝ ∞ (P a) := fun a => by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [P, sh]
    exacts [contDiff_euclidean.1 hγc 0, contDiff_euclidean.1 hγc 1, hfc a]
  have hPp : ∀ a, Periodic (P a) 1 := fun a t => by simp [P, hshp t, hfp a t]
  have hPd : ∀ a t, deriv (P a) t 0 = (deriv sh t).1 ∧ deriv (P a) t 1 = (deriv sh t).2 := by
    intro a t
    have hd := ((hPc a).differentiable (by simp) t).hasDerivAt
    have hc : ∀ j : Fin 3, HasDerivAt (fun u => P a u j) (deriv (P a) t j) t := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
    have e : sh = fun u => (P a u 0, P a u 1) := funext fun u => by simp [P]
    rw [e, ((hc 0).prodMk (hc 1)).deriv]
    exact ⟨rfl, rfl⟩
  have hPne : ∀ a t, deriv (P a) t ≠ 0 := fun a t h => hg.immersed i₀ t <| by
    obtain ⟨h₀, h₁⟩ := hPd a t
    simp only [h, PiLp.zero_apply] at h₀ h₁
    exact Prod.ext h₀.symm h₁.symm
  have hPsh : ∀ a s t, P a s = P a t → sh s = sh t := fun a s t h => by
    have h₀ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simp [P] at h₀ h₁
    exact Prod.ext h₀ h₁
  have hPf : ∀ a s t, P a s = P a t → f a s = f a t := fun a s t h => by
    simpa [P] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have hfcoe : ∀ a {x y : ℝ}, (x : UnitAddCircle) = y → f a x = f a y := fun a {x y} h =>
    apply_eq_of_unitAddCircle_eq (hfp a) h
  have hPcoe : ∀ a {x y : ℝ}, (x : UnitAddCircle) = y → P a x = P a y := fun a {x y} h => by
    simp only [P, hcoe hshp h, hfcoe a h]
  have hz : ∀ c, z (c, false) < z (c, true) := fun c => by
    have := (hcross c).2.1
    simpa [hθ, z] using this
  have hshpair : ∀ c b, sh (θ (c, b)) = sh (θ (c, !b)) := fun c b => by
    have h := (hcross c).1
    simp only [hθ, hsh] at h
    cases b <;> simp [h]
  -- the double points of the curve
  have hPmeet : ∀ a s t, P a s = P a t → (s : UnitAddCircle) ≠ t → ∃ c ∈ T, a c = 0 ∧
      ∃ b, (s : UnitAddCircle) = θ (c, b) ∧ (t : UnitAddCircle) = θ (c, !b) := by
    intro a s t h hne
    obtain ⟨c, b, hs, ht⟩ := hmeet s t (hPsh a s t h) hne
    have e := hPf a s t h
    rw [hfcoe a hs, hfcoe a ht, hfv, hfv] at e
    by_cases hc : c ∈ T
    · refine ⟨c, hc, ?_, b, hs, ht⟩
      cases b <;> simp [hc] at e <;> linarith
    · have := hz c
      cases b <;> simp [hc] at e <;> linarith
  have hPdp : ∀ c, c ∈ T → P (fun _ => 0) (θ (c, true)) = P (fun _ => 0) (θ (c, false)) := by
    intro c hc
    simp [P, hfv, hc, hshpair c true]
  let S : SingularKnot :=
    { toFun := P fun _ => 0
      smooth := hPc _
      periodic := hPp _
      deriv_ne_zero := hPne _
      eq_or_eq := fun r s t hs ht => by
        by_contra h
        simp only [not_or] at h
        obtain ⟨hrs, hrt, hst⟩ := h
        obtain ⟨c, b, er, es⟩ := hmeet r s (hPsh _ r s hs) hrs
        obtain ⟨c', b', er', et⟩ := hmeet r t (hPsh _ r t ht) hrt
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hθc _ _ (er.symm.trans er'))
        exact hst (es.trans et.symm)
      transverse := fun s t h hne => by
        obtain ⟨c, -, -, b, hs, ht⟩ := hPmeet _ s t h hne
        have hds : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → deriv sh x = deriv sh y := fun {x y} e =>
          hcoe (fun u => by
            rw [← deriv_comp_add_const sh 1 u, show (fun v => sh (v + 1)) = sh from funext hshp]) e
        have hc := hg.transverse (strand (c, b)) (strand (c, !b)) (hmem _).1 (hmem _).1
          (hinj.ne (by simp)) (by rw [hθ, hθ, hsh]; exact hshpair c b)
        rw [hθ, hθ, hsh, ← hds hs, ← hds ht] at hc
        exact linearIndependent_of_planeCross_shadow_ne_zero (by
          rw [(hPd _ _).1, (hPd _ _).2, (hPd _ _).1, (hPd _ _).2]; exact hc)
      finite_doublePoints := (Set.finite_range fun c : T => P (fun _ => 0) (θ (c, false))).subset
        fun p ⟨s, t, hne, hs, ht⟩ => by
          obtain ⟨c, hc, -, b, hs', -⟩ := hPmeet _ s t (hs.trans ht.symm) hne
          refine ⟨⟨c, hc⟩, ?_⟩
          rw [← hs, hPcoe _ hs']
          cases b
          · rfl
          · exact (hPdp c hc).symm }
  have hS : ∀ c : T, P (fun _ => 0) (θ (c.1, false)) ∈ S.doublePoints := fun c =>
    SingularKnot.mem_doublePoints.2 ⟨θ (c.1, true), θ (c.1, false),
      fun h => by simpa using hθc _ _ h, hPdp c c.2, rfl⟩
  let e : T ≃ S.doublePoints := Equiv.ofBijective (fun c => ⟨_, hS c⟩) <| by
    refine ⟨fun c d h => ?_, fun p => ?_⟩
    · by_contra hcd
      have h' : P (fun _ => 0) (θ (c.1, false)) = P (fun _ => 0) (θ (d.1, false)) :=
        congrArg Subtype.val h
      have hne : (θ (c.1, false) : UnitAddCircle) ≠ θ (d.1, false) := fun e =>
        hcd (Subtype.ext (congrArg Prod.fst (hθc _ _ e)))
      obtain ⟨c', -, -, b, h₁, h₂⟩ := hPmeet _ _ _ h' hne
      exact hcd (Subtype.ext ((congrArg Prod.fst (hθc _ _ h₁)).trans
        (congrArg Prod.fst (hθc _ _ h₂)).symm))
    · obtain ⟨s, t, hne, hs, ht⟩ := SingularKnot.mem_doublePoints.1 p.2
      obtain ⟨c, hc, -, b, hs', -⟩ := hPmeet _ s t (hs.trans ht.symm) hne
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      rw [← hs]
      show P (fun _ => 0) (θ (c, false)) = P (fun _ => 0) s
      rw [hPcoe _ hs']
      cases b
      · rfl
      · exact (hPdp c hc).symm
  refine ⟨S, e, fun ε => ?_⟩
  let σ : Fin D.numCrossings → ℝ := fun c => if h : c ∈ T then ((ε (e ⟨c, h⟩) : ℤ) : ℝ) else 1
  have hσ : ∀ c, σ c = 1 ∨ σ c = -1 := fun c => by
    simp only [σ]
    split
    · rcases Int.units_eq_one_or (ε (e ⟨c, ‹_›⟩)) with h | h <;> simp [h]
    · exact Or.inl rfl
  let H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u => P fun c => u * σ c
  have hinjH : ∀ u ≠ 0, ∀ s t, H u s = H u t → (s : UnitAddCircle) = t := fun u hu s t h => by
    by_contra hne
    obtain ⟨c, -, h0, -⟩ := hPmeet _ s t h hne
    rcases hσ c with h' | h' <;> simp [h', hu] at h0
  let mk : ∀ u : ℝ, u ≠ 0 → Knot := fun u hu =>
    Knot.ofCurve (H u) (hPc _) (hPp _) (hPne _) (hinjH u hu)
  let F : Fin K.1.numComponents → ℝ → ℝ := fun _ => f fun c => 1 * σ c
  have hsep : K.1.SeparatesDoublePoints F := fun p q hp hq h h' => by
    obtain ⟨i, s⟩ := p
    obtain ⟨j, t⟩ := q
    obtain rfl : i = i₀ := Subsingleton.elim _ _
    obtain rfl : j = i₀ := Subsingleton.elim _ _
    refine congrArg (Prod.mk i₀) ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by simpa using hp) (by simpa using hq)).1 (hinjH 1 one_ne_zero s t ?_))
    simp only [H, P]
    rw [show sh s = sh t from h, show f (fun c => 1 * σ c) s = f (fun c => 1 * σ c) t from h']
  let K₁ : Knot := ⟨K.1.withHeight hg F (fun _ => hfc _) (fun _ => hfp _) hsep, K.2⟩
  refine ⟨K₁, ⟨H, ⟨?_, ?_, fun u hu => ⟨mk u hu.1.ne', rfl⟩, ?_⟩, K₁, rfl, rfl⟩, ?_⟩
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [H, P, sh, uncurry]
    · exact (contDiff_euclidean.1 hγc 0).comp contDiff_snd
    · exact (contDiff_euclidean.1 hγc 1).comp contDiff_snd
    · exact hfj σ
  · simp [H, S]
  · intro p s t hs ht hne
    obtain ⟨c, hc, -, b, hs', ht'⟩ := hPmeet (fun _ => 0) s t (hs.trans ht.symm) hne
    have hp : p = e ⟨c, hc⟩ := Subtype.ext (by
      show (p : EuclideanSpace ℝ (Fin 3)) = P (fun _ => 0) (θ (c, false))
      rw [← hs]
      show P (fun _ => 0) s = _
      rw [hPcoe _ hs']
      cases b
      · rfl
      · exact hPdp c hc)
    have hHc : ∀ u {x y : ℝ}, (x : UnitAddCircle) = y → H u x = H u y := fun u {x y} h => hPcoe _ h
    have hdiff : ∀ u, H u s - H u t =
        (u * ((if b then 1 else -1) * σ c)) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      intro u
      rw [hHc u hs', hHc u ht']
      ext j
      fin_cases j <;> cases b <;> simp [H, P, hfv, hc, hshpair c true]
    have hd : deriv (fun u => H u s - H u t) 0 =
        ((if b then 1 else -1) * σ c) • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      rw [funext hdiff]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const _).smul_const
        (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3))).deriv.trans (by rw [one_mul])
    have hds : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → deriv sh x = deriv sh y := fun {x y} e =>
      hcoe (fun u => by
        rw [← deriv_comp_add_const sh 1 u, show (fun v => sh (v + 1)) = sh from funext hshp]) e
    have hpc := (hcross c).2.2.1 (hT c hc)
    simp only [hθ, hsh, Link.planeCross] at hpc
    have hs2 : σ c * σ c = 1 := by rcases hσ c with h | h <;> simp [h]
    rw [hd, hp, show ((ε (e ⟨c, hc⟩) : ℤ) : ℝ) = σ c by simp [σ, hc], tripleProduct_vertical,
      (hPd _ _).1, (hPd _ _).2, (hPd _ _).1, (hPd _ _).2, hds hs', hds ht']
    simp only [Link.planeCross]
    cases b <;> simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] <;>
      nlinarith
  · set U : Finset (Fin D.numCrossings) :=
      (univ.filter fun c : T => ε (e c) = -1).map (Embedding.subtype _)
    have hU : ∀ c, c ∈ U ↔ σ c = -1 := fun c => by
      by_cases h : c ∈ T
      · simp only [U, σ, h, dite_true, mem_map, mem_filter, mem_univ, true_and,
          Embedding.subtype_apply]
        constructor
        · rintro ⟨d, hd, rfl⟩
          rw [hd, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        · intro hc
          refine ⟨⟨c, h⟩, (Int.units_eq_one_or _).resolve_left fun h' => ?_, rfl⟩
          rw [h', Units.val_one, Int.cast_one] at hc
          norm_num at hc
      · simp only [U, σ, h, dite_false, mem_map]
        exact iff_of_false (fun ⟨d, _, hd⟩ => h (hd ▸ d.2)) (by norm_num)
    have hproj := LinkDiagram.isProjectionOf_withHeight hg hinj hrange hcross hedge hfree
      (hf := fun _ => hfc _) (hp := fun _ => hfp _) (hsep := hsep) U fun c => by
        have := hz c
        simp only [LinkDiagram.switchVisits, hθ, hfv]
        rcases hσ c with h | h
        · have hn : c ∉ U := fun h' => by rw [hU, h] at h'; norm_num at h'
          by_cases hc : c ∈ T
          · simp [hn, hc, h]
          · simp [hn, hc]; linarith
        · have hm : c ∈ U := (hU c).2 h
          have hc : c ∈ T := by
            by_contra hc
            simp [σ, hc] at h
            norm_num at h
          simp [hm, hc, h]
    exact hproj

open scoped Classical in
/-- An invariant of order less than the number of some positive crossings of a projection has
alternating sum zero over knots with the codes switched at these crossings. -/
theorem IsVassiliev.exists_alternatingSum_switchSet {A : Type*} [AddCommGroup A] {n : ℤ}
    {v : KnotType → A} (hv : IsVassiliev n v) {D : LinkDiagram} {K : Knot}
    (hD : D.IsProjectionOf K.1) (T : Finset (Fin D.numCrossings))
    (hT : ∀ c ∈ T, D.isPositive c = true) (hn : n < T.card) :
    ∃ K' : Finset (Fin D.numCrossings) → Knot,
      (∀ U ∈ T.powerset, (D.switchSet U).IsProjectionOf (K' U).1) ∧
      ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card • v (K' U).type = 0 := by
  obtain ⟨S, e, h⟩ := exists_singularKnot_of_crossings hD T hT
  choose K' hres hproj using h
  have hc : S.numDoublePoints = T.card := by
    have := Fintype.card_congr e
    simp only [Fintype.card_coe] at this
    exact this.symm
  have h0 := hv S (by rw [hc]; exact hn) (fun ε => (K' ε).type) hres
  let neg : (S.doublePoints → ℤˣ) → Finset (Fin D.numCrossings) :=
    fun ε => (univ.filter fun c : T => ε (e c) = -1).map (Embedding.subtype _)
  let sgn : Finset (Fin D.numCrossings) → S.doublePoints → ℤˣ :=
    fun U p => if (e.symm p : Fin D.numCrossings) ∈ U then -1 else 1
  have hmem : ∀ ε, neg ε ∈ T.powerset := fun ε => mem_powerset.2 fun c hc => by
    obtain ⟨d, -, rfl⟩ := mem_map.1 hc
    exact d.2
  have hleft : ∀ ε, sgn (neg ε) = ε := fun ε => funext fun p => by
    rcases Int.units_eq_one_or (ε p) with h | h <;>
      simp [sgn, neg, h, -EmbeddingLike.apply_eq_iff_eq]
  have hright : ∀ U ∈ T.powerset, neg (sgn U) = U := fun U hU => by
    ext c
    simp only [neg, sgn, mem_map, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply,
      Embedding.subtype_apply]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_contra hd'
      rw [if_neg hd'] at hd
      exact absurd hd (by decide)
    · exact fun hc => ⟨⟨c, mem_powerset.1 hU hc⟩, by simp [hc], rfl⟩
  refine ⟨fun U => K' (sgn U), fun U hU => ?_, Eq.trans ?_ h0⟩
  · have := hproj (sgn U)
    rwa [show (univ.filter fun c : T => sgn U (e c) = -1).map (Embedding.subtype _) = U from
      hright U hU] at this
  symm
  rw [SingularKnot.resolutionSum]
  refine sum_nbij' neg sgn (fun ε _ => hmem ε) (fun U _ => mem_univ _) (fun ε _ => hleft ε)
    hright fun ε _ => ?_
  simp only [hleft]
  congr 1
  rw [card_map, prod_units_eq_neg_one_pow]
  congr 1
  exact (card_bij (fun c _ => e c) (fun c hc => by simpa using hc)
    (fun c _ d _ h => e.injective h)
    (fun p hp => ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩)).symm

end Canon
