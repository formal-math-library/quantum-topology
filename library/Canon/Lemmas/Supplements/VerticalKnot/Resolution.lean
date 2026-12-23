/-
Vertically framed knots over generically immersed closed curves.
-/
import Canon.Lemmas.Diagram.SurfaceDoublePoints
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs

/-!
# Every generic closed curve carries a vertically framed knot

A generically immersed closed curve of the interior of a surface is the projection of a vertically
framed knot, and every resolution of its self-crossings occurs: at each double point the strand
that passes above may be chosen freely.

* `Supplements.VerticalKnot.exists_periodic_interpolation`: smooth functions of period `1` with
  prescribed values at finitely many points of the circle.
* `Supplements.VerticalKnot.finite_doubleTimes`: a generic closed curve passes only at finitely
  many times through a double point.
* `Supplements.VerticalKnot.exists_isVerticalKnot`: the knot with a given resolution.
-/

open scoped Manifold ContDiff
open Set Function Skein

namespace Supplements.VerticalKnot

/-- **Interpolation on the circle.**  At finitely many points of the circle a smooth function of
period `1` takes any prescribed values. -/
theorem exists_periodic_interpolation (D : Finset (AddCircle (1 : ℝ))) (v : AddCircle (1 : ℝ) → ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Periodic h 1 ∧
      ∀ t : ℝ, (t : AddCircle (1 : ℝ)) ∈ D → h t = v t := by
  classical
  choose p hp using fun a : AddCircle (1 : ℝ) => QuotientAddGroup.mk_surjective a
  let w : ℝ → ℝ := fun t => 1 - Real.cos (t * (2 * Real.pi))
  have hw : ∀ t, w t = 0 ↔ ∃ k : ℤ, (k : ℝ) = t := fun t => by
    simp only [w, sub_eq_zero, eq_comm (a := (1 : ℝ)), Real.cos_eq_one_iff]
    exact exists_congr fun k => ⟨fun h => mul_right_cancel₀ (by positivity) h, fun h => by rw [h]⟩
  have hw0 : ∀ (t : ℝ) (a : AddCircle (1 : ℝ)), w (t - p a) = 0 ↔ (t : AddCircle (1 : ℝ)) = a := by
    intro t a
    rw [hw, ← sub_eq_zero (a := (t : AddCircle (1 : ℝ)))]
    conv_rhs => rw [← hp a]
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp
  have hwp : Periodic w 1 := fun t => by
    simp only [w, add_mul, one_mul, Real.cos_add_two_pi]
  refine ⟨fun t => ∑ a ∈ D, v a * ∏ b ∈ D.erase a, w (t - p b) / w (p a - p b), ?_, ?_, ?_⟩
  · refine ContDiff.sum fun a _ => contDiff_const.mul (contDiff_prod fun b _ => ?_)
    simp only [w]
    fun_prop
  · intro t
    refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
    rw [add_sub_right_comm, hwp]
  · intro t ht
    have h1 : ∀ b, w (t - p b) = w (p (t : AddCircle (1 : ℝ)) - p b) := by
      intro b
      have h0 : ((p (t : AddCircle (1 : ℝ)) - t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact hp _
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 h0
      rw [zsmul_one] at hk
      have := hwp.int_mul k (t - p b)
      rw [mul_one] at this
      rw [← this]
      congr 1
      linarith
    beta_reduce
    rw [Finset.sum_eq_single (t : AddCircle (1 : ℝ))]
    · rw [Finset.prod_eq_one, mul_one]
      intro b hb
      rw [h1, div_self]
      rw [← h1, Ne, hw0]
      exact (Finset.ne_of_mem_erase hb).symm
    · intro a _ hat
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hat.symm, ht⟩), mul_zero]
      rw [(hw0 t _).2 rfl, zero_div]
    · exact fun h => absurd ht h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **Double times are finite in number.**  A generically immersed closed curve passes only at
finitely many times through a point that it meets twice. -/
theorem finite_doubleTimes [T2Space S] {α : C(AddCircle (1 : ℝ), S)}
    (hα : Surface.IsGenericLoop I α) : {a | ∃ b, b ≠ a ∧ α b = α a}.Finite := by
  obtain ⟨hs, hv, h3, hli⟩ := hα
  have hfin := Diagram.finite_doublePoints_of_contMDiff (ι := Unit) (T := 1) (J := I)
    (f := fun _ t => α (t : AddCircle (1 : ℝ))) one_pos (fun _ => hs.of_le (by norm_cast))
    (fun _ t => by simp)
    (fun _ t h0 => hv t (by rw [Surface.loopVelocity, h0]; rfl))
    (fun _ _ s t he hne => hli s t (fun e => hne ⟨rfl, ?_⟩) he)
  · refine Set.Finite.of_finite_fibers α (hfin.subset ?_) fun p _ => ?_
    · rintro p ⟨a, ⟨b, hba, hab⟩, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
      refine ⟨(), (), s, t, rfl, hab, fun ⟨_, k, hk⟩ => hba ?_⟩
      rw [mul_one] at hk
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
      refine (AddCircle.coe_eq_zero_iff _).2 ⟨-k, ?_⟩
      simp only [neg_smul, zsmul_one]
      linarith
    · obtain ⟨a, ⟨b, hba, hab⟩, rfl⟩ := ‹p ∈ _›
      refine (toFinite {a, b}).subset fun c hc => ?_
      rcases h3 b a c hab hc.2.symm with e | e | e
      · exact absurd e hba
      · exact Or.inl e.symm
      · exact Or.inr e.symm
  · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at e
    obtain ⟨k, hk⟩ := e
    exact ⟨k, by rw [← hk]; simp⟩

variable [IsManifold I ∞ S] {n : ℕ}

/-- **Every resolution of a generic closed curve is a vertically framed knot.**  Let `α` be a
generically immersed closed curve of the interior and let `over` say, for any two times at which
`α` is at the same point, which of the two strands passes above.  There is a vertically framed knot
over `α` with these crossings. -/
theorem exists_isVerticalKnot [T2Space S] {α : C(AddCircle (1 : ℝ), S)}
    (hα : Surface.IsGenericLoop I α) (hint : ∀ a, α a ∈ I.interior S)
    (over : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → Prop)
    (hover : ∀ a b, a ≠ b → α a = α b → (over a b ↔ ¬ over b a)) :
    ∃ (W : FramedWeb I S n) (h : ℝ → ℝ), W.IsVerticalKnot α ∧ ContDiff ℝ ∞ h ∧ Periodic h 1 ∧
      W.frames = webFrames (fun _ : Fin 1 =>
        verticalCurve I (fun t : ℝ => α (t : AddCircle (1 : ℝ))) h) (Fin.elim0 : Fin 0 → _) ∧
      ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ t →
        α (s : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) → (over s t ↔ h t < h s) := by
  classical
  have hfin := finite_doubleTimes hα
  obtain ⟨h, hh, hp, hv⟩ := exists_periodic_interpolation hfin.toFinset
    fun a => if ∃ b, b ≠ a ∧ α b = α a ∧ over a b then 1 else 0
  -- at a double point the strand above has the height `1` and the other the height `0`
  have hval : ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ t →
      α (s : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) →
        h s = if over s t then 1 else 0 := by
    intro s t hne he
    rw [hv s (hfin.mem_toFinset.2 ⟨t, hne.symm, he.symm⟩)]
    refine if_congr ⟨?_, fun ho => ⟨t, hne.symm, he.symm, ho⟩⟩ rfl rfl
    rintro ⟨b, hb, hbe, ho⟩
    rcases hα.2.2.1 b s t hbe he with e | e | e
    · exact absurd e hb
    · exact absurd e hne
    · exact e ▸ ho
  have hord : ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ t →
      α (s : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) → (over s t ↔ h t < h s) := by
    intro s t hne he
    have := hover s t hne he
    rw [hval s t hne he, hval t s hne.symm he.symm]
    by_cases ho : over s t <;> by_cases ho' : over t s <;> simp_all
  have hpar : IsWebParam n (fun _ : Fin 1 =>
      verticalCurve I (fun t : ℝ => α (t : AddCircle (1 : ℝ))) h) (Fin.elim0 : Fin 0 → _) := by
    refine isWebParam_verticalCurve hα.1 hh (fun t => by simp) hp
      (fun t h0 => hα.2.1 t (by rw [Surface.loopVelocity, h0]; rfl)) (fun t => hint t)
      fun s t he hst => ?_
    by_cases hne : (s : AddCircle (1 : ℝ)) = t
    · rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hne
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, by rw [zsmul_one] at hk; linarith⟩
    · have h1 := hord s t hne he
      have h2 := hord t s (Ne.symm hne) he.symm
      have h3 := hover s t hne he
      rw [hst] at h1 h2
      simp only [lt_irrefl, iff_false] at h1 h2
      exact absurd (h3.2 h2) h1
  obtain ⟨W, hfr, hvert, hst⟩ := exists_framedWeb_verticalCurve hpar
  exact ⟨W, h, FramedWeb.isVerticalKnot_of_verticalCurve (fun _ => rfl) hpar hfr hvert hst, hh, hp,
    hfr, hord⟩

end Supplements.VerticalKnot
