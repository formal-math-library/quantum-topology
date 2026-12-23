/-
General position and standard vertical ends of a tangle depend only on its image: both
properties survive the reversal of components and a change of parametrisation, hence pass between
any two tangles in one box with the same image.
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Tangle.EvenTangle
import Canon.Tangle.Diagram

/-!
# Properties of a tangle that depend only on its image

* `TangleB.hasGenericProjection_of_jets`: general position passes to a tangle with the same image
  whose velocities are nonzero multiples of those of the given tangle.
* `TangleB.hasGenericProjection_of_carrier_eq`: of two tangles in one box with the same image, one
  is in generic position as soon as the other is.
* `TangleB.isEvenTangle_of_carrier_eq`: of two tangles in one box with the same image, one has
  standard vertical ends as soon as the other has.
* `TangleB.IsReparam.hasGenericProjection`, `TangleB.IsReparam.isEvenTangle`: the special case of a
  change of parametrisation.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Velocities after a change of parametrisation -/

section Via

variable {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)}
  {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}

/-- The velocity of an arc of a reparametrised tangle at a parameter of `[0, 1]` is the velocity
of the original arc at the new parameter, multiplied by the derivative of the parameter change. -/
theorem IsReparamVia.deriv_arc_eq (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (T'.arc (σ i)) t = deriv (φ i) t • deriv (T.arc i) (φ i t) := by
  have hd2 : DifferentiableAt ℝ (T.arc i) (φ i t) :=
    ((T.arc_contDiff i).differentiable (by simp)) _
  have hcomp : HasDerivAt (fun t => T.arc i (φ i t)) (deriv (φ i) t • deriv (T.arc i) (φ i t)) t :=
    hd2.hasDerivAt.scomp t ((h.arc_diffeo i).hasDerivAt t)
  rw [deriv_eq_of_eqOn_Icc ht ((T'.arc_contDiff (σ i)).differentiable (by simp) t)
    hcomp.differentiableAt (fun u hu => h.arc_eq i hu), hcomp.deriv]

/-- The velocity of a closed component of a reparametrised tangle is the velocity of the original
component at the new parameter, multiplied by the derivative of the parameter change. -/
theorem IsReparamVia.deriv_circle_eq (h : T.IsReparamVia T' σ τ φ ψ) (k : Fin c) (t : ℝ) :
    deriv (T'.circle (τ k)) t = deriv (ψ k) t • deriv (T.circle k) (ψ k t) := by
  have hd2 : DifferentiableAt ℝ (T.circle k) (ψ k t) :=
    ((T.circle_contDiff k).differentiable (by simp)) _
  have hcomp : HasDerivAt (fun t => T.circle k (ψ k t))
      (deriv (ψ k) t • deriv (T.circle k) (ψ k t)) t :=
    hd2.hasDerivAt.scomp t ((h.circle_diffeo k).hasDerivAt t)
  have e : T'.circle (τ k) = fun t => T.circle k (ψ k t) := funext (h.circle_eq k)
  rw [e, hcomp.deriv]

end Via

/-! ### General position -/

/-- The projection to the `(x, z)`-plane commutes with multiplication by a real number. -/
theorem proj_smul (l : ℝ) (v : ℝ × ℝ × ℝ) : proj (l • v) = l • proj v :=
  rfl

/-- The determinant of two vectors of the plane is bilinear. -/
theorem det2_smul_smul (l l' : ℝ) (u v : ℝ × ℝ) :
    det2 (l • u) (l' • v) = l * l' * det2 u v := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- General position passes from a tangle `T` to a tangle `T'` with the same image, provided that
every point of `T'` with its velocity is a point of `T` with its velocity up to multiplying the
velocity by a nonzero number. -/
theorem hasGenericProjection_of_jets {T T' : TangleB a c} (hc : T'.carrier = T.carrier)
    (hj : ∀ j ∈ T'.jets, ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = l • v)
    (h : T.HasGenericProjection) : T'.HasGenericProjection := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hjm => ?_, fun j hjm j' hjm' hne hp => ?_, ?_⟩
  · obtain ⟨l, hl, v, hv, e⟩ := hj j hjm
    rw [e, proj_smul]
    exact smul_ne_zero hl (h1 _ hv)
  · obtain ⟨l, hl, v, hv, e⟩ := hj j hjm
    obtain ⟨l', hl', v', hv', e'⟩ := hj j' hjm'
    rw [e, e', proj_smul, proj_smul, det2_smul_smul]
    exact mul_ne_zero (mul_ne_zero hl hl') (h2 _ hv _ hv' hne hp)
  · rw [hc]
    exact h3

/-- Every point of a tangle with some components reversed, with its velocity, is a point of the
tangle with its velocity up to the sign of the velocity. -/
theorem exists_mem_jets_of_mem_jets_reverse (T : TangleB a c) (s : Fin a → Bool)
    (r : Fin c → Bool) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (T.reverse s r).jets) :
    ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = l • v := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · refine ⟨if s i then -1 else 1, by split_ifs <;> norm_num,
      deriv (T.arc i) (revParam (s i) t), Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc (s i) ht,
        rfl⟩, ?_⟩
    exact deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t
  · refine ⟨if r k then -1 else 1, by split_ifs <;> norm_num,
      deriv (T.circle k) (negParam (r k) t), Or.inr ⟨k, negParam (r k) t, rfl⟩, ?_⟩
    show deriv (fun t => T.circle k (negParam (r k) t)) t = _
    cases r k
    · simp [negParam]
    · simp [negParam, deriv_comp_neg]

/-- Every point of a reparametrised tangle, with its velocity, is a point of the original tangle
with its velocity up to multiplying the velocity by a nonzero (indeed positive) number. -/
theorem IsReparam.exists_mem_jets {T T' : TangleB a c} (h : T.IsReparam T')
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T'.jets) :
    ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = l • v := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  rcases hj with ⟨i', t, ht, rfl⟩ | ⟨k', t, rfl⟩
  · obtain ⟨i, rfl⟩ := σ.surjective i'
    refine ⟨deriv (φ i) t, ((h.arc_diffeo i).deriv_pos t).ne', deriv (T.arc i) (φ i t), ?_,
      h.deriv_arc_eq i ht⟩
    show (T'.arc (σ i) t, _) ∈ T.jets
    rw [h.arc_eq i ht]
    exact Or.inl ⟨i, φ i t, (h.arc_diffeo i).mem_Icc (h.arc_zero i) (h.arc_one i) ht, rfl⟩
  · obtain ⟨k, rfl⟩ := τ.surjective k'
    refine ⟨deriv (ψ k) t, ((h.circle_diffeo k).deriv_pos t).ne', deriv (T.circle k) (ψ k t), ?_,
      h.deriv_circle_eq k t⟩
    show (T'.circle (τ k) t, _) ∈ T.jets
    rw [h.circle_eq k t]
    exact Or.inr ⟨k, ψ k t, rfl⟩

/-- A tangle in generic position stays in generic position when some of its components are
reversed. -/
theorem hasGenericProjection_reverse {T : TangleB a c} (s : Fin a → Bool) (r : Fin c → Bool)
    (h : T.HasGenericProjection) : (T.reverse s r).HasGenericProjection :=
  hasGenericProjection_of_jets (carrier_reverse T s r)
    (fun _ hj => exists_mem_jets_of_mem_jets_reverse T s r hj) h

/-- A reparametrisation of a tangle in generic position is in generic position. -/
theorem IsReparam.hasGenericProjection {T T' : TangleB a c} (h : T.IsReparam T')
    (hg : T.HasGenericProjection) : T'.HasGenericProjection :=
  hasGenericProjection_of_jets h.carrier_eq.symm (fun _ hj => h.exists_mem_jets hj) hg

/-- General position depends only on the image: of two tangles in one box with the same image,
the second is in generic position as soon as the first is. -/
theorem hasGenericProjection_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) (h : T.HasGenericProjection) :
    T'.HasGenericProjection := by
  obtain ⟨s, r, hrep⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact hrep.hasGenericProjection (hasGenericProjection_reverse s r h)

/-! ### Standard vertical ends -/

/-- A tangle with standard vertical ends keeps them when some of its components are reversed. -/
theorem isEvenTangle_reverse {m n : ℕ} {T : TangleB a c} (s : Fin a → Bool) (r : Fin c → Bool)
    (h : T.IsEvenTangle m n) : (T.reverse s r).IsEvenTangle m n := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun i => ?_⟩
  · rw [← h2]
    exact range_endPoint_congr rfl (carrier_reverse T s r)
  · obtain ⟨ε, hε, hv⟩ := h3 i
    refine ⟨ε, hε, fun t ht => ?_⟩
    have hd : deriv ((T.reverse s r).arc i) t =
        (if s i then (-1 : ℝ) else 1) • deriv (T.arc i) (revParam (s i) t) :=
      deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t
    have hmem : revParam (s i) t ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
      cases s i
      · exact ht
      · rcases ht with ht | ht
        · exact Or.inr ⟨by simp only [revParam, if_true]; linarith [ht.2],
            by simp only [revParam, if_true]; linarith [ht.1]⟩
        · exact Or.inl ⟨by simp only [revParam, if_true]; linarith [ht.2],
            by simp only [revParam, if_true]; linarith [ht.1]⟩
    obtain ⟨e1, e2⟩ := hv _ hmem
    rw [hd]
    exact ⟨by rw [Prod.smul_fst, e1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

/-- A reparametrisation of a tangle with standard vertical ends has standard vertical ends. -/
theorem IsReparam.isEvenTangle {m n : ℕ} {T T' : TangleB a c} (h : T.IsReparam T')
    (he : T.IsEvenTangle m n) : T'.IsEvenTangle m n := by
  obtain ⟨h1, h2, h3⟩ := he
  have hc := h.carrier_eq
  have hh := h.height_eq
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨hh.symm.trans h1, ?_, fun i' => ?_⟩
  · rw [← h2]
    exact (range_endPoint_congr hh hc).symm
  · obtain ⟨i, rfl⟩ := σ.surjective i'
    obtain ⟨ε, hε, hv⟩ := h3 i
    have hd := h.arc_diffeo i
    have hgd : IsIncrDiffeo (Function.invFun (φ i)) := hd.invFun
    have hg0 : Function.invFun (φ i) 0 = 0 := by
      conv_lhs => rw [← h.arc_zero i]
      exact hd.invFun_apply 0
    have hg1 : Function.invFun (φ i) 1 = 1 := by
      conv_lhs => rw [← h.arc_one i]
      exact hd.invFun_apply 1
    have hgε : 0 < Function.invFun (φ i) ε := by
      rw [← hg0]
      exact hgd.strictMono hε
    have hgε' : Function.invFun (φ i) (1 - ε) < 1 := by
      rw [← hg1]
      exact hgd.strictMono (by linarith)
    refine ⟨min (min (Function.invFun (φ i) ε) (1 - Function.invFun (φ i) (1 - ε))) 1,
      lt_min (lt_min hgε (by linarith)) one_pos, fun t ht => ?_⟩
    have hle1 := min_le_right (min (Function.invFun (φ i) ε)
      (1 - Function.invFun (φ i) (1 - ε))) 1
    have hle2 := (min_le_left (min (Function.invFun (φ i) ε)
      (1 - Function.invFun (φ i) (1 - ε))) 1).trans (min_le_left _ _)
    have hle3 := (min_le_left (min (Function.invFun (φ i) ε)
      (1 - Function.invFun (φ i) (1 - ε))) 1).trans (min_le_right _ _)
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans hle1⟩
      · exact ⟨by linarith [ht.1], ht.2⟩
    have hmem : φ i t ∈ Icc 0 ε ∪ Icc (1 - ε) 1 := by
      rcases ht with ht | ht
      · refine Or.inl ⟨?_, ?_⟩
        · rw [← h.arc_zero i]
          exact hd.strictMono.monotone ht.1
        · rw [← hd.apply_invFun ε]
          exact hd.strictMono.monotone (ht.2.trans hle2)
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← hd.apply_invFun (1 - ε)]
          exact hd.strictMono.monotone (by linarith [ht.1])
        · rw [← h.arc_one i]
          exact hd.strictMono.monotone ht.2
    obtain ⟨e1, e2⟩ := hv _ hmem
    rw [h.deriv_arc_eq i ht01]
    exact ⟨by rw [Prod.smul_fst, e1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, e2, smul_zero]⟩

/-- Standard vertical ends depend only on the image: of two tangles in one box with the same
image, the second has standard vertical ends as soon as the first has. -/
theorem isEvenTangle_of_carrier_eq {m n : ℕ} {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) (h : T.IsEvenTangle m n) :
    T'.IsEvenTangle m n := by
  obtain ⟨s, r, hrep⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact hrep.isEvenTangle (isEvenTangle_reverse s r h)

end TangleB
