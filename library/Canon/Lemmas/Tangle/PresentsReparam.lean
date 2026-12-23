/-
The code of the plane diagram of a tangle survives a change of parametrisation.
-/
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.Raw.Presents

/-!
# Codes of plane diagrams and changes of parametrisation

A code `P` with an orientation `o` that is read off the plane diagram of a tangle `T` is also
read off the plane diagram of every tangle `T'` obtained from `T` by an orientation-preserving
change of parametrisation (`TangleB.RawPD.Presents.of_isReparam`): the two tangles have the same
points, the same crossings, and velocities that differ by positive factors.

A marking of `T` is carried to a marking of `T'` by renumbering the components and applying the
inverse changes of parameter to the parameters of the darts
(`TangleB.RawPD.IsMarking.of_isReparamVia`); on a closed component the new parameter is moved back
into `[0, 1)` by an integer shift (`TangleB.reparamPar`).
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

/-- A function on the real line that commutes with the shift by `1` commutes with the shifts by
integers. -/
theorem apply_add_intCast {g : ℝ → ℝ} (h1 : ∀ t, g (t + 1) = g t + 1) (t : ℝ) (z : ℤ) :
    g (t + z) = g t + z := by
  have hnat : ∀ (n : ℕ) (s : ℝ), g (s + n) = g s + n := by
    intro n
    induction n with
    | zero =>
      intro s
      simp
    | succ n ih =>
      intro s
      have h := h1 (s + n)
      rw [ih] at h
      push_cast
      rw [← add_assoc, h, add_assoc]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact_mod_cast hnat n t
  · have h := hnat n (t - n)
    rw [sub_add_cancel] at h
    push_cast
    rw [← sub_eq_add_neg, h]
    ring

/-- A change of parametrisation does not change the crossings of the plane diagram. -/
theorem IsReparam.crossings_eq {T T' : TangleB k l} (h : T.IsReparam T') :
    T.crossings = T'.crossings := by
  unfold crossings
  rw [h.carrier_eq]

/-- The parameter on a reparametrised tangle of the point with parameter `t` on the component
`x` of the original tangle, for the parameter changes `φ i` of the arcs and `ψ j` of the closed
curves: the inverse change of parameter is applied, and on a closed curve the result is moved
into `[0, 1)` by an integer shift. -/
noncomputable def reparamPar (φ : Fin k → ℝ → ℝ) (ψ : Fin l → ℝ → ℝ) : Fin k ⊕ Fin l → ℝ → ℝ
  | Sum.inl i, t => Function.invFun (φ i) t
  | Sum.inr j, t => Int.fract (Function.invFun (ψ j) t)

section Via

variable {T T' : TangleB k l} {σ : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin l)}
  {φ : Fin k → ℝ → ℝ} {ψ : Fin l → ℝ → ℝ}

/-- The inverse of the parameter change of an arc fixes `0`. -/
theorem IsReparamVia.invFun_arc_zero (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin k) :
    Function.invFun (φ i) 0 = 0 := by
  have h0 := (h.arc_diffeo i).invFun_apply 0
  rwa [h.arc_zero i] at h0

/-- The inverse of the parameter change of an arc fixes `1`. -/
theorem IsReparamVia.invFun_arc_one (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin k) :
    Function.invFun (φ i) 1 = 1 := by
  have h1 := (h.arc_diffeo i).invFun_apply 1
  rwa [h.arc_one i] at h1

/-- The inverse of the parameter change of an arc maps `[0, 1]` to itself. -/
theorem IsReparamVia.invFun_arc_mem_Icc (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.invFun (φ i) t ∈ Icc (0 : ℝ) 1 :=
  (h.arc_diffeo i).invFun.mem_Icc (h.invFun_arc_zero i) (h.invFun_arc_one i) ht

/-- The new parameter of a point with parameter in `[0, 1]` lies in `[0, 1]`. -/
theorem IsReparamVia.reparamPar_mem_Icc (h : T.IsReparamVia T' σ τ φ ψ) (x : Fin k ⊕ Fin l)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : reparamPar φ ψ x t ∈ Icc (0 : ℝ) 1 := by
  rcases x with i | j
  · exact h.invFun_arc_mem_Icc i ht
  · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The point of the reparametrised tangle at the new parameter is the point of the original
tangle at the old parameter. -/
theorem IsReparamVia.curve_reparamPar (h : T.IsReparamVia T' σ τ φ ψ) (x : Fin k ⊕ Fin l)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T'.curve (Sum.map σ τ x) (reparamPar φ ψ x t) = T.curve x t := by
  rcases x with i | j
  · change T'.arc (σ i) (Function.invFun (φ i) t) = T.arc i t
    rw [h.arc_eq i (h.invFun_arc_mem_Icc i ht), (h.arc_diffeo i).apply_invFun]
  · change T'.circle (τ j) (Int.fract (Function.invFun (ψ j) t)) = T.circle j t
    have hp := (T'.circle_periodic (τ j)).sub_int_mul_eq (x := Function.invFun (ψ j) t)
      ⌊Function.invFun (ψ j) t⌋
    rw [mul_one, Int.self_sub_floor] at hp
    rw [hp, h.circle_eq j, (h.circle_diffeo j).apply_invFun]

/-- The velocity of the reparametrised tangle at the new parameter is a positive multiple of
the velocity of the original tangle at the old parameter. -/
theorem IsReparamVia.deriv_curve_reparamPar (h : T.IsReparamVia T' σ τ φ ψ)
    (x : Fin k ⊕ Fin l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧
      deriv (T'.curve (Sum.map σ τ x)) (reparamPar φ ψ x t) = c • deriv (T.curve x) t := by
  rcases x with i | j
  · refine ⟨deriv (φ i) (Function.invFun (φ i) t), (h.arc_diffeo i).deriv_pos _, ?_⟩
    change deriv (T'.arc (σ i)) (Function.invFun (φ i) t) = _ • deriv (T.arc i) t
    rw [h.deriv_arc_eq i (h.invFun_arc_mem_Icc i ht), (h.arc_diffeo i).apply_invFun]
  · refine ⟨deriv (ψ j) (Function.invFun (ψ j) t), (h.circle_diffeo j).deriv_pos _, ?_⟩
    change deriv (T'.circle (τ j)) (Int.fract (Function.invFun (ψ j) t)) =
      _ • deriv (T.circle j) t
    have hd := deriv_add_intCast_of_periodic (T'.circle_periodic (τ j))
      (Int.fract (Function.invFun (ψ j) t)) ⌊Function.invFun (ψ j) t⌋
    rw [Int.fract_add_floor] at hd
    rw [← hd, h.deriv_circle_eq j, (h.circle_diffeo j).apply_invFun]

/-- A change of parametrisation matches the end points of the arcs. -/
theorem IsReparamVia.endPoint_eq (h : T.IsReparamVia T' σ τ φ ψ) (e : Fin k × Bool) :
    T'.endPoint (σ e.1, e.2) = T.endPoint e := by
  obtain ⟨i, s⟩ := e
  cases s
  · change T'.arc (σ i) 0 = T.arc i 0
    rw [h.arc_eq i ⟨le_rfl, zero_le_one⟩, h.arc_zero i]
  · change T'.arc (σ i) 1 = T.arc i 1
    rw [h.arc_eq i ⟨zero_le_one, le_rfl⟩, h.arc_one i]

end Via

namespace RawPD

variable {T T' : TangleB k l} {σ : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin l)}
  {φ : Fin k → ℝ → ℝ} {ψ : Fin l → ℝ → ℝ} {P : RawPD a b} {o : P.Orientation}
  {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-- A marking of a tangle gives a marking of a reparametrised tangle: the components are
renumbered, and the parameters of the darts are changed by the inverse changes of parameter. -/
theorem IsMarking.of_isReparamVia (hm : P.IsMarking o T comp par)
    (h : T.IsReparamVia T' σ τ φ ψ) :
    P.IsMarking o T' (fun d => Sum.map σ τ (comp d))
      (fun d => reparamPar φ ψ (comp d) (par d)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm
  have hcr : T'.crossings = T.crossings := (IsReparam.crossings_eq ⟨σ, τ, φ, ψ, h⟩).symm
  have hK : ∀ d, T'.curve (Sum.map σ τ (comp d)) (reparamPar φ ψ (comp d) (par d)) =
      T.curve (comp d) (par d) := fun d => h.curve_reparamPar (comp d) (h2 d)
  have hend : ∀ e : Fin k × Bool, reparamPar φ ψ (Sum.inl e.1) (if e.2 then 1 else 0) =
      if e.2 then 1 else 0 := by
    rintro ⟨i, s⟩
    cases s
    · exact h.invFun_arc_zero i
    · exact h.invFun_arc_one i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hc, hp⟩ := h1 x
    refine ⟨congrArg (Sum.map σ τ) hc, ?_⟩
    change reparamPar φ ψ (comp _) (par _) = reparamPar φ ψ (comp _) (par _)
    rw [hc, hp]
  · intro d
    exact h.reparamPar_mem_Icc (comp d) (h2 d)
  · intro c
    change T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)) ≠
        T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)) ∧
      proj (T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _))) =
        proj (T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)))
    rw [hK, hK]
    exact h3 c
  · intro c
    change _ ↔ InFront (T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)))
      (T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)))
    rw [hK, hK]
    exact h4 c
  · intro c
    obtain ⟨c0, hc0, e0⟩ := h.deriv_curve_reparamPar (comp (Sum.inl (c, 0))) (h2 _)
    obtain ⟨c1, hc1, e1⟩ := h.deriv_curve_reparamPar (comp (Sum.inl (c, 1))) (h2 _)
    change _ ↔ 0 < det2
      (proj (deriv (T'.curve (Sum.map σ τ (comp (Sum.inl (c, 0)))))
        (reparamPar φ ψ (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))))
      (proj (deriv (T'.curve (Sum.map σ τ (comp (Sum.inl (c, 1)))))
        (reparamPar φ ψ (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))))
    rw [e0, e1, proj_smul, proj_smul, det2_smul_smul, h5 c]
    exact (mul_pos_iff_of_pos_left (mul_pos hc0 hc1)).symm
  · have e : (fun c => proj (T'.curve (Sum.map σ τ (comp (Sum.inl (c, 0))))
        (reparamPar φ ψ (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))))) =
        fun c => proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) :=
      funext fun c => by rw [hK]
    change BijOn (fun c => proj (T'.curve (Sum.map σ τ (comp (Sum.inl (c, 0))))
      (reparamPar φ ψ (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))))) univ T'.crossings
    rw [e, hcr]
    exact h6
  · intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := h7 i
    refine ⟨(σ e.1, e.2), ?_, ?_, he3, ?_⟩
    · change Sum.map σ τ (comp _) = _
      rw [he1]
      rfl
    · change reparamPar φ ψ (comp _) (par _) = _
      rw [he1, he2]
      exact hend e
    · rw [h.endPoint_eq e]
      exact he4
  · have e : (fun i : Fin a => (T'.curve (Sum.map σ τ (comp (Sum.inr (Sum.inl i))))
        (reparamPar φ ψ (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))))).1) =
        fun i : Fin a => (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 :=
      funext fun i => by rw [hK]
    change StrictMono fun i : Fin a => (T'.curve (Sum.map σ τ (comp (Sum.inr (Sum.inl i))))
      (reparamPar φ ψ (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))))).1
    rw [e]
    exact h8
  · intro e he
    have hee : T'.endPoint e = T.endPoint (σ.symm e.1, e.2) := by
      rw [← h.endPoint_eq (σ.symm e.1, e.2)]
      change T'.endPoint e = T'.endPoint (σ (σ.symm e.1), e.2)
      rw [Equiv.apply_symm_apply]
    rw [hee] at he
    obtain ⟨i, hi⟩ := h9 _ he
    refine ⟨i, ?_⟩
    change T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)) = _
    rw [hK, hi, hee]
  · intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := h10 i
    refine ⟨(σ e.1, e.2), ?_, ?_, he3, ?_⟩
    · change Sum.map σ τ (comp _) = _
      rw [he1]
      rfl
    · change reparamPar φ ψ (comp _) (par _) = _
      rw [he1, he2]
      exact hend e
    · rw [h.endPoint_eq e, ← h.height_eq]
      exact he4
  · have e : (fun i : Fin b => (T'.curve (Sum.map σ τ (comp (Sum.inr (Sum.inr i))))
        (reparamPar φ ψ (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))))).1) =
        fun i : Fin b => (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1 :=
      funext fun i => by rw [hK]
    change StrictMono fun i : Fin b => (T'.curve (Sum.map σ τ (comp (Sum.inr (Sum.inr i))))
      (reparamPar φ ψ (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))))).1
    rw [e]
    exact h11
  · intro e he
    have hee : T'.endPoint e = T.endPoint (σ.symm e.1, e.2) := by
      rw [← h.endPoint_eq (σ.symm e.1, e.2)]
      change T'.endPoint e = T'.endPoint (σ (σ.symm e.1), e.2)
      rw [Equiv.apply_symm_apply]
    rw [hee, ← h.height_eq] at he
    obtain ⟨i, hi⟩ := h12 _ he
    refine ⟨i, ?_⟩
    change T'.curve (Sum.map σ τ (comp _)) (reparamPar φ ψ (comp _) (par _)) = _
    rw [hK, hi, hee]
  · intro d hd
    obtain ⟨δ, hδ, hce, hsp, hfree⟩ := h13 d hd
    change ∃ δ' > 0, Sum.map σ τ (comp (P.edge d)) = Sum.map σ τ (comp d) ∧
      SameParam (Sum.map σ τ (comp d)) (reparamPar φ ψ (comp (P.edge d)) (par (P.edge d)))
        (reparamPar φ ψ (comp d) (par d) + δ') ∧
      ∀ θ ∈ Ioo 0 δ', proj (T'.curve (Sum.map σ τ (comp d))
        (reparamPar φ ψ (comp d) (par d) + θ)) ∉ T'.crossings
    rw [hce, hcr]
    have hpd := h2 d
    have hpe := h2 (P.edge d)
    generalize comp d = x at hsp hfree
    rcases x with i | j
    · have hsp' : par (P.edge d) = par d + δ := hsp
      rw [hsp'] at hpe
      have hg : IsIncrDiffeo (Function.invFun (φ i)) := (h.arc_diffeo i).invFun
      have hgd := h.invFun_arc_mem_Icc i hpd
      have hge := h.invFun_arc_mem_Icc i hpe
      refine ⟨Function.invFun (φ i) (par d + δ) - Function.invFun (φ i) (par d),
        sub_pos.2 (hg.strictMono (by linarith)), rfl, ?_, ?_⟩
      · change Function.invFun (φ i) (par (P.edge d)) = Function.invFun (φ i) (par d) +
          (Function.invFun (φ i) (par d + δ) - Function.invFun (φ i) (par d))
        rw [hsp']
        ring
      · intro θ hθ
        change proj (T'.arc (σ i) (Function.invFun (φ i) (par d) + θ)) ∉ T.crossings
        have hs : Function.invFun (φ i) (par d) + θ ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hgd.1, hθ.1], by linarith [hge.2, hθ.2]⟩
        rw [h.arc_eq i hs]
        have hφ := (h.arc_diffeo i).strictMono
        have e1 : φ i (Function.invFun (φ i) (par d)) = par d :=
          (h.arc_diffeo i).apply_invFun _
        have e2 : φ i (Function.invFun (φ i) (par d + δ)) = par d + δ :=
          (h.arc_diffeo i).apply_invFun _
        have l1 : φ i (Function.invFun (φ i) (par d)) <
            φ i (Function.invFun (φ i) (par d) + θ) := hφ (by linarith [hθ.1])
        have l2 : φ i (Function.invFun (φ i) (par d) + θ) <
            φ i (Function.invFun (φ i) (par d + δ)) := hφ (by linarith [hθ.2])
        rw [e1] at l1
        rw [e2] at l2
        have key := hfree (φ i (Function.invFun (φ i) (par d) + θ) - par d)
          ⟨by linarith, by linarith⟩
        rw [add_sub_cancel] at key
        exact key
    · obtain ⟨z, hz⟩ := hsp
      have hsp' : par (P.edge d) = par d + δ + z := by linarith
      have hg : IsIncrDiffeo (Function.invFun (ψ j)) := (h.circle_diffeo j).invFun
      have hg1 : ∀ t, Function.invFun (ψ j) (t + 1) = Function.invFun (ψ j) t + 1 :=
        (h.circle_diffeo j).invFun_add_one (h.circle_add_one j)
      refine ⟨Function.invFun (ψ j) (par d + δ) - Function.invFun (ψ j) (par d),
        sub_pos.2 (hg.strictMono (by linarith)), rfl, ?_, ?_⟩
      · change ∃ z' : ℤ, Int.fract (Function.invFun (ψ j) (par (P.edge d))) -
          (Int.fract (Function.invFun (ψ j) (par d)) +
            (Function.invFun (ψ j) (par d + δ) - Function.invFun (ψ j) (par d))) = z'
        rw [hsp', apply_add_intCast hg1, Int.fract_add_intCast]
        refine ⟨-⌊Function.invFun (ψ j) (par d + δ)⌋ + ⌊Function.invFun (ψ j) (par d)⌋, ?_⟩
        rw [← Int.self_sub_floor, ← Int.self_sub_floor]
        push_cast
        ring
      · intro θ hθ
        change proj (T'.circle (τ j) (Int.fract (Function.invFun (ψ j) (par d)) + θ)) ∉
          T.crossings
        have hp := (T'.circle_periodic (τ j)).sub_int_mul_eq
          (x := Function.invFun (ψ j) (par d) + θ) ⌊Function.invFun (ψ j) (par d)⌋
        rw [mul_one] at hp
        have e0 : Int.fract (Function.invFun (ψ j) (par d)) + θ =
            Function.invFun (ψ j) (par d) + θ - ⌊Function.invFun (ψ j) (par d)⌋ := by
          rw [← Int.self_sub_floor]
          ring
        rw [e0, hp, h.circle_eq j]
        have hψ := (h.circle_diffeo j).strictMono
        have e1 : ψ j (Function.invFun (ψ j) (par d)) = par d :=
          (h.circle_diffeo j).apply_invFun _
        have e2 : ψ j (Function.invFun (ψ j) (par d + δ)) = par d + δ :=
          (h.circle_diffeo j).apply_invFun _
        have l1 : ψ j (Function.invFun (ψ j) (par d)) <
            ψ j (Function.invFun (ψ j) (par d) + θ) := hψ (by linarith [hθ.1])
        have l2 : ψ j (Function.invFun (ψ j) (par d) + θ) <
            ψ j (Function.invFun (ψ j) (par d + δ)) := hψ (by linarith [hθ.2])
        rw [e1] at l1
        rw [e2] at l2
        have key := hfree (ψ j (Function.invFun (ψ j) (par d) + θ) - par d)
          ⟨by linarith, by linarith⟩
        rw [add_sub_cancel] at key
        exact key
  · rw [h14, hcr]
    refine (Nat.card_congr (Equiv.subtypeEquiv τ fun j => ?_))
    constructor
    · intro hj t
      rw [h.circle_eq j]
      exact hj _
    · intro hj t
      obtain ⟨s, rfl⟩ := (h.circle_diffeo j).surjective t
      rw [← h.circle_eq j]
      exact hj s

/-- **The code of a tangle diagram survives a change of parametrisation.**  A code with an
orientation that is the code of the plane diagram of a tangle is the code of the plane diagram of
every tangle obtained from it by an orientation-preserving change of parametrisation. -/
theorem Presents.of_isReparam {P : RawPD a b} {o : P.Orientation} {T T' : TangleB k l}
    (hP : P.Presents o T) (h : T.IsReparam T') : P.Presents o T' := by
  obtain ⟨hg, comp, par, hm⟩ := hP
  obtain ⟨σ, τ, φ, ψ, hvia⟩ := h
  exact ⟨IsReparam.hasGenericProjection ⟨σ, τ, φ, ψ, hvia⟩ hg, _, _, hm.of_isReparamVia hvia⟩

end RawPD

end TangleB
