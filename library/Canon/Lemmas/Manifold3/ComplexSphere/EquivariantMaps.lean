import Canon.Lemmas.Manifold3.ComplexSphere.Degree
import Canon.Lemmas.Manifold3.ComplexSphere.EquivariantDeformation

/-!
# The degrees of equivariant self-maps of the three-sphere

Let `ζ = exp (2πi/p)`, `T` the rotation `(ζ, ζ ^ q)`, `q` coprime to `p`, and `(a, b)` a rotation
with `a ^ p = b ^ p = 1`. The self-maps `H` with `H ∘ T = (a, b) ∘ H` are classified by their
degrees: these are congruent modulo `p`, every degree of the congruence class occurs, and two maps
of equal degree are homotopic through such maps.

The pointwise quotient of two such maps is equivariant for the twist by `b / a`; it is deformed to
one that is `1` on the boundary of the cells, and is then `p` copies of a loop on the cell, whose
exponent detects the loop because the third homotopy group of the sphere is infinite cyclic.

## Main results

* `Manifold3.ComplexSphere.dvd_degree_sub_of_intertwining`
* `Manifold3.ComplexSphere.exists_intertwining_degree_eq_add`
* `Manifold3.ComplexSphere.exists_intertwining_homotopy`
-/

open Metric Set
open scoped Quaternion unitInterval Topology Topology.Homotopy

namespace Manifold3.ComplexSphere

variable {p : ℕ} {q : ℤ} {η : Circle}

/-- The cube `Fin 3 → I` is the cell `I × D`, with the boundary on the ends and on the circle. -/
theorem exists_cubeCell : ∃ c : (Fin 3 → I) ≃ₜ I × closedBall (0 : ℂ) 1,
    ∀ v, v ∈ Cube.boundary (Fin 3) ↔
      (c v).1 = 0 ∨ (c v).1 = 1 ∨ ‖((c v).2 : ℂ)‖ = 1 := by
  obtain ⟨h, hh⟩ := Cube.exists_homeomorph_closedBall (E := ℂ)
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm)
  refine ⟨{ toFun := fun v => (v 0, h ![v 1, v 2])
            invFun := fun x => ![x.1, h.symm x.2 0, h.symm x.2 1]
            left_inv := fun v => by
              funext i
              fin_cases i <;> simp
            right_inv := fun x => by
              refine Prod.ext rfl ?_
              have e : (![h.symm x.2 0, h.symm x.2 1] : Fin 2 → I) = h.symm x.2 := by
                funext i
                fin_cases i <;> rfl
              simp [e]
            continuous_toFun := (continuous_apply 0).prodMk (h.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
            continuous_invFun := continuous_pi fun i => by
              fin_cases i
              exacts [continuous_fst,
                (continuous_apply 0).comp (h.symm.continuous.comp continuous_snd),
                (continuous_apply 1).comp (h.symm.continuous.comp continuous_snd)] },
    fun v => ?_⟩
  change v ∈ Cube.boundary (Fin 3) ↔ v 0 = 0 ∨ v 0 = 1 ∨ ‖(h ![v 1, v 2] : ℂ)‖ = 1
  rw [← hh]
  simp only [Cube.boundary, mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, or_assoc]

/-- Spreading a family of loops on the cell over the slab `0 ≤ φ ≤ 1 / c` of the sphere. -/
theorem exists_slab_extension {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (ψ : C(T × I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1))
    (hψ : ∀ t (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 →
      ψ (t, s, w) = 1) (c : C(T, ℝ)) (hc : ∀ t, 1 ≤ c t) :
    ∃ E : C(T × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
      ∀ t (φ : I) w, E (t, cellPoint ((φ : ℝ), w)) =
        ψ (t, projIcc 0 1 zero_le_one (c t * φ), w) := by
  let f : C(I × (T × closedBall (0 : ℂ) 1), sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => ψ (x.2.1, projIcc 0 1 zero_le_one (c x.2.1 * x.1), x.2.2),
      ψ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_projIcc.comp ((c.continuous.comp (continuous_fst.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst))).prodMk
            (continuous_snd.comp continuous_snd)))⟩
  have h0 : ∀ t w, f (0, t, w) = 1 := fun t w => hψ t _ w <| Or.inl <| by simp
  have h1 : ∀ t w, f (1, t, w) = 1 := fun t w => hψ t _ w <| Or.inr <| Or.inl <| by
    rw [show (((1 : I) : ℝ)) = 1 from rfl, mul_one]
    exact projIcc_of_right_le _ (hc t)
  have hbd : ∀ (s : I) t (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → f (s, t, w) = 1 :=
    fun s t w hw => hψ t _ w (Or.inr (Or.inr hw))
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_intervals (fun _ => f)
    (fun n x => (h1 x.1 x.2).trans (h0 x.1 x.2).symm)
  have hr : ∀ (r : ℝ) x, Ψ (r, x) =
      f (⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, x) := by
    intro r x
    have h := hΨ ⌊r⌋ ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩ x
    rwa [Int.floor_add_fract] at h
  obtain ⟨E, hE⟩ := exists_comp_cellPoint (Y := sphere (0 : ℍ[ℝ]) 1)
    ⟨fun x : T × ℝ × closedBall (0 : ℂ) 1 => Ψ (x.2.1, (x.1, x.2.2)),
      Ψ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
    (fun t φ w => by simp only [ContinuousMap.coe_mk, hr, Int.fract_add_one])
    (fun t φ w hw => by simp only [ContinuousMap.coe_mk, hr, hbd _ _ _ hw])
  refine ⟨E, fun t φ w => ?_⟩
  rw [hE]
  have h := hΨ 0 φ (t, w)
  rwa [Int.cast_zero, zero_add] at h

/-- A twisted, rotated map into the unit quaternions has the same exponent. -/
theorem exponent_twist_comp_rot (θ a b : Circle)
    (E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)) :
    exponent ((⟨twist θ, continuous_twist θ⟩ : C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : ℍ[ℝ]) 1)).comp
      (E.comp (rot a b : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))) = exponent E := by
  rw [← homotopic_iff_exponent_eq]
  have hθ : (⟨twist θ, continuous_twist θ⟩ :
      C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : ℍ[ℝ]) 1)).Homotopic (ContinuousMap.id _) := by
    have h := ((ContinuousMap.Homotopic.refl (toQuaternion :
      C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1))).comp
        (rot_homotopic_id 1 θ)).comp
      (ContinuousMap.Homotopic.refl (toQuaternion.symm :
        C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
    rwa [show ((toQuaternion : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)).comp
          (ContinuousMap.id _)).comp (toQuaternion.symm : C(sphere (0 : ℍ[ℝ]) 1, _)) =
        ContinuousMap.id _ from ContinuousMap.ext toQuaternion.apply_symm_apply] at h
  have h := hθ.comp ((ContinuousMap.Homotopic.refl E).comp (rot_homotopic_id a b))
  rwa [ContinuousMap.id_comp, ContinuousMap.comp_id] at h

/-- **The exponent of `p` copies of a loop on the cell.** An equivariant map that is `1` on the
cell boundary has `p` times the exponent of the map that spreads its loop over the sphere. -/
theorem exponent_eq_mul_of_equivariant (hp : p ≠ 0)
    (ψ : C(I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1))
    (hψ : ∀ (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 → ψ (s, w) = 1)
    {D E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)}
    (hD : ∀ x, D (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      twist η (D x))
    (hDψ : ∀ (s : I) w, D (cellPoint ((s : ℝ) / p, w)) = ψ (s, w))
    (hE : ∀ (φ : I) w, E (cellPoint ((φ : ℝ), w)) = ψ (φ, w)) :
    exponent D = p * exponent E := by
  set ζ := Circle.exp (2 * Real.pi / p) with hζ
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  -- the first copy, and its homotopy to `E`
  obtain ⟨F, hF⟩ := exists_slab_extension (T := I)
    (ψ.comp ⟨Prod.snd, continuous_snd⟩) (fun _ => hψ)
    ⟨fun t => (1 - (t : ℝ)) * p + t, by fun_prop⟩ (fun t => by
      simp only [ContinuousMap.coe_mk]
      nlinarith [t.2.1, t.2.2])
  let P : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    F.comp ((ContinuousMap.const _ (0 : I)).prodMk (ContinuousMap.id _))
  have hP : ∀ (φ : I) w,
      P (cellPoint ((φ : ℝ), w)) = ψ (projIcc 0 1 zero_le_one ((p : ℝ) * φ), w) := by
    intro φ w
    refine (hF 0 φ w).trans ?_
    simp
  have hPE : exponent P = exponent E := by
    refine homotopic_iff_exponent_eq.1 ⟨⟨F, fun x => rfl, fun x => ?_⟩⟩
    obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
    show F (1, _) = E _
    rw [hF, hE]
    simp
  have hone : ∀ r : ℝ, 1 ≤ r → projIcc 0 1 zero_le_one r = (1 : I) := fun r hr =>
    projIcc_of_right_le _ hr
  -- the first `k` copies
  have key : ∀ k ≤ p, ∃ G : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
      exponent G = k * exponent E ∧ ∀ n < p, ∀ (s : I) w, G (cellPoint (((n : ℝ) + s) / p, w)) =
        if n < k then D (cellPoint (((n : ℝ) + s) / p, w)) else 1 := by
    intro k hk
    induction k with
    | zero => exact ⟨1, by rw [exponent_one, Nat.cast_zero, zero_mul], fun n _ s w => rfl⟩
    | succ k ih =>
      obtain ⟨G, hG, hGv⟩ := ih (Nat.le_of_succ_le hk)
      let R : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
        (⟨twist (η ^ (k : ℤ)), continuous_twist _⟩ :
          C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : ℍ[ℝ]) 1)).comp
        (P.comp (rot (ζ ^ (-(k : ℤ))) (ζ ^ (q * (-(k : ℤ)))) :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
      refine ⟨G * R, by rw [exponent_mul, hG, exponent_twist_comp_rot, hPE]; push_cast; ring,
        fun n hn s w => ?_⟩
      set φ : ℝ := ((n : ℝ) + s) / p with hφ
      -- the value of the new copy
      have hR : R (cellPoint (φ, w)) = if n = k then D (cellPoint (φ, w)) else 1 := by
        set w' := cellDiscRot (ζ ^ (q * (-(k : ℤ)))) w
        have hrot : rot (ζ ^ (-(k : ℤ))) (ζ ^ (q * (-(k : ℤ)))) (cellPoint (φ, w)) =
            cellPoint (((n : ℝ) - k + s) / p, w') := by
          rw [← cellPoint_shift]
          congr 2
          rw [hφ]
          push_cast
          ring
        show twist (η ^ (k : ℤ)) (P (rot _ _ (cellPoint (φ, w)))) = _
        rw [hrot]
        have hns : (n : ℝ) + 1 ≤ p := by exact_mod_cast hn
        rcases lt_trichotomy n k with h | h | h
        · -- the angle lies in a later slab after a full turn
          have h' : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
          have hkp : (k : ℝ) + 1 ≤ p := by exact_mod_cast hk
          have e : cellPoint (((n : ℝ) - k + s) / p, w') =
              cellPoint (((n : ℝ) - k + s) / p + 1, w') := by
            conv_rhs => rw [← discRot_one w', cellPoint_add, mul_one, Circle.exp_two_pi, rot_one_one]
          rw [if_neg h.ne, e, hP ⟨_, ⟨by
              rw [div_add_one hp', le_div_iff₀ (by linarith)]
              linarith [s.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by
              rw [div_add_one hp', div_le_one (by linarith)]
              linarith [s.2.2]⟩⟩,
            hone _ (by
              simp only
              rw [div_add_one hp', mul_div_cancel₀ _ hp']
              linarith [s.2.1]), hψ _ _ (Or.inr (Or.inl rfl)), map_one]
        · subst h
          rw [if_pos rfl, sub_self, zero_add]
          have e : cellPoint (φ, w) = rot (ζ ^ (n : ℤ)) (ζ ^ (q * n))
              (cellPoint ((s : ℝ) / p, w')) := by
            rw [← cellPoint_shift, ← discRot_mul, ← zpow_add, mul_neg, add_neg_cancel, zpow_zero,
              discRot_one]
            congr 2
            rw [hφ]
            push_cast
            ring
          rw [hP ⟨(s : ℝ) / p, div_nonneg s.2.1 (by linarith),
            (div_le_one (by linarith)).2 (by linarith [s.2.2])⟩]
          simp only
          rw [mul_div_cancel₀ _ hp', projIcc_val, e, zpow_mul, equivariant_zpow hD, hDψ]
        · have h' : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
          rw [if_neg h.ne', hP ⟨_, ⟨div_nonneg (by linarith [s.2.1]) (by linarith),
              (div_le_one (by linarith)).2 (by linarith [s.2.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩⟩,
            hone _ (by
              simp only
              rw [mul_div_cancel₀ _ hp']
              linarith [s.2.1]), hψ _ _ (Or.inr (Or.inl rfl)), map_one]
      show G (cellPoint (φ, w)) * R (cellPoint (φ, w)) = _
      rw [hR, hGv n hn]
      rcases lt_trichotomy n k with h | h | h
      · rw [if_pos h, if_neg h.ne, if_pos (by omega), mul_one]
      · subst h
        rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (by omega), one_mul]
      · rw [if_neg (by omega), if_neg h.ne', if_neg (by omega), mul_one]
  obtain ⟨G, hG, hGv⟩ := key p le_rfl
  rw [← hG]
  congr 1
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
  obtain ⟨n, hn, s, hns⟩ : ∃ n < p, ∃ s : I, ((n : ℝ) + s) / p = φ := by
    rcases lt_or_ge (p - 1 : ℝ) ((p : ℝ) * φ) with h | h
    · refine ⟨p - 1, by omega, ⟨(p : ℝ) * φ - (p - 1), by linarith,
        by nlinarith [φ.2.2]⟩, ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_one, div_eq_iff hp']
      simp only
      ring
    · have h0 : 0 ≤ (p : ℝ) * φ := mul_nonneg (by linarith) φ.2.1
      refine ⟨⌊(p : ℝ) * φ⌋₊, (Nat.floor_lt h0).2 (by linarith),
        ⟨(p : ℝ) * φ - ⌊(p : ℝ) * φ⌋₊, by linarith [Nat.floor_le h0],
          by linarith [Nat.lt_floor_add_one ((p : ℝ) * φ)]⟩, ?_⟩
      rw [div_eq_iff hp']
      simp only
      ring
  rw [← hns, hGv n hn s w, if_pos hn]

/-- The loop on the cell given by a map of the cube, and the exponent of its spreading, as a
homomorphism on the third homotopy group. -/
theorem exists_cellExponentHom (c : (Fin 3 → I) ≃ₜ I × closedBall (0 : ℂ) 1)
    (hc : ∀ v, v ∈ Cube.boundary (Fin 3) ↔ (c v).1 = 0 ∨ (c v).1 = 1 ∨ ‖((c v).2 : ℂ)‖ = 1) :
    ∃ δ : HomotopyGroup (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 →* Multiplicative ℤ,
      ∀ (ℓ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1)
        (E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)),
        (∀ (φ : I) w, E (cellPoint ((φ : ℝ), w)) = ℓ (c.symm (φ, w))) →
          δ (GenLoop.homotopyClass ℓ) = Multiplicative.ofAdd (exponent E) := by
  have hv : ∀ (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 →
      c.symm (s, w) ∈ Cube.boundary (Fin 3) := fun s w h => by
    rw [hc, c.apply_symm_apply]; exact h
  have hE : ∀ ℓ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1,
      ∃ E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
        ∀ (φ : I) w, E (cellPoint ((φ : ℝ), w)) = ℓ (c.symm (φ, w)) := by
    intro ℓ
    obtain ⟨E, hE⟩ := exists_slab_extension (T := PUnit.{1})
      ((ℓ.1.comp (c.symm : C(_, _))).comp ⟨Prod.snd, continuous_snd⟩)
      (fun _ s w h => ℓ.2 _ (hv s w h)) (ContinuousMap.const _ 1) fun _ => le_rfl
    refine ⟨E.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _)), fun φ w => ?_⟩
    refine (hE _ φ w).trans ?_
    simp [projIcc_val]
  choose E hE using hE
  have huniq : ∀ {F F' : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)},
      (∀ (φ : I) w, F (cellPoint ((φ : ℝ), w)) = F' (cellPoint ((φ : ℝ), w))) → F = F' :=
    fun h => ContinuousMap.ext fun x => by
      obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
      exact h φ w
  have hwd : ∀ ℓ ℓ', GenLoop.Homotopic ℓ ℓ' → exponent (E ℓ) = exponent (E ℓ') := by
    rintro ℓ ℓ' ⟨H⟩
    obtain ⟨K, hK⟩ := exists_slab_extension (T := I)
      (H.toContinuousMap.comp ⟨fun x => (x.1, c.symm x.2),
        continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)⟩)
      (fun t s w h => (H.eq_fst t (hv s w h)).trans (ℓ.2 _ (hv s w h)))
      (ContinuousMap.const _ 1) fun _ => le_rfl
    refine homotopic_iff_exponent_eq.1 ⟨⟨K, fun x => ?_, fun x => ?_⟩⟩
    all_goals
      obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
      show K (_, _) = _
      rw [hK, hE]
      simp [projIcc_val]
  refine ⟨MonoidHom.mk' (Quotient.lift (fun ℓ => Multiplicative.ofAdd (exponent (E ℓ)))
    fun ℓ ℓ' h => congrArg _ (hwd ℓ ℓ' h)) ?_, fun ℓ F hF => ?_⟩
  · rintro ⟨ℓ₁⟩ ⟨ℓ₂⟩
    let r : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 :=
      ⟨⟨fun v => ℓ₂ v * ℓ₁ v, ℓ₂.1.continuous.mul ℓ₁.1.continuous⟩,
        fun v hv => (congrArg₂ (· * ·) (ℓ₂.2 v hv) (ℓ₁.2 v hv)).trans (one_mul _)⟩
    have hr : GenLoop.homotopyClass r =
        GenLoop.homotopyClass ℓ₁ * GenLoop.homotopyClass ℓ₂ :=
      GenLoop.homotopyClass_eq_mul_of_forall_eq fun _ => rfl
    change Quotient.lift _ _ (GenLoop.homotopyClass ℓ₁ * GenLoop.homotopyClass ℓ₂) = _
    rw [← hr]
    show Multiplicative.ofAdd (exponent (E r)) =
      Multiplicative.ofAdd (exponent (E ℓ₁)) * Multiplicative.ofAdd (exponent (E ℓ₂))
    rw [← ofAdd_add, add_comm, ← exponent_mul]
    congr 2
    exact huniq fun φ w => by rw [hE, ContinuousMap.mul_apply, hE, hE]; rfl
  · show Multiplicative.ofAdd (exponent (E ℓ)) = _
    rw [huniq fun φ w => (hE ℓ φ w).trans (hF φ w).symm]

/-- **The exponents of loops on the cell.** There is a loop whose spreading has exponent one, and
a loop whose spreading has exponent zero is null-homotopic. -/
theorem exists_cellExponent_bijective :
    ∃ (c : (Fin 3 → I) ≃ₜ I × closedBall (0 : ℂ) 1)
      (δ : HomotopyGroup (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 →* Multiplicative ℤ),
      (∀ v, v ∈ Cube.boundary (Fin 3) ↔ (c v).1 = 0 ∨ (c v).1 = 1 ∨ ‖((c v).2 : ℂ)‖ = 1) ∧
      (∀ (ℓ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1)
        (E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)),
        (∀ (φ : I) w, E (cellPoint ((φ : ℝ), w)) = ℓ (c.symm (φ, w))) →
          δ (GenLoop.homotopyClass ℓ) = Multiplicative.ofAdd (exponent E)) ∧
      Function.Bijective δ := by
  obtain ⟨c, hc⟩ := exists_cubeCell
  obtain ⟨δ, hδ⟩ := exists_cellExponentHom c hc
  refine ⟨c, δ, hc, hδ, ?_⟩
  -- the identity, deformed to be `1` on the cell boundary of the trivial cell decomposition
  have h1 : Circle.exp (2 * Real.pi / ((1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_one, div_one, Circle.exp_two_pi]
  obtain ⟨K, hK0, -, hKbd⟩ := exists_equivariant_homotopy_one_on_cell_boundary (p := 1) (q := 1)
    (η := 1) one_ne_zero isCoprime_one_right (one_pow _)
    (toQuaternion : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1))
    (fun x => by rw [h1, one_zpow, rot_one_one, twist_one])
  let E₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    K.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  let ℓ₁ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 :=
    ⟨⟨fun v => E₁ (cellPoint (((c v).1 : ℝ), (c v).2)), E₁.continuous.comp
      (cellPoint.continuous.comp ((continuous_subtype_val.comp
        (continuous_fst.comp c.continuous)).prodMk (continuous_snd.comp c.continuous)))⟩,
      fun v hv => by
        have h := hKbd (c v).1 (c v).2 ((hc v).1 hv)
        rwa [Nat.cast_one, div_one] at h⟩
  have hE₁ : exponent E₁ = 1 := exponent_eq_iff.2 (by
    rw [zpow_one]
    exact ContinuousMap.Homotopic.symm ⟨⟨K, hK0, fun x => rfl⟩⟩)
  have hℓ₁ : δ (GenLoop.homotopyClass ℓ₁) = Multiplicative.ofAdd 1 := by
    rw [hδ ℓ₁ E₁ fun φ w => ?_, hE₁]
    show _ = E₁ (cellPoint ((((c (c.symm (φ, w))).1 : I) : ℝ), (c (c.symm (φ, w))).2))
    rw [c.apply_symm_apply]
  -- the homotopy group is cyclic
  obtain ⟨e₀⟩ := nonempty_homeomorph_real_sphere
  let e := e₀.symm.trans toQuaternion
  let g : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 :=
    ⟨⟨fun u => e (SphereCollapse.collapse 3 u) * (e (SphereCollapse.northPole 3))⁻¹,
      (e.continuous.comp (SphereCollapse.collapse 3).1.continuous).mul continuous_const⟩,
      fun u hu => by
        simp only [ContinuousMap.coe_mk]
        rw [SphereCollapse.collapse_of_mem_boundary hu, mul_inv_cancel]⟩
  have hgen : ∀ ℓ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1,
      GenLoop.homotopyClass ℓ ∈ Subgroup.zpowers (GenLoop.homotopyClass g) := by
    refine GenLoop.homotopyClass_mem_zpowers_of_collapse g (fun y => ?_) fun u u' h =>
      SphereCollapse.eq_of_collapse_eq (e.injective (mul_right_cancel h))
    obtain ⟨u, hu⟩ := SphereCollapse.collapse_surjective (by norm_num)
      (e.symm (y * e (SphereCollapse.northPole 3)))
    refine ⟨u, ?_⟩
    show e (SphereCollapse.collapse 3 u) * (e (SphereCollapse.northPole 3))⁻¹ = y
    rw [hu, e.apply_symm_apply, mul_inv_cancel_right]
  refine ⟨(injective_iff_map_eq_one δ).2 fun x hx => ?_, fun m => ⟨GenLoop.homotopyClass ℓ₁ ^
    m.toAdd, by rw [map_zpow, hℓ₁, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩⟩
  obtain ⟨ℓ, rfl⟩ := Quotient.exists_rep x
  obtain ⟨n, hn⟩ := hgen ℓ
  obtain ⟨m, hm⟩ := hgen ℓ₁
  have hg : (δ (GenLoop.homotopyClass g)).toAdd ≠ 0 := fun h0 => by
    have h := congrArg Multiplicative.toAdd ((congrArg δ hm).trans hℓ₁)
    rw [map_zpow, toAdd_zpow, h0, smul_zero, toAdd_ofAdd] at h
    exact one_ne_zero h.symm
  change δ (GenLoop.homotopyClass ℓ) = 1 at hx
  have h := congrArg Multiplicative.toAdd ((congrArg δ hn).trans hx)
  rw [map_zpow, toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero] at h
  exact hn.symm.trans (by simp [h.resolve_right hg])

variable {a b : Circle}

/-- The quotient of two intertwining maps is equivariant for the twist by `b / a`. -/
theorem equivariant_inv_mul {T : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    {H₀ H₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h₀ : ∀ x, H₀ (T x) = rot a b (H₀ x)) (h₁ : ∀ x, H₁ (T x) = rot a b (H₁ x))
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (toQuaternion (H₀ (T x)))⁻¹ * toQuaternion (H₁ (T x)) =
      twist (b / a) ((toQuaternion (H₀ x))⁻¹ * toQuaternion (H₁ x)) := by
  rw [h₀, h₁, inv_toQuaternion_rot_mul]

/-- The difference map of two intertwining maps, deformed to a loop on the cell: its exponent is
`p` times that of the spreading of the loop. -/
theorem exists_difference_loop (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) (ha : a ^ p = 1)
    (hb : b ^ p = 1)
    {H₀ H₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h₀ : ∀ x, H₀ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₀ x))
    (h₁ : ∀ x, H₁ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₁ x)) :
    ∃ (K : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1))
      (ψ : C(I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1))
      (E : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1)),
      (∀ x, K (0, x) = (toQuaternion (H₀ x))⁻¹ * toQuaternion (H₁ x)) ∧
      (∀ t x, K (t, rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        twist (b / a) (K (t, x))) ∧
      (∀ (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 → ψ (s, w) = 1) ∧
      (∀ (s : I) w, K (1, cellPoint ((s : ℝ) / p, w)) = ψ (s, w)) ∧
      (∀ (φ : I) w, E (cellPoint ((φ : ℝ), w)) = ψ (φ, w)) ∧
      degree H₁ - degree H₀ = p * exponent E := by
  let D : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ((toQuaternion : C(_, sphere (0 : ℍ[ℝ]) 1)).comp H₀)⁻¹ *
      (toQuaternion : C(_, sphere (0 : ℍ[ℝ]) 1)).comp H₁
  have hη : (b / a) ^ p = 1 := by rw [div_pow, ha, hb, div_one]
  obtain ⟨K, hK0, hKeq, hKbd⟩ := exists_equivariant_homotopy_one_on_cell_boundary hp hq hη D
    (equivariant_inv_mul h₀ h₁)
  let ψ : C(I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => K (1, cellPoint ((x.1 : ℝ) / p, x.2)), K.continuous.comp (continuous_const.prodMk
      (cellPoint.continuous.comp (((continuous_subtype_val.comp continuous_fst).div_const _).prodMk
        continuous_snd)))⟩
  obtain ⟨E, hE⟩ := exists_slab_extension (T := PUnit.{1}) (ψ.comp ⟨Prod.snd, continuous_snd⟩)
    (fun _ => hKbd) (ContinuousMap.const _ 1) fun _ => le_rfl
  refine ⟨K, ψ, E.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _)),
    hK0, hKeq, hKbd, fun s w => rfl, fun φ w => (hE _ φ w).trans (by simp [projIcc_val]), ?_⟩
  let D₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    K.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  rw [← exponent_eq_mul_of_equivariant hp ψ hKbd (D := D₁) (hKeq 1) (fun s w => rfl)
      fun φ w => (hE _ φ w).trans (by simp [projIcc_val]),
    ← (homotopic_iff_exponent_eq (F := D) (F' := D₁)).1 ⟨⟨K, hK0, fun x => rfl⟩⟩]
  have h := exponent_mul ((toQuaternion : C(_, sphere (0 : ℍ[ℝ]) 1)).comp H₀) D
  rw [mul_inv_cancel_left] at h
  rw [degree, degree, h, add_sub_cancel_left]

/-- **Congruence of the degrees**: two maps that intertwine the same rotations have degrees
congruent modulo `p`. -/
theorem dvd_degree_sub_of_intertwining (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) (ha : a ^ p = 1)
    (hb : b ^ p = 1)
    {H₀ H₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h₀ : ∀ x, H₀ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₀ x))
    (h₁ : ∀ x, H₁ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₁ x)) :
    (p : ℤ) ∣ degree H₁ - degree H₀ := by
  obtain ⟨-, -, E, -, -, -, -, -, h⟩ := exists_difference_loop hp hq ha hb h₀ h₁
  exact ⟨_, h⟩

/-- Products with a twist-equivariant map intertwine the same rotations. -/
theorem intertwining_mul {T : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    {H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h : ∀ x, H (T x) = rot a b (H x))
    {D : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hD : ∀ x, D (T x) = twist (b / a) (D x)) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    toQuaternion.symm (toQuaternion (H (T x)) * D (T x)) =
      rot a b (toQuaternion.symm (toQuaternion (H x) * D x)) := by
  rw [h, hD, toQuaternion_rot_mul_twist, toQuaternion.symm_apply_apply]

/-- **Every degree of the congruence class occurs.** -/
theorem exists_intertwining_degree_eq_add (hp : p ≠ 0)
    (ha : a ^ p = 1) (hb : b ^ p = 1)
    {H₀ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h₀ : ∀ x, H₀ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₀ x)) (m : ℤ) :
    ∃ H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        rot a b (H x)) ∧ degree H = degree H₀ + p * m := by
  obtain ⟨c, δ, hc, hδ, -, hsurj⟩ := exists_cellExponent_bijective
  obtain ⟨x, hx⟩ := hsurj (Multiplicative.ofAdd m)
  obtain ⟨ℓ, rfl⟩ := Quotient.exists_rep x
  have hv : ∀ (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 →
      ℓ (c.symm (s, w)) = 1 := fun s w h => ℓ.2 _ (by rw [hc, c.apply_symm_apply]; exact h)
  let ψ : C(I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1) := ℓ.1.comp (c.symm : C(_, _))
  obtain ⟨E, hE⟩ := exists_slab_extension (T := PUnit.{1}) (ψ.comp ⟨Prod.snd, continuous_snd⟩)
    (fun _ => hv) (ContinuousMap.const _ 1) fun _ => le_rfl
  have hη : (b / a) ^ p = 1 := by rw [div_pow, ha, hb, div_one]
  obtain ⟨K, hK, hKeq⟩ := exists_equivariant_extension (q := q) hp hη (T := PUnit.{1})
    (ψ.comp ⟨Prod.snd, continuous_snd⟩)
    (fun t w => by
      show ℓ (c.symm (1, w)) = twist _ (ℓ (c.symm (0, _)))
      rw [hv _ _ (Or.inr (Or.inl rfl)), hv _ _ (Or.inl rfl), map_one])
    (fun t s w hw => (hv s w (Or.inr (Or.inr hw))).trans (hv 0 w (Or.inl rfl)).symm)
  let D : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    K.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))
  let E' : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    E.comp ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))
  have hE' : ∀ (φ : I) w, E' (cellPoint ((φ : ℝ), w)) = ψ (φ, w) := fun φ w =>
    (hE _ φ w).trans (by simp [projIcc_val])
  have hDexp : exponent D = p * m := by
    rw [exponent_eq_mul_of_equivariant hp ψ hv (D := D) (E := E') (hKeq _) (fun s w => hK _ s w)
      hE']
    have h := (hδ ℓ E' hE').symm.trans hx
    rw [Multiplicative.ofAdd.injective h]
  refine ⟨(toQuaternion.symm : C(sphere (0 : ℍ[ℝ]) 1, _)).comp
    ((toQuaternion : C(_, sphere (0 : ℍ[ℝ]) 1)).comp H₀ * D),
    fun x => intertwining_mul h₀ (hKeq _) x, ?_⟩
  rw [← hDexp]
  refine Eq.trans ?_ (exponent_mul _ D)
  rw [degree]
  congr 1

/-- **Intertwining maps of equal degree are homotopic through intertwining maps.** -/
theorem exists_intertwining_homotopy (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) (ha : a ^ p = 1)
    (hb : b ^ p = 1)
    {H₀ H₁ : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)}
    (h₀ : ∀ x, H₀ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₀ x))
    (h₁ : ∀ x, H₁ (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      rot a b (H₁ x)) (hdeg : degree H₀ = degree H₁) :
    ∃ K : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      (∀ x, K (0, x) = H₀ x) ∧ (∀ x, K (1, x) = H₁ x) ∧
      ∀ t x, K (t, rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        rot a b (K (t, x)) := by
  obtain ⟨K, ψ, E, hK0, hKeq, hψ, hK1, hE, hexp⟩ := exists_difference_loop hp hq ha hb h₀ h₁
  obtain ⟨c, δ, hc, hδ, hinj, -⟩ := exists_cellExponent_bijective
  let ℓ : Ω^ (Fin 3) (sphere (0 : ℍ[ℝ]) 1) 1 :=
    ⟨ψ.comp (c : C(Fin 3 → I, I × closedBall (0 : ℂ) 1)),
      fun v hv => hψ _ _ ((hc v).1 hv)⟩
  have hE0 : exponent E = 0 := by
    rw [hdeg, sub_self, zero_eq_mul] at hexp
    exact hexp.resolve_left (Int.natCast_ne_zero.2 hp)
  have hℓ : GenLoop.homotopyClass ℓ = 1 := hinj (by
    rw [map_one, hδ ℓ E fun φ w => by
      show _ = ψ (c (c.symm (φ, w)))
      rw [c.apply_symm_apply, hE], hE0]
    rfl)
  obtain ⟨F⟩ := GenLoop.homotopyClass_eq_iff.1 (hℓ.trans GenLoop.homotopyClass_const.symm)
  have hη : (b / a) ^ p = 1 := by rw [div_pow, ha, hb, div_one]
  let χ : C(I × I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1) :=
    F.toContinuousMap.comp ⟨fun x => (unitInterval.symm x.1, c.symm x.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        (c.symm.continuous.comp continuous_snd)⟩
  have hχ : ∀ t (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 →
      χ (t, s, w) = 1 := by
    intro t s w h
    have hb' : c.symm (s, w) ∈ Cube.boundary (Fin 3) := by
      rw [hc, c.apply_symm_apply]; exact h
    exact (F.eq_fst _ hb').trans (ℓ.2 _ hb')
  obtain ⟨L, hL, hLeq⟩ := exists_equivariant_extension (q := q) hp hη χ
    (fun t w => by rw [hχ _ _ _ (Or.inr (Or.inl rfl)), hχ _ _ _ (Or.inl rfl), map_one])
    (fun t s w hw => (hχ t s w (Or.inr (Or.inr hw))).trans (hχ t 0 w (Or.inl rfl)).symm)
  -- from the difference to `1`: first to the loop, then through the null-homotopy
  have hL1 : ∀ x, L (1, x) = K (1, x) := eq_of_equivariant_of_cell hp (hLeq 1) (hKeq 1) fun s w => by
    rw [hL, hK1]
    show F (unitInterval.symm 1, c.symm (s, w)) = _
    rw [unitInterval.symm_one]
    exact (F.apply_zero _).trans (congrArg ψ (c.apply_symm_apply _))
  have hL0 : ∀ x, L (0, x) = 1 :=
    eq_of_equivariant_of_cell (D' := fun _ => 1) hp (hLeq 0) (fun _ => (map_one _).symm)
      fun s w => by
        rw [hL]
        show F (unitInterval.symm 0, c.symm (s, w)) = _
        rw [unitInterval.symm_zero]
        exact (F.apply_one _)
  refine ⟨⟨fun x => toQuaternion.symm
      (toQuaternion (H₀ x.2) * (L x * (K x)⁻¹ * K (0, x.2))),
    toQuaternion.symm.continuous.comp ((toQuaternion.continuous.comp
      (H₀.continuous.comp continuous_snd)).mul
      ((L.continuous.mul K.continuous.inv).mul
        (K.continuous.comp (continuous_const.prodMk continuous_snd))))⟩,
    fun x => ?_, fun x => ?_, fun t x => ?_⟩
  · simp [hL0]
  · simp [hL1, hK0]
  · simp only [ContinuousMap.coe_mk]
    exact intertwining_mul (D := fun x => L (t, x) * (K (t, x))⁻¹ * K (0, x))
      h₀ (fun x => by simp only [hKeq, hLeq, map_mul, map_inv]) x

end Manifold3.ComplexSphere
