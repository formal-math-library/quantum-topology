import Canon.Models.CircleHigherHomotopy

open Topology Topology.Homotopy unitInterval

namespace CircleHomotopyGroups

open GenLoopComponents

/-- The loop `s ↦ n s` of `ℝ/ℤ` at `0`, winding `n` times.

See more: Friedl, Algebraic Topology I–VI, Proposition 16.17 (1); Remark after Corollary 112.15;
Lackenby, Topology and Groups, Theorem III.32.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
noncomputable def windingLoop (n : ℤ) : Ω^ (Fin 1) (AddCircle (1 : ℝ)) 0 :=
  ⟨⟨fun v => (((n : ℝ) * (v 0 : ℝ) : ℝ) : AddCircle (1 : ℝ)),
      isCoveringMap_coe.continuous.comp (by fun_prop)⟩, fun v ⟨i, hi⟩ => by
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    rcases hi with hi | hi
    · simp [hi]
    · simp only [ContinuousMap.coe_mk, hi, Set.Icc.coe_one, mul_one]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, by simp⟩⟩

/-- Each loop of `ℝ/ℤ` at `0` is joined in `Ω(ℝ/ℤ)` to some `windingLoop n`.

See more: Friedl, Algebraic Topology I–VI, Proposition 16.17 (1); Remark after Corollary 112.15;
Lackenby, Topology and Groups, Theorem III.32.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem exists_joined_windingLoop (γ : Ω^ (Fin 1) (AddCircle (1 : ℝ)) 0) :
    ∃ n : ℤ, Joined (windingLoop n) γ := by
  have cov := isCoveringMap_coe
  let c : C(I, AddCircle (1 : ℝ)) := ⟨fun s => γ (fun _ => s), by fun_prop⟩
  have c0 : c 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) :=
    (GenLoop.boundary γ _ ⟨0, Or.inl rfl⟩).trans (by simp)
  let Γ := cov.liftPath c 0 c0
  have hΓ : ∀ s, ((Γ s : ℝ) : AddCircle (1 : ℝ)) = c s :=
    fun s => congr_fun (cov.liftPath_lifts c 0 c0) s
  have hΓ0 : Γ 0 = 0 := cov.liftPath_zero c 0 c0
  have h1 : ((Γ 1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (hΓ 1).trans (GenLoop.boundary γ _ ⟨0, Or.inr rfl⟩)
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp h1
  have hn' : Γ 1 = n := by simpa using hn.symm
  have hv : ∀ v : I^(Fin 1), (fun _ => v 0) = v := fun v => funext fun i => by
    rw [Subsingleton.elim i 0]
  refine ⟨n, (homotopic_iff_joined _ _).mp ⟨{
    toFun := fun r => ((((1 - (r.1 : ℝ)) * ((n : ℝ) * (r.2 0 : ℝ)) + (r.1 : ℝ) * Γ (r.2 0)) : ℝ) :
      AddCircle (1 : ℝ))
    continuous_toFun := cov.continuous.comp (by fun_prop)
    map_zero_left := fun v => by simp [windingLoop]
    map_one_left := fun v => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [hΓ]
      exact congrArg γ (hv v)
    prop' := fun t v ⟨i, hi⟩ => by
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      change _ = windingLoop n v
      rcases hi with hi | hi
      · simp [windingLoop, hi, hΓ0]
      · simp only [windingLoop, hi, hn', ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one]
        congr 1
        ring_nf
        simp [hi] }⟩⟩

/-- Winding numbers are homotopy invariant: `windingLoop n` and `windingLoop m` are joined in
`Ω(ℝ/ℤ)` only when `n = m`.

See more: Friedl, Algebraic Topology I–VI, Proposition 16.17 (1); Remark after Corollary 112.15;
Lackenby, Topology and Groups, Theorem III.32.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem eq_of_joined_windingLoop {n m : ℤ} (h : Joined (windingLoop n) (windingLoop m)) :
    n = m := by
  have cov := isCoveringMap_coe
  obtain ⟨K⟩ := (homotopic_iff_joined _ _).mpr h
  let f : C(I^(Fin 1), ℝ) := ⟨fun v => (n : ℝ) * (v 0 : ℝ), by fun_prop⟩
  have K0 : ∀ a, K (0, a) = ((f a : ℝ) : AddCircle (1 : ℝ)) := fun a => K.apply_zero a
  let L := cov.liftHomotopy K.toContinuousMap f K0
  have hL : ∀ r, ((L r : ℝ) : AddCircle (1 : ℝ)) = K r :=
    fun r => congr_fun (cov.liftHomotopy_lifts K.toContinuousMap f K0) r
  have hL0 : ∀ a, L (0, a) = f a := fun a => cov.liftHomotopy_zero K.toContinuousMap f K0 a
  have hside : ∀ a ∈ Cube.boundary (Fin 1), ∀ t, L (t, a) = f a := by
    intro a ha t
    have hc := cov.const_of_comp (g := fun t : I => L (t, a)) (by fun_prop) (fun t t' => by
      rw [hL, hL]
      exact (K.eq_fst t ha).trans (K.eq_fst t' ha).symm) t 0
    exact hc.trans (hL0 a)
  let g : C(I^(Fin 1), ℝ) := ⟨fun v => (m : ℝ) * (v 0 : ℝ), by fun_prop⟩
  have hL1 : (fun a => L (1, a)) = g := by
    refine cov.eq_of_comp_eq (by fun_prop) g.continuous (funext fun a => ?_) (fun _ => 0) ?_
    · change ((L (1, a) : ℝ) : AddCircle (1 : ℝ)) = ((g a : ℝ) : AddCircle (1 : ℝ))
      rw [hL]
      exact K.apply_one a
    · rw [hside _ ⟨0, Or.inl rfl⟩]
      simp [f, g]
  have key := (hside (fun _ => 1) ⟨0, Or.inr rfl⟩ 1).symm.trans (congr_fun hL1 (fun _ => 1))
  simpa [f, g] using key

/-- `n ↦ [s ↦ n s]` is a bijection from `ℤ` to the path components of `Ω(ℝ/ℤ)`: `π₁(S¹) ≅ ℤ`.

See more: Friedl, Algebraic Topology I–VI, Proposition 16.17 (1); Remark after Corollary 112.15;
Lackenby, Topology and Groups, Theorem III.32.
Catalogue: none; auxiliary to qt-def-spectrum-2. -/
theorem bijective_windingLoop :
    Function.Bijective fun n : ℤ => ZerothHomotopy.mk (windingLoop n) := by
  refine ⟨fun n m h => eq_of_joined_windingLoop (Quotient.exact h), fun b => ?_⟩
  induction b using ZerothHomotopy.rec with
  | mk γ =>
    obtain ⟨n, hn⟩ := exists_joined_windingLoop γ
    exact ⟨n, Quotient.sound hn⟩

end CircleHomotopyGroups
