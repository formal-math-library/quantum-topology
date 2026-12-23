import Canon.Lemmas.MainEquivalence.Koszul.FirstOperator

/-!
# A variable of a Koszul complex

Let an element `s` of a ring act locally nilpotently on the cohomology of a Koszul complex over a
module `M`. Then this is also the cohomology of the Koszul complex over the polynomials `M[t]` with
the additional operator `s + ∂/∂t`.
-/

noncomputable section

namespace Koszul

section Linear

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {D : Module.End R V} {D' : Module.End R W} {c : W →ₗ[R] V} {j : V →ₗ[R] W}
  {der int : Module.End R W} {s : R}
  (hc : ∀ x, c (D' x) = D (c x)) (hj : ∀ v, D' (j v) = j (D v))
  (hder : ∀ x, D' (der x) = der (D' x)) (hint : ∀ x, D' (int x) = int (D' x))
  (hcj : ∀ v, c (j v) = v) (hci : ∀ x, c (int x) = 0) (hdj : ∀ v, der (j v) = 0)
  (hdi : ∀ x, der (int x) = x) (hid : ∀ x, int (der x) + j (c x) = x)
  (hnil : ∀ x, ∃ k, (der ^ k) x = 0)
  (hs : ∀ v, D v = 0 → ∃ k, s ^ k • v ∈ LinearMap.range D)

include hj hint hcj hci hdj hdi hid in
/-- A cocycle is the constant term of a solution. -/
theorem exists_solution (k : ℕ) : ∀ v, D v = 0 → s ^ k • v ∈ LinearMap.range D →
    ∃ x, D' x = 0 ∧ s • x + der x ∈ LinearMap.range D' ∧ c x = v := by
  induction k with
  | zero =>
    rintro v hv ⟨u, hu⟩
    refine ⟨j v, by rw [hj, hv, map_zero], ⟨s • j u, ?_⟩, hcj v⟩
    rw [map_smul, hj, hu, pow_zero, one_smul, hdj, add_zero]
  | succ k ih =>
    intro v hv hk
    obtain ⟨x, hx, ⟨y, hy⟩, hxv⟩ := ih (s • v) (by rw [map_smul, hv, smul_zero])
      (by rwa [smul_smul, ← pow_succ])
    refine ⟨j v - int x, by rw [map_sub, hj, hv, map_zero, hint, hx, map_zero, sub_zero],
      ⟨-int y, ?_⟩, by rw [map_sub, hcj, hci, sub_zero]⟩
    have h1 := hid x
    rw [hxv, map_smul] at h1
    rw [map_neg, hint, hy, map_sub, hdj, hdi, map_add, map_smul]
    linear_combination (norm := module) -h1

include hc hj hder hint hid hnil in
/-- Solutions with trivial constant term are trivial. -/
theorem mem_range_of_solution {x : W} (hx : D' x = 0) (hx' : s • x + der x ∈ LinearMap.range D')
    (h0 : c x ∈ LinearMap.range D) : x ∈ LinearMap.range D' := by
  obtain ⟨k, hk⟩ := hnil x
  induction k generalizing x with
  | zero => exact (show x = 0 from hk) ▸ zero_mem _
  | succ k ih =>
    obtain ⟨y, hy⟩ := hx'
    obtain ⟨v, hv⟩ := h0
    obtain ⟨p, hp⟩ := ih (x := der x) (by rw [hder, hx, map_zero])
      ⟨der y, by rw [hder, hy, map_add, map_smul]⟩
      ⟨c y - s • v, by
        rw [map_sub, map_smul, ← hc, hy, hv, map_add, map_smul, add_sub_cancel_left]⟩
      (by rwa [pow_succ] at hk)
    exact ⟨int p + j v, by rw [map_add, hint, hp, hj, hv, hid]⟩

include hint hdi in
/-- The equation has solutions. -/
theorem exists_solution_sub_mem (k : ℕ) : ∀ u, D' u = 0 → s ^ k • u ∈ LinearMap.range D' →
    ∃ z, D' z = 0 ∧ s • z + der z - u ∈ LinearMap.range D' := by
  induction k with
  | zero =>
    intro u _ hk
    rw [pow_zero, one_smul] at hk
    exact ⟨0, map_zero _, by simpa using neg_mem hk⟩
  | succ k ih =>
    rintro u hu ⟨w, hw⟩
    have hiu : D' (int u) = 0 := by rw [hint, hu, map_zero]
    obtain ⟨z, hz, hz'⟩ := ih (s • int u) (by rw [map_smul, hiu, smul_zero]) ⟨int w, by
      rw [hint, hw, map_smul, smul_smul, pow_succ]⟩
    refine ⟨int u - z, by rw [map_sub, hiu, hz, sub_zero], ?_⟩
    have h1 : s • (int u - z) + der (int u - z) - u = -(s • z + der z - s • int u) := by
      rw [smul_sub, map_sub, hdi]
      abel
    rw [h1]
    exact neg_mem hz'

include hc hj hder hint hid hnil hs in
/-- The element is locally nilpotent on the cohomology of polynomials. -/
theorem exists_pow_smul_mem {x : W} (hx : D' x = 0) : ∃ k, s ^ k • x ∈ LinearMap.range D' := by
  obtain ⟨k, hk⟩ := hnil x
  induction k generalizing x with
  | zero => exact ⟨0, (show x = 0 from hk) ▸ by simp⟩
  | succ k ih =>
    obtain ⟨l, w, hw⟩ := ih (x := der x) (by rw [hder, hx, map_zero]) (by rwa [pow_succ] at hk)
    obtain ⟨m, v, hv⟩ := hs (c x) (by rw [← hc, hx, map_zero])
    refine ⟨l + m, s ^ m • int w + s ^ l • j v, ?_⟩
    conv_rhs => rw [← hid x]
    rw [map_add, map_smul, map_smul, hint, hj, hw, hv, map_smul, map_smul, smul_smul, smul_smul,
      ← pow_add, ← pow_add, add_comm m, smul_add]

end Linear

variable {n : ℕ} {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A ring element that acts locally nilpotently on the cohomology in each degree does so on all
cocycles. -/
theorem exists_pow_smul_mem_range {f : Fin n → Module.End R M} {s : R}
    (hs : ∀ l, ∀ x : Cohomology f l, ∃ k, s ^ k • x = 0) {a : Finset (Fin n) → M}
    (ha : deriv f a = 0) : ∃ k, s ^ k • a ∈ LinearMap.range (deriv f) := by
  have h1 (l : ℤ) : ∃ k, s ^ k • component (R := R) l a ∈ LinearMap.range (deriv f) := by
    let b : cocycles f l := ⟨_, component_mem_cocycles f ha l⟩
    obtain ⟨k, hk⟩ := hs l (Submodule.mkQ _ b)
    have hk' : s ^ k • b ∈ (LinearMap.range (deriv f)).submoduleOf (cocycles f l) :=
      (Submodule.Quotient.mk_eq_zero _).1 hk
    exact ⟨k, hk'⟩
  choose k hk using h1
  refine ⟨∑ l ∈ Finset.range (n + 1), k l, ?_⟩
  have h2 : a = ∑ l ∈ Finset.range (n + 1), component (R := R) l a := by
    funext t
    rw [Finset.sum_apply]
    simp only [component_apply, Nat.cast_inj]
    rw [Finset.sum_ite_eq, if_pos]
    have := (Finset.card_le_univ t).trans_eq (Fintype.card_fin n)
    exact Finset.mem_range.2 (by omega)
  conv => enter [2, 2]; rw [h2]
  rw [Finset.smul_sum]
  refine sum_mem fun l hl => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := fun l : ℕ => k l)
    (fun _ _ => Nat.zero_le _) hl)
  rw [hm, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (hk l)

/-- **A variable of a Koszul complex.** The module `N` consists of the polynomials over `M`, with
constant terms `c`, constants `j`, derivative and integral. -/
theorem nonempty_cohomologyEquiv_of_variable {f : Fin (n + 1) → Module.End R N}
    {g : Fin n → Module.End R M} {c : N →ₗ[R] M} {j : M →ₗ[R] N} {der int : Module.End R N} {s : R}
    (hf : ∀ x, f 0 x = s • x + der x) (hc : ∀ i x, c (f (Fin.succ i) x) = g i (c x))
    (hj : ∀ i m, j (g i m) = f (Fin.succ i) (j m))
    (hder : ∀ i x, der (f (Fin.succ i) x) = f (Fin.succ i) (der x))
    (hint : ∀ i x, int (f (Fin.succ i) x) = f (Fin.succ i) (int x))
    (hcj : ∀ m, c (j m) = m) (hci : ∀ x, c (int x) = 0) (hdj : ∀ m, der (j m) = 0)
    (hdi : ∀ x, der (int x) = x) (hid : ∀ x, int (der x) + j (c x) = x)
    (hnil : ∀ x, ∃ k, (der ^ k) x = 0) (hs : ∀ l, ∀ x : Cohomology g l, ∃ k, s ^ k • x = 0)
    (l : ℤ) : Nonempty (Cohomology f l ≃ₗ[R] Cohomology g l) := by
  let T := Finset (Fin n)
  let D := deriv g
  let D' := deriv fun i : Fin n => f i.succ
  have hD (a : Finset (Fin (n + 1)) → N) : sndPart R (deriv f a) =
      s • fstPart R a + der.compLeft T (fstPart R a) - D' (sndPart R a) := by
    rw [sndPart_deriv]
    congr 1
    exact funext fun t => hf _
  have hc' (x : T → N) : c.compLeft T (D' x) = D (c.compLeft T x) := compLeft_deriv hc x
  have hj' (v : T → M) : D' (j.compLeft T v) = j.compLeft T (D v) := (compLeft_deriv hj v).symm
  have hder' (x : T → N) : D' (der.compLeft T x) = der.compLeft T (D' x) :=
    (compLeft_deriv hder x).symm
  have hint' (x : T → N) : D' (int.compLeft T x) = int.compLeft T (D' x) :=
    (compLeft_deriv hint x).symm
  have hid' (x : T → N) : int.compLeft T (der.compLeft T x) + j.compLeft T (c.compLeft T x) = x :=
    funext fun t => hid _
  have hdi' (x : T → N) : der.compLeft T (int.compLeft T x) = x := funext fun t => hdi _
  have hnil' (x : T → N) : ∃ k, (der.compLeft T ^ k) x = 0 := by
    have h1 (k : ℕ) (t : T) : (der.compLeft T ^ k) x t = (der ^ k) (x t) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ']; exact congrArg der ih
    choose k hk using fun t => hnil (x t)
    refine ⟨∑ t, k t, funext fun t => ?_⟩
    rw [h1, ← Nat.sub_add_cancel (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)), pow_add, Module.End.mul_apply, hk, map_zero]
    rfl
  have hs' (v : T → M) (hv : D v = 0) : ∃ k, s ^ k • v ∈ LinearMap.range D :=
    exists_pow_smul_mem_range hs hv
  refine ⟨cohomologyEquiv (c.compLeft T ∘ₗ fstPart R) (fun a => ?_) (fun m a => ?_)
    (fun a ha h0 => ?_) (fun v hv => ?_) l⟩
  · rw [LinearMap.comp_apply, fstPart_deriv]
    exact hc' _
  · funext t
    change c (component (R := R) m a _) = component (R := R) m _ t
    rw [component_apply, component_apply, Finset.card_map, apply_ite c, map_zero]
    rfl
  · have hx : D' (fstPart R a) = 0 := (fstPart_deriv f a).symm.trans (by rw [ha, map_zero])
    have hy : s • fstPart R a + der.compLeft T (fstPart R a) = D' (sndPart R a) :=
      sub_eq_zero.1 ((hD a).symm.trans (by rw [ha, map_zero]))
    obtain ⟨p, hp⟩ := mem_range_of_solution hc' hj' hder' hint' hid' hnil' hx ⟨_, hy.symm⟩ h0
    have hu : D' (s • p + der.compLeft T p - sndPart R a) = 0 := by
      rw [map_sub, map_add, map_smul, hder', hp, hy, sub_self]
    obtain ⟨k, hk⟩ := exists_pow_smul_mem hc' hj' hder' hint' hid' hnil' hs' hu
    obtain ⟨z, hz, w, hw⟩ := exists_solution_sub_mem hint' hdi' k _ hu hk
    obtain ⟨b, hb, hb'⟩ := exists_parts_eq R (p - z) (-w)
    refine ⟨b, ext_parts (R := R) ?_ ?_⟩
    · rw [fstPart_deriv, hb]
      exact (map_sub D' _ _).trans (by rw [hz, sub_zero, hp])
    · rw [hD, hb, hb', map_neg, hw, map_sub]
      module
  · obtain ⟨k, hk⟩ := hs' v hv
    obtain ⟨x, hx, ⟨y, hy⟩, hxv⟩ := exists_solution hj' hint' (fun v => funext fun t => hcj _)
      (fun x => funext fun t => hci _) (fun v => funext fun t => hdj _) hdi' hid' k v hv hk
    obtain ⟨a, rfl, rfl⟩ := exists_parts_eq R x y
    refine ⟨a, ext_parts (R := R) ?_ ?_, ?_⟩
    · rw [fstPart_deriv, map_zero]
      exact hx
    · rw [hD, hy, sub_self, map_zero]
    · rw [LinearMap.comp_apply, hxv, sub_self]
      exact zero_mem _

end Koszul

end
