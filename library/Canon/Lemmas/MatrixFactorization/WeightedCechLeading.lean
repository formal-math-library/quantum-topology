/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechFiniteness

/-!
# Finiteness of a Čech complex with weights from its leading part

Let a module with weights split by a finite grading that its differential does not lower, with
components `d₀` of degree zero and `d₁` of degree one.  The homology of `d₀` is a module with
weights and one counter more, for the degree, on which `d₁` is the differential.  Filter the Čech
complex by the sum of the degree and of the number of indices: the symbol of a cycle is a cycle
of the homology of `d₀`, so when the homology of the latter is finite-dimensional in every weight,
that of the whole complex is so too, as in the spectral sequence of a filtered complex.

## Main definitions

* `LocalizedCech.WeightedModule.counted`: a character with a power of the counter.
* `LocalizedCech.WeightedModule.IsLeadingPart`: the data.

## Main results

* `LocalizedCech.WeightedModule.IsLeadingPart.finiteDimensional_homology`.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}

/-- A character times a power of the counter. -/
def counted (c : Γ →* ℂˣ) (z : ℤ) : Γ × ℂˣ →* ℂˣ where
  toFun x := c x.1 * x.2 ^ z
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_zpow]
    ac_rfl

omit [LinearOrder ι] in
theorem counted_apply (c : Γ →* ℂˣ) (z : ℤ) (x : Γ × ℂˣ) : counted c z x = c x.1 * x.2 ^ z :=
  rfl

/-- The characters of the indices beside a counter. -/
abbrev countedIndex (χ : ι → Γ →* ℂˣ) (i : ι) : Γ × ℂˣ →* ℂˣ :=
  (χ i).comp (MonoidHom.fst Γ ℂˣ)

/-- A differential that raises the counter by one. -/
abbrev countedDegree (δ : Γ →* ℂˣ) : Γ × ℂˣ →* ℂˣ :=
  δ.comp (MonoidHom.fst Γ ℂˣ) * (MonoidHom.snd Γ ℂˣ)⁻¹

omit [LinearOrder ι] in
theorem counted_mul_countedDegree (c : Γ →* ℂˣ) (z : ℤ) :
    counted c z * countedDegree δ = counted (c * δ) (z - 1) :=
  MonoidHom.ext fun x => by
    simp [counted_apply, countedDegree, zpow_sub_one, mul_comm, mul_left_comm, mul_assoc]

omit [LinearOrder ι] in
theorem counted_weight (c : Γ →* ℂˣ) (z : ℤ) (J : Finset ι) (k : ℕ) :
    counted c z * countedDegree δ ^ J.card * weightProd (countedIndex χ) J ^ k =
      counted (c * δ ^ J.card * weightProd χ J ^ k) (z - J.card) :=
  MonoidHom.ext fun x => by
    simp [counted_apply, countedDegree, countedIndex, weightProd, mul_pow, zpow_sub, mul_comm,
      mul_left_comm, mul_assoc]

variable (N : WeightedModule χ δ)

/-- The endomorphisms of the sections over an intersection induced by those of the module. -/
abbrev localOp (J : Finset ι) :
    Module.End (MvPolynomial ι ℂ) N.carrier →ₗ[MvPolynomial ι ℂ]
      Module.End (MvPolynomial ι ℂ) (N.Local J) :=
  localEnd (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal J

omit [LinearOrder ι] in
theorem localOp_localOp (J : Finset ι) (f f' : Module.End (MvPolynomial ι ℂ) N.carrier)
    (v : N.Local J) : N.localOp J f (N.localOp J f' v) = N.localOp J (f * f') v := by
  rw [localOp, localEnd_mul]
  rfl

/-- The cochains of level `z`: the component of degree `z - |J|` at `J`. -/
def level (e : ℤ → Module.End (MvPolynomial ι ℂ) N.carrier) (z : ℤ) : Module.End ℂ N.Cochain :=
  (LinearMap.pi fun J => N.localOp J (e (z - J.card)) ∘ₗ LinearMap.proj J).restrictScalars ℂ

omit [LinearOrder ι] in
theorem level_apply (e : ℤ → Module.End (MvPolynomial ι ℂ) N.carrier) (z : ℤ) (x : N.Cochain)
    (J : Finset ι) : N.level e z x J = N.localOp J (e (z - J.card)) (x J) :=
  rfl

/-- The same module with another differential. -/
abbrev withDifferential (d : Module.End (MvPolynomial ι ℂ) N.carrier)
    (h : ∀ s m, d (N.action s m) = (δ s : ℂ) • N.action s (d m)) : WeightedModule χ δ :=
  { N with differential := d, differential_action := h }

variable {A M : WeightedModule (countedIndex χ) (countedDegree δ)}

/-- A finite grading `e` of a module, the components `d₀`, `d₁` of its differential, the module
`A` of the cycles of `d₀`, included by `g`, and that `M` of its homology, with the quotient `q`. -/
structure IsLeadingPart (e : ℤ → Module.End (MvPolynomial ι ℂ) N.carrier) (m : ℕ)
    (d₀ d₁ : Module.End (MvPolynomial ι ℂ) N.carrier)
    (g : A.carrier →ₗ[MvPolynomial ι ℂ] N.carrier)
    (q : A.carrier →ₗ[MvPolynomial ι ℂ] M.carrier) : Prop where
  sum_eq : ∑ z ∈ Finset.Ico (0 : ℤ) m, e z = 1
  proj : ∀ z w, e z * e w = if z = w then e z else 0
  proj_action : ∀ z s x, e z (N.action s x) = N.action s (e z x)
  lower : ∀ z w, z < w → e z * N.differential * e w = 0
  diag : ∀ z, e z * N.differential * e z = d₀ * e z
  next : ∀ z, e (z + 1) * N.differential * e z = d₁ * e z
  comm : ∀ z, e z * d₀ = d₀ * e z
  base_action : ∀ s x, d₀ (N.action s x) = (δ s : ℂ) • N.action s (d₀ x)
  step_action : ∀ s x, d₁ (N.action s x) = (δ s : ℂ) • N.action s (d₁ x)
  injective : Function.Injective g
  range_eq : LinearMap.range g = LinearMap.ker d₀
  surjective : Function.Surjective q
  ker_eq : LinearMap.ker q = (LinearMap.range d₀).comap g
  action : ∀ s r z a, e z (g (A.action (s, r) a)) = ((r ^ z : ℂˣ) : ℂ) • N.action s (e z (g a))
  map_action : ∀ x a, M.action x (q a) = q (A.action x a)
  map_differential : ∀ a, g (A.differential a) = d₁ (g a) ∧ q (A.differential a) = M.differential (q a)

namespace IsLeadingPart

variable {N} {e : ℤ → Module.End (MvPolynomial ι ℂ) N.carrier} {m : ℕ}
  {d₀ d₁ : Module.End (MvPolynomial ι ℂ) N.carrier}
  {g : A.carrier →ₗ[MvPolynomial ι ℂ] N.carrier} {q : A.carrier →ₗ[MvPolynomial ι ℂ] M.carrier}
  {I : Finset ι} {c : Γ →* ℂˣ}

section

variable (h : N.IsLeadingPart e m d₀ d₁ g q)
include h

omit [LinearOrder ι] in
theorem eq_zero_of_notMem {z : ℤ} (hz : z ∉ Finset.Ico (0 : ℤ) m) : e z = 0 := by
  rw [← mul_one (e z), ← h.sum_eq, Finset.mul_sum]
  exact Finset.sum_eq_zero fun w hw => by
    rw [h.proj, if_neg fun e : z = w => hz (e ▸ hw)]

omit [LinearOrder ι] in
theorem ext {x y : N.carrier} (hxy : ∀ z, e z x = e z y) : x = y := by
  have key : ∀ v : N.carrier, v = ∑ z ∈ Finset.Ico (0 : ℤ) m, e z v := fun v => by
    conv_lhs => rw [← Module.End.one_apply (R := MvPolynomial ι ℂ) v, ← h.sum_eq,
      LinearMap.sum_apply]
  rw [key x, key y]
  exact Finset.sum_congr rfl fun z _ => hxy z

omit [LinearOrder ι] in
theorem eq_zero_of_localOp {J : Finset ι} {v : N.Local J}
    (hv : ∀ z, N.localOp J (e z) v = 0) : v = 0 := by
  rw [← Module.End.one_apply (R := MvPolynomial ι ℂ) v,
    ← localEnd_one (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal J, ← h.sum_eq, map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun z _ => hv z

omit [LinearOrder ι] in
/-- In degree `z` the differential is `d₀` on what vanishes below. -/
theorem localOp_leading {J : Finset ι} {v : N.Local J} {z : ℤ}
    (hv : ∀ w < z, N.localOp J (e w) v = 0) :
    N.localOp J (e z) (N.localOp J N.differential v) =
      N.localOp J d₀ (N.localOp J (e z) v) := by
  have hsum : e z * N.differential =
      ∑ w ∈ Finset.Ico (0 : ℤ) m, e z * N.differential * e w := by
    rw [← Finset.mul_sum, h.sum_eq, mul_one]
  rw [localOp_localOp, hsum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single z]
  · rw [h.diag, localOp_localOp]
  · intro w _ hw
    rcases lt_or_gt_of_ne hw with hw' | hw'
    · rw [← localOp_localOp, hv w hw', map_zero]
    · rw [h.lower z w hw', map_zero, LinearMap.zero_apply]
  · intro hz
    rw [h.eq_zero_of_notMem hz, zero_mul, zero_mul, map_zero, LinearMap.zero_apply]

omit [LinearOrder ι] in
/-- One degree higher `d₁` enters. -/
theorem localOp_next {J : Finset ι} {v : N.Local J} {z : ℤ}
    (hv : ∀ w < z, N.localOp J (e w) v = 0) :
    N.localOp J (e (z + 1)) (N.localOp J N.differential v) =
      N.localOp J d₀ (N.localOp J (e (z + 1)) v) + N.localOp J d₁ (N.localOp J (e z) v) := by
  rw [localOp_localOp]
  have hone : v = N.localOp J (e z) v + N.localOp J (1 - e z) v := by
    rw [map_sub, LinearMap.sub_apply, add_sub_cancel, localOp, localEnd_one, Module.End.one_apply]
  have hw : ∀ w < z + 1, N.localOp J (e w) (N.localOp J (1 - e z) v) = 0 := fun w hw => by
    rw [localOp_localOp, mul_sub, mul_one, h.proj]
    rcases eq_or_ne w z with rfl | hne
    · rw [if_pos rfl, sub_self, map_zero, LinearMap.zero_apply]
    · rw [if_neg hne, sub_zero, hv w (by omega)]
  conv_lhs => rw [hone]
  rw [map_add, ← localOp_localOp N J (e (z + 1)) N.differential (N.localOp J (1 - e z) v),
    h.localOp_leading hw, localOp_localOp, localOp_localOp N J (e (z + 1)) (1 - e z),
    localOp_localOp, mul_assoc, ← mul_assoc (e (z + 1)), h.next, mul_sub, mul_one, h.proj,
    if_neg (by omega), sub_zero, localOp_localOp, localOp_localOp, add_comm]

omit [LinearOrder ι] in
/-- A vector of a counted weight goes to one of pure degree. -/
theorem map_weightSpace {z : ℤ} {a : A.carrier} (ha : a ∈ A.weightSpace (counted c z)) :
    g a ∈ N.weightSpace c ∧ e z (g a) = g a ∧ ∀ w ≠ z, e w (g a) = 0 := by
  have hact : ∀ s r w, ((r ^ w : ℂˣ) : ℂ) • N.action s (e w (g a)) =
      ((c s * r ^ z : ℂˣ) : ℂ) • e w (g a) := fun s r w => by
    rw [← h.action, A.mem_weightSpace.1 ha, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower]
    rfl
  have hne : ∀ w ≠ z, e w (g a) = 0 := fun w hw => by
    have e' := hact 1 (Units.mk0 2 two_ne_zero) w
    rw [map_one, Module.End.one_apply, map_one, one_mul, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at e'
    refine e'.resolve_left fun e'' => hw ?_
    refine zpow_right_injective₀ (two_pos (α := ℝ)) (by norm_num) ?_
    have := congrArg norm e''
    simpa [norm_zpow] using this
  refine ⟨fun s => h.ext fun w => ?_, h.ext fun w => ?_, hne⟩
  · rw [h.proj_action, LinearMap.map_smul_of_tower]
    rcases eq_or_ne w z with rfl | hw
    · simpa using hact s 1 w
    · rw [hne w hw, map_zero, smul_zero]
  · rw [← Module.End.mul_apply, h.proj]
    rcases eq_or_ne w z with rfl | hw
    · rw [if_pos rfl]
    · rw [if_neg hw, LinearMap.zero_apply, hne w hw]

omit [LinearOrder ι] in
theorem mem_weightSpace_of_map {z : ℤ} {a : A.carrier} (ha : g a ∈ N.weightSpace c)
    (hz : e z (g a) = g a) : a ∈ A.weightSpace (counted c z) := by
  rintro ⟨s, r⟩
  refine h.injective (h.ext fun z' => ?_)
  rw [h.action, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  show ((r ^ z' : ℂˣ) : ℂ) • N.action s (e z' (g a)) = ((c s * r ^ z : ℂˣ) : ℂ) • e z' (g a)
  rcases eq_or_ne z' z with rfl | hw
  · rw [hz, N.mem_weightSpace.1 ha, smul_smul, mul_comm]
    simp
  · rw [← hz, ← Module.End.mul_apply, h.proj, if_neg hw, LinearMap.zero_apply, map_zero,
      smul_zero, smul_zero]

omit [LinearOrder ι] in
theorem base_map (a : A.carrier) : d₀ (g a) = 0 :=
  LinearMap.mem_ker.1 (h.range_eq ▸ LinearMap.mem_range_self g a)

omit [LinearOrder ι] in
/-- Sections of the cycles of `d₀` are killed by `d₀`. -/
theorem localOp_base_map {J : Finset ι} (b : A.Local J) :
    N.localOp J d₀ (IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J)
      (N.toLocal J) g b) = 0 := by
  obtain ⟨⟨n, _, k, rfl⟩, hn⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (A.toLocal J) b
  refine N.smul_pow_injective J k ?_
  simp only [Submonoid.smul_def] at hn
  show indexProd J ^ k • _ = indexProd J ^ k • (0 : N.Local J)
  rw [smul_zero, ← map_smul, ← map_smul, hn, localMap_toLocal, localEnd_apply, h.base_map,
    map_zero]

omit [LinearOrder ι] in
/-- Sections of the cycles that `d₀` reaches die in the homology. -/
theorem localMap_eq_zero {J : Finset ι} {b : A.Local J} {v : N.Local J}
    (hb : IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (N.toLocal J) g b =
      N.localOp J d₀ v) :
    IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (M.toLocal J) q b = 0 := by
  obtain ⟨⟨n, _, k, rfl⟩, hn⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (A.toLocal J) b
  obtain ⟨⟨y, _, j, rfl⟩, hy⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (N.toLocal J) v
  simp only [Submonoid.smul_def] at hn hy
  have h₀ : N.toLocal J (indexProd J ^ j • g n - indexProd J ^ k • d₀ y) = 0 := by
    rw [map_sub, map_smul, map_smul, ← localMap_toLocal g J n, ← hn,
      ← localEnd_apply (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal J d₀ y, ← hy, map_smul,
      map_smul, hb, smul_smul, smul_smul, mul_comm, sub_self]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J)) (N.toLocal J)).1 h₀
  simp only [Submonoid.smul_def, smul_sub, sub_eq_zero] at hl
  have hmem : indexProd J ^ (l + j) • n ∈ LinearMap.ker q := by
    rw [h.ker_eq]
    refine ⟨indexProd J ^ (l + k) • y, ?_⟩
    rw [map_smul, map_smul, pow_add, pow_add, mul_smul, mul_smul, hl]
  refine M.smul_pow_injective J (l + j + k) ?_
  show indexProd J ^ (l + j + k) • _ = indexProd J ^ (l + j + k) • (0 : M.Local J)
  rw [smul_zero, pow_add, mul_smul, ← map_smul _ (indexProd J ^ k), hn, localMap_toLocal,
    ← map_smul, ← map_smul, LinearMap.mem_ker.1 hmem, map_zero]

/-- The symbol of a cochain that `d₀` kills comes from the cycles of `d₀`. -/
theorem exists_lift {z : ℤ} {x : N.Cochain} (hx : x ∈ N.graded I c)
    (h0 : ∀ J ∈ cover I, N.localOp J d₀ (N.level e z x J) = 0) :
    ∃ a ∈ A.graded I (counted c z), cochainMap g a = N.level e z x := by
  have H : ∀ J, ∃ a : A.Local J,
      a ∈ A.localWeight J (counted c z * countedDegree δ ^ J.card) ∧ (J ∉ cover I → a = 0) ∧
        IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (N.toLocal J) g a =
          N.level e z x J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl,
        by rw [map_zero, level_apply, hx.1 J hJ, map_zero]⟩
    obtain ⟨k, y, hy, hk⟩ := hx.2 J
    have hk' : indexProd J ^ k • N.level e z x J = N.toLocal J (e (z - J.card) y) := by
      rw [level_apply, ← map_smul, hk, localEnd_apply]
    have h₀ : N.toLocal J (d₀ (e (z - J.card) y)) = 0 := by
      rw [← localEnd_apply (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal J d₀, ← hk', map_smul,
        show localEnd _ N.toLocal J d₀ (N.level e z x J) = 0 from h0 J hJ, smul_zero]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J)) (N.toLocal J)).1 h₀
    have hmem : indexProd J ^ l • e (z - J.card) y ∈ LinearMap.range g := by
      rw [h.range_eq, LinearMap.mem_ker, map_smul]
      exact hl
    obtain ⟨n, hn⟩ := hmem
    have hw : n ∈ A.weightSpace (counted (c * δ ^ J.card * weightProd χ J ^ (k + l))
        (z - J.card)) := by
      refine h.mem_weightSpace_of_map ?_ ?_
      · rw [hn]
        refine N.weightSpace_congr (fun s => by simp [pow_add, mul_assoc])
          (N.smul_pow_mem_weightSpace J l (c := c * δ ^ J.card * weightProd χ J ^ k) fun s => ?_)
        rw [← h.proj_action, hy s, LinearMap.map_smul_of_tower]
      · rw [hn, map_smul, ← Module.End.mul_apply, h.proj, if_pos rfl]
    obtain ⟨a, ha⟩ := A.exists_smul_pow_eq J (k + l) n
    refine ⟨a, ⟨k + l, n, by rw [counted_weight]; exact hw, ha⟩, fun h' => absurd hJ h',
      N.smul_pow_injective J (k + l) ?_⟩
    show indexProd J ^ (k + l) • _ = indexProd J ^ (k + l) • N.level e z x J
    rw [← map_smul, ha, localMap_toLocal, hn, map_smul, add_comm, pow_add, mul_smul, hk']
  choose a ha ha0 hag using H
  exact ⟨a, ⟨ha0, ha⟩, funext hag⟩

/-- Cochains of the cycles of a counted weight have pure level. -/
theorem cochainMap_level {z : ℤ} {a : A.Cochain} (ha : a ∈ A.graded I (counted c z)) :
    cochainMap g a ∈ N.graded I c ∧
      ∀ w, N.level e w (cochainMap g a) = if w = z then cochainMap g a else 0 := by
  have key : ∀ J, ∃ k y, y ∈ N.weightSpace (c * δ ^ J.card * weightProd χ J ^ k) ∧
      indexProd J ^ k • cochainMap g a J = N.toLocal J y ∧
      e (z - J.card) y = y ∧ ∀ w ≠ z - J.card, e w y = 0 := by
    intro J
    obtain ⟨k, n, hn, hk⟩ := ha.2 J
    rw [counted_weight] at hn
    exact ⟨k, g n, (h.map_weightSpace hn).1,
      by rw [cochainMap_apply, ← map_smul, hk, localMap_toLocal], (h.map_weightSpace hn).2⟩
  refine ⟨⟨fun J hJ => by rw [cochainMap_apply, ha.1 J hJ, map_zero], fun J => ?_⟩,
    fun w => funext fun J => ?_⟩
  · obtain ⟨k, y, hy, hk, -⟩ := key J
    exact ⟨k, y, hy, hk⟩
  · obtain ⟨k, y, -, hk, hyz, hyw⟩ := key J
    refine N.smul_pow_injective J k ?_
    show indexProd J ^ k • N.level e w (cochainMap g a) J = indexProd J ^ k • _
    rw [level_apply, ← map_smul, hk, localEnd_apply]
    split_ifs with hw
    · rw [hw, hyz, hk]
    · rw [hyw _ fun e' => hw (by omega), map_zero, Pi.zero_apply, smul_zero]

/-- Cochains of the cycles that die in the homology are reached by `d₀`. -/
theorem exists_base_preimage {z : ℤ} {a : A.Cochain} (ha : a ∈ A.graded I (counted c z))
    (hqa : cochainMap q a = 0) :
    ∃ u ∈ N.graded I (c * δ), (∀ w, N.level e w u = if w = z then u else 0) ∧
      ∀ J, (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ (u J) = cochainMap g a J := by
  have hint : IntertwinesUpTo N.action N.action δ⁻¹ (d₀.restrictScalars ℂ) := fun s v => by
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, h.base_action,
      smul_smul, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have H : ∀ J, ∃ u : N.Local J, u ∈ N.localWeight J (c * δ * δ ^ J.card) ∧
      (J ∉ cover I → u = 0) ∧ (∀ w, N.localOp J (e (w - J.card)) u = if w = z then u else 0) ∧
        (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ u = cochainMap g a J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, fun w => by simp,
        by rw [map_zero, smul_zero, cochainMap_apply, ha.1 J hJ, map_zero]⟩
    obtain ⟨k, n, hn, hk⟩ := ha.2 J
    have h₀ : M.toLocal J (q n) = 0 := by
      rw [← localMap_toLocal q J n, ← hk, map_smul, ← cochainMap_apply, hqa, Pi.zero_apply,
        smul_zero]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J)) (M.toLocal J)).1 h₀
    have hq : indexProd J ^ l • n ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_smul]
      exact hl
    rw [h.ker_eq] at hq
    obtain ⟨v, hv⟩ := hq
    have hn' : indexProd J ^ l • n ∈ A.weightSpace (counted (c * δ ^ J.card *
        weightProd χ J ^ (k + l)) (z - J.card)) := by
      rw [← counted_weight]
      exact A.weightSpace_congr (fun s => by simp [pow_add, mul_assoc])
        (A.smul_pow_mem_weightSpace J l hn)
    obtain ⟨hgw, hgz, -⟩ := h.map_weightSpace hn'
    set c' := c * δ * δ ^ J.card * weightProd χ J ^ (k + l)
    set v' := e (z - J.card) (weightProjection N.iSup_weightVectors (toCharacter c') v) with hv'def
    have hv' : d₀ v' = g (indexProd J ^ l • n) := by
      rw [hv'def, ← Module.End.mul_apply, ← h.comm, Module.End.mul_apply]
      have e₁ := hint.map_weightProjection N.iSup_weightVectors N.iSup_weightVectors
        (toCharacter c') v
      simp only [LinearMap.restrictScalars_apply] at e₁
      rw [e₁, hv, weightProjection_of_mem, hgz]
      rw [← toCharacter_mul, show δ⁻¹ * c' = c * δ ^ J.card * weightProd χ J ^ (k + l) by
        refine MonoidHom.ext fun s => ?_
        simp only [c', MonoidHom.mul_apply, MonoidHom.inv_apply]
        rw [mul_comm (c s) (δ s), mul_assoc (δ s), mul_assoc (δ s), inv_mul_cancel_left]]
      exact hgw
    obtain ⟨u, hu⟩ :=
      N.exists_smul_pow_eq J (k + l) ((-1 : MvPolynomial ι ℂ) ^ J.card • v')
    refine ⟨u, ⟨k + l, _, ?_, hu⟩, fun h' => absurd hJ h', fun w => ?_,
      N.smul_pow_injective J (k + l) ?_⟩
    · have hmem : v' ∈ N.weightSpace c' := fun s => by
        rw [hv'def, ← h.proj_action, weightProjection_mem N.iSup_weightVectors _ v s,
          LinearMap.map_smul_of_tower]
      rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with h' | h' <;> rw [h']
      · rwa [one_smul]
      · rw [neg_one_smul]; exact neg_mem hmem
    · refine N.smul_pow_injective J (k + l) ?_
      show indexProd J ^ (k + l) • _ = indexProd J ^ (k + l) • _
      rw [← map_smul, hu, localEnd_apply, map_smul, hv'def, ← Module.End.mul_apply, h.proj]
      split_ifs with h₁ h₂ h₂
      · rw [h₁, hu]
      · exact absurd (by omega) h₂
      · exact absurd (by rw [h₂]) h₁
      · rw [LinearMap.zero_apply, smul_zero, map_zero, smul_zero]
    · show indexProd J ^ (k + l) • _ = indexProd J ^ (k + l) • cochainMap g a J
      rw [smul_comm, ← map_smul, hu, map_smul, map_smul, localEnd_apply, hv', smul_smul, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul, map_smul, map_smul, cochainMap_apply,
        ← localMap_toLocal g J n, ← hk, map_smul, smul_smul, ← pow_add, add_comm]
  choose u hu hu0 hlev hd using H
  exact ⟨u, ⟨hu0, hu⟩, fun w => funext fun J => by
    rw [level_apply, hlev J w]
    split_ifs <;> rfl, hd⟩

end

theorem coverDifferential_apply_eq {x : N.Cochain} {J : Finset ι} (hJ : J ∈ cover I) :
    N.coverDifferential I x J = (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J N.differential (x J) +
      ∑ i ∈ J, (sign i J : MvPolynomial ι ℂ) •
        restrict (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal (J.erase i) J (x (J.erase i)) := by
  rw [coverDifferential_apply, proj_apply_of_mem hJ, LocalizedCech.differential_apply]

theorem level_restrict (x : N.Cochain) (z : ℤ) {J : Finset ι} {i : ι} (hi : i ∈ J) :
    N.localOp J (e (z - J.card))
        (restrict (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal (J.erase i) J (x (J.erase i))) =
      restrict (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal (J.erase i) J
        (N.level e (z - 1) x (J.erase i)) := by
  rw [level_apply, localEnd_restrict _ _ (J.erase_subset i)]
  have hc : z - 1 - ((J.erase i).card : ℤ) = z - J.card := by
    have := Finset.card_erase_add_one hi
    omega
  rw [hc]

variable (h : N.IsLeadingPart e m d₀ d₁ g q)
include h

/-- On cochains that vanish below level `z` only `d₀` reaches level `z`. -/
theorem level_differential {x : N.Cochain} {z : ℤ} (hx : ∀ w < z, N.level e w x = 0)
    {J : Finset ι} (hJ : J ∈ cover I) :
    N.level e z (N.coverDifferential I x) J =
      (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ (N.level e z x J) := by
  rw [level_apply, coverDifferential_apply_eq hJ, map_add, map_smul, map_sum,
    h.localOp_leading fun w hw => ?_, ← level_apply, add_eq_left]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, level_restrict x z hi, hx (z - 1) (by omega), Pi.zero_apply, map_zero,
      smul_zero]
  · have := congrFun (hx (w + J.card) (by omega)) J
    rwa [level_apply, add_sub_cancel_right] at this

/-- One level higher the cover and `d₁` enter. -/
theorem level_differential_next {x : N.Cochain} {z : ℤ} (hx : ∀ w < z, N.level e w x = 0)
    {J : Finset ι} (hJ : J ∈ cover I) :
    N.level e (z + 1) (N.coverDifferential I x) J =
      (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ (N.level e (z + 1) x J) +
        (N.withDifferential d₁ h.step_action).coverDifferential I (N.level e z x) J := by
  rw [coverDifferential_apply (M := N.withDifferential d₁ h.step_action),
    proj_apply_of_mem hJ, LocalizedCech.differential_apply]
  rw [level_apply, coverDifferential_apply_eq hJ, map_add, map_smul, map_sum,
    show z + 1 - (J.card : ℤ) = z - J.card + 1 by ring, h.localOp_next fun w hw => ?_,
    show z - (J.card : ℤ) + 1 = z + 1 - J.card by ring, ← level_apply, ← level_apply, smul_add,
    add_assoc]
  · refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_))
    rw [map_smul, level_restrict x (z + 1) hi, add_sub_cancel_right]
  · have := congrFun (hx (w + J.card) (by omega)) J
    rwa [level_apply, add_sub_cancel_right] at this

/-- The inclusion of the cycles of `d₀` takes the differential to that of the cover and `d₁`. -/
theorem cochainMap_differential_step (a : A.Cochain) :
    cochainMap g (A.coverDifferential I a) =
      (N.withDifferential d₁ h.step_action).coverDifferential I (cochainMap g a) :=
  cochainMap_coverDifferential (M' := N.withDifferential d₁ h.step_action)
    (fun n => (h.map_differential n).1) I a

/-- The symbol of a cycle is a cycle of the homology of `d₀`, and when that is a boundary the cycle
is one modulo the next level. -/
theorem exists_eq_boundary_add {z : ℤ} {x : N.Cochain} (hx : x ∈ N.cycles I c)
    (hlow : ∀ w < z, N.level e w x = 0) {a : A.Cochain} (ha : a ∈ A.graded I (counted c z))
    (hag : cochainMap g a = N.level e z x)
    (hb : cochainMap q a ∈ M.boundaries I (counted c z)) :
    ∃ b ∈ N.boundaries I c, ∀ w < z + 1, N.level e w (x - b) = 0 := by
  have hqact := h.map_action
  obtain ⟨η, hη, hηq⟩ := hb
  obtain ⟨a', ha', rfl⟩ := exists_cochainMap_eq_of_surjective hqact h.surjective hη
  have hqd : ∀ n, q (A.differential n) = M.differential (q n) := fun n => (h.map_differential n).2
  set a'' := a - A.coverDifferential I a' with ha''def
  have ha'' : a'' ∈ A.graded I (counted c z) :=
    sub_mem ha (A.coverDifferential_mem_graded I ha')
  have hqa : cochainMap q a'' = 0 := by
    rw [ha''def, map_sub, cochainMap_coverDifferential hqd, hηq, sub_self]
  obtain ⟨u, hu, hulev, hud⟩ := h.exists_base_preimage ha'' hqa
  rw [counted_mul_countedDegree] at ha'
  obtain ⟨hy, hylev⟩ := h.cochainMap_level ha'
  set y := cochainMap g a' with hydef
  refine ⟨N.coverDifferential I (y + u), Submodule.mem_map_of_mem (add_mem hy hu), fun w hw => ?_⟩
  funext J
  rw [map_sub, Pi.sub_apply, map_add, map_add, Pi.add_apply, Pi.zero_apply, sub_eq_zero]
  by_cases hJ : J ∈ cover I
  swap
  · rw [level_apply, hx.1.1 J hJ, map_zero, level_apply, level_apply,
      coverDifferential_apply, coverDifferential_apply, proj_apply_of_notMem hJ,
      proj_apply_of_notMem hJ, map_zero, add_zero]
  have hu' : ∀ w' < z, N.level e w' u = 0 := fun w' hw' => by rw [hulev, if_neg hw'.ne]
  have hy' : ∀ w' < z - 1, N.level e w' y = 0 := fun w' hw' => by rw [hylev, if_neg hw'.ne]
  have hsq : (-1 : MvPolynomial ι ℂ) ^ J.card • N.localOp J d₀ (u J) = cochainMap g a'' J := hud J
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hw) with hwz | rfl
  · rw [congrFun (hlow w hwz) J, h.level_differential (fun w' hw' => hu' w' (hw'.trans hwz)) hJ,
      congrFun (hu' w hwz) J, h.level_differential (fun w' hw' => hy' w' (by omega)) hJ, hylev w]
    split_ifs with hw1
    · rw [hydef, cochainMap_apply, h.localOp_base_map]
      simp
    · simp
  · rw [h.level_differential hu' hJ, hulev w, if_pos rfl, hsq,
      show N.level e w (N.coverDifferential I y) J = N.level e (w - 1 + 1)
        (N.coverDifferential I y) J by rw [sub_add_cancel],
      h.level_differential_next hy' hJ, hylev (w - 1 + 1), if_neg (by omega), hylev (w - 1),
      if_pos rfl, Pi.zero_apply, map_zero, smul_zero, zero_add, hydef,
      ← h.cochainMap_differential_step, ← hag, ha''def, map_sub, Pi.sub_apply,
      add_sub_cancel]

/-- The symbol of a cycle is a cycle of the homology of `d₀`. -/
theorem cochainMap_mem_cycles {z : ℤ} {x : N.Cochain} (hx : x ∈ N.cycles I c)
    (hlow : ∀ w < z, N.level e w x = 0) {a : A.Cochain} (ha : a ∈ A.graded I (counted c z))
    (hag : cochainMap g a = N.level e z x) :
    cochainMap q a ∈ M.cycles I (counted c z) := by
  refine ⟨(MulOneClass.mul_one (counted c z)) ▸
    (shiftsWeights_one h.map_action).cochainMap_mem_graded ha, ?_⟩
  show M.coverDifferential I (cochainMap q a) = 0
  rw [← cochainMap_coverDifferential (fun n => (h.map_differential n).2)]
  funext J
  by_cases hJ : J ∈ cover I
  swap
  · rw [cochainMap_apply, coverDifferential_apply, proj_apply_of_notMem hJ, map_zero,
      Pi.zero_apply]
  refine h.localMap_eq_zero (v := -((-1 : MvPolynomial ι ℂ) ^ J.card • N.level e (z + 1) x J)) ?_
  have e₁ := h.level_differential_next (I := I) hlow hJ
  rw [show N.coverDifferential I x = 0 from hx.2, map_zero, Pi.zero_apply, eq_comm,
    add_comm, ← eq_neg_iff_add_eq_zero, ← hag,
    ← h.cochainMap_differential_step] at e₁
  rw [map_neg, map_smul]
  exact e₁

/-- **Finiteness from the leading part.** -/
theorem finiteDimensional_homology (hsq : N.differential * N.differential = 0)
    (hM : ∀ c, FiniteDimensional ℂ (M.Homology I c)) (c : Γ →* ℂˣ) :
    FiniteDimensional ℂ (N.Homology I c) := by
  classical
  let F : ℕ → Submodule ℂ N.Cochain := fun w => ⨅ z : ℤ, ⨅ _ : z < w, LinearMap.ker (N.level e z)
  have hF : ∀ {w : ℕ} {x : N.Cochain}, x ∈ F w ↔ ∀ z : ℤ, z < w → N.level e z x = 0 := by
    simp [F]
  have hBZ : N.boundaries I c ≤ N.cycles I c := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨N.coverDifferential_mem_graded I hy, ?_⟩
    show N.coverDifferential I (N.coverDifferential I y) = 0
    rw [coverDifferential_coverDifferential (x := 0) (u := 0) (by rw [hsq, zero_mul]) hy.1]
    funext J
    simp [cochainMap_apply]
  suffices hex : ∃ S : Submodule ℂ N.Cochain,
      S.FG ∧ S ≤ N.cycles I c ∧ N.cycles I c ≤ S ⊔ N.boundaries I c by
    obtain ⟨S, hS, -, hle⟩ := hex
    exact Submodule.finite_quotient_submoduleOf_iff.2 ⟨S, hS, hle⟩
  refine Submodule.exists_fg_le_sup_of_filtration hBZ F (m + I.card) ?_ ?_ ?_
  · refine fun x hx => hF.2 fun z hz => funext fun J => ?_
    rw [level_apply, h.eq_zero_of_notMem (by simp only [Finset.mem_Ico]; omega), map_zero,
      LinearMap.zero_apply, Pi.zero_apply]
  · rintro x ⟨hx, hxF⟩
    suffices hx0 : x = 0 by rw [hx0]; exact zero_mem _
    funext J
    by_cases hJ : J ∈ cover I
    swap
    · exact hx.1.1 J hJ
    refine h.eq_zero_of_localOp fun z => ?_
    by_cases hz : z ∈ Finset.Ico (0 : ℤ) m
    swap
    · rw [h.eq_zero_of_notMem hz, map_zero, LinearMap.zero_apply]
    have hcard : (J.card : ℤ) ≤ I.card := by exact_mod_cast Finset.card_le_card hJ.2
    simp only [Finset.mem_Ico] at hz
    have := congrFun (hF.1 hxF (z + J.card) (by push_cast; omega)) J
    rwa [level_apply, add_sub_cancel_right] at this
  intro w _
  obtain ⟨SM, hSM, hleM⟩ := Submodule.finite_quotient_submoduleOf_iff.1 (hM (counted c w))
  let P : Submodule ℂ (N.Cochain × A.Cochain) :=
    (N.cycles I c ⊓ F w).prod (A.graded I (counted c w)) ⊓
      LinearMap.ker (N.level e w ∘ₗ LinearMap.fst ℂ _ _ -
        (cochainMap g).restrictScalars ℂ ∘ₗ LinearMap.snd ℂ _ _)
  let Φ := (M.boundaries I (counted c w)).mkQ ∘ₗ (cochainMap q).restrictScalars ℂ ∘ₗ
    LinearMap.snd ℂ N.Cochain A.Cochain
  obtain ⟨G, hG, -, hPle⟩ := Submodule.exists_fg_le_sup_of_fg_map Φ (P := P)
    (B := (N.boundaries I c ⊔ F (w + 1)).comap (LinearMap.fst ℂ _ _)) (by
      have : IsNoetherian ℂ (SM.map (M.boundaries I (counted c w)).mkQ) :=
        isNoetherian_of_fg_of_noetherian _ (hSM.map _)
      refine Submodule.FG.of_le (hSM.map (M.boundaries I (counted c w)).mkQ) ?_
      rintro _ ⟨⟨x, a⟩, ⟨⟨⟨hx, hxF⟩, ha⟩, heq⟩, rfl⟩
      obtain ⟨s, hs, b, hb, e'⟩ := Submodule.mem_sup.1
        (hleM (h.cochainMap_mem_cycles hx (hF.1 hxF) ha (sub_eq_zero.1 heq).symm))
      refine ⟨s, hs, (Submodule.Quotient.eq _).2 ?_⟩
      show s - cochainMap q a ∈ _
      rw [← e', sub_add_cancel_left]
      exact neg_mem hb)
    (by
      rintro ⟨x, a⟩ ⟨⟨⟨hx, hxF⟩, ha⟩, heq⟩ h0
      obtain ⟨b, hb, hb'⟩ := h.exists_eq_boundary_add hx (hF.1 hxF) ha (sub_eq_zero.1 heq).symm
        ((Submodule.Quotient.mk_eq_zero _).1 h0)
      refine Submodule.mem_sup.2 ⟨b, hb, x - b, hF.2 fun z hz => hb' z ?_, add_sub_cancel b x⟩
      push_cast at hz
      exact hz)
  refine ⟨G.map (LinearMap.fst ℂ _ _), hG.map _, fun x hx => ?_⟩
  have h0 : ∀ J ∈ cover I, N.localOp J d₀ (N.level e w x J) = 0 := fun J hJ => by
    have e₁ := h.level_differential (I := I) (hF.1 hx.2) hJ
    rw [show N.coverDifferential I x = 0 from hx.1.2, map_zero, Pi.zero_apply, eq_comm] at e₁
    rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with h' | h' <;> rw [h'] at e₁
    · rwa [one_smul] at e₁
    · rwa [neg_one_smul, neg_eq_zero] at e₁
  obtain ⟨a, ha, hag⟩ := h.exists_lift hx.1.1 h0
  have hP : (x, a) ∈ P := ⟨⟨hx, ha⟩, sub_eq_zero.2 hag.symm⟩
  obtain ⟨p, hp, b, hb, e'⟩ := Submodule.mem_sup.1 (hPle hP)
  exact Submodule.mem_sup.2
    ⟨p.1, Submodule.mem_map_of_mem hp, b.1, hb, congrArg Prod.fst e'⟩

end IsLeadingPart

end WeightedModule

end LocalizedCech
