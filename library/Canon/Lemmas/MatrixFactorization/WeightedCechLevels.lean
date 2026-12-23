/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechExact

/-!
# The levels of a graded module with weights

Let a module with weights have a finite grading and a differential that squares to zero and lowers
the degree by at most one.  The elements in degrees at least `k` whose differentials are so, and
the span of the elements in these degrees and their differentials, are submodules stable under the
differential, the first inside the second with exact quotient, and the quotient of the first by
the second for `k + 1` is the homology of the lowering part in degree `k`, here any module `L k`
with a map presenting it.  So when all these levels but one are acyclic on a cover, the Čech
homology of the module is that of the remaining one.

## Main definitions

* `LocalizedCech.WeightedModule.subModule`: a stable submodule as a module with weights.
* `LocalizedCech.WeightedModule.IsLevels`: the data.

## Main results

* `LocalizedCech.WeightedModule.nonempty_homology_equiv_of_quotient_acyclic`,
  `LocalizedCech.WeightedModule.nonempty_homology_equiv_of_sub_acyclic`: short exact sequences.
* `LocalizedCech.WeightedModule.IsLevels.nonempty_homology_equiv`: the homology of the one level.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}

/-! ### Stable submodules -/

section Sub

variable (N : WeightedModule χ δ) (p : Submodule (MvPolynomial ι ℂ) N.carrier)
  (hp : ∀ s, ∀ m ∈ p, N.action s m ∈ p) (hd : ∀ m ∈ p, N.differential m ∈ p)

/-- A submodule stable under the action and the differential. -/
@[reducible]
def subModule : WeightedModule χ δ where
  carrier := p
  action :=
    { toFun := fun s =>
        { toFun := fun m => ⟨N.action s m.1, hp s m.1 m.2⟩
          map_add' := fun m m' => Subtype.ext (map_add (N.action s) m.1 m'.1)
          map_smul' := fun a m => Subtype.ext (map_smul (N.action s) a m.1) }
      map_one' := LinearMap.ext fun m => Subtype.ext (by simp)
      map_mul' := fun s t => LinearMap.ext fun m => Subtype.ext (by simp) }
  action_smul s i m := Subtype.ext (N.action_smul s i m.1)
  differential := N.differential.restrict hd
  differential_action s m := Subtype.ext (N.differential_action s m.1)
  iSup_weightVectors := by
    refine MatrixFactorization.iSup_weightVectors_restrictAction (ρ := N.action)
      (p.restrictScalars ℂ) hp fun m hmp => ?_
    clear hmp
    have hm : m ∈ ⨆ c, weightVectors N.action c := N.iSup_weightVectors ▸ Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | mem c x hx => exact Submodule.subset_span ⟨c, x, funext hx⟩
    | zero =>
      rw [show (fun s => N.action s 0) = 0 from funext fun s => map_zero _]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [show (fun s => N.action s (a + b)) = (fun s => N.action s a) + fun s => N.action s b from
        funext fun s => map_add _ _ _]
      exact add_mem ha hb

end Sub

/-! ### Short exact sequences -/

section Exact

variable {A B C : WeightedModule χ δ} {f : A.carrier →ₗ[MvPolynomial ι ℂ] B.carrier}
  {g : B.carrier →ₗ[MvPolynomial ι ℂ] C.carrier} {I : Finset ι}

/-- The Čech homology vanishes in the weights that differ from `c` by a power of that of the
differential. -/
def IsAcyclicOn (M : WeightedModule χ δ) (I : Finset ι) (c : Γ →* ℂˣ) : Prop :=
  ∀ j : ℤ, Subsingleton (M.Homology I (c * δ ^ j))

theorem IsAcyclicOn.shift {M : WeightedModule χ δ} {c : Γ →* ℂˣ} (h : M.IsAcyclicOn I c) (i : ℤ) :
    M.IsAcyclicOn I (c * δ ^ i) := fun j =>
  (congrArg (fun c' => Subsingleton (M.Homology I c'))
    (MonoidHom.ext fun x => by simp [zpow_add, _root_.mul_assoc])).mp (h (i + j))

theorem IsAcyclicOn.exists_eq {M : WeightedModule χ δ} {c₀ c : Γ →* ℂˣ} (h : M.IsAcyclicOn I c₀)
    (j : ℤ) (hj : c₀ * δ ^ j = c) {x : M.Cochain} (hx : x ∈ M.graded I c)
    (h0 : M.coverDifferential I x = 0) :
    ∃ y ∈ M.graded I (c * δ), M.coverDifferential I y = x := by
  have : Subsingleton (M.Homology I c) := hj ▸ h j
  have e : M.homologyClass (I := I) (c := c) ⟨x, hx, h0⟩ = 0 := Subsingleton.elim _ _
  have e' := (Submodule.Quotient.mk_eq_zero _).1 e
  exact Submodule.mem_map.1 e'

theorem isAcyclicOn_of_equiv {M M' : WeightedModule χ δ} {c : Γ →* ℂˣ}
    (h : ∀ j : ℤ, Nonempty (M.Homology I (c * δ ^ j) ≃ₗ[ℂ] M'.Homology I (c * δ ^ j)))
    (hM : M'.IsAcyclicOn I c) : M.IsAcyclicOn I c := fun j =>
  have := hM j
  (h j).some.toEquiv.subsingleton

theorem cochainMap_mem_graded_of_shift {M M' : WeightedModule χ δ}
    {F : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier} (hF : ShiftsWeights F 1) {c : Γ →* ℂˣ}
    {x : M.Cochain} (hx : x ∈ M.graded I c) : cochainMap F x ∈ M'.graded I c :=
  (congrArg (_ ∈ M'.graded I ·) (mul_one c)).mp (hF.cochainMap_mem_graded hx)

/-- An isomorphism of the homologies in each weight from a map of cycles. -/
theorem nonempty_homology_equiv_of_map {M M' : WeightedModule χ δ}
    {F : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier} (hF : ShiftsWeights F 1)
    (hd : ∀ m, F (M.differential m) = M'.differential (F m)) (c : Γ →* ℂˣ)
    (hsurj : ∀ y ∈ M'.cycles I c, ∃ x ∈ M.cycles I c, ∃ z ∈ M'.graded I (c * δ),
      cochainMap F x = y + M'.coverDifferential I z)
    (hinj : ∀ x ∈ M.cycles I c, ∀ z ∈ M'.graded I (c * δ),
      cochainMap F x = M'.coverDifferential I z → ∃ y ∈ M.graded I (c * δ),
        M.coverDifferential I y = x) :
    Nonempty (M.Homology I c ≃ₗ[ℂ] M'.Homology I c) := by
  have hg : ∀ {c : Γ →* ℂˣ} {x : M.Cochain}, x ∈ M.graded I c →
      cochainMap F x ∈ M'.graded I c := fun {c x} hx =>
    cochainMap_mem_graded_of_shift hF hx
  let φ : M.cycles I c →ₗ[ℂ] M'.Homology I c :=
    Submodule.mkQ _ ∘ₗ ((cochainMap F).restrictScalars ℂ).restrict fun x hx =>
      ⟨hg hx.1, by
        show M'.coverDifferential I (cochainMap F x) = 0
        rw [← cochainMap_coverDifferential hd, show M.coverDifferential I x = 0 from hx.2,
          map_zero]⟩
  have hφ : Function.Surjective φ := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨x, hx, z, hz, e⟩ := hsurj y y.2
      refine ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_map.2 ⟨z, hz, ?_⟩)⟩
      show M'.coverDifferential I z = cochainMap F x - y
      rw [e, add_sub_cancel_left]
  have hker : (M.boundaries I c).submoduleOf (M.cycles I c) = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, hz, e⟩
      refine Submodule.mem_map.2 ⟨cochainMap F z, hg hz, ?_⟩
      show M'.coverDifferential I (cochainMap F z) = cochainMap F x
      rw [← cochainMap_coverDifferential hd, e]
    · rintro ⟨z, hz, e⟩
      exact hinj x x.2 z hz e.symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hφ)⟩

omit [LinearOrder ι] in
/-- A composite that vanishes kills the cochains. -/
theorem cochainMap_cochainMap_eq_zero (h : ∀ m, g (f m) = 0) (x : A.Cochain) :
    cochainMap g (cochainMap f x) = 0 := by
  funext J
  obtain ⟨⟨m, _, k, rfl⟩, hk⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (indexProd J)) (A.toLocal J) (x J)
  refine C.smul_pow_injective J k ?_
  simp only [Submonoid.smul_def] at hk
  show indexProd J ^ k • _ = indexProd J ^ k • (0 : C.Local J)
  rw [smul_zero, cochainMap_apply, cochainMap_apply, ← map_smul, ← map_smul, hk, localMap_toLocal,
    localMap_toLocal, h, map_zero]

variable (hB : B.differential * B.differential = 0)
  (hf : ShiftsWeights f 1) (hinj : Function.Injective f)
  (hfd : ∀ m, f (A.differential m) = B.differential (f m))
  (hg : ∀ s m, C.action s (g m) = g (B.action s m)) (hsurj : Function.Surjective g)
  (hgd : ∀ m, g (B.differential m) = C.differential (g m))
  (hker : LinearMap.ker g = LinearMap.range f)

include hf hinj hker in
theorem exists_cochainMap_eq_of_exact {c : Γ →* ℂˣ} {y : B.Cochain} (hy : y ∈ B.graded I c)
    (h0 : cochainMap g y = 0) : ∃ x ∈ A.graded I c, cochainMap f x = y := by
  exact exists_cochainMap_eq_of_mem_ker hf hinj hker
    ((congrArg (y ∈ B.graded I ·) (mul_one c)).mpr hy) h0

include hB hf hinj hfd hg hsurj hgd hker in
/-- When the quotient is acyclic the inclusion is bijective on homology. -/
theorem nonempty_homology_equiv_of_quotient_acyclic (c : Γ →* ℂˣ) (hC : C.IsAcyclicOn I c) :
    Nonempty (A.Homology I c ≃ₗ[ℂ] B.Homology I c) := by
  refine nonempty_homology_equiv_of_map hf hfd c (fun y hy => ?_) fun x hx z hz e => ?_
  · have hgy : cochainMap g y ∈ C.graded I c :=
      cochainMap_mem_graded_of_shift (fun s m => (hg s m).trans (one_smul ℂ _).symm) hy.1
    obtain ⟨v, hv, hv'⟩ := hC.exists_eq 0 (MonoidHom.ext fun x => by simp) hgy (by
      rw [← cochainMap_coverDifferential hgd, show B.coverDifferential I y = 0 from hy.2,
        map_zero])
    obtain ⟨u, hu, rfl⟩ := exists_cochainMap_eq_of_surjective hg hsurj hv
    obtain ⟨x, hx, hxy⟩ := exists_cochainMap_eq_of_exact (A := A) hf hinj hker
      (sub_mem hy.1 (B.coverDifferential_mem_graded I hu))
      (by rw [map_sub, cochainMap_coverDifferential hgd, hv', sub_self])
    refine ⟨x, ⟨hx, cochainMap_injective hinj ?_⟩, -u, neg_mem hu, ?_⟩
    · rw [cochainMap_coverDifferential hfd, hxy, map_sub,
        show B.coverDifferential I y = 0 from hy.2, coverDifferential_sq B hB hu.1, sub_self,
        map_zero]
    · rw [hxy, map_neg, ← sub_eq_add_neg]
  · have hgz : cochainMap g z ∈ C.graded I (c * δ) :=
      cochainMap_mem_graded_of_shift (fun s m => (hg s m).trans (one_smul ℂ _).symm) hz
    have h0 : cochainMap g (cochainMap f x) = 0 := cochainMap_cochainMap_eq_zero
      (fun m => LinearMap.mem_ker.1 (hker ▸ LinearMap.mem_range_self f m)) x
    obtain ⟨v, hv, hv'⟩ := hC.exists_eq 1 (MonoidHom.ext fun x => by simp) hgz (by
      rw [← cochainMap_coverDifferential hgd, ← e, h0])
    obtain ⟨u, hu, rfl⟩ := exists_cochainMap_eq_of_surjective hg hsurj hv
    obtain ⟨x', hx', hxz⟩ := exists_cochainMap_eq_of_exact (A := A) hf hinj hker
      (sub_mem hz (B.coverDifferential_mem_graded I hu))
      (by rw [map_sub, cochainMap_coverDifferential hgd, hv', sub_self])
    refine ⟨x', hx', cochainMap_injective hinj ?_⟩
    rw [cochainMap_coverDifferential hfd, hxz, map_sub, ← e, coverDifferential_sq B hB hu.1,
      sub_zero]

include hB hf hinj hfd hg hsurj hgd hker in
/-- When the submodule is acyclic the projection is bijective on homology. -/
theorem nonempty_homology_equiv_of_sub_acyclic (c : Γ →* ℂˣ) (hA' : A.IsAcyclicOn I c) :
    Nonempty (B.Homology I c ≃ₗ[ℂ] C.Homology I c) := by
  refine nonempty_homology_equiv_of_map (fun s m => (hg s m).trans (one_smul ℂ _).symm) hgd c
    (fun z hz => ?_) fun y hy z hz e => ?_
  · obtain ⟨y, hy, hyz⟩ := exists_cochainMap_eq_of_surjective hg hsurj hz.1
    have hcd : c * δ⁻¹ * δ = c := MonoidHom.ext fun s => by simp
    have hTy : B.coverDifferential I y ∈ B.graded I (c * δ⁻¹) :=
      B.coverDifferential_mem_graded I ((congrArg (y ∈ B.graded I ·) hcd).mpr hy)
    obtain ⟨x, hx, hxy⟩ := exists_cochainMap_eq_of_exact (A := A) hf hinj hker hTy
      (by rw [cochainMap_coverDifferential hgd, hyz]; exact hz.2)
    obtain ⟨x', hx', rfl⟩ := hA'.exists_eq (-1) (MonoidHom.ext fun x => by simp) hx (cochainMap_injective hinj (by
      rw [cochainMap_coverDifferential hfd, hxy, coverDifferential_sq B hB hy.1, map_zero]))
    have hfx : cochainMap f x' ∈ B.graded I c :=
      (congrArg (_ ∈ B.graded I ·) hcd).mp (cochainMap_mem_graded_of_shift hf hx')
    refine ⟨y - cochainMap f x', ⟨sub_mem hy hfx, ?_⟩, 0, zero_mem _, ?_⟩
    · show B.coverDifferential I (y - cochainMap f x') = 0
      rw [map_sub, ← cochainMap_coverDifferential hfd, hxy, sub_self]
    · rw [map_sub, hyz, map_zero, add_zero, sub_eq_self]
      exact cochainMap_cochainMap_eq_zero
        (fun m => LinearMap.mem_ker.1 (hker ▸ LinearMap.mem_range_self f m)) x'
  · obtain ⟨u, hu, rfl⟩ := exists_cochainMap_eq_of_surjective hg hsurj hz
    obtain ⟨x, hx, hxy⟩ := exists_cochainMap_eq_of_exact (A := A) hf hinj hker
      (sub_mem hy.1 (B.coverDifferential_mem_graded I hu))
      (by rw [map_sub, cochainMap_coverDifferential hgd, e, sub_self])
    obtain ⟨x', hx', rfl⟩ := hA'.exists_eq 0 (MonoidHom.ext fun x => by simp) hx (cochainMap_injective hinj (by
      rw [cochainMap_coverDifferential hfd, hxy, map_sub,
        show B.coverDifferential I y = 0 from hy.2, coverDifferential_sq B hB hu.1, sub_self,
        map_zero]))
    have hfx : cochainMap f x' ∈ B.graded I (c * δ) := cochainMap_mem_graded_of_shift hf hx'
    refine ⟨u + cochainMap f x', add_mem hu hfx, ?_⟩
    rw [map_add, ← cochainMap_coverDifferential hfd, hxy, add_sub_cancel]

end Exact

/-! ### The levels -/

variable {N : WeightedModule χ δ}

/-- A finite grading `e` of a module in the degrees below `m` whose differential lowers the degree
by at most one, and maps `q k` presenting as `L k` the homology of the lowering part in degree
`k`. -/
structure IsLevels (e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier) (m : ℕ)
    (L : ℕ → WeightedModule χ δ) (q : ∀ k, N.carrier →ₗ[MvPolynomial ι ℂ] (L k).carrier) :
    Prop where
  sq : N.differential * N.differential = 0
  sum_eq : ∑ k ∈ Finset.range m, e k = 1
  proj : ∀ i j, e i * e j = if i = j then e i else 0
  eq_zero : ∀ k, m ≤ k → e k = 0
  proj_action : ∀ k s x, e k (N.action s x) = N.action s (e k x)
  lower : ∀ i j, j + 1 < i → e j * N.differential * e i = 0
  map_proj : ∀ k x, q k (e k x) = q k x
  map_action : ∀ k s x, (L k).action s (q k x) = q k (N.action s x)
  map_boundary : ∀ k x, q k (N.differential (e (k + 1) x)) = 0
  exact : ∀ k x, e k x = x → (∀ j < k, e j (N.differential x) = 0) → q k x = 0 →
    ∃ y, e k (N.differential (e (k + 1) y)) = x
  surjective : ∀ k y, ∃ x, e k x = x ∧ (∀ j < k, e j (N.differential x) = 0) ∧ q k x = y
  map_differential : ∀ k x, e k x = x → (∀ j < k, e j (N.differential x) = 0) →
    q k (N.differential x) = (L k).differential (q k x)

namespace IsLevels

/-- The elements in degrees at least `k`. -/
def above (e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier) (k : ℕ) :
    Submodule (MvPolynomial ι ℂ) N.carrier :=
  ⨅ j, ⨅ _ : j < k, LinearMap.ker (e j)

/-- The elements in degrees at least `k` whose differentials are so too. -/
def closed (e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier) (k : ℕ) :
    Submodule (MvPolynomial ι ℂ) N.carrier :=
  above e k ⊓ (above e k).comap N.differential

/-- The span of the elements in degrees at least `k` and of their differentials. -/
def spanned (e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier) (k : ℕ) :
    Submodule (MvPolynomial ι ℂ) N.carrier :=
  above e k ⊔ (above e k).map N.differential

variable {e : ℕ → Module.End (MvPolynomial ι ℂ) N.carrier} {m : ℕ}
  {L : ℕ → WeightedModule χ δ} {q : ∀ k, N.carrier →ₗ[MvPolynomial ι ℂ] (L k).carrier}
  {I : Finset ι}

omit [LinearOrder ι] in
theorem mem_above {k : ℕ} {x : N.carrier} : x ∈ above e k ↔ ∀ j < k, e j x = 0 := by
  simp [above]

omit [LinearOrder ι] in
theorem mem_closed {k : ℕ} {x : N.carrier} :
    x ∈ closed e k ↔ (∀ j < k, e j x = 0) ∧ ∀ j < k, e j (N.differential x) = 0 := by
  simp [closed, mem_above]

variable (h : IsLevels e m L q)
include h

omit [LinearOrder ι] in
theorem action_mem_above (k : ℕ) (s : Γ) {x : N.carrier} (hx : x ∈ above e k) :
    N.action s x ∈ above e k :=
  mem_above.2 fun j hj => by rw [h.proj_action, mem_above.1 hx j hj, map_zero]

omit [LinearOrder ι] in
theorem action_mem_closed (k : ℕ) (s : Γ) : ∀ x ∈ closed e k, N.action s x ∈ closed e k := by
  refine fun x hx => ⟨h.action_mem_above k s hx.1, ?_⟩
  show N.differential (N.action s x) ∈ above e k
  rw [N.differential_action, ← algebraMap_smul (MvPolynomial ι ℂ)]
  exact Submodule.smul_mem _ _ (h.action_mem_above k s hx.2)

omit [LinearOrder ι] in
theorem differential_mem_closed (k : ℕ) : ∀ x ∈ closed e k, N.differential x ∈ closed e k :=
  fun x hx => ⟨hx.2, show N.differential (N.differential x) ∈ above e k by
    rw [← Module.End.mul_apply, h.sq]
    exact zero_mem _⟩

omit [LinearOrder ι] in
theorem action_mem_spanned (k : ℕ) (s : Γ) : ∀ x ∈ spanned e k, N.action s x ∈ spanned e k := by
  intro x hx
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.add_mem_sup (h.action_mem_above k s ha)
    ⟨((δ s)⁻¹ : ℂˣ).1 • N.action s b, ?_, ?_⟩
  · rw [← algebraMap_smul (MvPolynomial ι ℂ)]
    exact Submodule.smul_mem _ _ (h.action_mem_above k s hb)
  · rw [LinearMap.map_smul_of_tower, N.differential_action, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

omit [LinearOrder ι] in
theorem differential_mem_spanned (k : ℕ) :
    ∀ x ∈ spanned e k, N.differential x ∈ spanned e k := by
  intro x hx
  obtain ⟨a, ha, _, ⟨b, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, ← Module.End.mul_apply N.differential N.differential b, h.sq,
    LinearMap.zero_apply, add_zero]
  exact Submodule.mem_sup_right ⟨a, ha, rfl⟩

/-- The closed part as a module with weights. -/
abbrev closedModule (k : ℕ) : WeightedModule χ δ :=
  N.subModule (closed e k) (h.action_mem_closed k) (h.differential_mem_closed k)

/-- The spanned part as a module with weights. -/
abbrev spannedModule (k : ℕ) : WeightedModule χ δ :=
  N.subModule (spanned e k) (h.action_mem_spanned k) (h.differential_mem_spanned k)

omit [LinearOrder ι] in
theorem sub_sq (k : ℕ) : (h.closedModule k).differential * (h.closedModule k).differential = 0 :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h.sq x.1)

omit [LinearOrder ι] in
theorem span_sq (k : ℕ) :
    (h.spannedModule k).differential * (h.spannedModule k).differential = 0 :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h.sq x.1)

omit [LinearOrder ι] h in
theorem closed_le_spanned (k : ℕ) : closed e k ≤ spanned e k :=
  inf_le_left.trans le_sup_left

omit [LinearOrder ι] in
/-- The sum of the components. -/
theorem eq_sum (x : N.carrier) : x = ∑ i ∈ Finset.range m, e i x := by
  conv_lhs => rw [← Module.End.one_apply (R := MvPolynomial ι ℂ) x, ← h.sum_eq,
    LinearMap.sum_apply]

omit [LinearOrder ι] in
theorem proj_proj (i j : ℕ) (x : N.carrier) : e i (e j x) = if i = j then e i x else 0 := by
  rw [← Module.End.mul_apply, h.proj]
  split_ifs <;> rfl

omit [LinearOrder ι] in
/-- Below one less than the least degree the differential has no component. -/
theorem proj_differential_eq {k j : ℕ} (hj : j < k) {x : N.carrier} (hx : x ∈ above e k) :
    e j (N.differential x) = e j (N.differential (e (j + 1) x)) := by
  conv_lhs => rw [h.eq_sum x, map_sum, map_sum]
  rw [Finset.sum_eq_single (j + 1)]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h' | h'
    · rw [mem_above.1 hx i (by omega), map_zero, map_zero]
    · exact LinearMap.congr_fun (h.lower i j h') x
  · intro hm
    rw [h.eq_zero (j + 1) (by simpa using hm)]
    simp

omit [LinearOrder ι] in
theorem spanned_succ_le_closed (k : ℕ) : spanned e (k + 1) ≤ closed e k := by
  intro x hx
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  refine mem_closed.2 ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [map_add, mem_above.1 ha j (by omega), zero_add,
      h.proj_differential_eq (k := k + 1) (by omega) hb, mem_above.1 hb (j + 1) (by omega),
      map_zero, map_zero]
  · rw [map_add, ← Module.End.mul_apply N.differential N.differential b, h.sq,
      LinearMap.zero_apply, add_zero, h.proj_differential_eq (k := k + 1) (by omega) ha,
      mem_above.1 ha (j + 1) (by omega), map_zero, map_zero]

/-- The closed part and the spanned part have the same homology. -/
theorem nonempty_closed_equiv_spanned (k : ℕ) (c : Γ →* ℂˣ) :
    Nonempty ((h.closedModule k).Homology I c ≃ₗ[ℂ] (h.spannedModule k).Homology I c) := by
  let f : (h.closedModule k).carrier →ₗ[MvPolynomial ι ℂ] (h.spannedModule k).carrier :=
    Submodule.inclusion (closed_le_spanned k)
  have hf : ShiftsWeights f 1 := fun s a => (one_smul ℂ _).symm
  refine (congrArg (fun c' => Nonempty
    ((h.closedModule k).Homology I c ≃ₗ[ℂ] (h.spannedModule k).Homology I c')) (mul_one c)).mp
    (nonempty_homology_equiv_of_exact_cone (h.sub_sq k) (h.span_sq k) hf ?_ (fun _ => rfl) I c)
  intro a b ha hab
  obtain ⟨b₁, hb₁, _, ⟨b₂, hb₂, rfl⟩, he⟩ := Submodule.mem_sup.1 b.2
  have hdb : N.differential b.1 = a.1 := (congrArg Subtype.val hab).symm
  have h1 : b₁ ∈ closed e k := by
    refine ⟨hb₁, show N.differential b₁ ∈ above e k from ?_⟩
    rw [show N.differential b₁ = N.differential b.1 by
      rw [← he, map_add, ← Module.End.mul_apply N.differential N.differential b₂, h.sq,
        LinearMap.zero_apply, add_zero], hdb]
    exact a.2.1
  refine ⟨⟨b₁, h1⟩, ⟨b₂, Submodule.mem_sup_left hb₂⟩, Subtype.ext ?_, Subtype.ext he⟩
  show N.differential b₁ = a.1
  rw [← hdb, ← he, map_add, ← Module.End.mul_apply N.differential N.differential b₂, h.sq,
    LinearMap.zero_apply, add_zero]

omit [LinearOrder ι] in
/-- The component of least degree is a cycle of the lowering part. -/
theorem proj_closed {k : ℕ} {x : N.carrier} (hx : x ∈ closed e k) :
    ∀ j < k, e j (N.differential (e k x)) = 0 := by
  intro j hj
  rcases eq_or_ne (j + 1) k with h' | h'
  · rw [← h', ← h.proj_differential_eq hj hx.1]
    exact mem_above.1 hx.2 j hj
  · exact LinearMap.congr_fun (h.lower k j (by omega)) x

omit [LinearOrder ι] in
theorem map_differential_closed {k : ℕ} {x : N.carrier} (hx : x ∈ closed e k) :
    q k (N.differential x) = (L k).differential (q k x) := by
  rw [← h.map_proj k x,
    ← h.map_differential k _ (by rw [h.proj_proj, if_pos rfl]) (h.proj_closed hx)]
  conv_lhs => rw [h.eq_sum x, map_sum, map_sum]
  rw [Finset.sum_eq_single k]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h' | h'
    · rw [mem_above.1 hx.1 i h', map_zero, map_zero]
    rcases eq_or_ne i (k + 1) with rfl | h''
    · exact h.map_boundary k x
    · rw [← h.map_proj k, ← Module.End.mul_apply, ← Module.End.mul_apply,
        h.lower i k (by omega), LinearMap.zero_apply, map_zero]
  · intro hm
    rw [h.eq_zero k (by simpa using hm)]
    simp

omit [LinearOrder ι] in
/-- The elements of the closed part that the map to the level kills. -/
theorem mem_spanned_succ_iff {k : ℕ} {x : N.carrier} (hx : x ∈ closed e k) :
    q k x = 0 ↔ x ∈ spanned e (k + 1) := by
  constructor
  · intro hq
    obtain ⟨y, hy⟩ := h.exact k (e k x) (by rw [h.proj_proj, if_pos rfl]) (h.proj_closed hx)
      (by rw [h.map_proj, hq])
    have hy' : e (k + 1) y ∈ above e (k + 1) := mem_above.2 fun j hj => by
      rw [h.proj_proj, if_neg hj.ne]
    refine Submodule.mem_sup.2 ⟨x - N.differential (e (k + 1) y), mem_above.2 fun j hj => ?_,
      _, ⟨_, hy', rfl⟩, sub_add_cancel _ _⟩
    rcases eq_or_ne j k with rfl | hjk
    · rw [map_sub, hy, sub_self]
    · rw [map_sub, mem_above.1 hx.1 j (by omega), zero_sub, neg_eq_zero]
      exact LinearMap.congr_fun (h.lower (k + 1) j (by omega)) y
  · intro hx'
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx'
    rw [map_add, ← h.map_proj k a, mem_above.1 ha k (by omega), map_zero, zero_add,
      ← h.map_proj, h.proj_differential_eq (k := k + 1) (by omega) hb, h.map_proj, h.map_boundary]

/-- The map of the closed part to the level. -/
def toLevel (k : ℕ) : (h.closedModule k).carrier →ₗ[MvPolynomial ι ℂ] (L k).carrier :=
  q k ∘ₗ (closed e k).subtype

/-- The inclusion of the spanned part in the closed part one step below. -/
def fromSpanned (k : ℕ) :
    (h.spannedModule (k + 1)).carrier →ₗ[MvPolynomial ι ℂ] (h.closedModule k).carrier :=
  Submodule.inclusion (h.spanned_succ_le_closed k)

omit [LinearOrder ι] in
theorem toLevel_surjective (k : ℕ) : Function.Surjective (h.toLevel k) := fun y => by
  obtain ⟨x, hx, hd, rfl⟩ := h.surjective k y
  refine ⟨⟨x, mem_closed.2 ⟨fun j hj => ?_, hd⟩⟩, rfl⟩
  rw [← hx, h.proj_proj, if_neg hj.ne]

omit [LinearOrder ι] in
theorem ker_toLevel (k : ℕ) :
    LinearMap.ker (h.toLevel k) = LinearMap.range (h.fromSpanned k) := by
  ext x
  rw [LinearMap.mem_ker, show h.toLevel k x = q k x.1 from rfl, h.mem_spanned_succ_iff x.2]
  exact ⟨fun hx => ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

/-- A step over an acyclic level. -/
theorem nonempty_closed_step {k : ℕ} {c : Γ →* ℂˣ} (hL : (L k).IsAcyclicOn I c) :
    Nonempty ((h.closedModule (k + 1)).Homology I c ≃ₗ[ℂ] (h.closedModule k).Homology I c) := by
  obtain ⟨e₁⟩ := h.nonempty_closed_equiv_spanned (I := I) (k + 1) c
  obtain ⟨e₂⟩ := nonempty_homology_equiv_of_quotient_acyclic (A := h.spannedModule (k + 1))
    (h.sub_sq _) (f := h.fromSpanned k) (fun _ _ => (one_smul ℂ _).symm)
    (Submodule.inclusion_injective _) (fun _ => rfl) (g := h.toLevel k)
    (fun s x => h.map_action k s x.1) (h.toLevel_surjective k)
    (fun x => h.map_differential_closed x.2) (h.ker_toLevel k) c hL
  exact ⟨e₁.trans e₂⟩

/-- Above the levels that are not acyclic the closed parts are acyclic. -/
theorem isAcyclicOn_closed {k : ℕ} {c : Γ →* ℂˣ}
    (hL : ∀ j, k ≤ j → j < m → (L j).IsAcyclicOn I c) :
    (h.closedModule k).IsAcyclicOn I c := by
  induction hd : m - k generalizing k with
  | zero =>
    intro i
    have h0 : ∀ x : (h.closedModule k).carrier, x = 0 := fun x => Subtype.ext <| by
      rw [h.eq_sum x.1]
      exact Finset.sum_eq_zero fun i hi => mem_above.1 x.2.1 i (by
        have := Finset.mem_range.1 hi
        omega)
    have hloc : ∀ (J : Finset ι) (v : (h.closedModule k).Local J), v = 0 := fun J v => by
      obtain ⟨⟨y, _, l, rfl⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers (indexProd J))
        ((h.closedModule k).toLocal J) v
      simp only [Submonoid.smul_def] at hy
      refine (h.closedModule k).smul_pow_injective J l ?_
      show indexProd J ^ l • v = indexProd J ^ l • 0
      rw [hy, h0 y, map_zero, smul_zero]
    refine subsingleton_of_forall_eq 0 fun a => ?_
    induction a using Submodule.Quotient.induction_on with
    | _ x => exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun J => hloc J _))
  | succ d ih =>
    refine isAcyclicOn_of_equiv (M' := h.closedModule (k + 1)) (fun i => ?_)
      (ih (fun j hj hj' => hL j (by omega) hj') (by omega))
    exact (h.nonempty_closed_step ((hL k le_rfl (by omega)).shift i)).map LinearEquiv.symm

/-- **The homology of the one level that is not acyclic.** -/
theorem nonempty_homology_equiv {k₀ : ℕ}
    (c : Γ →* ℂˣ) (hL : ∀ j < m, j ≠ k₀ → (L j).IsAcyclicOn I c) :
    Nonempty (N.Homology I c ≃ₗ[ℂ] (L k₀).Homology I c) := by
  have htop : Nonempty ((h.closedModule k₀).Homology I c ≃ₗ[ℂ] (L k₀).Homology I c) := by
    refine nonempty_homology_equiv_of_sub_acyclic (A := h.spannedModule (k₀ + 1))
      (h.sub_sq _) (f := h.fromSpanned k₀) (fun _ _ => (one_smul ℂ _).symm)
      (Submodule.inclusion_injective _) (fun _ => rfl) (g := h.toLevel k₀)
      (fun s x => h.map_action k₀ s x.1) (h.toLevel_surjective k₀)
      (fun x => h.map_differential_closed x.2) (h.ker_toLevel k₀) c ?_
    exact isAcyclicOn_of_equiv
      (fun i => (h.nonempty_closed_equiv_spanned (k₀ + 1) _).map LinearEquiv.symm)
      (h.isAcyclicOn_closed fun j hj hj' => hL j hj' (by omega))
  have hdown : ∀ k ≤ k₀, Nonempty
      ((h.closedModule k).Homology I c ≃ₗ[ℂ] (h.closedModule 0).Homology I c) := by
    intro k hk
    induction k with
    | zero => exact ⟨LinearEquiv.refl _ _⟩
    | succ k ih =>
      obtain ⟨e₀⟩ := ih (by omega)
      by_cases hkm : k < m
      · obtain ⟨e₁⟩ := h.nonempty_closed_step (I := I) (hL k hkm (by omega))
        exact ⟨e₁.trans e₀⟩
      · have hzero : ∀ j, k ≤ j → j < m → (L j).IsAcyclicOn I c := fun j h₁ h₂ =>
          absurd (h₁.trans_lt h₂) hkm
        have := (h.isAcyclicOn_closed (k := k + 1) fun j h₁ h₂ => hzero j (by omega) h₂) 0
        have := h.isAcyclicOn_closed hzero 0
        rw [show c * δ ^ (0 : ℤ) = c from MonoidHom.ext fun x => by simp] at *
        exact ⟨(LinearEquiv.ofSubsingleton _ _).trans e₀⟩
  obtain ⟨e₀⟩ := hdown k₀ le_rfl
  obtain ⟨e₁⟩ := htop
  have hall : ∀ x, x ∈ closed e 0 := fun x => mem_closed.2 ⟨fun j hj => absurd hj j.not_lt_zero,
    fun j hj => absurd hj j.not_lt_zero⟩
  have hincl : Nonempty ((h.closedModule 0).Homology I c ≃ₗ[ℂ] N.Homology I c) := by
    refine ⟨homologyEquiv (f := (closed e 0).subtype) (fun _ => rfl) fun j J _ k => ?_⟩
    exact ⟨fun x hx s => congrArg Subtype.val (hx s), Subtype.val_injective.injOn,
      fun x hx => ⟨⟨x, hall x⟩, fun s => Subtype.ext (hx s), rfl⟩⟩
  obtain ⟨e₂⟩ := hincl
  exact ⟨e₂.symm.trans (e₀.symm.trans e₁)⟩

end IsLevels

end WeightedModule

end LocalizedCech

end
