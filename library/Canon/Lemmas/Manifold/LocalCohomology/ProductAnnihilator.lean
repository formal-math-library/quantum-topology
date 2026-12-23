/-
Closed forms on a product of closed manifolds with zero periods on annihilators.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ProductPeriods

/-!
# Periods on annihilators

Let `X` and `Y` be closed oriented manifolds, `s` and `t` open and closed parts of them, `α` and
`β` finite families of closed forms.  A closed form supported in `s × t` whose periods on the
products of closed forms supported in the parts that are orthogonal to `α`, resp. `β`, vanish is,
up to an exact form, a combination of external products with a member of one of the families.

## Main results

* `Manifold.LocalCohomology.exists_decomposition_of_annihilator`: the linear algebra.
* `Manifold.LocalCohomology.exists_pairing_eq_supported`: duality on an open and closed part.
* `Manifold.LocalCohomology.exists_annihilatorSpan_sub_mem_coboundariesOn`: the decomposition.
* `Manifold.LocalCohomology.exists_supported_extDeriv_eq`: a primitive with the same support.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

/-- A linear map has a one-sided inverse on its image. -/
theorem exists_pseudoInverse {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (γ : V →ₗ[ℝ] W) : ∃ S : W →ₗ[ℝ] V, ∀ v, γ (S (γ v)) = γ v := by
  obtain ⟨r, hr⟩ := γ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict γ)
  obtain ⟨S, hS⟩ := LinearMap.exists_extend r
  refine ⟨S, fun v => ?_⟩
  have h1 : S (γ v) = r (γ.rangeRestrict v) := LinearMap.congr_fun hS (γ.rangeRestrict v)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (γ.rangeRestrict v))

/-- A bilinear form which vanishes on the product of the kernels of two maps to finite families of
numbers is a combination of products of a member of either family with a functional. -/
theorem exists_decomposition_of_annihilator {Z W κ ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup W] [Module ℝ W] [Fintype κ] [Fintype ι] (α : Z →ₗ[ℝ] κ → ℝ)
    (β : W →ₗ[ℝ] ι → ℝ) (B : Z →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hB : ∀ θ φ, α θ = 0 → β φ = 0 → B θ φ = 0) :
    ∃ (g : κ → W →ₗ[ℝ] ℝ) (f : ι → Z →ₗ[ℝ] ℝ),
      (∀ θ φ, B θ φ = ∑ k, α θ k * g k φ + ∑ l, f l θ * β φ l) ∧
      (∀ φ, (∀ θ, B θ φ = 0) → ∀ k, g k φ = 0) ∧
      ∀ θ, α θ = 0 → (∀ φ, B θ φ = 0) → ∀ l, f l θ = 0 := by
  classical
  obtain ⟨S, hS⟩ := exists_pseudoInverse α
  obtain ⟨T, hT⟩ := exists_pseudoInverse β
  have hαv : ∀ θ, α (θ - S (α θ)) = 0 := fun θ => by rw [map_sub, hS, sub_self]
  have hβv : ∀ φ, β (φ - T (β φ)) = 0 := fun φ => by rw [map_sub, hT, sub_self]
  refine ⟨fun k => B (S (Pi.single k 1)),
    fun l => (LinearMap.id - S ∘ₗ α).dualMap (B.flip (T (Pi.single l 1))), fun θ φ => ?_,
    fun φ h k => h _, fun θ hθ h l => ?_⟩
  · have h0 := hB _ _ (hαv θ) (hβv φ)
    rw [map_sub (B (θ - S (α θ))), sub_eq_zero] at h0
    have h1 : B θ φ = B (S (α θ)) φ + B (θ - S (α θ)) (T (β φ)) := by
      rw [← h0, map_sub, LinearMap.sub_apply]; ring
    have hα' : B (S (α θ)) φ = ∑ k, α θ k * B (S (Pi.single k 1)) φ := by
      conv_lhs => rw [show α θ = ∑ k, α θ k • (Pi.single k 1 : κ → ℝ) from
        (pi_eq_sum_univ' (α θ))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hβ' : B (θ - S (α θ)) (T (β φ)) =
        ∑ l, B (θ - S (α θ)) (T (Pi.single l 1)) * β φ l := by
      conv_lhs => rw [show β φ = ∑ l, β φ l • (Pi.single l 1 : ι → ℝ) from
        (pi_eq_sum_univ' (β φ))]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h1, hα', hβ']
    rfl
  · show B (θ - S (α θ)) (T (Pi.single l 1)) = 0
    rw [hθ, map_zero, sub_zero]
    exact h _

variable {a : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) X] [IsManifold (𝓡 a) ∞ X]

/-- The closed forms which vanish outside a set. -/
def supportedCocycles (s : Set X) (i : ℕ) :
    Submodule ℝ ((x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ) where
  carrier := {θ | θ ∈ cocyclesOn (I := 𝓡 a) unrestricted univ i ∧ ∀ x ∉ s, θ x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' {θ θ'} h h' := ⟨Submodule.add_mem _ h.1 h'.1, fun x hx => by
    rw [Pi.add_apply, h.2 x hx, h'.2 x hx, add_zero]⟩
  smul_mem' c θ h := ⟨Submodule.smul_mem _ c h.1, fun x hx => by
    rw [Pi.smul_apply, h.2 x hx, smul_zero]⟩

omit [T2Space X] [CompactSpace X] in
open Classical in
/-- An exact form cut off to an open and closed set is exact. -/
theorem piecewise_mem_coboundariesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {A : Set M} (hA : IsClopen A)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ coboundariesOn (I := I) unrestricted univ q) :
    (fun x => if x ∈ A then η x else 0) ∈ coboundariesOn (I := I) unrestricted univ q := by
  cases q with
  | zero => exact fun x hx => by simp [hη x hx]
  | succ l =>
    obtain ⟨τ, hτ, hτd⟩ := hη
    refine ⟨fun x => if x ∈ A then τ x else 0, mem_smoothFormsOn_of_eventuallyEq fun x hx => ?_,
      fun x hx => ?_⟩
    · by_cases hxA : x ∈ A
      · exact ⟨τ, (hτ x hx).1, trivial,
          eventually_of_mem (hA.isOpen.mem_nhds hxA) fun y hy => if_pos hy⟩
      · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, trivial,
          eventually_of_mem (hA.isClosed.isOpen_compl.mem_nhds hxA) fun y hy => if_neg hy⟩
    · by_cases hxA : x ∈ A
      · refine (extDeriv_congr_of_eqOn hA.isOpen (η' := τ) (fun y hy => if_pos hy) hxA).trans ?_
        exact (hτd x hx).trans (if_pos hxA).symm
      · refine (extDeriv_congr_of_eqOn hA.isClosed.isOpen_compl (η' := 0)
          (fun y hy => if_neg hy) hxA).trans ?_
        exact (extDeriv_zero_apply x).trans (if_neg hxA).symm

variable (oX : Orientation (𝓡 a) X)

open Classical in
/-- **Duality on an open and closed part.**  A functional on the closed forms supported in the
part which vanishes on the exact ones is the pairing with a closed form supported there. -/
theorem exists_pairing_eq_supported {s : Set X} (hs : IsClopen s) {p i : ℕ} (hpi : p + i = a)
    (g : supportedCocycles (a := a) s i →ₗ[ℝ] ℝ)
    (hg : ∀ θ : supportedCocycles (a := a) s i,
      θ.1 ∈ coboundariesOn (I := 𝓡 a) unrestricted univ i → g θ = 0) :
    ∃ γ ∈ supportedCocycles (a := a) s p, ∀ θ : supportedCocycles (a := a) s i,
      pairing oX γ θ.1 = g θ := by
  set Z := cocyclesOn (I := 𝓡 a) (M := X) unrestricted univ i
  let cut : Z →ₗ[ℝ] supportedCocycles (a := a) s i :=
    { toFun := fun θ => ⟨fun x => if x ∈ s then θ.1 x else 0,
        piecewise_mem_cocyclesOn hs θ.2, fun x hx => if_neg hx⟩
      map_add' := fun θ θ' => by
        refine Subtype.ext (funext fun x => ?_)
        show (if x ∈ s then θ.1 x + θ'.1 x else 0) =
          (if x ∈ s then θ.1 x else 0) + (if x ∈ s then θ'.1 x else 0)
        split_ifs <;> simp
      map_smul' := fun c θ => by
        refine Subtype.ext (funext fun x => ?_)
        show (if x ∈ s then c • θ.1 x else 0) = c • (if x ∈ s then θ.1 x else 0)
        split_ifs <;> simp }
  obtain ⟨lam, hlam⟩ := LinearMap.exists_extend (g ∘ₗ cut)
  obtain ⟨γ, hγ, hv⟩ := exists_pairing_eq
    (isDualityDetermined_of_isCompact (o := oX) isCompact_univ)
    (hpi.trans finrank_euclideanSpace_fin.symm) lam fun θ hθ => by
    have hθ' : θ ∈ coboundariesOn (I := 𝓡 a) unrestricted univ i ∧ θ ∈ Z := by
      cases i with
      | zero => rw [show θ = 0 from hθ]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      | succ l =>
        obtain ⟨τ, hτ, hτd⟩ := hθ
        refine ⟨⟨τ, hτ.1, fun x _ => hτd x⟩, ?_⟩
        rw [show θ = Manifold.extDeriv (𝓡 a) τ from (funext hτd).symm]
        exact (extDeriv_mem_compactCocyclesIn isStableUnderExtDeriv_unrestricted hτ).2
    refine (LinearMap.congr_fun hlam ⟨θ, hθ'.2⟩).trans ?_
    exact hg _ (piecewise_mem_coboundariesOn hs hθ'.1)
  refine ⟨fun x => if x ∈ s then γ x else 0,
    ⟨piecewise_mem_cocyclesOn hs hγ, fun x hx => if_neg hx⟩, fun θ => ?_⟩
  have h1 : wedgeForms (fun x => if x ∈ s then γ x else 0) θ.1 = wedgeForms γ θ.1 :=
    wedgeForms_congr fun x => by
      by_cases hx : x ∈ s
      · exact Or.inl (if_pos hx)
      · exact Or.inr (θ.2.2 x hx)
  have h2 : cut ⟨θ.1, θ.2.1⟩ = θ := Subtype.ext (funext fun x => by
    show (if x ∈ s then θ.1 x else 0) = θ.1 x
    split_ifs with hx
    · rfl
    · exact (θ.2.2 x hx).symm)
  rw [pairing, h1]
  refine (hv θ.1 θ.2.1).trans ((LinearMap.congr_fun hlam ⟨θ.1, θ.2.1⟩).trans ?_)
  exact congrArg g h2

variable {b : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) Y] [IsManifold (𝓡 b) ∞ Y]
  (oY : Orientation (𝓡 b) Y)

/-- An external product with an exact first factor pairs to zero with a closed form. -/
theorem pairing_externalWedge_coboundary_left {l i j : ℕ} (hdim : l + (i + j) = a + b)
    {δ : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin l]→L[ℝ] ℝ}
    (hδ : δ ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ l)
    {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ coboundariesOn (I := 𝓡 a) unrestricted univ i)
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn (I := 𝓡 b) unrestricted univ j) :
    pairing (oX.prod oY) δ (externalWedge θ φ) = 0 := by
  have hdim' := hdim.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  cases i with
  | zero =>
    rw [show θ = (0 : ℝ) • θ from funext fun x => by
      show θ x = (0 : ℝ) • θ x
      rw [hθ x (mem_univ x), smul_zero], externalWedge_smul_left,
      pairing_smul_right _ hdim', zero_smul]
  | succ i' =>
    obtain ⟨τ, hτ, hτd⟩ := hθ
    have hτs : IsSmoothForm (𝓡 a) τ :=
      isSmoothForm_of_forall_contDiffWithinAt fun x => (hτ x (mem_univ x)).1
    have hφs : IsSmoothForm (𝓡 b) φ :=
      isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
    have hd1 := extDeriv_externalWedge hτs hφs
    rw [show Manifold.extDeriv (𝓡 b) φ = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ from
        funext fun y => by
          show Manifold.extDeriv (𝓡 b) φ y = (0 : ℝ) • Manifold.extDeriv (𝓡 b) φ y
          rw [hφ.2 y (mem_univ y), smul_zero],
      externalWedge_smul_right, zero_smul, smul_zero, add_zero,
      show Manifold.extDeriv (𝓡 a) τ = θ from funext fun x => hτd x (mem_univ x)] at hd1
    have hdim'' : l + (i' + j + 1) = finrank ℝ
        (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) := by
      rw [finrank_prod_euclideanSpace]; omega
    rw [← pairing_castForm_right oX oY (Nat.add_right_comm i' 1 j), ← hd1]
    exact pairing_coboundary_eq_zero (isStokesPair_unrestricted (oX.prod oY)) hdim''
      (U := (univ : Set (X × Y))) isOpen_univ hδ
      ⟨_, ⟨(IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_externalWedge hτs hφs) univ),
        univ, isCompact_univ, subset_rfl, fun z hz => absurd (mem_univ z) hz⟩, fun _ => rfl⟩

variable {κ ι : Type*} {da : κ → ℕ} {db : ι → ℕ}
  (α : ∀ k, (x : X) → TangentSpace (𝓡 a) x [⋀^Fin (da k)]→L[ℝ] ℝ)
  (β : ∀ l, (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin (db l)]→L[ℝ] ℝ)

/-- The external products of degree `r` of a member of one of the families and a closed form
supported in the part of the other factor. -/
def annihilatorSpan (s : Set X) (t : Set Y) (r : ℕ) :
    Submodule ℝ ((z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ) :=
  Submodule.span ℝ ({T | ∃ (k : κ) (q : ℕ) (h : da k + q = r),
      ∃ γ ∈ supportedCocycles (a := b) t q, T = castForm h (externalWedge (α k) γ)} ∪
    {T | ∃ (l : ι) (p : ℕ) (h : p + db l = r),
      ∃ γ ∈ supportedCocycles (a := a) s p, T = castForm h (externalWedge γ (β l))})

variable {s : Set X} {t : Set Y} {α β}

omit [T2Space Y] [CompactSpace Y] in
/-- External products of closed forms supported in the parts are closed and supported in the
product. -/
theorem externalWedge_supported {p q r : ℕ} (h : p + q = r)
    {A : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ} (hA : A ∈ supportedCocycles (a := a) s p)
    {B : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin q]→L[ℝ] ℝ}
    (hB : B ∈ supportedCocycles (a := b) t q) :
    castForm h (externalWedge A B) ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r ∧
      ∀ z ∉ s ×ˢ t, castForm h (externalWedge A B) z = 0 := by
  subst h
  refine ⟨?_, fun z hz => ?_⟩
  · have := externalWedge_mem_cocyclesOn (isOpen_univ (X := X)) hA.1 hB.1
    rwa [univ_prod_univ] at this
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [castForm_apply]
    by_cases h1 : z.1 ∈ s
    · rw [externalWedge_congr_right (φ' := (0 : ℝ) • B) (by
          show B z.2 = (0 : ℝ) • B z.2
          rw [hB.2 z.2 fun h => hz ⟨h1, h⟩, smul_zero]), externalWedge_smul_right, zero_smul]
      rfl
    · rw [externalWedge_congr (θ' := (0 : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ))
        (hA.2 _ h1), externalWedge_zero_left]
      rfl

omit [T2Space Y] [CompactSpace Y] in
/-- The span consists of closed forms supported in the product. -/
theorem annihilatorSpan_spec (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := b) t (db l)) {r : ℕ}
    {T : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hT : T ∈ annihilatorSpan α β s t r) :
    T ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r ∧ ∀ z ∉ s ×ˢ t, T z = 0 := by
  refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
    (fun x y _ _ hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, fun z hz => by
      rw [Pi.add_apply, hx.2 z hz, hy.2 z hz, add_zero]⟩)
    (fun c x _ hx => ⟨Submodule.smul_mem _ c hx.1, fun z hz => by
      rw [Pi.smul_apply, hx.2 z hz, smul_zero]⟩) hT
  rintro _ (⟨k, q, h, γ, hγ, rfl⟩ | ⟨l, p, h, γ, hγ, rfl⟩)
  · exact externalWedge_supported h (hα k) hγ
  · exact externalWedge_supported h hγ (hβ l)

/-- The pairings with the members of a family, as a linear map on supported closed forms. -/
def pairingFamily (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k)) (i : ℕ) :
    supportedCocycles (a := a) s i →ₗ[ℝ] κ → ℝ where
  toFun θ k := pairing oX (α k) θ.1
  map_add' θ θ' := funext fun k => by
    show pairing oX (α k) (θ.1 + θ'.1) = pairing oX (α k) θ.1 + pairing oX (α k) θ'.1
    by_cases hk : da k + i = a
    · exact pairing_add_right _ (hk.trans finrank_euclideanSpace_fin.symm) isOpen_univ
        (hα k).1.1 (mem_compactCocyclesIn_univ θ.2.1).1 (mem_compactCocyclesIn_univ θ'.2.1).1
    · simp [pairing, integral, dif_neg (show ¬ da k + i = _ by simpa using hk)]
  map_smul' c θ := funext fun k => by
    show pairing oX (α k) (c • θ.1) = c • pairing oX (α k) θ.1
    by_cases hk : da k + i = a
    · exact pairing_smul_right _ (hk.trans finrank_euclideanSpace_fin.symm) c _ _
    · simp [pairing, integral, dif_neg (show ¬ da k + i = _ by simpa using hk)]

omit [T2Space X] [T2Space Y] in
/-- An external product of supported closed forms is a test form. -/
theorem externalWedge_mem_compactFormsIn_univ {i j : ℕ}
    {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hθ : θ ∈ supportedCocycles (a := a) s i) (hφ : φ ∈ supportedCocycles (a := b) t j) :
    externalWedge θ φ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ (i + j) :=
  compactFormsIn_mono (subset_univ _) _
    (externalWedge_mem_compactFormsIn (mem_compactCocyclesIn_univ hθ.1).1
      (isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1.1 y (mem_univ y)).1))

open Classical in
/-- The correction on the test forms of one bidegree. -/
theorem exists_bidegree_correction [Fintype κ] [Fintype ι] (hs : IsClopen s)
    (ht : IsClopen t) (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := b) t (db l)) {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r)
    (h0 : ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ supportedCocycles (a := a) s i, (∀ k, pairing oX (α k) θ = 0) →
      ∀ φ ∈ supportedCocycles (a := b) t j, (∀ l, pairing oY (β l) φ = 0) →
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) (i₀ : ℕ) :
    ∃ S ∈ annihilatorSpan α β s t r, ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ supportedCocycles (a := a) s i, ∀ φ ∈ supportedCocycles (a := b) t j,
        pairing (oX.prod oY) S (externalWedge θ φ) =
          if i = i₀ then pairing (oX.prod oY) η (externalWedge θ φ) else 0 := by
  have hU : IsOpen (univ : Set (X × Y)) := isOpen_univ
  have hc : ∀ {i j : ℕ} {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
      {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := a) s i → φ ∈ supportedCocycles (a := b) t j →
      externalWedge θ φ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ (i + j) :=
    fun hθ hφ => externalWedge_mem_compactFormsIn_univ hθ hφ
  by_cases hex₀ : i₀ ≤ a ∧ ∃ j₀, r + (i₀ + j₀) = a + b ∧ j₀ ≤ b
  swap
  · refine ⟨0, Submodule.zero_mem _, fun i j hd θ hθ φ hφ => ?_⟩
    have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
    have hz : pairing (oX.prod oY)
        (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ)
        (externalWedge θ φ) = 0 := by
      rw [← zero_smul ℝ (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ),
        pairing_smul_left _ hd', zero_smul]
    rw [hz]
    split_ifs with hi
    · subst hi
      by_cases hia : i ≤ a
      · have hj : b < j := by
          by_contra h
          exact hex₀ ⟨hia, j, hd, by omega⟩
        rw [show φ = (0 : ℝ) • φ from funext fun y =>
          (eq_zero_of_finrank_lt (by simpa using hj) _).trans
            (eq_zero_of_finrank_lt (by simpa using hj) _).symm, externalWedge_smul_right,
          pairing_smul_right _ hd', zero_smul]
      · rw [show θ = (0 : ℝ) • θ from funext fun x =>
          (eq_zero_of_finrank_lt (by simp; omega) _).trans
            (eq_zero_of_finrank_lt (by simp; omega) _).symm, externalWedge_smul_left,
          pairing_smul_right _ hd', zero_smul]
    · rfl
  obtain ⟨hia, j₀, hd₀, hjb⟩ := hex₀
  set p₀ := a - i₀ with hp₀
  set q₀ := b - j₀ with hq₀
  have hd₀' := hd₀.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  let Za := supportedCocycles (a := a) s i₀
  let Zb := supportedCocycles (a := b) t j₀
  let αv := pairingFamily oX hα i₀
  let βv := pairingFamily oY hβ j₀
  let Bv : Za →ₗ[ℝ] Zb →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun θ φ => pairing (oX.prod oY) η (externalWedge θ.1 φ.1))
    (fun θ θ' φ => by
      show pairing _ η (externalWedge (θ.1 + θ'.1) φ.1) = _
      rw [externalWedge_add_left]
      exact pairing_add_right _ hd₀' hU hη.1 (hc θ.2 φ.2) (hc θ'.2 φ.2))
    (fun c θ φ => by
      show pairing _ η (externalWedge (c • θ.1) φ.1) = _
      rw [externalWedge_smul_left]
      exact pairing_smul_right _ hd₀' c η _)
    (fun θ φ φ' => by
      show pairing _ η (externalWedge θ.1 (φ.1 + φ'.1)) = _
      rw [externalWedge_add_right]
      exact pairing_add_right _ hd₀' hU hη.1 (hc θ.2 φ.2) (hc θ.2 φ'.2))
    (fun c θ φ => by
      show pairing _ η (externalWedge θ.1 (c • φ.1)) = _
      rw [externalWedge_smul_right]
      exact pairing_smul_right _ hd₀' c η _)
  obtain ⟨g, f, hBgf, hg, hf⟩ := exists_decomposition_of_annihilator αv βv Bv
    fun θ φ hθ hφ => h0 i₀ j₀ hd₀ θ.1 θ.2 (congrFun hθ) φ.1 φ.2 (congrFun hφ)
  choose γ hγ hγv using fun k => exists_pairing_eq_supported oY ht
    (show q₀ + j₀ = b by omega) (((-1 : ℝ) ^ (q₀ * i₀)) • g k) fun φ hφ => by
    rw [LinearMap.smul_apply, hg φ (fun θ => ?_) k, smul_zero]
    exact pairing_externalWedge_coboundary oX oY hd₀ (isOpen_univ (X := X))
      (by rw [univ_prod_univ]; exact hη) (mem_compactCocyclesIn_univ θ.2.1) hφ
  choose δ hδ hδv using fun l => exists_pairing_eq_supported oX hs
    (show p₀ + i₀ = a by omega) (((-1 : ℝ) ^ (db l * i₀)) • f l) fun θ hθ => by
    rw [LinearMap.smul_apply, hf θ (funext fun k => ?_) (fun φ => ?_) l, smul_zero]
    · show pairing oX (α k) θ.1 = 0
      by_cases hk : da k + i₀ = a
      · have hk' := hk.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
        cases i₀ with
        | zero =>
          rw [show θ.1 = (0 : ℝ) • θ.1 from funext fun x => by
            show θ.1 x = (0 : ℝ) • θ.1 x
            rw [hθ x (mem_univ x), smul_zero], pairing_smul_right _ hk', zero_smul]
        | succ m =>
          obtain ⟨τ, hτ, hτd⟩ := hθ
          exact pairing_coboundary_eq_zero (isStokesPair_unrestricted oX) hk' isOpen_univ
            (hα k).1 ⟨τ, ⟨hτ, univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩,
              fun x => hτd x (mem_univ x)⟩
      · rw [pairing, integral, dif_neg (by simpa using hk)]
    · exact pairing_externalWedge_coboundary_left oX oY hd₀ hη hθ φ.2.1
  -- the two halves of the correction
  let Tα : κ → (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ := fun k =>
    if h : da k = p₀ then castForm (show da k + q₀ = r by omega) (externalWedge (α k) (γ k))
    else 0
  let Tβ : ι → (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ := fun l =>
    if h : db l = q₀ then castForm (show p₀ + db l = r by omega) (externalWedge (δ l) (β l))
    else 0
  have hTα : ∀ k, Tα k ∈ annihilatorSpan α β s t r := fun k => by
    by_cases h : da k = p₀
    · simp only [Tα, dif_pos h]
      exact Submodule.subset_span (Or.inl ⟨k, q₀, by omega, γ k, hγ k, rfl⟩)
    · simp only [Tα, dif_neg h]
      exact Submodule.zero_mem _
  have hTβ : ∀ l, Tβ l ∈ annihilatorSpan α β s t r := fun l => by
    by_cases h : db l = q₀
    · simp only [Tβ, dif_pos h]
      exact Submodule.subset_span (Or.inr ⟨l, p₀, by omega, δ l, hδ l, rfl⟩)
    · simp only [Tβ, dif_neg h]
      exact Submodule.zero_mem _
  refine ⟨∑ k, Tα k + ∑ l, Tβ l, Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => hTα k)
    (Submodule.sum_mem _ fun l _ => hTβ l), fun i j hd θ hθ φ hφ => ?_⟩
  have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  have hle := fun {T} (hT : T ∈ annihilatorSpan α β s t r) =>
    (annihilatorSpan_spec hα hβ hT).1
  have hpu : ((univ : Set X) ×ˢ (univ : Set Y)) = univ := univ_prod_univ
  have hcθ : externalWedge θ φ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted
      ((univ : Set X) ×ˢ (univ : Set Y)) (i + j) := by
    rw [hpu]; exact hc hθ hφ
  rw [pairing_add_left _ hd' hU (Submodule.sum_mem _ fun k _ => hle (hTα k)).1
      (Submodule.sum_mem _ fun l _ => hle (hTβ l)).1 (hc hθ hφ),
    pairing_finsetSum_left oX oY hd isOpen_univ _ (fun k _ => by rw [hpu]; exact hle (hTα k)) hcθ,
    pairing_finsetSum_left oX oY hd isOpen_univ _ (fun l _ => by rw [hpu]; exact hle (hTβ l)) hcθ]
  have hcast : ∀ {p q : ℕ} (h : p + q = r) (A : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin p]→L[ℝ] ℝ)
      (B : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin q]→L[ℝ] ℝ),
      pairing (oX.prod oY) (castForm h (externalWedge A B)) (externalWedge θ φ) =
        pairing (oX.prod oY) (externalWedge A B) (externalWedge θ φ) := fun h A B => by
    rw [pairing, wedgeForms_castForm_left, integral_castForm]
    rfl
  have hzero : pairing (oX.prod oY)
      (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ)
      (externalWedge θ φ) = 0 := by
    rw [← zero_smul ℝ (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ),
      pairing_smul_left _ hd', zero_smul]
  split_ifs with hi
  · subst hi
    obtain rfl : j = j₀ := by omega
    refine Eq.trans ?_ (hBgf ⟨θ, hθ⟩ ⟨φ, hφ⟩).symm
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
      (Finset.sum_congr rfl fun l _ => ?_)
    · show _ = pairing oX (α k) θ * g k ⟨φ, hφ⟩
      by_cases h : da k = p₀
      · simp only [Tα, dif_pos h]
        rw [hcast, pairing_externalWedge oX oY (by simp; omega) (by simp; omega)
          (WedgeAlgebra.isSmoothForm_wedgeForms
            (isSmoothForm_of_forall_contDiffWithinAt fun x => ((hα k).1.1 x (mem_univ x)).1)
            (isSmoothForm_of_forall_contDiffWithinAt fun x =>
              (hθ.1.1 x (mem_univ x)).1)).continuousInCharts
          (WedgeAlgebra.isSmoothForm_wedgeForms
            (isSmoothForm_of_forall_contDiffWithinAt fun y => ((hγ k).1.1 y (mem_univ y)).1)
            (isSmoothForm_of_forall_contDiffWithinAt fun y =>
              (hφ.1.1 y (mem_univ y)).1)).continuousInCharts,
          show pairing oY (γ k) φ = _ from hγv k ⟨φ, hφ⟩, LinearMap.smul_apply, smul_eq_mul]
        have h1 : ((-1 : ℝ) ^ (q₀ * i)) * (-1) ^ (q₀ * i) = 1 := by rw [← mul_pow]; simp
        linear_combination (pairing oX (α k) θ * g k ⟨φ, hφ⟩) * h1
      · simp only [Tα, dif_neg h]
        rw [hzero, show pairing oX (α k) θ = 0 by
          rw [pairing, integral, dif_neg (by simp; omega)], zero_mul]
    · show _ = f l ⟨θ, hθ⟩ * pairing oY (β l) φ
      by_cases h : db l = q₀
      · simp only [Tβ, dif_pos h]
        rw [hcast, pairing_externalWedge oX oY (by simp; omega) (by simp; omega)
          (WedgeAlgebra.isSmoothForm_wedgeForms
            (isSmoothForm_of_forall_contDiffWithinAt fun x => ((hδ l).1.1 x (mem_univ x)).1)
            (isSmoothForm_of_forall_contDiffWithinAt fun x =>
              (hθ.1.1 x (mem_univ x)).1)).continuousInCharts
          (WedgeAlgebra.isSmoothForm_wedgeForms
            (isSmoothForm_of_forall_contDiffWithinAt fun y => ((hβ l).1.1 y (mem_univ y)).1)
            (isSmoothForm_of_forall_contDiffWithinAt fun y =>
              (hφ.1.1 y (mem_univ y)).1)).continuousInCharts,
          show pairing oX (δ l) θ = _ from hδv l ⟨θ, hθ⟩, LinearMap.smul_apply, smul_eq_mul]
        have h1 : ((-1 : ℝ) ^ (db l * i)) * (-1) ^ (db l * i) = 1 := by rw [← mul_pow]; simp
        linear_combination (f l ⟨θ, hθ⟩ * pairing oY (β l) φ) * h1
      · simp only [Tβ, dif_neg h]
        rw [hzero, show pairing oY (β l) φ = 0 by
          rw [pairing, integral, dif_neg (by simp; omega)], mul_zero]
  · refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun k _ => ?_)
      (Finset.sum_eq_zero fun l _ => ?_)).trans (add_zero 0)
    · by_cases h : da k = p₀
      · simp only [Tα, dif_pos h]
        rw [hcast]
        exact pairing_externalWedge_eq_zero oX oY (by simp; omega) (by simp; omega)
      · simp only [Tα, dif_neg h]
        exact hzero
    · by_cases h : db l = q₀
      · simp only [Tβ, dif_pos h]
        rw [hcast]
        exact pairing_externalWedge_eq_zero oX oY (by simp; omega) (by simp; omega)
      · simp only [Tβ, dif_neg h]
        exact hzero

open Classical in
/-- **Closed forms with zero periods on annihilators.** -/
theorem exists_annihilatorSpan_sub_mem_coboundariesOn [Fintype κ] [Fintype ι] (hs : IsClopen s)
    (ht : IsClopen t) (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := b) t (db l)) {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r)
    (hηst : ∀ z ∉ s ×ˢ t, η z = 0)
    (h0 : ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ supportedCocycles (a := a) s i, (∀ k, pairing oX (α k) θ = 0) →
      ∀ φ ∈ supportedCocycles (a := b) t j, (∀ l, pairing oY (β l) φ = 0) →
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    ∃ S ∈ annihilatorSpan α β s t r,
      η - S ∈ coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r := by
  have hU : IsOpen (univ : Set (X × Y)) := isOpen_univ
  choose S hS hSv using exists_bidegree_correction oX oY hs ht hα hβ hη h0
  set R := ∑ i ∈ Finset.range (a + 1), S i with hR
  have hRm : R ∈ annihilatorSpan α β s t r := Submodule.sum_mem _ fun i _ => hS i
  obtain ⟨hRc, hRst⟩ := annihilatorSpan_spec hα hβ hRm
  refine ⟨R, hRm, ?_⟩
  have h := indicator_mem_coboundariesOn_of_periods_eq_zero oX oY hs ht
    (Submodule.sub_mem _ hη hRc) fun i j hd θ hθ hθs φ hφ hφt => by
    have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
    have hθφ : externalWedge θ φ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ
        (i + j) := externalWedge_mem_compactFormsIn_univ ⟨hθ, hθs⟩ ⟨hφ, hφt⟩
    rw [pairing_sub_left _ hd' hU hη.1 hRc.1 hθφ, hR, pairing_finsetSum_left oX oY hd isOpen_univ _
      (fun k _ => by rw [univ_prod_univ]; exact (annihilatorSpan_spec hα hβ (hS k)).1)
      (by rw [univ_prod_univ]; exact hθφ),
      Finset.sum_congr rfl fun k _ => hSv k i j hd θ ⟨hθ, hθs⟩ φ ⟨hφ, hφt⟩, Finset.sum_ite_eq]
    split_ifs with hi
    · exact sub_self _
    · rw [show θ = (0 : ℝ) • θ from funext fun x =>
        (eq_zero_of_finrank_lt (by simp at hi ⊢; omega) _).trans
          (eq_zero_of_finrank_lt (by simp at hi ⊢; omega) _).symm, externalWedge_smul_left,
        pairing_smul_right _ hd', zero_smul, sub_zero]
  have he : (fun z => if z ∈ s ×ˢ t then (η - R) z else 0) = η - R := funext fun z => by
    by_cases hz : z ∈ s ×ˢ t
    · exact if_pos hz
    · rw [if_neg hz, Pi.sub_apply, hηst z hz, hRst z hz, sub_zero]
  rwa [he] at h

omit [T2Space X] [CompactSpace X] in
open Classical in
/-- An exact form supported in an open and closed set has a primitive supported there. -/
theorem exists_supported_extDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {A : Set M} (hA : IsClopen A)
    {η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ} (h0 : ∀ x ∉ A, η x = 0)
    (hη : η ∈ coboundariesOn (I := I) unrestricted univ (q + 1)) :
    ∃ τ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I τ ∧
      (∀ x ∉ A, τ x = 0) ∧ Manifold.extDeriv I τ = η := by
  obtain ⟨τ, hτ, hτd⟩ := hη
  refine ⟨fun x => if x ∈ A then τ x else 0, isSmoothForm_of_forall_contDiffWithinAt fun x => ?_,
    fun x hx => if_neg hx, funext fun x => ?_⟩
  · refine ((mem_smoothFormsOn_of_eventuallyEq (P := unrestricted) (U := univ) fun x hx => ?_) x
      (mem_univ x)).1
    by_cases hxA : x ∈ A
    · exact ⟨τ, (hτ x hx).1, trivial,
        eventually_of_mem (hA.isOpen.mem_nhds hxA) fun y hy => if_pos hy⟩
    · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, trivial,
        eventually_of_mem (hA.isClosed.isOpen_compl.mem_nhds hxA) fun y hy => if_neg hy⟩
  · by_cases hxA : x ∈ A
    · exact (extDeriv_congr_of_eqOn hA.isOpen (η' := τ) (fun y hy => if_pos hy) hxA).trans
        (hτd x (mem_univ x))
    · exact (extDeriv_congr_of_eqOn hA.isClosed.isOpen_compl (η' := 0)
        (fun y hy => if_neg hy) hxA).trans ((extDeriv_zero_apply x).trans (h0 x hxA).symm)

end Manifold.LocalCohomology
