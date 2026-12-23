import Canon.Models.WeakEquivalence.Defs
import Mathlib.Analysis.Convex.GaugeRescale

open scoped unitInterval Topology

namespace WeakEquivalence

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K K' : Type*} [TopologicalSpace K] [TopologicalSpace K']

/-- The restriction `A' → A` of the inverse of a homeomorphism of pairs `(K, A) ≃ (K', A')`. -/
def pairSymm (e : K ≃ₜ K') {A : Set K} {A' : Set K'} (hA : ∀ x, x ∈ A ↔ e x ∈ A') : C(A', A) :=
  ⟨fun z => ⟨e.symm z, (hA _).2 (by rw [e.apply_symm_apply]; exact z.2)⟩,
    Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _⟩

/-- `Help` passes along a homeomorphism of pairs `e : (K, A) ≃ (K', A')`, from `(K', A')` to
`(K, A)`. -/
theorem Help.of_homeomorph {f : C(X, Y)} {A : Set K} {A' : Set K'} (e : K ≃ₜ K')
    (hA : ∀ x, x ∈ A ↔ e x ∈ A') (h : Help f K' A') : Help f K A := by
  intro a b hab
  obtain ⟨c, hc, ⟨F⟩⟩ := h (a.comp (pairSymm e hA)) (b.comp (e.symm : C(K', K)))
    (fun z => hab (pairSymm e hA z))
  refine ⟨c.comp (e : C(K, K')), fun z => ?_, ⟨?_⟩⟩
  · exact (hc ⟨e z, (hA z).1 z.2⟩).trans (congrArg a (Subtype.ext (e.symm_apply_apply z)))
  · exact
      { toFun := fun p => F (p.1, e p.2)
        continuous_toFun :=
          F.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
        map_zero_left := fun x => F.apply_zero (e x)
        map_one_left := fun x => (F.apply_one (e x)).trans (congrArg b (e.symm_apply_apply x))
        prop' := fun t x hx => F.eq_fst t ((hA x).1 hx) }

/-- `HelpHomotopy` passes along a homeomorphism of pairs `e : (K, A) ≃ (K', A')`, from `(K', A')`
to `(K, A)`. -/
theorem HelpHomotopy.of_homeomorph {f : C(X, Y)} {A : Set K} {A' : Set K'} (e : K ≃ₜ K')
    (hA : ∀ x, x ∈ A ↔ e x ∈ A') (h : HelpHomotopy f K' A') : HelpHomotopy f K A := by
  intro a b g hg0 hg1
  obtain ⟨c, Γ, hc, h0, h1, hΓ⟩ := h (a.comp (pairSymm e hA)) (b.comp (e.symm : C(K', K)))
    (g.comp ((pairSymm e hA).prodMap (ContinuousMap.id I)))
    (fun z => hg0 (pairSymm e hA z)) (fun z => hg1 (pairSymm e hA z))
  have hz : ∀ z : A, pairSymm e hA ⟨e z, (hA z).1 z.2⟩ = z := fun z =>
    Subtype.ext (e.symm_apply_apply z)
  refine ⟨c.comp (e : C(K, K')), Γ.comp ((e : C(K, K')).prodMap (ContinuousMap.id I)),
    fun z => ?_, fun k => h0 (e k), fun k => ?_, fun z t => ?_⟩
  · exact (hc ⟨e z, (hA z).1 z.2⟩).trans (congrArg a (hz z))
  · exact (h1 (e k)).trans (congrArg b (e.symm_apply_apply k))
  · exact (hΓ ⟨e z, (hA z).1 z.2⟩ t).trans (congrArg (fun w => g (w, t)) (hz z))

end Transport

section Convex

variable {n : ℕ}

/-- A closed bounded convex set of `ℝⁿ = Fin n → ℝ` with an interior point is homeomorphic to the
closed unit ball `Ball n` of the Euclidean norm, its frontier going to the sphere. -/
theorem exists_homeomorph_ball {T : Set (Fin n → ℝ)} (hc : Convex ℝ T) (hcl : IsClosed T)
    (hi : (interior T).Nonempty) (hb : Bornology.IsBounded T) :
    ∃ e : T ≃ₜ Ball n, ∀ y : T, (y : Fin n → ℝ) ∈ frontier T ↔ e y ∈ ballSphere n := by
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have himg : L.symm '' T = L ⁻¹' T := L.image_symm_eq_preimage T
  have hconv : Convex ℝ (L ⁻¹' T) := hc.linear_preimage L.toLinearEquiv.toLinearMap
  have hI : L ⁻¹' interior T = interior (L ⁻¹' T) := L.toHomeomorph.preimage_interior T
  have hF : L ⁻¹' frontier T = frontier (L ⁻¹' T) := L.toHomeomorph.preimage_frontier T
  have hint : (interior (L ⁻¹' T)).Nonempty := by
    rw [← hI]
    exact hi.preimage L.surjective
  have hbdd : Bornology.IsBounded (L ⁻¹' T) := by
    rw [← himg]
    exact L.symm.lipschitz.isBounded_image hb
  obtain ⟨h, -, h2, h3⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hbdd
  rw [(hcl.preimage L.continuous).closure_eq] at h2
  refine ⟨(L.symm.toHomeomorph.image T).trans ((Homeomorph.setCongr himg).trans
    ((h.image (L ⁻¹' T)).trans (Homeomorph.setCongr h2))), fun y => ?_⟩
  change _ ↔ ‖h (L.symm y)‖ = 1
  rw [← mem_sphere_zero_iff_norm, ← h3, h.injective.mem_set_image, ← hF, Set.mem_preimage,
    L.apply_symm_apply]

/-- A bounded set of `ℝⁿ` cut out by finitely many inequalities `0 ≤ ℓ j y`, with `ℓ j` continuous
and affine and a point where all `ℓ j` are positive, is homeomorphic to the closed unit ball; the
points where some `ℓ j` vanishes go to the sphere. -/
theorem exists_homeomorph_ball_of_affine {ι : Type*} [Finite ι] (ℓ : ι → (Fin n → ℝ) → ℝ)
    (hcont : ∀ j, Continuous (ℓ j))
    (haff : ∀ j (y z : Fin n → ℝ) (a b : ℝ), a + b = 1 →
      ℓ j (a • y + b • z) = a * ℓ j y + b * ℓ j z)
    (c : Fin n → ℝ) (hpos : ∀ j, 0 < ℓ j c) (hb : Bornology.IsBounded {y | ∀ j, 0 ≤ ℓ j y}) :
    ∃ e : {y | ∀ j, 0 ≤ ℓ j y} ≃ₜ Ball n,
      ∀ y : {y | ∀ j, 0 ≤ ℓ j y}, (∃ j, ℓ j y = 0) ↔ e y ∈ ballSphere n := by
  set T : Set (Fin n → ℝ) := {y | ∀ j, 0 ≤ ℓ j y} with hT
  have hconv : Convex ℝ T := by
    intro y hy z hz a b ha hb' hab j
    rw [haff j y z a b hab]
    exact add_nonneg (mul_nonneg ha (hy j)) (mul_nonneg hb' (hz j))
  have hcl : IsClosed T := by
    rw [hT, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (hcont j)
  have hopen : IsOpen {y | ∀ j, 0 < ℓ j y} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hcont j)
  have hint : interior T = {y | ∀ j, 0 < ℓ j y} := by
    apply Set.Subset.antisymm
    · intro y hy j
      have hg : Continuous fun t : ℝ => (1 + t) • y + (-t) • c := by fun_prop
      have h0 : (fun t : ℝ => (1 + t) • y + (-t) • c) 0 ∈ interior T := by
        simpa using hy
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) • y + (-t) • c ∈ interior T :=
        hg.continuousAt.eventually (isOpen_interior.mem_nhds h0)
      obtain ⟨t, ht, ht0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
      have h1 := interior_subset ht j
      rw [haff j y c (1 + t) (-t) (by ring)] at h1
      have ht0' : 0 < t := ht0
      by_contra hneg
      rw [not_lt] at hneg
      nlinarith [mul_pos ht0' (hpos j), mul_nonneg ht0'.le (neg_nonneg.2 hneg)]
    · exact interior_maximal (fun y hy j => (hy j).le) hopen
  obtain ⟨e, he⟩ := exists_homeomorph_ball hconv hcl (by rw [hint]; exact ⟨c, hpos⟩) hb
  refine ⟨e, fun y => ?_⟩
  rw [← he y, hcl.frontier_eq, hint]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨y.2, fun h => (h j).ne' hj⟩
  · rintro ⟨-, h⟩
    by_contra hne
    exact h fun j => lt_of_le_of_ne (y.2 j) fun h0 => hne ⟨j, h0.symm⟩

/-- A bounded set `{0 ≤ g}` of `ℝⁿ`, with `g` continuous and concave and positive somewhere, is
homeomorphic to the closed unit ball; the zeros of `g` go to the sphere. -/
theorem exists_homeomorph_ball_of_concave (g : (Fin n → ℝ) → ℝ) (hcont : Continuous g)
    (hconc : ∀ (y z : Fin n → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * g y + b * g z ≤ g (a • y + b • z))
    (c : Fin n → ℝ) (hpos : 0 < g c) (hb : Bornology.IsBounded {y | 0 ≤ g y}) :
    ∃ e : {y | 0 ≤ g y} ≃ₜ Ball n, ∀ y : {y | 0 ≤ g y}, g y = 0 ↔ e y ∈ ballSphere n := by
  set T : Set (Fin n → ℝ) := {y | 0 ≤ g y} with hT
  have hconv : Convex ℝ T := by
    intro y hy z hz a b ha hb' hab
    exact (add_nonneg (mul_nonneg ha hy) (mul_nonneg hb' hz)).trans (hconc y z a b ha hb' hab)
  have hcl : IsClosed T := isClosed_le continuous_const hcont
  have hopen : IsOpen {y | 0 < g y} := isOpen_lt continuous_const hcont
  have hint : interior T = {y | 0 < g y} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hg : Continuous fun t : ℝ => (1 + t) • y + (-t) • c := by fun_prop
      have h0 : (fun t : ℝ => (1 + t) • y + (-t) • c) 0 ∈ interior T := by
        simpa using hy
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) • y + (-t) • c ∈ interior T :=
        hg.continuousAt.eventually (isOpen_interior.mem_nhds h0)
      obtain ⟨t, ht, ht0⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
      have ht0' : 0 < t := ht0
      have h1t : 0 < 1 + t := by linarith
      have h1' : (1 + t) • y + (-t) • c ∈ T := interior_subset ht
      have h1 : 0 ≤ g ((1 + t) • y + (-t) • c) := h1'
      have e1 : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ h1t.ne'
      have e2 : (1 + t)⁻¹ * (-t) + (1 + t)⁻¹ * t = 0 := by ring
      have hy' : (1 + t)⁻¹ • ((1 + t) • y + (-t) • c) + ((1 + t)⁻¹ * t) • c = y := by
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, e1, e2, one_smul, zero_smul,
          add_zero]
      have h2 := hconc ((1 + t) • y + (-t) • c) c (1 + t)⁻¹ ((1 + t)⁻¹ * t)
        (inv_nonneg.2 h1t.le) (mul_nonneg (inv_nonneg.2 h1t.le) ht0'.le)
        (by rw [← mul_one_add, e1])
      rw [hy'] at h2
      exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.2 h1t.le) h1)
        (mul_pos (mul_pos (inv_pos.2 h1t) ht0') hpos)) h2
    · exact interior_maximal (fun y (hy : 0 < g y) => (le_of_lt hy : 0 ≤ g y)) hopen
  obtain ⟨e, he⟩ := exists_homeomorph_ball hconv hcl (by rw [hint]; exact ⟨c, hpos⟩) hb
  refine ⟨e, fun y => ?_⟩
  rw [← he y, hcl.frontier_eq, hint]
  exact ⟨fun hy => ⟨y.2, fun h => (ne_of_gt h) hy⟩,
    fun h => le_antisymm (not_lt.1 h.2) y.2⟩

end Convex

/-- The pair (simplex, boundary) is homeomorphic to the pair (closed ball, sphere). -/
theorem exists_simplex_homeomorph_ball (n : ℕ) :
    ∃ e : Simplex n ≃ₜ Ball n, ∀ x, x ∈ simplexBoundary n ↔ e x ∈ ballSphere n := by
  let ℓ : Fin (n + 1) → (Fin n → ℝ) → ℝ := fun j y =>
    (Fin.cons (1 - ∑ i, y i) y : Fin (n + 1) → ℝ) j
  have hℓ0 : ∀ y, ℓ 0 y = 1 - ∑ i, y i := fun _ => rfl
  have hℓs : ∀ (i : Fin n) y, ℓ i.succ y = y i := fun _ _ => rfl
  obtain ⟨e, he⟩ := exists_homeomorph_ball_of_affine ℓ
    (fun j => Fin.cases
      (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i))
      (fun i => continuous_apply i) j)
    (fun j y z a b hab => Fin.cases
      (by simp only [hℓ0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          linear_combination (-1 : ℝ) * hab)
      (fun i => by simp only [hℓs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]) j)
    (fun _ => 1 / (n + 1 : ℝ))
    (fun j => Fin.cases
      (by rw [hℓ0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn : (0 : ℝ) < n + 1 := by positivity
          have : (n : ℝ) * (1 / (n + 1 : ℝ)) = 1 - 1 / (n + 1 : ℝ) := by field_simp; ring
          rw [this]
          have : 0 < 1 / (n + 1 : ℝ) := by positivity
          linarith)
      (fun i => by rw [hℓs]; positivity) j)
    ((Metric.isBounded_Icc (0 : Fin n → ℝ) 1).subset fun y hy =>
      ⟨fun i => hy i.succ, fun i => by
        have h0 : 0 ≤ 1 - ∑ i, y i := hy 0
        have h1 : y i ≤ ∑ i, y i :=
          Finset.single_le_sum (fun k _ => (hy k.succ : 0 ≤ y k)) (Finset.mem_univ i)
        exact (h1.trans (sub_nonneg.1 h0) : y i ≤ 1)⟩)
  have hx0 : ∀ x : Simplex n,
      (x : Fin (n + 1) → ℝ) 0 = 1 - ∑ i : Fin n, (x : Fin (n + 1) → ℝ) i.succ := fun x => by
      have h := x.2.2
      rw [Fin.sum_univ_succ] at h
      exact eq_sub_of_add_eq h
  have hcons : ∀ x : Simplex n, ∀ j, ℓ j (fun i => (x : Fin (n + 1) → ℝ) i.succ) =
      (x : Fin (n + 1) → ℝ) j := fun x j =>
    Fin.cases (by rw [hℓ0, hx0]) (fun i => rfl) j
  let φ : Simplex n ≃ₜ {y : Fin n → ℝ | ∀ j, 0 ≤ ℓ j y} :=
    { toFun := fun x => ⟨fun i => (x : Fin (n + 1) → ℝ) i.succ, fun j => by
        rw [hcons]; exact x.2.1 j⟩
      invFun := fun z => ⟨fun j => ℓ j z.1, z.2, by
        rw [Fin.sum_univ_succ, hℓ0]
        simp only [hℓs]
        ring⟩
      left_inv := fun x => Subtype.ext (funext fun j => hcons x j)
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun j =>
        (Fin.cases (motive := fun j => Continuous (ℓ j))
          (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i))
          (fun i => continuous_apply i) j).comp continuous_subtype_val) _ }
  refine ⟨φ.trans e, fun x => ?_⟩
  change _ ↔ e (φ x) ∈ ballSphere n
  rw [← he (φ x)]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, (hcons x j).trans hj⟩, fun ⟨j, hj⟩ => ⟨j, (hcons x j).symm.trans hj⟩⟩

end WeakEquivalence
