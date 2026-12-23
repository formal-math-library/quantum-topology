/-
A cofibred subset whose collapse is contractible has the suspension of the ambient space.
-/
import Canon.Lemmas.Topology.CollapseSuspension

/-!
# Cofibred subsets with a contractible collapse

Let `A` be a cofibred subset of a space `X` and let `x₀` be a point of `A`.  If the space `X / A`
is contracted to the image of `x₀` by a homotopy fixing that point, then the suspension of the
inclusion of `A` is a homotopy equivalence of pointed spaces from the reduced suspension of
`(A, x₀)` to the reduced suspension of `(X, x₀)`.  The inverse map and the homotopies are
explicit, and no condition on the base point is needed.

With a retraction `r = (h, v)` of `X × [0, 1]` onto `X × {0} ∪ A × [0, 1]` and the contraction
`L` of `X / A`, the inverse map sends `[x, t]` to `[h (x, 2 t), v (x, 2 t)]` for `t ≤ 1 / 2`, and
for `t ≥ 1 / 2` to the image of the class of `x` under `L` at the time `2 t - 1`, followed by the
map `X / A → Σ A` that sends the class of `y` to `[h (y, 1), v (y, 1)]`.

## Main results

* `PointedTopCat.exists_suspension_desc`, `PointedTopCat.exists_suspension_desc_map`: maps out
  of a reduced suspension.
* `Topology.exists_halves`: two families of maps, one after the other.
* `Topology.Cofibred.nonempty_basedHomotopyEquiv_suspension_of_collapse`: the suspensions of
  `A` and of `X` are homotopy equivalent when `X / A` is contractible.
-/

universe u v

open unitInterval Set Topology ContinuousMap

namespace PointedTopCat

/-- A function on `Q × [0, 1]` that has the value `w₀` at the points `(x, t)` with `x` the base
point, `t = 0` or `t = 1` has this value on the collapsed set of the reduced suspension. -/
theorem eq_of_suspensionCollapsed {W : Type*} (Q : PointedTopCat.{u}) (w₀ : W)
    (f : Q.right × I → W) (hb : ∀ t, f (Q.pt, t) = w₀) (h0 : ∀ x, f (x, 0) = w₀)
    (h1 : ∀ x, f (x, 1) = w₀) (p : Q.right × I) (hp : SuspensionCollapsed Q.pt p) : f p = w₀ := by
  obtain ⟨x, t⟩ := p
  rcases hp with h | h | h
  · have h' : x = Q.pt := h
    rw [h']
    exact hb t
  · have h' : t = 0 := h
    rw [h']
    exact h0 x
  · have h' : t = 1 := h
    rw [h']
    exact h1 x

/-- A map on `Q × [0, 1]` that has the value `w₀` at the points `(x, t)` with `x` the base
point, `t = 0` or `t = 1` descends to the reduced suspension of the pointed space `Q`. -/
theorem exists_suspension_desc_map {W : Type*} [TopologicalSpace W] (Q : PointedTopCat.{u})
    (w₀ : W) (f : C(Q.right × I, W)) (hb : ∀ t, f (Q.pt, t) = w₀) (h0 : ∀ x, f (x, 0) = w₀)
    (h1 : ∀ x, f (x, 1) = w₀) :
    ∃ φ : C((suspension.obj Q).right, W), ∀ p, φ (Quot.mk _ p) = f p :=
  Topology.exists_lift (isQuotientMap_quot_mk (r := fun p q : Q.right × I =>
    SuspensionCollapsed Q.pt p ∧ SuspensionCollapsed Q.pt q)) f fun p p' h => by
      rcases (suspension_mk_eq_mk_iff Q p p').1 h with rfl | ⟨hp, hp'⟩
      · rfl
      · exact (eq_of_suspensionCollapsed Q w₀ f hb h0 h1 p hp).trans
          (eq_of_suspensionCollapsed Q w₀ f hb h0 h1 p' hp').symm

/-- A family of maps on `Q × [0, 1]` that have the value `w₀` at the points `(x, t)` with `x`
the base point, `t = 0` or `t = 1`, continuous in a parameter from a locally compact space,
descends to the reduced suspension of the pointed space `Q`. -/
theorem exists_suspension_desc {T W : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace W] (Q : PointedTopCat.{u}) (w₀ : W) (Λ : C(T × (Q.right × I), W))
    (hb : ∀ τ t, Λ (τ, (Q.pt, t)) = w₀) (h0 : ∀ τ x, Λ (τ, (x, 0)) = w₀)
    (h1 : ∀ τ x, Λ (τ, (x, 1)) = w₀) :
    ∃ Θ : C(T × (suspension.obj Q).right, W), ∀ τ p, Θ (τ, Quot.mk _ p) = Λ (τ, p) := by
  obtain ⟨g, hg⟩ := Topology.exists_lift_prod (isQuotientMap_quot_mk (r := fun p q : Q.right × I =>
    SuspensionCollapsed Q.pt p ∧ SuspensionCollapsed Q.pt q))
    (⟨fun z : (Q.right × I) × T => Λ (z.2, z.1), by fun_prop⟩ : C((Q.right × I) × T, W))
    fun p p' τ h => by
      rcases (suspension_mk_eq_mk_iff Q p p').1 h with rfl | ⟨hp, hp'⟩
      · rfl
      · exact (eq_of_suspensionCollapsed Q w₀ (fun p => Λ (τ, p)) (hb τ) (h0 τ) (h1 τ) p hp).trans
          (eq_of_suspensionCollapsed Q w₀ (fun p => Λ (τ, p)) (hb τ) (h0 τ) (h1 τ) p' hp').symm
  exact ⟨⟨fun z => g (z.2, z.1), by fun_prop⟩, fun τ p => hg p τ⟩

end PointedTopCat

namespace Topology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The first half of the unit interval, stretched to the unit interval: `t ↦ 2 t`, cut off. -/
noncomputable def firstHalf (t : I) : I :=
  clampI (2 * (t : ℝ))

/-- The second half of the unit interval, stretched to the unit interval: `t ↦ 2 t - 1`, cut
off. -/
noncomputable def secondHalf (t : I) : I :=
  clampI (2 * (t : ℝ) - 1)

/-- The stretched first half is continuous. -/
theorem continuous_firstHalf : Continuous firstHalf := by
  unfold firstHalf
  have := continuous_clampI
  fun_prop

/-- The stretched second half is continuous. -/
theorem continuous_secondHalf : Continuous secondHalf := by
  unfold secondHalf
  have := continuous_clampI
  fun_prop

/-- The stretched first half is `1` on the second half. -/
theorem firstHalf_of_half_le {t : I} (h : 1 / 2 ≤ (t : ℝ)) : firstHalf t = 1 :=
  clampI_of_one_le (by linarith)

/-- The stretched second half is `0` on the first half. -/
theorem secondHalf_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) : secondHalf t = 0 :=
  clampI_of_nonpos (by linarith)

/-- The stretched first half starts at `0`. -/
theorem firstHalf_zero : firstHalf 0 = 0 :=
  clampI_of_nonpos (by norm_num)

/-- The stretched second half starts at `0`. -/
theorem secondHalf_zero : secondHalf 0 = 0 :=
  clampI_of_nonpos (by norm_num)

/-- The stretched second half ends at `1`. -/
theorem secondHalf_one : secondHalf 1 = 1 :=
  clampI_of_one_le (by norm_num)

/-- **Two families of maps, one after the other.**  Two maps `f₁` and `f₂` on `T × [0, 1]` such
that `f₁` ends where `f₂` starts are the two halves of a map on `T × [0, 1]`: it is `f₁` at the
time `2 t` for `t ≤ 1 / 2` and `f₂` at the time `2 t - 1` for `t ≥ 1 / 2`. -/
theorem exists_halves {T W : Type*} [TopologicalSpace T] [TopologicalSpace W]
    (f₁ f₂ : C(T × I, W)) (h : ∀ τ, f₁ (τ, 1) = f₂ (τ, 0)) :
    ∃ f : C(T × I, W), (∀ (τ : T) (t : I), (t : ℝ) ≤ 1 / 2 → f (τ, t) = f₁ (τ, firstHalf t)) ∧
      ∀ (τ : T) (t : I), 1 / 2 ≤ (t : ℝ) → f (τ, t) = f₂ (τ, secondHalf t) := by
  classical
  have hc1 := continuous_firstHalf
  have hc2 := continuous_secondHalf
  have hmid : ∀ (τ : T) (t : I), (t : ℝ) = 1 / 2 →
      f₁ (τ, firstHalf t) = f₂ (τ, secondHalf t) := fun τ t ht => by
    rw [firstHalf_of_half_le ht.ge, secondHalf_of_le_half ht.le]
    exact h τ
  refine ⟨⟨fun z => if (z.2 : ℝ) ≤ 1 / 2 then f₁ (z.1, firstHalf z.2)
    else f₂ (z.1, secondHalf z.2), Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
      continuous_const fun z hz => hmid z.1 z.2 hz⟩, fun τ t ht => if_pos ht, fun τ t ht => ?_⟩
  rcases ht.lt_or_eq with hlt | heq
  · exact if_neg (not_le.2 hlt)
  · exact (if_pos heq.symm.le).trans (hmid τ t heq.symm)

/-- **A cofibred subset with a contractible collapse.**  Let `A` be a cofibred subset of `X`,
let `q : X → Y` be a collapse of `A`, and let `Y` be contracted to the image of the point `x₀` of
`A` by a homotopy `L` fixing that image.  Then the reduced suspensions of `(A, x₀)` and of
`(X, x₀)` are homotopy equivalent as pointed spaces. -/
theorem Cofibred.nonempty_basedHomotopyEquiv_suspension_of_collapse {A : Set X}
    (hA : Cofibred A) {q : X → Y} (hq : IsCollapse A q) {x₀ : X} (hx₀ : x₀ ∈ A)
    (L : C(I × Y, Y)) (hL0 : ∀ y, L (0, y) = y) (hL1 : ∀ y, L (1, y) = q x₀)
    (hLb : ∀ t, L (t, q x₀) = q x₀) :
    Nonempty (BasedHomotopyEquiv
      (PointedTopCat.suspension.obj (PointedTopCat.of A ⟨x₀, hx₀⟩)).pt
      (PointedTopCat.suspension.obj (PointedTopCat.of X x₀)).pt) := by
  have hqc := hq.continuous
  have hc1 := continuous_cornerFst
  have hc2 := continuous_cornerSnd
  have hcl := continuous_clampI
  -- the two suspensions and their quotient maps
  let P : PointedTopCat.{u} := PointedTopCat.of A ⟨x₀, hx₀⟩
  let Q : PointedTopCat.{u} := PointedTopCat.of X x₀
  let mkA : C(A × I, (PointedTopCat.suspension.obj P).right) :=
    ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩
  let mkX : C(X × I, (PointedTopCat.suspension.obj Q).right) :=
    ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩
  have hmkA : ∀ p : A × I, PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p →
      mkA p = (PointedTopCat.suspension.obj P).pt := fun p hp =>
    (PointedTopCat.suspension_mk_eq_pt_iff P p).2 hp
  have hmkA0 : ∀ a : A, mkA (a, 0) = (PointedTopCat.suspension.obj P).pt := fun a =>
    hmkA (a, 0) (Or.inr (Or.inl rfl))
  have hmkA1 : ∀ a : A, mkA (a, 1) = (PointedTopCat.suspension.obj P).pt := fun a =>
    hmkA (a, 1) (Or.inr (Or.inr rfl))
  have hmkAb : ∀ t : I, mkA (⟨x₀, hx₀⟩, t) = (PointedTopCat.suspension.obj P).pt := fun t =>
    hmkA (⟨x₀, hx₀⟩, t) (Or.inl rfl)
  have hmkAs : Function.Surjective mkA := Quot.mk_surjective
  have hmkX : ∀ p : X × I, PointedTopCat.SuspensionCollapsed x₀ p →
      mkX p = (PointedTopCat.suspension.obj Q).pt := fun p hp =>
    (PointedTopCat.suspension_mk_eq_pt_iff Q p).2 hp
  have hmkX0 : ∀ x : X, mkX (x, 0) = (PointedTopCat.suspension.obj Q).pt := fun x =>
    hmkX (x, 0) (Or.inr (Or.inl rfl))
  have hmkX1 : ∀ x : X, mkX (x, 1) = (PointedTopCat.suspension.obj Q).pt := fun x =>
    hmkX (x, 1) (Or.inr (Or.inr rfl))
  have hmkXb : ∀ t : I, mkX (x₀, t) = (PointedTopCat.suspension.obj Q).pt := fun t =>
    hmkX (x₀, t) (Or.inl rfl)
  have hmkXs : Function.Surjective mkX := Quot.mk_surjective
  -- the suspension of the inclusion
  obtain ⟨j, hj⟩ := PointedTopCat.exists_suspension_desc_map P (PointedTopCat.suspension.obj Q).pt
    (⟨fun p : A × I => mkX ((p.1 : X), p.2), by fun_prop⟩ :
      C(A × I, (PointedTopCat.suspension.obj Q).right))
    (fun t => hmkXb t) (fun a => hmkX0 _) (fun a => hmkX1 _)
  replace hj : ∀ (a : A) (t : I), j (mkA (a, t)) = mkX ((a : X), t) := fun a t => hj (a, t)
  have hjb : j (PointedTopCat.suspension.obj P).pt = (PointedTopCat.suspension.obj Q).pt := by
    rw [← hmkAb 0, hj]
    exact hmkXb 0
  -- the retraction and the extended map to the suspension of `A`
  obtain ⟨r, hr, hr0, hrA⟩ := hA.exists_retraction
  obtain ⟨g, hg, hg0, hgA⟩ := exists_glue hA.isClosed
    (ContinuousMap.const X (PointedTopCat.suspension.obj P).pt) mkA hmkA0
  let G : C(X × I, (PointedTopCat.suspension.obj P).right) :=
    ⟨fun p => g (r p), hg.comp_continuous r.continuous hr⟩
  have hG0 : ∀ x, G (x, 0) = (PointedTopCat.suspension.obj P).pt := fun x => by
    change g (r (x, 0)) = _
    rw [hr0, hg0]
    rfl
  have hGA : ∀ (a : A) (t : I), G ((a : X), t) = mkA (a, t) := fun a t => by
    change g (r ((a : X), t)) = _
    rw [hrA a a.2, hgA]
  have hGb : ∀ t : I, G (x₀, t) = (PointedTopCat.suspension.obj P).pt := fun t =>
    (hGA ⟨x₀, hx₀⟩ t).trans (hmkAb t)
  have hjG : ∀ p : X × I, j (G p) = mkX (r p) := fun p => by
    change j (g (r p)) = _
    rcases hr p with h | h
    · have e : r p = ((r p).1, 0) := Prod.ext rfl h
      rw [e, hg0]
      change j (PointedTopCat.suspension.obj P).pt = _
      rw [hjb, hmkX0]
    · have e : r p = (((⟨(r p).1, h⟩ : A) : X), (r p).2) := rfl
      rw [e, hgA, hj]
  -- the map from the collapsed space to the suspension of `A`
  obtain ⟨ψ, hψ⟩ := hq.exists_lift (⟨fun x => G (x, 1), by fun_prop⟩ :
      C(X, (PointedTopCat.suspension.obj P).right)) fun a ha a' ha' =>
    ((hGA ⟨a, ha⟩ 1).trans (hmkA1 _)).trans ((hGA ⟨a', ha'⟩ 1).trans (hmkA1 _)).symm
  replace hψ : ∀ x, ψ (q x) = G (x, 1) := hψ
  have hψb : ψ (q x₀) = (PointedTopCat.suspension.obj P).pt := by
    rw [hψ, hGb]
  -- the inverse map: the extended map, and then the contraction
  obtain ⟨κ', hκ1, hκ2⟩ := exists_halves G
    (⟨fun p : X × I => ψ (L (p.2, q p.1)), by fun_prop⟩ :
      C(X × I, (PointedTopCat.suspension.obj P).right)) fun x => by
    change G (x, 1) = ψ (L (0, q x))
    rw [hL0, hψ]
  replace hκ2 : ∀ (x : X) (t : I), 1 / 2 ≤ (t : ℝ) → κ' (x, t) = ψ (L (secondHalf t, q x)) :=
    hκ2
  have h0le : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
  have hle1 : 1 / 2 ≤ ((1 : I) : ℝ) := by norm_num
  obtain ⟨κ, hκ⟩ := PointedTopCat.exists_suspension_desc_map Q
    (PointedTopCat.suspension.obj P).pt κ'
    (fun t => by
      change κ' (x₀, t) = _
      rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · rw [hκ1 x₀ t ht, hGb]
      · rw [hκ2 x₀ t ht, hLb, hψb])
    (fun (x : X) => by
      change κ' (x, 0) = _
      rw [hκ1 x 0 h0le, firstHalf_zero, hG0])
    (fun (x : X) => by
      change κ' (x, 1) = _
      rw [hκ2 x 1 hle1, secondHalf_one, hL1, hψb])
  replace hκ : ∀ (x : X) (t : I), κ (mkX (x, t)) = κ' (x, t) := fun x t => hκ (x, t)
  have hκb : κ (PointedTopCat.suspension.obj Q).pt = (PointedTopCat.suspension.obj P).pt := by
    rw [← hmkXb 0, hκ, hκ1 x₀ 0 h0le, hGb]
  refine ⟨⟨⟨j, hjb⟩, ⟨κ, hκb⟩, ?_, ?_⟩⟩
  · -- on the suspension of `A` the composite stretches the first half of the interval
    have key : ∀ (a : A) (t : I), κ (j (mkA (a, t))) = mkA (a, firstHalf t) := fun a t => by
      rw [hj, hκ]
      rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · rw [hκ1 _ t ht, hGA]
      · rw [hκ2 _ t ht, hq.eq_of_mem a.2 hx₀, hLb, hψb, firstHalf_of_half_le ht, hmkA1]
    obtain ⟨Θ, hΘ⟩ := PointedTopCat.exists_suspension_desc P (PointedTopCat.suspension.obj P).pt
      (⟨fun z : I × (A × I) => mkA (z.2.1, clampI ((2 - (z.1 : ℝ)) * (z.2.2 : ℝ))), by
        fun_prop⟩ : C(I × (A × I), (PointedTopCat.suspension.obj P).right))
      (fun τ t => hmkAb _)
      (fun τ (a : A) => by
        change mkA (a, clampI ((2 - (τ : ℝ)) * ((0 : I) : ℝ))) = _
        rw [clampI_of_nonpos (by simp)]
        exact hmkA0 a)
      (fun τ (a : A) => by
        change mkA (a, clampI ((2 - (τ : ℝ)) * ((1 : I) : ℝ))) = _
        rw [clampI_of_one_le (by
          have := τ.2.2
          simp only [Icc.coe_one, mul_one]
          linarith)]
        exact hmkA1 a)
    replace hΘ : ∀ (τ : I) (a : A) (t : I),
        Θ (τ, mkA (a, t)) = mkA (a, clampI ((2 - (τ : ℝ)) * (t : ℝ))) := fun τ a t =>
      hΘ τ (a, t)
    refine homotopicOfPairs_of_map Θ (fun y => ?_) (fun y => ?_) fun τ y hy => ?_
    · obtain ⟨⟨a, t⟩, rfl⟩ := hmkAs y
      change _ = κ (j (mkA (a, t)))
      rw [hΘ, key]
      congr 2
      simp [firstHalf]
    · obtain ⟨⟨a, t⟩, rfl⟩ := hmkAs y
      change _ = mkA (a, t)
      rw [hΘ]
      congr 2
      have e : (2 - ((1 : I) : ℝ)) * (t : ℝ) = t := by
        simp only [Icc.coe_one]
        ring
      rw [e, clampI_coe]
    · rw [mem_singleton_iff] at hy ⊢
      rw [hy, ← hmkAb 0, hΘ]
      exact (hmkAb _).trans (hmkAb 0).symm
  · -- on the suspension of `X`: three homotopies
    -- the map `N` from the collapsed space, moved to the base point
    obtain ⟨N, hN⟩ := hq.exists_lift_prod
      (⟨fun p : I × X => mkX ((r (p.2, 1)).1, σ (σ p.1 * σ (r (p.2, 1)).2)), by fun_prop⟩ :
        C(I × X, (PointedTopCat.suspension.obj Q).right))
      fun s a ha a' ha' => by
        change mkX ((r (a, 1)).1, σ (σ s * σ (r (a, 1)).2)) =
          mkX ((r (a', 1)).1, σ (σ s * σ (r (a', 1)).2))
        rw [hrA a ha, hrA a' ha']
        change mkX (a, σ (σ s * σ 1)) = mkX (a', σ (σ s * σ 1))
        rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero, hmkX1, hmkX1]
    replace hN : ∀ (s : I) (x : X),
        N (s, q x) = mkX ((r (x, 1)).1, σ (σ s * σ (r (x, 1)).2)) := hN
    have hN0 : ∀ y : Y, N (0, y) = j (ψ y) := fun y => by
      obtain ⟨x, rfl⟩ := hq.1.surjective y
      rw [hN, hψ, hjG, unitInterval.symm_zero, one_mul, unitInterval.symm_symm]
    have hN1 : ∀ y : Y, N (1, y) = (PointedTopCat.suspension.obj Q).pt := fun y => by
      obtain ⟨x, rfl⟩ := hq.1.surjective y
      rw [hN, unitInterval.symm_one, zero_mul, unitInterval.symm_zero, hmkX1]
    have hNb : ∀ s : I, N (s, q x₀) = (PointedTopCat.suspension.obj Q).pt := fun s => by
      rw [hN, hrA x₀ hx₀, hmkXb]
    -- the first homotopy: the contraction is replaced by the motion of `N`
    obtain ⟨W', hW1, hW2⟩ := exists_halves
      (⟨fun z : (I × X) × I => mkX (r (z.1.2, z.2)), by fun_prop⟩ :
        C((I × X) × I, (PointedTopCat.suspension.obj Q).right))
      (⟨fun z : (I × X) × I => N (z.2 * σ (cornerSnd z.1.1),
        L (z.2 * cornerFst z.1.1, q z.1.2)), by fun_prop⟩ :
        C((I × X) × I, (PointedTopCat.suspension.obj Q).right)) (by
      rintro ⟨τ, x⟩
      change mkX (r (x, 1)) = N (0 * σ (cornerSnd τ), L (0 * cornerFst τ, q x))
      rw [zero_mul, zero_mul, hL0, hN0, hψ, hjG])
    replace hW1 : ∀ (τ : I) (x : X) (t : I), (t : ℝ) ≤ 1 / 2 →
        W' ((τ, x), t) = mkX (r (x, firstHalf t)) := fun τ x t ht => hW1 (τ, x) t ht
    replace hW2 : ∀ (τ : I) (x : X) (t : I), 1 / 2 ≤ (t : ℝ) → W' ((τ, x), t) =
        N (secondHalf t * σ (cornerSnd τ), L (secondHalf t * cornerFst τ, q x)) :=
      fun τ x t ht => hW2 (τ, x) t ht
    obtain ⟨W, hW⟩ := PointedTopCat.exists_suspension_desc Q (PointedTopCat.suspension.obj Q).pt
      (⟨fun z : I × (X × I) => W' ((z.1, z.2.1), z.2.2), by fun_prop⟩ :
        C(I × (X × I), (PointedTopCat.suspension.obj Q).right))
      (fun τ t => by
        change W' ((τ, x₀), t) = _
        rcases le_total (t : ℝ) (1 / 2) with ht | ht
        · rw [hW1 τ x₀ t ht, hrA x₀ hx₀, hmkXb]
        · rw [hW2 τ x₀ t ht, hLb, hNb])
      (fun τ (x : X) => by
        change W' ((τ, x), 0) = _
        rw [hW1 τ x 0 h0le, firstHalf_zero, hr0, hmkX0])
      (fun τ (x : X) => by
        change W' ((τ, x), 1) = _
        rw [hW2 τ x 1 hle1, secondHalf_one, one_mul, one_mul]
        rcases cornerFst_eq_one_or_cornerSnd_eq_zero τ with e | e
        · rw [e, hL1, hNb]
        · rw [e, unitInterval.symm_zero, hN1])
    replace hW : ∀ (τ : I) (x : X) (t : I), W (τ, mkX (x, t)) = W' ((τ, x), t) :=
      fun τ x t => hW τ (x, t)
    -- the second homotopy: the retraction is undone
    have hf1 := continuous_firstHalf
    have hf2 := continuous_secondHalf
    obtain ⟨J, hJ⟩ := PointedTopCat.exists_suspension_desc Q (PointedTopCat.suspension.obj Q).pt
      (⟨fun z : I × (X × I) => mkX ((r (z.2.1, firstHalf z.2.2 * σ z.1)).1,
        σ (σ (secondHalf z.2.2) * σ (r (z.2.1, firstHalf z.2.2 * σ z.1)).2)), by fun_prop⟩ :
          C(I × (X × I), (PointedTopCat.suspension.obj Q).right))
      (fun τ t => by
        change mkX ((r (x₀, firstHalf t * σ τ)).1,
          σ (σ (secondHalf t) * σ (r (x₀, firstHalf t * σ τ)).2)) = _
        rw [hrA x₀ hx₀, hmkXb])
      (fun τ (x : X) => by
        change mkX ((r (x, firstHalf 0 * σ τ)).1,
          σ (σ (secondHalf 0) * σ (r (x, firstHalf 0 * σ τ)).2)) = _
        rw [firstHalf_zero, secondHalf_zero, zero_mul]
        change mkX ((r (x, 0)).1, σ (σ 0 * σ (r (x, 0)).2)) = _
        rw [hr0, unitInterval.symm_zero, one_mul, unitInterval.symm_one, hmkX0])
      (fun τ (x : X) => by
        change mkX ((r (x, firstHalf 1 * σ τ)).1,
          σ (σ (secondHalf 1) * σ (r (x, firstHalf 1 * σ τ)).2)) = _
        rw [secondHalf_one, unitInterval.symm_one, zero_mul, unitInterval.symm_zero, hmkX1])
    replace hJ : ∀ (τ : I) (x : X) (t : I), J (τ, mkX (x, t)) =
        mkX ((r (x, firstHalf t * σ τ)).1,
          σ (σ (secondHalf t) * σ (r (x, firstHalf t * σ τ)).2)) := fun τ x t => hJ τ (x, t)
    -- the third homotopy: the second half of the interval is stretched back
    obtain ⟨S, hS⟩ := PointedTopCat.exists_suspension_desc Q (PointedTopCat.suspension.obj Q).pt
      (⟨fun z : I × (X × I) => mkX (z.2.1,
        clampI ((2 - (z.1 : ℝ)) * (z.2.2 : ℝ) - (1 - (z.1 : ℝ)))), by fun_prop⟩ :
        C(I × (X × I), (PointedTopCat.suspension.obj Q).right))
      (fun τ t => hmkXb _)
      (fun τ (x : X) => by
        change mkX (x, clampI ((2 - (τ : ℝ)) * ((0 : I) : ℝ) - (1 - (τ : ℝ)))) = _
        rw [clampI_of_nonpos (by
          have := τ.2.2
          simp only [Icc.coe_zero, mul_zero]
          linarith)]
        exact hmkX0 x)
      (fun τ (x : X) => by
        change mkX (x, clampI ((2 - (τ : ℝ)) * ((1 : I) : ℝ) - (1 - (τ : ℝ)))) = _
        rw [clampI_of_one_le (by
          simp only [Icc.coe_one, mul_one]
          linarith)]
        exact hmkX1 x)
    replace hS : ∀ (τ : I) (x : X) (t : I), S (τ, mkX (x, t)) =
        mkX (x, clampI ((2 - (τ : ℝ)) * (t : ℝ) - (1 - (τ : ℝ)))) := fun τ x t => hS τ (x, t)
    have h1 : HomotopicOfPairs (j.comp κ)
        (⟨fun y => W (1, y), by fun_prop⟩ : C((PointedTopCat.suspension.obj Q).right,
          (PointedTopCat.suspension.obj Q).right))
        {(PointedTopCat.suspension.obj Q).pt} {(PointedTopCat.suspension.obj Q).pt} := by
      refine homotopicOfPairs_of_map W (fun y => ?_) (fun y => rfl) fun τ y hy => ?_
      · obtain ⟨⟨x, t⟩, rfl⟩ := hmkXs y
        change _ = j (κ (mkX (x, t)))
        rw [hW, hκ]
        rcases le_total (t : ℝ) (1 / 2) with ht | ht
        · rw [hW1 0 x t ht, hκ1 x t ht, hjG]
        · rw [hW2 0 x t ht, hκ2 x t ht, cornerFst_zero, cornerSnd_zero, unitInterval.symm_one,
            mul_zero, mul_one, hN0]
      · rw [mem_singleton_iff] at hy ⊢
        rw [hy, ← hmkXb 0, hW, hW1 τ x₀ 0 h0le, hrA x₀ hx₀]
        exact (hmkXb _).trans (hmkXb 0).symm
    have h2 : HomotopicOfPairs
        (⟨fun y => W (1, y), by fun_prop⟩ : C((PointedTopCat.suspension.obj Q).right,
          (PointedTopCat.suspension.obj Q).right))
        (⟨fun y => J (1, y), by fun_prop⟩ : C((PointedTopCat.suspension.obj Q).right,
          (PointedTopCat.suspension.obj Q).right))
        {(PointedTopCat.suspension.obj Q).pt} {(PointedTopCat.suspension.obj Q).pt} := by
      refine homotopicOfPairs_of_map J (fun y => ?_) (fun y => rfl) fun τ y hy => ?_
      · obtain ⟨⟨x, t⟩, rfl⟩ := hmkXs y
        change _ = W (1, mkX (x, t))
        rw [hJ, hW, unitInterval.symm_zero, mul_one]
        rcases le_total (t : ℝ) (1 / 2) with ht | ht
        · rw [hW1 1 x t ht, secondHalf_of_le_half ht, unitInterval.symm_zero, one_mul,
            unitInterval.symm_symm]
        · rw [hW2 1 x t ht, firstHalf_of_half_le ht, cornerFst_one, cornerSnd_one,
            unitInterval.symm_zero, mul_one, mul_zero, hL0, hN]
      · rw [mem_singleton_iff] at hy ⊢
        rw [hy, ← hmkXb 0, hJ, hrA x₀ hx₀]
        exact (hmkXb _).trans (hmkXb 0).symm
    have h3 : HomotopicOfPairs
        (⟨fun y => J (1, y), by fun_prop⟩ : C((PointedTopCat.suspension.obj Q).right,
          (PointedTopCat.suspension.obj Q).right))
        (ContinuousMap.id (PointedTopCat.suspension.obj Q).right)
        {(PointedTopCat.suspension.obj Q).pt} {(PointedTopCat.suspension.obj Q).pt} := by
      refine homotopicOfPairs_of_map S (fun y => ?_) (fun y => ?_) fun τ y hy => ?_
      · obtain ⟨⟨x, t⟩, rfl⟩ := hmkXs y
        change _ = J (1, mkX (x, t))
        rw [hS, hJ, unitInterval.symm_one, mul_zero, hr0, unitInterval.symm_zero, mul_one,
          unitInterval.symm_symm]
        congr 2
        simp [secondHalf]
      · obtain ⟨⟨x, t⟩, rfl⟩ := hmkXs y
        change _ = mkX (x, t)
        rw [hS]
        congr 2
        have e : (2 - ((1 : I) : ℝ)) * (t : ℝ) - (1 - ((1 : I) : ℝ)) = t := by
          simp only [Icc.coe_one]
          ring
        rw [e, clampI_coe]
      · rw [mem_singleton_iff] at hy ⊢
        rw [hy, ← hmkXb 0, hS]
        exact (hmkXb _).trans (hmkXb 0).symm
    exact (h1.trans h2).trans h3

end Topology
