/-
The collapse of a cofibred subset of a contractible space is the suspension of the subset.
-/
import Canon.Lemmas.Topology.Collapse
import Canon.Lemmas.Topology.SuspensionHomotopy
import Mathlib.Topology.Algebra.Algebra

/-!
# Collapsing a cofibred subset of a contractible space

Let `A` be a cofibred subset of a space `X` and let `x₀` be a point of `A`.  If `X` is contracted
to `x₀` by a homotopy fixing `x₀`, then the space `X / A` is homotopy equivalent, as a pointed
space, to the reduced suspension of `(A, x₀)`.  The maps and the homotopies are explicit, and no
condition on the base point is needed.

With a retraction `r = (h, v)` of `X × [0, 1]` onto `X × {0} ∪ A × [0, 1]` and the contraction
`K`, the map `X / A → Σ A` sends the class of `x` to `[h (x, 1), v (x, 1)]`, and the map
`Σ A → X / A` sends `[a, t]` to the class of `K (1 - t, a)`.

## Main results

* `Topology.Cofibred.nonempty_basedHomotopyEquiv_suspension`: the space `X / A` is homotopy
  equivalent to the reduced suspension of `A` when `X` is contractible.
-/

universe u v

open unitInterval Set Topology ContinuousMap

namespace Topology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- The end point `(e₁ τ, e₂ τ)` of a path in the square that runs from `(1, 1)` through `(1, 0)`
to `(0, 0)`: its first coordinate. -/
noncomputable def cornerFst (τ : I) : I :=
  clampI (2 - 2 * (τ : ℝ))

/-- The end point `(e₁ τ, e₂ τ)` of a path in the square that runs from `(1, 1)` through `(1, 0)`
to `(0, 0)`: its second coordinate. -/
noncomputable def cornerSnd (τ : I) : I :=
  clampI (1 - 2 * (τ : ℝ))

/-- The first coordinate of the corner path is continuous. -/
theorem continuous_cornerFst : Continuous cornerFst := by
  unfold cornerFst
  have := continuous_clampI
  fun_prop

/-- The second coordinate of the corner path is continuous. -/
theorem continuous_cornerSnd : Continuous cornerSnd := by
  unfold cornerSnd
  have := continuous_clampI
  fun_prop

/-- The corner path starts at `(1, 1)`: first coordinate. -/
theorem cornerFst_zero : cornerFst 0 = 1 :=
  clampI_of_one_le (by norm_num)

/-- The corner path starts at `(1, 1)`: second coordinate. -/
theorem cornerSnd_zero : cornerSnd 0 = 1 :=
  clampI_of_one_le (by norm_num)

/-- The corner path ends at `(0, 0)`: first coordinate. -/
theorem cornerFst_one : cornerFst 1 = 0 :=
  clampI_of_nonpos (by norm_num)

/-- The corner path ends at `(0, 0)`: second coordinate. -/
theorem cornerSnd_one : cornerSnd 1 = 0 :=
  clampI_of_nonpos (by norm_num)

/-- The corner path runs in the two sides `{1} × [0, 1]` and `[0, 1] × {0}` of the square. -/
theorem cornerFst_eq_one_or_cornerSnd_eq_zero (τ : I) : cornerFst τ = 1 ∨ cornerSnd τ = 0 := by
  rcases le_total (τ : ℝ) (1 / 2) with h | h
  · exact Or.inl (clampI_of_one_le (by linarith))
  · exact Or.inr (clampI_of_nonpos (by linarith))

/-- **Collapsing a cofibred subset of a contractible space.**  Let `A` be a cofibred subset of
`X`, let `q : X → Y` be a collapse of `A`, and let `X` be contracted to the point `x₀` of `A` by
a homotopy `K` fixing `x₀`.  Then `(Y, q x₀)` is homotopy equivalent, as a pointed space, to the
reduced suspension of `(A, x₀)`. -/
theorem Cofibred.nonempty_basedHomotopyEquiv_suspension {A : Set X} (hA : Cofibred A) {q : X → Y}
    (hq : IsCollapse A q) {x₀ : X} (hx₀ : x₀ ∈ A) (K : C(I × X, X)) (hK0 : ∀ x, K (0, x) = x)
    (hK1 : ∀ x, K (1, x) = x₀) (hKb : ∀ t, K (t, x₀) = x₀) :
    Nonempty (BasedHomotopyEquiv (q x₀)
      (PointedTopCat.suspension.obj (PointedTopCat.of A ⟨x₀, hx₀⟩)).pt) := by
  have hqc := hq.continuous
  -- the suspension of `A` and its quotient map
  let P : PointedTopCat.{u} := PointedTopCat.of A ⟨x₀, hx₀⟩
  let mk : C(A × I, (PointedTopCat.suspension.obj P).right) :=
    ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩
  have hmk : ∀ p : A × I, PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p →
      mk p = (PointedTopCat.suspension.obj P).pt := fun p hp =>
    (PointedTopCat.suspension_mk_eq_pt_iff P p).2 hp
  have hmk0 : ∀ a : A, mk (a, 0) = (PointedTopCat.suspension.obj P).pt := fun a =>
    hmk (a, 0) (Or.inr (Or.inl rfl))
  have hmk1 : ∀ a : A, mk (a, 1) = (PointedTopCat.suspension.obj P).pt := fun a =>
    hmk (a, 1) (Or.inr (Or.inr rfl))
  have hmkb : ∀ t : I, mk (⟨x₀, hx₀⟩, t) = (PointedTopCat.suspension.obj P).pt := fun t =>
    hmk (⟨x₀, hx₀⟩, t) (Or.inl rfl)
  have hmkq : IsQuotientMap mk := isQuotientMap_quot_mk
  have hmkeq : ∀ p p' : A × I, mk p = mk p' → p = p' ∨
      (PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p ∧
        PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p') := fun p p' h =>
    (PointedTopCat.suspension_mk_eq_mk_iff P p p').1 h
  -- the retraction and the glued map
  obtain ⟨r, hr, hr0, hrA⟩ := hA.exists_retraction
  obtain ⟨g, hg, hg0, hgA⟩ := exists_glue hA.isClosed
    (ContinuousMap.const X (PointedTopCat.suspension.obj P).pt) mk hmk0
  let G : C(X × I, (PointedTopCat.suspension.obj P).right) :=
    ⟨fun p => g (r p), hg.comp_continuous r.continuous hr⟩
  have hG0 : ∀ x, G (x, 0) = (PointedTopCat.suspension.obj P).pt := fun x => by
    change g (r (x, 0)) = _
    rw [hr0, hg0]
    rfl
  have hGA : ∀ (a : A) (t : I), G ((a : X), t) = mk (a, t) := fun a t => by
    change g (r ((a : X), t)) = _
    rw [hrA a a.2, hgA]
  have hGb : ∀ t : I, G (x₀, t) = (PointedTopCat.suspension.obj P).pt := fun t =>
    (hGA ⟨x₀, hx₀⟩ t).trans (hmkb t)
  -- the map from the collapsed space to the suspension
  obtain ⟨ψ, hψ⟩ := hq.exists_lift (⟨fun x => G (x, 1), by fun_prop⟩ :
      C(X, (PointedTopCat.suspension.obj P).right)) fun a ha a' ha' =>
    ((hGA ⟨a, ha⟩ 1).trans (hmk1 _)).trans ((hGA ⟨a', ha'⟩ 1).trans (hmk1 _)).symm
  replace hψ : ∀ x, ψ (q x) = G (x, 1) := hψ
  -- the map from the suspension to the collapsed space
  have hφc : ∀ p : A × I, PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p →
      q (K (σ p.2, (p.1 : X))) = q x₀ := by
    rintro ⟨a, t⟩ (h | h | h)
    · have h' : a = ⟨x₀, hx₀⟩ := h
      subst h'
      change q (K (σ t, x₀)) = q x₀
      rw [hKb]
    · have h' : t = 0 := h
      subst h'
      change q (K (σ 0, (a : X))) = q x₀
      rw [unitInterval.symm_zero, hK1]
    · have h' : t = 1 := h
      subst h'
      change q (K (σ 1, (a : X))) = q x₀
      rw [unitInterval.symm_one, hK0]
      exact hq.eq_of_mem a.2 hx₀
  obtain ⟨φ, hφ⟩ := exists_lift hmkq
    (⟨fun p : A × I => q (K (σ p.2, (p.1 : X))), by fun_prop⟩ : C(A × I, Y)) fun p p' h => by
      rcases hmkeq p p' h with rfl | ⟨hp, hp'⟩
      · rfl
      · exact (hφc p hp).trans (hφc p' hp').symm
  replace hφ : ∀ (a : A) (t : I), φ (mk (a, t)) = q (K (σ t, (a : X))) := fun a t => hφ (a, t)
  have hφb : φ (PointedTopCat.suspension.obj P).pt = q x₀ := by
    rw [← hmkb 0, hφ]
    exact hφc (⟨x₀, hx₀⟩, 0) (Or.inl rfl)
  -- the composite of the extended map and the map to the collapsed space
  have hφG : ∀ p : X × I, φ (G p) = q (K (σ (r p).2, (r p).1)) := fun p => by
    change φ (g (r p)) = _
    rcases hr p with h | h
    · have e : r p = ((r p).1, 0) := Prod.ext rfl h
      rw [e, hg0]
      change φ (PointedTopCat.suspension.obj P).pt = q (K (σ 0, (r p).1))
      rw [hφb, unitInterval.symm_zero, hK1]
    · have e : r p = (((⟨(r p).1, h⟩ : A) : X), (r p).2) := rfl
      rw [e, hgA, hφ]
  have hψb : ψ (q x₀) = (PointedTopCat.suspension.obj P).pt := by
    rw [hψ, hGb]
  refine ⟨⟨⟨ψ, hψb⟩, ⟨φ, hφb⟩, ?_, ?_⟩⟩
  · -- the composite on the collapsed space: first move along the retraction, then along `K`
    obtain ⟨m, hm⟩ := hq.exists_lift (⟨fun x => q (r (x, 1)).1, by fun_prop⟩ : C(X, Y))
      fun a ha a' ha' => by
        change q (r (a, 1)).1 = q (r (a', 1)).1
        rw [hrA a ha, hrA a' ha']
        exact hq.eq_of_mem ha ha'
    replace hm : ∀ x, m (q x) = q (r (x, 1)).1 := hm
    obtain ⟨F₁, hF₁⟩ := hq.exists_lift_prod
      (⟨fun p : I × X => q (r (p.2, p.1)).1, by fun_prop⟩ : C(I × X, Y))
      fun t a ha a' ha' => by
        change q (r (a, t)).1 = q (r (a', t)).1
        rw [hrA a ha, hrA a' ha']
        exact hq.eq_of_mem ha ha'
    replace hF₁ : ∀ (t : I) (x : X), F₁ (t, q x) = q (r (x, t)).1 := hF₁
    obtain ⟨F₂, hF₂⟩ := hq.exists_lift_prod
      (⟨fun p : I × X => q (K (p.1 * σ (r (p.2, 1)).2, (r (p.2, 1)).1)), by fun_prop⟩ :
        C(I × X, Y))
      fun t a ha a' ha' => by
        change q (K (t * σ (r (a, 1)).2, (r (a, 1)).1)) = q (K (t * σ (r (a', 1)).2, (r (a', 1)).1))
        rw [hrA a ha, hrA a' ha']
        change q (K (t * σ 1, a)) = q (K (t * σ 1, a'))
        rw [unitInterval.symm_one, mul_zero, hK0, hK0]
        exact hq.eq_of_mem ha ha'
    replace hF₂ : ∀ (t : I) (x : X),
        F₂ (t, q x) = q (K (t * σ (r (x, 1)).2, (r (x, 1)).1)) := hF₂
    have h1 : HomotopicOfPairs (ContinuousMap.id Y) m {q x₀} {q x₀} := by
      refine homotopicOfPairs_of_map F₁ (fun y => ?_) (fun y => ?_) fun t y hy => ?_
      · obtain ⟨x, rfl⟩ := hq.1.surjective y
        rw [hF₁, hr0]
        rfl
      · obtain ⟨x, rfl⟩ := hq.1.surjective y
        rw [hF₁, hm]
      · rw [mem_singleton_iff] at hy ⊢
        rw [hy, hF₁, hrA x₀ hx₀]
    have h2 : HomotopicOfPairs m (φ.comp ψ) {q x₀} {q x₀} := by
      refine homotopicOfPairs_of_map F₂ (fun y => ?_) (fun y => ?_) fun t y hy => ?_
      · obtain ⟨x, rfl⟩ := hq.1.surjective y
        rw [hF₂, hm, zero_mul, hK0]
      · obtain ⟨x, rfl⟩ := hq.1.surjective y
        rw [hF₂, one_mul]
        change _ = φ (ψ (q x))
        rw [hψ, hφG]
      · rw [mem_singleton_iff] at hy ⊢
        rw [hy, hF₂, hrA x₀ hx₀, hKb]
    exact (h1.trans h2).symm
  · -- the composite on the suspension: a family of segments in the square of the parameters
    have hc1 := continuous_cornerFst
    have hc2 := continuous_cornerSnd
    let Λ : C((A × I) × I, (PointedTopCat.suspension.obj P).right) :=
      ⟨fun z => G (K (σ z.1.2 * cornerFst z.2, (z.1.1 : X)),
        σ (σ z.1.2 * σ (cornerSnd z.2))), by fun_prop⟩
    have hΛ : ∀ (a : A) (t τ : I), Λ ((a, t), τ) =
        G (K (σ t * cornerFst τ, (a : X)), σ (σ t * σ (cornerSnd τ))) := fun _ _ _ => rfl
    have hΛc : ∀ (p : A × I) (τ : I), PointedTopCat.SuspensionCollapsed (⟨x₀, hx₀⟩ : A) p →
        Λ (p, τ) = (PointedTopCat.suspension.obj P).pt := by
      rintro ⟨a, t⟩ τ (h | h | h)
      · have h' : a = ⟨x₀, hx₀⟩ := h
        subst h'
        rw [hΛ, hKb, hGb]
      · have h' : t = 0 := h
        subst h'
        rw [hΛ, unitInterval.symm_zero, one_mul, one_mul, unitInterval.symm_symm]
        rcases cornerFst_eq_one_or_cornerSnd_eq_zero τ with e | e
        · rw [e, hK1, hGb]
        · rw [e, hG0]
      · have h' : t = 1 := h
        subst h'
        rw [hΛ, unitInterval.symm_one, zero_mul, zero_mul, unitInterval.symm_zero, hK0, hGA,
          hmk1]
    obtain ⟨Θ, hΘ⟩ := exists_lift_prod hmkq Λ fun p p' τ h => by
      rcases hmkeq p p' h with rfl | ⟨hp, hp'⟩
      · rfl
      · exact (hΛc p τ hp).trans (hΛc p' τ hp').symm
    refine homotopicOfPairs_of_map
      (⟨fun z : I × (PointedTopCat.suspension.obj P).right => Θ (z.2, z.1), by fun_prop⟩ :
        C(I × (PointedTopCat.suspension.obj P).right, (PointedTopCat.suspension.obj P).right))
      (fun y => ?_) (fun y => ?_) fun τ y hy => ?_
    · obtain ⟨⟨a, t⟩, rfl⟩ := hmkq.surjective y
      change Θ (mk (a, t), 0) = ψ (φ (mk (a, t)))
      rw [hΘ, hφ, hψ, hΛ, cornerFst_zero, cornerSnd_zero, unitInterval.symm_one, mul_one,
        mul_zero, unitInterval.symm_zero]
    · obtain ⟨⟨a, t⟩, rfl⟩ := hmkq.surjective y
      change Θ (mk (a, t), 1) = mk (a, t)
      rw [hΘ, hΛ, cornerFst_one, cornerSnd_one, unitInterval.symm_zero, mul_one, mul_zero,
        unitInterval.symm_symm, hK0, hGA]
    · rw [mem_singleton_iff] at hy ⊢
      rw [hy]
      change Θ ((PointedTopCat.suspension.obj P).pt, τ) = _
      rw [← hmkb 0, hΘ]
      exact hΛc (⟨x₀, hx₀⟩, 0) τ (Or.inl rfl)

end Topology
