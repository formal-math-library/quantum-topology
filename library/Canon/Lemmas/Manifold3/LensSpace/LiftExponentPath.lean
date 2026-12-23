/-
Lifts of maps with one action on loops have one exponent.
-/
import Canon.Lemmas.Manifold3.LensSpace.HomeomorphLift

/-!
# The exponent of a lift depends only on the action on loops

Let `f` and `f'` be quotient maps of the sphere of `ℂ²` with cyclic fibres, and let two maps
between their targets be covered by maps of the sphere that carry the rotation of the first to
the `k`-th and to the `k₁`-th power of that of the second.  If the two maps act alike on the loops
at one point, up to a path between the two images of the point, then `k ≡ k₁` modulo the order.

## Main results

* `Manifold3.ComplexSphere.modEq_of_loops_homotopic`
-/

open Metric Set Topology

noncomputable section

namespace IsCoveringMap

/-- Paths upstairs from one point over homotopic paths have one end. -/
theorem eq_of_homotopic {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) {e e₁ e₂ : E} {x y : X} {γ₁ γ₂ : Path x y} (P : Path e e₁)
    (Q : Path e e₂) (hP : ∀ t, p (P t) = γ₁ t) (hQ : ∀ t, p (Q t) = γ₂ t)
    (h : γ₁.Homotopic γ₂) : e₁ = e₂ := by
  have h₁ : γ₁ 0 = p e := by rw [← hP 0, P.source]
  have h₂ : γ₂ 0 = p e := by rw [← hQ 0, Q.source]
  have eP := (cov.eq_liftPath_iff' (γ := γ₁.toContinuousMap) h₁ (Γ := P.toContinuousMap)).2
    ⟨funext hP, P.source⟩
  have eQ := (cov.eq_liftPath_iff' (γ := γ₂.toContinuousMap) h₂ (Γ := Q.toContinuousMap)).2
    ⟨funext hQ, Q.source⟩
  have := cov.liftPath_apply_one_eq_of_homotopicRel h e h₁ h₂
  rw [← eP, ← eQ] at this
  exact P.target.symm.trans (this.trans Q.target)

end IsCoveringMap

namespace Manifold3.ComplexSphere

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {f' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X'} {ζ : Circle} {p : ℕ} {q q' : ℤ}

/-- **One action on loops gives one exponent.** -/
theorem modEq_of_loops_homotopic (hf : IsQuotientMap f) (hf' : IsQuotientMap f')
    (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p) (hq' : IsCoprime (p : ℤ) q')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    {h g : C(X, X')}
    {H G : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hHc : Continuous H) (hGc : Continuous G)
    (hH : ∀ x, f' (H x) = h (f x)) (hG : ∀ x, f' (G x) = g (f x)) {k k₁ : ℤ}
    (hHr : ∀ x, H (rot ζ (ζ ^ q) x) = rot (ζ ^ k) (ζ ^ (q' * k)) (H x))
    (hGr : ∀ x, G (rot ζ (ζ ^ q) x) = rot (ζ ^ k₁) (ζ ^ (q' * k₁)) (G x))
    {z : X} (r : Path (h z) (g z))
    (hloop : ∀ c : Path z z,
      ((c.map h.continuous).trans r).Homotopic (r.trans (c.map g.continuous))) :
    k ≡ k₁ [ZMOD p] := by
  have hc' := isCoveringMap_of_cyclic hf' hζ hp hq' hfib'
  have hinv : ∀ (i : ℤ) x, f' (rot (ζ ^ i) (ζ ^ (q' * i)) x) = f' x := fun i x =>
    ((hfib' x _).2 ⟨i, rfl, rfl⟩).symm
  have hT : ∀ x, f (rot ζ (ζ ^ q) x) = f x := fun x =>
    ((hfib x _).2 ⟨1, by simp, by simp⟩).symm
  obtain ⟨x₀, rfl⟩ := hf.surjective z
  -- the lift of the path between the two images
  have hr0 : r.toContinuousMap 0 = f' (H x₀) := r.source.trans (hH x₀).symm
  set R := hc'.liftPath r.toContinuousMap (H x₀) hr0
  have hRr : ∀ t, f' (R t) = r t := congrFun (hc'.liftPath_lifts r.toContinuousMap (H x₀) hr0)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, rot (ζ ^ j) (ζ ^ (q' * j)) (G x₀) = R 1 := by
    have h1 : f' (G x₀) = f' (R 1) := by rw [hG, hRr, r.target]
    obtain ⟨j, hj⟩ := (hfib' _ _).1 h1
    exact ⟨j, rot_eq_iff.2 hj⟩
  set W := rot (ζ ^ j) (ζ ^ (q' * j)) (G x₀)
  obtain ⟨r', hr'⟩ : ∃ r' : Path (H x₀) W,
      ∀ t, f' (r' t) = r t :=
    ⟨⟨R, hc'.liftPath_zero _ _ hr0, hj.symm⟩, hRr⟩
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    haveI := simplyConnectedSpace
    inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (rot ζ (ζ ^ q) x₀)
  let c : Path (f x₀) (f x₀) := (γ.map hf.continuous).cast rfl (hT x₀).symm
  let P : Path (H x₀) (rot (ζ ^ k) (ζ ^ (q' * k)) W) :=
    (γ.map hHc).trans ((r'.map (rot (ζ ^ k) (ζ ^ (q' * k))).continuous).cast (hHr x₀) rfl)
  let Q : Path (H x₀) (rot (ζ ^ k₁) (ζ ^ (q' * k₁)) W) :=
    r'.trans ((γ.map ((rot (ζ ^ j) (ζ ^ (q' * j))).continuous.comp hGc)).cast rfl (by
      show _ = rot (ζ ^ j) (ζ ^ (q' * j)) (G (rot ζ (ζ ^ q) x₀))
      rw [hGr, ← rot_mul, ← rot_mul, mul_comm (ζ ^ j), mul_comm (ζ ^ (q' * j)), rot_mul]))
  have hW := hc'.eq_of_homotopic P Q (γ₁ := (c.map h.continuous).trans r)
    (γ₂ := r.trans (c.map g.continuous)) (fun t => ?_) (fun t => ?_) (hloop c)
  · refine Int.modEq_iff_dvd.2 (dvd_of_rot_zpow_eq hζ hq' (x := rot (ζ ^ k) (ζ ^ (q' * k)) W) ?_)
    conv_rhs => rw [hW]
    rw [← rot_mul, ← zpow_add, ← zpow_add, ← mul_add, sub_add_cancel]
  · simp only [P, Path.trans_apply, c]
    split_ifs <;> simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, hH, hinv]
    exact hr' _
  · simp only [Q, Path.trans_apply, c]
    split_ifs
    · exact hr' _
    · simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, hG, hinv]

end Manifold3.ComplexSphere

end
