/-
The twist of an annulus on the first homology of a closed surface.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.Surface.BoundingPairTwist
import Canon.Lemmas.Surface.HomologyByCircleMaps
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Twists on the first homology of a closed surface

A self-map of a closed surface which multiplies every map to the circle by the power of one map
`d`, the exponent being the degree along one curve `γ`, sends a class `c` of degree one to
`c + ⟨d, c⟩ • [γ]`.  Twists of annuli are such maps, and two of them are equal on homology when
the functionals agree up to sign and an isometry of a non-degenerate alternating form carries
the one to the other.

## Main definitions and results

* `StableMappingClass.windingNumber`: the pairing of a map to the circle with a class of degree
  one;
* `StableMappingClass.homologyMap_eq_add_of_cls_comp`: the formula;
* `StableMappingClass.smul_eq_smul_of_isometry`: the algebra.
-/

open AlgebraicTopology Bruschlinsky

noncomputable section

namespace StableMappingClass

variable {X : Type} [TopologicalSpace X]

/-- The winding number of a map to the circle on a homology class of degree one. -/
def windingNumber (u : C(X, Circle)) : (singularChainComplexB ℤ X).homology 1 →+ ℤ :=
  (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toAddMonoidHom.comp
    (HomologicalComplex.homologyMap (singularChainMap ℤ u) 1).hom.toAddMonoidHom

/-- The winding number of a composite. -/
theorem windingNumber_comp (u : C(X, Circle)) (f : C(X, X))
    (c : (singularChainComplexB ℤ X).homology 1) :
    windingNumber (u.comp f) c =
      windingNumber u ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom c) := by
  change Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) _ =
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) _
  rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The winding number on the class of a loop. -/
theorem windingNumber_loopClass (u : C(X, Circle)) (x : X)
    (p : Additive (FundamentalGroup X x)) :
    windingNumber u (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x p) =
      loopPairing x (cls u) (Additive.ofMul (Abelianization.of p.toMul)) := by
  rw [loopPairing_cls]
  refine (congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ))
    (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) u x p)).trans ?_
  exact Hurewicz.circleHomologyOneEquiv_loopClass _ _ _

/-- The winding number on a class is additive in the class of the map to the circle. -/
theorem exists_pairing_eq_windingNumber [PathConnectedSpace X]
    (c : (singularChainComplexB ℤ X).homology 1) :
    ∃ L : H1 X →+ ℤ, ∀ u, L (cls u) = windingNumber u c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x c
  exact ⟨(AddMonoidHom.eval (Additive.ofMul (Abelianization.of p.toMul))).comp (loopPairing x),
    fun u => (windingNumber_loopClass u x p).symm⟩

/-- The winding number on the class of a curve is the degree. -/
theorem windingNumber_cycleClass (u : C(X, Circle)) (γ : C(Circle, X)) :
    windingNumber u (cycleClass ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 (γ.comp Circle.loopSimplex))) =
      degree γ (cls u) := by
  rw [degree_cls, ← Circle.circleHomologyOneEquiv_comp_loopSimplex]
  refine congrArg (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)) ?_
  refine (homologyMap_cycleClass ℤ (singularChainMap ℤ u) 1 _
    (Circle.isCycle_comp_loopSimplex ℤ γ)).trans ?_
  rw [singularChainComplexB.map_ofSimplex, ContinuousMap.comp_assoc]

/-- **A twist on first homology.**  If `f` adds to the class of every map to the circle its
degree along `γ` times the class of `d`, then it adds to every homology class its winding number
under `d` times the class of `γ`. -/
theorem homologyMap_eq_add_of_cls_comp {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    {f : C(X, X)} {d : C(X, Circle)} {γ : C(Circle, X)}
    (h : ∀ u : C(X, Circle), cls (u.comp f) = cls u + degree γ (cls u) • cls d)
    (c : (singularChainComplexB ℤ X).homology 1) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom c =
      c + windingNumber d c • cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 (γ.comp Circle.loopSimplex)) := by
  have := hX.pathConnectedSpace
  refine sub_eq_zero.1 (hX.eq_zero_of_forall_map_eq_zero _ fun u => ?_)
  refine (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective
    (Eq.trans (b := 0) ?_ (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).map_zero.symm)
  change windingNumber u _ = 0
  obtain ⟨L, hL⟩ := exists_pairing_eq_windingNumber c
  rw [map_sub, map_add, map_zsmul, ← windingNumber_comp, ← hL, ← hL d, ← hL u,
    windingNumber_cycleClass, h u, map_add, map_zsmul]
  simp only [smul_eq_mul]
  ring

/-- **Two transvections are equal.**  Let `α ↦ φ • α` preserve an alternating form without
radical in the sense that adding it to the identity gives an isometry, let `σ` be an isometry,
and let `ψ = ± φ`.  If `ψ • β` is the conjugate of `φ • α` by `σ`, then it is `φ • α`. -/
theorem smul_eq_smul_of_isometry {M : Type*} [AddCommGroup M] (Q : M →+ M →+ ℤ)
    (halt : ∀ x, Q x x = 0) (hnd : ∀ y, (∀ x, Q x y = 0) → y = 0) (φ ψ : M →+ ℤ) (α β : M)
    (hiso : ∀ x y, Q (x + φ x • α) (y + φ y • α) = Q x y) (σ : M ≃+ M)
    (hσ : ∀ x y, Q (σ x) (σ y) = Q x y) (hψ : ψ = φ ∨ ψ = -φ)
    (hconj : ∀ x, ψ x • β = φ (σ.symm x) • σ α) (x : M) : ψ x • β = φ x • α := by
  have key : ∀ x y, φ y * Q x α = φ x * Q y α := by
    intro x y
    have h := hiso x y
    have hanti : Q α y = -Q y α := by
      have h2 := halt (α + y)
      simp only [map_add, AddMonoidHom.add_apply, halt α, halt y] at h2
      linarith
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      smul_eq_mul, halt α, hanti] at h
    linarith
  by_cases hφ : φ = 0
  · have : ψ = 0 := by rcases hψ with rfl | rfl <;> simp [hφ]
    simp [this, hφ]
  have htf : ∀ (n : ℤ) (z : M), n • z = 0 → n = 0 ∨ z = 0 := fun n z hz => by
    refine or_iff_not_imp_left.2 fun hn => hnd z fun w => ?_
    have : n * Q w z = 0 := by rw [← smul_eq_mul, ← map_zsmul, hz, map_zero]
    exact (mul_eq_zero.1 this).resolve_left hn
  rw [hconj]
  by_cases hα : α = 0
  · simp [hα]
  have hβ : σ α ≠ 0 := by simpa using hα
  have hker : ∀ z, φ z = 0 → φ (σ.symm z) = 0 := fun z hz => by
    have hz' : ψ z = 0 := by rcases hψ with rfl | rfl <;> simp [hz]
    refine (htf _ (σ α) ?_).resolve_right hβ
    rw [← hconj, hz', zero_smul]
  -- a class on which the functional has least nonzero absolute value
  have hex : ∃ n, ∃ x₀, φ x₀ ≠ 0 ∧ (φ x₀).natAbs = n := by
    by_contra h
    push Not at h
    exact hφ (AddMonoidHom.ext fun x₀ => by_contra fun h0 => h _ x₀ h0 rfl)
  classical
  obtain ⟨x₀, h₀, hmin⟩ := Nat.find_spec hex
  have hle : ∀ z, φ z ≠ 0 → (φ x₀).natAbs ≤ (φ z).natAbs := fun z hz =>
    hmin ▸ Nat.find_min' hex ⟨z, hz, rfl⟩
  have hprop : ∀ z, φ x₀ * φ (σ.symm z) = φ (σ.symm x₀) * φ z := fun z => by
    have h := hker (φ x₀ • z - φ z • x₀) (by simp [mul_comm])
    simp only [map_sub, map_zsmul, smul_eq_mul] at h
    linarith
  have hsq : φ (σ.symm x₀) * φ (σ.symm x₀) = φ x₀ * φ x₀ := by
    have h := hprop (σ x₀)
    rw [σ.symm_apply_apply] at h
    have hne : φ (σ.symm x₀) ≠ 0 ∧ φ (σ x₀) ≠ 0 :=
      mul_ne_zero_iff.1 (h ▸ mul_ne_zero h₀ h₀)
    have h1 := hle _ hne.1
    have h2 := hle _ hne.2
    have h3 := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul] at h3
    have h4 : (φ (σ.symm x₀)).natAbs = (φ x₀).natAbs := by
      have : 0 < (φ x₀).natAbs := Int.natAbs_pos.2 h₀
      nlinarith
    rcases Int.natAbs_eq_natAbs_iff.1 h4 with h5 | h5 <;> simp [h5]
  -- compare by the form
  refine sub_eq_zero.1 (hnd _ fun z => ?_)
  rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
  have hQ : Q z (σ α) = Q (σ.symm z) α := by rw [← hσ (σ.symm z), σ.apply_symm_apply]
  refine mul_left_cancel₀ (mul_ne_zero h₀ (mul_ne_zero h₀ h₀)) ?_
  have e1 : φ x₀ * Q (σ.symm z) α = φ (σ.symm z) * Q x₀ α := key _ _
  have e2 : φ x₀ * Q z α = φ z * Q x₀ α := key _ _
  have e3 := hprop x
  have e4 := hprop z
  calc φ x₀ * (φ x₀ * φ x₀) * (φ (σ.symm x) * Q z (σ α))
      = φ x₀ * φ (σ.symm x) * (φ x₀ * (φ x₀ * Q (σ.symm z) α)) := by rw [hQ]; ring
    _ = φ x₀ * φ (σ.symm x) * (φ x₀ * φ (σ.symm z)) * Q x₀ α := by rw [e1]; ring
    _ = φ (σ.symm x₀) * φ (σ.symm x₀) * (φ x * (φ z * Q x₀ α)) := by rw [e3, e4]; ring
    _ = φ x₀ * (φ x₀ * φ x₀) * (φ x * Q z α) := by rw [hsq, ← e2]; ring

end StableMappingClass
