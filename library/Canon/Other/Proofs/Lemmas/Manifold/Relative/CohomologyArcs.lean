import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy

/-!
# Relative classes on loops made of two arcs

Two classes restrict alike to two pieces, one of which is glued to the seam in the one space as it
is and in the other after a map of the seam. On a loop made of an arc in each piece, crossing the
seam at two points that the map fixes, they differ by the values on the variations of paths from
the relative set to the two points.

## Main results

* `Canon.RelativeCohomologyOne.toHomologyHom_mk_loopHomologyClass`
* `Canon.RelativeCohomologyOne.toHomologyHom_eq_add_of_arcs`
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon.RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}

/-- A cocycle changes sign when a path is run backwards. -/
lemma apply_pathSimplex_symm (g : relativeCocycles X A s) {x y : X} (γ : Path x y) :
    g.1 (Hurewicz.pathSimplex γ.symm) = -g.1 (Hurewicz.pathSimplex γ) := by
  have h0 : g.1 (Hurewicz.pathSimplex (Path.refl x)) = 0 := by
    have h := apply_pathSimplex_trans g (Path.refl x) (Path.refl x)
    rwa [Path.refl_trans_refl, left_eq_add] at h
  have h := apply_pathSimplex_trans g γ γ.symm
  rw [← apply_pathSimplex_homotopic g ⟨Path.Homotopy.reflTransSymm γ⟩, h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The value of a cocycle on a closed curve is its value on the path that runs once along it. -/
theorem toHomologyHom_mk_loopHomologyClass (g : relativeCocycles X A s) (γ : C(Circle, X)) :
    toHomologyHom (mk g) (loopHomologyClass γ) =
      g.1 (Hurewicz.pathSimplex (circlePath.map γ.continuous)) :=
  (toHomologyHom_cycleClass _ _).trans (evalChain_toChain _ _)

variable {X' P Q R : Type} [TopologicalSpace X'] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace R] {s' : Set X'} {sP : Set P} {sQ : Set Q} {sR : Set R}

/-- The two classes agree on the loop up to the values of the restriction to the seam on the
variations `τ δ · δ⁻¹` of paths `δ` from the relative set to the crossing points. -/
theorem toHomologyHom_eq_add_of_arcs {a : C(P, X)} {a' : C(P, X')} {b : C(Q, X)}
    {b' : C(Q, X')} {i : C(R, P)} {i' : C(R, Q)} {τ : C(R, R)} (ha : MapsTo a sP s)
    (ha' : MapsTo a' sP s') (hb : MapsTo b sQ s) (hb' : MapsTo b' sQ s') (hi : MapsTo i sR sP)
    (hi' : MapsTo i' sR sQ) (hτ : MapsTo τ sR sR) (hseam : ∀ y, a (i y) = b (i' y))
    (hseam' : ∀ y, a' (i (τ y)) = b' (i' y)) (c : RelativeCohomologyOne X A s)
    (c' : RelativeCohomologyOne X' A s') (hP : map a' ha' c' = map a ha c)
    (hQ : map b' hb' c' = map b hb c) (γ : C(Circle, X)) (γ' : C(Circle, X')) {x₀ x₁ b₀ b₁ : R}
    (h₀ : b₀ ∈ sR) (h₁ : b₁ ∈ sR) (α : Path (i' x₀) (i' x₁)) (β : Path (i x₁) (i x₀))
    (hα : ∀ u : unitInterval, b (α u) = γ (Circle.exp (π * u)))
    (hα' : ∀ u : unitInterval, b' (α u) = γ' (Circle.exp (π * u)))
    (hβ : ∀ u : unitInterval, a (β u) = γ (Circle.exp (π * (1 + u))))
    (hβ' : ∀ u : unitInterval, a' (β u) = γ' (Circle.exp (π * (1 + u))))
    (δ₀ : Path b₀ x₀) (δ₁ : Path b₁ x₁) (k₀ : τ x₀ = x₀) (k₁ : τ x₁ = x₁) :
    toHomologyHom c' (loopHomologyClass γ') = toHomologyHom c (loopHomologyClass γ) +
      (pathValue (((δ₁.map τ.continuous).cast rfl k₁.symm).trans δ₁.symm) (hτ h₁) h₁
          (map i hi (map a ha c)) -
        pathValue (((δ₀.map τ.continuous).cast rfl k₀.symm).trans δ₀.symm) (hτ h₀) h₀
          (map i hi (map a ha c))) := by
  obtain ⟨g, rfl⟩ := mk_surjective c
  obtain ⟨g', rfl⟩ := mk_surjective c'
  set τδ₀ : Path (τ b₀) x₀ := (δ₀.map τ.continuous).cast rfl k₀.symm
  set τδ₁ : Path (τ b₁) x₁ := (δ₁.map τ.continuous).cast rfl k₁.symm
  have hsplit : ∀ {Y : Type} [TopologicalSpace Y] {sY : Set Y} (h : relativeCocycles Y A sY)
      (σ : C(Circle, Y)) {p q : Y} (u : Path p q) (d : Path q p),
      (∀ v : unitInterval, u v = σ (Circle.exp (π * v))) →
      (∀ v : unitInterval, d v = σ (Circle.exp (π * (1 + v)))) →
      toHomologyHom (mk h) (loopHomologyClass σ) =
        h.1 (Hurewicz.pathSimplex u) + h.1 (Hurewicz.pathSimplex d) := by
    intro Y _ sY h σ p q u d hu hd
    rw [toHomologyHom_mk_loopHomologyClass, ← apply_pathSimplex_trans]
    refine congrArg h.1 (ContinuousMap.ext fun w ↦ ?_)
    show σ (Circle.exp _) = u.trans d _
    generalize stdSimplexHomeomorphUnitInterval w = v
    rw [Path.trans_apply]
    split_ifs with hv
    · rw [hu]; exact congrArg (σ ∘ Circle.exp) (by push_cast; ring)
    · rw [hd]; exact congrArg (σ ∘ Circle.exp) (by push_cast; ring)
  have hQv := congrArg (pathValue (((δ₀.map i'.continuous).trans α).trans (δ₁.map i'.continuous).symm)
    (hi' h₀) (hi' h₁)) hQ
  have hPv := congrArg (pathValue (((τδ₁.map i.continuous).trans β).trans (τδ₀.map i.continuous).symm)
    (hi (hτ h₁)) (hi (hτ h₀))) hP
  simp only [pathValue_map, pathValue_mk, Path.map_trans, ← Path.map_symm, apply_pathSimplex_trans,
    apply_pathSimplex_symm] at hQv hPv ⊢
  rw [hsplit g' γ' (α.map b'.continuous) ((β.map a'.continuous).cast
      ((hseam' x₁).symm.trans (congrArg (fun y ↦ a' (i y)) k₁))
      ((hseam' x₀).symm.trans (congrArg (fun y ↦ a' (i y)) k₀))) hα' hβ',
    hsplit g γ (α.map b.continuous) ((β.map a.continuous).cast (hseam x₁).symm (hseam x₀).symm)
      hα hβ]
  have hcast : ∀ {Y : Type} [TopologicalSpace Y] {p q p' q' : Y} (u : Path p q) (hp : p' = p)
      (hq : q' = q), Hurewicz.pathSimplex (u.cast hp hq) = Hurewicz.pathSimplex u :=
    fun _ _ _ ↦ ContinuousMap.ext fun _ ↦ rfl
  have e' : ∀ {b₂ x : R} (δ : Path b₂ x) (h : τ x = x),
      g'.1 (Hurewicz.pathSimplex ((((δ.map τ.continuous).cast rfl h.symm).map i.continuous).map
        a'.continuous)) = g'.1 (Hurewicz.pathSimplex ((δ.map i'.continuous).map b'.continuous)) :=
    fun δ h ↦ congrArg g'.1 (ContinuousMap.ext fun w ↦ hseam' _)
  have e : ∀ {b₂ x : R} (δ : Path b₂ x),
      g.1 (Hurewicz.pathSimplex ((δ.map i.continuous).map a.continuous)) =
        g.1 (Hurewicz.pathSimplex ((δ.map i'.continuous).map b.continuous)) :=
    fun δ ↦ congrArg g.1 (ContinuousMap.ext fun w ↦ hseam _)
  rw [e' δ₀ k₀, e' δ₁ k₁] at hPv
  rw [hcast, hcast, e δ₀, e δ₁]
  linear_combination (norm := abel) hQv + hPv

end Canon.RelativeCohomologyOne

end
