/-
The half-turn manifold and the Hantzsche–Wendt manifold by their holonomy groups.
-/
import Canon.Lemmas.Links2.HalfTurnManifold.MappingTorus
import Canon.Lemmas.Links2.HalfTurnManifold.Projection
import Canon.Lemmas.Manifold3.FlatManifold.Coordinates
import Canon.Lemmas.Manifold3.FlatManifold.Signs

/-!
# Flat three-manifolds and their holonomy groups

A closed orientable flat manifold is the space of orbits of a discrete cocompact group of
orientation preserving isometries of Euclidean space that acts freely; its holonomy group consists
of the rotation parts of the isometries.  In dimension three the holonomy groups `ℤ/2` and
`ℤ/2 × ℤ/2` determine the manifold: it is the mapping torus of `-id` on the 2-torus and the
Hantzsche–Wendt manifold.

## Main definition

* `Manifold3.IsFlatWithHolonomy H X`: the space `X` is a closed orientable flat three-manifold with
  holonomy group `H`.

## Main results

* `Manifold3.isHalfTurnManifold_iff_isFlatWithHolonomy`: the half-turn manifold.
* `Manifold3.isHantzscheWendt_iff_isFlatWithHolonomy`: the Hantzsche–Wendt manifold.
-/

open FurtherTheory Topology

namespace Manifold3

/-- The topological space `X` is a closed orientable **flat three-manifold with holonomy group**
`H`: the space of orbits of a discrete and cocompact group `Γ` of isometries of three-space that
acts freely and preserves the orientation, the rotation parts of the isometries in `Γ` forming a
group isomorphic to `H`. -/
def IsFlatWithHolonomy (H : Type*) [Group H] (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ Γ : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)),
    (∀ R : ℝ, {f | f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite) ∧ (∃ R : ℝ, ∀ x, ∃ f ∈ Γ, dist x (f 0) ≤ R) ∧
    (∀ f ∈ Γ, ∀ x, f x = x → f = 1) ∧
    (∀ f : Γ, 0 < LinearMap.det
      ((rotationPart Γ f).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) ∧
    Nonempty ((rotationPart Γ).range ≃* H) ∧
    ∃ p : EuclideanSpace ℝ (Fin 3) → X, IsQuotientMap p ∧ ∀ x y, p x = p y ↔ ∃ f ∈ Γ, f x = y

namespace FlatManifold

/-- A group of half-integral screw motions. -/
theorem isFlatWithHolonomy_of_signs {H : Type*} [Group H] [Finite H] (s : H →* (Fin 3 → ℤˣ))
    (hs : Function.Injective s) (hs1 : ∀ a, ∏ j, s a j = 1) (τ : H → Fin 3 → ℤ) (hτ1 : τ 1 = 0)
    (hτ : ∀ a b j, 2 ∣ τ a j + s a j * τ b j - τ (a * b) j)
    (hfree : ∀ a ≠ 1, ∃ j, s a j = 1 ∧ ¬2 ∣ τ a j) {X : Type*} [TopologicalSpace X]
    {p : (Fin 3 → ℝ) → X} (hp : IsQuotientMap p) (hp' : ∀ x y, p x = p y ↔
      ∃ a, ∃ n : Fin 3 → ℤ, ∀ j, y j = ((s a j : ℤ) : ℝ) * x j + (τ a j / 2 + n j)) :
    IsFlatWithHolonomy H X := by
  let t : H → Fin 3 → ℝ := fun a j => τ a j / 2
  have ht1 : t 1 = 0 := funext fun j => by simp [t, hτ1]
  have ht : ∀ a b j, ∃ m : ℤ, t a j + ((s a j : ℤ) : ℝ) * t b j = t (a * b) j + m :=
    fun a b j => by
      obtain ⟨m, hm⟩ := hτ a b j
      refine ⟨m, ?_⟩
      have h : (τ a j + (s a j : ℤ) * τ b j - τ (a * b) j : ℝ) = 2 * m := by exact_mod_cast hm
      simp only [t]
      linear_combination h / 2
  refine ⟨motionGroup s ht1 ht, finite_motionGroup s ht1 ht, exists_near_motionGroup s ht1 ht,
    eq_one_of_apply_eq s ht1 ht fun a ha => ?_, det_rotationPart_pos s ht1 ht hs1,
    nonempty_range_rotationPart_mulEquiv s ht1 ht hs, fun x => p x.ofLp,
    hp.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isQuotientMap, fun x y => ?_⟩
  · obtain ⟨j, hj, hj'⟩ := hfree a ha
    refine ⟨j, hj, fun m hm => hj' ⟨m, ?_⟩⟩
    have h : (τ a j : ℝ) = 2 * m := by
      rw [← hm]
      simp only [t]
      ring
    exact_mod_cast h
  · refine (hp' _ _).trans ⟨fun ⟨a, n, h⟩ => ⟨_, ⟨(a, n), rfl⟩, PiLp.ext fun j => ?_⟩, ?_⟩
    · rw [motion_apply, h]
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q.1, q.2, fun j => motion_apply s t q x j⟩

/-- Quotients of homeomorphic spaces by corresponding relations are homeomorphic. -/
private theorem nonempty_homeomorph_of_isQuotientMap {A B X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] {p : A → X} {q : B → Y}
    (hp : IsQuotientMap p) (hq : IsQuotientMap q) (T : A ≃ₜ B)
    (h : ∀ x y, p x = p y ↔ q (T x) = q (T y)) : Nonempty (X ≃ₜ Y) := by
  have hq' : IsQuotientMap (q ∘ T) := hq.comp T.isQuotientMap
  have hk : Setoid.ker p = Setoid.ker (q ∘ T) := Setoid.ext fun x y => h x y
  have e : Quotient (Setoid.ker p) ≃ₜ X := IsQuotientMap.homeomorph (f := ⟨p, hp.continuous⟩) hp
  rw [hk] at e
  exact ⟨e.symm.trans (IsQuotientMap.homeomorph (f := ⟨q ∘ T, hq'.continuous⟩) hq')⟩

/-- The fibres of the projection of `ℝ³` onto the half-turn manifold. -/
theorem proj_toLp_eq_iff_halfTurnRel (x y : Fin 3 → ℝ) :
    Published2.HalfTurnManifold.proj (WithLp.toLp 2 x) =
      Published2.HalfTurnManifold.proj (WithLp.toLp 2 y) ↔ halfTurnRel x y := by
  have h (a : Fin 3 → ℝ) : Manifold.FlatTorus.proj (WithLp.toLp 2 a) =
      Manifold.FlatTorus.proj (WithLp.toLp 2 y) ↔
        ∃ n : Fin 3 → ℤ, y = ![a 0 + n 0, a 1 + n 1, a 2 + n 2] := by
    refine Manifold.FlatTorus.proj_eq_proj_iff.trans
      (Classical.skolem.trans (exists_congr fun n => ?_))
    simp [funext_iff, Fin.forall_fin_succ, sub_eq_iff_eq_add']
  exact Published2.HalfTurnManifold.mk_eq_mk_iff.trans ((or_congr (h x) ((Eq.congr_left
    (Published2.HalfTurnManifold.involution_proj _)).trans (h _))).trans exists_or.symm)

/-- The projection of `ℝ³` onto the half-turn manifold is a quotient map. -/
theorem isQuotientMap_proj_toLp :
    IsQuotientMap fun x : Fin 3 → ℝ => Published2.HalfTurnManifold.proj (WithLp.toLp 2 x) :=
  ((Published2.HalfTurnManifold.isLocalDiffeomorph_proj 1).isOpenMap.isQuotientMap
    (Published2.HalfTurnManifold.isLocalDiffeomorph_proj 1).contMDiff.continuous
      Published2.HalfTurnManifold.proj_surjective).comp
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.isQuotientMap

end FlatManifold

open FlatManifold

variable {X : Type*} [TopologicalSpace X]

/-- **The half-turn manifold by its holonomy group.**  The mapping torus of the map `-id` of the
2-torus is the closed orientable flat three-manifold with holonomy group `ℤ/2`. -/
theorem isHalfTurnManifold_iff_isFlatWithHolonomy :
    IsHalfTurnManifold X ↔ IsFlatWithHolonomy (Multiplicative (ZMod 2)) X := by
  obtain ⟨e₀⟩ := Published2.HalfTurnManifold.isHalfTurnManifold_space
  constructor
  · rintro ⟨e⟩
    let φ := (e.trans e₀.symm).symm
    refine isFlatWithHolonomy_of_signs (MonoidHom.mk'
      (fun a => if a = 1 then 1 else (![1, -1, -1] : Fin 3 → ℤˣ)) (by decide)) (by decide)
      (by decide) (fun a => if a = 1 then 0 else (![1, 0, 0] : Fin 3 → ℤ)) rfl (by decide)
      (by decide) (φ.isQuotientMap.comp isQuotientMap_proj_toLp) fun x y => ?_
    refine φ.injective.eq_iff.trans ((proj_toLp_eq_iff_halfTurnRel x y).trans ⟨?_, ?_⟩)
    · rintro ⟨n, rfl | rfl⟩
      · exact ⟨1, n, fun j => by fin_cases j <;> simp⟩
      · exact ⟨Multiplicative.ofAdd 1, n, fun j => by fin_cases j <;> simp [add_assoc]⟩
    · rintro ⟨a, n, h⟩
      obtain rfl | rfl : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
        clear h
        revert a
        decide
      · exact ⟨n, .inl (funext fun j => by rw [h]; fin_cases j <;> simp)⟩
      · exact ⟨n, .inr (funext fun j => by rw [h]; fin_cases j <;> simp [add_assoc])⟩
  · rintro ⟨Γ, hdisc, hcc, hfree, hdet, hH, p, hp, hp'⟩
    obtain ⟨T, hT⟩ := exists_homeomorph_halfTurnRel hdisc hcc hfree hdet hH
    obtain ⟨φ⟩ := nonempty_homeomorph_of_isQuotientMap hp isQuotientMap_proj_toLp T fun x y =>
      (hp' x y).trans ((hT x y).trans (proj_toLp_eq_iff_halfTurnRel _ _).symm)
    exact ⟨φ.trans e₀⟩

/-- **The Hantzsche–Wendt manifold by its holonomy group.**  It is the closed orientable flat
three-manifold with holonomy group `ℤ/2 × ℤ/2`. -/
theorem isHantzscheWendt_iff_isFlatWithHolonomy :
    IsHantzscheWendt X ↔ IsFlatWithHolonomy (Multiplicative (ZMod 2 × ZMod 2)) X := by
  constructor
  · rintro ⟨f, hf, hf'⟩
    refine isFlatWithHolonomy_of_signs (MonoidHom.mk'
      (fun a => if a = 1 then 1 else if a = Multiplicative.ofAdd (1, 0) then ![1, -1, -1] else
        if a = Multiplicative.ofAdd (0, 1) then ![-1, 1, -1] else (![-1, -1, 1] : Fin 3 → ℤˣ))
      (by decide)) (by decide) (by decide)
      (fun a => if a = 1 then 0 else if a = Multiplicative.ofAdd (1, 0) then ![1, 1, 0] else
        if a = Multiplicative.ofAdd (0, 1) then ![0, 1, 1] else (![1, 0, 1] : Fin 3 → ℤ)) rfl
      (by decide) (by decide) hf fun x y => (hf' x y).trans ⟨?_, ?_⟩
    · rintro ⟨n, rfl | rfl | rfl | rfl⟩
      · exact ⟨1, n, fun j => by fin_cases j <;> simp⟩
      · exact ⟨Multiplicative.ofAdd (1, 0), n, fun j => by fin_cases j <;> simp [add_assoc]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), n, fun j => by fin_cases j <;> simp [add_assoc]⟩
      · exact ⟨Multiplicative.ofAdd (1, 1), n, fun j => by fin_cases j <;> simp [add_assoc]⟩
    · rintro ⟨a, n, h⟩
      obtain rfl | rfl | rfl | rfl : a = 1 ∨ a = Multiplicative.ofAdd (1, 0) ∨
          a = Multiplicative.ofAdd (0, 1) ∨ a = Multiplicative.ofAdd (1, 1) := by
        clear h
        revert a
        decide
      · exact ⟨n, .inl (funext fun j => by rw [h]; fin_cases j <;> simp)⟩
      · exact ⟨n, .inr (.inl (funext fun j => by rw [h]; fin_cases j <;> simp [add_assoc]))⟩
      · exact ⟨n, .inr (.inr (.inl (funext fun j => by
          rw [h]; fin_cases j <;> simp [add_assoc])))⟩
      · exact ⟨n, .inr (.inr (.inr (funext fun j => by
          rw [h]; fin_cases j <;> simp [add_assoc])))⟩
  · rintro ⟨Γ, hdisc, -, hfree, hdet, hH, p, hp, hp'⟩
    obtain ⟨T, hT⟩ := exists_homeomorph_hantzscheWendtRel hdisc hfree hdet hH
    exact ⟨p ∘ T.symm, hp.comp T.symm.isQuotientMap, fun x y => (hp' _ _).trans ((hT _ _).trans
      (by rw [T.apply_symm_apply, T.apply_symm_apply]))⟩

end Manifold3
