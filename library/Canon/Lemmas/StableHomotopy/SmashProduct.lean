/-
The spaces of a suspension spectrum as smash products with round spheres.
-/
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The spaces of a suspension spectrum as smash products

The `n`-th space of the suspension spectrum of a pointed space `Z` is the smash product of the round
`n`-sphere with `Z`.

## Main result

* `SequentialSpectrum.exists_isQuotientMap_suspensionSpectrum`
-/

universe u

open Metric Set Topology SphereCollapse
open scoped unitInterval

/-- The points that the collapse map sends to the north pole are those on the boundary of the
cube. -/
theorem SphereCollapse.collapse_eq_northPole_iff {n : ℕ} {v : Fin n → I} :
    collapse n v = northPole n ↔ v ∈ Cube.boundary (Fin n) := by
  refine ⟨fun h => (norm_centre_eq_one_iff v).1 ?_, (collapse n).2 v⟩
  have h0 : sph (centre v) 0 = (1 : ℝ) :=
    (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => x.1 0) h).trans
      (by simp [northPole])
  have hD := denom_pos (centre v)
  have h1 : (∑ i, centre v i ^ 2 + (1 - ‖centre v‖) ^ 2)⁻¹ *
      (∑ i, centre v i ^ 2 - (1 - ‖centre v‖) ^ 2) = 1 := h0
  rw [inv_mul_eq_one₀ hD.ne'] at h1
  have h2 : (1 - ‖centre v‖) ^ 2 = 0 := by linarith
  linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]

namespace SequentialSpectrum

variable (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (n : ℕ)

/-- The space `S^n ∧ Z`, defined with the cube, is the smash product of the unit sphere and `Z`. -/
theorem SmashSphere.exists_isQuotientMap :
    ∃ q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Z → SmashSphere n Z z₀,
      IsQuotientMap q ∧ ∀ a b, q a = q b ↔
        a = b ∨ (a.1 = northPole n ∨ a.2 = z₀) ∧ (b.1 = northPole n ∨ b.2 = z₀) := by
  -- the sphere is a quotient of the cube and a further point
  let c : (Fin n → I) ⊕ Unit → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Sum.elim (collapse n) fun _ => northPole n
  have hc : Continuous c := (collapse n).1.continuous.sumElim continuous_const
  have hs : Function.Surjective c := by
    intro y
    have hy := mem_sphere_zero_iff_norm.1 y.2
    by_cases h0 : y.1 0 = 1
    · refine ⟨.inr (), Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) ?_ hy).1 ?_)⟩
      · exact mem_sphere_zero_iff_norm.1 (northPole n).2
      · simp [c, northPole, EuclideanSpace.inner_single_left, h0]
    · obtain ⟨w, hw, hwy⟩ := exists_sph_eq _ hy h0
      obtain ⟨u, rfl⟩ := exists_centre_eq hw.le
      exact ⟨.inl u, Subtype.ext hwy⟩
  have hq : IsQuotientMap (Prod.map c (id : Z → Z)) :=
    ((hc.isProperMap).prodMap isProperMap_id).isClosedMap.isQuotientMap (hc.prodMap continuous_id)
      (hs.prodMap Function.surjective_id)
  -- the map of the product with the cube
  let g : ((Fin n → I) ⊕ Unit) × Z → SmashSphere n Z z₀ := fun p =>
    p.1.elim (fun u => SmashSphere.mk u p.2) fun _ => SmashSphere.base n Z z₀
  have hg : Continuous g :=
    (Homeomorph.sumProdDistrib (X := Fin n → I) (Y := Unit) (Z := Z)).symm.comp_continuous_iff'.1
      (continuous_sum_dom.2 ⟨continuous_quotient_mk', continuous_const⟩)
  have hgg (p p' : ((Fin n → I) ⊕ Unit) × Z) : g p = g p' ↔ (c p.1 = c p'.1 ∧ p.2 = p'.2) ∨
      (c p.1 = northPole n ∨ p.2 = z₀) ∧ (c p'.1 = northPole n ∨ p'.2 = z₀) := by
    obtain ⟨v | v, z⟩ := p <;> obtain ⟨v' | v', z'⟩ := p'
    · refine SmashSphere.mk_eq_mk_iff.trans ?_
      simp only [c, Sum.elim_inl, collapse_eq_northPole_iff]
      refine ⟨Or.imp_left (And.imp_left (congrArg _)), ?_⟩
      rintro (⟨h, rfl⟩ | h)
      · rcases eq_of_collapse_eq h with h | rfl
        · exact .inr ⟨.inl h.1, .inl h.2⟩
        · exact .inl ⟨rfl, rfl⟩
      · exact .inr h
    · refine SmashSphere.mk_eq_base_iff.trans ?_
      simp only [c, Sum.elim_inl, Sum.elim_inr, collapse_eq_northPole_iff]
      tauto
    · refine eq_comm.trans (SmashSphere.mk_eq_base_iff.trans ?_)
      simp only [c, Sum.elim_inl, Sum.elim_inr, eq_comm (a := northPole n),
        collapse_eq_northPole_iff]
      tauto
    · simp [g, c]
  let q := g ∘ Function.surjInv hq.surjective
  have hqg : q ∘ Prod.map c id = g := funext fun p =>
    (hgg _ _).2 (.inl (Prod.ext_iff.1 (Function.surjInv_eq hq.surjective _)))
  refine ⟨q, .of_comp hq.continuous (hq.continuous_iff.2 (hqg ▸ hg)) (hqg ▸ ?_), fun a b => ?_⟩
  · exact .of_comp (Continuous.prodMap continuous_inl continuous_id) hg isQuotientMap_quotient_mk'
  · obtain ⟨a, rfl⟩ := hq.surjective a
    obtain ⟨b, rfl⟩ := hq.surjective b
    rw [← Function.comp_apply (f := q), ← Function.comp_apply (f := q), hqg, hgg, Prod.ext_iff]
    rfl

/-- The `n`-th space of the suspension spectrum `Σ^∞ Z` is the smash product `S^n ∧ Z` of the unit
sphere and `Z`: the quotient of `S^n × Z` in which the points `(p, z)` and `(x, z₀)`, for the north
pole `p`, are collapsed to one. -/
theorem exists_isQuotientMap_suspensionSpectrum :
    ∃ q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Z → (suspensionSpectrum Z z₀).space n,
      IsQuotientMap q ∧ ∀ a b, q a = q b ↔
        a = b ∨ (a.1 = northPole n ∨ a.2 = z₀) ∧ (b.1 = northPole n ∨ b.2 = z₀) :=
  SmashSphere.exists_isQuotientMap Z z₀ n

end SequentialSpectrum
