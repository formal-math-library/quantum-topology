/-
Two families of planes in different coordinate spaces whose planes are matched linearly have the
same first Chern class.
-/
import Canon.Lemmas.NegativeDefiniteFilling.PlaneFamily.DeterminantClass
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Linked families of planes

Two families of planes over one base, in `ℂᴺ` and in `ℂᴹ`, are linked by a set of pairs at every
point which locally is the set of combinations of two continuous frames, one of each family, with
the same coefficients.  Then `(u, w) ↦ ((1 - t) u, t w)` makes the pairs a family over
`[0, 1] × B` in `ℂᴺ⁺ᴹ` whose ends are the two families, so their first Chern classes agree.

## Main results

* `FloerAnalysis.PlaneFamily.chernClass_eq_of_linked`.
-/

open Set TopologicalSpace AlgebraicTopology

noncomputable section

namespace FloerAnalysis.PlaneFamily

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] {N M : ℕ}

/-- The mixture `((1 - t) u, t w)` of two vectors, as a linear map. -/
def mixture (t : ℂ) : (Fin N → ℂ) × (Fin M → ℂ) →ₗ[ℂ] (Fin (N + M) → ℂ) where
  toFun p := Fin.append ((1 - t) • p.1) (t • p.2)
  map_add' p q := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' c p := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp <;> ring

/-- Mixtures vary continuously. -/
theorem continuousOn_mixture {Z : Type} [TopologicalSpace Z] {t : Z → ℂ} {u : Z → Fin N → ℂ}
    {w : Z → Fin M → ℂ} {s : Set Z} (ht : ContinuousOn t s) (hu : ContinuousOn u s)
    (hw : ContinuousOn w s) : ContinuousOn (fun z => mixture (t z) (u z, w z)) s := by
  refine continuousOn_pi.2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [mixture, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Pi.smul_apply,
      smul_eq_mul]
    exact (continuousOn_const.sub ht).mul ((continuous_apply i).comp_continuousOn hu)
  · simp only [mixture, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, Pi.smul_apply,
      smul_eq_mul]
    exact ht.mul ((continuous_apply i).comp_continuousOn hw)

/-- **Linked families of planes have the same first Chern class.** -/
theorem chernClass_eq_of_linked [SecondCountableTopology B] (T₁ : PlaneFamily B N)
    (T₂ : PlaneFamily B M) (Γ : B → Set ((Fin N → ℂ) × (Fin M → ℂ)))
    (h₁ : ∀ b, T₁.plane b = Prod.fst '' Γ b) (h₂ : ∀ b, T₂.plane b = Prod.snd '' Γ b)
    (hΓ : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ (e e' : B → Fin N → ℂ) (g g' : B → Fin M → ℂ),
      (ContinuousOn e U ∧ ContinuousOn e' U ∧ ContinuousOn g U ∧ ContinuousOn g' U) ∧
        ∀ x ∈ U, plucker (e x) (e' x) ≠ 0 ∧ plucker (g x) (g' x) ≠ 0 ∧
          Γ x = range fun z : ℂ × ℂ => z.1 • (e x, g x) + z.2 • (e' x, g' x)) :
    T₁.chernClass R = T₂.chernClass R := by
  let P : PlaneFamily (unitInterval × B) (N + M) :=
    { plane := fun p => mixture ((p.1 : ℝ) : ℂ) '' Γ p.2
      exists_frame := fun p => by
        obtain ⟨U, hU, hb, e, e', g, g', ⟨he, he', hg, hg'⟩, hx⟩ := hΓ p.2
        have ht : ContinuousOn (fun q : unitInterval × B => ((q.1 : ℝ) : ℂ))
            (univ ×ˢ U) := by fun_prop
        have hsnd : MapsTo (Prod.snd : unitInterval × B → B) (univ ×ˢ U) U := fun q hq => hq.2
        refine ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨trivial, hb⟩,
          fun q => mixture ((q.1 : ℝ) : ℂ) (e q.2, g q.2),
          fun q => mixture ((q.1 : ℝ) : ℂ) (e' q.2, g' q.2),
          continuousOn_mixture ht (he.comp continuous_snd.continuousOn hsnd)
            (hg.comp continuous_snd.continuousOn hsnd),
          continuousOn_mixture ht (he'.comp continuous_snd.continuousOn hsnd)
            (hg'.comp continuous_snd.continuousOn hsnd), fun q hq => ⟨?_, ?_⟩⟩
        · obtain ⟨h₁, h₂, -⟩ := hx q.2 hq.2
          refine plucker_ne_zero_iff.2 fun a c hac => ?_
          rw [← map_smul, ← map_smul, ← map_add] at hac
          by_cases ht' : ((q.1 : ℝ) : ℂ) = 1
          · refine plucker_ne_zero_iff.1 h₂ a c (funext fun i => ?_)
            have := congrFun hac (Fin.natAdd N i)
            simpa [mixture, ht'] using this
          · refine plucker_ne_zero_iff.1 h₁ a c (funext fun i => ?_)
            have := congrFun hac (Fin.castAdd M i)
            simp only [mixture, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Pi.smul_apply,
              Pi.zero_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Pi.add_apply] at this ⊢
            exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm ht'))
        · rw [(hx q.2 hq.2).2.2, ← range_comp]
          exact congrArg range (funext fun z => by
            rw [Function.comp_apply, map_add, map_smul, map_smul]) }
  let i : unitInterval → C(B, unitInterval × B) := fun t =>
    (ContinuousMap.const _ t).prodMk (ContinuousMap.id _)
  have hi : (i 0).Homotopic (i 1) :=
    ⟨⟨⟨fun p => (p.1, p.2), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have e₁ : T₁.chernClass R = singularCohomologyB.map R R 2 (i 0) (P.chernClass R) := by
    refine chernClass_eq_map_of_mapsTo P T₁ (i 0)
      (L := (mixture 0).comp (LinearMap.inl ℂ (Fin N → ℂ) (Fin M → ℂ))) (fun u v huv => ?_)
      fun b u hu => ?_
    · funext k
      simpa [mixture] using congrFun huv (Fin.castAdd M k)
    · rw [h₁] at hu
      obtain ⟨q, hq, rfl⟩ := hu
      refine ⟨q, hq, funext fun k => Fin.addCases (fun k => ?_) (fun k => ?_) k⟩ <;>
        simp [mixture, i]
  have e₂ : T₂.chernClass R = singularCohomologyB.map R R 2 (i 1) (P.chernClass R) := by
    refine chernClass_eq_map_of_mapsTo P T₂ (i 1)
      (L := (mixture 1).comp (LinearMap.inr ℂ (Fin N → ℂ) (Fin M → ℂ))) (fun u v huv => ?_)
      fun b u hu => ?_
    · funext k
      simpa [mixture] using congrFun huv (Fin.natAdd N k)
    · rw [h₂] at hu
      obtain ⟨q, hq, rfl⟩ := hu
      refine ⟨q, hq, funext fun k => Fin.addCases (fun k => ?_) (fun k => ?_) k⟩ <;>
        simp [mixture, i]
  rw [e₁, e₂, singularCohomologyB.map_eq_of_homotopic R R 2 hi]

end FloerAnalysis.PlaneFamily

end
