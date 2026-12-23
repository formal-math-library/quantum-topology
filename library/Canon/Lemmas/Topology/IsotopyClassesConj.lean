import Canon.Topology.IsotopyClasses
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Isotopy classes under conjugation

Conjugation by a homeomorphism `g` carries a group `G` of self-homeomorphisms of a space onto
the group `g G g⁻¹`, and isotopies through `G` to isotopies through `g G g⁻¹`.  So it induces an
isomorphism of the groups of isotopy classes.

* `Homeomorph.IsotopicThrough.conj_of_forall`: isotopies are conjugated stage by stage.
* `Homeomorph.exists_mulEquiv_isotopyClasses_conj`: the isomorphism of the groups of isotopy
  classes.
-/

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {G G' : Subgroup (X ≃ₜ X)}

/-- If conjugation by `g` maps the group `G` into the group `G'`, then it maps homeomorphisms
isotopic through `G` to homeomorphisms isotopic through `G'`: the stages of an isotopy are
conjugated. -/
theorem IsotopicThrough.conj_of_forall (g : X ≃ₜ X) (hg : ∀ k ∈ G, g * k * g⁻¹ ∈ G')
    {f k : X ≃ₜ X} (h : IsotopicThrough G f k) :
    IsotopicThrough G' (g * f * g⁻¹) (g * k * g⁻¹) := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  refine isotopicThrough_iff.2 ⟨⟨fun p => g (F (p.1, g.symm p.2)), by fun_prop⟩, fun x => ?_,
    fun x => ?_, fun t => ?_⟩
  · show g (F (0, g.symm x)) = g (f (g.symm x))
    rw [h0]
  · show g (F (1, g.symm x)) = g (k (g.symm x))
    rw [h1]
  · obtain ⟨m, hm, hmF⟩ := hF t
    refine ⟨g * m * g⁻¹, hg m hm, fun x => ?_⟩
    show g (m (g.symm x)) = g (F (t, g.symm x))
    rw [hmF]

/-- If a group `G'` of self-homeomorphisms is the conjugate `g G g⁻¹` of a group `G`, then
conjugation by `g` induces an isomorphism of the groups of isotopy classes: the class of a
member `k` of `G` goes to the class of `g k g⁻¹`. -/
theorem exists_mulEquiv_isotopyClasses_conj (g : X ≃ₜ X)
    (hg : ∀ k : X ≃ₜ X, k ∈ G ↔ g * k * g⁻¹ ∈ G') :
    ∃ e : G ⧸ isotopicToOne G ≃* G' ⧸ isotopicToOne G',
      ∀ k : G, e (QuotientGroup.mk k) =
        QuotientGroup.mk (⟨g * k * g⁻¹, (hg k).1 k.2⟩ : G') := by
  have hg' : ∀ k ∈ G', g⁻¹ * k * g⁻¹⁻¹ ∈ G := fun k hk => by
    rw [hg]
    simpa [mul_assoc] using hk
  let c : G ≃* G' :=
    { toFun := fun k => ⟨g * k * g⁻¹, (hg k).1 k.2⟩
      invFun := fun k => ⟨g⁻¹ * k * g⁻¹⁻¹, hg' k k.2⟩
      left_inv := fun k => Subtype.ext (by simp [mul_assoc])
      right_inv := fun k => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun k m => Subtype.ext (by simp [mul_assoc]) }
  have hc : (isotopicToOne G).map (c : G →* G') = isotopicToOne G' := by
    ext k
    rw [Subgroup.mem_map, mem_isotopicToOne]
    constructor
    · rintro ⟨m, hm, rfl⟩
      have h := (mem_isotopicToOne.1 hm).conj_of_forall g fun k hk => (hg k).1 hk
      rw [mul_one, mul_inv_cancel] at h
      exact h
    · intro hk
      refine ⟨c.symm k, ?_, c.apply_symm_apply k⟩
      rw [mem_isotopicToOne]
      have h := hk.conj_of_forall g⁻¹ hg'
      rw [mul_one, mul_inv_cancel] at h
      exact h
  exact ⟨QuotientGroup.congr (isotopicToOne G) (isotopicToOne G') c hc, fun k => rfl⟩

end Homeomorph
