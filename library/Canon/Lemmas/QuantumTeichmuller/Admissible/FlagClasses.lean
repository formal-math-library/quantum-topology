import Canon.Lemmas.QuantumTeichmuller.Admissible.FlagCentres
import Canon.Lemmas.SingularHomology.ThreeCover
import Canon.QuantumTeichmuller.Admissible

/-!
# Admissible triangulations by functions on flags

The complement of the vertices of a triangulation is covered by the open stars of the barycentres of
the edges, of the faces and of the tetrahedra.  Its second homology is made of the functions on the
flags, the pieces of the triple intersection, that die in all double intersections.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.flagClass`: the class of a function on the flags.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.isAdmissible_iff_flags`: a triangulation is admissible if
  only zero dies in all double intersections.
-/

noncomputable section

open Finset SingularHomology

namespace Finsupp

variable {α β : Type*} {f : α → β} {h : α →₀ ℤ}

/-- A map takes a function to zero if its values in every fibre have sum zero. -/
theorem mapDomain_eq_zero_iff_sum {s : α → Finset α} (hs : ∀ a b, f b = f a ↔ b ∈ s a) :
    h.mapDomain f = 0 ↔ ∀ a, ∑ b ∈ s a, h b = 0 := by
  classical
  have key (a : α) : h.mapDomain f (f a) = ∑ b ∈ s a, h b := by
    rw [Finsupp.mapDomain_apply_eq_sum]
    refine sum_subset (fun b hb => (hs a b).1 (mem_filter.1 hb).2) fun b hb hb' => ?_
    exact not_not.1 fun h' => hb' (mem_filter.2 ⟨Finsupp.mem_support_iff.2 h', (hs a b).2 hb⟩)
  refine ⟨fun h₀ a => by rw [← key, h₀, Finsupp.zero_apply], fun h₀ => Finsupp.ext fun b => ?_⟩
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hb
    rw [key, h₀, Finsupp.zero_apply]
  · exact Finsupp.mapDomain_of_notMem_range h b hb

/-- A map whose fibres are the orbits of an involution takes a function to zero if the involution
changes its sign. -/
theorem mapDomain_eq_zero_iff {σ : α → α} (hσ : ∀ a b, f b = f a ↔ b = a ∨ b = σ a) :
    h.mapDomain f = 0 ↔ ∀ a, h (σ a) = -h a := by
  classical
  rw [mapDomain_eq_zero_iff_sum (s := fun a => {a, σ a}) (by simpa using hσ)]
  refine forall_congr' fun a => ?_
  by_cases e : a = σ a
  · rw [← e, pair_eq_singleton, sum_singleton, self_eq_neg]
  · rw [sum_pair e, add_comm, eq_neg_iff_add_eq_zero]

end Finsupp

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The classes of points in the stars of the flags. -/
def flagClass : (X.Flag →₀ ℤ) ≃ₗ[ℤ]
    subspaceHomology (ModuleCat.of ℤ ℤ) (X.stars {1, 2, 3}) 0 :=
  (Finsupp.domLCongr (Equiv.ofBijective _ flagCentre_bijective)).trans (starsEquiv _).symm

theorem incl_flagClass_eq_zero_iff {S : Finset ℕ} (hS : S.Nonempty) (h : S ⊆ {1, 2, 3})
    {H : X.Flag →₀ ℤ} :
    subspaceHomologyIncl (ModuleCat.of ℤ ℤ) (stars_anti h) 0 (flagClass H) = 0 ↔
      H.mapDomain (flagCentre hS h) = 0 := by
  rw [← (starsEquiv hS).map_eq_zero_iff, starsEquiv_incl (by simp) hS h, flagClass,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
    ← show Centre.map _ hS h ∘ flagCentre _ subset_rfl = flagCentre hS h from
      funext fun f => Centre.map_toCentre _ hS h _]
  rfl

/-- A triangulation is admissible if no function on its flags but zero changes its sign under the
gluings and the turns and has sum zero on the flags of every side. -/
theorem isAdmissible_iff_flags : X.IsAdmissible ↔ ∀ H : X.Flag →₀ ℤ,
    (∀ f, H (X.partner f.1, f.2) = -H f) → (∀ f, H (turn f) = -H f) →
      (∀ s, ∑ k, H (s, k) = 0) → H = 0 := by
  obtain ⟨s, s', s''⟩ := isCoverSquare_stars (X := X)
  have hU {S : Finset ℕ} (hS : S.Nonempty) (k : ℕ) [NeZero k] :=
    subsingleton_stars (X := X) hS (NeZero.ne k)
  have := hU (S := {1}) (by simp)
  have := hU (S := {2}) (by simp)
  have := hU (S := {3}) (by simp)
  have := hU (S := {1, 2}) (by simp)
  have := hU (S := {1, 3}) (by simp)
  have := hU (S := {2, 3}) (by simp)
  have h₁₂ (H : X.Flag →₀ ℤ) := (incl_flagClass_eq_zero_iff (S := {1, 2}) (by simp) (by simp)).trans
    (Finsupp.mapDomain_eq_zero_iff (h := H) fun _ _ => flagCentre_eq_iff_partner)
  have h₁₃ (H : X.Flag →₀ ℤ) := (incl_flagClass_eq_zero_iff (S := {1, 3}) (by simp) (by simp)).trans
    (Finsupp.mapDomain_eq_zero_iff (h := H) fun _ _ => flagCentre_eq_iff_turn)
  have h₂₃ (H : X.Flag →₀ ℤ) := (incl_flagClass_eq_zero_iff (S := {2, 3}) (by simp) (by simp)).trans
    (Finsupp.mapDomain_eq_zero_iff_sum (h := H) (s := fun f => {f.1} ×ˢ univ) fun _ _ => by
      rw [flagCentre_eq_iff_side, mem_product, mem_singleton]
      simp)
  simp only [sum_product, sum_singleton] at h₂₃
  constructor
  · intro hX H h₁ h₂ h₃
    have : Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) X.verticesᶜ 2) := hX
    exact flagClass.map_eq_zero_iff.1 (eq_zero_of_threeCover (ModuleCat.of ℤ ℤ) s s' s''
      (stars_anti (by simp)) (stars_anti (by simp)) (stars_anti (by simp)) ((h₁₂ H).2 h₁)
        ((h₁₃ H).2 h₂) ((h₂₃ H).2 fun f => h₃ f.1))
  · intro hX
    refine subsingleton_of_threeCover (ModuleCat.of ℤ ℤ) s s' s'' (stars_anti (by simp))
      (stars_anti (by simp)) (stars_anti (by simp)) fun z h₁ h₂ h₃ => ?_
    obtain ⟨H, rfl⟩ := flagClass.surjective z
    rw [hX H ((h₁₂ H).1 h₁) ((h₁₃ H).1 h₂) fun s => (h₂₃ H).1 h₃ (s, 0), map_zero]

end QuantumTeichmuller.OrderedTriangulation

end
