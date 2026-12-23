import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.MargulisLemma
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickPart

/-!
# Finitely many thin parts in a group of finite covolume

The points that an element commuting with a given one moves less than a constant form an open
set, whose frontier holds none of the points that any non-trivial element moves less than the
constant. As the frontier therefore meets a compact set up to the group, only finitely many classes
of commuting elements occur up to conjugation.

## Main results

* `Canon.IsUniformizingGroup.exists_finite_classes`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {G : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

namespace IsUniformizingGroup

/-- There are finitely many non-trivial elements, none commuting with a conjugate of another, such
that every non-trivial element of small displacement somewhere has a conjugate that commutes with
one of them; the points without such an element meet a compact set up to the group. -/
theorem exists_finite_classes (hG : IsUniformizingGroup G X)
    (hlift : ∀ γ : G, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {s : Set UpperHalfSpace3}
    (hs : IsFundamentalDomain G s hyperbolicMeasure) (hsf : hyperbolicMeasure s ≠ ⊤) :
    ∃ (ε : ℝ) (F : Set G) (K : Set UpperHalfSpace3), 0 < ε ∧ F.Finite ∧ IsCompact K ∧
      (∀ (x : UpperHalfSpace3) (a b : G),
        dist (a.1 x) x < ε → dist (b.1 x) x < ε → Commute a b) ∧
      (∀ a ∈ F, a ≠ 1) ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ γ : G, Commute (γ * a * γ⁻¹) b → a = b) ∧
      (∀ (x : UpperHalfSpace3) (a : G), a ≠ 1 → dist (a.1 x) x < ε →
        ∃ b ∈ F, ∃ γ : G, Commute (γ * a * γ⁻¹) b) ∧
      ∀ x, (∀ a : G, a ≠ 1 → ε ≤ dist (a.1 x) x) → ∃ δ : G, δ.1 x ∈ K := by
  obtain ⟨ε, hε, hmarg⟩ := hG.exists_pos_commute_of_dist_lt hlift
  obtain ⟨K, hK, hP⟩ := hG.exists_isCompact_cover_thick hs hsf hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (default : UpperHalfSpace3)
  set p : UpperHalfSpace3 := default
  set r := 2 * (R + 1) + ε
  -- the elements of small displacement near the compact set
  set F₀ : Set G := {a | a ≠ 1 ∧ dist (a.1 p) p < r}
  have hF₀ : F₀.Finite := by
    have := hG.properlyDiscontinuous
    exact (finite_disjoint_inter_image (Γ := G) (K := {p}) (L := Metric.closedBall p r)
      isCompact_singleton (isCompact_closedBall _ _)).subset
      fun a ha => ⟨_, ⟨p, rfl, rfl⟩, Metric.mem_closedBall.2 ha.2.le⟩
  let st : Setoid {a : G // a ≠ 1} := {
    r := fun a b => ∃ γ : G, Commute (γ * a.1 * γ⁻¹) b.1
    iseqv := {
      refl := fun a => ⟨1, by simp⟩
      symm := fun {a b} ⟨γ, h⟩ => ⟨γ⁻¹, by
        have h1 := (Commute.conj_iff γ⁻¹).2 h.symm
        rwa [show γ⁻¹ * (γ * a.1 * γ⁻¹) * γ⁻¹⁻¹ = a.1 by group] at h1⟩
      trans := fun {a b c} ⟨γ, h⟩ ⟨δ, h'⟩ => ⟨δ * γ, by
        have h1 := (Commute.conj_iff δ).2 h
        rw [show δ * (γ * a.1 * γ⁻¹) * δ⁻¹ = δ * γ * a.1 * (δ * γ)⁻¹ by group] at h1
        exact hG.commute_trans_of_lift hlift _ _ _
          (fun h0 => b.2 (conj_eq_one_iff.1 h0)) h1 h'.symm⟩ } }
  set out : {a : G // a ≠ 1} → G := fun a => (Quotient.mk st a).out.1
  have hout : ∀ a, ∃ γ : G, Commute (γ * a.1 * γ⁻¹) (out a) := fun a =>
    st.symm (Quotient.mk_out (s := st) a)
  refine ⟨ε, out '' (Subtype.val ⁻¹' F₀), K, hε,
    (hF₀.preimage Subtype.val_injective.injOn).image _, hK, hmarg, ?_, ?_, fun x a ha hax => ?_, hP⟩
  · rintro _ ⟨a, -, rfl⟩
    exact (Quotient.mk st a).out.2
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ γ h
    have h1 : Quotient.mk st (Quotient.mk st a).out = Quotient.mk st (Quotient.mk st b).out :=
      Quotient.sound (show st.r _ _ from ⟨γ, h⟩)
    rw [Quotient.out_eq, Quotient.out_eq] at h1
    show (Quotient.mk st a).out.1 = (Quotient.mk st b).out.1
    rw [h1]
  -- the points moved little by an element that commutes with `a`
  set T := {y : UpperHalfSpace3 | ∃ b : G, b ≠ 1 ∧ Commute b a ∧ dist (b.1 y) y < ε}
  have hT : IsOpen T := by
    rw [show T = ⋃ (b : G) (_ : b ≠ 1 ∧ Commute b a), {y | dist (b.1 y) y < ε} by
      ext y; simp [T, and_assoc]]
    exact isOpen_biUnion fun b _ => isOpen_lt (b.1.continuous.dist continuous_id) continuous_const
  have hTne : T ≠ univ := fun huniv => by
    obtain ⟨A, hA⟩ := hlift a
    refine hsf (hG.measure_eq_top_of_central (g := A) (hA ▸ a.2)
      (fun h => ha (Subtype.ext (hA.symm.trans h))) (fun e he => ?_) hs)
    obtain ⟨b, hb1, hba, hbd⟩ := (huniv.symm ▸ mem_univ (e x) : e x ∈ T)
    set δ : G := ⟨e, he⟩
    have hsmall : dist ((δ * a * δ⁻¹).1 (e x)) (e x) < ε := by
      show dist (e (a.1 (e⁻¹ (e x)))) (e x) < ε
      rwa [IsometryEquiv.inv_apply_self, e.dist_eq]
    have h1 : Commute (δ * a * δ⁻¹) a :=
      hG.commute_trans_of_lift hlift _ b a hb1 (hmarg _ _ _ hsmall hbd) hba.symm
    have h2 : Commute δ a := (hG.commute_of_commute_conj hlift h1.symm).symm
    rw [hA]
    exact h2.map G.subtype
  obtain ⟨y, hy⟩ : (frontier T).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x, a, ha, Commute.refl a, hax⟩, hTne⟩
  rw [hT.frontier_eq] at hy
  -- no element moves a point of the frontier little
  have hthick : ∀ c : G, c ≠ 1 → ε ≤ dist (c.1 y) y := fun c hc => not_lt.1 fun hlt => by
    obtain ⟨z, hz, b, hb1, hba, hbd⟩ := mem_closure_iff.1 hy.1 _
      (isOpen_lt (c.1.continuous.dist continuous_id) continuous_const) hlt
    exact hy.2 ⟨c, hc, hG.commute_trans_of_lift hlift c b a hb1 (hmarg z c b hz hbd) hba.symm, hlt⟩
  obtain ⟨δ, hδK⟩ := hP y hthick
  have hyp : dist (δ.1 y) p ≤ R := Metric.mem_closedBall.1 (hR hδK)
  obtain ⟨z, ⟨b, hb1, hba, hbd⟩, hzy⟩ := Metric.mem_closure_iff.1 hy.1 1 one_pos
  have hb' : δ * b * δ⁻¹ ≠ 1 := fun h => hb1 (conj_eq_one_iff.1 h)
  have hd : dist ((δ * b * δ⁻¹).1 p) p < r := by
    have hzp : dist (δ.1 z) p ≤ R + 1 := by
      refine (dist_triangle _ (δ.1 y) _).trans ?_
      rw [δ.1.dist_eq, dist_comm]
      linarith
    have hzb : dist ((δ * b * δ⁻¹).1 (δ.1 z)) (δ.1 z) < ε := by
      show dist (δ.1 (b.1 (δ.1⁻¹ (δ.1 z)))) (δ.1 z) < ε
      rwa [IsometryEquiv.inv_apply_self, IsometryEquiv.dist_eq]
    have h4 := dist_triangle4 ((δ * b * δ⁻¹).1 p) ((δ * b * δ⁻¹).1 (δ.1 z)) (δ.1 z) p
    rw [IsometryEquiv.dist_eq, dist_comm p] at h4
    linarith
  obtain ⟨γ, hγ⟩ := hout ⟨_, hb'⟩
  refine ⟨_, ⟨⟨_, hb'⟩, ⟨hb', hd⟩, rfl⟩, γ * δ, ?_⟩
  have h1 := (Commute.conj_iff (γ * δ)).2 hba
  rw [show γ * δ * b * (γ * δ)⁻¹ = γ * (δ * b * δ⁻¹) * γ⁻¹ by group] at h1
  exact hG.commute_trans_of_lift hlift _ _ _ (fun h => hb' (conj_eq_one_iff.1 h)) h1.symm hγ.symm

end IsUniformizingGroup

end Canon

end
