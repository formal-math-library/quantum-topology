/-
Products on the components of a closed set glued to one product.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-!
# A side from its components

If each of the finitely many components of a closed set is a product with an interval, with one
end in each of two given sets, the whole set is the product of its part in the first set with the
interval, and ends at its part in the second.

## Main results

* `exists_side_of_components`
-/

open Set Topology Function
open scoped unitInterval

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- **A side from its components.**  Products with the interval on the components, each from the
first set to the second, make one product from the part in the first set to that in the second. -/
theorem exists_side_of_components {R L₀ L₁ : Set X} (hR : IsClosed R)
    (hfin : Finite {C : Set X // ∃ y ∈ R, connectedComponentIn R y = C})
    (hΦ : ∀ y ∈ R, ∃ Φ : P × I ≃ₜ ↥(connectedComponentIn R y),
      (∀ p, (Φ p : X) ∈ L₀ ↔ p.2 = 0) ∧ ∀ p, (Φ p : X) ∈ L₁ ↔ p.2 = 1) :
    ∃ side : C(↥(L₀ ∩ R) × I, X), Injective side ∧ range side = R ∧
      (∀ x, side (x, 0) = x) ∧ range (fun x => side (x, 1)) = L₁ ∩ R := by
  let 𝒞 := {C : Set X // ∃ y ∈ R, connectedComponentIn R y = C}
  have hex : ∀ C : 𝒞, ∃ Φ : P × I ≃ₜ ↥C.1,
      (∀ p, (Φ p : X) ∈ L₀ ↔ p.2 = 0) ∧ ∀ p, (Φ p : X) ∈ L₁ ↔ p.2 = 1 := by
    rintro ⟨_, y, hy, rfl⟩
    exact hΦ y hy
  choose Φ hΦa hΦb using hex
  have hsub : ∀ C : 𝒞, C.1 ⊆ R := by
    rintro ⟨_, y, hy, rfl⟩
    exact connectedComponentIn_subset R y
  have huniq : ∀ (C : 𝒞) (z : X), z ∈ C.1 → connectedComponentIn R z = C.1 := by
    rintro ⟨_, y, hy, rfl⟩ z hz
    exact (connectedComponentIn_eq hz).symm
  let A := ↥(L₀ ∩ R)
  let K : A → 𝒞 := fun x => ⟨connectedComponentIn R x, x, x.2.2, rfl⟩
  let s₀ : A × I → X := fun p =>
    Φ (K p.1) (((Φ (K p.1)).symm ⟨p.1, mem_connectedComponentIn p.1.2.2⟩).1, p.2)
  have hs : ∀ (p : A × I) (C : 𝒞) (h : (p.1 : X) ∈ C.1),
      s₀ p = Φ C (((Φ C).symm ⟨p.1, h⟩).1, p.2) := fun p C h => by
    obtain rfl : K p.1 = C := Subtype.ext (huniq C _ h)
    rfl
  have hlow : ∀ (x : A) (C : 𝒞) (h : (x : X) ∈ C.1), ((Φ C).symm ⟨x, h⟩).2 = 0 := fun x C h =>
    (hΦa C _).1 (by rw [(Φ C).apply_symm_apply]; exact x.2.1)
  have hsc : Continuous s₀ := by
    have hcl : ∀ C : 𝒞, IsClosed C.1 := by
      rintro ⟨_, y, hy, rfl⟩
      show IsClosed (connectedComponentIn R y)
      rw [connectedComponentIn_eq_image hy]
      exact hR.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    refine (locallyFinite_of_finite fun C : 𝒞 => {p : A × I | (p.1 : X) ∈ C.1}).continuous
      (eq_univ_of_forall fun p => mem_iUnion.2 ⟨K p.1, mem_connectedComponentIn p.1.2.2⟩)
      (fun C => (hcl C).preimage (continuous_subtype_val.comp continuous_fst)) fun C => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ((Φ C).continuous.comp
      ((continuous_fst.comp ((Φ C).symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          fun r => r.2))).prodMk (continuous_snd.comp continuous_subtype_val)))).congr
      fun r => (hs r.1 C r.2).symm
  refine ⟨⟨s₀, hsc⟩, fun p r (h : s₀ p = s₀ r) => ?_, ?_, fun x => ?_, ?_⟩
  · have e1 : connectedComponentIn R (s₀ p) = connectedComponentIn R p.1 :=
      huniq (K p.1) (s₀ p) (Φ _ _).2
    have e2 : connectedComponentIn R (s₀ r) = connectedComponentIn R r.1 :=
      huniq (K r.1) (s₀ r) (Φ _ _).2
    have hr : (r.1 : X) ∈ (K p.1).1 := by
      show (r.1 : X) ∈ connectedComponentIn R p.1
      rw [← e1, h, e2]
      exact mem_connectedComponentIn r.1.2.2
    rw [hs r _ hr] at h
    have h1 := (Φ (K p.1)).injective (Subtype.ext h)
    refine Prod.ext (Subtype.ext ?_) (congrArg (fun w : P × I => w.2) h1 :)
    have e3 := congrArg (fun w : P × I => w.1) h1
    have e4 := (hlow p.1 (K p.1) (mem_connectedComponentIn p.1.2.2)).trans (hlow r.1 _ hr).symm
    exact congrArg (fun w : ↥(K p.1).1 => (w : X))
      ((Φ (K p.1)).symm.injective (Prod.ext e3 e4))
  · refine Subset.antisymm (range_subset_iff.2 fun p => hsub _ (Φ _ _).2) fun z hz => ?_
    let C : 𝒞 := ⟨connectedComponentIn R z, z, hz, rfl⟩
    obtain ⟨⟨u, t⟩, hut⟩ := (Φ C).surjective ⟨z, mem_connectedComponentIn hz⟩
    refine ⟨(⟨Φ C (u, 0), (hΦa C _).2 rfl, hsub C (Φ C (u, 0)).2⟩, t), ?_⟩
    show s₀ _ = z
    rw [hs _ C (Φ C (u, 0)).2, Subtype.coe_eta, (Φ C).symm_apply_apply, hut]
  · show s₀ (x, 0) = x
    rw [hs (x, 0) (K x) (mem_connectedComponentIn x.2.2)]
    conv_lhs => rw [← hlow x (K x) (mem_connectedComponentIn x.2.2)]
    exact congrArg Subtype.val ((Φ (K x)).apply_symm_apply _)
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
    · exact ⟨(hΦb _ _).2 rfl, hsub _ (Φ _ _).2⟩
    · let C : 𝒞 := ⟨connectedComponentIn R z, z, hz.2, rfl⟩
      obtain ⟨⟨u, t⟩, hut⟩ := (Φ C).surjective ⟨z, mem_connectedComponentIn hz.2⟩
      obtain rfl : t = 1 := (hΦb C (u, t)).1 (by rw [hut]; exact hz.1)
      refine ⟨⟨Φ C (u, 0), (hΦa C _).2 rfl, hsub C (Φ C (u, 0)).2⟩, ?_⟩
      show s₀ _ = z
      rw [hs _ C (Φ C (u, 0)).2, Subtype.coe_eta, (Φ C).symm_apply_apply, hut]
