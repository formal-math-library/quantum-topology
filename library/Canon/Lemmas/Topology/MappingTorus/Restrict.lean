import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# Restricting a presentation of a mapping torus to an invariant subspace

Let `q : X × ℝ → M` present `M` as the mapping torus of a homeomorphism `φ` of `X`, and let
`ι : X' → X` be an embedding that intertwines a homeomorphism `φ'` of `X'` with `φ`.  If `K` is
a subset of `M` whose preimage is the product of the image of `ι` with the line, then the map
`(x, t) ↦ q (ι x, t)` presents `K` as the mapping torus of `φ'`
(`MappingTorusB.IsPresentation.restrict`).
-/

open Set Topology

namespace MappingTorusB

variable {X X' M : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace M]
  {φ : X ≃ₜ X} {φ' : X' ≃ₜ X'} {ι : X' → X}

/-- A map that intertwines two homeomorphisms intertwines all their integer powers. -/
theorem zpow_apply_of_semiconj (h : ∀ x, φ (ι x) = ι (φ' x)) (n : ℤ) (x : X') :
    (φ ^ n) (ι x) = ι ((φ' ^ n) x) := by
  have hinv : ∀ y, φ⁻¹ (ι y) = ι (φ'⁻¹ y) := fun y => by
    change φ.symm (ι y) = ι (φ'.symm y)
    rw [Homeomorph.symm_apply_eq, h, Homeomorph.apply_symm_apply]
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, h, ih]
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, hinv, ih]

/-- A map that intertwines two homeomorphisms intertwines the shifts of the products with the
line. -/
theorem shift_map_of_semiconj (h : ∀ x, φ (ι x) = ι (φ' x)) (n : ℤ) (a : X' × ℝ) :
    shift φ n (ι a.1, a.2) = (ι (shift φ' n a).1, (shift φ' n a).2) := by
  rw [shift_apply, shift_apply, zpow_apply_of_semiconj h]

/-- **Restriction of a presentation to an invariant subspace.**  Let `q` present `M` as the
mapping torus of `φ`, let the embedding `ι : X' → X` intertwine `φ'` with `φ`, and let `K` be a
subset of `M` such that `q a ∈ K` exactly when the first coordinate of `a` is in the image of
`ι`.  Then `(x, t) ↦ q (ι x, t)` presents `K` as the mapping torus of `φ'`. -/
theorem IsPresentation.restrict {q : X × ℝ → M} (hq : IsPresentation φ q) (hι : IsEmbedding ι)
    (h : ∀ x, φ (ι x) = ι (φ' x)) {K : Set M} (hK : ∀ a : X × ℝ, q a ∈ K ↔ a.1 ∈ range ι) :
    IsPresentation φ' fun a : X' × ℝ => (⟨q (ι a.1, a.2), (hK _).2 ⟨a.1, rfl⟩⟩ : K) := by
  have hj : IsEmbedding (Prod.map ι (id : ℝ → ℝ)) := hι.prodMap IsEmbedding.id
  refine IsPresentation.of_isOpenMap ?_ ?_ ?_ ?_
  · exact (hq.continuous.comp hj.continuous).subtype_mk _
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := hj.isOpen_iff.1 hU
    have himg : (fun a : X' × ℝ => (⟨q (ι a.1, a.2), (hK _).2 ⟨a.1, rfl⟩⟩ : K)) ''
        (Prod.map ι (id : ℝ → ℝ) ⁻¹' V) = Subtype.val ⁻¹' (q '' V) := by
      ext m
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ha, rfl⟩
      · rintro ⟨v, hv, hvm⟩
        obtain ⟨x, hx⟩ := (hK v).1 (hvm ▸ m.2)
        have hvx : Prod.map ι (id : ℝ → ℝ) (x, v.2) = v := Prod.ext hx rfl
        exact ⟨(x, v.2), by rw [mem_preimage, hvx]; exact hv, Subtype.ext (by
          change q (ι x, v.2) = m
          rw [← hvm, ← hvx]
          rfl)⟩
    rw [himg]
    exact (hq.isOpenMap V hV).preimage continuous_subtype_val
  · intro m
    obtain ⟨a, ha⟩ := hq.surjective m.1
    obtain ⟨x, hx⟩ := (hK a).1 (ha ▸ m.2)
    exact ⟨(x, a.2), Subtype.ext (by
      change q (ι x, a.2) = m
      rw [← ha, hx])⟩
  · intro a b
    rw [Subtype.mk.injEq, hq.apply_eq_iff]
    constructor
    · rintro ⟨n, hn⟩
      rw [shift_map_of_semiconj h] at hn
      exact ⟨n, hj.injective hn⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, (shift_map_of_semiconj h n a).symm⟩

end MappingTorusB
