import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# Homology of pairs of subcomplexes

For a sequence of modules with maps lowering the degree by one and two families of submodules `T`
and `S`, the homology of `T` modulo `S`: the elements of `T` with boundary in `S`, modulo the
boundaries of `T` and the elements of `S`. Maps induced by chain maps, the connecting map of a
triple `S ≤ U ≤ T` and its long exact sequence, element by element.
-/

noncomputable section

namespace Canon

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {C : ℕ → Type*} [∀ k, AddCommGroup (C k)] [∀ k, Module R (C k)]
  {C' : ℕ → Type*} [∀ k, AddCommGroup (C' k)] [∀ k, Module R' (C' k)]
  (d : ∀ k, C (k + 1) →ₗ[R] C k) (d' : ∀ k, C' (k + 1) →ₗ[R'] C' k)

/-- The elements of `T` whose boundary lies in `S`; in degree zero, all of `T`. -/
def relCycles (T S : ∀ k, Submodule R (C k)) : ∀ k, Submodule R (C k)
  | 0 => T 0
  | k + 1 => T (k + 1) ⊓ (S k).comap (d k)

/-- The boundaries of `T` together with the elements of `S`. -/
def relBoundaries (T S : ∀ k, Submodule R (C k)) (k : ℕ) : Submodule R (C k) :=
  (T (k + 1)).map (d k) ⊔ S k

/-- The homology of `T` modulo `S`. -/
abbrev RelHomology (T S : ∀ k, Submodule R (C k)) (k : ℕ) : Type _ :=
  relCycles d T S k ⧸ (relBoundaries d T S k).submoduleOf (relCycles d T S k)

/-- The class of a cycle of `T` modulo `S`. -/
def relClass (T S : ∀ k, Submodule R (C k)) (k : ℕ) :
    relCycles d T S k →ₗ[R] RelHomology d T S k :=
  Submodule.mkQ _

variable {d d'} {T U S T₂ S₂ : ∀ k, Submodule R (C k)} {k : ℕ}

/-- A cycle of `T` modulo `S` lies in `T`. -/
lemma mem_of_mem_relCycles : ∀ {k : ℕ} {z : C k}, z ∈ relCycles d T S k → z ∈ T k
  | 0, _, h => h
  | _ + 1, _, h => h.1

/-- Every class is that of a cycle. -/
lemma relClass_surjective : Function.Surjective (relClass d T S k) :=
  Submodule.mkQ_surjective _

/-- The class of a cycle vanishes when the cycle is a boundary up to an element of `S`. -/
lemma relClass_eq_zero {z : relCycles d T S k} :
    relClass d T S k z = 0 ↔ ∃ w ∈ T (k + 1), (z : C k) - d k w ∈ S k := by
  rw [relClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, relBoundaries, Submodule.mem_sup,
    Submodule.mem_map, Submodule.subtype_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, s, hs, h⟩
    exact ⟨w, hw, by rw [← h, add_sub_cancel_left]; exact hs⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, _, h, add_sub_cancel _ _⟩

/-- Two cycles differing by a boundary up to `S` have the same class. -/
lemma relClass_eq {z z' : relCycles d T S k}
    (h : ∃ w ∈ T (k + 1), (z : C k) - z' - d k w ∈ S k) :
    relClass d T S k z = relClass d T S k z' := by
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero]
  simpa using h

section Map

variable {T' S' : ∀ k, Submodule R' (C' k)} (f : ∀ k, C k →ₛₗ[σ] C' k)

/-- A chain map carries cycles to cycles. -/
lemma mapsTo_relCycles (hT : ∀ k, ∀ z ∈ T k, f k z ∈ T' k) (hS : ∀ k, ∀ z ∈ S k, f k z ∈ S' k)
    (hf : ∀ k z, f k (d k z) = d' k (f (k + 1) z)) :
    ∀ {k : ℕ} {z : C k}, z ∈ relCycles d T S k → f k z ∈ relCycles d' T' S' k
  | 0, _, h => hT 0 _ h
  | k + 1, z, h => ⟨hT _ _ h.1, by
      show d' k (f (k + 1) z) ∈ S' k
      rw [← hf]; exact hS _ _ h.2⟩

/-- The map induced on homology by a chain map respecting the submodules. -/
def relMap (hT : ∀ k, ∀ z ∈ T k, f k z ∈ T' k) (hS : ∀ k, ∀ z ∈ S k, f k z ∈ S' k)
    (hf : ∀ k z, f k (d k z) = d' k (f (k + 1) z)) (k : ℕ) :
    RelHomology d T S k →ₛₗ[σ] RelHomology d' T' S' k :=
  Submodule.mapQ _ _ (((f k).comp (relCycles d T S k).subtype).codRestrict _
    fun z ↦ mapsTo_relCycles f hT hS hf z.2) (by
      intro z hz
      rw [← Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨w, hw, h⟩ := relClass_eq_zero.1 hz
      rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
      refine relClass_eq_zero.2 ⟨f (k + 1) w, hT _ _ hw, ?_⟩
      rw [← hf]
      simpa [← map_sub] using hS _ _ h)

/-- The induced map on the class of a cycle. -/
lemma relMap_relClass (hT : ∀ k, ∀ z ∈ T k, f k z ∈ T' k) (hS : ∀ k, ∀ z ∈ S k, f k z ∈ S' k)
    (hf : ∀ k z, f k (d k z) = d' k (f (k + 1) z)) (z : relCycles d T S k) :
    relMap f hT hS hf k (relClass d T S k z) =
      relClass d' T' S' k ⟨f k z, mapsTo_relCycles f hT hS hf z.2⟩ :=
  rfl

/-- A chain map that is surjective modulo the smaller submodules, and carries only their elements
into them, induces a bijection on homology. -/
theorem relMap_bijective (hT : ∀ k, ∀ z ∈ T k, f k z ∈ T' k) (hS : ∀ k, ∀ z ∈ S k, f k z ∈ S' k)
    (hf : ∀ k z, f k (d k z) = d' k (f (k + 1) z)) (hdT : ∀ k, ∀ z ∈ T (k + 1), d k z ∈ T k)
    (hdS : ∀ k, ∀ z ∈ S' (k + 1), d' k z ∈ S' k)
    (hlift : ∀ k, ∀ y ∈ T' k, ∃ x ∈ T k, f k x - y ∈ S' k)
    (hker : ∀ k, ∀ x ∈ T k, f k x ∈ S' k → x ∈ S k) (k : ℕ) :
    Function.Bijective (relMap f hT hS hf k) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := relClass_surjective a
    rw [relMap_relClass, relClass_eq_zero] at ha
    obtain ⟨w', hw', h⟩ := ha
    obtain ⟨w, hw, hww'⟩ := hlift _ w' hw'
    refine relClass_eq_zero.2 ⟨w, hw, hker k _ (sub_mem (mem_of_mem_relCycles hx) (hdT _ _ hw)) ?_⟩
    have := sub_mem h (hdS _ _ hww')
    rw [map_sub, ← hf] at this
    simpa [map_sub] using this
  · intro b
    obtain ⟨⟨y, hy⟩, rfl⟩ := relClass_surjective b
    obtain ⟨x, hx, hxy⟩ := hlift k y (mem_of_mem_relCycles hy)
    have hx' : x ∈ relCycles d T S k := by
      cases k with
      | zero => exact hx
      | succ k =>
        refine ⟨hx, hker k _ (hdT _ _ hx) ?_⟩
        have := add_mem (hdS _ _ hxy) (show d' k y ∈ S' k from hy.2)
        rwa [map_sub, sub_add_cancel, ← hf] at this
    refine ⟨relClass d T S k ⟨x, hx'⟩, ?_⟩
    rw [relMap_relClass]
    exact relClass_eq ⟨0, zero_mem _, by simpa using hxy⟩

end Map

/-- The map induced by inclusions of the submodules. -/
def relInclusion (hT : ∀ k, T k ≤ T₂ k) (hS : ∀ k, S k ≤ S₂ k) (k : ℕ) :
    RelHomology d T S k →ₗ[R] RelHomology d T₂ S₂ k :=
  relMap (fun _ ↦ LinearMap.id) (fun k _ h ↦ hT k h) (fun k _ h ↦ hS k h) (fun _ _ ↦ rfl) k

/-- The inclusion on the class of a cycle. -/
lemma relInclusion_relClass (hT : ∀ k, T k ≤ T₂ k) (hS : ∀ k, S k ≤ S₂ k)
    (z : relCycles d T S k) :
    relInclusion hT hS k (relClass d T S k z) = relClass d T₂ S₂ k
      ⟨z.1, mapsTo_relCycles (fun _ ↦ LinearMap.id) (fun k _ h ↦ hT k h) (fun k _ h ↦ hS k h)
        (fun _ _ ↦ rfl) z.2⟩ :=
  rfl

/-- An inclusion of pairs is bijective on homology when the larger module is spanned by the smaller
one and the larger submodule, and meets that submodule only in the smaller one. -/
theorem relInclusion_bijective (hT : ∀ k, T k ≤ T₂ k) (hS : ∀ k, S k ≤ S₂ k)
    (hdT : ∀ k, ∀ z ∈ T (k + 1), d k z ∈ T k) (hdS : ∀ k, ∀ z ∈ S₂ (k + 1), d k z ∈ S₂ k)
    (hsup : ∀ k, T₂ k ≤ T k ⊔ S₂ k) (hinf : ∀ k, T k ⊓ S₂ k ≤ S k) (k : ℕ) :
    Function.Bijective (relInclusion (d := d) hT hS k) :=
  relMap_bijective (σ := RingHom.id R) (fun _ ↦ LinearMap.id) (fun k _ h ↦ hT k h)
    (fun k _ h ↦ hS k h) (fun _ _ ↦ rfl) hdT hdS
    (fun k y hy ↦ by
      obtain ⟨x, hx, s, hs, rfl⟩ := Submodule.mem_sup.1 (hsup k hy)
      exact ⟨x, hx, by simpa using neg_mem hs⟩)
    (fun k _ hx hx' ↦ hinf k ⟨hx, hx'⟩) k

section Connecting

variable (hd : ∀ k z, d k (d (k + 1) z) = 0)
include hd

/-- The boundary of a cycle modulo `U` is a cycle of `U`, modulo anything. -/
lemma boundary_mem_relCycles (S : ∀ k, Submodule R (C k)) :
    ∀ {k : ℕ} {z : C (k + 1)}, z ∈ relCycles d T U (k + 1) → d k z ∈ relCycles d U S k
  | 0, _, h => h.2
  | k + 1, z, h => ⟨h.2, by show d k (d (k + 1) z) ∈ S k; rw [hd]; exact zero_mem _⟩

/-- The connecting map of a triple. -/
def relConnecting (T U S : ∀ k, Submodule R (C k)) (k : ℕ) :
    RelHomology d T U (k + 1) →ₗ[R] RelHomology d U S k :=
  Submodule.mapQ _ _ (((d k).comp (relCycles d T U (k + 1)).subtype).codRestrict _
    fun z ↦ boundary_mem_relCycles hd S z.2) (by
      intro z hz
      rw [← Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨w, -, h⟩ := relClass_eq_zero.1 hz
      rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
      refine relClass_eq_zero.2 ⟨_, h, ?_⟩
      simp [map_sub, hd])

/-- The connecting map on the class of a cycle. -/
lemma relConnecting_relClass (z : relCycles d T U (k + 1)) :
    relConnecting hd T U S k (relClass d T U (k + 1) z) =
      relClass d U S k ⟨d k z, boundary_mem_relCycles hd S z.2⟩ :=
  rfl

/-- Exactness at the homology of `U` modulo `S`. -/
theorem exact_connecting_inclusion (hSU : ∀ k, S k ≤ U k) (hUT : ∀ k, U k ≤ T k) (k : ℕ) :
    Function.Exact (relConnecting hd T U S k)
      (relInclusion (d := d) (S := S) hUT (fun _ ↦ le_rfl) k) := by
  intro a
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  rw [relInclusion_relClass, relClass_eq_zero]
  constructor
  · rintro ⟨w, hw, h⟩
    have hdw : d k w ∈ U k := by
      have := sub_mem (mem_of_mem_relCycles hz) (hSU _ (show z - d k w ∈ S k from h))
      rwa [sub_sub_cancel] at this
    refine ⟨relClass d T U (k + 1) ⟨w, hw, hdw⟩, ?_⟩
    rw [relConnecting_relClass]
    refine relClass_eq ⟨0, zero_mem _, ?_⟩
    simpa using neg_mem h
  · rintro ⟨b, hb⟩
    obtain ⟨⟨v, hv⟩, rfl⟩ := relClass_surjective b
    rw [relConnecting_relClass, ← sub_eq_zero, ← map_sub, relClass_eq_zero] at hb
    obtain ⟨w, hw, h⟩ := hb
    refine ⟨v - w, sub_mem (mem_of_mem_relCycles hv) (hUT _ hw), ?_⟩
    have h' : d k v - z - d k w ∈ S k := h
    show z - d k (v - w) ∈ S k
    rw [map_sub, ← neg_mem_iff]
    convert h' using 1
    abel

/-- Exactness at the homology of `T` modulo `S`. -/
theorem exact_inclusion_projection (hSU : ∀ k, S k ≤ U k) (hUT : ∀ k, U k ≤ T k) (k : ℕ) :
    Function.Exact (relInclusion (d := d) (S := S) hUT (fun _ ↦ le_rfl) k)
      (relInclusion (d := d) (T := T) (fun _ ↦ le_rfl) hSU k) := by
  intro a
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  rw [relInclusion_relClass, relClass_eq_zero]
  constructor
  · rintro ⟨w, hw, h⟩
    have hu : z - d k w ∈ relCycles d U S k := by
      cases k with
      | zero => exact h
      | succ k =>
        refine ⟨h, ?_⟩
        show d k (z - d (k + 1) w) ∈ S k
        rw [map_sub, hd, sub_zero]
        exact hz.2
    refine ⟨relClass d U S k ⟨_, hu⟩, ?_⟩
    rw [relInclusion_relClass]
    exact relClass_eq ⟨-w, neg_mem hw, by simp⟩
  · rintro ⟨b, hb⟩
    obtain ⟨⟨u, hu⟩, rfl⟩ := relClass_surjective b
    rw [relInclusion_relClass, ← sub_eq_zero, ← map_sub, relClass_eq_zero] at hb
    obtain ⟨w, hw, h⟩ := hb
    refine ⟨-w, neg_mem hw, ?_⟩
    have h' : u - z - d k w ∈ S k := h
    have := sub_mem (mem_of_mem_relCycles hu) (hSU _ h')
    show z - d k (-w) ∈ U k
    convert this using 1
    simp only [map_neg]
    abel

/-- Exactness at the homology of `T` modulo `U`. -/
theorem exact_projection_connecting (hSU : ∀ k, S k ≤ U k) (hUT : ∀ k, U k ≤ T k) (k : ℕ) :
    Function.Exact (relInclusion (d := d) (T := T) (fun _ ↦ le_rfl) hSU (k + 1))
      (relConnecting hd T U S k) := by
  intro a
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  rw [relConnecting_relClass, relClass_eq_zero]
  constructor
  · rintro ⟨u, hu, h⟩
    have hzu : z - u ∈ relCycles d T S (k + 1) := by
      refine ⟨sub_mem hz.1 (hUT _ hu), ?_⟩
      show d k (z - u) ∈ S k
      rw [map_sub]
      exact h
    refine ⟨relClass d T S (k + 1) ⟨_, hzu⟩, ?_⟩
    rw [relInclusion_relClass]
    refine relClass_eq ⟨0, zero_mem _, ?_⟩
    simpa using neg_mem hu
  · rintro ⟨b, hb⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := relClass_surjective b
    rw [relInclusion_relClass, ← sub_eq_zero, ← map_sub, relClass_eq_zero] at hb
    obtain ⟨w, -, h⟩ := hb
    have h' : x - z - d (k + 1) w ∈ U (k + 1) := h
    refine ⟨_, neg_mem h', ?_⟩
    show d k z - d k (-(x - z - d (k + 1) w)) ∈ S k
    simp only [map_neg, map_sub, hd, sub_zero, sub_neg_eq_add, add_sub_cancel]
    exact hx.2

end Connecting

end Canon
