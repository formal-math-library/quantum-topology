/-
Three pieces of four-space glued round a corner.
-/
import Canon.Lemmas.Manifold.OpenPartGluing
import Canon.Lemmas.Trisection.Proofs.Existence.Fan

/-!
# Three pieces of four-space glued round a corner

Each of three compact subsets of `ℝ⁴` has a boundary cut in two along a surface `S`.  The second
half of the boundary of each is glued to the first half of the boundary of the next, so that the
three meet along `S`.

## Main definitions

* `Trisection.CornerSystem`: the pieces with the maps which glue them.
* `Trisection.CornerSystem.tube`: the surface thickened by the whole plane.

## Main result

* `Trisection.CornerSystem.name_eq_tube`: where the pieces are glued to this thickened surface.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]

/-- Three pieces of `ℝ⁴` whose boundaries are cut along the surface `S`, and the maps which glue
thickenings of the parts of the boundaries. -/
structure CornerSystem (oS : Manifold.Orientation (𝓡 2) S) where
  /-- The pieces. -/
  P : Fin 3 → Set E4
  /-- The thickened first half of the boundary of a piece. -/
  K : Fin 3 → Set E4
  /-- The thickened second half of the boundary of a piece. -/
  K' : Fin 3 → Set E4
  /-- The map which glues the second half to the first half of the next piece. -/
  f : Fin 3 → E4 → E4
  /-- The thickened surface. -/
  E : Fin 3 → S × E2 → E4
  /-- The pieces are compact. -/
  isCompact : ∀ c, IsCompact (P c)
  /-- The first half is thickened. -/
  isOpen_K : ∀ c, IsOpen (K c)
  /-- The second half is thickened. -/
  isOpen_K' : ∀ c, IsOpen (K' c)
  /-- The halves have no common points. -/
  disjoint : ∀ c, Disjoint (K c) (K' c)
  /-- No two points of the second half have one place in the next piece. -/
  injOn : ∀ c, InjOn (f c) (K' c)
  /-- The second half is glued to the whole first half of the next piece. -/
  image_eq : ∀ c, f c '' K' c = K (c + 1)
  /-- The gluing map turns the outside into the inside. -/
  mem_iff : ∀ c, ∀ q ∈ K' c, f c q ∈ P (c + 1) ↔ q ∉ interior (P c)
  /-- The gluing map turns the inside into the outside. -/
  mem_interior_iff : ∀ c, ∀ q ∈ K' c, f c q ∈ interior (P (c + 1)) ↔ q ∉ P c
  /-- The gluing map is smooth. -/
  isLocalDiffeomorphAt : ∀ c, ∀ q ∈ K' c, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (f c) q
  /-- The gluing map preserves orientation. -/
  preservesAt : ∀ c, ∀ q ∈ K' c,
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) (f c) q
  /-- The thickened surface is embedded. -/
  injective : ∀ c, Injective (E c)
  /-- The thickened surface is smooth. -/
  isLocalDiffeomorph : ∀ c, IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (E c)
  /-- The thickened surface is positive. -/
  preserves : ∀ c,
    (oS.prod (Manifold.Orientation.euclidean 2)).Preserves (Manifold.Orientation.euclidean 4) (E c)
  /-- The piece is the upper half plane of the thickened surface. -/
  E_mem : ∀ c x v, E c (x, v) ∈ P c ↔ 0 ≤ v 1
  /-- The first half is to the right. -/
  E_mem_K : ∀ c x v, E c (x, v) ∈ K c ↔ 0 < v 0
  /-- The second half is to the left. -/
  E_mem_K' : ∀ c x v, E c (x, v) ∈ K' c ↔ v 0 < 0
  /-- The thickened surfaces are glued by half a turn. -/
  f_E : ∀ c x v, v 0 < 0 → f c (E c (x, v)) = E (c + 1) (x, -v)
  /-- The halves and the surface are the whole boundary. -/
  frontier_subset : ∀ c, frontier (P c) ⊆ K c ∪ K' c ∪ range fun x => E c (x, 0)

namespace CornerSystem

variable {oS : Manifold.Orientation (𝓡 2) S} (G : CornerSystem oS)

/-- Two points of the pieces and their thickenings are glued. -/
def Glued (a b : Fin 3 × E4) : Prop :=
  a = b ∨ (a.2 ∈ G.K' a.1 ∧ b = (a.1 + 1, G.f a.1 a.2)) ∨
    (b.2 ∈ G.K' b.1 ∧ a = (b.1 + 1, G.f b.1 b.2)) ∨
    ∃ x, a.2 = G.E a.1 (x, 0) ∧ b.2 = G.E b.1 (x, 0)

variable {G}

/-- The gluing map takes the second half of the boundary to the first half of the next one. -/
theorem f_mem (c : Fin 3) {q : E4} (hq : q ∈ G.K' c) : G.f c q ∈ G.K (c + 1) :=
  G.image_eq c ▸ mem_image_of_mem _ hq

/-- The surface is not in the first half of the boundary. -/
theorem notMem_K {c : Fin 3} {x : S} : G.E c (x, 0) ∉ G.K c := by simp [G.E_mem_K]

/-- The surface is not in the second half of the boundary. -/
theorem notMem_K' {c : Fin 3} {x : S} : G.E c (x, 0) ∉ G.K' c := by simp [G.E_mem_K']

/-- Being glued is symmetric. -/
theorem Glued.symm {a b : Fin 3 × E4} (h : G.Glued a b) : G.Glued b a := by
  obtain h | h | h | ⟨x, h, h'⟩ := h
  · exact .inl h.symm
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ⟨x, h', h⟩))

/-- Being glued is transitive. -/
theorem Glued.trans {a b d : Fin 3 × E4} (h : G.Glued a b) (h' : G.Glued b d) : G.Glued a d := by
  obtain rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, h1, h2⟩ := h
  · exact h'
  · obtain rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨x', h1', h2'⟩ := h'
    · exact .inr (.inl ⟨h1, h2⟩)
    · subst h2
      exact absurd h1' (disjoint_left.1 (G.disjoint _) (f_mem _ h1))
    · obtain ⟨a1, a2⟩ := a
      obtain ⟨d1, d2⟩ := d
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (h2.symm.trans h2')
      obtain rfl : a1 = d1 := add_right_cancel h3
      exact .inl (Prod.ext rfl (G.injOn _ h1 h1' h4))
    · subst h2
      have h3 : G.f a.1 a.2 = G.E (a.1 + 1) (x', 0) := h1'
      exact absurd (h3 ▸ f_mem _ h1) notMem_K
  · obtain rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨x', h1', h2'⟩ := h'
    · exact .inr (.inr (.inl ⟨h1, h2⟩))
    · exact .inl (h2.trans h2'.symm)
    · subst h2'
      exact absurd h1 (disjoint_left.1 (G.disjoint _) (f_mem _ h1'))
    · exact absurd (h1' ▸ h1) notMem_K'
  · obtain rfl | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨x', h1', h2'⟩ := h'
    · exact .inr (.inr (.inr ⟨x, h1, h2⟩))
    · exact absurd (h2 ▸ h1') notMem_K'
    · subst h2'
      have h3 : G.f d.1 d.2 = G.E (d.1 + 1) (x, 0) := h2
      exact absurd (h3 ▸ f_mem _ h1') notMem_K
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (G.injective _ (h2.symm.trans h1'))
      exact .inr (.inr (.inr ⟨x, h1, h2'⟩))

variable (G)

/-- The gluing of the three pieces and their thickenings. -/
def setoid : Setoid (Fin 3 × E4) where
  r := G.Glued
  iseqv := ⟨fun _ => .inl rfl, Glued.symm, Glued.trans⟩

/-- The class of a point of the thickened piece `c`. -/
def name (c : Fin 3) (q : E4) : Quotient G.setoid := Quotient.mk _ (c, q)

variable {G}

/-- Two points have one class exactly when they are glued. -/
theorem name_eq {c c' : Fin 3} {q q' : E4} : G.name c q = G.name c' q' ↔ G.Glued (c, q) (c', q') :=
  Quotient.eq

/-- Two of the three pieces are equal or successive. -/
theorem eq_or_eq_succ (c c' : Fin 3) : c = c' ∨ c' = c + 1 ∨ c = c' + 1 := by
  revert c c'
  decide

/-- Points of the thickened surface with the same place in the opened plane are glued. -/
theorem glued_of_fan_eq {c c' : Fin 3} {v v' : E2} (x : S) (hv : v ∈ slit ∨ v = 0)
    (hv' : v' ∈ slit ∨ v' = 0) (h : fan c v = fan c' v') :
    G.Glued (c, G.E c (x, v)) (c', G.E c' (x, v')) := by
  have hn : ‖v‖ = ‖v'‖ := by rw [← norm_fan c, h, norm_fan]
  obtain hv | rfl := hv
  · obtain hv' | rfl := hv'
    · obtain rfl | rfl | rfl := eq_or_eq_succ c c'
      · rw [fan_injective c h]
        exact .inl rfl
      · obtain ⟨h0, rfl⟩ := eq_neg_of_fan_eq c hv hv' h
        exact .inr (.inl ⟨(G.E_mem_K' ..).2 h0, by rw [G.f_E _ _ _ h0]⟩)
      · obtain ⟨h0, rfl⟩ := eq_neg_of_fan_eq c' hv' hv h.symm
        exact .inr (.inr (.inl ⟨(G.E_mem_K' ..).2 h0, by rw [G.f_E _ _ _ h0]⟩))
    · rw [norm_eq_zero.1 (hn.trans norm_zero)]
      exact .inr (.inr (.inr ⟨x, rfl, rfl⟩))
  · rw [norm_eq_zero.1 (hn.symm.trans norm_zero)]
    exact .inr (.inr (.inr ⟨x, rfl, rfl⟩))

/-- The three thickenings of the surface, opened to the plane, fit together. -/
theorem exists_tube (G : CornerSystem oS) : ∃ t : S × E2 → Quotient G.setoid,
    ∀ c x v, v ∈ slit ∨ v = 0 → t (x, fan c v) = G.name c (G.E c (x, v)) := by
  choose c v hv h using exists_fan_eq
  exact ⟨fun a => G.name (c a.2) (G.E (c a.2) (a.1, v a.2)), fun c' x v' hv' => name_eq.2 <|
    glued_of_fan_eq x (mem_slit_or_eq_zero (hv _)) hv' (h _)⟩

variable (G)

/-- The class of a point of the thickened surface, which is opened to the whole plane. -/
def tube : S × E2 → Quotient G.setoid := (exists_tube G).choose

variable {G}

/-- The opened thickened surface over a sector. -/
theorem tube_fan {c : Fin 3} {x : S} {v : E2} (hv : v ∈ slit ∨ v = 0) :
    G.tube (x, fan c v) = G.name c (G.E c (x, v)) :=
  (exists_tube G).choose_spec c x v hv

variable (G)

/-- The part of `ℝ⁴` which is glued to the other pieces outside the corner. -/
def U (c : Fin 3) : Set E4 := interior (G.P c) ∪ G.K c ∪ G.K' c

variable {G}

/-- The thickened surface meets the interior of a piece in the open half plane. -/
theorem E_mem_interior {c : Fin 3} {x : S} {v : E2} :
    G.E c (x, v) ∈ interior (G.P c) ↔ 0 < v 1 := by
  have h1 : IsOpenMap fun a : S × E2 => a.2 1 :=
    ((EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).isOpenMap fun r => ⟨!₂[0, r], by simp⟩).comp isOpenMap_snd
  have h2 : G.E c ⁻¹' G.P c = (fun a : S × E2 => a.2 1) ⁻¹' Ici 0 :=
    Set.ext fun a => G.E_mem c a.1 a.2
  rw [← mem_preimage, (G.isLocalDiffeomorph c).isOpenMap.preimage_interior_eq_interior_preimage
    (G.isLocalDiffeomorph c).contMDiff.continuous, h2,
    ← h1.preimage_interior_eq_interior_preimage (by fun_prop), interior_Ici]
  rfl

/-- The thickened surface meets the part outside the corner off the negative vertical axis. -/
theorem E_mem_U {c : Fin 3} {x : S} {v : E2} : G.E c (x, v) ∈ G.U c ↔ v ∈ slit := by
  rw [U, mem_union, mem_union, E_mem_interior, G.E_mem_K, G.E_mem_K', slit, mem_ofPred_eq,
    ne_iff_lt_or_gt]
  tauto

/-- A point of a thickened piece outside the corner is glued to the opened thickened surface only
where this surface is opened. -/
theorem name_eq_tube {c : Fin 3} {q : E4} (hq : q ∈ G.U c) {x : S} {w : E2} :
    G.name c q = G.tube (x, w) ↔ ∃ v ∈ slit, G.E c (x, v) = q ∧ fan c v = w := by
  constructor
  · intro h
    obtain ⟨c', v, hv, rfl⟩ := exists_fan_eq w
    rw [tube_fan (mem_slit_or_eq_zero hv), name_eq] at h
    obtain h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x', h1, h2⟩ := h
    · obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h
      have h3 : q = G.E c (x, v) := h3
      exact ⟨v, E_mem_U.1 (h3 ▸ hq), h3.symm, rfl⟩
    · obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h2
      have h3 : G.E (c + 1) (x, v) = G.f c q := h3
      have h4 : (-v) 0 < 0 := by simpa using (G.E_mem_K ..).1 (h3 ▸ f_mem c h1)
      refine ⟨-v, mem_slit_of_neg h4, G.injOn c ((G.E_mem_K' ..).2 h4) h1 ?_, ?_⟩
      · rw [G.f_E _ _ _ h4, neg_neg, h3]
      · rw [← fan_neg c h4, neg_neg]
    · obtain ⟨rfl, h3⟩ := Prod.ext_iff.1 h2
      have h4 : v 0 < 0 := (G.E_mem_K' ..).1 h1
      have h3 : q = G.f c' (G.E c' (x, v)) := h3
      rw [G.f_E _ _ _ h4] at h3
      exact ⟨-v, E_mem_U.1 (h3 ▸ hq), h3.symm, fan_neg c' h4⟩
    · have h1 : q = G.E c (x', 0) := h1
      have h3 := E_mem_U.1 (h1 ▸ hq)
      simp [slit] at h3
  · rintro ⟨v, hv, rfl, rfl⟩
    exact (tube_fan (.inl hv)).symm

end CornerSystem

end Trisection
