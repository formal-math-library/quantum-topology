/-
The piece coordinates of vertex links.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique

/-!
# Coordinates of vertex links

The link of a vertex `v` has one triangle at each corner at `v` and nothing else
(`TetrahedralGluing.IsVertexLink.hasPieceCoordinates`).  These coordinates solve the matching
equations whether or not the link is realised (`TetrahedralGluing.arcSum_linkCoordinates`).
-/

open Set

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

open scoped Classical in
/-- The coordinates of the link of `v`: a triangle at each corner at `v`. -/
noncomputable def linkCoordinates (v : g.space) (p : τ × Fin 10) : ℕ :=
  if h : p.2.val < 4 then if g.vertex p.1 ⟨p.2.val, h⟩ = v then 1 else 0 else 0

/-- A triangle at the corner `a` is of the type numbered `a`. -/
theorem isPieceOfType_corner (a : Fin 4) :
    IsPieceOfType (a.castLE (by norm_num)) = IsDiscSeparating {a} := by
  fin_cases a <;> rfl

/-- A vertex link has the link coordinates. -/
theorem IsVertexLink.hasPieceCoordinates {v : g.space} {S : Set g.space}
    (h : g.IsVertexLink v S) : g.HasPieceCoordinates S (g.linkCoordinates v) := by
  classical
  intro t
  obtain ⟨D, hD, hD0, hdisj, hpart⟩ := h.2 t
  have hk : ∀ p : Σ k : Fin 10, Fin (g.linkCoordinates v (t, k)),
      ∃ hk : p.1.val < 4, g.vertex t ⟨p.1.val, hk⟩ = v := by
    rintro ⟨k, i⟩
    have hi : 0 < g.linkCoordinates v (t, k) := i.pos
    simp only [linkCoordinates] at hi
    by_cases h4 : k.val < 4
    · rw [dif_pos h4] at hi
      split_ifs at hi with hv
      · exact ⟨h4, hv⟩
      · omega
    · rw [dif_neg h4] at hi
      omega
  have hone : ∀ k, g.linkCoordinates v (t, k) ≤ 1 := fun k => by
    simp only [linkCoordinates]
    split_ifs <;> omega
  refine ⟨fun p => D ⟨p.1.val, (hk p).1⟩, fun p => ?_, ?_, ?_⟩
  · obtain ⟨h4, hv⟩ := hk p
    have := hD ⟨p.1.val, h4⟩ hv
    rwa [← isPieceOfType_corner] at this
  · rintro ⟨k, i⟩ ⟨l, j⟩ hne
    refine hdisj fun e => hne ?_
    obtain rfl : k = l := Fin.ext (congrArg (fun c : Fin 4 => c.val) e :)
    exact congrArg (Sigma.mk k) (Fin.ext (by have := hone k; omega))
  · rw [hpart]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a, hy⟩
      by_cases hv : g.vertex t a = v
      · exact ⟨⟨a.castLE (by norm_num), ⟨0, by simp [linkCoordinates, hv]⟩⟩, by simpa using hy⟩
      · simp [hD0 a hv] at hy
    · rintro ⟨p, hy⟩
      exact ⟨_, hy⟩

/-- A vertex link is a normal surface. -/
theorem IsVertexLink.isNormalSurface {v : g.space} {S : Set g.space}
    (h : g.IsVertexLink v S) : g.IsNormalSurface S := by
  intro t
  obtain ⟨D, hD, hD0, hdisj, hpart⟩ := h.2 t
  refine ⟨range D \ {∅}, (finite_range D).sdiff, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨a, rfl⟩, -⟩ _ ⟨⟨b, rfl⟩, -⟩ hne
    exact hdisj fun e => hne (e ▸ rfl)
  · rintro _ ⟨⟨a, rfl⟩, hne⟩
    exact (hD a (by_contra fun hv => hne (hD0 a hv))).isNormalDisc (Finset.singleton_nonempty a)
      (by fin_cases a <;> decide)
  · rw [hpart, sUnion_sdiff_singleton_empty, sUnion_range]

/-- Link coordinates leave one arc in a face around each of its corners at the vertex. -/
theorem arcSum_linkCoordinates_eq (v : g.space) (t : τ) (a b : Fin 4)
    [Decidable (g.vertex t b = v)] :
    arcSum (g.linkCoordinates v) (t, a) b = if a ≠ b ∧ g.vertex t b = v then 1 else 0 := by
  classical
  rw [arcSum, Finset.sum_eq_single (b.castLE (by norm_num))]
  · rcases eq_or_ne a b with rfl | hab
    · simp [arcNumber]
    · simp [arcNumber, linkCoordinates, hab]
  · intro k _ hk
    have hk' : k.val ≠ b.val := fun e => hk (Fin.ext e)
    simp only [arcNumber, linkCoordinates]
    split_ifs <;> simp_all
  · simp

/-- Link coordinates solve the matching equations. -/
theorem arcSum_linkCoordinates (v : g.space) (f : τ × Fin 4) (b : Fin 4) :
    arcSum (g.linkCoordinates v) f b =
      arcSum (g.linkCoordinates v) (g.partner f) (g.vertexMap f b) := by
  classical
  obtain ⟨t, a⟩ := f
  rw [arcSum_linkCoordinates_eq,
    show g.partner (t, a) = ((g.partner (t, a)).1, (g.partner (t, a)).2) from rfl,
    arcSum_linkCoordinates_eq]
  rcases eq_or_ne a b with rfl | hab
  · simp [g.vertexMap_self (t, a)]
  have hne : (g.partner (t, a)).2 ≠ g.vertexMap (t, a) b :=
    g.vertexMap_self (t, a) ▸ (g.vertexMap (t, a)).injective.ne hab
  have hv : g.vertex t b = g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) b) :=
    Quot.sound ⟨a, by simp [hab], rfl, fun c => by simp [Pi.single_apply]⟩
  simp [hab, hne, hv]

end TetrahedralGluing
