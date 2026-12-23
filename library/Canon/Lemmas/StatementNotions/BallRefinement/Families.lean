import Canon.Lemmas.StatementNotions.PLTopology.Decompositions
import Canon.Lemmas.StatementNotions.BallRefinement.Fibres

/-!
# Fibres of gluing decompositions

In a gluing decomposition of a manifold `W` finitely many boundary points of the parts lie over each
point of `W`, or one interior point.

## Main results

* `PLTopology.IsDecomposition.eq_of_apply_eq`: an interior point is alone in its fibre.
* `PLTopology.IsDecomposition.mem_range_incl_iff`: points that are alone in their fibres.
* `PLTopology.IsDecomposition.finite_fibre`: the fibres are finite.
-/

open Set Topology PLBlob

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-- The fibres of a gluing decomposition are finite. -/
theorem finite_preimage_proj : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W) (w : W),
    (h.proj ⁻¹' {w}).Finite
  | _, _, _, .homeo e, w => (finite_singleton w).preimage (EquivLike.injective e).injOn
  | _, X, _, .glue g h, w => by
    have hg (z) : (g.proj ⁻¹' {z}).Finite := by
      obtain ⟨x, rfl⟩ := g.proj_surjective z
      have h1 : {p | X.incl (g.fst p) = x}.Subsingleton := fun p hp q hq =>
        g.fst_injective (X.incl_injective (hp.trans hq.symm))
      have h2 : {p | X.incl (g.snd p) = x}.Subsingleton := fun p hp q hq =>
        g.snd_injective (X.incl_injective (hp.trans hq.symm))
      refine (((finite_singleton x).union (h1.finite.image (X.incl ∘ g.snd))).union
        (h2.finite.image (X.incl ∘ g.fst))).subset fun y hy => ?_
      obtain h | ⟨p, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := (g.proj_eq_iff x y).1 hy.symm
      exacts [.inl (.inl h.symm), .inl (.inr ⟨p, h.symm, rfl⟩), .inr ⟨p, h.symm, rfl⟩]
    exact (finite_preimage_proj h w).preimage' fun z _ => hg z

/-- The boundary of a member of a disjoint union. -/
theorem IsDisjointUnion.mem_range_incl_iff {ι : Type*} [Finite ι] {X : ι → Manifold (k + 1)}
    {Z : Manifold (k + 1)} {i : ∀ a, X a → Z} (h : IsDisjointUnion i) {a : ι} {x : X a} :
    i a x ∈ range Z.incl ↔ x ∈ range (X a).incl := by
  rw [Manifold.mem_range_incl_iff, Manifold.mem_range_incl_iff]
  exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := k + 1)
    ⟨((h.isPL a).continuous.isClosedEmbedding (h.injective a)).isEmbedding, h.isOpen_range a⟩ x)

namespace IsDecomposition

variable {ι : Type*} {X : ι → Manifold k} {W : Manifold k} {p : ∀ a, X a → W}

theorem isPL (hp : IsDecomposition p) (a : ι) : IsPL (p a) := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  exact (funext (hs a) : s.proj ∘ i a = p a) ▸ s.isPL_proj.comp (hi.isPL a)

theorem exists_eq (hp : IsDecomposition p) (w : W) : ∃ a x, p a x = w := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  obtain ⟨z, rfl⟩ := s.proj_surjective w
  obtain ⟨a, x, rfl⟩ := hi.exists_eq z
  exact ⟨a, x, (hs a x).symm⟩

/-- The fibres of a decomposition are finite. -/
theorem finite_preimage (hp : IsDecomposition p) (a : ι) (w : W) : (p a ⁻¹' {w}).Finite := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  refine ((finite_preimage_proj s w).preimage (hi.injective a).injOn).subset fun x hx => ?_
  exact (hs a x).trans hx

/-- An interior point of a part is not identified with another point. -/
theorem eq_of_apply_eq [Finite ι] {X : ι → Manifold (k + 1)} {W : Manifold (k + 1)}
    {p : ∀ a, X a → W} (hp : IsDecomposition p) {a b : ι} {x : X a} {y : X b}
    (hx : x ∉ range (X a).incl) (h : p a x = p b y) : (⟨a, x⟩ : Σ a, X a) = ⟨b, y⟩ := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  rw [← hs, ← hs] at h
  exact hi.eq_of_apply_eq (s.eq_of_proj_eq (fun hz => hx (hi.mem_range_incl_iff.1 hz)) h)

/-- A point that is not identified with another one lies in the boundary exactly if it lies in the
boundary of its part. -/
theorem mem_range_incl_iff [Finite ι] {X : ι → Manifold (k + 1)} {W : Manifold (k + 1)}
    {p : ∀ a, X a → W} (hp : IsDecomposition p) {a : ι} {x : X a}
    (h : ∀ b y, p a x = p b y → (⟨a, x⟩ : Σ a, X a) = ⟨b, y⟩) :
    p a x ∈ range W.incl ↔ x ∈ range (X a).incl := by
  obtain ⟨Z, i, s, hi, hs⟩ := hp
  rw [← hi.mem_range_incl_iff, ← hs]
  refine s.mem_range_incl_iff fun z hz => ?_
  obtain ⟨b, y, rfl⟩ := hi.exists_eq z
  rw [hs, hs] at hz
  exact congrArg (fun c : Σ a, X a => i c.1 c.2) (h b y hz)

end IsDecomposition

end PLTopology

end
