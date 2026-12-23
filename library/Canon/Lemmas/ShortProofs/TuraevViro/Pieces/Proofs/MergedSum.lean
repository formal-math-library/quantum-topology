/-
The disjoint union of two triangulations with full ends, merged with outgoing vertices first.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Sum
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# Merged disjoint unions of triangulations with full ends

When in each of two triangulations with full ends the outgoing end comes before the incoming one,
their disjoint union, renumbered by the merge in which the vertices before the first incoming
one of either part come first, is a triangulation with full ends of the disjoint union in which
again the outgoing end comes before the incoming one.

## Main definitions

* `ShortProofs.TuraevViro.incomingKey`: whether an incoming vertex comes up to a vertex.

## Main results

* `ShortProofs.TuraevViro.exists_mergedSum`: the merged disjoint union.
-/

open Set Function DefectTQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open _root_.TuraevViro

variable {m : ℕ} {M N M' N' : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {W' : BordismB M' N'} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier}

open Classical in
/-- The key of a vertex is one when an incoming vertex comes up to it, and zero before. -/
def incomingKey (A : FullEndsTriangulation W T₀ T₁) (x : Fin A.T.numVertices) : ℕ :=
  if ∃ v, A.ι₀ v ≤ x then 1 else 0

/-- The key increases. -/
theorem incomingKey_monotone (A : FullEndsTriangulation W T₀ T₁) : Monotone (incomingKey A) :=
  fun x y hxy => by
    classical
    by_cases h : ∃ v, A.ι₀ v ≤ x
    · rw [incomingKey, incomingKey, if_pos h,
        if_pos (h.imp fun v hv => hv.trans hxy)]
    · rw [incomingKey, if_neg h]
      exact Nat.zero_le _

/-- The key of an incoming vertex is one. -/
theorem incomingKey_ι₀ (A : FullEndsTriangulation W T₀ T₁) (v : Fin T₀.numVertices) :
    incomingKey A (A.ι₀ v) = 1 := by
  rw [incomingKey, if_pos ⟨v, le_rfl⟩]

/-- The key of an outgoing vertex is zero, when these come first. -/
theorem incomingKey_ι₁ (A : FullEndsTriangulation W T₀ T₁) (hA : ∀ a b, A.ι₁ a < A.ι₀ b)
    (v : Fin T₁.numVertices) : incomingKey A (A.ι₁ v) = 0 := by
  rw [incomingKey, if_neg fun ⟨b, hb⟩ => (hA v b).not_ge hb]

/-- **The merged disjoint union**: a triangulation with full ends of the disjoint union which is
the union of the two on the vertices merged by their keys, with the outgoing end first. -/
theorem exists_mergedSum (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation W' T₀' T₁') (hA : ∀ a b, A.ι₁ a < A.ι₀ b)
    (hB : ∀ a b, B.ι₁ a < B.ι₀ b) :
    ∃ (C : FullEndsTriangulation (W.sum W') (T₀.sum T₀') (T₁.sum T₁'))
      (f : Fin A.T.numVertices → Fin C.T.numVertices)
      (g : Fin B.T.numVertices → Fin C.T.numVertices),
      IsSumTriangulation C.T A.T B.T (Homeomorph.refl _) f g ∧
        (∀ a, C.ι₀ (inlV a) = f (A.ι₀ a)) ∧ (∀ b, C.ι₀ (inrV b) = g (B.ι₀ b)) ∧
        (∀ a, C.ι₁ (inlV a) = f (A.ι₁ a)) ∧ (∀ b, C.ι₁ (inrV b) = g (B.ι₁ b)) ∧
        (∀ x y, f x < g y ↔ incomingKey A x ≤ incomingKey B y) ∧
        ∀ a b, C.ι₁ a < C.ι₀ b := by
  obtain ⟨f, g, hf, hg, hne, hcov, hord⟩ :=
    exists_merge (incomingKey_monotone A) (incomingKey_monotone B)
  have hgf : ∀ x y, g y < f x ↔ incomingKey B y < incomingKey A x := fun x y => by
    rw [← not_le (a := incomingKey A x), ← hord]
    exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) (hne x y).symm⟩
  let σ' : Fin (A.T.numVertices + B.T.numVertices) → Fin (A.T.numVertices + B.T.numVertices) :=
    Fin.addCases f g
  have hσs : Surjective σ' := fun w => by
    rcases hcov w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Fin.castAdd _ x, Fin.addCases_left x⟩
    · exact ⟨Fin.natAdd _ y, Fin.addCases_right y⟩
  let σ : Fin (A.sum B).T.numVertices ≃ Fin (A.T.numVertices + B.T.numVertices) :=
    Equiv.ofBijective σ' (Finite.surjective_iff_bijective.1 hσs)
  have hl : ∀ x, σ (inlV x) = f x := fun x => by
    show σ' (Fin.castAdd _ x) = f x
    exact Fin.addCases_left x
  have hr : ∀ y, σ (inrV y) = g y := fun y => by
    show σ' (Fin.natAdd _ y) = g y
    exact Fin.addCases_right y
  have h0l : ∀ a, σ ((A.sum B).ι₀ (inlV a)) = f (A.ι₀ a) := fun a =>
    (congrArg σ (sumCasesV_inlV _ _ a)).trans (hl _)
  have h0r : ∀ b, σ ((A.sum B).ι₀ (inrV b)) = g (B.ι₀ b) := fun b =>
    (congrArg σ (sumCasesV_inrV _ _ b)).trans (hr _)
  have h1l : ∀ a, σ ((A.sum B).ι₁ (inlV a)) = f (A.ι₁ a) := fun a =>
    (congrArg σ (sumCasesV_inlV _ _ a)).trans (hl _)
  have h1r : ∀ b, σ ((A.sum B).ι₁ (inrV b)) = g (B.ι₁ b) := fun b =>
    (congrArg σ (sumCasesV_inrV _ _ b)).trans (hr _)
  have hσ₀ : StrictMono fun v => σ ((A.sum B).ι₀ v) := fun u v huv => by
    rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV v with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [h0l]
      exact hf (A.strictMono₀ (strictMono_inlV.lt_iff_lt.1 huv))
    · simp only [h0l, h0r]
      rw [hord, incomingKey_ι₀, incomingKey_ι₀]
    · exact absurd huv (inlV_lt_inrV b a).asymm
    · simp only [h0r]
      exact hg (B.strictMono₀ (strictMono_inrV.lt_iff_lt.1 huv))
  have hσ₁ : StrictMono fun v => σ ((A.sum B).ι₁ v) := fun u v huv => by
    rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV v with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [h1l]
      exact hf (A.strictMono₁ (strictMono_inlV.lt_iff_lt.1 huv))
    · simp only [h1l, h1r]
      rw [hord, incomingKey_ι₁ A hA, incomingKey_ι₁ B hB]
    · exact absurd huv (inlV_lt_inrV b a).asymm
    · simp only [h1r]
      exact hg (B.strictMono₁ (strictMono_inrV.lt_iff_lt.1 huv))
  refine ⟨(A.sum B).transport (Diffeomorph.refl _ _ _) (EndIso.refl _ fun _ => rfl)
    (EndIso.refl _ fun _ => rfl) (fun _ => rfl) (fun _ => rfl) σ hσ₀ hσ₁, f, g,
    ⟨hf, hg, hne, hcov, fun s => ⟨fun hs => ?_, ?_⟩, fun x hx hy => ?_, fun x hx hy => ?_⟩,
    h0l, h0r, h1l, h1r, hord, fun u v => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces (A.sum B).T σ hs
    rcases mem_sum_faces.1 ht with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
    · exact Or.inl ⟨r, hr', (Finset.image_congr fun x _ => (hl x).symm).trans
        Finset.image_image.symm⟩
    · exact Or.inr ⟨r, hr', (Finset.image_congr fun x _ => (hr x).symm).trans
        Finset.image_image.symm⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have e : (t.image inlV).image σ = t.image f :=
        Finset.image_image.trans (Finset.image_congr fun x _ => hl x)
      exact e ▸ (mem_reindex_faces (A.sum B).T σ).2 (image_inlV_mem.2 ht)
    · have e : (t.image inrV).image σ = t.image g :=
        Finset.image_image.trans (Finset.image_congr fun x _ => hr x)
      exact e ▸ (mem_reindex_faces (A.sum B).T σ).2 (image_inrV_mem.2 ht)
  · exact sum_apply_inlV ⟨_, hx⟩ ⟨_, comp_mem (A.sum B).T σ ⟨_, hy⟩⟩ fun v =>
      (congrArg (fun z => (stdSimplex.map f x : Fin _ → ℝ) z) (hl v)).trans
        (map_coordinate hf.injective x v)
  · exact sum_apply_inrV ⟨_, hx⟩ ⟨_, comp_mem (A.sum B).T σ ⟨_, hy⟩⟩ fun v =>
      (congrArg (fun z => (stdSimplex.map g x : Fin _ → ℝ) z) (hr v)).trans
        (map_coordinate hg.injective x v)
  · show σ ((A.sum B).ι₁ u) < σ ((A.sum B).ι₀ v)
    rcases exists_inlV_or_inrV u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases exists_inlV_or_inrV v with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [h1l, h0l]
      exact hf (hA a b)
    · rw [h1l, h0r, hord, incomingKey_ι₁ A hA, incomingKey_ι₀]
      exact Nat.zero_le _
    · rw [h1r, h0l, hgf, incomingKey_ι₁ B hB, incomingKey_ι₀]
      exact Nat.one_pos
    · rw [h1r, h0r]
      exact hg (hB a b)

end ShortProofs.TuraevViro
