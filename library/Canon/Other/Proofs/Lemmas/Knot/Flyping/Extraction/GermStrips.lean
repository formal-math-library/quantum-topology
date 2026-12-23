import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermCells
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripAlong
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion

/-!
# The strips along the cells of a germ

The white and the black surface of the second cells of a germ are the two strips near the link of
the layout, so when the spokes have heights and sides as the layout needs, both run along it.

## Main results

* `Canon.periodic_stripSpokes`, `Canon.stripSpokes_shared`: the spokes close up, and the two
  strips share them at the shared nodes.
* `Canon.Flyping.IsGermCells.stripAlong`
-/

noncomputable section

namespace Canon

open Function in
/-- The spokes of strips close up when their fields and lengths do and their angles turn whole
times in a period. -/
theorem periodic_stripSpokes {ι : Type*} {N : ℕ} [NeZero N] {lam : ℝ}
    {n v : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {β ρ ℓ : ι → ℝ → ℝ}
    (hn : ∀ i, Periodic (n i) 1) (hv : ∀ i, Periodic (v i) 1)
    (hβ : ∀ i t, ∃ a : ℤ, β i (t + 1) = β i t + 2 * Real.pi * a)
    (hρ : ∀ i t, ∃ a : ℤ, ρ i (t + 1) = ρ i t + 2 * Real.pi * a) (hℓ : ∀ i, Periodic (ℓ i) 1)
    (c : Bool) (i : ι) : Periodic (stripSpokes N lam n v β ρ ℓ c i) (N : ℤ) := fun k => by
  have hN : ((k + (N : ℤ) : ℤ) : ℝ) / N = (k : ℝ) / N + 1 := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    push_cast
    field_simp
  obtain ⟨a, ha⟩ := hβ i ((k : ℝ) / N)
  obtain ⟨b, hb⟩ := hρ i ((k : ℝ) / N)
  have key : ∀ (x : ℝ) (j : ℤ) (u w : EuclideanSpace ℝ (Fin 3)),
      angleField u w (x + 2 * Real.pi * j) = angleField u w x := fun x j u w => by
    simp [angleField, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  simp only [stripSpokes, nodeSpokes, sampled, hN, hℓ i _, hn i _, hv i _, ha, hb]
  cases c
  · simp only [cond_false, key]
  · simp only [cond_true]
    rw [show β i (k / N) + 2 * Real.pi * a - (ρ i (k / N) + 2 * Real.pi * b) =
      β i (k / N) - ρ i (k / N) + 2 * Real.pi * ((a - b : ℤ) : ℝ) by push_cast; ring, key]

/-- At the nodes where the twist is whole turns the two strips share their spokes. -/
theorem stripSpokes_shared {ι : Type*} [Fintype ι] {N : ℕ} {lam : ℝ}
    {n v : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {β ρ ℓ : ι → ℝ → ℝ} {x : ι × Fin N}
    (hx : x ∈ sharedNodes N ρ) :
    stripSpokes N lam n v β ρ ℓ false x.1 (x.2 : ℕ) =
      stripSpokes N lam n v β ρ ℓ true x.1 (x.2 : ℕ) := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (Finset.mem_filter.1 hx).2
  have hρ : ρ x.1 ((x.2 : ℕ) / (N : ℝ)) = m * (2 * Real.pi) := by linarith
  simp [stripSpokes, nodeSpokes, sampled, angleField, hρ, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi]

end Canon

namespace Canon.Flyping.IsGermCells

open Set Function TriangleSurface PLDisc

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {h : D.IsAlternating}
  {hsph : (Frame.ofDiagram h).IsSpherical} {hred : (Frame.ofDiagram h).IsReduced}
  {C' : Type*} {F' : Frame C'} {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
  {Z : Finset (ι × Fin N)} {p : ι → ℤ → Space} {S : Bool → ι → ℤ → Space}
  {A : FrameCells (Frame.ofDiagram h) Space} {B : FrameCells F' Space}

open Classical in
/-- **The surfaces of germ cells run along the link**: the white one as the strip `true`, the
black one as the strip `false`. -/
theorem stripAlong (hAB : IsGermCells Z p S A B)
    (hA : (hP.layoutCells h hsph hred).IsImage id A) (hred' : F'.IsReduced) (hN : Even N)
    (hp : ∀ i, Periodic (p i) (N : ℤ) ∧ ∀ b, Periodic (S b i) (N : ℤ))
    (hshared : ∀ x ∈ Z, S false x.1 (x.2 : ℕ) = S true x.1 (x.2 : ℕ))
    (hΓ : IsStraightComplex (stripTriangles Z) (stripVertices Z p S)) (c : Bool)
    (hstep : ∀ i k, ∃ x, ∃ a < P.routeLength x, segment ℝ (p i k) (p i (k + 1)) ⊆
      segment ℝ (P.spotPoint (P.routeSpot x a)) (P.spotPoint (P.routeSpot x (a + 1))))
    (hne : ∀ i k, S c i k 2 ≠ 0)
    (hmid : ∀ i k, Even k → 0 < S c i (k - 1) 2 * S c i (k + 1) 2 →
      0 < S c i (k - 1) 2 * S c i k 2)
    (harm : ∀ i k x, p i k ∈ segment ℝ (P.spotPoint (P.routeSpot x 0))
      (P.spotPoint (P.routeSpot x 1)) → ∀ j ∈ Set.Icc (k - 1) (k + 1),
      0 < UnorientedDiagram.Layout.upperSign x * S c i j 2 ∧
        0 < (P.armForm x).contLinear (S c i j)) :
    hP.StripAlong h hsph hred Z p S c
      (bif c then B.whiteTriangles else B.mirror.whiteTriangles) := by
  have hlink : A.linkSet = (hP.layoutCells h hsph hred).linkSet := by
    rw [hA.linkSet_eq, image_id]
  have hB : B.linkSet = (hP.layoutCells h hsph hred).linkSet := hAB.linkSet_eq.trans hlink
  have hcore := fun y => (Iff.of_eq (congrArg (y ∈ ·) hlink.symm)).trans (hAB.core_iff y)
  have hsub : ∀ t ∈ (bif c then B.whiteTriangles else B.mirror.whiteTriangles),
      t ∈ B.triangles := fun t ht => by
    cases c
    · exact (B.mem_triangles t).2 (.inr (FrameCells.mem_whiteTriangles.1 ht))
    · exact (B.mem_triangles t).2 (.inl (FrameCells.mem_whiteTriangles.1 ht))
  refine ⟨hN, hp, hshared, hΓ, ?_, fun t ht r hr hrl => ?_, fun x hx => ?_, hcore, fun i k => ?_,
    ?_, hstep, hne, hmid, harm⟩
  · cases c
    · exact FrameCells.isEmbedded_whiteTriangles
    · exact FrameCells.isEmbedded_whiteTriangles
  · rw [← hB] at hrl ⊢
    exact hAB.full' t (hsub t ht) r hr hrl
  · cases c
    · exact hAB.near_black x (hlink.symm ▸ hx)
    · exact hAB.near_white x (hlink.symm ▸ hx)
  · cases c
    · exact (hAB.node_mem i k).2.2
    · exact (hAB.node_mem i k).2.1
  · cases c
    · exact (FrameCells.boundary_space_whiteTriangles hred'.mirror).trans
        (B.linkSet_mirror.trans hB)
    · exact (FrameCells.boundary_space_whiteTriangles hred').trans hB

end Canon.Flyping.IsGermCells
