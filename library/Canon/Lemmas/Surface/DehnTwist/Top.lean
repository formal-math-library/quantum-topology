/-
The twist along the push-off of a curve of a pants pattern, on curves in normal position.
-/
import Canon.Lemmas.Surface.DehnTwist.Insert
import Canon.Lemmas.Surface.DehnTwist.Reroute
import Canon.Lemmas.Surface.DehnTwist.SideCrossing
import Canon.Lemmas.Surface.DehnTwist.TwistFlow
import Canon.Lemmas.Surface.PantsPattern.PushOff

/-!
# The twist along a push-off

Let a closed surface be triangulated along a pants pattern `Q`, let `p` be a pair of pants and
`j` one of its three curves.  The loop edge of that curve has a push-off into `p`: a closed curve
in normal position which crosses the four spokes at the vertex of the curve, once each
(`Surface.PantsPattern.exists_pushOff`).  The twist of a collar of the push-off is a
diffeomorphism `Ψ` of the surface which fixes the vertices.

The main statement says what `Ψ` does, up to free homotopy, to a closed curve `γ` cut into
pieces by the triangulation which has no piece between the loop edge and the first spoke in the
triangle `(p, inr j)` of the loop edge: `Ψ ∘ γ` is freely homotopic to every cut closed curve
`γ'` whose pieces are the pieces of `γ`, in their order, with one turn of the push-off inserted
wherever `γ` passes in that triangle between the loop edge and the second spoke.  The pieces of
`γ'` are matched with those of `γ` by an increasing map `J` of the indices.

## Main statements

* `Surface.IsSmoothClosedTriangulation.eq_of_faceMapD_sideAt_eq`: a closed side of a triangle
  through the only point of a curve on its edge meets the curve nowhere else.
* `Surface.PantsPattern.exists_twist_loopHomotopic`: the twist along the push-off, on cut
  closed curves.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace Filter

namespace Surface

open IdealRealization AnnulusExtension

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
  {U : TopologicalSpace.Opens S} {lam : IdealTriangulation U F E}

omit [T2Space S] in
/-- A closed side of a triangle which passes through the only point of a curve off the vertices
on its edge meets the curve nowhere else. -/
theorem IsSmoothClosedTriangulation.eq_of_faceMapD_sideAt_eq
    (hST : IsSmoothClosedTriangulation o T lam) {β : ℝ → U} (hV : ∀ s, (β s : S) ∉ V) {g : F}
    {k : Fin 3} (hone : (range β ∩ lam.edgeSet (lam.side g k)).ncard = 1) {s₀ u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (x₀ : S) (h₀ : (β s₀ : S) = T.faceMapD x₀ g (sideAt k u₀))
    (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : (β s : S) = T.faceMapD x₀ g (sideAt k u)) :
    u = u₀ := by
  have hwopen : ∀ u (h0 : 0 < u) (h1 : u < 1), T.faceMapD x₀ g (sideAt k u) =
      (lam.faceMap g ⟨sideAt k u, sideAt_mem k h0 h1⟩ : S) := fun u h0 h1 => by
    rw [hST.faceMap_eq, T.faceMapD_eq x₀ g (sideAt_mem_stdSimplex k h0.le h1.le)]
    rfl
  have hs₀ : β s₀ = lam.faceMap g ⟨sideAt k u₀, sideAt_mem k hu₀.1 hu₀.2⟩ :=
    Subtype.val_injective (h₀.trans (hwopen u₀ hu₀.1 hu₀.2))
  rw [T.faceMapD_eq x₀ g (sideAt_mem_stdSimplex k hu.1 hu.2)] at h
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · -- the corner `k` is a vertex
    exfalso
    refine hV s (h ▸ (T.faceMap_mem_iff g _).2 ⟨k, ?_⟩)
    change sideAt k u k = 1
    rw [← h0, sideAt_self, sub_zero]
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · exfalso
    refine hV s (h ▸ (T.faceMap_mem_iff g _).2 ⟨k + 1, ?_⟩)
    change sideAt k u (k + 1) = 1
    rw [h1, sideAt_add_one]
  have h2 : β s = lam.faceMap g ⟨sideAt k u, sideAt_mem k h0 h1⟩ := by
    refine Subtype.val_injective (h.trans ?_)
    rw [hST.faceMap_eq]
    rfl
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 hone
  have h3 : β s ∈ range β ∩ lam.edgeSet (lam.side g k) :=
    ⟨mem_range_self s, h2 ▸ lam.faceMap_mem_edgeSet (sideAt_add_two k u)⟩
  have h4 : β s₀ ∈ range β ∩ lam.edgeSet (lam.side g k) :=
    ⟨mem_range_self s₀, hs₀ ▸ lam.faceMap_mem_edgeSet (sideAt_add_two k u₀)⟩
  rw [hz, mem_singleton_iff] at h3 h4
  have h5 : lam.IsSidePoint g k u (β s₀) := by
    rw [h4, ← h3, h2]
    exact lam.isSidePoint_faceMap_sideAt g k h0 h1
  have h6 : lam.IsSidePoint g k u₀ (β s₀) := by
    rw [hs₀]
    exact lam.isSidePoint_faceMap_sideAt g k hu₀.1 hu₀.2
  exact h5.param_eq h6

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ}

/-- **The twist along the push-off of a curve of a pants pattern.**  For a pair of pants `p`
of a pants pattern `Q` along which a closed surface is triangulated and one of its curves `j`
there is a diffeomorphism `Ψ` of the surface, fixing the vertices and preserving the
orientation, with the following property.  Let `γ` be a closed curve cut into pieces by the
triangulation, no piece entering and leaving a triangle through the same side, and no piece
joining the sides `1` (the loop edge) and `0` of the triangle `(p, inr j)`.  Call a piece of
`γ` in that triangle a *passage* when it joins the sides `1` and `2`.  Let `γ'` be a second cut
closed curve and `J` a strictly increasing map of the indices of the pieces, compatible with the
periods, such that the piece `J κ` of `γ'` has the face and the two sides of the piece `κ` of
`γ`; the pieces `J κ` and `J (κ + 1)` are consecutive unless one of the pieces `κ`, `κ + 1` of
`γ` is a passage left, respectively entered, through the side `2`; and in these two cases the
four pieces of `γ'` between them are the four pieces of the push-off of the loop edge, run
backwards after a passage which starts on the loop edge and forwards before a passage which
ends on it.  Then `Ψ ∘ γ` is freely homotopic to `γ'` in the closed surface. -/
theorem exists_twist_loopHomotopic [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) (p : P) (j : Fin 3) :
    ∃ Ψ : diffeoGroup o V,
      ∀ {γ γ' : ℝ → U} {m M' : ℕ} {t t' : ℤ → ℝ} {f f' : ℤ → P × (Bool ⊕ Fin 3)}
        {a b a' b' : ℤ → Fin 3} {y y' : ℤ → ℝ → Fin 3 → ℝ} {J : ℤ → ℤ},
        lam.IsCutStructure γ m t f a b y → (∀ κ, a κ ≠ b κ) →
        (∀ κ, f κ = (p, inr j) → ¬ (a κ = 1 ∧ b κ = 0) ∧ ¬ (a κ = 0 ∧ b κ = 1)) →
        lam.IsCutStructure γ' M' t' f' a' b' y' → StrictMono J →
        (∀ κ, J (κ + m) = J κ + M') →
        (∀ κ, f' (J κ) = f κ ∧ a' (J κ) = a κ ∧ b' (J κ) = b κ) →
        (∀ κ, ¬ (f κ = (p, inr j) ∧ a κ = 1) → ¬ (f (κ + 1) = (p, inr j) ∧ b (κ + 1) = 1) →
          J (κ + 1) = J κ + 1) →
        (∀ κ, f κ = (p, inr j) → a κ = 1 → J (κ + 1) = J κ + 5 ∧
          (f' (J κ + 1) = (p, inl (!Q.colour p)) ∧ a' (J κ + 1) = -j + 2 ∧
            b' (J κ + 1) = -j) ∧
          (f' (J κ + 2) = (p, inr (j - 1)) ∧ a' (J κ + 2) = 2 ∧ b' (J κ + 2) = 0) ∧
          (f' (J κ + 3) = (p, inl (Q.colour p)) ∧ a' (J κ + 3) = j + 2 ∧ b' (J κ + 3) = j) ∧
          (f' (J κ + 4) = (p, inr j) ∧ a' (J κ + 4) = 0 ∧ b' (J κ + 4) = 2)) →
        (∀ κ, f (κ + 1) = (p, inr j) → b (κ + 1) = 1 → J (κ + 1) = J κ + 5 ∧
          (f' (J κ + 1) = (p, inr j) ∧ a' (J κ + 1) = 2 ∧ b' (J κ + 1) = 0) ∧
          (f' (J κ + 2) = (p, inl (Q.colour p)) ∧ a' (J κ + 2) = j ∧ b' (J κ + 2) = j + 2) ∧
          (f' (J κ + 3) = (p, inr (j - 1)) ∧ a' (J κ + 3) = 0 ∧ b' (J κ + 3) = 2) ∧
          (f' (J κ + 4) = (p, inl (!Q.colour p)) ∧ a' (J κ + 4) = -j ∧
            b' (J κ + 4) = -j + 2)) →
        LoopHomotopic (fun s => (Ψ : S ≃ₜ S) (γ s)) fun s => (γ' s : S) := by
  classical
  obtain ⟨β, tβ, fβ, aβ, bβ, yβ, hβ, hnum, hcut, h0, h1, h2, h3, hloop, hV⟩ :=
    exists_pushOff hST hQ p j
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hVc : IsClosed V := by
    rw [← isOpen_compl_iff, ← hST.coe_eq]
    exact U.isOpen
  obtain ⟨τ, hτ, hcore, hτV⟩ := exists_band_of_isLoop hE o hloop hVc hV
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  -- the point where the last piece of the push-off begins
  obtain ⟨hmem, hlift⟩ := hcut.lift 3 (tβ 3)
    ⟨le_rfl, (hcut.strictMono (by norm_num : (3 : ℤ) < 3 + 1)).le⟩
  have hst := hcut.start 3
  have hu₀ : yβ 3 (tβ 3) (aβ 3 + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(idealTriangle_pos_of_side hmem hst).2, idealTriangle_lt_one hmem _⟩
  have h₀ : (β (tβ 3) : S) =
      T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) (yβ 3 (tβ 3) (aβ 3 + 1))) := by
    rw [← hlift, hST.faceMap_eq, ← eq_sideAt hmem hst, T.faceMapD_eq _ _ hmem.1]
    rfl
  -- the push-off meets the side once
  have hone : (range β ∩ lam.edgeSet (lam.side (fβ 3) (aβ 3))).ncard = 1 := by
    rw [h3.1, h3.2.1, hside]
    have h := hnum (Q.side (p, inr j) 2)
    rw [pushOffNumbers_side] at h
    have hloc : ∀ (c : Bool) (j : Fin 3),
        localPushOff c j (inr j) 2 + localPushOff c j (inr j) (2 + 1) = 1 := by decide
    have h' : (Q.pushOffCorners p j (p, inr j) 2 : ℤ) +
        Q.pushOffCorners p j (p, inr j) (2 + 1) = 1 := by
      simp only [pushOffCorners, if_true]
      exact_mod_cast hloc (Q.colour p) j
    rw [h'] at h
    exact_mod_cast h.symm
  have hmeet : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1,
      (β s : S) = T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) u) →
        u = yβ 3 (tβ 3) (aβ 3 + 1) := fun s u hu h =>
    hST.eq_of_faceMapD_sideAt_eq hV hone hu₀ _ h₀ s hu h
  -- the side crosses the push-off: this fixes the direction of the twist
  have hflag := hST.eventually_sideAt_mem_band (hβ.isEdgeTransverse 0) hτ hcore hu₀ (β 0 : S) h₀
    hmeet
  obtain ⟨ε, hε, hcross⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ((ε = -1 ∧
        (∀ᶠ u in 𝓝[<] (yβ 3 (tβ 3) (aβ 3 + 1)),
          T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) u) ∈ τ '' (univ ×ˢ Ioc 0 1)) ∧
        ∀ᶠ u in 𝓝[>] (yβ 3 (tβ 3) (aβ 3 + 1)),
          T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∨
      (ε = 1 ∧
        (∀ᶠ u in 𝓝[<] (yβ 3 (tβ 3) (aβ 3 + 1)),
          T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∧
        ∀ᶠ u in 𝓝[>] (yβ 3 (tβ 3) (aβ 3 + 1)),
          T.faceMapD (β 0 : S) (fβ 3) (sideAt (aβ 3) u) ∈ τ '' (univ ×ˢ Ioc 0 1))) := by
    rcases hflag with h | h
    · exact ⟨-1, Or.inr rfl, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inl rfl, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨Ψ, K, rot, hK0, hK1, hKc, hKout, hKin, hΨ, hrot, hrotτ⟩ :=
    exists_twistFlow hE o hτ hτV hε
  refine ⟨Ψ, ?_⟩
  intro γ γ' m M' t t' f f' a b a' b' y y' J hγ hab hC0 hγ' hJ hJadd hJf hJ0 hJfwd hJbwd
  -- the shape of the pieces of the push-off
  have hj1 : j ≠ j - 1 := (by decide : ∀ l : Fin 3, l ≠ l - 1) j
  have hj1' : j - 1 ≠ j := fun h => hj1 h.symm
  have hβb : ∀ i : ℕ, i < 3 → bβ i = aβ i + 2 := by
    intro i hi
    interval_cases i
    · simp [h0.2.1, h0.2.2]
    · simp [h1.2.1, h1.2.2]
    · simp [h2.2.1, h2.2.2]
  have hβm : bβ ((3 : ℕ) : ℤ) = aβ ((3 : ℕ) : ℤ) + 1 := by
    simp [h3.2.1, h3.2.2]
  have hβinj : ∀ i i' : ℕ, i ≤ 3 → i' ≤ 3 → fβ i = fβ i' → i = i' := by
    intro i i' hi hi'
    interval_cases i <;> interval_cases i' <;>
      simp [h0.1, h1.1, h2.1, h3.1, hj1, hj1']
  have hf3 : fβ ((3 : ℕ) : ℤ) = (p, inr j) := h3.1
  have ha3 : aβ ((3 : ℕ) : ℤ) = 2 := h3.2.1
  have e1 : aβ ((3 : ℕ) : ℤ) + 2 = 1 := by rw [ha3]; rfl
  have e2 : aβ ((3 : ℕ) : ℤ) + 1 = 0 := by rw [ha3]; rfl
  have hC0' : ∀ κ, f κ = fβ ((3 : ℕ) : ℤ) →
      ¬ (a κ = aβ ((3 : ℕ) : ℤ) + 2 ∧ b κ = aβ ((3 : ℕ) : ℤ) + 1) ∧
      ¬ (a κ = aβ ((3 : ℕ) : ℤ) + 1 ∧ b κ = aβ ((3 : ℕ) : ℤ) + 2) := by
    intro κ hκ
    rw [e1, e2]
    exact hC0 κ (hκ.trans hf3)
  obtain ⟨Λ, z, hΛ, hhom, hflip, hoff, hfwd, hbwd⟩ :=
    hST.exists_reroute (m₀ := 3) (by norm_num) hcut hβb hβm hβinj hγ hab hC0' (β 0 : S)
  have h1' : LoopHomotopic (fun s => (Ψ : S ≃ₜ S) (γ s)) fun s => (Ψ : S ≃ₜ S) (Λ s) :=
    hhom.comp (Ψ : S ≃ₜ S).continuous
  refine h1'.trans ?_
  -- the hypotheses of the insertion lemma, in terms of the pieces of the push-off
  have hside' : ∀ κ, (f κ, b κ) ≠ (f (κ + 1), a (κ + 1)) ∧
      T.side (f κ) (b κ) = T.side (f (κ + 1)) (a (κ + 1)) := fun κ =>
    ⟨hγ.side_ne κ, by rw [← hST.side_eq]; exact hγ.side_eq κ⟩
  have hpass : ∀ κ, f κ = fβ ((3 : ℕ) : ℤ) →
      (a κ = aβ ((3 : ℕ) : ℤ) + 2 → b κ = aβ ((3 : ℕ) : ℤ)) ∧
      (b κ = aβ ((3 : ℕ) : ℤ) + 2 → a κ = aβ ((3 : ℕ) : ℤ)) := by
    intro κ hκ
    have h := hC0 κ (hκ.trans hf3)
    have key : ∀ x y : Fin 3, x ≠ y → ¬ (x = 1 ∧ y = 0) → ¬ (x = 0 ∧ y = 1) →
        (x = 1 → y = 2) ∧ (y = 1 → x = 2) := by decide
    rw [e1, ha3]
    exact key _ _ (hab κ) h.1 h.2
  have hJ0' : ∀ κ, ¬ (f κ = fβ ((3 : ℕ) : ℤ) ∧ a κ = aβ ((3 : ℕ) : ℤ) + 2) →
      ¬ (f (κ + 1) = fβ ((3 : ℕ) : ℤ) ∧ b (κ + 1) = aβ ((3 : ℕ) : ℤ) + 2) →
      J (κ + 1) = J κ + 1 := by
    intro κ h4 h5
    rw [hf3, e1] at h4 h5
    exact hJ0 κ h4 h5
  have hfm1 : fβ (-1) = (p, inr j) := by
    have h := hcut.f_add (-1)
    rw [show ((-1 : ℤ) + ((4 : ℕ) : ℤ)) = 3 by norm_num] at h
    rw [← h, h3.1]
  have ham1 : aβ (-1) = 2 := by
    have h := hcut.a_add (-1)
    rw [show ((-1 : ℤ) + ((4 : ℕ) : ℤ)) = 3 by norm_num] at h
    rw [← h, h3.2.1]
  have hbm1 : bβ (-1) = 0 := by
    have h := hcut.b_add (-1)
    rw [show ((-1 : ℤ) + ((4 : ℕ) : ℤ)) = 3 by norm_num] at h
    rw [← h, h3.2.2]
  have hJfwd' : ∀ κ, f κ = fβ ((3 : ℕ) : ℤ) → a κ = aβ ((3 : ℕ) : ℤ) + 2 →
      J (κ + 1) = J κ + 1 + (((3 : ℕ) : ℤ) + 1) ∧
      ∀ i : ℕ, i ≤ 3 → f' (J κ + 1 + i) = fβ (((3 : ℕ) : ℤ) - 1 - i) ∧
        a' (J κ + 1 + i) = bβ (((3 : ℕ) : ℤ) - 1 - i) ∧
        b' (J κ + 1 + i) = aβ (((3 : ℕ) : ℤ) - 1 - i) := by
    intro κ hκ haκ
    obtain ⟨hJ5, q1, q2, q3, q4⟩ := hJfwd κ (hκ.trans hf3) (haκ.trans e1)
    refine ⟨by rw [hJ5]; push_cast; ring, fun i hi => ?_⟩
    interval_cases i
    · rw [show ((3 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ) = 2 by norm_num,
        show J κ + 1 + ((0 : ℕ) : ℤ) = J κ + 1 by norm_num, h2.1, h2.2.1, h2.2.2]
      exact q1
    · rw [show ((3 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ) = 1 by norm_num,
        show J κ + 1 + ((1 : ℕ) : ℤ) = J κ + 2 by push_cast; ring, h1.1, h1.2.1, h1.2.2]
      exact q2
    · rw [show ((3 : ℕ) : ℤ) - 1 - ((2 : ℕ) : ℤ) = 0 by norm_num,
        show J κ + 1 + ((2 : ℕ) : ℤ) = J κ + 3 by push_cast; ring, h0.1, h0.2.1, h0.2.2]
      exact q3
    · rw [show ((3 : ℕ) : ℤ) - 1 - ((3 : ℕ) : ℤ) = -1 by norm_num,
        show J κ + 1 + ((3 : ℕ) : ℤ) = J κ + 4 by push_cast; ring, hfm1, ham1, hbm1]
      exact q4
  have hf4 : fβ 4 = (p, inl (Q.colour p)) := by
    have h := hcut.f_add 0
    rw [show ((0 : ℤ) + ((4 : ℕ) : ℤ)) = 4 by norm_num] at h
    rw [h, h0.1]
  have ha4 : aβ 4 = j := by
    have h := hcut.a_add 0
    rw [show ((0 : ℤ) + ((4 : ℕ) : ℤ)) = 4 by norm_num] at h
    rw [h, h0.2.1]
  have hb4 : bβ 4 = j + 2 := by
    have h := hcut.b_add 0
    rw [show ((0 : ℤ) + ((4 : ℕ) : ℤ)) = 4 by norm_num] at h
    rw [h, h0.2.2]
  have hf5 : fβ 5 = (p, inr (j - 1)) := by
    have h := hcut.f_add 1
    rw [show ((1 : ℤ) + ((4 : ℕ) : ℤ)) = 5 by norm_num] at h
    rw [h, h1.1]
  have ha5 : aβ 5 = 0 := by
    have h := hcut.a_add 1
    rw [show ((1 : ℤ) + ((4 : ℕ) : ℤ)) = 5 by norm_num] at h
    rw [h, h1.2.1]
  have hb5 : bβ 5 = 2 := by
    have h := hcut.b_add 1
    rw [show ((1 : ℤ) + ((4 : ℕ) : ℤ)) = 5 by norm_num] at h
    rw [h, h1.2.2]
  have hf6 : fβ 6 = (p, inl (!Q.colour p)) := by
    have h := hcut.f_add 2
    rw [show ((2 : ℤ) + ((4 : ℕ) : ℤ)) = 6 by norm_num] at h
    rw [h, h2.1]
  have ha6 : aβ 6 = -j := by
    have h := hcut.a_add 2
    rw [show ((2 : ℤ) + ((4 : ℕ) : ℤ)) = 6 by norm_num] at h
    rw [h, h2.2.1]
  have hb6 : bβ 6 = -j + 2 := by
    have h := hcut.b_add 2
    rw [show ((2 : ℤ) + ((4 : ℕ) : ℤ)) = 6 by norm_num] at h
    rw [h, h2.2.2]
  have hJbwd' : ∀ κ, f (κ + 1) = fβ ((3 : ℕ) : ℤ) → b (κ + 1) = aβ ((3 : ℕ) : ℤ) + 2 →
      J (κ + 1) = J κ + 1 + (((3 : ℕ) : ℤ) + 1) ∧
      ∀ i : ℕ, i ≤ 3 → f' (J κ + 1 + i) = fβ (((3 : ℕ) : ℤ) + i) ∧
        a' (J κ + 1 + i) = aβ (((3 : ℕ) : ℤ) + i) ∧
        b' (J κ + 1 + i) = bβ (((3 : ℕ) : ℤ) + i) := by
    intro κ hκ hbκ
    obtain ⟨hJ5, q1, q2, q3, q4⟩ := hJbwd κ (hκ.trans hf3) (hbκ.trans e1)
    refine ⟨by rw [hJ5]; push_cast; ring, fun i hi => ?_⟩
    interval_cases i
    · rw [show ((3 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = 3 by norm_num,
        show J κ + 1 + ((0 : ℕ) : ℤ) = J κ + 1 by norm_num, h3.1, h3.2.1, h3.2.2]
      exact q1
    · rw [show ((3 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = 4 by norm_num,
        show J κ + 1 + ((1 : ℕ) : ℤ) = J κ + 2 by push_cast; ring, hf4, ha4, hb4]
      exact q2
    · rw [show ((3 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = 5 by norm_num,
        show J κ + 1 + ((2 : ℕ) : ℤ) = J κ + 3 by push_cast; ring, hf5, ha5, hb5]
      exact q3
    · rw [show ((3 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) = 6 by norm_num,
        show J κ + 1 + ((3 : ℕ) : ℤ) = J κ + 4 by push_cast; ring, hf6, ha6, hb6]
      exact q4
  exact hST.loopHomotopic_twist_of_insert (m₀ := 3) (by norm_num) hcut (hτ.1 0).continuous
    (hτ.2.1 0) hcore hK0 hK1 hKc hKout hKin hΨ hrot hrotτ (β 0 : S) hcross hγ.strictMono hside'
    hpass hΛ hflip hoff hfwd hbwd hγ' hJ hJadd hJf hJ0' hJfwd' hJbwd'

end PantsPattern

end Surface
