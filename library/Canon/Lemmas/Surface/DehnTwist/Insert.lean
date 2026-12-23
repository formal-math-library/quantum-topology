/-
The twist of a re-routed curve is homotopic to the curve with the pieces of the twisting curve
inserted.
-/
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.DehnTwist.Seam

/-!
# The twist of a re-routed curve

Let `β` be a closed curve of a closed surface, cut by an ideal triangulation of the surface
punctured at the vertices into the pieces `0, …, m₀`, and let `Ψ` be a twist along `β`, or its
inverse, given as in the seam lemma `Surface.loopHomotopic_of_seam` by a band `τ` around `β`
and a family `K` from `Ψ` to the identity.  Write `B₄ = β (tβ m₀)` for the point at which `β`
crosses the side `aβ m₀` of the triangle `fβ m₀`.

Let `Λ` be a closed curve cut into pieces in the closed triangles which meets `β` only at `B₄`,
and only at the junctions of its pieces at which it crosses this side *forward*, after a piece
which came into the triangle `fβ m₀` through the side `aβ m₀ + 2`, or *backward*, before a
piece which leaves that triangle through the side `aβ m₀ + 2`.  Then `Ψ ∘ Λ` is freely
homotopic to every cut closed curve whose sequence of triangles and sides is that of `Λ` with
one turn of `β` inserted at every passage: the pieces of `β` from `B₄` back to `B₄` against
the direction of `β` after a forward passage, and in the direction of `β` before a backward
passage.

The curve `Λ` is first reparametrised so as to pause at `B₄` during the inserted pieces; the
seam lemma gives a homotopy from the twist of the reparametrised curve to the closed curve
`δ` which follows `Λ` between the passages and runs once around `β` during every pause; and
`δ` and the given curve are cut into pieces in the same closed triangles, with junction points
on the same sides, so that the straight homotopy in the closed triangles joins them.

## Main statements

* `Surface.exists_reparam_affine`: two periodic sequences of times, the first one strictly
  increasing, are matched by a continuous map of the line which is affine between consecutive
  times.
* `Surface.continuous_of_continuous_comp_reparam`: continuity of a map of the line is detected
  after such a reparametrisation.
* `Surface.IsSmoothClosedTriangulation.loopHomotopic_twist_of_insert`: the twist of a
  re-routed curve is freely homotopic to the curve with the turns of `β` inserted.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Surface

/-! ### Blocks of a strictly increasing sequence of integers -/

/-- Every integer lies in exactly one of the blocks `J κ ≤ j < J (κ + 1)` cut out by a strictly
increasing sequence of integers. -/
theorem exists_le_lt_of_strictMono_int {J : ℤ → ℤ} (hJ : StrictMono J) (j : ℤ) :
    ∃ κ : ℤ, J κ ≤ j ∧ j < J (κ + 1) := by
  have hmono : Monotone fun κ : ℤ => J κ - κ := monotone_int_of_le_succ fun κ => by
    have := hJ (show κ < κ + 1 by omega)
    change J κ - κ ≤ J (κ + 1) - (κ + 1)
    omega
  have hne : ∃ κ : ℤ, J κ ≤ j := by
    refine ⟨min 0 (j - J 0), ?_⟩
    have h1 : J (min 0 (j - J 0)) - min 0 (j - J 0) ≤ J 0 - 0 :=
      hmono (min_le_left 0 (j - J 0))
    have h2 := min_le_right 0 (j - J 0)
    omega
  have hbdd : ∃ B : ℤ, ∀ κ : ℤ, J κ ≤ j → κ ≤ B := by
    refine ⟨max 0 (j - J 0), fun κ hκ => ?_⟩
    rcases le_or_gt κ 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · have h1 : J 0 - 0 ≤ J κ - κ := hmono h0.le
      refine le_trans ?_ (le_max_right _ _)
      omega
  obtain ⟨κ, hκ, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨κ, hκ, ?_⟩
  by_contra hle
  have := hmax (κ + 1) (not_lt.1 hle)
  omega

/-- The block of an integer is unique. -/
theorem eq_of_le_of_lt_of_strictMono_int {J : ℤ → ℤ} (hJ : StrictMono J) {j κ κ' : ℤ}
    (h1 : J κ ≤ j) (h2 : j < J (κ + 1)) (h1' : J κ' ≤ j) (h2' : j < J (κ' + 1)) : κ = κ' := by
  rcases lt_trichotomy κ κ' with h | h | h
  · have := hJ.monotone (show κ + 1 ≤ κ' by omega)
    omega
  · exact h
  · have := hJ.monotone (show κ' + 1 ≤ κ by omega)
    omega

/-! ### Reparametrisations -/

section Reparam

variable {m : ℕ} {t t' : ℤ → ℝ}

/-- **The piecewise affine reparametrisation.**  For a strictly increasing sequence `t` and a
weakly increasing sequence `t'` of real numbers which both increase by `1` every `m` steps there
is a continuous map `φ` of the line which is affine from `[t j, t (j + 1)]` onto
`[t' j, t' (j + 1)]` for every `j` and commutes with the translation by `1`. -/
theorem exists_reparam_affine (hm : 0 < m) (ht : StrictMono t)
    (hadd : ∀ j, t (j + m) = t j + 1) (hadd' : ∀ j, t' (j + m) = t' j + 1) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧
      (∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
        φ s = t' j + (s - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j)) ∧
      ∀ s, φ (s + 1) = φ s + 1 := by
  have hpos : ∀ j, 0 < t (j + 1) - t j := fun j => sub_pos.2 (ht (by omega))
  obtain ⟨H, hH, hHG⟩ := exists_continuous_of_strips (U := Unit) hm ht hadd
    (fun j p => t' j + (p.2 - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j))
    (fun j => Continuous.continuousOn (by fun_prop))
    (fun j u => by
      simp only
      rw [div_self (hpos j).ne', sub_self, zero_div]
      ring)
  have hval : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
      H ((), s) = t' j + (s - t j) / (t (j + 1) - t j) * (t' (j + 1) - t' j) :=
    fun j s hs => hHG j () s hs
  refine ⟨fun s => H ((), s), hH.comp (by fun_prop), hval, fun s => ?_⟩
  obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add hm ht hadd s
  have e1 : t (j + m) = t j + 1 := hadd j
  have e2 : t (j + m + 1) = t (j + 1) + 1 := by
    rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd]
  have e1' : t' (j + m) = t' j + 1 := hadd' j
  have e2' : t' (j + m + 1) = t' (j + 1) + 1 := by
    rw [show j + (m : ℤ) + 1 = j + 1 + m by ring, hadd']
  have hs1 : s + 1 ∈ Icc (t (j + m)) (t (j + m + 1)) := by
    rw [e1, e2]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  simp only
  rw [hval (j + m) (s + 1) hs1, hval j s ⟨hj.1, hj.2.le⟩, e1, e2, e1', e2']
  have e3 : s + 1 - (t j + 1) = s - t j := by ring
  have e4 : t (j + 1) + 1 - (t j + 1) = t (j + 1) - t j := by ring
  have e5 : t' (j + 1) + 1 - (t' j + 1) = t' (j + 1) - t' j := by ring
  rw [e3, e4, e5]
  ring

end Reparam

/-- **Continuity is detected after a reparametrisation.**  If `φ` is a continuous map of the
line which commutes with the translation by `1`, then a map `g` of the line is continuous as
soon as `g ∘ φ` is: such a `φ` is a closed surjection. -/
theorem continuous_of_continuous_comp_reparam {X : Type*} [TopologicalSpace X] {g : ℝ → X}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : ∀ s, φ (s + 1) = φ s + 1)
    (h : Continuous fun s => g (φ s)) : Continuous g := by
  -- `φ s - s` is bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, |φ s - s| ≤ C := by
    have hper : Function.Periodic (fun s => φ s - s) 1 := fun s => by
      simp only
      rw [hφ1]
      ring
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun s => φ s - s) (hφ.sub continuous_id).continuousOn
    refine ⟨C, fun s => ?_⟩
    obtain ⟨y, hy, hys⟩ := hper.exists_mem_Ico₀ one_pos s
    have h1 := hC y ⟨hy.1, hy.2.le⟩
    rw [Real.norm_eq_abs] at h1
    rw [hys]
    exact h1
  have hlow : ∀ s, s - C ≤ φ s := fun s => by
    have := (abs_le.1 (hC s)).1
    linarith
  have hupp : ∀ s, φ s ≤ s + C := fun s => by
    have := (abs_le.1 (hC s)).2
    linarith
  have hsurj : Function.Surjective φ := by
    refine hφ.surjective ?_ ?_
    · exact tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _ tendsto_id)
    · exact tendsto_atBot_mono hupp (tendsto_atBot_add_const_right _ _ tendsto_id)
  have hproper : IsProperMap φ := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hφ, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_Icc (a := -R - C) (b := R + C)).of_isClosed_subset
      (hK.isClosed.preimage hφ) fun s hs => ?_
    have h1 := hR hs
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    have h2 := abs_le.1 h1
    exact ⟨by linarith [hupp s], by linarith [hlow s]⟩
  exact (hproper.isClosedMap.isQuotientMap hφ hsurj).continuous_iff.2 h


/-- The affine interpolation from `A` to `B ≥ A` stays between the two. -/
theorem interp_mem_Icc {A B l : ℝ} (hAB : A ≤ B) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    A + l * (B - A) ∈ Icc A B :=
  ⟨by nlinarith, by nlinarith⟩

/-- The affine interpolation from `A` to `B ≤ A` stays between the two. -/
theorem interp_mem_Icc' {A B l : ℝ} (hAB : B ≤ A) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    A + l * (B - A) ∈ Icc B A :=
  ⟨by nlinarith, by nlinarith⟩

/-- The affine parameter of a point of an interval lies between `0` and `1`. -/
theorem div_sub_mem_Icc {u v s : ℝ} (huv : u < v) (hs : s ∈ Icc u v) :
    (s - u) / (v - u) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 huv).le,
    (div_le_one (sub_pos.2 huv)).2 (sub_le_sub_right hs.2 _)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
  {U : TopologicalSpace.Opens S} {lam : IdealTriangulation U F E}

/-! ### The twist of a re-routed curve -/

/-- **The twist of a re-routed curve.**  Let `β` be a closed curve of the punctured surface cut
into the pieces `0, …, m₀`, let `τ` be a band with `τ (s, 0) = β s`, and let `Ψ` be joined to
the identity by a family `K` which is continuous off `β`, is the identity on the side
`τ (ℝ × (0, 1])` of `β` and turns the side `τ (ℝ × [-1/3, 0))` by the angle `ε a`.  Let
`B₄ = β (tβ m₀)` be the point at which `β` crosses the side `aβ m₀` of the triangle `fβ m₀`;
the sign `ε` is `-1` if this side passes at `B₄` from `τ (ℝ × (0, 1])` to `τ (ℝ × [-1/3, 0))`,
and `1` if it passes from `τ (ℝ × [-1/3, 0))` to `τ (ℝ × (0, 1])` (`hcross`).

Let `Λ` be a closed curve cut into pieces in the closed triangles, with triangles `f` and sides
of entry and exit `a`, `b`, whose junction points correspond under the gluings of the sides
(`hside`, `hflip`).  Call the junction after a piece in the triangle `fβ m₀` which came in
through the side `aβ m₀ + 2` a *forward passage*, and the junction before a piece in that
triangle which leaves through the side `aβ m₀ + 2` a *backward passage*.  Suppose that these
pieces have their other end on the side `aβ m₀` (`hpass`), that `Λ` meets `β` at the passages
only (`hoff`), and that at a passage `Λ` goes through `B₄` and crosses `β` there as the side
`aβ m₀` of the triangle `fβ m₀` does, in the direction of this side at a forward passage and
against it at a backward passage (`hfwd`, `hbwd`).

Let `γ'` be a cut closed curve of the punctured surface and `J` a strictly increasing map
between the indices of the pieces such that the piece `J κ` of `γ'` has the triangle and the
sides of the piece `κ` of `Λ`, and such that the pieces of `γ'` strictly between `J κ` and
`J (κ + 1)` have the triangles and the sides of the pieces `m₀ - 1, …, 0, -1` of `β`, run
backward, if the piece `κ` ends with a forward passage, of the pieces `m₀, …, 2 m₀` of `β` if
it ends with a backward passage, and are absent otherwise.  Then `Ψ ∘ Λ` is freely homotopic
to `γ'` in the closed surface. -/
theorem IsSmoothClosedTriangulation.loopHomotopic_twist_of_insert
    (hST : IsSmoothClosedTriangulation o T lam) {β : ℝ → U} {m₀ : ℕ} (hm₀ : 0 < m₀)
    {tβ : ℤ → ℝ} {fβ : ℤ → F} {aβ bβ : ℤ → Fin 3} {yβ : ℤ → ℝ → Fin 3 → ℝ}
    (hβ : lam.IsCutStructure β (m₀ + 1) tβ fβ aβ bβ yβ)
    -- the band around `β` and the twist flow (conclusions of `exists_twistFlow`)
    {τ : ℝ × ℝ → S} {K rot : ℝ × S → S} {Ψ : S → S} {ε : ℝ}
    (hτ : Continuous τ) (hτper : ∀ s t, τ (s + 1, t) = τ (s, t))
    (hτβ : ∀ s, τ (s, 0) = (β s : S))
    (hK0 : ∀ x, K (0, x) = Ψ x) (hK1 : ∀ x, K (1, x) = x)
    (hKc : ContinuousOn K (univ ×ˢ (range fun s => τ (s, 0))ᶜ))
    (hKout : ∀ a s t, 0 < t → t ≤ 1 → K (a, τ (s, t)) = τ (s, t))
    (hKin : ∀ a s t, -(1 / 3 : ℝ) ≤ t → t < 0 → K (a, τ (s, t)) = τ (s + ε * a, t))
    (hΨ : ∀ s, Ψ (τ (s, 0)) = τ (s, 0))
    (hrot : ContinuousOn rot (univ ×ˢ (τ '' (univ ×ˢ Icc (-1) 1))))
    (hrotτ : ∀ a s t, |t| ≤ 1 → rot (a, τ (s, t)) = τ (s + a, t))
    -- the side `aβ m₀` of the face `fβ m₀` crosses `β`, and the sign of the twist fits
    (x₀ : S)
    (hcross : (ε = -1 ∧
        (∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
          T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ τ '' (univ ×ˢ Ioc 0 1)) ∧
        ∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
          T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∨
      (ε = 1 ∧
        (∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
          T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)) ∧
        ∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
          T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ τ '' (univ ×ˢ Ioc 0 1)))
    -- the re-routed curve (conclusions of `exists_reroute`)
    {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} (ht : StrictMono t)
    (hside : ∀ κ, (f κ, b κ) ≠ (f (κ + 1), a (κ + 1)) ∧
      T.side (f κ) (b κ) = T.side (f (κ + 1)) (a (κ + 1)))
    (hpass : ∀ κ, f κ = fβ m₀ → (a κ = aβ m₀ + 2 → b κ = aβ m₀) ∧
      (b κ = aβ m₀ + 2 → a κ = aβ m₀))
    {Λ : ℝ → S} {z : ℤ → ℝ → Fin 3 → ℝ} (hΛ : T.IsPiecewiseLift Λ m t f z)
    (hflip : ∀ κ, IsSideFlip (b κ) (a (κ + 1)) (z κ (t (κ + 1))) (z (κ + 1) (t (κ + 1))))
    (hoff : ∀ κ, ∀ s ∈ Icc (t κ) (t (κ + 1)), (Λ s ∈ range fun s => (β s : S)) →
        (s = t κ ∧ ((f (κ - 1) = fβ m₀ ∧ a (κ - 1) = aβ m₀ + 2) ∨
          (f κ = fβ m₀ ∧ b κ = aβ m₀ + 2))) ∨
        (s = t (κ + 1) ∧ ((f κ = fβ m₀ ∧ a κ = aβ m₀ + 2) ∨
          (f (κ + 1) = fβ m₀ ∧ b (κ + 1) = aβ m₀ + 2))))
    (hfwd : ∀ κ, f κ = fβ m₀ → a κ = aβ m₀ + 2 →
        z κ (t (κ + 1)) = yβ m₀ (tβ m₀) ∧ z (κ + 1) (t (κ + 1)) = yβ (m₀ - 1) (tβ m₀) ∧
        ∀ X : Set S,
          ((∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[<] (t (κ + 1)), Λ s ∈ X) ∧
          ((∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[>] (t (κ + 1)), Λ s ∈ X))
    (hbwd : ∀ κ, f (κ + 1) = fβ m₀ → b (κ + 1) = aβ m₀ + 2 →
        z κ (t (κ + 1)) = yβ (m₀ - 1) (tβ m₀) ∧ z (κ + 1) (t (κ + 1)) = yβ m₀ (tβ m₀) ∧
        ∀ X : Set S,
          ((∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[<] (t (κ + 1)), Λ s ∈ X) ∧
          ((∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[>] (t (κ + 1)), Λ s ∈ X))
    -- the curve of the twisted numbers and the index map (conclusions of (STATES))
    {γ' : ℝ → U} {M' : ℕ} {t' : ℤ → ℝ} {f' : ℤ → F} {a' b' : ℤ → Fin 3}
    {y' : ℤ → ℝ → Fin 3 → ℝ} (hγ' : lam.IsCutStructure γ' M' t' f' a' b' y')
    {J : ℤ → ℤ} (hJ : StrictMono J) (hJadd : ∀ κ, J (κ + m) = J κ + M')
    (hJf : ∀ κ, f' (J κ) = f κ ∧ a' (J κ) = a κ ∧ b' (J κ) = b κ)
    (hJ0 : ∀ κ, ¬ (f κ = fβ m₀ ∧ a κ = aβ m₀ + 2) →
      ¬ (f (κ + 1) = fβ m₀ ∧ b (κ + 1) = aβ m₀ + 2) → J (κ + 1) = J κ + 1)
    (hJfwd : ∀ κ, f κ = fβ m₀ → a κ = aβ m₀ + 2 → J (κ + 1) = J κ + 1 + (m₀ + 1) ∧
      ∀ i : ℕ, i ≤ m₀ → f' (J κ + 1 + i) = fβ (m₀ - 1 - i) ∧
        a' (J κ + 1 + i) = bβ (m₀ - 1 - i) ∧ b' (J κ + 1 + i) = aβ (m₀ - 1 - i))
    (hJbwd : ∀ κ, f (κ + 1) = fβ m₀ → b (κ + 1) = aβ m₀ + 2 →
      J (κ + 1) = J κ + 1 + (m₀ + 1) ∧
      ∀ i : ℕ, i ≤ m₀ → f' (J κ + 1 + i) = fβ (m₀ + i) ∧
        a' (J κ + 1 + i) = aβ (m₀ + i) ∧ b' (J κ + 1 + i) = bβ (m₀ + i)) :
    LoopHomotopic (fun s => Ψ (Λ s)) fun s => (γ' s : S) := by
  classical
  have hface := hST.faceMap_eq
  have hβP := hβ.isPiecewiseLift (T := T) (ι := Subtype.val) hface
  have hγ'P := hγ'.isPiecewiseLift (T := T) (ι := Subtype.val) hface
  have hM' : 0 < M' := hγ'.pos
  have hm : 0 < m := hΛ.pos
  -- the point `B₄`
  have hrange : (range fun s => τ (s, 0)) = range fun s => (β s : S) :=
    congrArg range (funext hτβ)
  -- periodicity of the sides of the pieces
  have ha_add : ∀ κ, a (κ + m) = a κ := fun κ => by
    rw [← (hJf (κ + m)).2.1, hJadd, hγ'.a_add, (hJf κ).2.1]
  have hb_add : ∀ κ, b (κ + m) = b κ := fun κ => by
    rw [← (hJf (κ + m)).2.2, hJadd, hγ'.b_add, (hJf κ).2.2]
  -- the two kinds of passages
  obtain ⟨fw, hfw⟩ : ∃ fw : ℤ → Prop, ∀ κ, fw κ ↔ (f κ = fβ m₀ ∧ a κ = aβ m₀ + 2) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨bw, hbw⟩ : ∃ bw : ℤ → Prop,
      ∀ κ, bw κ ↔ (f (κ + 1) = fβ m₀ ∧ b (κ + 1) = aβ m₀ + 2) := ⟨_, fun _ => Iff.rfl⟩
  have hfw_add : ∀ κ, fw (κ + m) ↔ fw κ := fun κ => by
    rw [hfw, hfw, hΛ.f_add, ha_add]
  have hbw_add : ∀ κ, bw (κ + m) ↔ bw κ := fun κ => by
    rw [hbw, hbw, show κ + (m : ℤ) + 1 = κ + 1 + m by ring, hΛ.f_add, hb_add]
  have hfw_not : ∀ κ, fw κ → ¬ bw κ := fun κ h1 h2 => by
    rw [hfw] at h1
    rw [hbw] at h2
    refine (hside κ).1 ?_
    rw [h1.1, h2.1, (hpass κ h1.1).1 h1.2, (hpass (κ + 1) h2.1).2 h2.2]
  -- the lengths of the blocks
  have hJN : ∀ κ, ¬ fw κ → ¬ bw κ → J (κ + 1) = J κ + 1 := fun κ h1 h2 =>
    hJ0 κ (fun h => h1 ((hfw κ).2 h)) fun h => h2 ((hbw κ).2 h)
  have hJP : ∀ κ, fw κ ∨ bw κ → J (κ + 1) = J κ + (m₀ + 2) := fun κ h => by
    rcases h with h | h
    · have := (hJfwd κ ((hfw κ).1 h).1 ((hfw κ).1 h).2).1
      omega
    · have := (hJbwd κ ((hbw κ).1 h).1 ((hbw κ).1 h).2).1
      omega
  have hFW : ∀ κ, fw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 →
      f' (J κ + r) = fβ (m₀ - r) ∧ a' (J κ + r) = bβ (m₀ - r) ∧
        b' (J κ + r) = aβ (m₀ - r) := fun κ h r hr1 hr2 => by
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = 1 + i := ⟨(r - 1).toNat, by omega⟩
    have h1 := (hJfwd κ ((hfw κ).1 h).1 ((hfw κ).1 h).2).2 i (by omega)
    have e1 : J κ + 1 + (i : ℤ) = J κ + (1 + i) := by ring
    have e2 : (m₀ : ℤ) - 1 - i = m₀ - (1 + i) := by ring
    rwa [e1, e2] at h1
  have hBW : ∀ κ, bw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 →
      f' (J κ + r) = fβ (m₀ + r - 1) ∧ a' (J κ + r) = aβ (m₀ + r - 1) ∧
        b' (J κ + r) = bβ (m₀ + r - 1) := fun κ h r hr1 hr2 => by
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = 1 + i := ⟨(r - 1).toNat, by omega⟩
    have h1 := (hJbwd κ ((hbw κ).1 h).1 ((hbw κ).1 h).2).2 i (by omega)
    have e1 : J κ + 1 + (i : ℤ) = J κ + (1 + i) := by ring
    have e2 : (m₀ : ℤ) + i = m₀ + (1 + i) - 1 := by ring
    rwa [e1, e2] at h1
  -- the block of an index
  choose blk hblk using exists_le_lt_of_strictMono_int hJ
  have blk_eq : ∀ j κ, J κ ≤ j → j < J (κ + 1) → blk j = κ := fun j κ h1 h2 =>
    eq_of_le_of_lt_of_strictMono_int hJ (hblk j).1 (hblk j).2 h1 h2
  have blk_add : ∀ j, blk (j + M') = blk j + m := fun j => by
    refine blk_eq _ _ ?_ ?_
    · rw [hJadd]
      linarith [(hblk j).1]
    · rw [show blk j + (m : ℤ) + 1 = blk j + 1 + m by ring, hJadd]
      linarith [(hblk j).2]
  have blk_J : ∀ κ, blk (J κ) = κ := fun κ => blk_eq _ _ le_rfl (hJ (by omega))
  have hcases : ∀ j, (∃ κ, j = J κ) ∨
      ∃ κ r, (fw κ ∨ bw κ) ∧ 1 ≤ r ∧ r ≤ (m₀ : ℤ) + 1 ∧ j = J κ + r := fun j => by
    obtain ⟨κ, h1, h2⟩ := exists_le_lt_of_strictMono_int hJ j
    by_cases h0 : j = J κ
    · exact Or.inl ⟨κ, h0⟩
    · by_cases hp : fw κ ∨ bw κ
      · have := hJP κ hp
        exact Or.inr ⟨κ, j - J κ, hp, by omega, by omega, by ring⟩
      · have := hJN κ (fun h => hp (Or.inl h)) fun h => hp (Or.inr h)
        omega
  -- periodicity of the cut structure of `β`
  have htβ_neg : tβ (-1) = tβ m₀ - 1 := by
    have h1 := hβ.t_add (-1)
    rw [show (-1 : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ by push_cast; ring] at h1
    linarith
  have htβ_two : tβ (m₀ + (m₀ + 1)) = tβ m₀ + 1 := by
    have h1 := hβ.t_add m₀
    rwa [show (m₀ : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ + (m₀ + 1) by push_cast; ring] at h1
  -- the two collars and the side of `β` on which a curve runs
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ → Filter ℝ → (ℝ → S) → Prop, ∀ cv G g, CS cv G g ↔
      ((cv = 0 ∧ ∀ᶠ s in G, g s ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
        (cv = ε ∧ ∀ᶠ s in G, g s ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0))) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hCSmono : ∀ cv (G G' : Filter ℝ) (g g' : ℝ → S), CS cv G g →
      (∀ X : Set S, (∀ᶠ u in G, g u ∈ X) → ∀ᶠ s in G', g' s ∈ X) → CS cv G' g' :=
    fun cv G G' g g' h hX => by
      rw [hCS] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hX _ h2⟩
      · exact Or.inr ⟨h1, hX _ h2⟩
  obtain ⟨c₀, hc₀, hε, hA, hB⟩ : ∃ c₀ : ℝ, (c₀ = 0 ∨ c₀ = 1) ∧ (ε = 1 ∨ ε = -1) ∧
      CS c₀ (𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)))
        (fun u => T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u)) ∧
      CS (c₀ - 1) (𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)))
        (fun u => T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u)) := by
    rcases hcross with ⟨hε, hL, hR⟩ | ⟨hε, hL, hR⟩
    · exact ⟨0, Or.inl rfl, Or.inr hε, (hCS _ _ _).2 (Or.inl ⟨rfl, hL⟩),
        (hCS _ _ _).2 (Or.inr ⟨by rw [hε]; norm_num, hR⟩)⟩
    · exact ⟨1, Or.inr rfl, Or.inl hε, (hCS _ _ _).2 (Or.inr ⟨hε.symm, hL⟩),
        (hCS _ _ _).2 (Or.inl ⟨by norm_num, hR⟩)⟩
  -- the numbers `c`
  obtain ⟨cc, hcc⟩ : ∃ cc : ℤ → ℤ → ℝ, ∀ κ i, cc κ i =
      if fw κ then c₀ + tβ (m₀ - i) - tβ m₀
      else if bw κ then c₀ - 1 + tβ (m₀ + i) - tβ m₀ else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ, ∀ j, c j =
      if j = J (blk j) then cc (blk j - 1) (m₀ + 1) else cc (blk j) (j - J (blk j) - 1) :=
    ⟨_, fun _ => rfl⟩
  have hcc_add : ∀ κ i, cc (κ + m) i = cc κ i := fun κ i => by
    rw [hcc, hcc]
    simp only [hfw_add, hbw_add]
  have hc_add : ∀ j, c (j + M') = c j := fun j => by
    have e1 : (j + (M' : ℤ) = J (blk j) + M') ↔ j = J (blk j) :=
      ⟨fun h => by omega, fun h => by omega⟩
    have e2 : blk j + (m : ℤ) - 1 = blk j - 1 + m := by ring
    have e3 : j + (M' : ℤ) - (J (blk j) + M') - 1 = j - J (blk j) - 1 := by ring
    rw [hc, hc, blk_add, hJadd, e2, e3, hcc_add, hcc_add]
    simp only [e1]
  have c_J : ∀ κ, c (J κ) = cc (κ - 1) (m₀ + 1) := fun κ => by
    rw [hc, blk_J, if_pos rfl]
  have c_in : ∀ κ r, 1 ≤ r → J κ + r < J (κ + 1) → c (J κ + r) = cc κ (r - 1) :=
    fun κ r h1 h2 => by
      rw [hc, blk_eq (J κ + r) κ (by omega) h2, if_neg (by omega),
        show J κ + r - J κ - 1 = r - 1 by ring]
  have c_fw : ∀ κ, fw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 2 →
      c (J κ + r) = c₀ + tβ (m₀ - r + 1) - tβ m₀ := fun κ h r h1 h2 => by
    have hJ' := hJP κ (Or.inl h)
    rcases h2.lt_or_eq with h3 | h3
    · rw [c_in κ r h1 (by omega), hcc, if_pos h, show (m₀ : ℤ) - (r - 1) = m₀ - r + 1 by ring]
    · have e : J κ + r = J (κ + 1) := by omega
      rw [e, c_J, show κ + 1 - 1 = κ by ring, hcc, if_pos h, h3,
        show (m₀ : ℤ) - (m₀ + 1) = m₀ - (m₀ + 2) + 1 by ring]
  have c_bw : ∀ κ, bw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 2 →
      c (J κ + r) = c₀ - 1 + tβ (m₀ + r - 1) - tβ m₀ := fun κ h r h1 h2 => by
    have hJ' := hJP κ (Or.inr h)
    have hn : ¬ fw κ := fun h' => hfw_not κ h' h
    rcases h2.lt_or_eq with h3 | h3
    · rw [c_in κ r h1 (by omega), hcc, if_neg hn, if_pos h,
        show (m₀ : ℤ) + (r - 1) = m₀ + r - 1 by ring]
    · have e : J κ + r = J (κ + 1) := by omega
      rw [e, c_J, show κ + 1 - 1 = κ by ring, hcc, if_neg hn, if_pos h, h3,
        show (m₀ : ℤ) + (m₀ + 1) = m₀ + (m₀ + 2) - 1 by ring]
  -- the times of the re-routed curve on the strips of `γ'`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℤ → ℝ,
      ∀ j, θ j = if j = J (blk j) then t (blk j) else t (blk j + 1) := ⟨_, fun _ => rfl⟩
  have θ_J : ∀ κ, θ (J κ) = t κ := fun κ => by rw [hθ, blk_J, if_pos rfl]
  have θ_in : ∀ κ r, 1 ≤ r → J κ + r < J (κ + 1) → θ (J κ + r) = t (κ + 1) :=
    fun κ r h1 h2 => by
      rw [hθ, blk_eq (J κ + r) κ (by omega) h2, if_neg (by omega)]
  have θ_succ : ∀ κ, θ (J κ + 1) = t (κ + 1) := fun κ => by
    by_cases h : J κ + 1 < J (κ + 1)
    · exact θ_in κ 1 le_rfl h
    · have e : J κ + 1 = J (κ + 1) := by
        have := hJ (show κ < κ + 1 by omega)
        omega
      rw [e, θ_J]
  have θ_pause : ∀ κ r, 1 ≤ r → J κ + r < J (κ + 1) → θ (J κ + r + 1) = t (κ + 1) :=
    fun κ r h1 h2 => by
      rcases eq_or_lt_of_le (show J κ + r + 1 ≤ J (κ + 1) by omega) with h3 | h3
      · rw [h3, θ_J]
      · rw [add_assoc, θ_in κ (r + 1) (by omega) (by omega)]
  have hθadd : ∀ j, θ (j + M') = θ j + 1 := fun j => by
    have e1 : (j + (M' : ℤ) = J (blk j) + M') ↔ j = J (blk j) :=
      ⟨fun h => by omega, fun h => by omega⟩
    rw [hθ, hθ, blk_add, hJadd, show blk j + (m : ℤ) + 1 = blk j + 1 + m by ring, hΛ.t_add,
      hΛ.t_add]
    simp only [e1]
    split_ifs <;> rfl
  have ht'lt : ∀ j, t' j < t' (j + 1) := fun j => hγ'.strictMono (by omega)
  obtain ⟨φ, hφ, hφv, hφ1⟩ := exists_reparam_affine hM' hγ'.strictMono hγ'.t_add hθadd
  have φ_travel : ∀ κ, ∀ s ∈ Icc (t' (J κ)) (t' (J κ + 1)),
      φ s = t κ + (s - t' (J κ)) / (t' (J κ + 1) - t' (J κ)) * (t (κ + 1) - t κ) :=
    fun κ s hs => by rw [hφv (J κ) s hs, θ_J, θ_succ]
  have φ_pause : ∀ κ r, 1 ≤ r → J κ + r < J (κ + 1) →
      ∀ s ∈ Icc (t' (J κ + r)) (t' (J κ + r + 1)), φ s = t (κ + 1) := fun κ r h1 h2 s hs => by
    rw [hφv (J κ + r) s hs, θ_in κ r h1 h2, θ_pause κ r h1 h2, sub_self, mul_zero, add_zero]
  have φ_mem : ∀ κ, ∀ s ∈ Icc (t' (J κ)) (t' (J κ + 1)), φ s ∈ Icc (t κ) (t (κ + 1)) :=
    fun κ s hs => by
      rw [φ_travel κ s hs]
      have hl := div_sub_mem_Icc (ht'lt (J κ)) hs
      exact interp_mem_Icc (ht (by omega)).le hl.1 hl.2
  have φ_memo : ∀ κ, ∀ s ∈ Ioo (t' (J κ)) (t' (J κ + 1)), φ s ∈ Ioo (t κ) (t (κ + 1)) :=
    fun κ s hs => by
      rw [φ_travel κ s ⟨hs.1.le, hs.2.le⟩]
      have hd : 0 < t' (J κ + 1) - t' (J κ) := sub_pos.2 (ht'lt _)
      have hl0 : 0 < (s - t' (J κ)) / (t' (J κ + 1) - t' (J κ)) :=
        div_pos (sub_pos.2 hs.1) hd
      have hl1 : (s - t' (J κ)) / (t' (J κ + 1) - t' (J κ)) < 1 :=
        (div_lt_one hd).2 (by linarith [hs.2])
      have hk : 0 < t (κ + 1) - t κ := sub_pos.2 (ht (by omega))
      constructor <;> nlinarith
  have φ_left : ∀ κ, φ (t' (J κ)) = t κ := fun κ => by
    rw [φ_travel κ _ ⟨le_rfl, (ht'lt _).le⟩, sub_self, zero_div, zero_mul, add_zero]
  have φ_right : ∀ κ, φ (t' (J κ + 1)) = t (κ + 1) := fun κ => by
    rw [φ_travel κ _ ⟨(ht'lt _).le, le_rfl⟩, div_self (sub_pos.2 (ht'lt _)).ne']
    ring
  have φ_tendsto_right : ∀ κ, Tendsto φ (𝓝[>] (t' (J κ))) (𝓝[>] (t κ)) := fun κ => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← φ_left κ]
      exact hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (ht'lt (J κ))] with s hs
      exact (φ_memo κ s hs).1
  have φ_tendsto_left : ∀ κ, Tendsto φ (𝓝[<] (t' (J κ + 1))) (𝓝[<] (t (κ + 1))) := fun κ => by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← φ_right κ]
      exact hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (ht'lt (J κ))] with s hs
      exact (φ_memo κ s hs).2
  -- the phases along the pauses
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℝ → ℝ, ∀ j s,
      w j s = c j + (s - t' j) / (t' (j + 1) - t' j) * (c (j + 1) - c j) := ⟨_, fun _ _ => rfl⟩
  have hw_add : ∀ j s, w (j + M') (s + 1) = w j s := fun j s => by
    rw [hw, hw, show j + (M' : ℤ) + 1 = j + 1 + M' by ring, hc_add, hc_add, hγ'.t_add,
      hγ'.t_add, show s + 1 - (t' j + 1) = s - t' j by ring,
      show t' (j + 1) + 1 - (t' j + 1) = t' (j + 1) - t' j by ring]
  have hw_left : ∀ j, w j (t' j) = c j := fun j => by
    rw [hw, sub_self, zero_div, zero_mul, add_zero]
  have hw_right : ∀ j, w j (t' (j + 1)) = c (j + 1) := fun j => by
    rw [hw, div_self (sub_pos.2 (ht'lt j)).ne']
    ring
  have hw_cont : ∀ j, Continuous (w j) := fun j => by
    have e : w j = fun s => c j + (s - t' j) / (t' (j + 1) - t' j) * (c (j + 1) - c j) :=
      funext (hw j)
    rw [e]
    fun_prop
  -- the parameter of `β` along a pause
  have hρfw : ∀ κ, fw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 → ∀ s,
      tβ m₀ + w (J κ + r) s - c₀ = tβ (m₀ - r + 1) +
        (s - t' (J κ + r)) / (t' (J κ + r + 1) - t' (J κ + r)) *
          (tβ (m₀ - r) - tβ (m₀ - r + 1)) := fun κ h r h1 h2 s => by
    have e := c_fw κ h (r + 1) (by omega) (by omega)
    rw [← add_assoc, show (m₀ : ℤ) - (r + 1) + 1 = m₀ - r by ring] at e
    rw [hw, c_fw κ h r h1 (by omega), e]
    ring
  have hρfw_mem : ∀ κ, fw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 →
      ∀ s ∈ Icc (t' (J κ + r)) (t' (J κ + r + 1)),
        tβ m₀ + w (J κ + r) s - c₀ ∈ Icc (tβ (m₀ - r)) (tβ (m₀ - r + 1)) :=
    fun κ h r h1 h2 s hs => by
      rw [hρfw κ h r h1 h2 s]
      have hl := div_sub_mem_Icc (ht'lt (J κ + r)) hs
      exact interp_mem_Icc' (hβ.strictMono (by omega)).le hl.1 hl.2
  have hρbw : ∀ κ, bw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 → ∀ s,
      tβ m₀ + w (J κ + r) s - (c₀ - 1) = tβ (m₀ + r - 1) +
        (s - t' (J κ + r)) / (t' (J κ + r + 1) - t' (J κ + r)) *
          (tβ (m₀ + r - 1 + 1) - tβ (m₀ + r - 1)) := fun κ h r h1 h2 s => by
    have e := c_bw κ h (r + 1) (by omega) (by omega)
    rw [← add_assoc, show (m₀ : ℤ) + (r + 1) - 1 = m₀ + r - 1 + 1 by ring] at e
    rw [hw, c_bw κ h r h1 (by omega), e]
    ring
  have hρbw_mem : ∀ κ, bw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 →
      ∀ s ∈ Icc (t' (J κ + r)) (t' (J κ + r + 1)),
        tβ m₀ + w (J κ + r) s - (c₀ - 1) ∈ Icc (tβ (m₀ + r - 1)) (tβ (m₀ + r - 1 + 1)) :=
    fun κ h r h1 h2 s hs => by
      rw [hρbw κ h r h1 h2 s]
      have hl := div_sub_mem_Icc (ht'lt (J κ + r)) hs
      exact interp_mem_Icc (hβ.strictMono (by omega)).le hl.1 hl.2
  -- the paths of the pieces of the curve with the pieces of `β` inserted
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ → ℝ → Fin 3 → ℝ, ∀ j s, Y j s =
      if j = J (blk j) then z (blk j) (φ s)
      else if fw (blk j) then yβ (m₀ - (j - J (blk j))) (tβ m₀ + w j s - c₀)
      else yβ (m₀ + (j - J (blk j)) - 1) (tβ m₀ + w j s - (c₀ - 1)) := ⟨_, fun _ _ => rfl⟩
  have Y_J : ∀ κ s, Y (J κ) s = z κ (φ s) := fun κ s => by rw [hY, blk_J, if_pos rfl]
  have Y_fw : ∀ κ, fw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 → ∀ s,
      Y (J κ + r) s = yβ (m₀ - r) (tβ m₀ + w (J κ + r) s - c₀) := fun κ h r h1 h2 s => by
    have hJ' := hJP κ (Or.inl h)
    rw [hY, blk_eq (J κ + r) κ (by omega) (by omega), if_neg (by omega), if_pos h,
      show J κ + r - J κ = r by ring]
  have Y_bw : ∀ κ, bw κ → ∀ r : ℤ, 1 ≤ r → r ≤ m₀ + 1 → ∀ s,
      Y (J κ + r) s = yβ (m₀ + r - 1) (tβ m₀ + w (J κ + r) s - (c₀ - 1)) :=
    fun κ h r h1 h2 s => by
      have hJ' := hJP κ (Or.inr h)
      rw [hY, blk_eq (J κ + r) κ (by omega) (by omega), if_neg (by omega),
        if_neg fun h' => hfw_not κ h' h, show J κ + r - J κ = r by ring]
  have hY_add : ∀ j s, Y (j + M') (s + 1) = Y j s := fun j s => by
    rcases hcases j with ⟨κ, rfl⟩ | ⟨κ, r, hp, hr1, hr2, rfl⟩
    · rw [← hJadd, Y_J, Y_J, hφ1, hΛ.y_add]
    · have e : J κ + r + (M' : ℤ) = J (κ + m) + r := by
        rw [hJadd]
        ring
      rcases hp with h | h
      · rw [e, Y_fw (κ + m) ((hfw_add κ).2 h) r hr1 hr2, Y_fw κ h r hr1 hr2, ← e, hw_add]
      · rw [e, Y_bw (κ + m) ((hbw_add κ).2 h) r hr1 hr2, Y_bw κ h r hr1 hr2, ← e, hw_add]
  have hY_cont : ∀ j, ContinuousOn (Y j) (Icc (t' j) (t' (j + 1))) := fun j => by
    rcases hcases j with ⟨κ, rfl⟩ | ⟨κ, r, hp, hr1, hr2, rfl⟩
    · exact ((hΛ.continuousOn κ).comp hφ.continuousOn fun s hs => φ_mem κ s hs).congr
        fun s _ => Y_J κ s
    · rcases hp with h | h
      · exact ((hβ.contDiffOn (m₀ - r)).continuousOn.comp
          ((continuous_const.add (hw_cont _)).sub continuous_const).continuousOn
          fun s hs => hρfw_mem κ h r hr1 hr2 s hs).congr fun s _ => Y_fw κ h r hr1 hr2 s
      · exact ((hβ.contDiffOn (m₀ + r - 1)).continuousOn.comp
          ((continuous_const.add (hw_cont _)).sub continuous_const).continuousOn
          fun s hs => hρbw_mem κ h r hr1 hr2 s hs).congr fun s _ => Y_bw κ h r hr1 hr2 s
  have hY_mem : ∀ j, ∀ s ∈ Icc (t' j) (t' (j + 1)), Y j s ∈ stdSimplex ℝ (Fin 3) :=
    fun j s hs => by
      rcases hcases j with ⟨κ, rfl⟩ | ⟨κ, r, hp, hr1, hr2, rfl⟩
      · rw [Y_J]
        exact hΛ.mem (φ_mem κ s hs)
      · rcases hp with h | h
        · rw [Y_fw κ h r hr1 hr2]
          exact hβP.mem (hρfw_mem κ h r hr1 hr2 s hs)
        · rw [Y_bw κ h r hr1 hr2]
          exact hβP.mem (hρbw_mem κ h r hr1 hr2 s hs)
  -- the junctions of the pieces
  have haβ_neg : aβ (-1) = aβ m₀ := by
    have h1 := hβ.a_add (-1)
    rw [show (-1 : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ by push_cast; ring] at h1
    exact h1.symm
  have hyβ_neg : yβ (-1) (tβ (-1)) = yβ m₀ (tβ m₀) := by
    have h1 := hβ.y_add (-1) (tβ (-1))
    rw [show (-1 : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ by push_cast; ring,
      show tβ (-1) + 1 = tβ m₀ by linarith] at h1
    exact h1.symm
  have haβ_two : aβ (m₀ + (m₀ + 1)) = aβ m₀ := by
    have h1 := hβ.a_add m₀
    rwa [show (m₀ : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ + (m₀ + 1) by push_cast; ring] at h1
  have hyβ_two : yβ (m₀ + (m₀ + 1)) (tβ (m₀ + (m₀ + 1))) = yβ m₀ (tβ m₀) := by
    have h1 := hβ.y_add m₀ (tβ m₀)
    rwa [show (m₀ : ℤ) + ((m₀ + 1 : ℕ) : ℤ) = m₀ + (m₀ + 1) by push_cast; ring,
      ← htβ_two] at h1
  have hY_flip : ∀ j, IsSideFlip (b' j) (a' (j + 1)) (Y j (t' (j + 1)))
      (Y (j + 1) (t' (j + 1))) := fun j => by
    rcases hcases j with ⟨κ, rfl⟩ | ⟨κ, r, hp, hr1, hr2, rfl⟩
    · rw [Y_J, φ_right, (hJf κ).2.2]
      by_cases hp : fw κ ∨ bw κ
      · rcases hp with h | h
        · obtain ⟨hf, ha⟩ := (hfw κ).1 h
          have e : tβ m₀ + c (J κ + 1) - c₀ = tβ m₀ := by
            rw [c_fw κ h 1 le_rfl (by omega), sub_add_cancel]
            ring
          rw [(hFW κ h 1 le_rfl (by omega)).2.1, Y_fw κ h 1 le_rfl (by omega), hw_left, e,
            (hfwd κ hf ha).1, (hpass κ hf).1 ha]
          have h1 := (hβ.isSideFlip_succ (m₀ - 1)).symm
          rw [sub_add_cancel] at h1
          exact h1
        · obtain ⟨hf, hb⟩ := (hbw κ).1 h
          have e : tβ m₀ + c (J κ + 1) - (c₀ - 1) = tβ m₀ := by
            rw [c_bw κ h 1 le_rfl (by omega), add_sub_cancel_right]
            ring
          rw [(hBW κ h 1 le_rfl (by omega)).2.1, Y_bw κ h 1 le_rfl (by omega), hw_left, e,
            add_sub_cancel_right, (hbwd κ hf hb).1]
          have h1 := hflip κ
          rw [(hbwd κ hf hb).1, (hbwd κ hf hb).2.1, (hpass (κ + 1) hf).2 hb] at h1
          exact h1
      · rw [← hJN κ (fun h => hp (Or.inl h)) fun h => hp (Or.inr h), Y_J, φ_left,
          (hJf (κ + 1)).2.1]
        exact hflip κ
    · have hJ' := hJP κ hp
      rcases hp with h | h
      · obtain ⟨hf, ha⟩ := (hfw κ).1 h
        have e : tβ m₀ + w (J κ + r) (t' (J κ + r + 1)) - c₀ = tβ (m₀ - r) := by
          rw [hρfw κ h r hr1 hr2, div_self (sub_pos.2 (ht'lt _)).ne']
          ring
        rw [(hFW κ h r hr1 hr2).2.2, Y_fw κ h r hr1 hr2, e]
        rcases hr2.lt_or_eq with hr3 | hr3
        · have e' : (m₀ : ℤ) - (r + 1) + 1 = m₀ - r := by ring
          have e2 : tβ m₀ + c (J κ + (r + 1)) - c₀ = tβ (m₀ - r) := by
            rw [c_fw κ h (r + 1) (by omega) (by omega), e']
            ring
          rw [add_assoc, (hFW κ h (r + 1) (by omega) (by omega)).2.1,
            Y_fw κ h (r + 1) (by omega) (by omega), hw_left, e2]
          have h1 := (hβ.isSideFlip_succ (m₀ - (r + 1))).symm
          rw [e'] at h1
          exact h1
        · have e2 : J κ + r + 1 = J (κ + 1) := by omega
          have e3 : (m₀ : ℤ) - r = -1 := by omega
          rw [e2, Y_J, φ_left, (hJf (κ + 1)).2.1, (hfwd κ hf ha).2.1, e3, haβ_neg, hyβ_neg]
          have h1 := hflip κ
          rw [(hpass κ hf).1 ha, (hfwd κ hf ha).1, (hfwd κ hf ha).2.1] at h1
          exact h1
      · obtain ⟨hf, hb⟩ := (hbw κ).1 h
        have e : tβ m₀ + w (J κ + r) (t' (J κ + r + 1)) - (c₀ - 1) = tβ (m₀ + r - 1 + 1) := by
          rw [hρbw κ h r hr1 hr2, div_self (sub_pos.2 (ht'lt _)).ne']
          ring
        rw [(hBW κ h r hr1 hr2).2.2, Y_bw κ h r hr1 hr2, e]
        rcases hr2.lt_or_eq with hr3 | hr3
        · have e' : (m₀ : ℤ) + (r + 1) - 1 = m₀ + r - 1 + 1 := by ring
          have e2 : tβ m₀ + c (J κ + (r + 1)) - (c₀ - 1) = tβ (m₀ + r - 1 + 1) := by
            rw [c_bw κ h (r + 1) (by omega) (by omega), e']
            ring
          rw [add_assoc, (hBW κ h (r + 1) (by omega) (by omega)).2.1,
            Y_bw κ h (r + 1) (by omega) (by omega), hw_left, e2, e']
          exact hβ.isSideFlip_succ (m₀ + r - 1)
        · have e2 : J κ + r + 1 = J (κ + 1) := by omega
          have e3 : (m₀ : ℤ) + r - 1 + 1 = m₀ + (m₀ + 1) := by omega
          rw [e2, Y_J, φ_left, (hJf (κ + 1)).2.1, (hbwd κ hf hb).2.1, (hpass (κ + 1) hf).2 hb]
          have h1 := hβ.isSideFlip_succ (m₀ + r - 1)
          rw [e3, haβ_two, hyβ_two] at h1
          rw [e3]
          exact h1
  have hne' : ∀ j, (f' j, b' j) ≠ (f' (j + 1), a' (j + 1)) := hγ'.side_ne
  have hsd' : ∀ j, T.side (f' j) (b' j) = T.side (f' (j + 1)) (a' (j + 1)) := fun j => by
    rw [← hST.side_eq]
    exact hγ'.side_eq j
  obtain ⟨δ, hδ⟩ := T.exists_isPiecewiseLift hM' hγ'.strictMono.monotone hγ'.t_add
    hγ'.f_add hY_add hY_cont hY_mem fun j h1 h2 =>
      T.faceMap_eq_of_isSideFlip (hne' j) (hsd' j) (hY_flip j) h1 h2
  have h3 : LoopHomotopic δ fun s => (γ' s : S) :=
    hδ.loopHomotopic_of_isSideFlip hγ'P fun j =>
      ⟨b' j, a' (j + 1), hne' j, hsd' j, hY_flip j, hγ'.isSideFlip_succ j⟩
  -- the base point of the passages, and the sides of `β` at the two ends of a passage
  have hB4 : ∀ κ, fw κ ∨ bw κ → Λ (t (κ + 1)) = τ (tβ m₀, 0) := fun κ hp => by
    rw [hτβ, hβP.eq_faceMapD x₀ (j := m₀) ⟨le_rfl, (hβ.strictMono (by omega)).le⟩]
    rcases hp with h | h
    · obtain ⟨hf, ha⟩ := (hfw κ).1 h
      rw [hΛ.eq_faceMapD x₀ (j := κ) ⟨(ht (by omega)).le, le_rfl⟩, (hfwd κ hf ha).1, hf]
    · obtain ⟨hf, hb⟩ := (hbw κ).1 h
      rw [hΛ.eq_faceMapD x₀ (j := κ + 1) ⟨le_rfl, (ht (by omega)).le⟩, (hbwd κ hf hb).2.1, hf]
  have hPA : ∀ κ, fw κ ∨ bw κ → CS (c (J κ + 1)) (𝓝[<] (t (κ + 1))) Λ := fun κ hp => by
    rcases hp with h | h
    · obtain ⟨hf, ha⟩ := (hfw κ).1 h
      have e : c (J κ + 1) = c₀ := by
        rw [c_fw κ h 1 le_rfl (by omega), sub_add_cancel]
        ring
      rw [e]
      exact hCSmono _ _ _ _ _ hA fun X => ((hfwd κ hf ha).2.2 X).1
    · obtain ⟨hf, hb⟩ := (hbw κ).1 h
      have e : c (J κ + 1) = c₀ - 1 := by
        rw [c_bw κ h 1 le_rfl (by omega), add_sub_cancel_right]
        ring
      rw [e]
      exact hCSmono _ _ _ _ _ hB fun X => ((hbwd κ hf hb).2.2 X).1
  have hPL : ∀ κ, fw κ ∨ bw κ → CS (c (J (κ + 1))) (𝓝[>] (t (κ + 1))) Λ := fun κ hp => by
    have hJ' := hJP κ hp
    rcases hp with h | h
    · obtain ⟨hf, ha⟩ := (hfw κ).1 h
      have e : c (J (κ + 1)) = c₀ - 1 := by
        rw [hJ', c_fw κ h (m₀ + 2) (by omega) le_rfl,
          show (m₀ : ℤ) - (m₀ + 2) + 1 = -1 by ring, htβ_neg]
        ring
      rw [e]
      exact hCSmono _ _ _ _ _ hB fun X => ((hfwd κ hf ha).2.2 X).2
    · obtain ⟨hf, hb⟩ := (hbw κ).1 h
      have e : c (J (κ + 1)) = c₀ := by
        rw [hJ', c_bw κ h (m₀ + 2) (by omega) le_rfl,
          show (m₀ : ℤ) + (m₀ + 2) - 1 = m₀ + (m₀ + 1) by ring, htβ_two]
        ring
      rw [e]
      exact hCSmono _ _ _ _ _ hA fun X => ((hbwd κ hf hb).2.2 X).2
  -- the phases `c₀` and `c₀ - 1` are integers
  have hτc : ∀ x, τ (x - c₀, 0) = τ (x, 0) := fun x => by
    rcases hc₀ with rfl | rfl
    · rw [sub_zero]
    · rw [← hτper (x - 1) 0, sub_add_cancel]
  have hτc' : ∀ x, τ (x - (c₀ - 1), 0) = τ (x, 0) := fun x => by
    rcases hc₀ with rfl | rfl
    · rw [show x - ((0 : ℝ) - 1) = x + 1 by ring, hτper]
    · rw [sub_self, sub_zero]
  -- the strips of the seam homotopy
  have hstrip : ∀ j,
      ((∀ s ∈ Ioo (t' j) (t' (j + 1)), Λ (φ s) ∉ range fun s => τ (s, 0)) ∧
        (∀ s ∈ Icc (t' j) (t' (j + 1)), δ s = Λ (φ s)) ∧
        (Λ (φ (t' j)) ∈ (range fun s => τ (s, 0)) → Λ (φ (t' j)) = τ (tβ m₀, 0) ∧
          ((c j = 0 ∧ ∀ᶠ s in 𝓝[>] (t' j), Λ (φ s) ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
           (c j = ε ∧ ∀ᶠ s in 𝓝[>] (t' j), Λ (φ s) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0)))) ∧
        (Λ (φ (t' (j + 1))) ∈ (range fun s => τ (s, 0)) →
          Λ (φ (t' (j + 1))) = τ (tβ m₀, 0) ∧
          ((c (j + 1) = 0 ∧ ∀ᶠ s in 𝓝[<] (t' (j + 1)), Λ (φ s) ∈ τ '' (univ ×ˢ Ioc 0 1)) ∨
           (c (j + 1) = ε ∧
              ∀ᶠ s in 𝓝[<] (t' (j + 1)), Λ (φ s) ∈ τ '' (univ ×ˢ Ico (-(1 / 3)) 0))))) ∨
      ((∀ s ∈ Icc (t' j) (t' (j + 1)), Λ (φ s) = τ (tβ m₀, 0)) ∧
        ContinuousOn (w j) (Icc (t' j) (t' (j + 1))) ∧ w j (t' j) = c j ∧
        w j (t' (j + 1)) = c (j + 1) ∧
        ∀ s ∈ Icc (t' j) (t' (j + 1)), δ s = τ (tβ m₀ + w j s, 0)) := fun j => by
    rcases hcases j with ⟨κ, rfl⟩ | ⟨κ, r, hp, hr1, hr2, rfl⟩
    · refine Or.inl ⟨fun s hs hmem => ?_, fun s hs => ?_, fun hmem => ?_, fun hmem => ?_⟩
      · have h1 := φ_memo κ s hs
        rw [hrange] at hmem
        rcases hoff κ (φ s) ⟨h1.1.le, h1.2.le⟩ hmem with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact h1.1.ne' h2
        · exact h1.2.ne h2
      · rw [hδ.eq_faceMapD x₀ hs, Y_J, (hJf κ).1, hΛ.eq_faceMapD x₀ (φ_mem κ s hs)]
      · rw [φ_left] at hmem ⊢
        rw [hrange] at hmem
        have hp : fw (κ - 1) ∨ bw (κ - 1) := by
          rcases hoff κ (t κ) ⟨le_rfl, (ht (by omega)).le⟩ hmem with ⟨-, h2⟩ | ⟨h2, -⟩
          · rcases h2 with h2 | h2
            · exact Or.inl ((hfw _).2 h2)
            · refine Or.inr ((hbw _).2 ?_)
              rwa [sub_add_cancel]
          · exact absurd h2 (ht (by omega)).ne
        have h4 := hB4 (κ - 1) hp
        have h5 := hPL (κ - 1) hp
        rw [sub_add_cancel] at h4 h5
        exact ⟨h4, (hCS _ _ _).1 (hCSmono _ _ _ _ _ h5 fun X hX =>
          (φ_tendsto_right κ).eventually hX)⟩
      · rw [φ_right] at hmem ⊢
        rw [hrange] at hmem
        have hp : fw κ ∨ bw κ := by
          rcases hoff κ (t (κ + 1)) ⟨(ht (by omega)).le, le_rfl⟩ hmem with ⟨h2, -⟩ | ⟨-, h2⟩
          · exact absurd h2 (ht (by omega)).ne'
          · rcases h2 with h2 | h2
            · exact Or.inl ((hfw _).2 h2)
            · exact Or.inr ((hbw _).2 h2)
        exact ⟨hB4 κ hp, (hCS _ _ _).1 (hCSmono _ _ _ _ _ (hPA κ hp) fun X hX =>
          (φ_tendsto_left κ).eventually hX)⟩
    · have hJ' := hJP κ hp
      refine Or.inr ⟨fun s hs => ?_, (hw_cont _).continuousOn, hw_left _, hw_right _,
        fun s hs => ?_⟩
      · rw [φ_pause κ r hr1 (by omega) s hs]
        exact hB4 κ hp
      · rw [hδ.eq_faceMapD x₀ hs]
        rcases hp with h | h
        · rw [(hFW κ h r hr1 hr2).1, Y_fw κ h r hr1 hr2, ← hτc, hτβ,
            hβP.eq_faceMapD x₀ (hρfw_mem κ h r hr1 hr2 s hs)]
        · rw [(hBW κ h r hr1 hr2).1, Y_bw κ h r hr1 hr2, ← hτc', hτβ,
            hβP.eq_faceMapD x₀ (hρbw_mem κ h r hr1 hr2 s hs)]
  -- the three homotopies
  have hΛφ : Continuous fun s => Λ (φ s) := hΛ.continuous.comp hφ
  have hΛφp : Function.Periodic (fun s => Λ (φ s)) 1 := fun s => by
    simp only
    rw [hφ1, hΛ.periodic]
  have h1 : LoopHomotopic (fun s => Ψ (Λ (φ s))) δ :=
    loopHomotopic_of_seam (s₄ := tβ m₀) hε hτ hτper hK0 hK1 hKc hKout hKin hΨ hrot hrotτ hM'
      hγ'.strictMono hγ'.t_add hΛφ hΛφp hc_add hw_add hstrip
  have hΨΛ : Continuous fun s => Ψ (Λ s) := by
    obtain ⟨H, hH, h0, -, -⟩ := h1
    refine continuous_of_continuous_comp_reparam hφ hφ1 ?_
    have e : (fun s => Ψ (Λ (φ s))) = fun s => H (0, s) := funext fun s => (h0 s).symm
    rw [e]
    exact hH.comp (by fun_prop)
  have hΨΛp : Function.Periodic (fun s => Ψ (Λ s)) 1 := fun s => by
    simp only
    rw [hΛ.periodic s]
  have h2 : LoopHomotopic (fun s => Ψ (Λ (φ s))) fun s => Ψ (Λ s) :=
    LoopHomotopic.comp_reparam hΨΛ hΨΛp hφ hφ1
  exact (h2.symm.trans h1).trans h3

end Surface
