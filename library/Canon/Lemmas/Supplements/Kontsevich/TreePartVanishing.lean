/-
The tree part of the Kontsevich integral vanishes exactly as far as the Milnor invariants do.
-/
import Canon.Lemmas.Kontsevich.Milnor.TreeLevelEquiv

/-!
# Vanishing of the tree part and of the Milnor invariants

The logarithm of `Z^t` vanishes in the degrees below `k` if the Milnor invariants of length at most
`k` do (`Kontsevich.component_log_mem_cyclePart_of_isMilnorInvariant_zero`).  Here the converse is
proved: the terms of a group-like series are recovered from those of its logarithm modulo an ideal,
so the integral without framing has only diagrams with a cycle in these degrees, as that of the
vertical strands, and the Magnus expansions of the longitudes of the two agree.

## Main results

* `Supplements.forall_isMilnorInvariant_zero_iff`: the equivalence.
-/

open GradedCompletion Jacobi Jacobi.TangleSpace Kontsevich Kontsevich.stringLinkIntegral

noncomputable section

namespace Supplements

/-- Let `N` absorb multiplication on the left and let the term of degree `0` of `g` be `1`.  If
the terms of `log g` in the degrees `0 < n < k` lie in `N`, then so do those of `g`. -/
theorem component_mem_of_component_log_mem {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {N : Submodule R A}
    (hN : ∀ y, ∀ x ∈ N, y * x ∈ N) {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) {k : ℕ}
    (h : ∀ n, 0 < n → n < k → component 𝒜 n (log g) ∈ N) {n : ℕ} (hn0 : 0 < n) (hn : n < k) :
    component 𝒜 n g ∈ N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := component_log_sub_mem hN hg hn0 fun i hi0 hi => ih i hi hi0 (hi.trans hn)
    rw [← sub_sub_cancel (component 𝒜 n (log g)) (component 𝒜 n g)]
    exact Submodule.sub_mem _ (h n hn0 hn) h1

variable {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}

/-- A series of `B(m)` that represents `Z^t` of a tangle has the constant term `1`. -/
theorem component_zero_eq_one_of_isIntegralTreePart
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz : IsIntegralTreePart T 0 (component _ 0 z)) : component _ 0 z = 1 := by
  obtain ⟨b, -, hb, hbc⟩ := hz
  have h1 := congrArg (legCount ℂ (fun _ : Fin m => SiteKind.interval) fun _ => 1) hb
  rw [legCount_symmetrization, component_stringLinkIntegral, term_zero] at h1
  have h2 : legCount ℂ (fun _ : Fin m => SiteKind.interval) (fun _ => 1)
      (1 : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) = 1 := by
    change legCount ℂ _ _ (of ℂ _ (TangleDiagram.empty (Fin m))) = 1
    rw [legCount_of, if_pos]
    exact Fintype.card_empty
  have h3 := legCount_eq_zero_of_mem_cyclePart ℂ _ (fun _ => (1 : ℂ)) hbc
  rw [map_sub, h1, h2, sub_eq_zero] at h3
  rw [eq_smul_of_empty_of_mem_degreePart_zero ℂ _ (GradedCompletion.component_mem 0 z), h3,
    one_smul]
  rfl

/-- If for a series of `B(m)` that represents `Z^t` the logarithm for disjoint union has only
combinations of diagrams with a cycle in the degrees `0 < n < k`, then so has the integral without
framing. -/
theorem unframedTerm_mem_cyclePart {k : ℕ}
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz : ∀ n, IsIntegralTreePart T n (component _ n z))
    (hlog : ∀ n, 0 < n → n < k →
      component _ n (log z) ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk))
    {n : ℕ} (hn0 : 0 < n) (hn : n < k) :
    unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  have h1 := component_mem_of_component_log_mem
    (fun y x hx => stack_mem_cyclePart_right (forall_asterisk_free m) y hx)
    (component_zero_eq_one_of_isIntegralTreePart (hz 0)) hlog hn0 hn
  obtain ⟨b, -, hb, hbc⟩ := hz n
  have h2 := Submodule.sub_mem _ h1 hbc
  have h3 : term T 0 n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
    rwa [← component_stringLinkIntegral, ← hb,
      symmetrization_mem_cyclePart_iff _ _ _ (fun _ h => by cases h), ← sub_sub_cancel _ b]
  have h4 := Submodule.sub_mem _ h3 (term_zero_sub_unframedTerm_mem_cyclePart T n)
  rwa [sub_sub_cancel] at h4

/-- Let words of level `K` represent the zero-framed longitudes of a Morse string link.  If the
terms of degree `1, …, K` of the integral without framing are combinations of diagrams with a
cycle, then the words have no Magnus coefficient on the words of length `1, …, K`. -/
theorem wordCoeffL_magnus_eq_zero {K : ℕ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (w : Fin m → FreeGroup (Fin m)) (hw : ∀ j, hT.IsZeroFramedLongitudeWord K j (w j))
    (h : ∀ d, 0 < d → d ≤ K →
      unframedTerm T d ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    (I : List (Fin m)) (j : Fin m) (hI : I ≠ []) (hIK : I.length ≤ K) :
    FreeAlgebra.wordCoeffL ℤ (FreeMonoid.ofList I) (FreeGroup.magnus ℤ (Fin m) (w j) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) = 0 := by
  classical
  set V := TangleB.verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective
    hT.point_mem with hV
  have hVs : V.IsStringLink p :=
    ⟨rfl, fun i => by constructor <;> simp [hV, TangleB.verticalStrands_arc]⟩
  have hVw : ∀ j, hVs.IsZeroFramedLongitudeWord K j 1 := fun j =>
    ⟨map_one _, 1, _, TangleB.isParallel_verticalStrands T.height T.height_pos p
      hT.point_injective hT.point_mem j one_pos le_rfl, by
        rw [hVs.fromPath_longitudeLoop_eq_one _ (fun _ => neg_neg_of_pos one_pos)
          fun _ hq => (TangleB.verticalStrands_carrier_snd T.height T.height_pos p
            hT.point_injective hT.point_mem hq).ge, map_one, inv_one, one_mul, MulOpposite.op_one]
        exact Subgroup.one_mem _⟩
  have key := (Milnor.forall_unframedTerm_sub_mem_cyclePart_iff_magnus hT hVs hM
    (TangleB.isMorse_verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective
      hT.point_mem) w (fun _ => 1) hw hVw).1 (fun d hd => by
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · rw [unframedTerm_zero, unframedTerm_zero, sub_self]
        exact Submodule.zero_mem _
      · rw [unframedTerm_eq_zero (T := V) (coefficient_eq_zero_of_chordForm
          (chordForm_verticalStrands 1 T.height one_pos T.height_pos p hT.point_injective
            hT.point_mem) h0.ne'), sub_zero]
        exact h d h0 hd) j
  rw [Milnor.magnus_sub_mem_degreeGE_iff_int] at key
  rw [key I hIK, map_one, Units.val_one, FreeAlgebra.wordCoeffL_one, if_neg]
  exact fun e => hI (by simpa using congrArg FreeMonoid.toList e)

/-- **The tree part vanishes exactly as far as the Milnor invariants.**  For a Morse string link
whose longitudes have words of level `K`, and a series that represents `Z^t`, the Milnor invariants
`μ(I j)` with `I` of length at most `K` vanish exactly when the logarithm of the series for disjoint
union vanishes, modulo the diagrams with a cycle, in the degrees from `1` to `K`. -/
theorem forall_isMilnorInvariant_zero_iff {K : ℕ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (hw : ∀ j, ∃ w, hT.IsZeroFramedLongitudeWord K j w)
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz : ∀ n, IsIntegralTreePart T n (component _ n z)) :
    (∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length ≤ K → hT.IsMilnorInvariant I j 0) ↔
      ∀ d, 1 ≤ d → d ≤ K →
        component _ d (log z) ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk) := by
  refine ⟨fun hμ d _ hd => component_log_mem_cyclePart_of_isMilnorInvariant_zero hT hM hw hμ hz hd,
    fun hlog I j hI hIK => ?_⟩
  choose w hw using hw
  rw [← wordCoeffL_magnus_eq_zero hT hM w hw (fun d hd0 hd => unframedTerm_mem_cyclePart
    (k := K + 1) hz (fun n hn0 hn => hlog n hn0 (Nat.le_of_lt_succ hn)) hd0
      (Nat.lt_succ_of_le hd)) I j hI hIK]
  exact (hw j).isMilnorInvariant_wordCoeff hI hIK

end Supplements

end
