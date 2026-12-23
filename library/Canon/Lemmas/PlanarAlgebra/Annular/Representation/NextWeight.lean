/-
The space one step above the lowest weight for δ > 2.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Classification
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.CapPosition

/-!
# The space above the lowest weight

In an irreducible finite-dimensional representation of lowest weight `k ≥ 1` the images of a
lowest weight vector under the `2k + 2` caps span the space at `k + 1`. Their Gram matrix has
diagonal entries of modulus at least `δ` times the squared norm and at most two further nonzero
entries in a row, each of modulus at most that squared norm, so for `δ > 2` they are independent.

## Main results

* `AnnularTL.HilbertRep.finrank_succ_lowestWeight`.
-/

open scoped InnerProductSpace

universe u

namespace AnnularTL

/-- The cap from `[k + 1]` to `[k]` at the position `i`. -/
def ShadedDiagram.cap (k : ℕ+) (i : ℤ) : ShadedDiagram (.marked (k + 1)) (.marked k) :=
  ⟨Diagram.capAt (2 * (k : ℕ)) i, Diagram.agrees_capAt k.pos i⟩

namespace ShadedDiagram

variable (k : ℕ+)

/-- A cap glued with its reflection keeps every curve crossing. -/
theorem throughCount_cap_comp_self (i : ℤ) :
    ((cap k i).1.comp (cap k i).1.adjoint).throughCount = 2 * (k : ℕ) := by
  refine (Diagram.throughCount_eq_iff _).2 fun (v : Point (2 * (k : ℕ))) => ?_
  obtain ⟨u, hu2, hu⟩ := Diagram.exists_capAt_arc_inr (n := 2 * (k : ℕ)) i v
  obtain ⟨y, hy⟩ := Sum.isLeft_iff.1
    (Diagram.step_true_of_two_le (n := 2 * (k : ℕ)) i i hu2)
  obtain ⟨w, hw⟩ := Diagram.capAt_arc_of_two_le hu2
  have hstart : Gluing.start (Diagram.capAt (2 * (k : ℕ)) i)
      (Diagram.capAt (2 * (k : ℕ)) i).adjoint (Sum.inl v) = Sum.inr (u, true) := by
    simp only [Gluing.start, Diagram.adjoint]
    rw [Sum.swap_inl, hu]
    rfl
  have harc : Gluing.arc (Diagram.capAt (2 * (k : ℕ)) i)
      (Diagram.capAt (2 * (k : ℕ)) i).adjoint (Sum.inl v) = Sum.inr w :=
    (Gluing.eq_arc_of_walk (k := 1) (by
      rw [hstart, Gluing.walk_succ', Gluing.walk_zero]
      simp [Gluing.step, hw])).symm
  show ((Gluing.arc _ _ (Sum.inl v)) : Boundary _ _).isRight
  exact (congrArg Sum.isRight harc).trans rfl

/-- Caps at different positions erase no circle. -/
theorem circles_cap_comp_of_ne {i j : Fin (2 * (k : ℕ) + 2)} (hij : i ≠ j) :
    (cap k i).1.circles (cap k j).1.adjoint = 0 := by
  refine Diagram.circles_capAt (n := 2 * (k : ℕ)) i j (by have := k.pos; omega) fun hd => hij ?_
  have h := (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 (Int.emod_eq_zero_of_dvd hd)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by omega)

/-- Caps at positions that do not meet leave a curve that returns. -/
theorem throughCount_cap_comp_ne {i j : Fin (2 * (k : ℕ) + 2)} (hij : i ≠ j)
    (hji : j ≠ i + 1) (hij' : i ≠ j + 1) :
    ((cap k i).1.comp (cap k j).1.adjoint).throughCount ≠ 2 * (k : ℕ) := by
  have hk0 := k.pos
  let u : Point (2 * (k : ℕ) + 2) := Point.shift (i : ℕ) (0, 0)
  have hu : u.pos = (i : ℕ) := by
    simp only [u, Point.pos_shift]
    simp [Point.pos]
  have hi0 : Diagram.capPlace (n := 2 * (k : ℕ)) (i : ℕ) u = 0 := by simp [Diagram.capPlace, hu]
  have hp : ∀ (e : ℕ), e ≤ 1 → ((j : ℕ) : ℕ) ≠ ((i : ℕ) + e) % (2 * (k : ℕ) + 2) →
      Diagram.capPlace (n := 2 * (k : ℕ)) (j : ℕ) (u.shift e) ≠ 0 := by
    intro e he hne h0
    apply hne
    rw [Diagram.capPlace, Point.pos_shift, hu] at h0
    have h := (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 h0
    rw [Int.emod_eq_of_lt (a := ((j : ℕ) : ℤ)) (by omega) (by omega)] at h
    exact_mod_cast h.symm
  have hm1 : ∀ e : ℤ, Diagram.capPlace (n := 2 * (k : ℕ)) (j : ℕ) (u.shift e) = 1 →
      Diagram.capPlace (n := 2 * (k : ℕ)) (j : ℕ) (u.shift (e - 1)) = 0 := by
    intro e he
    simp only [Diagram.capPlace, Point.pos_shift] at he ⊢
    rw [show u.pos + (e - 1) - (j : ℕ) = u.pos + e - (j : ℕ) - 1 by ring, Int.sub_emod, he,
      Int.emod_eq_of_lt (a := 1) (by omega) (by omega), sub_self, Int.zero_emod]
  have hval : ∀ a : Fin (2 * (k : ℕ) + 2),
      ((a + 1 : Fin _) : ℕ) = ((a : ℕ) + 1) % (2 * (k : ℕ) + 2) := fun a => by
    rw [Fin.val_add, Fin.val_one]
  have hne0 : (j : ℕ) ≠ ((i : ℕ) + 0) % (2 * (k : ℕ) + 2) := by
    rw [add_zero, Nat.mod_eq_of_lt i.isLt]
    exact fun h => hij (Fin.ext h.symm)
  have hne1 : (j : ℕ) ≠ ((i : ℕ) + 1) % (2 * (k : ℕ) + 2) := fun h =>
    hji (Fin.ext (h.trans (hval i).symm))
  have h0 : 2 ≤ Diagram.capPlace (n := 2 * (k : ℕ)) (j : ℕ) u := by
    rcases Diagram.capPlace_cases (n := 2 * (k : ℕ)) (j : ℕ) u with h | h | h
    · exact absurd (by simpa [Point.shift_zero] using h) (hp 0 zero_le_one hne0)
    · exfalso
      have h' := hm1 0 (by rwa [Point.shift_zero])
      rw [Diagram.capPlace, Point.pos_shift, hu] at h'
      have h'' := (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 h'
      rw [Int.emod_eq_of_lt (a := ((j : ℕ) : ℤ)) (by omega) (by omega)] at h''
      refine hij' (Fin.ext ?_)
      rw [hval j]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hz | hz
      · rw [hz, show (((0 : ℕ) : ℤ) + (0 - 1)) = ((2 * (k : ℕ) + 1 : ℕ) : ℤ) +
            (-1) * ((2 * (k : ℕ) + 2 : ℕ) : ℤ) by push_cast; ring, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)] at h''
        rw [hz, show (j : ℕ) + 1 = 2 * (k : ℕ) + 2 by omega, Nat.mod_self]
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h''
        rw [show (j : ℕ) + 1 = i by omega, Nat.mod_eq_of_lt i.isLt]
    · exact h
  have h1 : 2 ≤ Diagram.capPlace (n := 2 * (k : ℕ)) (j : ℕ) (u.shift 1) := by
    rcases Diagram.capPlace_cases (n := 2 * (k : ℕ)) (j : ℕ) (u.shift 1) with h | h | h
    · exact absurd h (by exact_mod_cast hp 1 le_rfl hne1)
    · have := hm1 1 h
      rw [sub_self, Point.shift_zero] at this
      omega
    · exact h
  have hG := Diagram.throughCount_capAt_comp_ne (n := 2 * (k : ℕ)) ((i : ℕ) : ℤ) ((j : ℕ) : ℤ)
    hi0 h0 h1
  exact hG

end ShadedDiagram

/-- A cyclic system of equations whose diagonal coefficients have modulus at least `δ > 2` and
whose other nonzero coefficients, at the neighbours, have modulus at most one has only the zero
solution. -/
theorem eq_zero_of_cyclic_dominant {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 2 < δ)
    (c : Fin N → Fin N → ℂ) (hdiag : ∀ i, δ ≤ ‖c i i‖) (hoff : ∀ i j, i ≠ j → ‖c i j‖ ≤ 1)
    (hzero : ∀ i j, i ≠ j → j ≠ i + 1 → i ≠ j + 1 → c i j = 0) (g : Fin N → ℂ)
    (hg : ∀ i, ∑ j, g j * c i j = 0) : g = 0 := by
  funext i₀
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g i‖)
    ⟨i₀, Finset.mem_univ _⟩
  suffices h : g i = 0 by
    have := hmax i₀ (Finset.mem_univ _)
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hsum := hg i
  classical
  have hsplit : g i * c i i + ∑ j ∈ ({i + 1, i - 1} : Finset _).erase i, g j * c i j = 0 := by
    rw [← hsum, ← Finset.add_sum_erase Finset.univ (fun j => g j * c i j) (Finset.mem_univ i)]
    refine congrArg (g i * c i i + ·) (Finset.sum_subset ?_ ?_)
    · exact Finset.erase_subset_erase _ (Finset.subset_univ _)
    · intro j hj hj'
      rw [Finset.mem_erase] at hj
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at hj'
      obtain ⟨h1, h2⟩ := hj' hj.1
      rw [hzero i j hj.1.symm h1 (fun h => h2 (eq_sub_of_add_eq h.symm)), mul_zero]
  have hcard : (({i + 1, i - 1} : Finset _).erase i).card ≤ 2 :=
    (Finset.card_erase_le).trans Finset.card_le_two
  have hle : ‖g i‖ * δ ≤ 2 * ‖g i‖ := by
    calc ‖g i‖ * δ ≤ ‖g i * c i i‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hdiag i) (norm_nonneg _)
      _ = ‖∑ j ∈ ({i + 1, i - 1} : Finset _).erase i, g j * c i j‖ := by
          rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
      _ ≤ ∑ j ∈ ({i + 1, i - 1} : Finset _).erase i, ‖g j * c i j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ ({i + 1, i - 1} : Finset _).erase i, ‖g i‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (hoff i j (Finset.ne_of_mem_erase hj).symm)).trans (hmax j (Finset.mem_univ _))
      _ ≤ 2 * ‖g i‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (g i)])

namespace HilbertRep

variable {δ : ℝ} {V : ShadedRep.{u} δ}

/-- The images of a lowest weight vector under the caps. -/
noncomputable def capVector (V : ShadedRep.{u} δ) {k : ℕ+} (ξ : V.space (.marked k))
    (i : Fin (2 * (k : ℕ) + 2)) : V.space (.marked (k + 1)) :=
  V.map ⟨(ShadedDiagram.cap k i).1.adjoint, (ShadedDiagram.cap k i).2.adjoint⟩ ξ

/-- The images of a nonzero vector at the lowest weight span every space. -/
theorem span_map_eq_top (hfin : V.IsFiniteDimensional) (hV : V.IsIrreducible) {x : ShadedObj}
    {ξ : V.space x} (hξ : ξ ≠ 0) (y : ShadedObj) :
    Submodule.span ℂ (Set.range fun D : ShadedDiagram x y => V.map D ξ) = ⊤ := by
  let W : ∀ z, Submodule ℂ (V.space z) := fun z =>
    Submodule.span ℂ (Set.range fun D : ShadedDiagram x z => V.map D ξ)
  have hinv : V.IsInvariantFamily W := by
    refine ⟨fun z => ?_, fun a b T v hv => ?_⟩
    · have := hfin z
      exact (W z).closed_of_finiteDimensional
    · refine (Submodule.span_le.2 ?_ : W a ≤ (W b).comap (V.map T).toLinearMap) hv
      rintro _ ⟨D, rfl⟩
      have h := congr($(V.map_comp T D (T.2.comp D.2)) ξ)
      show V.map T (V.map D ξ) ∈ W b
      rw [ContinuousLinearMap.comp_apply] at h
      rw [h]
      exact (W b).smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  rcases hV.2 W hinv with h | h
  · refine absurd ?_ hξ
    have hmem : ξ ∈ W x := Submodule.subset_span ⟨⟨_, Diagram.isShaded_id x⟩,
      congr($(V.map_id x (Diagram.isShaded_id x)) ξ)⟩
    rwa [h x, Submodule.mem_bot] at hmem
  · exact h y

section Scalars

variable {k : ℕ+} (hk : V.HasLowestWeight k) {ω : ℂ} (hω : ω ^ (k : ℕ) = 1)
  (hρ : V.map (ShadedDiagram.rho k) = ω • ContinuousLinearMap.id ℂ _)

include hk hω hρ in
/-- A diagram at the lowest weight acts as a scalar of modulus at most one, of modulus one if all
its curves cross. -/
theorem exists_scalar_marked (G : ShadedDiagram (.marked k) (.marked k)) :
    ∃ c : ℂ, V.map G = c • ContinuousLinearMap.id ℂ _ ∧
      (G.1.throughCount = 2 * (k : ℕ) → ‖c‖ = 1) ∧
      (G.1.throughCount ≠ 2 * (k : ℕ) → c = 0) ∧ ‖c‖ ≤ 1 := by
  by_cases h : G.1.throughCount = 2 * (k : ℕ)
  · obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation G h
    have hn : ‖ω ^ j‖ = 1 := by
      rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hω k.pos.ne', one_pow]
    refine ⟨ω ^ j, ?_, fun _ => hn, fun h' => absurd h h', hn.le⟩
    rw [V.map_marked_eq G hj, hρ, smul_pow, ← ContinuousLinearMap.one_def, one_pow]
  · exact ⟨0, by rw [V.map_eq_zero_of_throughCount_ne (subsingleton_of_size_lt hk) G h, zero_smul],
      fun h' => absurd h' h, fun _ => rfl, by simp⟩

include hk hω hρ in
/-- An entry of the Gram matrix of the cap vectors. -/
theorem exists_gram_eq (ξ : V.space (.marked k)) (i j : Fin (2 * (k : ℕ) + 2)) :
    ∃ c : ℂ, ⟪capVector V ξ i, capVector V ξ j⟫_ℂ = c * ⟪ξ, ξ⟫_ℂ ∧
      (2 < δ → i = j → δ ≤ ‖c‖) ∧ (i ≠ j → ‖c‖ ≤ 1) ∧
      (i ≠ j → j ≠ i + 1 → i ≠ j + 1 → c = 0) := by
  set C := ShadedDiagram.cap k i
  set C' := ShadedDiagram.cap k j
  let C'a : ShadedDiagram (.marked k) (.marked (k + 1)) := ⟨C'.1.adjoint, C'.2.adjoint⟩
  let G : ShadedDiagram (.marked k) (.marked k) := ⟨C.1.comp C'a.1, C.2.comp C'a.2⟩
  obtain ⟨c, hc, hc1, hc0, hcle⟩ := exists_scalar_marked hk hω hρ G
  have hadj : ∀ (a : V.space (.marked k)) b,
      ⟪V.map (⟨C.1.adjoint, C.2.adjoint⟩ : ShadedDiagram _ _) a, b⟫_ℂ =
        ⟪a, V.map C b⟫_ℂ := fun a b => by
    rw [← inner_conj_symm, ← V.inner_map C C.2.adjoint b a, inner_conj_symm]
  refine ⟨(δ : ℂ) ^ C.1.circles C'a.1 * c, ?_, fun hδ hij => ?_, fun hij => ?_,
    fun hij hji hij' => ?_⟩
  · rw [capVector, capVector, hadj,
      show V.map C (V.map C'a ξ) = (δ : ℂ) ^ C.1.circles C'a.1 • V.map G ξ from
        congr($(V.map_comp C C'a (C.2.comp C'a.2)) ξ), hc]
    simp [inner_smul_right, mul_assoc]
  · subst hij
    have hcirc : 1 ≤ C.1.circles C'a.1 := Diagram.circles_capAt_self (n := 2 * (k : ℕ)) i
    have hth : G.1.throughCount = 2 * (k : ℕ) := ShadedDiagram.throughCount_cap_comp_self k i
    rw [norm_mul, hc1 hth, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc δ = δ ^ 1 := (pow_one δ).symm
      _ ≤ δ ^ C.1.circles C'a.1 := pow_le_pow_right₀ (by linarith) hcirc
  · have hcirc : C.1.circles C'a.1 = 0 := ShadedDiagram.circles_cap_comp_of_ne k hij
    simpa [hcirc] using hcle
  · rw [hc0 (ShadedDiagram.throughCount_cap_comp_ne k hij hji hij'), mul_zero]

include hk hω hρ in
/-- For `δ > 2` the cap vectors are independent. -/
theorem linearIndependent_capVector (hδ : 2 < δ) {ξ : V.space (.marked k)} (hξ : ξ ≠ 0) :
    LinearIndependent ℂ (capVector V ξ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose c hc hdiag hoff hzero using exists_gram_eq hk hω hρ ξ
  have hξξ : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hξ
  refine congrFun (eq_zero_of_cyclic_dominant hδ c (fun i => hdiag i i hδ rfl) hoff hzero g
    fun i => ?_)
  have h0 : ⟪capVector V ξ i, ∑ j, g j • capVector V ξ j⟫_ℂ = 0 := by rw [hg, inner_zero_right]
  rw [inner_sum] at h0
  simp only [inner_smul_right, hc, ← mul_assoc, ← Finset.sum_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_right hξξ

include hk hω hρ in
/-- The cap vectors span. -/
theorem span_capVector_eq_top (hfin : V.IsFiniteDimensional) (hV : V.IsIrreducible)
    {ξ : V.space (.marked k)} (hξ : ξ ≠ 0) :
    Submodule.span ℂ (Set.range (capVector V ξ)) = ⊤ := by
  refine eq_top_iff.2 ((span_map_eq_top hfin hV hξ (.marked (k + 1))).symm.le.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨D, rfl⟩
  set Da : ShadedDiagram (.marked (k + 1)) (.marked k) := ⟨D.1.adjoint, D.2.adjoint⟩
  have hne : Da.1.throughCount ≠ 2 * (k : ℕ) + 2 := by
    have h : Da.1.throughCount ≤ 2 * (k : ℕ) := Diagram.throughCount_le Da.1
    omega
  obtain ⟨u₀, hu₀⟩ := Diagram.exists_arc_eq_shift_one_of_throughCount_ne
    (n := 2 * (k : ℕ) + 2) Da.1 hne
  let u : Point (2 * (k : ℕ) + 2) := ((0 : ℤ), u₀.2)
  have hu : Da.1.arc (Sum.inl u) = Sum.inl (u.shift 1) := by
    have h := (Da.1.arc_translate (-u₀.1) (Sum.inl u₀)).trans
      (congrArg (Boundary.translate (-u₀.1)) hu₀)
    rw [show u = u₀.translate (-u₀.1) by simp [u, Point.translate]]
    refine h.trans ?_
    exact congrArg Sum.inl (Point.shift_translate 1 (-u₀.1) u₀).symm
  obtain ⟨E, hE, hcomp, hcirc⟩ := Diagram.exists_eq_comp_capAt (p := 2 * (k : ℕ)) k.pos Da.1
    Da.2 hu
  obtain ⟨c, hc, -⟩ := exists_scalar_marked hk hω hρ ⟨E, hE⟩
  have hpos : u.pos = ((u₀.2 : ℕ) : ℤ) := by simp [u, Point.pos]
  have hDa : V.map Da = c • V.map (ShadedDiagram.cap k (u₀.2 : ℕ)) := by
    rw [← V.map_comp_map (E := (⟨E, hE⟩ : ShadedDiagram (.marked k) (.marked k)))
      (D := ShadedDiagram.cap k (u₀.2 : ℕ)) (F := Da) (hpos ▸ hcomp) (hpos ▸ hcirc), hc]
    ext v
    simp
  have hD : V.map D ξ = (starRingEnd ℂ c) • capVector V ξ u₀.2 := by
    refine ext_inner_right ℂ fun w => ?_
    rw [V.inner_map D D.2.adjoint, show V.map Da = _ from hDa, inner_smul_left, Complex.conj_conj,
      capVector]
    rw [← inner_conj_symm (V.map _ ξ) w,
      ← V.inner_map (ShadedDiagram.cap k (u₀.2 : ℕ)) (ShadedDiagram.cap k (u₀.2 : ℕ)).2.adjoint,
      inner_conj_symm]
    simp [inner_smul_right]
  show V.map D ξ ∈ _
  rw [hD]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₀.2, rfl⟩)

end Scalars

/-- **One step above the lowest weight.** For `δ > 2` an irreducible finite-dimensional
representation of lowest weight `k ≥ 1` has dimension `2k + 2` at `k + 1`. -/
theorem finrank_succ_lowestWeight (hc : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z)
      (D : ShadedDiagram x y), Diagram.IsShaded x z (E.1.comp D.1))
    (ha : ∀ {x y : ShadedObj} (D : ShadedDiagram x y), Diagram.IsShaded y x D.1.adjoint)
    (hδ : 2 < δ) (hfin : V.IsFiniteDimensional) (hV : V.IsIrreducible) {k : ℕ+}
    (hk : V.HasLowestWeight k) :
    Module.finrank ℂ (V.space (.marked (k + 1))) = 2 * ((k : ℕ) + 1) := by
  obtain ⟨-, ω, hω, hρ⟩ := exists_omega @hc @ha hV hk
  have := nontrivial_marked hk
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : V.space (.marked k))
  let b := Module.Basis.mk (linearIndependent_capVector hk hω hρ hδ hξ)
    (span_capVector_eq_top hk hω hρ hfin hV hξ).ge
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  omega

end HilbertRep

end AnnularTL
