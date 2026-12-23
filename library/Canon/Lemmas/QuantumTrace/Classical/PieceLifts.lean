/-
The lifts of a vertical knot over a cut curve to the faces of an ideal triangulation.
-/
import Canon.Lemmas.QuantumTrace.FaceTraceLeading
import Canon.Lemmas.QuantumTrace.Lead.Adapt

/-!
# The lifts of a cut knot to the faces

Let a closed curve of a triangulated surface be cut by the edges into `m` pieces
(`Surface.IdealTriangulation.IsCutStructure`), and let `K` be the vertical band over the curve,
with heights which at two different crossings of the edges are further apart than the width of
the band.  The curve may have double points.  This file describes the lifts of `K` to the faces
(`Skein.IsTriangularDecomposition.lifts`): over every face the lift is swept out by the
vertical bands over the arcs of the pieces in this face (`Surface.cutArc`), and a lift is the
choice of a state at each of the `m` crossings, carried by the two ends over the crossing.

## Main results

* `Surface.IdealTriangulation.IsCutStructure.exists_cutArc_eq_of_map_eq`: a point of the model
  triangle which a characteristic map sends to the point of the curve at a time `s` is a point
  of the arc of a piece at a parameter giving the time `s`.
* `Surface.IdealTriangulation.IsCutStructure.mem_bandSystemSet_cutArc_iff`: the bands over the
  arcs of the pieces of a face are the preimage of the band over the curve.
* `Surface.IdealTriangulation.IsCutStructure.stateSum_ofParam_cutArc`: the sums of the states
  of the piece of a lift on the sides of the model triangle.
* `Surface.IdealTriangulation.IsCutStructure.bijOn_lifts_cutArc`: the lifts of the band are the
  assignments of a state to every crossing, each once.
-/

open scoped Manifold ContDiff
open Set Skein

universe u v w

namespace Surface.IdealTriangulation.IsCutStructure

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **The preimages of the points of a cut curve in the faces.**  A point of the model triangle
which the characteristic map of a face `g` sends to the point of the curve at the time `s` is
the point of the arc of a piece in the face `g` at a parameter which gives the time `s`: at an
inner time of a piece the point of the curve has one preimage in the triangles, at a cut time
the end of a piece and the start of the next one. -/
theorem exists_cutArc_eq_of_map_eq
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) {g : F} {d : ModelTriangle.{u}} {s : ℝ}
    (h : χ g d = γ s) :
    ∃ j, f j = g ∧ ∃ τ ∈ Icc (0 : ℝ) 1, cutArc.{u} t y j τ = d ∧
      t j + τ * (t (j + 1) - t j) = s := by
  obtain ⟨⟨⟩, x, hd⟩ := ModelTriangle.triangulation.{u}.exists_faceMap_eq d
  rw [← hd, hχ g x] at h
  -- a piece `j` and a parameter `τ` with the right lifted point and the right time
  suffices key : ∃ j, f j = g ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
      (x : Fin 3 → ℝ) = y j (t j + τ * (t (j + 1) - t j)) ∧ t j + τ * (t (j + 1) - t j) = s by
    obtain ⟨j, hj, τ, hτ, hx, hs⟩ := key
    obtain ⟨hmem, h1, -⟩ := hc.cutArc_eq.{u} j hτ
    exact ⟨j, hj, τ, hτ, (h1.trans (congrArg _ (Subtype.ext hx.symm))).trans hd, hs⟩
  obtain ⟨j, hj⟩ := (existsUnique_mem_Ico_of_add hc.pos hc.strictMono hc.t_add s).exists
  have hlt : t j < t (j + 1) := hc.strictMono (by omega)
  rcases eq_or_lt_of_le hj.1 with h0 | h0
  · -- a cut time: the end of the piece `j - 1` and the start of the piece `j`
    have hlt' : t (j - 1) < t j := hc.strictMono (by omega)
    obtain ⟨h1, e1⟩ := hc.lift j (t j) ⟨le_rfl, hlt.le⟩
    obtain ⟨h2, e2⟩ := hc.lift (j - 1) (t j) ⟨hlt'.le, by rw [sub_add_cancel]⟩
    have hne : (⟨f (j - 1), ⟨_, h2⟩⟩ : (_ : F) × idealTriangle) ≠ ⟨f j, ⟨_, h1⟩⟩ := by
      intro heq
      obtain ⟨hf, hy⟩ := Sigma.mk.inj_iff.1 heq
      have hy' : y (j - 1) (t j) = y j (t j) := congrArg Subtype.val (eq_of_heq hy)
      have hstop := hc.stop (j - 1)
      rw [sub_add_cancel, hy'] at hstop
      have hside := hc.side_ne (j - 1)
      rw [sub_add_cancel] at hside
      exact hside (Prod.ext hf (side_unique h1 hstop (hc.start j)))
    rcases lam.preimage_le_two (p := ⟨f (j - 1), ⟨_, h2⟩⟩) (q := ⟨f j, ⟨_, h1⟩⟩) (r := ⟨g, x⟩)
      (e2.trans e1.symm) (e1.trans (h0 ▸ h.symm)) with h3 | h3 | h3
    · exact absurd h3 hne
    · obtain ⟨hf, hx⟩ := Sigma.mk.inj_iff.1 h3
      refine ⟨j, hf, 0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · rw [zero_mul, add_zero]
        exact (congrArg Subtype.val (eq_of_heq hx)).symm
      · rw [zero_mul, add_zero, h0]
    · obtain ⟨hf, hx⟩ := Sigma.mk.inj_iff.1 h3
      refine ⟨j - 1, hf, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
      · rw [one_mul, sub_add_cancel, add_sub_cancel]
        exact (congrArg Subtype.val (eq_of_heq hx)).symm
      · rw [one_mul, sub_add_cancel, add_sub_cancel, h0]
  · -- an inner time of the piece `j`
    obtain ⟨h1, e1⟩ := hc.lift j s ⟨hj.1, hj.2.le⟩
    obtain ⟨hf, hx⟩ := lam.eq_of_faceMap_eq_of_pos (x := ⟨_, h1⟩)
      (hc.pos_of_mem_Ioo j s ⟨h0, hj.2⟩) (e1.trans h.symm)
    have hs : t j + (s - t j) / (t (j + 1) - t j) * (t (j + 1) - t j) = s := by
      rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne', add_sub_cancel]
    refine ⟨j, hf, (s - t j) / (t (j + 1) - t j),
      ⟨div_nonneg (sub_nonneg.2 hj.1) (sub_pos.2 hlt).le,
        (div_le_one (sub_pos.2 hlt)).2 (by linarith [hj.2])⟩, ?_, hs⟩
    rw [hs]
    exact (congrArg Subtype.val hx).symm


/-- The arcs of the pieces are periodic in the index. -/
theorem cutArc_add_mul (hc : lam.IsCutStructure γ m t f a b y) (j N : ℤ) :
    cutArc.{u} t y (j + N * m) = cutArc.{u} t y j := by
  funext τ
  simp only [cutArc]
  rw [show j + N * m + 1 = j + 1 + N * m by ring, hc.t_add_mul, hc.t_add_mul,
    show t j + N + τ * (t (j + 1) + N - (t j + N)) = t j + τ * (t (j + 1) - t j) + N by ring,
    hc.y_add_mul]

/-- The times of the pieces are periodic in the index, up to the period. -/
theorem param_add_mul (hc : lam.IsCutStructure γ m t f a b y) (j N : ℤ) (τ : ℝ) :
    t (j + N * m) + τ * (t (j + N * m + 1) - t (j + N * m)) =
      t j + τ * (t (j + 1) - t j) + N := by
  rw [show j + N * m + 1 = j + 1 + N * m by ring, hc.t_add_mul, hc.t_add_mul]
  ring

variable {η : ℝ → ℝ} {ρ : ℝ}

/-- **The bands of the pieces of a face.**  Let `J` list the pieces of a cut curve in the face
`φ`, one for every class modulo the period.  A point of the thickened model triangle lies in
the vertical bands over the arcs of these pieces, with the heights of the curve, exactly when
the characteristic map of `φ` sends it into the vertical band over the curve. -/
theorem mem_bandSystemSet_cutArc_iff
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hη : Function.Periodic η 1)
    {n : ℕ} {J : Fin n → ℤ} {φ : F} (hf : ∀ k, f (J k) = φ)
    (hsurj : ∀ j, f j = φ → ∃ k, ∃ N : ℤ, j = J k + N * m) (p : ModelTriangle.{u} × ℝ) :
    p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (fun k => verticalBand (cutArc.{u} t y (J k))
        (fun τ => η (t (J k) + τ * (t (J k + 1) - t (J k)))) ρ) ↔
      (χ φ p.1, p.2) ∈ bandSet (fun _ : Fin 1 => verticalBand γ η ρ) := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union]
  constructor
  · intro hp
    obtain ⟨k, ⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩ := mem_iUnion.1 hp
    refine ⟨0, t (J k) + τ * (t (J k + 1) - t (J k)), s, abs_le.2 hs, ?_⟩
    simp only [verticalBand_apply]
    rw [← hf k, hc.map_cutArc hχ (J k) hτ]
  · rintro ⟨i, u, s, hs, he⟩
    simp only [verticalBand_apply, Prod.mk.injEq] at he
    obtain ⟨j, hj, τ, hτ, hd, hu⟩ := hc.exists_cutArc_eq_of_map_eq hχ he.1.symm
    obtain ⟨k, N, rfl⟩ := hsurj j hj
    refine mem_iUnion.2 ⟨k, (τ, s), ⟨hτ, abs_le.1 hs⟩, ?_⟩
    simp only [verticalBand_apply]
    refine Prod.ext ?_ ?_
    · rw [← hd, hc.cutArc_add_mul]
    · have hN := hη.int_mul N (t (J k) + τ * (t (J k + 1) - t (J k)))
      rw [mul_one] at hN
      rw [← he.2, ← hu, hc.param_add_mul, hN]


/-- The successor in `Fin m`, read in the integers, is the successor up to a multiple of `m`. -/
theorem _root_.Fin.exists_coe_add_one_eq {m : ℕ} [NeZero m] (j : Fin m) :
    ∃ N : ℤ, (((j + 1 : Fin m) : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 + N * m := by
  refine ⟨-((((j : ℕ) + 1) / m : ℕ) : ℤ), ?_⟩
  have h1 : ((j + 1 : Fin m) : ℕ) = ((j : ℕ) + 1) % m := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have h2 := Nat.mod_add_div ((j : ℕ) + 1) m
  have h3 : ((((j : ℕ) + 1) % m : ℕ) : ℤ) + (m : ℤ) * ((((j : ℕ) + 1) / m : ℕ) : ℤ) =
      ((j : ℕ) : ℤ) + 1 := by exact_mod_cast h2
  rw [h1]
  linarith

/-- Two elements of `Fin m` which, read in the integers, differ by a multiple of `m` are
equal. -/
theorem _root_.Fin.eq_of_coe_eq_add_mul {m : ℕ} {i i' : Fin m} {N : ℤ}
    (h : ((i' : ℕ) : ℤ) = ((i : ℕ) : ℤ) + N * m) : i = i' := by
  have hi : ((i : ℕ) : ℤ) < m := by exact_mod_cast i.2
  have hi' : ((i' : ℕ) : ℤ) < m := by exact_mod_cast i'.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hi0' : (0 : ℤ) ≤ ((i' : ℕ) : ℤ) := by positivity
  have hN : N = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : N * (m : ℤ) ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    · have : 1 * (m : ℤ) ≤ N * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
  rw [hN, zero_mul, add_zero] at h
  exact Fin.ext (by exact_mod_cast h.symm)


open Classical in
/-- **The sums of states of a lift.**  For the pieces `j₀` of a cut curve in the face `φ`, with
the state of an assignment `ε` of a sign to every crossing at the two ends over this crossing,
the sum of the states of the ends on the side `s` of the model triangle is the sum of the signs
of `ε` at the crossings of the edge of this side of `φ`. -/
theorem stateSum_ofParam_cutArc [NeZero m] (hc : lam.IsCutStructure γ m t f a b y)
    {n : ℕ} {j₀ : Fin n → Fin m} (hinj : Function.Injective j₀) {φ : F}
    (hf : ∀ k, f (j₀ k) = φ) (hsurj : ∀ j : Fin m, f j = φ → ∃ k, j₀ k = j)
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
      (fun i : Fin 0 => i.elim0) fun k => verticalBand (cutArc.{u} t y (j₀ k))
        (fun τ => η (t (j₀ k) + τ * (t (j₀ k + 1) - t (j₀ k)))) ρ)
    (ε : Fin m → Fin 2) (s : Fin 3) :
    (StatedTangle.ofParam hpar fun k e =>
        (if ε (bif e then j₀ k + 1 else j₀ k) = 0 then 1 else -1 : ℤˣ)).stateSum
      (ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () s)) =
      ∑ j : Fin m, if lam.side (f j) (a j) = lam.side φ s then
        (if ε j = 0 then (1 : ℤ) else -1) else 0 := by
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτ
  -- the sign of a state, as an integer
  have hsg : ∀ i : Fin 2, (((if i = 0 then 1 else -1 : ℤˣ) : ℤˣ) : ℤ) = if i = 0 then 1 else -1 :=
    fun i => by split_ifs <;> simp
  -- the side of an end
  have h0 : ∀ k, cutArc.{u} t y (j₀ k) 0 ∈ τ.edgeSet (τ.side () s) ↔ a (j₀ k) = s := fun k =>
    ⟨fun h => by
      by_contra hne
      exact Set.disjoint_left.1 (τ.edgeSet_disjoint hne) (hc.cutArc_zero_mem_edgeSet _) h,
      fun h => h ▸ hc.cutArc_zero_mem_edgeSet _⟩
  have h1 : ∀ k, cutArc.{u} t y (j₀ k) 1 ∈ τ.edgeSet (τ.side () s) ↔ b (j₀ k) = s := fun k =>
    ⟨fun h => by
      by_contra hne
      exact Set.disjoint_left.1 (τ.edgeSet_disjoint hne) (hc.cutArc_one_mem_edgeSet _) h,
      fun h => h ▸ hc.cutArc_one_mem_edgeSet _⟩
  rw [StatedTangle.stateSum_eq _ hpar (σ := fun k e =>
    (if ε (bif e then j₀ k + 1 else j₀ k) = 0 then 1 else -1 : ℤˣ)) rfl]
  unfold paramStateSum
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, endParam, cond_true, cond_false, verticalBand_apply, h0, h1, hsg]
  -- a sum over the pieces of the face is a sum over all the pieces
  have hL : ∀ H : Fin m → ℤ, ∑ k, H (j₀ k) = ∑ j : Fin m, if f j = φ then H j else 0 := by
    intro H
    rw [← Finset.sum_filter, ← Finset.sum_image (f := H) (g := j₀) (s := Finset.univ)
      (fun k _ k' _ h => hinj h)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ hf k, fun h => hsurj j h⟩
  -- the two sides of the edge of a crossing
  have hkey : ∀ j : Fin m, lam.side (f j) (a j) = lam.side φ s ↔
      (f j = φ ∧ a j = s) ∨ (f ((j : ℤ) - 1) = φ ∧ b ((j : ℤ) - 1) = s) := by
    intro j
    have he := hc.side_eq ((j : ℤ) - 1)
    rw [sub_add_cancel] at he
    constructor
    · intro h
      rcases lam.side_le_two (f ((j : ℤ) - 1), b ((j : ℤ) - 1)) (f j, a j) (φ, s) he h with
        h3 | h3 | h3
      · have hne := hc.side_ne ((j : ℤ) - 1)
        rw [sub_add_cancel] at hne
        exact absurd h3 hne
      · exact Or.inl ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
      · exact Or.inr ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · rw [h3, h4]
      · rw [← he, h3, h4]
  have hexcl : ∀ j : Fin m, f j = φ ∧ a j = s →
      ¬(f ((j : ℤ) - 1) = φ ∧ b ((j : ℤ) - 1) = s) := by
    rintro j ⟨h3, h4⟩ ⟨h5, h6⟩
    have hne := hc.side_ne ((j : ℤ) - 1)
    rw [sub_add_cancel] at hne
    exact hne (Prod.ext (h5.trans h3.symm) (h6.trans h4.symm))
  have hR : ∀ j : Fin m, (if lam.side (f j) (a j) = lam.side φ s then
      (if ε j = 0 then (1 : ℤ) else -1) else 0) =
      (if f j = φ ∧ a j = s then (if ε j = 0 then (1 : ℤ) else -1) else 0) +
        (if f ((j : ℤ) - 1) = φ ∧ b ((j : ℤ) - 1) = s then
          (if ε j = 0 then (1 : ℤ) else -1) else 0) := by
    intro j
    by_cases hP : f j = φ ∧ a j = s
    · rw [if_pos ((hkey j).2 (Or.inl hP)), if_pos hP, if_neg (hexcl j hP), add_zero]
    · by_cases hQ : f ((j : ℤ) - 1) = φ ∧ b ((j : ℤ) - 1) = s
      · rw [if_pos ((hkey j).2 (Or.inr hQ)), if_neg hP, if_pos hQ, zero_add]
      · rw [if_neg (fun h => ((hkey j).1 h).elim hP hQ), if_neg hP, if_neg hQ, add_zero]
  -- the crossing at the end of a piece is the next one
  have hS : ∑ j : Fin m, (if f ((j : ℤ) - 1) = φ ∧ b ((j : ℤ) - 1) = s then
      (if ε j = 0 then (1 : ℤ) else -1) else 0) =
      ∑ i : Fin m, if f i = φ ∧ b i = s then (if ε (i + 1) = 0 then (1 : ℤ) else -1) else 0 := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ fun i => ?_
    obtain ⟨N, hN⟩ := Fin.exists_coe_add_one_eq i
    have hN' : (((i + 1 : Fin m) : ℕ) : ℤ) - 1 = ((i : ℕ) : ℤ) + N * m := by rw [hN]; ring
    show _ = (if f ((((i + 1 : Fin m) : ℕ) : ℤ) - 1) = φ ∧
      b ((((i + 1 : Fin m) : ℕ) : ℤ) - 1) = s then (if ε (i + 1) = 0 then (1 : ℤ) else -1) else 0)
    rw [hN', hc.f_add_mul, hc.b_add_mul]
  have hRHS : (∑ j : Fin m, if lam.side (f j) (a j) = lam.side φ s then
      (if ε j = 0 then (1 : ℤ) else -1) else 0) =
      ∑ j : Fin m, ((if f j = φ ∧ a j = s then (if ε j = 0 then (1 : ℤ) else -1) else 0) +
        if f j = φ ∧ b j = s then (if ε (j + 1) = 0 then (1 : ℤ) else -1) else 0) := by
    rw [Finset.sum_congr rfl fun j _ => hR j, Finset.sum_add_distrib, hS,
      ← Finset.sum_add_distrib]
  rw [hRHS, hL fun j => (if b j = s then (if ε (j + 1) = 0 then (1 : ℤ) else -1) else 0) +
    if a j = s then (if ε j = 0 then (1 : ℤ) else -1) else 0]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h3 : f j = φ <;> by_cases h4 : a j = s <;> by_cases h5 : b j = s <;>
    simp [h3, h4, h5, add_comm]

section Lifts

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The lifts of a cut knot are its state assignments.**  Let `K` be the vertical band over a
closed curve cut by the triangulation into `m` pieces, the heights at two different crossings
being further apart than the width, and let `j₀ φ` list the pieces of the face `φ`, so that
the vertical bands over the arcs of these pieces parametrise a boundary tangle of the model
triangle.  Then the lifts of `K` to the faces are the families of these tangles with the state
of an assignment `ε` of a sign to every crossing at the two ends over this crossing, and every
lift comes from exactly one assignment. -/
theorem bijOn_lifts_cutArc [BoundarylessManifold (𝓡∂ 2) S] [NeZero m]
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hρ : 0 < ρ)
    (hγp : Function.Periodic γ 1) (hηp : Function.Periodic η 1)
    (hcross : ∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → 2 * ρ < |η (t j) - η (t j')|)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ η ρ))
    {n : F → ℕ} {j₀ : ∀ φ, Fin (n φ) → Fin m}
    (hf : ∀ φ k, f (j₀ φ k) = φ) (hsurj : ∀ φ (j : Fin m), f j = φ → ∃ k, j₀ φ k = j)
    (hpar : ∀ φ, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
      (fun i : Fin 0 => i.elim0) fun k => verticalBand (cutArc.{u} t y (j₀ φ k))
        (fun τ => η (t (j₀ φ k) + τ * (t (j₀ φ k + 1) - t (j₀ φ k)))) ρ) :
    Set.BijOn (fun (ε : Fin m → Fin 2) φ => (StatedTangle.ofParam (hpar φ) fun k e =>
        (if ε (bif e then j₀ φ k + 1 else j₀ φ k) = 0 then 1 else -1 : ℤˣ) :
          StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}))
      Set.univ (IsTriangularDecomposition.lifts χ K) := by
  classical
  have hm : (0 : ℤ) < m := by exact_mod_cast hc.pos
  -- every piece of the face `φ` is listed, up to the period
  have hsurj' : ∀ φ (j : ℤ), f j = φ → ∃ k, ∃ N : ℤ, j = ((j₀ φ k : ℕ) : ℤ) + N * m := by
    intro φ j hj
    have h0 : 0 ≤ j % m := Int.emod_nonneg j hm.ne'
    have h1 : j % m < m := Int.emod_lt_of_pos j hm
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
    have hrm : r < m := by omega
    have hjr : j = (r : ℤ) + j / (m : ℤ) * (m : ℤ) := by
      have := Int.emod_add_mul_ediv j (m : ℤ)
      rw [hr] at this
      linarith [mul_comm (j / (m : ℤ)) (m : ℤ)]
    obtain ⟨k, hk⟩ := hsurj φ ⟨r, hrm⟩ (by
      show f (r : ℤ) = φ
      rw [← hj, hjr, hc.f_add_mul])
    exact ⟨k, j / (m : ℤ), by rw [hk]; exact hjr⟩
  set A : ∀ φ, Fin (n φ) → ℝ × ℝ → ModelTriangle.{u} × ℝ := fun φ k =>
    verticalBand (cutArc.{u} t y (j₀ φ k))
      (fun τ => η (t (j₀ φ k) + τ * (t (j₀ φ k + 1) - t (j₀ φ k)))) ρ with hA
  -- the crossing of an end, as an integer and modulo `m`
  let cr : ∀ φ, Fin (n φ) → Bool → ℤ := fun φ k e => ((j₀ φ k : ℕ) : ℤ) + (bif e then 1 else 0)
  let crF : ∀ φ, Fin (n φ) → Bool → Fin m := fun φ k e => bif e then j₀ φ k + 1 else j₀ φ k
  have hres : ∀ φ k e, ∃ N : ℤ, ((crF φ k e : ℕ) : ℤ) = cr φ k e + N * m := by
    rintro φ k (_ | _)
    · exact ⟨0, by simp [cr, crF]⟩
    · obtain ⟨N, hN⟩ := Fin.exists_coe_add_one_eq (j₀ φ k)
      exact ⟨N, by simpa [cr, crF] using hN⟩
  -- the points of an end
  have hend : ∀ φ k (e : Bool) (s : ℝ), A φ k (endParam e, s) =
      (cutArc.{u} t y (j₀ φ k) (endParam e), η (t (cr φ k e)) + ρ * s) := by
    rintro φ k (_ | _) s
    · simp [A, cr, endParam]
    · simp [A, cr, endParam]
  have hmap : ∀ φ k (e : Bool),
      χ φ (cutArc.{u} t y (j₀ φ k) (endParam e)) = γ (t (cr φ k e)) := by
    rintro φ k (_ | _)
    · have := hc.map_cutArc hχ (j₀ φ k) (τ := 0) ⟨le_rfl, zero_le_one⟩
      rw [hf φ k] at this
      simpa [cr, endParam] using this
    · have := hc.map_cutArc hχ (j₀ φ k) (τ := 1) ⟨zero_le_one, le_rfl⟩
      rw [hf φ k] at this
      simpa [cr, endParam] using this
  have hbd : ∀ φ k (e : Bool),
      cutArc.{u} t y (j₀ φ k) (endParam e) ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
    rintro φ k (_ | _)
    · exact (hc.cutArc_mem_boundary_iff _ ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl)
    · exact (hc.cutArc_mem_boundary_iff _ ⟨zero_le_one, le_rfl⟩).2 (Or.inr rfl)
  -- the bands of the pieces are the preimages of the band
  have hset : ∀ φ (p : ModelTriangle.{u} × ℝ),
      p ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (A φ) ↔ (χ φ p.1, p.2) ∈ K.1.1 := by
    intro φ p
    rw [hK]
    exact hc.mem_bandSystemSet_cutArc_iff hχ hηp (hf φ) (hsurj' φ) p
  -- two ends at the same height are over the same crossing
  have hcr : ∀ φ φ' k k' (e e' : Bool) (s s' : ℝ), s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 →
      (A φ k (endParam e, s)).2 = (A φ' k' (endParam e', s')).2 → crF φ k e = crF φ' k' e' := by
    intro φ φ' k k' e e' s s' hs hs' hh
    rw [hend, hend] at hh
    obtain ⟨N, hN⟩ := hres φ k e
    obtain ⟨N', hN'⟩ := hres φ' k' e'
    by_contra hne
    have h2 : 2 * ρ < |η (t (cr φ k e)) - η (t (cr φ' k' e'))| := by
      refine hcross _ _ ?_
      rintro ⟨M, hM⟩
      exact hne (Fin.eq_of_coe_eq_add_mul (N := M + N' - N) (by rw [hN', hN, hM]; ring))
    have h3 : η (t (cr φ k e)) - η (t (cr φ' k' e')) = ρ * (s' - s) := by
      have : η (t (cr φ k e)) + ρ * s = η (t (cr φ' k' e')) + ρ * s' := hh
      linarith
    rw [h3, abs_mul, abs_of_pos hρ] at h2
    have : |s' - s| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    nlinarith
  -- the states of an assignment
  set σ : (Fin m → Fin 2) → ∀ φ, Fin (n φ) → Bool → ℤˣ := fun ε φ k e =>
    if ε (bif e then j₀ φ k + 1 else j₀ φ k) = 0 then 1 else -1 with hσdef
  have hσ : ∀ ε φ k e, σ ε φ k e = if ε (crF φ k e) = 0 then 1 else -1 := fun ε φ k e => rfl
  -- glued ends have the same state
  have hglue : ∀ ε φ φ' (l : ℤˣ) (p q : ModelTriangle.{u} × ℝ), χ φ p.1 = χ φ' q.1 →
      p.2 = q.2 → p ∈ bandEnds (A φ) (σ ε φ) l → q ∈ bandEnds (A φ') (σ ε φ') l := by
    intro ε φ φ' l p q hpq hh hp
    obtain ⟨⟨k, e⟩, hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    have hp1 : A φ k (endParam e, s) ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (A φ) :=
      Or.inr (mem_iUnion.2 ⟨k, _, endParam_mem_bandRect e hs, rfl⟩)
    have hq1 : q ∈ bandSystemSet (fun i : Fin 0 => i.elim0) (A φ') :=
      (hset φ' q).2 (by rw [← hpq, ← hh]; exact (hset φ _).1 hp1)
    have hpb : (A φ k (endParam e, s)).1 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
      rw [hend]
      exact hbd φ k e
    have hqb : q.1 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} := by
      rcases hχ.eq_or_mem_boundary hpq with ⟨-, e1⟩ | ⟨-, hq⟩
      · exact e1 ▸ hpb
      · exact hq
    obtain ⟨k', τ, hτ, s', hs', rfl⟩ := (hpar φ').exists_end_of_mem_boundary hq1
      (TangleStack.mem_boundary_prod_real_iff.2 hqb)
    obtain ⟨e', rfl⟩ : ∃ e' : Bool, endParam e' = τ := by
      rcases hτ with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hcc := hcr φ φ' k k' e e' s s' hs hs' hh
    exact mem_bandEnds_iff.2 ⟨(k', e'), by rw [← hl, hσ, hσ, hcc], s', hs', rfl⟩
  refine ⟨fun ε _ => ⟨fun φ => ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext p
    exact hset φ p
  · intro φ l p hp
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim
  · intro φ φ' l p q hpq hh
    exact ⟨hglue ε φ φ' l p q hpq hh, hglue ε φ' φ l q p hpq.symm hh.symm⟩
  · -- the state at a crossing is read at the start of the piece after it
    intro ε _ ε' _ h
    funext j
    obtain ⟨k, hk⟩ := hsurj (f j) j rfl
    have h2 : bandEnds (A (f j)) (σ ε (f j)) = bandEnds (A (f j)) (σ ε' (f j)) :=
      congrArg (fun T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u} => T.1.2) (congrFun h (f j))
    have hq : A (f j) k (endParam false, 0) ∈
        bandEnds (A (f j)) (σ ε (f j)) (σ ε (f j) k false) :=
      mem_bandEnds_iff.2 ⟨(k, false), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [h2] at hq
    obtain ⟨e', hl, s', hs', he'⟩ := mem_bandEnds_iff.1 hq
    obtain rfl : e' = (k, false) := (hpar (f j)).eq_of_mem_endSegment ⟨s', hs', he'⟩
      ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hl' : (if ε' j = 0 then (1 : ℤˣ) else -1) = if ε j = 0 then 1 else -1 := by
      simpa [σ, hk] using hl
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    refine Fin.fin_two_eq_of_eq_zero_iff ⟨fun h0 => ?_, fun h0 => ?_⟩
    · by_contra h1
      rw [if_pos h0, if_neg h1] at hl'
      exact hne hl'.symm
    · by_contra h1
      rw [if_pos h0, if_neg h1] at hl'
      exact hne hl'
  · -- every lift has the ends of the pieces, with labels which agree at every crossing
    intro T₀ hT₀
    obtain ⟨h1, -, h3⟩ := hT₀
    have hB : ∀ φ, (T₀ φ).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (A φ) := fun φ => by
      ext p
      rw [h1 φ]
      exact (hset φ p).symm
    choose σ' hσ' using fun φ => (T₀ φ).exists_labels_of_bandSystemSet_eq (hpar φ) (hB φ)
    choose kk hkk using fun j : Fin m => hsurj (f j) j rfl
    let ε : Fin m → Fin 2 := fun j => if σ' (f j) (kk j) false = 1 then 0 else 1
    have hε : ∀ φ k e, σ' φ k e = if ε (crF φ k e) = 0 then 1 else -1 := by
      intro φ k e
      obtain ⟨j, hj⟩ : ∃ j, j = crF φ k e := ⟨_, rfl⟩
      obtain ⟨N, hN⟩ := hres φ k e
      have hcrj : cr (f j) (kk j) false = cr φ k e + N * m := by
        rw [← hN, ← hj]
        show ((j₀ (f j) (kk j) : ℕ) : ℤ) + 0 = _
        rw [hkk j, add_zero]
      -- the end `e` and the start of the piece `j` are glued
      have hglued := h3 φ (f j) (σ' φ k e) (A φ k (endParam e, 0))
        (A (f j) (kk j) (endParam false, 0)) (by
          rw [hend, hend]
          show χ φ _ = χ (f j) _
          rw [hmap φ k e, hmap (f j) (kk j) false, hcrj, hc.t_add_mul]
          have := hγp.int_mul N (t (cr φ k e))
          rw [mul_one] at this
          exact this.symm) (by
          rw [hend, hend]
          show η _ + ρ * 0 = η _ + ρ * 0
          rw [hcrj, hc.t_add_mul]
          have := hηp.int_mul N (t (cr φ k e))
          rw [mul_one] at this
          rw [this])
      have hp : A φ k (endParam e, 0) ∈ (T₀ φ).1.2 (σ' φ k e) := by
        rw [hσ' φ]
        exact mem_bandEnds_iff.2 ⟨(k, e), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hq := hglued.1 hp
      rw [hσ' (f j)] at hq
      obtain ⟨e', hl, s', hs', he'⟩ := mem_bandEnds_iff.1 hq
      obtain rfl : e' = (kk j, false) := (hpar (f j)).eq_of_mem_endSegment ⟨s', hs', he'⟩
        ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hl' : σ' (f j) (kk j) false = σ' φ k e := hl
      rw [← hl', ← hj]
      show _ = if (if σ' (f j) (kk j) false = 1 then (0 : Fin 2) else 1) = 0 then _ else _
      rcases Int.units_eq_one_or (σ' (f j) (kk j) false) with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    refine ⟨ε, mem_univ _, ?_⟩
    funext φ
    refine Subtype.ext (Prod.ext (hB φ).symm ?_)
    show bandEnds (A φ) (σ ε φ) = (T₀ φ).1.2
    rw [hσ' φ]
    congr 1
    funext k e
    exact (hε φ k e).symm

end Lifts

end Surface.IdealTriangulation.IsCutStructure
