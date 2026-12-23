import Canon.Lemmas.Links5.Connection.FlatField
import Canon.Lemmas.Links5.Connection.Invariant
import Canon.Lemmas.Links5.Connection.Level
import Canon.Published5.FlatField

/-!
# Ocneanu's compactness argument

A bounded operator between the open strings of two connections that commutes with the string
algebras on both sides has the matrix entries of a flat field.

## Main definitions

* `Links5.HasEntries`: an operator has the matrix entries of a family of matrices between parallel
  vertical edges.

## Main results

* `Links5.exists_hasEntries`: for one length of open strings there is such a family.
* `Links5.exists_flat`: all large lengths have the same family, and it commutes with the cells.
* `Links5.bijective_toHom`: every map of bimodules comes from exactly one flat field.
-/

open Filter
open scoped Matrix ComplexConjugate InnerProductSpace

noncomputable section

namespace Links5

open Published5 PathSystem

variable {K L : PointedGraph} {α β : Connection K L}

/-! ### The actions on open strings of one length -/

section Actions

variable {n : ℕ}

/-- The left action on open strings of length `n`. -/
theorem left_ofLevel {s : K.Strings} (h : StartsAt n s) (x : α.Level n) :
    α.left ⟨toCLM s, PointedGraph.toCLM_mem s⟩ (ofLevel α.paths n x) =
      ofLevel α.paths n fun w => amplify α.Edge (s.1 n) w * x w := by
  rw [Connection.left_toCLM]
  refine toCLM_ofLevel (T := α.leftMul s) (fun m hm w => ?_) x
  have h1 : s.1 (m + 1) = amplify K.Edge (s.1 m) := funext fun v =>
    (Matrix.mul_one _).symm.trans ((h m hm v).trans (Matrix.one_mul _))
  exact (congrArg (fun b : ∀ v, Matrix (K.Path (m + 1) v) (K.Path (m + 1) v) ℂ =>
    amplify α.Edge b w * α.paths.rewrite m w) h1).trans (amplify_amplify_mul_exchange (s.1 m) w)

/-- The right action on open strings of length `n`. -/
theorem right_ofLevel {s : L.Strings} (h : StartsAt n s) (x : α.Level n) :
    (α.right ⟨toCLM s, PointedGraph.toCLM_mem s⟩).unop (ofLevel α.paths n x) =
      ofLevel α.paths n fun w => x w * s.1 n w := by
  obtain ⟨X, rfl, hX⟩ := exists_intertwiner n x
  rw [ofLevel_eq_vector hX, Connection.right_vector, PointedGraph.toCLM_vacuum, toCLM_vector]
  exact (ofLevel_eq_vector (StartsAt.comp hX h)).symm

theorem dagger_startsAt {s : K.Strings} (h : StartsAt n s) : StartsAt n (dagger s) :=
    fun m hm w => by
  have h1 : s.1 (m + 1) w = amplify K.Edge (s.1 m) w :=
    (Matrix.mul_one _).symm.trans ((h m hm w).trans (Matrix.one_mul _))
  exact (Matrix.mul_one _).trans ((congrArg Matrix.conjTranspose h1).trans
    ((amplify_conjTranspose (s.1 m) w).trans (Matrix.one_mul _).symm))

end Actions

/-! ### The matrix entries of a bimodule map -/

section Entries

variable {T : α.paths.Space →L[ℂ] β.paths.Space}

/-- A bimodule map respects matrices between the initial parts of open strings. -/
theorem inner_amplify_mul (hT : ∀ k, T ∘L α.left k = β.left k ∘L T) {n : ℕ}
    (a : ∀ v, Matrix (K.Path n v) (K.Path n v) ℂ) (x : α.Level n) (y : β.Level n) :
    ⟪ofLevel β.paths n y, T (ofLevel α.paths n fun w => amplify α.Edge a w * x w)⟫_ℂ =
      ⟪ofLevel β.paths n fun w => amplify β.Edge (fun v => (a v)ᴴ) w * y w,
        T (ofLevel α.paths n x)⟫_ℂ := by
  obtain ⟨s, rfl, hs⟩ := exists_intertwiner (R := K.paths) n a
  have h1 := DFunLike.congr_fun (hT ⟨toCLM s, PointedGraph.toCLM_mem s⟩) (ofLevel α.paths n x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, left_ofLevel hs] at h1
  have h2 := left_ofLevel (dagger_startsAt hs) y
  have h3 : star (⟨toCLM s, PointedGraph.toCLM_mem s⟩ : K.stringAlgebra.toStarSubalgebra) =
    ⟨toCLM (dagger s), PointedGraph.toCLM_mem _⟩ := Subtype.ext (adjoint_toCLM s)
  rw [← h3, map_star, ContinuousLinearMap.star_eq_adjoint] at h2
  refine (congrArg _ h1).trans ((ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans ?_)
  exact congrArg (inner ℂ · _) h2

/-- A bimodule map respects matrices between the final parts of open strings. -/
theorem inner_mul_right (hT : ∀ y, T ∘L (α.right y).unop = (β.right y).unop ∘L T) {n : ℕ}
    (b : ∀ w, Matrix (L.Path n w) (L.Path n w) ℂ) (x : α.Level n) (y : β.Level n) :
    ⟪ofLevel β.paths n y, T (ofLevel α.paths n fun w => x w * b w)⟫_ℂ =
      ⟪ofLevel β.paths n fun w => y w * (b w)ᴴ, T (ofLevel α.paths n x)⟫_ℂ := by
  obtain ⟨s, rfl, hs⟩ := exists_intertwiner (R := L.paths) n b
  have h1 := DFunLike.congr_fun (hT ⟨toCLM s, PointedGraph.toCLM_mem s⟩) (ofLevel α.paths n x)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, right_ofLevel hs] at h1
  have h2 := right_ofLevel (dagger_startsAt hs) y
  have h3 : star (⟨toCLM s, PointedGraph.toCLM_mem s⟩ : L.stringAlgebra.toStarSubalgebra) =
    ⟨toCLM (dagger s), PointedGraph.toCLM_mem _⟩ := Subtype.ext (adjoint_toCLM s)
  rw [← h3, map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint] at h2
  refine (congrArg _ h1).trans ((ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans ?_)
  exact congrArg (inner ℂ · _) h2

/-- The matrix entries of an operator between the open strings of length `n` are those of a family
of matrices between parallel vertical edges. -/
def HasEntries (T : α.paths.Space →L[ℂ] β.paths.Space) (n : ℕ)
    (c : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ) : Prop :=
  ∀ (x : α.Level n) (y : β.Level n), ⟪ofLevel β.paths n y, T (ofLevel α.paths n x)⟫_ℂ =
    PointedGraph.stringTrace n fun w => (y w)ᴴ * (whisker (K.Path n) c w * x w)

/-- The matrix entries of a bimodule map between the open strings of one length are those of
matrices between parallel vertical edges. -/
theorem exists_hasEntries (hl : ∀ k, T ∘L α.left k = β.left k ∘L T)
    (hr : ∀ y, T ∘L (α.right y).unop = (β.right y).unop ∘L T) (n : ℕ) :
    ∃ c : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ,
      (∀ v w, (K.Path n v → L.Path n w → False) → c v w = 0) ∧ HasEntries T n c := by
  let B : β.Level n →ₗ⋆[ℂ] α.Level n →ₗ[ℂ] ℂ :=
    ((innerₛₗ ℂ).comp (ofLevel β.paths n)).compl₂ (T.toLinearMap ∘ₗ ofLevel α.paths n)
  obtain ⟨c, h0, hc⟩ := exists_whisker_of_invariant (P := K.Path n) (N := L.Path n) (E := α.Edge)
    (F := β.Edge) B (fun a y x => inner_amplify_mul hl a x y) fun b y x => inner_mul_right hr b x y
  have h1 : (L.norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.norm_pos.ne'
  refine ⟨fun v w => ((L.norm : ℂ) ^ n * (L.weight w : ℂ)⁻¹) • c v w, fun v w h => ?_,
    fun x y => ?_⟩
  · exact (congrArg _ (h0 v w h)).trans (smul_zero _)
  · refine (hc y x).trans ((PointedGraph.stringTrace_apply n _).trans ?_).symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h2 : (L.weight w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (L.weight_pos w).ne'
    have h3 : whisker (K.Path n) (fun v w => ((L.norm : ℂ) ^ n * (L.weight w : ℂ)⁻¹) • c v w) w =
        ((L.norm : ℂ) ^ n * (L.weight w : ℂ)⁻¹) • whisker (K.Path n) c w := whisker_smul _ c w
    rw [h3, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, inv_pow]
    field_simp

end Entries

/-! ### Single open strings -/

section OpenString

variable {n : ℕ} {v : K.Vertex} {w : L.Vertex}

variable (α) in
/-- The open string with the given initial part, vertical edge and final part. -/
def openString (p : K.Path n v) (e : α.Edge v w) (η : L.Path n w) : α.Level n :=
  Pi.single w (Matrix.single ⟨v, p, e⟩ η 1)

theorem stringTrace_openString (c : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ) (p : K.Path n v)
    (η : L.Path n w) (f : β.Edge v w) (e : α.Edge v w) :
    (PointedGraph.stringTrace n fun w' => (openString β p f η w')ᴴ *
      (whisker (K.Path n) c w' * openString α p e η w')) =
      (L.norm : ℂ)⁻¹ ^ n * (L.weight w * c v w f e) := by
  refine (PointedGraph.stringTrace_apply n _).trans (congrArg _ ?_)
  rw [Finset.sum_eq_single w]
  · refine congrArg _ ?_
    rw [openString, openString, Pi.single_eq_same, Pi.single_eq_same, Matrix.conjTranspose_single,
      star_one, ← Matrix.mul_assoc, Matrix.single_mul_mul_single, Matrix.trace_single_eq_same,
      whisker_apply, if_pos rfl, one_mul, mul_one]
  · intro w' _ h
    refine mul_eq_zero_of_right _ ?_
    rw [openString, Pi.single_eq_of_ne h, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.trace_zero]
  · exact fun h => absurd (Finset.mem_univ w) h

theorem stringTrace_embed_openString (d : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ)
    (p : K.Path n v) (η : L.Path n w) (f : β.Edge v w) (e : α.Edge v w) :
    (PointedGraph.stringTrace (n + 1) fun w' => (Connection.embed n (openString β p f η) w')ᴴ *
      (whisker (K.Path (n + 1)) d w' * Connection.embed n (openString α p e η) w')) =
      (L.norm : ℂ)⁻¹ ^ (n + 1) * ∑ w', L.weight w' * ∑ l : L.Edge w w',
        ((β.matrix v w')ᴴ * (whisker (K.Edge v) d w' * α.matrix v w')) ⟨w, f, l⟩ ⟨w, e, l⟩ := by
  refine (PointedGraph.stringTrace_apply (n + 1) _).trans (congrArg _ ?_)
  refine Finset.sum_congr rfl fun w' _ => congrArg _ ?_
  have h : ((exchange (K.Path n) β.matrix w' * amplify L.Edge (openString β p f η) w')ᴴ *
      (whisker (Prolong (K.Path n) K.Edge) d w' *
        (exchange (K.Path n) α.matrix w' * amplify L.Edge (openString α p e η) w'))).trace =
      ∑ l, ((β.matrix v w')ᴴ * (whisker (K.Edge v) d w' * α.matrix v w')) ⟨w, f, l⟩ ⟨w, e, l⟩ := by
    rw [whisker_prolong, Matrix.conjTranspose_mul, exchange_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (exchange (K.Path n) (fun v => whisker (K.Edge v) d) w'),
      exchange_mul,
      ← Matrix.mul_assoc (exchange (K.Path n) (fun v x => (β.matrix v x)ᴴ) w'),
      exchange_mul, openString, openString, trace_amplify_single]
    exact Finset.sum_congr rfl fun l _ => (exchange_apply w' v p p f l e l).trans (if_pos rfl)
  exact h

theorem norm_openString (p : K.Path n v) (e : α.Edge v w) (η : L.Path n w) :
    ‖ofLevel α.paths n (openString α p e η)‖ ^ 2 = L.norm⁻¹ ^ n * L.weight w := by
  have h1 := stringTrace_openString (α := α) (β := α) (fun v w => 1) p η e e
  simp only [whisker_one, Matrix.one_mul, Matrix.one_apply_eq, mul_one] at h1
  have h3 := (inner_ofLevel (openString α p e η) (openString α p e η)).trans h1
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h3]
  norm_cast

variable {T : α.paths.Space →L[ℂ] β.paths.Space} {c d : ∀ v w, Matrix (β.Edge v w) (α.Edge v w) ℂ}

/-- The matrices of an operator are bounded by its norm. -/
theorem HasEntries.norm_le (hc : HasEntries T n c) (p : K.Path n v) (η : L.Path n w)
    (f : β.Edge v w) (e : α.Edge v w) : ‖c v w f e‖ ≤ ‖T‖ := by
  have h1 := (hc _ _).trans (stringTrace_openString c p η f e)
  have h2 : 0 < L.norm⁻¹ ^ n * L.weight w :=
    mul_pos (pow_pos (inv_pos.2 L.norm_pos) n) (L.weight_pos w)
  have h3 : ‖ofLevel β.paths n (openString β p f η)‖ =
      ‖ofLevel α.paths n (openString α p e η)‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_openString, norm_openString]
  have h4 := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left
    (T.le_opNorm (ofLevel α.paths n (openString α p e η)))
    (norm_nonneg (ofLevel β.paths n (openString β p f η))))
  rw [h1, h3, mul_left_comm ‖_‖, ← sq, norm_openString, ← mul_assoc, norm_mul] at h4
  have h5 : ‖(L.norm : ℂ)⁻¹ ^ n * L.weight w‖ = L.norm⁻¹ ^ n * L.weight w := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h2]
  rw [h5, mul_comm] at h4
  exact le_of_mul_le_mul_right h4 h2

/-- The matrices of an operator for one length are determined by those for the next length. -/
theorem HasEntries.step (hc : HasEntries T n c) (hd : HasEntries T (n + 1) d) (p : K.Path n v)
    (η : L.Path n w) (f : β.Edge v w) (e : α.Edge v w) :
    L.norm * L.weight w * c v w f e = ∑ w', L.weight w' * ∑ l : L.Edge w w',
      ((β.matrix v w')ᴴ * (whisker (K.Edge v) d w' * α.matrix v w')) ⟨w, f, l⟩ ⟨w, e, l⟩ := by
  have h1 := (stringTrace_embed_openString d p η f e).symm.trans (hd _ _).symm
  have h2 := (stringTrace_openString c p η f e).symm.trans (hc _ _).symm
  have h3 := ofLevel_succ (R := α.paths) (openString α p e η)
  have h4 := ofLevel_succ (R := β.paths) (openString β p f η)
  have h5 : (L.norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 L.norm_pos.ne'
  have h6 := h1.trans ((congrArg₂ (fun a b => ⟪a, T b⟫_ℂ) h4 h3).trans h2.symm)
  rw [pow_succ, mul_assoc] at h6
  rw [mul_assoc, ← mul_left_cancel₀ (pow_ne_zero n (inv_ne_zero h5)) h6, mul_inv_cancel_left₀ h5]

end OpenString

/-! ### Flat fields -/

/-- Matrices between vertical edges are determined by their action on edges of `K` followed by a
vertical edge. -/
theorem eq_of_whisker_eq {c d : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ}
    (h : ∀ x w, whisker (K.Edge x) c w = whisker (K.Edge x) d w) : c = d := by
  funext y w
  ext f e
  obtain ⟨x, ⟨k⟩⟩ := K.exists_edge y
  have h1 := congrFun (congrFun (h x w) ⟨y, K.rev k, f⟩) ⟨y, K.rev k, e⟩
  rwa [whisker_apply, whisker_apply, if_pos rfl, if_pos rfl] at h1

/-- **Ocneanu's compactness argument.** The matrix entries of a bounded bimodule map between the
open strings of two connections are those of one family of matrices between parallel vertical edges,
and this family commutes with the cells. -/
theorem exists_flat {T : α.paths.Space →L[ℂ] β.paths.Space}
    (hl : ∀ k, T ∘L α.left k = β.left k ∘L T)
    (hr : ∀ y, T ∘L (α.right y).unop = (β.right y).unop ∘L T) :
    ∃ u : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ,
      (∀ x w, whisker (K.Edge x) u w * α.matrix x w = β.matrix x w * amplify L.Edge (u x) w) ∧
      ∀ᶠ n in atTop, HasEntries T n u := by
  choose c h0 hc using exists_hasEntries hl hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (K.eventually_nonempty_path.and L.eventually_nonempty_path)
  let d : ℕ → ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ := fun n => c (N + n)
  have hd : ∀ n x z, ¬ (Nonempty (K.Path (N + n) x) ∧ Nonempty (L.Path (N + n) z)) → d n x z = 0 :=
    fun n x z h => h0 (N + n) x z fun p η => h ⟨⟨p⟩, ⟨η⟩⟩
  have hstep : ∀ n x z f e, L.norm * L.weight z * d n x z f e =
      ∑ w, L.weight w * ∑ l : L.Edge z w, ((β.matrix x w)ᴴ *
        (whisker (K.Edge x) (d (n + 1)) w * α.matrix x w)) ⟨z, f, l⟩ ⟨z, e, l⟩ := by
    intro n x z f e
    by_cases h : Nonempty (K.Path (N + n) x) ∧ Nonempty (L.Path (N + n) z)
    · exact h.1.elim fun p => h.2.elim fun η => (hc (N + n)).step (hc (N + (n + 1))) p η f e
    · rw [hd n x z h, Matrix.zero_apply, mul_zero]
      refine (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero
        fun l _ => ?_)).symm
      rw [whisker_eq_zero fun y k => h0 (N + (n + 1)) y w fun p η => h ⟨?_, ?_⟩, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.zero_apply]
      · refine (hN (N + n) (Nat.le_add_right N n)).1 x (Bool.not_inj ?_)
        rw [← K.odd_of_edge k, PointedGraph.odd_eq_bodd p, ← Nat.bodd_succ]
        rfl
      · refine (hN (N + n) (Nat.le_add_right N n)).2 z (Bool.not_inj ?_)
        rw [← L.odd_of_edge l, PointedGraph.odd_eq_bodd η, ← Nat.bodd_succ]
        rfl
  have hR : ∀ n x z f e, ‖d n x z f e‖ ≤ ‖T‖ := fun n x z f e => by
    by_cases h : Nonempty (K.Path (N + n) x) ∧ Nonempty (L.Path (N + n) z)
    · exact h.1.elim fun p => h.2.elim fun η => (hc (N + n)).norm_le p η f e
    · rw [hd n x z h, Matrix.zero_apply, norm_zero]
      exact norm_nonneg T
  have h1 : ∀ n x w, whisker (K.Edge x) (d (n + 1)) w * α.matrix x w =
      β.matrix x w * amplify L.Edge (d n x) w := fun n x w =>
    (congrFun (congrFun (beforeCell_eq_afterCell hstep hR n) x) w).symm
  have h2 := fun n => flat_symm (h1 n)
  have h3 : ∀ n, d (n + 2) = d n := fun n => eq_of_whisker_eq fun x w => by
    have h := (h1 (n + 1) x w).trans (h2 n x w).symm
    rw [← Matrix.mul_one (whisker (K.Edge x) (d (n + 2)) w), ← α.matrix_mul_conjTranspose,
      ← Matrix.mul_assoc, h, Matrix.mul_assoc, α.matrix_mul_conjTranspose, Matrix.mul_one]
  have h4 : ∀ n, d 0 + d 1 = d n + d (n + 1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [ih, h3, add_comm]
  refine ⟨d 0 + d 1, fun x w => ?_, eventually_atTop.2 ⟨N, fun n hn x y => ?_⟩⟩
  · have h5 : amplify L.Edge ((d 0 + d 1) x) w =
        amplify L.Edge (d 0 x) w + amplify L.Edge (d 1 x) w := amplify_add _ _ w
    rw [h5, whisker_add, Matrix.add_mul, Matrix.mul_add, h1 0, h2 0, add_comm]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hc, h4 m]
    have h5 : whisker (K.Path (N + m)) (d m + d (m + 1)) = whisker (K.Path (N + m)) (c (N + m)) :=
      funext fun w => by
        rw [whisker_add, whisker_eq_zero (c := d (m + 1)) fun v p =>
          h0 (N + (m + 1)) v w fun q η => ?_, add_zero]
        have h6 := (PointedGraph.odd_eq_bodd p).symm.trans (PointedGraph.odd_eq_bodd q)
        rw [← add_assoc, Nat.bodd_succ] at h6
        exact Bool.not_ne_self _ h6.symm
    rw [h5]

/-- Matrices between parallel vertical edges are determined by the operator. -/
theorem HasEntries.unique {T : α.paths.Space →L[ℂ] β.paths.Space}
    {c d : ∀ x z, Matrix (β.Edge x z) (α.Edge x z) ℂ} (hc : ∀ᶠ n in atTop, HasEntries T n c)
    (hd : ∀ᶠ n in atTop, HasEntries T n d) : c = d := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hc.and hd).and
    (K.eventually_nonempty_path.and L.eventually_nonempty_path))
  funext x z
  ext f e
  obtain ⟨n, hn, hx⟩ : ∃ n, N ≤ n ∧ K.odd x = n.bodd := by
    by_cases h : K.odd x = N.bodd
    · exact ⟨N, le_rfl, h⟩
    · exact ⟨N + 1, N.le_succ, by rw [Nat.bodd_succ]; exact Bool.eq_not_of_ne h⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hN n hn
  obtain ⟨p⟩ := h3 x hx
  obtain ⟨η⟩ := h4 z ((α.odd_of_edge e).trans hx)
  have h := (stringTrace_openString c p η f e).symm.trans
    ((h1 _ _).symm.trans ((h2 _ _).trans (stringTrace_openString d p η f e)))
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (L.weight_pos z).ne') (mul_left_cancel₀ ?_ h)
  exact pow_ne_zero n (inv_ne_zero (Complex.ofReal_ne_zero.2 L.norm_pos.ne'))

/-- The operator of a flat field has the matrix entries of the flat field. -/
theorem hasEntries_toIntertwiner (u : FlatField α β) (n : ℕ) :
    HasEntries (toCLM u.toIntertwiner) n u.val := fun x y => by
  rw [toCLM_ofLevel (T := u.toIntertwiner) fun m _ => whisker_mul_exchange u.whisker_mul_matrix]
  exact inner_ofLevel y _

/-- **Every map between the bimodules of two connections comes from exactly one flat field.** -/
theorem bijective_toHom :
    Function.Bijective (FlatField.toHom : FlatField α β → (α.toBimodule ⟶ β.toBimodule)) := by
  refine ⟨fun u v h => ?_, fun T => ?_⟩
  · have h1 : toCLM u.toIntertwiner = toCLM v.toIntertwiner :=
      congrArg (fun T : α.toBimodule ⟶ β.toBimodule => T.toCLM) h
    have h2 := HasEntries.unique (.of_forall (hasEntries_toIntertwiner u))
      (h1 ▸ Eventually.of_forall (hasEntries_toIntertwiner v))
    obtain ⟨u, _⟩ := u
    obtain ⟨v, _⟩ := v
    obtain rfl : u = v := h2
    rfl
  · obtain ⟨u, h1, h2⟩ := exists_flat (T := T.toCLM) T.comp_left T.comp_right
    let v : FlatField α β := ⟨u, fun {x y z w} k m m' l => by
      have h := congrFun (congrFun (h1 x w) ⟨y, k, m'⟩) ⟨z, m, l⟩
      rw [whisker_mul_apply, mul_amplify_apply] at h
      exact h.symm⟩
    refine ⟨v, VonNeumannAlgebra.Bimodule.Hom.ext (ext_inner_ofLevel ?_)⟩
    filter_upwards [h2] with n hn x y
    exact (hasEntries_toIntertwiner v n x y).trans (hn x y).symm

end Links5
