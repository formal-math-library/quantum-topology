import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.CrossingScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Descending
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.GluedScalars

/-!
# Polynomials of degree `n - 1` in the ends of descending arcs

On the complex of descending arcs a homogeneous polynomial of degree `n - 1` in the boundary points
that is not zero at `(1, …, 1)` is not null-homotopic. Without crossings this is read off by giving
all variables one value `u` with `u ^ n = 0`. A crossing attached outside is fully faithful and
carries such polynomials to such polynomials, the two ends of a strand at a crossing acting alike,
and moves change the complex only by a shift.

## Main definitions

* `HasNonNullScalars`: the property of a code.

## Main results

* `HasNonNullScalars.attachCrossing`, `HasNonNullScalars.moveEquiv`;
* `hasNonNullScalars_descendingArcs`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization KhovanovRozansky.Gluing VirtualTangleDiagram ArcCode Marking

variable {m n : ℕ}

/-- The homogeneous polynomials of degree `n - 1` in the ends that are not zero at `(1, …, 1)`
give non-zero maps of the complex of the code in the homotopy category. -/
def HasNonNullScalars (n : ℕ) (D : VirtualTangleDiagram m) : Prop :=
  ∀ (ν : Marking D) (ε : Fin m → Bool) (hε : D.isInward = ε) (P : MvPolynomial (Fin m) ℚ)
    (hP : P.IsHomogeneous (n - 1)), eval (fun _ => 1) P ≠ 0 →
      (HomotopyCategory.quotient _ _).map (scalarMap hP (ν.homotopyCube n hε)) ≠ 0

namespace HasNonNullScalars

variable {D E : VirtualTangleDiagram m}

/-- The property passes to codes with shifted complexes. -/
theorem of_isShiftedComplex (h : HasNonNullScalars n D) (e : IsShiftedComplex n D E) :
    HasNonNullScalars n E := by
  intro ν ε hε P hP hP₁ h₀
  obtain ⟨hE, -⟩ := e _ rfl
  have hD : D.isInward = ε := hE.symm.trans hε
  obtain ⟨_, H⟩ := e ε hD
  obtain ⟨j⟩ := nonempty_iso_inclusion (H (Marking.oneOnEach D) ν)
  exact h _ ε hD P hP hP₁ (scalarMap_eq_zero_of_iso hP j (scalarMap_shift_eq_zero hP h₀ _ 0))

/-- Moves keep the property. -/
theorem moveEquiv (hn : 0 < n) (h : HasNonNullScalars n D) (e : D.MoveEquiv E) :
    HasNonNullScalars n E :=
  h.of_isShiftedComplex (.of_moveEquiv hn e)

/-- Isomorphic codes share the property. -/
theorem of_isIso (h : HasNonNullScalars n D) (e : E.IsIso D) : HasNonNullScalars n E :=
  h.of_isShiftedComplex (IsShiftedComplex.of_isIso n e).symm

/-- A crossing attached at two ends keeps the property. -/
theorem attachCrossing (hn : 0 < n) (hD : HasNonNullScalars n D) {e : Fin 2 ↪ Fin m} {r : Fin 4}
    {p : Bool} (h : ∀ c, D.isInward (e c) = slotLeaves p (innerSlot r c)) :
    HasNonNullScalars n (D.attachCrossing e r p h) := by
  intro ν ε' hε' P hP hP₁ h₀
  subst hε'
  have ha := isAttached_attachCrossing D e r p h
  let π : Fin m → Fin m := Equiv.swap (e 0) (e 1)
  have hπ : rename π (rename π P) = P := by
    rw [rename_rename, show π ∘ π = id from funext (Equiv.swap_apply_self _ _), rename_id_apply]
  have hP' : (rename π P).IsHomogeneous (n - 1) := hP.rename_isHomogeneous
  have hP'' : (rename π (rename π P)).IsHomogeneous (n - 1) := hπ.symm ▸ hP
  let μ := Marking.oneOnEach D
  obtain ⟨i⟩ := nonempty_attachFunctor_obj h ha n rfl rfl μ ν
  have htot : (HomotopyCategory.quotient _ _).map (scalarMap hP''
      (BoundedTotal.total (glueFunctor (ha.data n)).flip
        ((Marking.ofStripCrossing r p).homotopyCube n rfl)
        (GluedMarking.heights (stripCrossing r p)) (μ.homotopyCube n rfl))) = 0 := by
    have := scalarMap_eq_zero_of_iso hP i h₀
    revert hP''
    rw [hπ]
    exact fun _ => this
  have hnull := map_scalarMap_eq_zero (ha.data n) (fun j hj => isZero_homotopyCube _ n rfl hj)
    (μ.homotopyCube n rfl) π (fun x => ?_) hP' hP'' htot
  · refine hD μ D.isInward rfl _ hP' (by rw [eval_rename]; exact hP₁) ?_
    refine (fullyFaithfulAttachFunctor hn ha).map_injective ?_
    rw [Functor.map_zero]
    exact hnull
  · by_cases hx : ∃ c, x = e c
    · obtain ⟨c, rfl⟩ := hx
      refine .inr ⟨X (innerEnd c) - X (outerEnd c.rev),
        (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _),
        scalarMap_strand_eq_zero n r p c _, ?_⟩
      show attachLeft e (e c) - C (X (π (e c))) = subst (attachRight e) _
      rw [attachLeft_end, show π (e c) = e c.rev by
        fin_cases c
        · exact Equiv.swap_apply_left _ _
        · exact Equiv.swap_apply_right _ _]
      simp [subst, attachRight, endCases_innerEnd, endCases_outerEnd]
    · rw [not_exists] at hx
      exact .inl ((attachLeft_of_ne hx).trans
        (by rw [show π x = x from Equiv.swap_apply_of_ne_of_ne (hx 0) (hx 1)]))

/-- One strip with a crossing keeps the property. -/
theorem stripStep (hn : 0 < n) {B : VirtualTangleDiagram (m + m)} (hD : HasNonNullScalars n D)
    (hB : B.IsBlockStrip) (hE : E.IsStripStep D B) : HasNonNullScalars n E := by
  obtain ⟨a, ha, r, p, u, hb, rfl⟩ := hB
  obtain ⟨h, e⟩ := hE.exists_isIso_attachCrossing
  exact (hD.attachCrossing hn h).of_isIso e

/-- A list of strips with a crossing each keeps the property. -/
theorem stripChain (hn : 0 < n) {Bs : List (VirtualTangleDiagram (m + m))}
    (hD : HasNonNullScalars n D) (hBs : ∀ B ∈ Bs, B.IsBlockStrip) (hE : IsStripChain D Bs E) :
    HasNonNullScalars n E := by
  induction hE with
  | nil e => exact hD.of_isIso e
  | cons hs _ _ ih =>
    exact ih (hD.stripStep hn (hBs _ List.mem_cons_self) hs)
      fun B hB => hBs B (List.mem_cons_of_mem _ hB)

end HasNonNullScalars

section Crossingless

variable (D : VirtualTangleDiagram m) [IsEmpty (Fin D.numCrossings)]

/-- The value at one variable for all the ends. -/
def diagonalValue : (boundaryMarking D).Ring →+* Polynomial ℚ :=
  eval₂Hom (aeval fun _ : Fin m => (Polynomial.X : Polynomial ℚ)).toRingHom isEmptyElim

lemma diagonalValue_C (c : MvPolynomial (Fin m) ℚ) :
    diagonalValue D (C c) = aeval (fun _ : Fin m => (Polynomial.X : Polynomial ℚ)) c :=
  eval₂Hom_C _ _ c

lemma aeval_diagonal {P : MvPolynomial (Fin m) ℚ} {d : ℕ} (hP : P.IsHomogeneous d) :
    aeval (fun _ : Fin m => (Polynomial.X : Polynomial ℚ)) P =
      Polynomial.C (eval (fun _ => 1) P) * Polynomial.X ^ d := by
  rw [P.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd : a.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.1 ha)
  rw [aeval_monomial, eval_monomial, ← hd, Finsupp.degree_apply, Finsupp.prod, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum]
  simp

/-- The differential of the arcs vanishes at one value with `u ^ n = 0`. -/
lemma diagonalValue_stateTotal_mem (v : (boundaryMarking D).StateChain)
    (s : Finset (Fin D.numCrossings)) (S : Finset (Fin (boundaryMarking D).numRows)) :
    diagonalValue D ((boundaryMarking D).stateTotal n v s S) ∈
      Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n} := by
  have hrow : ∀ i, diagonalValue D ((boundaryMarking D).first n s i) ∈
      Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n} ∧
      diagonalValue D ((boundaryMarking D).second s i) = 0 := by
    intro i
    induction i using Fin.addCases with
    | left q => exact isEmptyElim (finProdFinEquiv.symm q).1
    | right q =>
      constructor
      · simp only [Marking.first, Fin.append_right, get_arcs_boundaryMarking D rfl q,
          map_arcPolynomial, diagonalValue_C, aeval_X, arcPolynomial_self]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · simp only [Marking.second, Fin.append_right, get_arcs_boundaryMarking D rfl q, map_sub,
          diagonalValue_C, aeval_X, sub_self]
  rw [stateTotal_apply, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply,
    map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  show diagonalValue D (koszulSign S i * _ * _) ∈ _
  rw [map_mul, map_mul]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
  split
  · exact (hrow i).1
  · rw [(hrow i).2]
    exact zero_mem _

/-- A crossingless code without circles has the property. -/
theorem hasNonNullScalars_of_crossingless (hn : 0 < n) (hf : D.numFreeCircles = 0) :
    HasNonNullScalars n D := by
  classical
  intro ν' ε hε P hP hP₁ h₀
  subst hε
  let ν := boundaryMarking D
  have : IsEmpty ν.MarklessCircle := ⟨fun f => (finCongr hf f.1).elim0⟩
  obtain ⟨a⟩ := Marking.nonempty_tangleComplex_iso_marking n rfl ν ν'
  have h₁ := scalarMap_eq_zero_of_iso hP
    (((finiteCohomology n _).ι.mapHomotopyCategory _).mapIso a) h₀
  obtain ⟨h, K, -, -, -, heq⟩ := (ν.scalarMap_eq_zero_iff n hP rfl).1 h₁
  have hE : ν.stateEdgeSum n = 0 := LinearMap.ext fun v => funext fun s => by
    rw [stateEdgeSum_apply]
    exact Fintype.sum_empty _
  rw [hE, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, zero_add, ZMod.val_zero, pow_zero,
    one_smul] at heq
  let I : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n}
  have hK : ∀ w : ν.StateChain, (∀ s S, diagonalValue D (w s S) ∈ I) →
      diagonalValue D (K w ∅ ∅) ∈ I := by
    intro w hw
    choose c hc using fun s S => C_surjective ν.InternalMark (w s S)
    have hsum : w = ∑ s, ∑ S, c s S • Pi.single s (Pi.single S 1) := by
      funext s S
      rw [Finset.sum_apply, Fintype.sum_eq_single s fun x hx => ?_]
      · rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_eq_single S fun x hx => ?_]
        · rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, ← hc,
            algebra_compatible_smul ν.Ring (c s S), smul_eq_mul, mul_one]
          rfl
        · rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hx.symm,
            smul_zero]
      · rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [Pi.smul_apply, Pi.single_eq_of_ne hx.symm, smul_zero]
    rw [hsum, map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Submodule.sum_mem _ fun S _ => ?_
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, algebra_compatible_smul ν.Ring (c s S),
      smul_eq_mul, map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    have := hw s S
    rwa [← hc] at this
  let e₀ : ν.StateChain := Pi.single ∅ (Pi.single ∅ 1)
  have hmem : diagonalValue D ((P • e₀) ∅ ∅) ∈ I := by
    rw [show P • e₀ = ν.stateTotal n (K e₀) + K (ν.stateTotal n e₀) from
      LinearMap.congr_fun heq e₀]
    simp only [Pi.add_apply, map_add]
    exact add_mem (diagonalValue_stateTotal_mem D _ _ _)
      (hK _ fun s S => diagonalValue_stateTotal_mem D _ s S)
  rw [Pi.smul_apply, Pi.smul_apply,
    show e₀ ∅ ∅ = 1 by simp [e₀], algebra_compatible_smul ν.Ring P, smul_eq_mul, mul_one,
    MvPolynomial.algebraMap_eq, diagonalValue_C, aeval_diagonal hP,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hmem
  have := hmem (n - 1) (by omega)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at this
  exact hP₁ this

end Crossingless

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {k : ℕ} {T : VirtualTangleDiagram m}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {e : Fin m → PictureEnd} {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- **Descending arcs have non-null scalars of degree `n - 1`.** -/
theorem hasNonNullScalars_descendingArcs (hn : 0 < n) (A : L.DescendingArcs c r k)
    (hL : L.IsGeneric) (hT : L.IsTangleIn c r T point ends e circle) : HasNonNullScalars n T := by
  obtain ⟨D₀, D, Bs, -, hc₀, hf₀, hBs, hchain, hmoves⟩ :=
    A.exists_crossingless_presentation hL hT
  have : IsEmpty (Fin D₀.numCrossings) := hc₀ ▸ Fin.isEmpty'
  exact ((hasNonNullScalars_of_crossingless D₀ hn hf₀).stripChain hn hBs hchain).moveEquiv hn
    (.symm _ _ hmoves)

end Canon.LinkHomology.KhovanovRozansky

end
