/-
The nested punctual Hilbert scheme of two points of a singular germ, as a variety.
-/
import Canon.Lemmas.Supplements.ComplexVariety.HomogeneousCoord
import Canon.Lemmas.PlaneCurve.NodeLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PuncturedLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cone.Variety

/-!
# The punctual Hilbert schemes of two points of a singular germ

For a germ in `(x, y)^2`, for example the node `x y` or the cusp `y² - x³`, the ideals of colength
two are the ideals of the tangent directions at the origin.  So the nested punctual Hilbert scheme
`C^{[1 ≤ 2]}` is a projective line, as a variety.

## Main result

* `Supplements.exists_isRegularMap_nestedHilbertImage_one_one`
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial PlaneCurve FurtherNotions Set
  FurtherNotions.WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

variable {L : Ideal convergentSeries} (hL : ∀ d, L ≤ directionIdeal d)

/-- The value at the origin and the derivative at the origin along `d`, as linear forms on a
quotient of `ℂ{x, y}`. -/
noncomputable def jetForms (d : ℂ × ℂ) (i : Fin 2) : Dual ℂ (convergentSeries ⧸ L) :=
  ((L.restrictScalars ℂ).liftQ ((LinearMap.proj i).comp (jetMap d)) fun g hg => by
    simp [(mem_directionIdeal d g).1 (hL d hg)]) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ L).symm.toLinearMap

theorem jetForms_mk (d : ℂ × ℂ) (i : Fin 2) (g : convergentSeries) :
    jetForms hL d i (Ideal.Quotient.mk L g) = jetMap d g i := rfl

theorem isCoframe_jetForms (d : Direction) : (directionPoint hL d).IsCoframe (jetForms hL d.1) := by
  refine Eq.trans ?_ (directionPoint_toSubmodule hL d).symm
  ext a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Submodule.mem_iInf, Submodule.restrictScalars_mem,
    ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (hL d.1),
    mem_directionIdeal, funext_iff]
  rfl

/-- The Plücker coordinates of the ideal of a direction are linear in the direction. -/
theorem pluckerCoord_jetForms (d : ℂ × ℂ) (v : Fin 2 → convergentSeries ⧸ L) :
    pluckerCoord (jetForms hL d) v = d.1 * pluckerCoord (jetForms hL (1, 0)) v +
      d.2 * pluckerCoord (jetForms hL (0, 1)) v := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (v 0)
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (v 1)
  simp only [pluckerCoord, Matrix.det_fin_two, Matrix.of_apply, ← hg, ← hh, jetForms_mk]
  simp [jetMap]
  ring

/-- The Plücker coordinate of the ideal of a direction at `1` and a linear series. -/
theorem pluckerCoord_jetForms_linear (d : ℂ × ℂ) (u : Fin 2 → ℂ) :
    pluckerCoord (jetForms hL d) ![Ideal.Quotient.mk L 1,
      Ideal.Quotient.mk L (u 0 • PlaneCurve.X 0 + u 1 • PlaneCurve.X 1)] =
        d.1 * u 0 + d.2 * u 1 := by
  simp only [pluckerCoord, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, jetForms_mk, jetMap_one, jetMap_linear]
  simp

/-- The coordinates of a point of the projective line, as a direction. -/
theorem direction_ne_zero {W : Grassmannian ℂ (Fin 2 → ℂ) 1} {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)}
    (hφ : W.IsCoframe φ) : ((homogeneousCoord φ 0, homogeneousCoord φ 1) : ℂ × ℂ) ≠ 0 := by
  intro h
  refine homogeneousCoord_ne_zero hφ (funext fun i => ?_)
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The Plücker coordinates of a point of the projective line. -/
theorem pluckerCoord_eq_homogeneousCoord (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (v : Fin 1 → Fin 2 → ℂ) :
    pluckerCoord φ v = homogeneousCoord φ 0 * v 0 0 + homogeneousCoord φ 1 * v 0 1 := by
  rw [pluckerCoord_eq_sum_homogeneousCoord, Fin.sum_univ_two, mul_comm, mul_comm (v 0 1)]

/-- **A set of pairs of subspaces given by the directions is a projective line** if the second
subspace is the ideal of the direction and the Plücker coordinates of the first are polynomials in
the direction: the map from the projective line is bijective and regular in both directions. -/
theorem exists_equiv_of_directions {a : ℕ}
    {T : Set (Grassmannian ℂ (convergentSeries ⧸ L) a × Grassmannian ℂ (convergentSeries ⧸ L) 2)}
    {P : Direction → T} (hs : Function.Surjective P) (hP₂ : ∀ d, (P d).1.2 = directionPoint hL d)
    (hP : ∀ d e : Direction, d.1.1 * e.1.2 = d.1.2 * e.1.1 → P d = P e)
    {F : (Fin a → convergentSeries ⧸ L) → MvPolynomial (Fin 2) ℂ}
    (hF : ∀ d, ∃ φ, (P d).1.1.IsCoframe φ ∧ ∀ v, pluckerCoord φ v = eval ![d.1.1, d.1.2] (F v)) :
    ∃ e : ComplexVariety.Points 2 ≃ T,
      (∀ W φ (hφ : W.1.1.IsCoframe φ), e W = P ⟨_, direction_ne_zero hφ⟩) ∧
      IsRegularPairMap _ _ e ∧ IsRegularPairMap _ _ e.symm := by
  let g (W : ComplexVariety.Points 2) : T :=
    P ⟨_, direction_ne_zero (exists_isCoframe W.1.1).choose_spec⟩
  have hg (W φ) (hφ : W.1.1.IsCoframe φ) : g W = P ⟨_, direction_ne_zero hφ⟩ := by
    obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (exists_isCoframe W.1.1).choose_spec hφ
    refine hP _ _ ?_
    simp only [hc, Pi.smul_apply, smul_eq_mul]
    ring
  -- the ideal of a point has the jets along the direction as a coframe
  have hco (W φ) (hφ : W.1.1.IsCoframe φ) : (g W).1.2.IsCoframe
      (jetForms hL (homogeneousCoord φ 0, homogeneousCoord φ 1)) := by
    rw [hg W φ hφ, hP₂]
    exact isCoframe_jetForms hL ⟨_, direction_ne_zero hφ⟩
  have hinj : Function.Injective g := fun W W' h => by
    obtain ⟨φ, hφ⟩ := exists_isCoframe W.1.1
    obtain ⟨χ, hχ⟩ := exists_isCoframe W'.1.1
    replace h := congrArg (fun x : T => x.1.2) (((hg W φ hφ).symm.trans h).trans (hg W' χ hχ))
    rw [hP₂, hP₂, directionPoint_eq_iff] at h
    have key (v w) : pluckerCoord φ v * pluckerCoord χ w = pluckerCoord φ w * pluckerCoord χ v := by
      simp only [pluckerCoord_eq_homogeneousCoord]
      linear_combination (v 0 0 * w 0 1 - w 0 0 * v 0 1) * h
    refine Subtype.ext (Prod.ext (Grassmannian.ext (le_antisymm
      (fun v hv => mem_of_pluckerCoord_mul_eq hφ hχ key hv)
      fun v hv => mem_of_pluckerCoord_mul_eq hχ hφ (fun v w => ?_) hv))
      (eq_of_isCoframe (isCoframe_fin_zero _ 0) (isCoframe_fin_zero _ 0)))
    rw [mul_comm, key w v, mul_comm]
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨d, rfl⟩ := hs y
    obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq (x := ![d.1.1, d.1.2]) fun h => d.2
      (Prod.ext (congrFun h 0) (congrFun h 1))
    refine ⟨⟨W, mem_univ W⟩, (hg _ _ hW).trans (hP _ _ ?_)⟩
    simp [homogeneousCoord_rowForm, mul_comm]
  have hbij : Function.Bijective g := ⟨hinj, hsurj⟩
  refine ⟨.ofBijective g hbij, hg, fun x => ?_, fun y => ?_⟩
  · let k (i : Fin 2) : (Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ) := .inl fun _ => Pi.single i 1
    let G (v : Fin 2 → convergentSeries ⧸ L) :
        MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
      C (pluckerCoord (jetForms hL (1, 0)) v) * X (k 0) +
        C (pluckerCoord (jetForms hL (0, 1)) v) * X (k 1)
    have hk (φ ψ) : pairCoord φ ψ ∘ k = ![homogeneousCoord φ 0, homogeneousCoord φ 1] := by
      ext i
      fin_cases i <;> exact (homogeneousCoord_eq_pluckerCoord φ _).symm
    have hG (φ ψ v) : eval (pairCoord φ ψ) (G v) =
        pluckerCoord (jetForms hL (homogeneousCoord φ 0, homogeneousCoord φ 1)) v := by
      rw [pluckerCoord_jetForms]
      simp [G, k, pairCoord, ← homogeneousCoord_eq_pluckerCoord, mul_comm]
    have hF' (W φ ψ) (hφ : W.1.1.IsCoframe φ) : ∃ χ, (g W).1.1.IsCoframe χ ∧
        ∀ v, eval (pairCoord φ ψ) (rename k (F v)) = pluckerCoord χ v := by
      obtain ⟨χ, hχ, hχF⟩ := hF ⟨_, direction_ne_zero hφ⟩
      exact ⟨χ, hg W φ hφ ▸ hχ, fun v => by rw [eval_rename, hk, hχF]⟩
    refine ⟨fun v => rename k (F v), G, fun φ ψ hφ hψ => ?_,
      fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ?_⟩
    · obtain ⟨χ, hχ, hχF⟩ := hF' x φ ψ hφ
      simp only [hG, hχF]
      exact ⟨hχ.exists_pluckerCoord_ne_zero, (hco x φ hφ).exists_pluckerCoord_ne_zero⟩
    · obtain ⟨χ, hχ, hχF⟩ := hF' y φ ψ hφ
      simp only [hG, hχF]
      exact ⟨pluckerCoord_mul_eq hφ' fun i v hv => hχ.mem_iff.1 hv i,
        pluckerCoord_mul_eq hψ' fun i v hv => (hco y φ hφ).mem_iff.1 hv i⟩
  · let G (v : Fin 1 → Fin 2 → ℂ) : MvPolynomial
        ((Fin a → convergentSeries ⧸ L) ⊕ (Fin 2 → convergentSeries ⧸ L)) ℂ :=
      X (.inr ![Ideal.Quotient.mk _ 1,
        Ideal.Quotient.mk _ (v 0 0 • PlaneCurve.X 0 + v 0 1 • PlaneCurve.X 1)])
    -- the coordinates of a point are among those of its ideal
    have hG (W χ φ ψ) (hχ : W.1.1.IsCoframe χ) (hψ : (g W).1.2.IsCoframe ψ) (v w) :
        pluckerCoord χ v * pluckerCoord ψ w =
          pluckerCoord (jetForms hL (homogeneousCoord χ 0, homogeneousCoord χ 1)) w *
            eval (pairCoord φ ψ) (G v) := by
      rw [pluckerCoord_eq_homogeneousCoord, ← pluckerCoord_jetForms_linear hL (_, _), mul_comm,
        pluckerCoord_mul_eq hψ (fun i v hv => (hco W χ hχ).mem_iff.1 hv i), mul_comm, eval_X]
      rfl
    obtain ⟨W, rfl⟩ := hsurj y
    refine ⟨G, fun _ => 1, fun φ ψ hφ hψ => ⟨?_, fun i => i.elim0, by simp⟩,
      fun y φ ψ χ ψ' hφ hψ hχ hψ' => ⟨fun v v' => ?_, fun w w' => by simp [pluckerCoord]⟩⟩
    · obtain ⟨χ, hχ⟩ := exists_isCoframe W.1.1
      obtain ⟨v, hv⟩ := hχ.exists_pluckerCoord_ne_zero
      obtain ⟨w, hw⟩ := hψ.exists_pluckerCoord_ne_zero
      exact ⟨v, right_ne_zero_of_mul ((hG W χ φ ψ hχ hψ v w).symm.trans_ne (mul_ne_zero hv hw))⟩
    · obtain ⟨W, rfl⟩ := hsurj y
      rw [Equiv.ofBijective_symm_apply_apply] at hχ
      obtain ⟨w, hw⟩ := (hco W χ hχ).exists_pluckerCoord_ne_zero
      refine mul_left_cancel₀ hw ?_
      linear_combination pluckerCoord χ v' * hG W χ φ ψ hχ hψ v w -
        pluckerCoord χ v * hG W χ φ ψ hχ hψ v' w

variable {f : convergentSeries}

/-- **The nested punctual Hilbert scheme `C^{[1 ≤ 2]}` of a germ in `(x, y)^2` is a projective
line.** -/
theorem exists_isRegularMap_nestedHilbertImage_one_one
    [FiniteDimensional ℂ (Truncation f (1 + 1))]
    (hf : f ∈ origin ^ 2) (h : IsZariskiClosedPair (ComplexVariety.Points 2))
    (h' : IsZariskiClosedPair (nestedHilbertImage f 1 1 (1 + 1))) :
    ∃ e : ComplexVariety.Points 2 ≃ nestedHilbertImage f 1 1 (1 + 1),
      (ComplexVariety.ofPair h).IsRegularMap (.ofPair h')
        (fun W => (e W : OnePoint (nestedHilbertImage f 1 1 (1 + 1)))) ∧
      (ComplexVariety.ofPair h').IsRegularMap (.ofPair h)
        fun W => (e.symm W : OnePoint (ComplexVariety.Points 2)) := by
  have hL := truncationKernel_le_directionIdeal hf
  obtain ⟨M, P, hP, hs⟩ := exists_surjective_nestedHilbertImage_one_one hf hL
  obtain ⟨φ, hφ⟩ := exists_isCoframe M
  obtain ⟨e, -, he, he'⟩ := exists_equiv_of_directions hL hs (fun d => congrArg Prod.snd (hP d))
    (fun d e h => Subtype.ext ((hP d).trans
      ((congrArg (M, ·) ((directionPoint_eq_iff hL d e).2 h)).trans (hP e).symm)))
    (F := fun v => C (pluckerCoord φ v)) fun d => ⟨φ, by rwa [hP], fun v => (eval_C _).symm⟩
  exact ⟨e, (isRegularMap_ofPair_iff h).2 (isRegularOver_coe_iff.2 he),
    (isRegularMap_ofPair_iff h').2 (isRegularOver_coe_iff.2 he')⟩

end Supplements
