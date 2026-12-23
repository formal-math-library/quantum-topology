import Canon.Other.Proofs.Lemmas.Analysis.BirthJet

/-!
# Coincidences of critical values in generic families

In an affine family of families of functions whose jets at distinct points take all values, few
parameters give a degenerate critical point with the value of another critical point at the same
time, or three critical points with one value at the same time.

## Main results

* `Canon.BirthJet.dimH_setOf_exists_degenerate_pair_lt`
* `Canon.BirthJet.dimH_setOf_exists_triple_lt`
-/

noncomputable section

open Set Filter Function Module
open scoped ContDiff Topology

namespace Canon.BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {U₁ U₂ U₃ : Set (ℝ × E)} {B₁ B₂ B₃ : ℝ × E → ℝ} {Λ₁ Λ₂ Λ₃ : P →ₗ[ℝ] ℝ × E → ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The differential in space at a point is linear in the parameters. -/
private theorem spaceD_family {U : Set (ℝ × E)} (hU : IsOpen U) {B : ℝ × E → ℝ}
    (hB : ContDiffOn ℝ ∞ B U) {Λ : P →ₗ[ℝ] ℝ × E → ℝ} (hΛ : ∀ p, ContDiffOn ℝ ∞ (Λ p) U)
    {z : ℝ × E} (hz : z ∈ U) :
    (∀ p, spaceD (B + Λ p) z = spaceD B z + spaceD (Λ p) z) ∧
      (∀ p q, spaceD (Λ (p + q)) z = spaceD (Λ p) z + spaceD (Λ q) z) ∧
      ∀ (a : ℝ) p, spaceD (Λ (a • p)) z = a • spaceD (Λ p) z := by
  have hd := fun p => differentiableAt_of_mem hU (hΛ p) hz
  exact ⟨fun p => spaceD_add (differentiableAt_of_mem hU hB hz) (hd p),
    fun p q => by rw [map_add]; exact spaceD_add (hd p) (hd q),
    fun a p => by rw [map_smul]; exact spaceD_smul a (hd p)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The second derivative at a vector is linear in the parameters. -/
private theorem spaceD_dir_family {U : Set (ℝ × E)} (hU : IsOpen U) {B : ℝ × E → ℝ}
    (hB : ContDiffOn ℝ ∞ B U) {Λ : P →ₗ[ℝ] ℝ × E → ℝ} (hΛ : ∀ p, ContDiffOn ℝ ∞ (Λ p) U)
    {z : ℝ × E} (hz : z ∈ U) (v : E) :
    (∀ p, spaceD (dir v (B + Λ p)) z = spaceD (dir v B) z + spaceD (dir v (Λ p)) z) ∧
      (∀ p q, spaceD (dir v (Λ (p + q))) z =
        spaceD (dir v (Λ p)) z + spaceD (dir v (Λ q)) z) ∧
      ∀ (a : ℝ) p, spaceD (dir v (Λ (a • p))) z = a • spaceD (dir v (Λ p)) z := by
  have h : ∀ {F H : ℝ × E → ℝ}, ContDiffOn ℝ ∞ F U → ContDiffOn ℝ ∞ H U → ∀ a : ℝ,
      spaceD (dir v (F + a • H)) z = spaceD (dir v F) z + a • spaceD (dir v H) z :=
    fun hF hH a => congrArg (fun w : Target E => w.2.1) (badEquations_linear true hU hF hH hz v a)
  have h0 : spaceD (dir v (Λ 0)) z = 0 := by
    have := h (hΛ 0) (hΛ 0) 1
    simpa using this
  refine ⟨fun p => by simpa using h hB (hΛ p) 1,
    fun p q => by simpa using h (hΛ p) (hΛ q) 1, fun a p => ?_⟩
  have := h (hΛ 0) (hΛ p) a
  rw [h0, zero_add, map_zero, zero_add] at this
  rw [map_smul]
  exact this

omit [FiniteDimensional ℝ E] in
/-- A kernel vector of the second derivative may be scaled. -/
private theorem spaceD_dir_smul {U : Set (ℝ × E)} (hU : IsOpen U) {G : ℝ × E → ℝ}
    (hG : ContDiffOn ℝ ∞ G U) {z : ℝ × E} (hz : z ∈ U) (a : ℝ) (v : E) :
    spaceD (dir (a • v) G) z = a • spaceD (dir v G) z := by
  rw [show dir (a • v) G = a • dir v G from funext fun y => by simp [dir],
    spaceD_smul a (differentiableAt_of_mem hU (contDiffOn_dir hU hG v) hz)]

/-- The dimension of the space of linear forms. -/
private theorem finrank_dual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap]
  simp

variable (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
  (hB₁ : ContDiffOn ℝ ∞ B₁ U₁) (hB₂ : ContDiffOn ℝ ∞ B₂ U₂)
  (hΛ₁ : ∀ p, ContDiffOn ℝ ∞ (Λ₁ p) U₁) (hΛ₂ : ∀ p, ContDiffOn ℝ ∞ (Λ₂ p) U₂)
include hU₁ hU₂ hB₁ hB₂ hΛ₁ hΛ₂

/-- A degenerate critical point with the value of another critical point at the same time happens
for few parameters, if the jets at the two points take all values. -/
theorem dimH_setOf_exists_degenerate_pair_lt {O : Set (ℝ × E × E)} (hO : IsOpen O)
    (hO₁ : ∀ x ∈ O, (x.1, x.2.1) ∈ U₁) (hO₂ : ∀ x ∈ O, (x.1, x.2.2) ∈ U₂)
    (hspan : ∀ x ∈ O, ∀ v : E, v ≠ 0 → ∀ (ξ η ζ : E →L[ℝ] ℝ) (a : ℝ), ∃ p : P,
      spaceD (Λ₁ p) (x.1, x.2.1) = ξ ∧ spaceD (dir v (Λ₁ p)) (x.1, x.2.1) = η ∧
        spaceD (Λ₂ p) (x.1, x.2.2) = ζ ∧ Λ₂ p (x.1, x.2.2) - Λ₁ p (x.1, x.2.1) = a)
    (hP : 0 < finrank ℝ P) :
    dimH {p : P | ∃ x ∈ O, ∃ v, IsDegenerateJet (B₁ + Λ₁ p) (x.1, x.2.1) v ∧
      spaceD (B₂ + Λ₂ p) (x.1, x.2.2) = 0 ∧
      (B₁ + Λ₁ p) (x.1, x.2.1) = (B₂ + Λ₂ p) (x.1, x.2.2)} < finrank ℝ P := by
  classical
  let e := Module.finBasis ℝ E
  let T : Fin (finrank ℝ E) → (E →L[ℝ] ℝ) := fun j => (e.coord j).toContinuousLinearMap
  let S : Fin (finrank ℝ E) → Set P := fun j =>
    {p | ∃ x : (ℝ × E × E) × LinearMap.ker (T j : E →ₗ[ℝ] ℝ), x.1 ∈ O ∧
      spaceD (B₁ + Λ₁ p) (x.1.1, x.1.2.1) = 0 ∧
      spaceD (dir (e j + (x.2 : E)) (B₁ + Λ₁ p)) (x.1.1, x.1.2.1) = 0 ∧
      spaceD (B₂ + Λ₂ p) (x.1.1, x.1.2.2) = 0 ∧
      (B₂ + Λ₂ p) (x.1.1, x.1.2.2) - (B₁ + Λ₁ p) (x.1.1, x.1.2.1) = 0}
  refine lt_of_le_of_lt (dimH_mono (t := ⋃ j, S j) ?_) ?_
  · rintro p ⟨x, hx, v, ⟨hv, h1, h2⟩, h3, h4⟩
    obtain ⟨j, hj⟩ : ∃ j, T j v ≠ 0 := by
      by_contra! h
      exact hv (e.forall_coord_eq_zero_iff.1 fun j => by simpa [T] using h j)
    refine mem_iUnion.2 ⟨j, (x, ⟨(T j v)⁻¹ • v - e j, by simp [T, show e.repr v j ≠ 0 from hj]⟩),
      hx, h1, ?_, h3, by rw [h4, sub_self]⟩
    show spaceD (dir (e j + ((T j v)⁻¹ • v - e j)) (B₁ + Λ₁ p)) (x.1, x.2.1) = 0
    rw [add_sub_cancel, spaceD_dir_smul (G := B₁ + Λ₁ p) hU₁ (hB₁.add (hΛ₁ p)) (hO₁ x hx), h2,
      smul_zero]
  rw [dimH_iUnion]
  have key : ∀ j, dimH (S j) < finrank ℝ P := by
    intro j
    set K := LinearMap.ker (T j : E →ₗ[ℝ] ℝ)
    let eqs : (ℝ × E → ℝ) → (ℝ × E → ℝ) → (ℝ × E × E) × K →
        (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ := fun F H x =>
      (spaceD F (x.1.1, x.1.2.1), spaceD (dir (e j + (x.2 : E)) F) (x.1.1, x.1.2.1),
        spaceD H (x.1.1, x.1.2.2), H (x.1.1, x.1.2.2) - F (x.1.1, x.1.2.1))
    have hadd : ∀ x : (ℝ × E × E) × K, x.1 ∈ O → ∀ p,
        eqs (B₁ + Λ₁ p) (B₂ + Λ₂ p) x = eqs B₁ B₂ x + eqs (Λ₁ p) (Λ₂ p) x := by
      intro x hx p
      simp only [eqs, Prod.mk_add_mk, Prod.mk.injEq, Pi.add_apply]
      exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).1 p,
        (spaceD_dir_family hU₁ hB₁ hΛ₁ (hO₁ _ hx) _).1 p,
        (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).1 p, by ring⟩
    let A : (ℝ × E × E) × K → P →ₗ[ℝ]
        (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ := fun x =>
      if hx : x.1 ∈ O then
        { toFun := fun p => eqs (Λ₁ p) (Λ₂ p) x
          map_add' := fun p q => by
            simp only [eqs, Prod.mk_add_mk, Prod.mk.injEq]
            exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).2.1 p q,
              (spaceD_dir_family hU₁ hB₁ hΛ₁ (hO₁ _ hx) _).2.1 p q,
              (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).2.1 p q,
              by simp only [map_add, Pi.add_apply]; ring⟩
          map_smul' := fun a p => by
            simp only [eqs, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
            exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).2.2 a p,
              (spaceD_dir_family hU₁ hB₁ hΛ₁ (hO₁ _ hx) _).2.2 a p,
              (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).2.2 a p,
              by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring⟩ }
      else 0
    have hW : IsOpen (O ×ˢ (univ : Set K)) := hO.prod isOpen_univ
    have hsmooth : ∀ {F H : ℝ × E → ℝ}, ContDiffOn ℝ ∞ F U₁ → ContDiffOn ℝ ∞ H U₂ →
        ContDiffOn ℝ 1 (eqs F H) (O ×ˢ univ) := by
      intro F H hF hH
      let q₁ : (ℝ × E × E) × K →L[ℝ] (ℝ × E) :=
        ((ContinuousLinearMap.fst ℝ ℝ (E × E)).comp (.fst ℝ _ _)).prod
          ((ContinuousLinearMap.fst ℝ E E).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (.fst ℝ _ _)))
      let q₂ : (ℝ × E × E) × K →L[ℝ] (ℝ × E) :=
        ((ContinuousLinearMap.fst ℝ ℝ (E × E)).comp (.fst ℝ _ _)).prod
          ((ContinuousLinearMap.snd ℝ E E).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (.fst ℝ _ _)))
      have m₁ : MapsTo q₁ (O ×ˢ univ) U₁ := fun x hx => hO₁ _ hx.1
      have m₂ : MapsTo q₂ (O ×ˢ univ) U₂ := fun x hx => hO₂ _ hx.1
      have h₁ : ContDiffOn ℝ ∞ (eqs F H) (O ×ˢ univ) :=
        ((contDiffOn_spaceD hU₁ hF).comp q₁.contDiff.contDiffOn m₁).prodMk
          (((contDiffOn_badEquations true hU₁ hF (e j) K.subtypeL).snd.fst.comp
              (q₁.contDiff.prodMk contDiff_snd).contDiffOn fun x hx => ⟨m₁ hx, trivial⟩).prodMk
            (((contDiffOn_spaceD hU₂ hH).comp q₂.contDiff.contDiffOn m₂).prodMk
              ((hH.comp q₂.contDiff.contDiffOn m₂).sub (hF.comp q₁.contDiff.contDiffOn m₁))))
      exact h₁.of_le (by simp)
    refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hW
      (A := fun x => (A x).toContinuousLinearMap) (contDiffOn_clm_apply.2 fun p =>
        (hsmooth (hΛ₁ p) (hΛ₂ p)).congr fun x hx => by simp [A, hx.1])
      (hsmooth hB₁ hB₂) (fun x hx w => ?_) ?_ hP)
    · rintro p ⟨x, hx, h1, h2, h3, h4⟩
      refine ⟨x, ⟨hx, trivial⟩, ?_⟩
      have := hadd x hx p
      simp only [eqs, h1, h2, h3, h4] at this
      rw [add_comm]
      simpa [A, hx, eqs, Prod.mk_zero_zero] using this.symm
    · have hv : e j + (x.2 : E) ≠ 0 := fun h => by
        have hx2 : (e.repr (x.2 : E)) j = 0 := x.2.2
        have := congrArg (fun u => e.repr u j) h
        simp [hx2] at this
      obtain ⟨p, h1, h2, h3, h4⟩ := hspan x.1 hx.1 _ hv w.1 w.2.1 w.2.2.1 w.2.2.2
      exact ⟨p, by simp [A, hx.1, eqs, h1, h2, h3, h4]⟩
    · have hne : (T j : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => by
        simpa [T] using LinearMap.congr_fun h (e j)
      have := (T j : E →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self] at this
      simp only [finrank_prod, finrank_self, finrank_dual]
      change (1 + (finrank ℝ E + finrank ℝ E)) + finrank ℝ K < _
      simp only [K]
      omega
  rcases isEmpty_or_nonempty (Fin (finrank ℝ E)) with he | hne
  · simp only [iSup_of_empty]
    exact bot_lt_iff_ne_bot.2 (by simpa using hP.ne')
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (S i))
    rw [← hi]
    exact key i

/-- Three critical points with one value at the same time happen for few parameters, if the
one-jets at the three points take all values. -/
theorem dimH_setOf_exists_triple_lt (hU₃ : IsOpen U₃) (hB₃ : ContDiffOn ℝ ∞ B₃ U₃)
    (hΛ₃ : ∀ p, ContDiffOn ℝ ∞ (Λ₃ p) U₃) {O : Set (ℝ × E × E × E)} (hO : IsOpen O)
    (hO₁ : ∀ x ∈ O, (x.1, x.2.1) ∈ U₁) (hO₂ : ∀ x ∈ O, (x.1, x.2.2.1) ∈ U₂)
    (hO₃ : ∀ x ∈ O, (x.1, x.2.2.2) ∈ U₃)
    (hspan : ∀ x ∈ O, ∀ (ξ η ζ : E →L[ℝ] ℝ) (a c : ℝ), ∃ p : P,
      spaceD (Λ₁ p) (x.1, x.2.1) = ξ ∧ spaceD (Λ₂ p) (x.1, x.2.2.1) = η ∧
        spaceD (Λ₃ p) (x.1, x.2.2.2) = ζ ∧ Λ₂ p (x.1, x.2.2.1) - Λ₁ p (x.1, x.2.1) = a ∧
        Λ₃ p (x.1, x.2.2.2) - Λ₂ p (x.1, x.2.2.1) = c)
    (hP : 0 < finrank ℝ P) :
    dimH {p : P | ∃ x ∈ O, spaceD (B₁ + Λ₁ p) (x.1, x.2.1) = 0 ∧
      spaceD (B₂ + Λ₂ p) (x.1, x.2.2.1) = 0 ∧ spaceD (B₃ + Λ₃ p) (x.1, x.2.2.2) = 0 ∧
      (B₁ + Λ₁ p) (x.1, x.2.1) = (B₂ + Λ₂ p) (x.1, x.2.2.1) ∧
      (B₂ + Λ₂ p) (x.1, x.2.2.1) = (B₃ + Λ₃ p) (x.1, x.2.2.2)} < finrank ℝ P := by
  classical
  let eqs : (ℝ × E → ℝ) → (ℝ × E → ℝ) → (ℝ × E → ℝ) → ℝ × E × E × E →
      (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ × ℝ := fun F H I x =>
    (spaceD F (x.1, x.2.1), spaceD H (x.1, x.2.2.1), spaceD I (x.1, x.2.2.2),
      H (x.1, x.2.2.1) - F (x.1, x.2.1), I (x.1, x.2.2.2) - H (x.1, x.2.2.1))
  have hadd : ∀ x ∈ O, ∀ p, eqs (B₁ + Λ₁ p) (B₂ + Λ₂ p) (B₃ + Λ₃ p) x =
      eqs B₁ B₂ B₃ x + eqs (Λ₁ p) (Λ₂ p) (Λ₃ p) x := by
    intro x hx p
    simp only [eqs, Prod.mk_add_mk, Prod.mk.injEq, Pi.add_apply]
    exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).1 p, (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).1 p,
      (spaceD_family hU₃ hB₃ hΛ₃ (hO₃ _ hx)).1 p, by ring, by ring⟩
  let A : ℝ × E × E × E → P →ₗ[ℝ]
      (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ × ℝ := fun x =>
    if hx : x ∈ O then
      { toFun := fun p => eqs (Λ₁ p) (Λ₂ p) (Λ₃ p) x
        map_add' := fun p q => by
          simp only [eqs, Prod.mk_add_mk, Prod.mk.injEq]
          exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).2.1 p q,
            (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).2.1 p q,
            (spaceD_family hU₃ hB₃ hΛ₃ (hO₃ _ hx)).2.1 p q,
            by simp only [map_add, Pi.add_apply]; ring,
            by simp only [map_add, Pi.add_apply]; ring⟩
        map_smul' := fun a p => by
          simp only [eqs, RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq]
          exact ⟨(spaceD_family hU₁ hB₁ hΛ₁ (hO₁ _ hx)).2.2 a p,
            (spaceD_family hU₂ hB₂ hΛ₂ (hO₂ _ hx)).2.2 a p,
            (spaceD_family hU₃ hB₃ hΛ₃ (hO₃ _ hx)).2.2 a p,
            by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring,
            by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring⟩ }
    else 0
  have hsmooth : ∀ {F H I : ℝ × E → ℝ}, ContDiffOn ℝ ∞ F U₁ → ContDiffOn ℝ ∞ H U₂ →
      ContDiffOn ℝ ∞ I U₃ → ContDiffOn ℝ 1 (eqs F H I) O := by
    intro F H I hF hH hI
    let q₁ : ℝ × E × E × E →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.fst ℝ E _).comp (.snd ℝ _ _))
    let q₂ : ℝ × E × E × E →L[ℝ] (ℝ × E) := (ContinuousLinearMap.fst ℝ ℝ _).prod
      (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ E _)).comp (.snd ℝ _ _))
    let q₃ : ℝ × E × E × E →L[ℝ] (ℝ × E) := (ContinuousLinearMap.fst ℝ ℝ _).prod
      (((ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ E _)).comp (.snd ℝ _ _))
    have c₁ := hF.comp q₁.contDiff.contDiffOn fun x hx => hO₁ x hx
    have c₂ := hH.comp q₂.contDiff.contDiffOn fun x hx => hO₂ x hx
    have c₃ := hI.comp q₃.contDiff.contDiffOn fun x hx => hO₃ x hx
    have h : ContDiffOn ℝ ∞ (eqs F H I) O :=
      ((contDiffOn_spaceD hU₁ hF).comp q₁.contDiff.contDiffOn fun x hx => hO₁ x hx).prodMk
        (((contDiffOn_spaceD hU₂ hH).comp q₂.contDiff.contDiffOn fun x hx => hO₂ x hx).prodMk
          (((contDiffOn_spaceD hU₃ hI).comp q₃.contDiff.contDiffOn fun x hx => hO₃ x hx).prodMk
            ((c₂.sub c₁).prodMk (c₃.sub c₂))))
    exact h.of_le (by simp)
  refine lt_of_le_of_lt (dimH_mono ?_) (dimH_setOf_exists_affine_eq_zero_lt hO
    (A := fun x => (A x).toContinuousLinearMap) (contDiffOn_clm_apply.2 fun p =>
      (hsmooth (hΛ₁ p) (hΛ₂ p) (hΛ₃ p)).congr fun x hx => by simp [A, hx])
    (hsmooth hB₁ hB₂ hB₃) (fun x hx w => ?_) ?_ hP)
  · rintro p ⟨x, hx, h1, h2, h3, h4, h5⟩
    refine ⟨x, hx, ?_⟩
    have := hadd x hx p
    simp only [eqs, h1, h2, h3, h4, h5, sub_self] at this
    rw [add_comm]
    simpa [A, hx, eqs, Prod.mk_zero_zero] using this.symm
  · obtain ⟨p, h1, h2, h3, h4, h5⟩ := hspan x hx w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    exact ⟨p, by simp [A, hx, eqs, h1, h2, h3, h4, h5]⟩
  · simp only [finrank_prod, finrank_self, finrank_dual]
    omega

end Canon.BirthJet

end
