/-
A supporting open book comes from an abstract one.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.StatementNotions.ContactElement.AbstractBook

/-!
# Abstract open books of supporting open books

The closed page of a supporting open book is a compact oriented surface, and a full turn of the
pages is a diffeomorphism of it that fixes the boundary.  The turn of the pages presents the
manifold as that of this abstract open book.

## Main results

* `StatementNotions.AbstractOpenBook.exists_supports`
-/

open Set Function Topology
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace StatementNotions.AbstractOpenBook

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

section Page

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M}

/-- The angle at a turned point of the page of angle `π`. -/
theorem angle_turn (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph)
    {y : M} (hy : y ∉ ⋃ i, range (L i)) (hρ : ρ y = -1) (t : ℝ) :
    ρ (H (2 * Real.pi * t - Real.pi) y) = Circle.exp (2 * Real.pi * t) := by
  refine (hH.2.2.2 _ y hy).trans ?_
  have h1 : (Circle.exp Real.pi : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [hρ, Circle.exp_sub, Circle.coe_div, h1, div_neg, div_one, neg_mul_neg, mul_one]

/-- The turn of the pages keeps the binding. -/
theorem turn_mem_iff
    (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (t : ℝ) (y : M) : H t y ∈ ⋃ i, range (L i) ↔ y ∈ ⋃ i, range (L i) := by
  have h : ∀ t, ∀ y ∈ ⋃ i, range (L i), H t y = y := hH.2.2.1
  exact ⟨fun hy => (H t).injective (h t _ hy) ▸ hy, fun hy => (h t y hy).symm ▸ hy⟩

/-- A full turn of the pages is a diffeomorphism of the closed page. -/
theorem exists_monodromy (hHa : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hj : Injective j) (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | ρ q = -1})
    (hlift : ∀ {g : P → P}, ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (j ∘ g) → ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g) :
    ∃ h : P ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ P, ∀ x, j (h x) = H (2 * Real.pi) (j x) := by
  have hturn : ∀ t : ℝ, Circle.exp t = 1 → ∀ x, ∃ y, j y = H t (j x) := fun t ht x => by
    rw [← mem_range, hjr]
    by_cases hx : j x ∈ ⋃ i, range (L i)
    · exact Or.inl ((hH.2.2.1 t _ hx).symm ▸ hx)
    · refine Or.inr ((hH.2.2.2 t _ hx).trans ?_)
      rw [ht, Circle.coe_one, one_mul]
      exact (hjr.le (mem_range_self x)).resolve_left hx
  choose g hg using hturn (2 * Real.pi) Circle.exp_two_pi
  choose g' hg' using hturn (-(2 * Real.pi)) (by rw [Circle.exp_neg, Circle.exp_two_pi, inv_one])
  have h0 : ∀ x, H 0 x = x := hH.2.1
  refine ⟨⟨⟨g, g', fun x => hj ?_, fun x => hj ?_⟩, hlift ?_, hlift ?_⟩, hg⟩
  · rw [hg', hg, ← hHa, neg_add_cancel, h0]
  · rw [hg, hg', ← hHa, add_neg_cancel, h0]
  · exact ((H _).contMDiff.comp hjs).congr hg
  · exact ((H _).contMDiff.comp hjs).congr hg'

/-- The map of the turned pages, with the line for the time. -/
def turnMap (j : P → M) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (p : P × EuclideanSpace ℝ (Fin 1)) : M :=
  H (2 * Real.pi * p.2 0 - Real.pi) (j p.1)

/-- The map of the turned pages is smooth. -/
theorem contMDiff_turnMap (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) :
    ContMDiff ((𝓡∂ 2).prod (𝓡 1)) (𝓡 3) ∞ (turnMap j H) := by
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun v : EuclideanSpace ℝ (Fin 1) =>
      2 * Real.pi * v 0 - Real.pi := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  exact hHs.comp ((h1.comp contMDiff_snd).prodMk (hjs.comp contMDiff_fst))

variable [IsManifold (𝓡∂ 2) ∞ P]

/-- **The map of the turned pages is a local diffeomorphism** off the boundary of the page. -/
theorem bijective_mfderiv_turnMap
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hji : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x))
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior P, j x ∉ (⋃ i, range (L i)) ∧ ρ (j x) = -1)
    {p : P × EuclideanSpace ℝ (Fin 1)} (hp : p.1 ∈ (𝓡∂ 2).interior P) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡 1)) (𝓡 3) (turnMap j H) p) := by
  have hT := (contMDiff_turnMap hHs hjs).mdifferentiable (by simp) p
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ (turnMap j H p) :=
    (hsm _ ((turn_mem_iff hH _ _).not.2 (hρ _ hp).1)).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 2).prod (𝓡 1)) (𝓡 3) (turnMap j H) p
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun w hw => by
    -- the change of the angle
    let l : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
      (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).smulRight (2 * Real.pi * Complex.I)
    have hl : ∀ v, l v = ((2 * Real.pi * v 0 : ℝ) : ℂ) * Complex.I := fun v => by
      simp [l]
      ring
    have h1 : HasMFDerivAt ((𝓡∂ 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) (ρ ∘ turnMap j H) p
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (turnMap j H p)).comp D) := hd.hasMFDerivAt.comp p hT.hasMFDerivAt
    have h2 : HasMFDerivAt ((𝓡∂ 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ((fun v => Complex.exp (l v)) ∘ Prod.snd) p
        ((Complex.exp (l p.2) • l).comp (ContinuousLinearMap.snd ℝ _ _)) :=
      (l.hasFDerivAt.cexp).hasMFDerivAt.comp p (hasMFDerivAt_snd p)
    have h3 : ρ ∘ turnMap j H =ᶠ[𝓝 p] (fun v => Complex.exp (l v)) ∘ Prod.snd := by
      filter_upwards [(((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).preimage continuous_fst).mem_nhds
        hp] with y hy
      rw [comp_apply, turnMap, angle_turn hH (hρ _ hy).1 (hρ _ hy).2, comp_apply, hl,
        Circle.coe_exp]
    have h4 : 0 = Complex.exp (l p.2) * l w.2 := by
      have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3)) w
      refine Eq.trans ?_ h5
      exact ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (turnMap j H p)).map_zero.symm.trans
        (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (turnMap j H p)) hw.symm))
    have h5 : w.2 = 0 := by
      have h6 := (mul_eq_zero.1 h4.symm).resolve_left (Complex.exp_ne_zero _)
      rw [hl, mul_eq_zero, or_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at h6
      ext i
      rw [Subsingleton.elim i 0]
      simpa [Real.pi_ne_zero] using h6
    -- the change on the page
    have h6 : HasMFDerivAt (𝓡∂ 2) (𝓡 3) (turnMap j H ∘ fun x => (x, p.2)) p.1
        (D.comp ((ContinuousLinearMap.id ℝ _).prod 0)) :=
      hT.hasMFDerivAt.comp p.1 ((hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1))
    have h7 := (H (2 * Real.pi * p.2 0 - Real.pi)).contMDiff.mdifferentiable (by simp) (j p.1)
    have h8 : D (w.1, 0) = mfderiv (𝓡 3) (𝓡 3) (H (2 * Real.pi * p.2 0 - Real.pi)) (j p.1)
        (mfderiv (𝓡∂ 2) (𝓡 3) j p.1 w.1) := DFunLike.congr_fun (hasMFDerivAt_unique h6
      (h7.hasMFDerivAt.comp p.1 (hjs.mdifferentiable (by simp) p.1).hasMFDerivAt)) w.1
    rw [show (w.1, (0 : EuclideanSpace ℝ (Fin 1))) = w from Prod.ext rfl h5.symm, hw] at h8
    have h9 : Injective (mfderiv (𝓡 3) (𝓡 3) (H (2 * Real.pi * p.2 0 - Real.pi)) (j p.1)) :=
      ((H _).mfderivToContinuousLinearEquiv (by simp) (j p.1)).injective
    have h10 : mfderiv (𝓡∂ 2) (𝓡 3) j p.1 w.1 = 0 :=
      h9 (h8.symm.trans (ContinuousLinearMap.map_zero _).symm)
    exact Prod.ext (hji p.1 (h10.trans (ContinuousLinearMap.map_zero _).symm)) h5
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by
    simp)).1 hinj⟩

/-- The closed page has an orientation for which the map of the turned pages is positive. -/
theorem exists_orientation [IsManifold (𝓡 3) ∞ M] [ConnectedSpace P]
    (oP : Manifold.Orientation (𝓡∂ 2) P) (o : Manifold.Orientation (𝓡 3) M)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph)
    (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hji : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x))
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior P, j x ∉ (⋃ i, range (L i)) ∧ ρ (j x) = -1) :
    ∃ oP' : Manifold.Orientation (𝓡∂ 2) P, ∀ p, p.1 ∈ (𝓡∂ 2).interior P →
      (oP'.prod (Manifold.Orientation.euclidean 1)).PreservesAt o (turnMap j H) p := by
  have hU : IsPreconnected ((𝓡∂ 2).interior P ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    Manifold.isPreconnected_interior.prod isPreconnected_univ
  have hT := contMDiff_turnMap hHs hjs
  have hint : ((𝓡∂ 2).prod (𝓡 1)).interior (P × EuclideanSpace ℝ (Fin 1)) =
      (𝓡∂ 2).interior P ×ˢ univ := by
    rw [ModelWithCorners.interior_prod]
    exact congrArg _ ModelWithCorners.interior_eq_univ
  rcases (oP.prod (Manifold.Orientation.euclidean 1)).forall_preservesAt_or_forall_neg o (n := ∞)
    (by simp) hU fun p hp => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (hint.ge hp) (.of_forall hT) (bijective_mfderiv_turnMap hHs hH hjs hji hsm hρ hp.1) with h | h
  · exact ⟨oP, fun p hp => h p ⟨hp, mem_univ _⟩⟩
  · refine ⟨-oP, fun p hp => ?_⟩
    rw [Manifold.Orientation.neg_prod, Manifold.Orientation.preservesAt_neg_left_iff]
    exact h p ⟨hp, mem_univ _⟩

end Page

/-- **A supporting open book comes from an abstract one.**  The page of the abstract book is the
closed page of angle `π`, embedded in the manifold, and the turn of the pages presents the
manifold. -/
theorem exists_supports [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hL : Manifold3.IsSupportingOpenBook o α L ρ)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hHa : ∀ s t x, H (s + t) x = H s (H t x))
    (hH : HeegaardFloer.IsContactDiagram.IsPageTurn L ρ fun t => (H t).toHomeomorph) :
    ∃ (B : AbstractOpenBook) (j : B.Page → M), IsEmbedding j ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x)) ∧
      range j = (⋃ i, range (L i)) ∪ {q | ρ q = -1} ∧
      (𝓡∂ 2).boundary B.Page = j ⁻¹' ⋃ i, range (L i) ∧
      (∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → B.Page}
        {s : Set Z}, ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s) ∧
      B.Supports o α fun y => H (2 * Real.pi * y.2 - Real.pi) (j y.1) := by
  obtain ⟨hn, ⟨hsm, -, T, hT, hρT⟩, -⟩ := id hL
  obtain ⟨P, _, _, _, _, _, _, oP, j, hje, hjs, hji, hjr, hjb, -, hlift⟩ :=
    FarFloer.Contact.exists_pageSurface o hn hsm hρT
  have hρ : ∀ x ∈ (𝓡∂ 2).interior P, j x ∉ (⋃ i, range (L i)) ∧ ρ (j x) = -1 := fun x hx => by
    have h1 : j x ∉ ⋃ i, range (L i) := fun h => by
      rw [← ModelWithCorners.compl_boundary, hjb] at hx
      exact hx h
    exact ⟨h1, (hjr.le (mem_range_self x)).resolve_left h1⟩
  obtain ⟨h, hh⟩ := exists_monodromy hHa hH hje.injective hjs hjr
    fun hg => contMDiffOn_univ.1 (hlift (contMDiffOn_univ.2 hg))
  obtain ⟨oP', hoP⟩ := exists_orientation oP o hHs hH hjs hji (fun x hx => (hsm x hx).1) hρ
  have hhb : ∀ x ∈ (𝓡∂ 2).boundary P, h x = x := fun x hx => hje.injective (by
    rw [hh]
    exact hH.2.2.1 _ _ (hjb.le hx))
  -- the quotient map
  let q : P × I → M := fun y => H (2 * Real.pi * y.2 - Real.pi) (j y.1)
  have hqs : ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ q := by
    have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : I => 2 * Real.pi * (t : ℝ) - Real.pi :=
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t - Real.pi).contMDiff.comp
        contMDiff_subtypeVal_Icc
    exact hHs.comp ((h1.comp contMDiff_snd).prodMk (hjs.comp contMDiff_fst))
  have hL0 : ∀ t, ∀ y ∈ ⋃ i, range (L i), H t y = y := hH.2.2.1
  have hqL : ∀ x (t : I), q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary P := fun x t =>
    (turn_mem_iff hH _ _).trans (hjb ▸ Iff.rfl)
  have hqρ : ∀ x ∈ (𝓡∂ 2).interior P, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t) :=
    fun x hx t => angle_turn hH (hρ x hx).1 (hρ x hx).2 t
  have hsurj : Surjective q := fun y => by
    by_cases hy : y ∈ ⋃ i, range (L i)
    · obtain ⟨x, rfl⟩ := hjr.ge (Or.inl hy)
      exact ⟨(x, 0), hL0 _ _ hy⟩
    · obtain ⟨t, ht⟩ : ∃ t : I, ρ y = Circle.exp (2 * Real.pi * t) := by
        obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = ⟨ρ y, mem_sphere_zero_iff_norm.2 (hsm y hy).2.1⟩ :=
          ⟨_, Circle.exp_arg _⟩
        refine ⟨⟨Int.fract (a / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        have h1 : 2 * Real.pi * Int.fract (a / (2 * Real.pi)) =
            a - ⌊a / (2 * Real.pi)⌋ * (2 * Real.pi) := by
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), mul_comm (⌊_⌋ : ℝ)]
        rw [h1, Circle.periodic_exp.sub_int_mul_eq, ha]
      obtain ⟨x, hx⟩ := hjr.ge (Or.inr (show ρ (H (Real.pi - 2 * Real.pi * t) y) = -1 by
        refine (hH.2.2.2 _ y hy).trans ?_
        rw [ht, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel, Circle.coe_exp,
          Complex.exp_pi_mul_I]))
      refine ⟨(x, t), ?_⟩
      show H _ (j x) = y
      rw [hx, ← hHa, sub_add_sub_cancel, sub_self]
      exact hH.2.1 y
  have hq1 : ∀ x, q (x, 1) = q (h x, 0) := fun x => by
    show H (2 * Real.pi * (1 : ℝ) - Real.pi) (j x) = H (2 * Real.pi * (0 : ℝ) - Real.pi) (j (h x))
    rw [hh, ← hHa]
    congr 2
    ring
  have hinj : ∀ {x x'} {t : I}, q (x, t) = q (x', t) → x = x' := fun e =>
    hje.injective ((H _).injective e)
  let B : AbstractOpenBook := ⟨P, oP', h, hhb⟩
  have hfib : ∀ x x' (t t' : I), x ∈ (𝓡∂ 2).interior P → q (x, t) = q (x', t') →
      Relation.EqvGen B.Glues (x, t) (x', t') := by
    intro x x' t t' hx e
    have hx' : x' ∈ (𝓡∂ 2).interior P := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← hqL _ t'] at hx ⊢
      rwa [← e, hqL _ t, ← hqL _ t']
    have h1 := congrArg ρ e
    rw [hqρ x hx, hqρ x' hx'] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h1)
    have hm' : (t : ℝ) = t' + m := by
      have h2 : 2 * Real.pi * (t - (t' + m)) = 0 := by linarith
      linarith [(mul_eq_zero.1 h2).resolve_left (by positivity)]
    have h2 : -1 ≤ m ∧ m ≤ 1 := by
      have h3 : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 :=
        ⟨by linarith [t.2.1, t'.2.2], by linarith [t.2.2, t'.2.1]⟩
      exact_mod_cast h3
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    all_goals push_cast at hm'
    · have ht : (t : ℝ) = 0 := le_antisymm (by linarith [t'.2.2]) t.2.1
      obtain rfl : t' = 1 := Subtype.ext (show (t' : ℝ) = 1 by linarith)
      obtain rfl : t = 0 := Subtype.ext ht
      rw [hq1] at e
      exact hinj e ▸ (.symm _ _ (.rel _ _ (@Glues.monodromy B x')))
    · obtain rfl : t = t' := Subtype.ext (by linarith)
      exact hinj e ▸ .refl _
    · have ht : (t' : ℝ) = 0 := le_antisymm (by linarith [t.2.2]) t'.2.1
      obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
      obtain rfl : t' = 0 := Subtype.ext ht
      rw [hq1] at e
      exact hinj e ▸ .rel _ _ (@Glues.monodromy B x)
  refine ⟨B, j, hje, hjs, hji, hjr, hjb, hlift,
    (hqs.continuous.isClosedMap).isQuotientMap hqs.continuous hsurj, fun y y' => ⟨fun e => ?_,
    fun e => ?_⟩, hqs, fun x t => ?_, fun x hx t => ?_, n, L, ρ, hL, hqL, hqρ⟩
  · rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint y.1 with hy | hy
    · exact hfib y.1 y'.1 y.2 y'.2 hy e
    · have hy' := (hqL y'.1 y'.2).1 ((show q y = q y' from e) ▸ (hqL y.1 y.2).2 hy)
      have h1 : y.1 = y'.1 := hje.injective (((hL0 _ _ (hjb.le hy)).symm.trans e).trans
        (hL0 _ _ (hjb.le hy')))
      obtain ⟨x, t⟩ := y
      obtain ⟨x', t'⟩ := y'
      obtain rfl : x = x' := h1
      exact .rel _ _ (.boundary x hy t t')
  · induction e with
    | rel _ _ e =>
      cases e with
      | monodromy x => exact hq1 x
      | boundary x hx t t' => exact (hL0 _ _ (hjb.le hx)).trans (hL0 _ _ (hjb.le hx)).symm
    | refl => rfl
    | symm _ _ _ e => exact e.symm
    | trans _ _ _ _ _ e e' => exact e.trans e'
  · show Injective (mfderiv (𝓡∂ 2) (𝓡 3) (H (2 * Real.pi * t - Real.pi) ∘ j) x)
    rw [mfderiv_comp x ((H _).contMDiff.mdifferentiable (by simp) _)
      (hjs.mdifferentiable (by simp) x)]
    exact (((H _).mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hji x)
  · let e : I → EuclideanSpace ℝ (Fin 1) := fun s => EuclideanSpace.single 0 (s : ℝ)
    have he : MDifferentiable (𝓡∂ 1) (𝓡 1) e := by
      have h1 : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
        contDiff_euclidean.2 fun i => by
          rw [Subsingleton.elim i 0]
          simp only [PiLp.single_apply, if_pos]
          exact contDiff_id
      exact (h1.contMDiff.comp contMDiff_subtypeVal_Icc).mdifferentiable (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map id e) (g := turnMap j H)
      (hoP (x, e t) hx) ((Manifold.Orientation.preservesAt_id oP' x).prodMap
        (Manifold.Orientation.preserves_icc_euclidean 0 1 t) mdifferentiableAt_id (he t))
      ((contMDiff_turnMap hHs hjs).mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (he t))

end StatementNotions.AbstractOpenBook
