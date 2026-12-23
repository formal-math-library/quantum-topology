/-
Rigid frames of crossing families that move with diffeomorphisms of the surface.
-/
import Canon.Lemmas.FloerApplications.Signs.MovingFrames
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CrossingFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TriangleFields

/-!
# Moving crossing families

Diffeomorphisms that move with a parameter carry crossing families of circles to others.  The ratios
of the velocities at the common points move continuously.  So a rigid frame of one of the tori is
carried, up to positive factors, to rigid frames of the image tori, and the factors move
continuously.

## Main definitions

* `RefinedNotions.AreMovingFamilies`: crossing families that move with diffeomorphisms.

## Main results

* `RefinedNotions.AreMovingFamilies.exists_rigidFrames`: the rigid frames of the image tori.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
open HeegaardFloer.Conjugation HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.SymFamily FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open FarFloer.Signs RefinedNotions.SignedNaturality

noncomputable section

namespace RefinedNotions

variable {d : ℕ}

/-- **Functions of a parameter on a torus** that have given values near finitely many points. -/
theorem exists_function_of_values {P : Set (Fin d → Circle)} (hP : P.Finite)
    (f : (Fin d → Circle) → ℝ → Fin d → ℝ) (hf : ∀ σ ∈ P, Continuous (f σ)) :
    ∃ l : ℝ → (Fin d → Circle) → Fin d → ℝ,
      (∀ s k, ContDiff ℝ ∞ fun φ : Fin d → ℝ => l s (fun j => Circle.exp (φ j)) k) ∧
      Continuous (fun p : ℝ × (Fin d → Circle) => l p.1 p.2) ∧
      (∀ σ ∈ P, ∀ᶠ τ in 𝓝 σ, ∀ s, l s τ = f σ s) ∧
      ∀ s, (∀ σ ∈ P, f σ s = 0) → l s = 0 := by
  classical
  choose β hβ h1 h0 using fun σ : Fin d → Circle =>
    exists_torusBump (hP.subset sdiff_subset) (x := σ) (fun h : σ ∈ P \ {σ} => h.2 rfl)
  have hβc σ : Continuous (β σ) :=
    (IsOpenQuotientMap.piMap fun _ : Fin d => ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap.continuous_iff.2
      (hβ σ).continuous
  refine ⟨fun s τ => ∑ σ ∈ hP.toFinset, β σ τ • f σ s, fun s k => ?_, ?_, fun σ hσ => ?_,
    fun s hs => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun σ _ => (hβ σ).mul contDiff_const
  · exact continuous_finsetSum _ fun σ hσ => ((hβc σ).comp continuous_snd).smul
      ((hf σ (hP.mem_toFinset.1 hσ)).comp continuous_fst)
  · filter_upwards [h1 σ, (Filter.eventually_all_finset hP.toFinset).2 fun σ' hσ' =>
      show ∀ᶠ τ in 𝓝 σ, σ' ≠ σ → β σ' τ = 0 by
        by_cases h : σ' = σ
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · exact (h0 σ' σ ⟨hσ, Ne.symm h⟩).mono fun _ e _ => e] with τ e1 e0 s
    rw [Finset.sum_eq_single σ (fun σ' hσ' hne => by rw [e0 σ' hσ' hne, zero_smul])
      fun h => absurd (hP.mem_toFinset.2 hσ) h, e1, one_smul]
  · funext τ
    exact Finset.sum_eq_zero fun σ hσ => by rw [hs σ (hP.mem_toFinset.1 hσ), smul_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

section Image

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} {a b : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The torus of the images of the circles. -/
theorem image_torus_comp : symmetricHomeomorph h '' torus (range ∘ a) =
    torus (range ∘ fun k => h ∘ a k) := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
    exact ⟨_, fun k => ⟨σ k, rfl⟩, (symmetricMap_mk h _).symm⟩
  · obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
    exact ⟨_, ⟨_, fun k => ⟨σ k, rfl⟩, rfl⟩, symmetricMap_mk h _⟩

/-- The circles of the images cross in the same pairs. -/
theorem crossingPerm_image (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (ha' : IsCurveFamily fun k => h ∘ a k) (hb' : IsCurveFamily fun k => h ∘ b k)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    crossingPerm (fun k => h ∘ a k) (fun k => h ∘ b k) (symmetricHomeomorph h x) =
      crossingPerm a b x := by
  simp only [crossingPerm, torusParam_image ha ha' hx.1, torusParam_image hb hb' hx.2]
  exact congrArg _ (funext fun π => propext (forall_congr' fun j => h.injective.eq_iff))

end Image

variable {n : ℕ} {T : ℝ → Type*} [∀ t, TopologicalSpace (T t)] [∀ t, ChartedSpace ℂ (T t)]
  [∀ t, RiemannSurface (T t)] [∀ t, Nonempty (T t)]

/-- The diffeomorphisms `h t` of a surface carry the crossing families `C` to crossing families
`C' t`, on the tori the diffeomorphisms `Φ t` of the symmetric products are those of `h t`, and the
complex structures that they pull back move smoothly through that of the surface at `t₀`. -/
structure AreMovingFamilies (h : ∀ t, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T t)
    (Φ : ∀ t, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T t) d)
    (C : Fin n → Fin d → Circle → S) (C' : ∀ t, Fin n → Fin d → Circle → T t) (t₀ : ℝ) : Prop where
  areCrossing : AreCrossing C
  areCrossing' : ∀ t, AreCrossing (C' t)
  curve_eq : ∀ t i k, C' t i k = h t ∘ C i k
  map_eq : ∀ t i, ∀ x ∈ torus (range ∘ C i), Φ t x = symmetricHomeomorph (h t) x
  pullback_eq : pullbackPath (Φ t₀) (complexPath _ _) = complexPath _ _
  contDiffOn : ∀ z, ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) =>
      coefficients (pullbackPath (Φ b.1) (complexPath _ _)) z b.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target))

namespace AreMovingFamilies

variable {h : ∀ t, S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T t}
  {Φ : ∀ t, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T t) d}
  {C : Fin n → Fin d → Circle → S} {C' : ∀ t, Fin n → Fin d → Circle → T t} {t₀ : ℝ}
  (H : AreMovingFamilies h Φ C C' t₀) {i j : Fin n}
include H

/-- The tori move with the diffeomorphisms. -/
theorem image_torus (t : ℝ) (i : Fin n) : Φ t '' torus (range ∘ C i) = torus (range ∘ C' t i) := by
  rw [show C' t i = fun k => h t ∘ C i k from funext (H.curve_eq t i), ← image_torus_comp]
  exact image_congr (H.map_eq t i)

/-- The points of the moved tori have the old parameters. -/
theorem torusParam_eq (t : ℝ) {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ C i)) :
    torusParam (C' t i) (Φ t x) = torusParam (C i) x := by
  have e : C' t i = fun k => h t ∘ C i k := funext (H.curve_eq t i)
  rw [H.map_eq t i x hx, e]
  exact torusParam_image (H.areCrossing.isSmoothFamily i).1
    (e ▸ ((H.areCrossing' t).isSmoothFamily i).1) hx

/-- The circles cross in the same pairs. -/
theorem crossingPerm_eq (t : ℝ) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j)) :
    crossingPerm (C' t i) (C' t j) (Φ t x) = crossingPerm (C i) (C j) x := by
  have e i : C' t i = fun k => h t ∘ C i k := funext (H.curve_eq t i)
  have hf i := ((H.areCrossing' t).isSmoothFamily i).1
  simp only [e] at hf
  rw [H.map_eq t i x hx.1, e, e]
  exact crossingPerm_image (H.areCrossing.isSmoothFamily i).1 (H.areCrossing.isSmoothFamily j).1
    (hf i) (hf j) hx

/-- The complex structures at a point move continuously. -/
theorem continuous_pullbackPath (x : SymmetricProductSpace S d) : Continuous fun t =>
    (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from pullbackPath (Φ t) (complexPath _ _) 0 x) := by
  simp only [← coefficients_self (pullbackPath (Φ _) (complexPath _ _)) 0 x]
  exact (H.contDiffOn x).continuousOn.comp_continuous (f := fun t : ℝ =>
    (t, ((0 : ℝ), extChartAt 𝓘(ℝ, Fin d → ℂ) x x))) (by fun_prop)
    fun t => ⟨mem_univ _, left_mem_Icc.2 zero_le_one, mem_extChartAt_target x⟩

/-- **The ratios of the velocities** at the common points move continuously. -/
theorem continuous_crossingRatio (hij : i < j) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j)) (k : Fin d) :
    (Continuous fun t => crossingRatio (C' t i) (C' t j) (Φ t x) k) ∧
      crossingRatio (C' t₀ i) (C' t₀ j) (Φ t₀ x) k = crossingRatio (C i) (C j) x k := by
  have hf i := (H.areCrossing.isSmoothFamily i).1
  have e t i : C' t i = fun k => h t ∘ C i k := funext (H.curve_eq t i)
  have hf' t i : IsCurveFamily fun k => h t ∘ C i k :=
    e t i ▸ ((H.areCrossing' t).isSmoothFamily i).1
  set π := crossingPerm (C i) (C j) x
  have hr t : crossingRatio (C' t i) (C' t j) (Φ t x) k =
      velocity (h t ∘ C i (π (π.symm k))) (torusParam (C i) x (π (π.symm k))) /
        velocity (h t ∘ C j (π.symm k)) (torusParam (C j) x (π.symm k)) := by
    rw [crossingRatio, H.crossingPerm_eq t hx, H.torusParam_eq t hx.1, H.torusParam_eq t hx.2, e, e,
      Equiv.apply_symm_apply]
  have hr₀ : crossingRatio (C i) (C j) x k =
      velocity (C i (π (π.symm k))) (torusParam (C i) x (π (π.symm k))) /
        velocity (C j (π.symm k)) (torusParam (C j) x (π.symm k)) := by
    rw [crossingRatio, Equiv.apply_symm_apply]
  simp only [hr, hr₀]
  refine continuous_velocityRatio (hf i) (hf j) (fun t => hf' t i) (fun t => hf' t j)
    (fun t x hx => hx.elim (H.map_eq t i x) (H.map_eq t j x)) H.pullback_eq hx
    (H.continuous_pullbackPath x) (funext fun k => crossingPerm_spec (hf i) (hf j) hx k) ?_
  rw [← hr₀]
  exact im_crossingRatio_ne_zero (hf i) (hf j) (H.areCrossing.crosses i j hij) hx k

/-- The common points of two moved tori are the moved common points. -/
theorem exists_eq_of_mem_inter (t : ℝ) {y : SymmetricProductSpace (T t) d}
    (hy : y ∈ torus (range ∘ C' t i) ∩ torus (range ∘ C' t j)) :
    ∃ x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j), Φ t x = y := by
  rw [← H.image_torus, ← H.image_torus] at hy
  obtain ⟨⟨x, hx, rfl⟩, x', hx', e⟩ := hy
  exact ⟨x, ⟨hx, (Φ t).injective e ▸ hx'⟩, rfl⟩

/-- **Rigid frames that move**: a rigid frame of one of the tori is carried to rigid frames of the
image tori up to positive factors that move continuously. -/
theorem exists_rigidFrames (R : RigidFrame (C i) (C '' {j | j < i}) (C '' {j | i < j})) :
    ∃ (R' : ∀ t, RigidFrame (C' t i) (C' t '' {j | j < i}) (C' t '' {j | i < j}))
      (l : ℝ → (Fin d → Circle) → Fin d → ℝ),
      Continuous (fun p : ℝ × (Fin d → Circle) => l p.1 p.2) ∧ l t₀ = 0 ∧
      ∀ t σ, (R' t).path 1 σ = R.path 1 σ * Matrix.diagonal fun k => Real.exp (-l t σ k) := by
  classical
  have hf i := (H.areCrossing.isSmoothFamily i).1
  have hcr {j l : Fin n} (hjl : j < l) := H.areCrossing.crosses j l hjl
  set P : Set (Fin d → Circle) :=
    torusParam (C i) '' ⋃ j ∈ ({i}ᶜ : Set (Fin n)), torus (range ∘ C j) ∩ torus (range ∘ C i)
  have hP : P.Finite := by
    refine Finite.image _ ((toFinite _).biUnion fun j hj => ?_)
    rcases lt_or_gt_of_ne (show j ≠ i from hj) with h | h
    · exact finite_generators (hf j) (hf i) (hcr h)
    · rw [inter_comm]
      exact finite_generators (hf i) (hf j) (hcr h)
  have hmem {j : Fin n} (hj : j ≠ i) {x : SymmetricProductSpace S d}
      (hx : x ∈ torus (range ∘ C j) ∩ torus (range ∘ C i)) : torusParam (C i) x ∈ P :=
    mem_image_of_mem _ (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from hj) hx)
  -- the logarithms at the common points with the tori above
  let L (t : ℝ) (j : Fin n) (x : SymmetricProductSpace S d) (k : Fin d) : ℝ :=
    Real.log ‖crossingRatio (C' t i) (C' t j) (Φ t x) k‖ -
      Real.log ‖crossingRatio (C i) (C j) x k‖
  have hLc {j : Fin n} (hij : i < j) {x : SymmetricProductSpace S d}
      (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j)) : Continuous fun t => L t j x := by
    refine continuous_pi fun k => Continuous.sub (Continuous.log
      (H.continuous_crossingRatio hij hx k).1.norm fun t => norm_ne_zero_iff.2 fun h0 => ?_)
      continuous_const
    refine im_crossingRatio_ne_zero ((H.areCrossing' t).isSmoothFamily i).1
      ((H.areCrossing' t).isSmoothFamily j).1 ((H.areCrossing' t).crosses i j hij)
      (x := Φ t x) ⟨?_, ?_⟩ k (by rw [h0, Complex.zero_im])
    · exact H.image_torus t i ▸ mem_image_of_mem _ hx.1
    · exact H.image_torus t j ▸ mem_image_of_mem _ hx.2
  let pt (σ : Fin d → Circle) : SymmetricProductSpace S d :=
    SymmetricProductSpace.mk fun k => C i k (σ k)
  have hpt {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ C i)) :
      pt (torusParam (C i) x) = x := by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
    simp only [pt, torusParam_apply (hf i)]
  have hpti σ : pt σ ∈ torus (range ∘ C i) := ⟨_, fun k => ⟨σ k, rfl⟩, rfl⟩
  let f (σ : Fin d → Circle) (t : ℝ) : Fin d → ℝ :=
    ∑ j with i < j ∧ pt σ ∈ torus (range ∘ C j), L t j (pt σ)
  have hfu {j : Fin n} (hij : i < j) {x : SymmetricProductSpace S d}
      (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j)) (t : ℝ) :
      f (torusParam (C i) x) t = L t j x := by
    simp only [f, hpt hx.1]
    refine Finset.sum_eq_single_of_mem j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij, hx.2⟩)
      fun l hl hlj => ?_
    obtain ⟨-, hil, hl⟩ := Finset.mem_filter.1 hl
    exact absurd ⟨⟨hl, hx.2⟩, hx.1⟩
      (H.areCrossing.inter_eq_empty hlj hij.ne' hil.ne' ▸ notMem_empty x)
  have hfl {j : Fin n} (hji : j < i) {x : SymmetricProductSpace S d}
      (hx : x ∈ torus (range ∘ C j) ∩ torus (range ∘ C i)) (t : ℝ) :
      f (torusParam (C i) x) t = 0 := by
    simp only [f, hpt hx.2]
    refine Finset.sum_eq_zero fun l hl => ?_
    obtain ⟨-, hil, hl⟩ := Finset.mem_filter.1 hl
    exact absurd ⟨hx, hl⟩ (H.areCrossing.disjoint j i l hji hil ▸ notMem_empty x)
  obtain ⟨l, hls, hlc, hlP, hl0⟩ := exists_function_of_values hP f fun σ hσ =>
    continuous_finsetSum _ fun j hj =>
      hLc (Finset.mem_filter.1 hj).2.1 ⟨hpti σ, (Finset.mem_filter.1 hj).2.2⟩
  refine ⟨fun t => ⟨fun u σ => R.path u σ * Matrix.diagonal fun k => Real.exp (-(u * l t σ k)),
    contDiff_mul_entries R.contDiff fun a b => ?_, fun u σ => ?_, fun σ => ?_, ?_, ?_⟩, l, hlc,
    hl0 t₀ fun σ hσ => ?_, fun t σ => ?_⟩
  · by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (contDiff_fst.mul ((hls t a).comp contDiff_snd)).neg.exp
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact contDiff_const
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (R.det_ne_zero u σ)
      (Finset.prod_ne_zero_iff.2 fun k _ => (Real.exp_pos _).ne')
  · simp [R.start]
  · rintro _ ⟨j, hj, rfl⟩ _ hx'
    obtain ⟨x, hx, rfl⟩ := H.exists_eq_of_mem_inter t hx'
    rw [H.torusParam_eq t hx.2]
    filter_upwards [R.lower _ ⟨j, hj, rfl⟩ x hx, hlP _ (hmem (ne_of_lt hj) hx)] with σ h1 h2 u
    rw [h1, h2, hfl hj hx]
    simp only [Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero, Matrix.diagonal_one, mul_one]
    exact congrArg (turnPath · u) (H.crossingPerm_eq t hx).symm
  · rintro _ ⟨j, hj, rfl⟩ _ hx'
    obtain ⟨x, hx, rfl⟩ := H.exists_eq_of_mem_inter t hx'
    rw [H.torusParam_eq t hx.1]
    filter_upwards [R.upper _ ⟨j, hj, rfl⟩ x hx, hlP _ (hmem (ne_of_gt hj) hx.symm)] with σ h1 h2 u
    rw [h1, h2, hfu hj hx]
    simp only [crossingFrame, standardFrame, Matrix.cons_val_zero, Matrix.diagonal_mul_diagonal,
      ← Real.exp_add]
    congr 1
    funext k
    congr 1
    simp only [L]
    ring
  · obtain ⟨x, hx, rfl⟩ := hσ
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
    rcases lt_or_gt_of_ne (show j ≠ i from hj) with h | h
    · exact hfl h hx t₀
    · rw [hfu h hx.symm]
      funext k
      simp only [L, (H.continuous_crossingRatio h hx.symm k).2, sub_self, Pi.zero_apply]
  · simp only [one_mul]

end AreMovingFamilies

end RefinedNotions
