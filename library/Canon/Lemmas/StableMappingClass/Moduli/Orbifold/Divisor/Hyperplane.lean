/-
Purity for a complex hyperplane in an open subset of a normed space.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Line
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Purity for a hyperplane

Let `ℓ` be a functional on a complex normed space with `ℓ e = 1`.  A convex open set meeting the
hyperplane `ℓ = 0` is deformed, inside itself and keeping the complement of the hyperplane, onto
a small disc in the direction `e`.  So on every open set a cocycle of degree less than two
vanishing off the hyperplane kills the relative cycles, and one of degree two on a convex open
set kills them as soon as it vanishes on one small triangle in the direction `e`.

Route: the straight homotopy from `v` to `w + (ρ / (1 + ‖ℓ v‖)) ℓ v e` multiplies `ℓ v` by
positive reals; the pair of the line and the punctured line is `killsRelCycles_line`.

## Main results

* `StableMappingClass.Moduli.killsRelCycles_hyperplane`: degrees less than two.
* `StableMappingClass.Moduli.killsRelCycles_of_triangle`: degree two on a convex set.
* `StableMappingClass.Moduli.killsRelCycles_of_meets`: propagation on a convex set.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Homotopy

variable {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y] {S W : Set Y} {A : Set M} {k : ℕ}

/-- A cocycle on `W` vanishing off `S` takes equal values on the images of a relative cycle under
maps joined by a homotopy into `W` keeping `A` off `S`. -/
theorem IsRelCocycleOn.value_eq_of_homotopy {T : singularCochain Y ℂ k}
    (hT : IsRelCocycleOn S W T) (H : C(unitInterval × M, Y)) (hW : ∀ p, H p ∈ W)
    (hA : ∀ x ∈ A, ∀ t : unitInterval, H (t, x) ∉ S) {c : singularChain M k}
    (hc : singularChainBoundary M k c ∈ singularChainsIn M A (k - 1)) :
    Finsupp.linearCombination ℤ T (singularChainPush k (homotopySlice H 1) c) =
      Finsupp.linearCombination ℤ T (singularChainPush k (homotopySlice H 0) c) := by
  have hd : ∀ r ∈ singularChainsIn Y W (k + 1),
      Finsupp.linearCombination ℤ T (singularChainBoundary Y (k + 1) r) = 0 := fun r hr => by
    rw [← linearCombination_singularCoboundary_eq (R := ℂ)]
    exact IsVanishingOn.linearCombination_eq_zero hT.2 hr
  have hall : ∀ j (b : singularChain M j), prismOperator H j b ∈ singularChainsIn Y W (j + 1) :=
    fun j b => prismOperator_mem_singularChainsIn H j (S := univ) (fun x _ t => hW (t, x))
      ((mem_singularChainsIn_iff b).2 fun _ _ _ => mem_univ _)
  rw [← sub_eq_zero, ← map_sub]
  cases k with
  | zero =>
    rw [← singularChainBoundary_prismOperator_zero]
    exact hd _ (hall 0 c)
  | succ j =>
    have h1 : prismOperator H j (singularChainBoundary M (j + 1) c) ∈
        singularChainsIn Y (W \ S) (j + 1) :=
      prismOperator_mem_singularChainsIn H j (T := W \ S)
        (fun x hx t => ⟨hW (t, x), hA x hx t⟩) hc
    have h2 := hd _ (hall (j + 1) c)
    rw [singularChainBoundary_prismOperator_succ, map_sub, hT.1.linearCombination_eq_zero h1,
      sub_zero] at h2
    exact h2

end Homotopy

/-- A chain carried by a set is the image of a chain of the subspace. -/
theorem exists_eq_push_subset {X : Type u} [TopologicalSpace X] {C : Set X} {k : ℕ}
    {z : singularChain X k} (hz : z ∈ singularChainsIn X C k) :
    ∃ d : singularChain C k, singularChainPush k (subsetInclusion C) d = z := by
  obtain ⟨d, hd⟩ := hz
  exact ⟨d, hd⟩

/-- The boundary of a chain of a subspace lies in the trace of a set which carries the boundary of
its image. -/
theorem boundary_mem_of_push {X : Type u} [TopologicalSpace X] {C A : Set X} {k : ℕ}
    {d : singularChain C k}
    (hd : singularChainBoundary X k (singularChainPush k (subsetInclusion C) d) ∈
      singularChainsIn X A (k - 1)) :
    singularChainBoundary C k d ∈ singularChainsIn C (Subtype.val ⁻¹' A) (k - 1) := by
  classical
  rw [singularChainBoundary_singularChainPush] at hd
  refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
  refine (mem_singularChainsIn_iff _).1 hd (singularSimplexMap (k - 1) (subsetInclusion C) σ) ?_ t
  have hinj : Function.Injective (singularSimplexMap (k - 1) (subsetInclusion C)) :=
    fun a b hab => SingularSimplex.ext_toMap fun s =>
      Subtype.ext (congrArg (fun τ => SingularSimplex.toMap τ s) hab)
  rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
  exact Finset.mem_image_of_mem _ hσ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (ℓ : E →L[ℂ] ℂ) {e : E}

/-- The affine triangle in the direction `e` at `w`. -/
def discChain (w e : E) (a : Fin 3 → ℂ) : singularChain E 2 :=
  singularChainPush 2 ⟨fun ζ : ℂ => w + ζ • e, by fun_prop⟩ (triangleChain a)

/-- A convex open set through a point of the hyperplane retracts onto a disc there. -/
theorem exists_disc_retraction (he : ℓ e = 1) {C : Set E} (hC : IsOpen C) (hCc : Convex ℝ C)
    {w : E} (hw : w ∈ C) (hℓw : ℓ w = 0) :
    ∃ g : C(ℂ, E), (∀ ζ, g ζ ∈ C) ∧ (∀ ζ, ℓ (g ζ) = 0 ↔ ζ = 0) ∧
      ∀ {k : ℕ} {T : singularCochain E ℂ k}, IsRelCocycleOn {v | ℓ v = 0} C T →
        ∀ z ∈ singularChainsIn E C k, singularChainBoundary E k z ∈
          singularChainsIn E (C \ {v | ℓ v = 0}) (k - 1) →
        Finsupp.linearCombination ℤ T z =
          Finsupp.linearCombination ℤ T
            (singularChainPush k g (singularChainPush k (ℓ : C(E, ℂ)) z)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC w hw
  set ρ : ℝ := r / (2 * (‖e‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hscale : Continuous fun ζ : ℂ => ρ / (1 + ‖ζ‖) :=
    continuous_const.div (continuous_const.add continuous_norm) fun ζ => by positivity
  let g : C(ℂ, E) := ⟨fun ζ => w + ((((ρ / (1 + ‖ζ‖) : ℝ)) : ℂ) * ζ) • e,
    continuous_const.add (((Complex.continuous_ofReal.comp hscale).mul continuous_id).smul
      continuous_const)⟩
  have hgC : ∀ ζ, g ζ ∈ C := fun ζ => hball (by
    rw [mem_ball_iff_norm, show g ζ - w = (((ρ / (1 + ‖ζ‖) : ℝ) : ℂ) * ζ) • e from
      add_sub_cancel_left _ _, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : ρ / (1 + ‖ζ‖) * ‖ζ‖ ≤ ρ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg ζ, hρ0]
    calc ρ / (1 + ‖ζ‖) * ‖ζ‖ * ‖e‖ ≤ ρ * ‖e‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
      _ < r := by
        rw [hρ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg e])
  have hgℓ : ∀ ζ, ℓ (g ζ) = ((ρ / (1 + ‖ζ‖) : ℝ) : ℂ) * ζ := fun ζ => by
    simp [g, hℓw, he]
  refine ⟨g, hgC, fun ζ => ?_, @fun k T hT z hz hdz => ?_⟩
  · rw [hgℓ, mul_eq_zero, Complex.ofReal_eq_zero]
    simp [(by positivity : ρ / (1 + ‖ζ‖) ≠ 0)]
  obtain ⟨d, rfl⟩ := exists_eq_push_subset hz
  let H : C(unitInterval × C, E) := ⟨fun p =>
    (1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • g (ℓ p.2), by fun_prop⟩
  have h := hT.value_eq_of_homotopy H (A := (Subtype.val : C → E) ⁻¹' ({v | ℓ v = 0} : Set E)ᶜ)
    (fun p => hCc p.2.2 (hgC _) (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _))
    (fun x hx t hxt => hx ?_)
    (singularChainsIn_mono (preimage_mono fun v hv => hv.2) _ (boundary_mem_of_push hdz))
  · have e0 : homotopySlice H 0 = subsetInclusion C :=
      ContinuousMap.ext fun x => by simp [homotopySlice, H, subsetInclusion]
    have e1 : homotopySlice H 1 =
        (g.comp (ℓ : C(E, ℂ))).comp (subsetInclusion C) :=
      ContinuousMap.ext fun x => by simp [homotopySlice, H, subsetInclusion]
    rw [e0, e1, singularChainPush_comp, singularChainPush_comp] at h
    exact h.symm
  · have h0 : ((((1 - (t : ℝ)) + (t : ℝ) * (ρ / (1 + ‖ℓ x‖)) : ℝ)) : ℂ) * ℓ x = 0 := by
      rw [← show ℓ (H (t, x)) = 0 from hxt]
      simp only [H, ContinuousMap.coe_mk, map_add, ← Complex.coe_smul, map_smul, hgℓ, smul_eq_mul]
      push_cast
      ring
    refine (mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · rw [← ht]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos ht (by positivity))

/-- The restriction of a cocycle along a disc map. -/
theorem isRelCocycleOn_disc {C : Set E} {g : C(ℂ, E)} (hgC : ∀ ζ, g ζ ∈ C)
    (hg0 : ∀ ζ, ℓ (g ζ) = 0 ↔ ζ = 0) {k : ℕ} {T : singularCochain E ℂ k}
    (hT : IsRelCocycleOn {v | ℓ v = 0} C T) :
    IsRelCocycleOn {0} univ (singularCochainMap ℂ ℂ k g T) := by
  refine ⟨(IsVanishingOn.singularCochainMap ℂ g hT.1).mono fun ζ hζ =>
    ⟨hgC ζ, fun h => hζ.2 ((hg0 ζ).1 h)⟩, ?_⟩
  rw [← singularCochainMap_singularCoboundary]
  exact (IsVanishingOn.singularCochainMap ℂ g hT.2).mono fun ζ _ => hgC ζ

/-- The sides of a triangle round `0` avoid `0`. -/
theorem IsPositiveTriangle.affine_face_ne_zero {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a)
    (i : Fin 3) (t : stdSimplex ℝ (Fin 2)) :
    SingularSimplex.affine a (stdSimplex.map i.succAbove t) ≠ 0 := by
  obtain ⟨⟨u, hu, hu1, hu0⟩, hdet⟩ := ha
  intro h
  set s := stdSimplex.map i.succAbove t with hs
  have hsi : (s : Fin 3 → ℝ) i = 0 := by
    rw [hs, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 (Fin.succAbove_ne i j)
  have hs1 : s 0 + s 1 + s 2 = 1 := by
    have := s.2.2
    rwa [Fin.sum_univ_three] at this
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hre' := congrArg Complex.re hu0
  have him' := congrArg Complex.im hu0
  simp [SingularSimplex.affine_apply, Fin.sum_univ_three] at hre him hre' him'
  rw [Fin.sum_univ_three] at hu1
  simp only [Complex.sub_re, Complex.sub_im] at hdet
  have d1 : ((a 1).re - (a 0).re) * ((a 2).im - (a 0).im) -
      ((a 1).im - (a 0).im) * ((a 2).re - (a 0).re) ≠ 0 := hdet.ne'
  have e0 : s 0 = 1 - s 1 - s 2 := by linarith
  have f0 : u 0 = 1 - u 1 - u 2 := by linarith
  rw [e0] at hre him
  rw [f0] at hre' him'
  have g1 : s 1 = u 1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (s 1 - u 1) * (((a 1).re - (a 0).re) *
      ((a 2).im - (a 0).im) - ((a 1).im - (a 0).im) * ((a 2).re - (a 0).re)) = 0)).resolve_right d1)
    linear_combination ((a 2).im - (a 0).im) * (hre - hre') -
      ((a 2).re - (a 0).re) * (him - him')
  have g2 : s 2 = u 2 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (s 2 - u 2) * (((a 1).re - (a 0).re) *
      ((a 2).im - (a 0).im) - ((a 1).im - (a 0).im) * ((a 2).re - (a 0).re)) = 0)).resolve_right d1)
    linear_combination ((a 1).re - (a 0).re) * (him - him') -
      ((a 1).im - (a 0).im) * (hre - hre')
  refine (hu i).ne' ?_
  rw [← hsi]
  fin_cases i
  · exact ((e0.trans (by rw [g1, g2])).trans f0.symm).symm
  · exact g1.symm
  · exact g2.symm

/-- A small triangle in the direction `e` is a relative cycle of a convex set. -/
theorem discChain_mem (he : ℓ e = 1) {C : Set E} (hCc : Convex ℝ C) {w : E} (hℓw : ℓ w = 0)
    {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a) (haC : ∀ i, w + a i • e ∈ C) :
    discChain w e a ∈ singularChainsIn E C 2 ∧
      singularChainBoundary E 2 (discChain w e a) ∈
        singularChainsIn E (C \ {v | ℓ v = 0}) 1 := by
  let p : C(ℂ, E) := ⟨fun ζ => w + ζ • e, by fun_prop⟩
  have hp : ∀ t, p (SingularSimplex.affine a t) ∈ C := fun t => by
    have h := hCc.sum_mem (t := Finset.univ) (fun i _ => t.2.1 i) t.2.2 (fun i _ => haC i)
    change w + (SingularSimplex.affine a t) • e ∈ C
    convert h using 1
    simp only [SingularSimplex.affine_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      t.2.2, one_smul]
    simp only [Finset.sum_smul, smul_assoc]
    rfl
  have hdisc : discChain w e a = Finsupp.single
      (SingularSimplex.ofMap (p.comp (SingularSimplex.affine a))) 1 := by
    rw [discChain, triangleChain, singularChainPush_single]
    rfl
  have hz : discChain w e a ∈ singularChainsIn E C 2 := by
    rw [hdisc]
    exact single_mem_singularChainsIn_of_forall_mem _ hp _
  have hface : ∀ (i : Fin 3) (t : stdSimplex ℝ (Fin 2)),
      ℓ (p (SingularSimplex.affine a (stdSimplex.map i.succAbove t))) ≠ 0 := fun i t h => by
    change ℓ (w + SingularSimplex.affine a (stdSimplex.map i.succAbove t) • e) = 0 at h
    rw [map_add, map_smul, hℓw, he, smul_eq_mul, mul_one, zero_add] at h
    exact ha.affine_face_ne_zero i t h
  have hb : singularChainBoundary E (1 + 1) (discChain w e a) ∈
      singularChainsIn E ({v | ℓ v = 0} : Set E)ᶜ 1 := by
    rw [hdisc, singularChainBoundary_single_succ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => hface i t) _)
  refine ⟨hz, ?_⟩
  rw [Set.sdiff_eq]
  exact mem_singularChainsIn_inter
    (singularChainBoundary_mem_singularChainsIn (n := 1 + 1) hz) hb

/-- **Degree two on a convex set.**  A cocycle vanishing on one triangle around a point of the
hyperplane kills the relative cycles. -/
theorem killsRelCycles_of_triangle (he : ℓ e = 1) {C : Set E} (hC : IsOpen C)
    (hCc : Convex ℝ C) {w : E} (hℓw : ℓ w = 0) {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a)
    (haC : ∀ i, w + a i • e ∈ C) {T : singularCochain E ℂ 2}
    (hT : IsRelCocycleOn {v | ℓ v = 0} C T)
    (h0 : Finsupp.linearCombination ℤ T (discChain w e a) = 0) :
    KillsRelCycles {v | ℓ v = 0} C T := by
  have hw : w ∈ C := by
    obtain ⟨⟨u, hu, hu1, hu0⟩, -⟩ := id ha
    have h := hCc.sum_mem (t := Finset.univ) (fun i _ => (hu i).le) hu1 (fun i _ => haC i)
    have e1 : ∑ i, u i • (w + a i • e) = w := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hu1, one_smul,
        ← smul_assoc, Complex.real_smul, hu0, zero_smul, add_zero]
    rwa [e1] at h
  obtain ⟨g, hgC, hg0, hg⟩ := exists_disc_retraction ℓ he hC hCc hw hℓw
  obtain ⟨hz, hdz⟩ := discChain_mem ℓ he hCc hℓw ha haC
  have hℓp : singularChainPush 2 (ℓ : C(E, ℂ)) (discChain w e a) = triangleChain a := by
    rw [discChain, ← singularChainPush_comp, triangleChain, singularChainPush_single]
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (SingularSimplex.ext_toMap fun t => ?_)
    change ℓ (w + (SingularSimplex.affine a t) • e) = SingularSimplex.affine a t
    rw [map_add, map_smul, hℓw, he, smul_eq_mul, mul_one, zero_add]
  have hkill := killsRelCycles_line (isRelCocycleOn_disc ℓ hgC hg0 hT) fun _ => ⟨a, ha, by
    change Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ 2 g T) (triangleChain a) = 0
    rw [linearCombination_singularCochainMap_eq, ← hℓp, ← hg hT _ hz hdz]
    exact h0⟩
  intro z hz hdz
  rw [hg hT z hz hdz, ← linearCombination_singularCochainMap_eq (R := ℂ)]
  refine hkill _ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) ?_
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ _ (T := univ \ {0})
    (fun v hv => ⟨mem_univ _, fun h : ℓ v = 0 => hv.2 h⟩) hdz

/-- A cocycle of degree less than two vanishing off the hyperplane kills the relative cycles of a
convex open set. -/
theorem killsRelCycles_convex (he : ℓ e = 1) {C : Set E} (hC : IsOpen C) (hCc : Convex ℝ C)
    {k : ℕ} (hk : k < 2) {T : singularCochain E ℂ k} (hT : IsRelCocycleOn {v | ℓ v = 0} C T) :
    KillsRelCycles {v | ℓ v = 0} C T := by
  by_cases hmeet : ∃ w ∈ C, ℓ w = 0
  · obtain ⟨w, hw, hℓw⟩ := hmeet
    obtain ⟨g, hgC, hg0, hg⟩ := exists_disc_retraction ℓ he hC hCc hw hℓw
    intro z hz hdz
    rw [hg hT z hz hdz, ← linearCombination_singularCochainMap_eq (R := ℂ)]
    refine killsRelCycles_line (isRelCocycleOn_disc ℓ hgC hg0 hT) (fun h => by omega) _
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) ?_
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (T := univ \ {0})
      (fun v hv => ⟨mem_univ _, fun h : ℓ v = 0 => hv.2 h⟩) hdz
  · exact killsRelCycles_of_isVanishingOn (hT.1.mono fun v hv => ⟨hv, fun h => hmeet ⟨v, hv, h⟩⟩)

/-- A cocycle killing the relative cycles of each of finitely many convex open sets kills those of
their union, up to degree two. -/
theorem killsRelCycles_biUnion_convex (he : ℓ e = 1) :
    ∀ {k : ℕ}, k ≤ 2 → ∀ {ι : Type} (t : Finset ι) (C : ι → Set E),
      (∀ i ∈ t, IsOpen (C i) ∧ Convex ℝ (C i)) → ∀ T : singularCochain E ℂ k,
        IsRelCocycleOn {v | ℓ v = 0} (⋃ i ∈ t, C i) T →
        (k = 2 → ∀ i ∈ t, KillsRelCycles {v | ℓ v = 0} (C i) T) →
        KillsRelCycles {v | ℓ v = 0} (⋃ i ∈ t, C i) T := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk ι t C
    classical
    induction t using Finset.induction with
    | empty => intro _ T _ _; simpa using killsRelCycles_empty T
    | insert i t _ iht =>
      intro hC T hT h2
      rw [Finset.set_biUnion_insert] at hT ⊢
      obtain ⟨hio, hic⟩ := hC i (Finset.mem_insert_self i t)
      have hto : ∀ j ∈ t, IsOpen (C j) ∧ Convex ℝ (C j) :=
        fun j hj => hC j (Finset.mem_insert_of_mem hj)
      refine KillsRelCycles.union (isClosed_eq ℓ.continuous continuous_const) hio
        (isOpen_biUnion fun j hj => (hto j hj).1) hT ?_
        (iht hto T (hT.mono subset_union_right) fun h j hj =>
          h2 h j (Finset.mem_insert_of_mem hj)) fun j hj T' hT' => ?_
      · by_cases h : k = 2
        · exact h2 h i (Finset.mem_insert_self i t)
        · exact killsRelCycles_convex ℓ he hio hic (by omega) (hT.mono subset_union_left)
      · rw [inter_iUnion₂] at hT' ⊢
        exact ihk j (by omega) (by omega) t (fun l => C i ∩ C l)
          (fun l hl => ⟨hio.inter (hto l hl).1, hic.inter (hto l hl).2⟩) T' hT'
          fun h => absurd h (by omega)

/-- **Degrees less than two.**  On every open set the cocycles of degree less than two vanishing
off a hyperplane kill the relative cycles. -/
theorem killsRelCycles_hyperplane (he : ℓ e = 1) {O : Set E} (hO : IsOpen O) {k : ℕ} (hk : k < 2)
    {T : singularCochain E ℂ k} (hT : IsRelCocycleOn {v | ℓ v = 0} O T) :
    KillsRelCycles {v | ℓ v = 0} O T := by
  let C : {C : Set E // IsOpen C ∧ Convex ℝ C ∧ C ⊆ O} → Set E := Subtype.val
  have hO' : O = ⋃ i, C i := by
    refine subset_antisymm (fun v hv => ?_) (iUnion_subset fun i => i.2.2.2)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO v hv
    exact mem_iUnion.2 ⟨⟨_, Metric.isOpen_ball, convex_ball v r, hball⟩,
      Metric.mem_ball_self hr⟩
  rw [hO']
  refine killsRelCycles_iUnion_of_finset (fun i => i.2.1) fun t => ?_
  exact killsRelCycles_biUnion_convex ℓ he hk.le t C (fun i _ => ⟨i.2.1, i.2.2.1⟩) T
    (hT.mono (iUnion₂_subset fun i _ => i.2.2.2)) fun h => absurd h hk.ne

/-- Every neighbourhood of a point contains a small triangle in the direction `e` around it. -/
theorem exists_triangle_mem (e : E) {O : Set E} (hO : IsOpen O) {w : E} (hw : w ∈ O) :
    ∃ a, IsPositiveTriangle a ∧ ∀ i, w + a i • e ∈ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO w hw
  set ρ : ℝ := r / (4 * (‖e‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  let a : Fin 3 → ℂ := ![-((ρ : ℂ) + ρ * Complex.I), ρ, ρ * Complex.I]
  have ha : IsPositiveTriangle a := by
    refine ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp, ?_⟩, ?_⟩
    · simp [a, Fin.sum_univ_three]
      ring
    · simp [a]
      nlinarith [mul_pos hρ0 hρ0]
  refine ⟨a, ha, fun i => hball ?_⟩
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
  have h1 : ‖a i‖ ≤ 2 * ρ := by
    fin_cases i <;> simp [a, abs_of_pos hρ0]
    · refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp [abs_of_pos hρ0]
      ring
    all_goals linarith
  calc ‖a i‖ * ‖e‖ ≤ 2 * ρ * ‖e‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
    _ < r := by
      rw [hρ, mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg e]

/-- **Propagation.**  On a convex open set, a cocycle of degree two which kills the relative
cycles of an open subset meeting the hyperplane kills all. -/
theorem killsRelCycles_of_meets (he : ℓ e = 1) {C O : Set E} (hC : IsOpen C) (hCc : Convex ℝ C)
    (hO : IsOpen O) (hOC : O ⊆ C) {w : E} (hw : w ∈ O) (hℓw : ℓ w = 0)
    {T : singularCochain E ℂ 2} (hT : IsRelCocycleOn {v | ℓ v = 0} C T)
    (h : KillsRelCycles {v | ℓ v = 0} O T) : KillsRelCycles {v | ℓ v = 0} C T := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨a, ha, haB⟩ := exists_triangle_mem e Metric.isOpen_ball (Metric.mem_ball_self (x := w) hr)
  obtain ⟨hz, hdz⟩ := discChain_mem ℓ he (convex_ball w r) hℓw ha haB
  exact killsRelCycles_of_triangle ℓ he hC hCc hℓw ha (fun i => hOC (hball (haB i))) hT
    (h _ (singularChainsIn_mono hball _ hz)
      (singularChainsIn_mono (sdiff_subset_sdiff_left hball) _ hdz))

end StableMappingClass.Moduli
