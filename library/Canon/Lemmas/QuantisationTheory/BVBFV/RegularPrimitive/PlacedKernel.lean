/-
Kernels on pairs placed at points of configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgePair
import Canon.Lemmas.QuantisationTheory.BVBFV.BlockFrame
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.PairKernel

/-!
# Integrals over the last point of placed forms

In a manifold of positive dimension the integral over the last point of a form on the first
points times a form on one of them and the last point is the form times the integral of the form
on pairs: the other points are a null set.  A kernel that is a product of forms at the two points
has as operator the pairing with the second times the first.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.lastPointIntegral_placed`
* `QuantisationTheory.BVBFV.RegularPrimitive.kernelValue_pointForms`
-/

open Module Function Manifold MeasureTheory Set
open FieldTheoryResults.BVBFV
open scoped Manifold ContDiff
open _root_.BVBFV (HomForm PowerVector wedgeForm wedgeForm_apply wedgeValue degreeSum)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {n m d r : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (oN : Manifold.Orientation (𝓡 n) N)

/-- The density of a placed form away from the first points. -/
theorem lastPointDensity_placed (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    (η : (Fin 2 → N) → PowerVector n 2 [⋀^Fin (r + n)]→L[ℝ] ℝ) (p : Fin m) (y : Fin m → N)
    {x : N} (hx : x ∉ range y) :
    lastPointDensity oN (r := d + r) (fun z => wedgeForm (d + r + n)
        [(⟨d, pointsPullback Fin.castSucc γ z⟩ : HomForm (PowerVector n (m + 1))),
          ⟨r + n, pointsPullback ![p.castSucc, Fin.last m] η z⟩]) y x =
      Manifold.wedgeAt (γ y)
        ((lastPointDensity oN η (fun _ : Fin 1 => y p) x).compContinuousLinearMap
          (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj p)) := by
  set E := EuclideanSpace ℝ (Fin n)
  set Q : PowerVector n m →L[ℝ] PowerVector n 1 :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj p
  have hxp : x ∉ range fun _ : Fin 1 => y p := fun ⟨_, h⟩ => hx ⟨p, h⟩
  have hcomp : ∀ {X : Type} (v : Fin m → X) (e : X),
      (Fin.snoc v e : Fin (m + 1) → X) ∘ ![p.castSucc, Fin.last m] =
        Fin.snoc (fun _ : Fin 1 => v p) e := fun v e => by
    funext i
    fin_cases i
    · exact (Fin.snoc_castSucc (α := fun _ => _) e v p).trans
        (Fin.snoc_castSucc (α := fun _ : Fin 2 => _) e (fun _ : Fin 1 => v p) 0).symm
    · exact (Fin.snoc_last (α := fun _ => _) e v).trans
        (Fin.snoc_last (α := fun _ : Fin 2 => _) e fun _ : Fin 1 => v p).symm
  rw [lastPointDensity, if_neg hx, lastPointDensity, if_neg hxp,
    show ∀ (c : ℝ) (g : PowerVector n 1 [⋀^Fin r]→L[ℝ] ℝ),
      (c • g).compContinuousLinearMap Q = c • g.compContinuousLinearMap Q from
        fun c g => ContinuousAlternatingMap.ext fun _ => rfl,
    WedgeAlgebra.wedgeAt_smul_right]
  refine congrArg (_ • ·) (ContinuousAlternatingMap.ext fun v => ?_)
  set L := appendLast m E
  set η' := (η (Fin.snoc (fun _ : Fin 1 => y p) x)).compContinuousLinearMap (appendLast 1 E)
  rw [lastSlot_compContinuousLinearMap, ← _root_.BVBFV.wedgeForm_two, wedgeForm_apply,
    lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    ← _root_.BVBFV.wedgeValue_map_comp]
  have e1 : (pointsPullback Fin.castSucc γ (Fin.snoc y x)).compContinuousLinearMap L =
      (γ y).compContinuousLinearMap (ContinuousLinearMap.fst ℝ (PowerVector n m) E) := by
    refine ContinuousAlternatingMap.ext fun u => ?_
    show γ (Fin.snoc y x ∘ Fin.castSucc) (fun a i => L (u a) i.castSucc) = γ y fun a => (u a).1
    simp only [Fin.snoc_comp_castSucc, L, appendLast_apply, Fin.snoc_castSucc]
  have e2 : (pointsPullback ![p.castSucc, Fin.last m] η (Fin.snoc y x)).compContinuousLinearMap L =
      η'.compContinuousLinearMap (Q.prodMap (ContinuousLinearMap.id ℝ E)) := by
    refine ContinuousAlternatingMap.ext fun u => ?_
    show η (Fin.snoc y x ∘ ![p.castSucc, Fin.last m])
        (fun a => L (u a) ∘ ![p.castSucc, Fin.last m]) =
      η _ fun a => appendLast 1 E (Q (u a).1, (u a).2)
    simp only [L, appendLast_apply, hcomp]
    rfl
  simp only [List.map_cons, List.map_nil, HomForm.comp, e1, e2]
  refine (wedgeValue_map_fst_append [(⟨d, γ y⟩ : HomForm (PowerVector n m))] [⟨r + n, _⟩]
    (p := d + r) (q := r) (r := n) (by simp [degreeSum]) v
    fun j => EuclideanSpace.single j (1 : ℝ)).trans ?_
  refine congrArg (fun a => wedgeValue [(⟨d, γ y⟩ : HomForm (PowerVector n m)), ⟨r, a⟩] v)
    (ContinuousAlternatingMap.ext fun u => ?_)
  rw [secondSlot_apply, wedgeForm_apply, _root_.BVBFV.wedgeValue_singleton_apply]
  rfl

variable [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- Finitely many points of the manifold are null in a chart. -/
theorem ae_notMem_range_chart (hn : 1 ≤ n) (c : N) (y : Fin m → N) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin n), u ∈ (extChartAt (𝓡 n) c).target →
      (extChartAt (𝓡 n) c).symm u ∉ range y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  filter_upwards [compl_mem_ae_iff.2
    (((finite_range y).image (extChartAt (𝓡 n) c)).measure_zero (volume : Measure _))]
    with u hu hc h
  exact hu ⟨_, h, (extChartAt (𝓡 n) c).right_inv hc⟩

/-- **The integral over the last point of a placed form** is the form times the placed integral
of the form on pairs. -/
theorem lastPointIntegral_placed (hn : 1 ≤ n)
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)
    {η : (Fin 2 → N) → PowerVector n 2 [⋀^Fin (r + n)]→L[ℝ] ℝ} (hη : IsLogForm η) (p : Fin m)
    (y : Fin m → N) :
    lastPointIntegral oN (r := d + r) (fun z => wedgeForm (d + r + n)
        [(⟨d, pointsPullback Fin.castSucc γ z⟩ : HomForm (PowerVector n (m + 1))),
          ⟨r + n, pointsPullback ![p.castSucc, Fin.last m] η z⟩]) y =
      Manifold.wedgeAt (γ y) ((lastPointIntegral oN η fun _ : Fin 1 => y p).compContinuousLinearMap
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj p)) := by
  classical
  obtain ⟨B, hB⟩ := WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ) (E := PowerVector n m)
    (p := d) (q := r)
  set Q : PowerVector n m →L[ℝ] PowerVector n 1 :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj p
  let T := (B (γ y)).comp (ContinuousAlternatingMap.compContinuousLinearMapCLM Q :
    (PowerVector n 1 [⋀^Fin r]→L[ℝ] ℝ) →L[ℝ] _)
  have hT : ∀ a, T a = Manifold.wedgeAt (γ y) (a.compContinuousLinearMap Q) := fun a => hB _ _
  rw [← hT]
  set S := ((chartPartition (𝓡 n) N).1.locallyFinite.finite_nonempty_of_compact).toFinset
  have hsum : ∀ {X : Type} [AddCommMonoid X] (f : N → X),
      (∀ c, (∀ x, (chartPartition (𝓡 n) N).1 c x = 0) → f c = 0) →
      ∑ᶠ c, f c = ∑ c ∈ S, f c := fun f hf => finsum_eq_sum_of_support_subset _ fun c hc => by
    rw [Finset.mem_coe, Finite.mem_toFinset]
    by_contra h0
    exact hc (hf c fun x => by_contra fun hx => h0 ⟨x, hx⟩)
  rw [lastPointIntegral, lastPointIntegral,
    hsum _ fun c h => chartIntegral_eq_zero (𝓡 n) volume _ c _ fun x => Or.inl (h x),
    hsum _ fun c h => chartIntegral_eq_zero (𝓡 n) volume _ c _ fun x => Or.inl (h x), map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chartIntegral, chartIntegral, ← T.integral_comp_comm
    (integrableOn_lastPointDensity oN hη (injective_of_subsingleton _) c)]
  refine setIntegral_congr_ae (measurableSet_extChartAt_target (𝓡 n) c) ?_
  filter_upwards [ae_notMem_range_chart hn c y] with u hu hc
  rw [lastPointDensity_placed oN γ η p y (hu hc), map_smul, hT]

/-- **The operator of a product of forms at the two points.** -/
theorem kernelValue_pointForms {a b q : ℕ} (hab : a + b = n) (hn : 1 ≤ n)
    (ρ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin a]→L[ℝ] ℝ)
    (σ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin b]→L[ℝ] ℝ)
    (α : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ) (y : N) :
    kernelValue oN (fun z => wedgeForm n [(⟨a, pointForm (0 : Fin 2) ρ z⟩ :
        HomForm (PowerVector n 2)), ⟨b, pointForm (1 : Fin 2) σ z⟩]) q α y =
      formPairing oN σ α •
        wedgeForm q [(⟨a, ρ y⟩ : HomForm (EuclideanSpace ℝ (Fin n)))] := by
  classical
  set E := EuclideanSpace ℝ (Fin n)
  set K := fun z => wedgeForm n [(⟨a, pointForm (0 : Fin 2) ρ z⟩ :
        HomForm (PowerVector n 2)), ⟨b, pointForm (1 : Fin 2) σ z⟩]
  set F := lastPointDensity oN (kernelProduct K α q) (fun _ : Fin 1 => y)
  let A : PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ :=
    (wedgeForm q [(⟨a, ρ y⟩ : HomForm E)]).compContinuousLinearMap
      (ContinuousLinearMap.proj (0 : Fin 1))
  let g : N → ℝ := fun x => Manifold.frameSign (oN.toFun x)
      (fun j => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin j) (1 : ℝ)) *
        wedgeValue [(⟨b, σ x⟩ : HomForm E), ⟨q, α x⟩] fun j : Fin n =>
          EuclideanSpace.single j (1 : ℝ)
  have hF : ∀ x, x ≠ y → F x = g x • A := by
    intro x hx
    refine ContinuousAlternatingMap.ext fun u => ?_
    set v : Fin q → E := fun i => u i 0
    have hx' : x ∉ range fun _ : Fin 1 => y := fun ⟨_, h⟩ => hx h.symm
    simp only [F, g, A, lastPointDensity, if_neg hx', ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, mul_assoc]
    congr 1
    rw [wedgeForm_apply, mul_comm]
    rw [lastSlot_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, kernelProduct,
      wedgeForm_apply, wedgeValue_wedgeForm_cons _ _ (by simp [degreeSum, hab])]
    rw [← _root_.BVBFV.wedgeValue_map_comp]
    set P : E →L[ℝ] PowerVector n 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
    let w : Fin (q + n) → E × E :=
      Fin.append (fun i => (v i, (0 : E))) fun j => ((0 : E), EuclideanSpace.single j (1 : ℝ))
    have hw : Fin.append (fun i => (u i, (0 : E))) (lastFrame n (PowerVector n 1)) =
        (P.prodMap (ContinuousLinearMap.id ℝ E)) ∘ w := by
      funext j
      induction j using Fin.addCases <;> simp [w, v, P, lastFrame]
      · exact funext fun i => by rw [Subsingleton.elim i 0]
      · rfl
    rw [hw, ← _root_.BVBFV.wedgeValue_map_comp]
    refine Eq.trans (congrArg (wedgeValue · w) (a₂ :=
      [(⟨a, ρ y⟩ : HomForm E)].map (fun f => (⟨f.1, f.2.compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ E E)⟩ : HomForm (E × E))) ++
      [(⟨b, σ x⟩ : HomForm E), ⟨q, α x⟩].map (fun f => (⟨f.1, f.2.compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ E E)⟩ : HomForm (E × E)))) ?_) ?_
    · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, HomForm.comp,
        pointForm]
      have h0 : ∀ z : E × E, appendLast 1 E (P z.1, z.2) 0 = z.1 := fun z => by
        rw [appendLast_apply]
        rfl
      have h1 : ∀ z : E × E, appendLast 1 E (P z.1, z.2) 1 = z.2 := fun z => by
        rw [appendLast_apply]
        rfl
      refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg (fun f => [f]) ?_))
      · exact congrArg (Sigma.mk a) (ContinuousAlternatingMap.ext fun z =>
          congrArg (ρ y) (funext fun i => h0 (z i)))
      · exact congrArg (Sigma.mk b) (ContinuousAlternatingMap.ext fun z =>
          congrArg (σ x) (funext fun i => h1 (z i)))
      · exact congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun z =>
          congrArg (α x) (funext fun i => h1 (z i)))
    by_cases h : a = q
    · subst h
      exact _root_.BVBFV.wedgeValue_fst_snd _ _ (by simp [degreeSum]) (by simp [degreeSum]; omega)
        v fun j => EuclideanSpace.single j (1 : ℝ)
    · rw [_root_.BVBFV.wedgeValue_of_degree_ne [(⟨a, ρ y⟩ : HomForm E)] (by simpa [degreeSum]),
        zero_mul]
      rcases lt_or_gt_of_ne h with h | h
      · exact wedgeValue_fst_snd_eq_zero _ _ (Or.inr (by simp [degreeSum, E]; omega)) _
      -- the first form sees at most `q` directions
      set L : (Fin q → ℝ) →L[ℝ] E :=
        LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ v)
      have hw' : w = L.prodMap (ContinuousLinearMap.id ℝ E) ∘ Fin.append
          (fun i => (Pi.single i (1 : ℝ), (0 : E)))
          fun j => ((0 : Fin q → ℝ), EuclideanSpace.single j (1 : ℝ)) := by
        funext j
        induction j using Fin.addCases <;>
          simp [w, L, Fintype.linearCombination_apply_single]
      rw [hw', ← _root_.BVBFV.wedgeValue_map_comp, List.map_append]
      exact wedgeValue_fst_snd_eq_zero
        [(⟨a, (show E [⋀^Fin a]→L[ℝ] ℝ from ρ y).compContinuousLinearMap L⟩ :
          HomForm (Fin q → ℝ))]
        [(⟨b, σ x⟩ : HomForm E), ⟨q, α x⟩] (Or.inl (by simp [degreeSum]; omega)) _
  have hn' : n = finrank ℝ E := finrank_euclideanSpace_fin.symm
  set e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr hn')
  have he : ∀ i, e i = EuclideanSpace.single (Fin.cast hn'.symm i) 1 := fun i => by simp [e]
  have hI : ∀ c, chartIntegral (𝓡 n) volume F c ((chartPartition (𝓡 n) N).1 c) =
      chartIntegral (𝓡 n) volume g c ((chartPartition (𝓡 n) N).1 c) • A := by
    intro c
    rw [chartIntegral, chartIntegral, ← integral_smul_const]
    refine setIntegral_congr_ae (measurableSet_extChartAt_target (𝓡 n) c) ?_
    filter_upwards [ae_notMem_range_chart hn c fun _ : Fin 1 => y] with u hu hc
    rw [hF _ fun h => hu hc ⟨0, h.symm⟩, smul_smul, smul_eq_mul]
  show (lastPointIntegral oN (kernelProduct K α q) fun _ => y).compContinuousLinearMap _ = _
  rw [lastPointIntegral, finsum_congr hI, ← finsum_smul]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show (∑ᶠ c, _) * (wedgeForm q [(⟨a, ρ y⟩ : HomForm E)] fun i => v i) = _ * _
  by_cases h : a = q
  swap
  · have h0 : wedgeForm q [(⟨a, ρ y⟩ : HomForm E)] = 0 := dif_neg (by simpa [degreeSum])
    simp only [h0]
    exact (mul_zero _).trans (mul_zero _).symm
  subst h
  refine congrArg (· * _) ?_
  have hd : b + a = finrank ℝ E := by omega
  have hvol : e.addHaar = volume := by
    simp only [e, Basis.addHaar_reindex, OrthonormalBasis.addHaar_eq_volume]
  have hint : formPairing oN σ α = Manifold.chartSum (𝓡 n) oN (Manifold.wedgeForms σ α) hd e
      e.addHaar (fun i => ⇑((chartPartition (𝓡 n) N).1.toPartitionOfUnity i)) id := by
    rw [formPairing, Manifold.chartSum_basis (𝓡 n) oN _ hd (finBasis ℝ _) e, Manifold.integral,
      dif_pos hd]
    rfl
  rw [hint, Manifold.chartSum_eq_finsum_chartIntegral, hvol]
  refine finsum_congr fun c => ?_
  refine congrArg (fun D => chartIntegral (𝓡 n) volume D c ((chartPartition (𝓡 n) N).1 c))
    (funext fun x => ?_)
  simp only [g, Manifold.formDensity, he, smul_eq_mul]
  congr 1
  refine (_root_.BVBFV.wedgeValue_congr_cast (V := E) _ (show b + a = n by omega) _).trans ?_
  refine ((wedgeForm_apply (V := E) _ _).symm.trans ?_)
  exact DFunLike.congr_fun (_root_.BVBFV.wedgeForm_two (V := E) (σ x) (α x)) _

end QuantisationTheory.BVBFV.RegularPrimitive

end
