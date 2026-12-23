/-
Products of forms in the coordinates of trees of colliding points.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.Divergence
import Canon.Lemmas.Jacobi.PointClusters.Cover
import Canon.Lemmas.Jacobi.PointClusters.Tree
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Products of forms in tree coordinates

An integral over configurations grouped into clusters is bounded by the integrals over the
parameters of the trees with these clusters.  In the parameters the flux form and the product on
the slots are those of the pulled-back forms, times the Jacobian, so they are bounded where the
pulled-back forms are bounded.

## Main definitions

* `Manifold3.KKT.treePoints`: the configuration of parameters of a tree.
* `Manifold3.KKT.pullForms`: forms pulled back by a linear map of the configurations.
* `Manifold3.KKT.treeForms`: forms pulled back to the parameters of a tree.

## Main results

* `Manifold3.KKT.setLIntegral_le_sum_trees`
* `Manifold3.KKT.abs_fluxDensity_le`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Jacobi.PointClusters
open scoped ENNReal ContDiff

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ}

/-- The configuration with given parameters of a tree. -/
def treePoints (S : Tree m) (q : Fin m → R3) (v : Fin m) : R3 :=
  S.point q (some v)

theorem contDiff_treePoints {S : Tree m} (hS : S.Valid) : ContDiff ℝ ∞ (treePoints S) :=
  contDiff_pi.2 fun v => S.contDiff_point hS (some v)

theorem point_eq_elim (S : Tree m) (q : Fin m → R3) (a : Option (Fin m)) :
    S.point q a = a.elim 0 (treePoints S q) := by
  cases a with
  | none => exact S.point_none q
  | some v => rfl

theorem injOn_treePoints {S : Tree m} (hS : S.Valid) : InjOn (treePoints S) {q | S.Pos q} :=
  fun q _ q' hq' h => S.eq_of_point_eq hS hq' fun a => by rw [point_eq_elim, point_eq_elim, h]

theorem measurableSet_pos (S : Tree m) : MeasurableSet {q : Fin m → R3 | S.Pos q} := by
  have h : {q : Fin m → R3 | S.Pos q} =
      ⋂ l ∈ {l | S.parent l ≠ none}, {q | 0 < q l (S.face l)} := by
    ext q
    simp [Tree.Pos]
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable _) fun l _ =>
    (isOpen_lt continuous_const (Tree.contDiff_coord l _).continuous).measurableSet

theorem measurableSet_admissible {S : Tree m} (hS : S.Valid) :
    MeasurableSet {q : Fin m → R3 | S.Admissible q} := by
  have h1 : MeasurableSet {q : Fin m → R3 | ∀ l, S.parent l ≠ none →
      q l (S.face l) ≤ 2 ∧ ∀ i, |S.dir q l i| ≤ 1} := by
    refine IsClosed.measurableSet ?_
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      (isClosed_le (Tree.contDiff_coord l _).continuous continuous_const).inter
        (isClosed_iInter fun i => isClosed_le
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (S.contDiff_dir l).continuous).abs
          continuous_const)
  have h2 : MeasurableSet {q : Fin m → R3 | ∀ l, S.parent l ≠ none → ∀ a b, a ≠ b →
      S.root a = S.root b → S.lvl a ≤ S.lvl (some l) → S.lvl b ≤ S.lvl (some l) →
      S.scale q l ≤ ‖S.point q b - S.point q a‖} := by
    refine IsClosed.measurableSet ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun a =>
      isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (S.contDiff_scale l).continuous
        ((S.contDiff_point hS b).continuous.sub (S.contDiff_point hS a).continuous).norm
  exact (measurableSet_pos S).inter (h1.inter h2)

/-- The parameters of a tree with configuration in `K`. -/
def treeSector (S : Tree m) (K : Set (Fin m → R3)) : Set (Fin m → R3) :=
  {q | S.Admissible q ∧ treePoints S q ∈ K}

theorem measurableSet_treeSector {S : Tree m} (hS : S.Valid) {K : Set (Fin m → R3)}
    (hK : MeasurableSet K) : MeasurableSet (treeSector S K) :=
  (measurableSet_admissible hS).inter ((contDiff_treePoints hS).continuous.measurable hK)

/-- The parameters of a tree with configuration in a bounded set are bounded. -/
theorem exists_coordBox_subset (S : Tree m) {K : Set (Fin m → R3)} (hK : Bornology.IsBounded K) :
    ∃ R, 0 < R ∧ ∀ q ∈ treeSector S K, ∀ v i, |q v i| ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨max 2 R, by positivity, fun q ⟨hA, hq⟩ v i => ?_⟩
  rcases hp : S.parent v with _ | a
  · have h1 : q v = treePoints S q v := (S.point_free q hp).symm
    rw [← Real.norm_eq_abs, h1]
    exact (PiLp.norm_apply_le _ i).trans ((norm_le_pi_norm _ v).trans
      ((hR _ hq).trans (le_max_right _ _)))
  · have hv : S.parent v ≠ none := by simp [hp]
    refine le_trans ?_ (le_max_left _ _)
    by_cases hi : i = S.face v
    · rw [hi, abs_of_pos (hA.1 v hv)]
      exact (hA.2.1 v hv).1
    · rw [← S.dir_apply_of_ne q v hi]
      exact ((hA.2.1 v hv).2 i).trans one_le_two

variable {ι : Type*} [DecidableEq ι] (cl : Option (Fin m) → ι)

/-- The trees with the given clusters. -/
def clusterTrees : Set (Tree m) :=
  {S | S.Valid ∧ ∀ a b, S.root a = S.root b ↔ cl a = cl b}

/-- The configurations distinct inside the clusters. -/
def separatedSet : Set (Fin m → R3) :=
  {w | ∀ a b : Option (Fin m), a ≠ b → cl a = cl b → a.elim 0 w ≠ b.elim 0 w}

variable {cl}

/-- **An integral over configurations is at most the sum of the integrals over the sectors.** -/
theorem setLIntegral_le_sum_trees {K : Set (Fin m → R3)} (hK : MeasurableSet K)
    (hdiam : ∀ w ∈ K, ∀ a b : Option (Fin m), cl a = cl b → ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
    (g : (Fin m → R3) → ℝ≥0∞) :
    ∫⁻ w in K ∩ separatedSet cl, g w ≤ ∑' S : clusterTrees cl,
      ∫⁻ q in treeSector S.1 K,
        ENNReal.ofReal |(fderiv ℝ (treePoints S.1) q).det| * g (treePoints S.1 q) := by
  have hcover : K ∩ separatedSet cl ⊆ ⋃ S : clusterTrees cl, treePoints S.1 '' treeSector S.1 K := by
    rintro w ⟨hw, hsep⟩
    obtain ⟨S, hS, hroot, q, hA, hq⟩ := exists_tree w cl fun a b hab hc =>
      ⟨hsep a b hab hc, hdiam w hw a b hc⟩
    refine mem_iUnion.2 ⟨⟨S, hS, hroot⟩, q, ⟨hA, ?_⟩, funext fun v => hq (some v)⟩
    rwa [show treePoints S q = w from funext fun v => hq (some v)]
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans_eq ?_)
  refine tsum_congr fun S => ?_
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_treeSector S.2.1 hK)
    (fun q _ => ((contDiff_treePoints S.2.1).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
    ((injOn_treePoints S.2.1).mono fun q hq => hq.1.1) g

/-- The forms pulled back by a linear map of the configurations. -/
def pullForms (b : Fin m × Fin 3 → (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (L : (Fin m → R3) →L[ℝ] (Fin m → R3)) (h : Fin m × Fin 3) :
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  (b h).bilinearComp ((ContinuousLinearMap.id ℝ ℝ).prodMap L)
    ((ContinuousLinearMap.id ℝ ℝ).prodMap L)

/-- The forms pulled back to the parameters of a tree. -/
def treeForms (S : Tree m) (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (h : Fin m × Fin 3)
    (q : ℝ × (Fin m → R3)) : (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  pullForms (fun h => β h (q.1, treePoints S q.2)) (fderiv ℝ (treePoints S) q.2) h

variable {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)

/-- The flux in the parameters is the Jacobian times the flux. -/
theorem fluxDensity_treeForms (S : Tree m) (t : ℝ) (q : Fin m → R3)
    (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT (treeForms S β) (t, q) (ℓ.comp (fderiv ℝ (treePoints S) q)) =
      (fderiv ℝ (treePoints S) q).det * fluxDensity hp hT β (t, treePoints S q) ℓ := by
  have h := fluxForm_comp hp hT (formsAt β (t, treePoints S q)) (slotBasis m)
    (fderiv ℝ (treePoints S) q : (Fin m → R3) →ₗ[ℝ] (Fin m → R3)) (ℓ : (Fin m → R3) →ₗ[ℝ] ℝ)
  have h' := congrArg (fun f : (Fin m → R3) [⋀^Fin m × Fin 3]→ₗ[ℝ] ℝ => f screenVector) h
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h'
  exact h'

/-- The product on the slots in the parameters is the Jacobian times the product. -/
theorem sliceDensity_treeForms (S : Tree m) (t : ℝ) (q : Fin m → R3) :
    sliceDensity hp hT (treeForms S β) (t, q) =
      (fderiv ℝ (treePoints S) q).det * sliceDensity hp hT β (t, treePoints S q) := by
  set L := fderiv ℝ (treePoints S) q
  set f := (edgeForm hp hT (formsAt β (t, treePoints S q))).compLinearMap
    (LinearMap.inr ℝ ℝ (Fin m → R3)) with hf
  have h : f (⇑L ∘ screenVector) = L.det * f screenVector := by
    conv_lhs => rw [f.eq_smul_basis_det (slotBasis m)]
    rw [AlternatingMap.smul_apply, ← coe_slotBasis,
      show ⇑L ∘ ⇑(slotBasis m) = ⇑(L : (Fin m → R3) →ₗ[ℝ] (Fin m → R3)) ∘ ⇑(slotBasis m) from rfl,
      Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul, mul_comm]
  refine Eq.trans ?_ h
  exact edgeForm_congr hp hT fun k _ a b => rfl

/-- The product on vectors of norm at most one is bounded by the bounds of the forms. -/
theorem abs_edgeForm_le {q : ℝ × (Fin m → R3)} {C : ℝ}
    (hC : ∀ h ∈ T, ∀ u v, |β h q u v| ≤ C * ‖u‖ * ‖v‖)
    (w : Fin m × Fin 3 → ℝ × (Fin m → R3)) (hw : ∀ c, ‖w c‖ ≤ 1) :
    |edgeForm hp hT (formsAt β q) w| ≤
      Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C| ^ T.card := by
  rw [edgeForm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (|C| ^ T.card) fun σ _ => ?_).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ]))
  rw [abs_mul, Finset.abs_prod, show |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e], one_mul]
  refine (Finset.prod_le_prod (fun h _ => abs_nonneg _) fun h hh => ?_).trans_eq
    (Finset.prod_const |C|)
  refine (hC h hh _ _).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_mul, abs_norm, abs_norm, mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mul_le_one₀ (hw _) (norm_nonneg _) (hw _))

theorem norm_screenVector (c : Fin m × Fin 3) : ‖screenVector c‖ = 1 := by
  simp [screenVector, Pi.norm_single]

/-- The flux is bounded by the values of the differential on the slots. -/
theorem abs_fluxDensity_le {q : ℝ × (Fin m → R3)} {C : ℝ}
    (hC : ∀ h ∈ T, ∀ u v, |β h q u v| ≤ C * ‖u‖ * ‖v‖) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    |fluxDensity hp hT β q ℓ| ≤ Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C| ^ T.card *
      ∑ c, |ℓ (screenVector c)| := by
  classical
  rw [fluxDensity, fluxForm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_edgeForm_le hp hT β hC _ fun d => ?_) (abs_nonneg _)
  rcases eq_or_ne d c with rfl | hd
  · simp [Prod.norm_def]
  · simp [Function.update_of_ne hd, Prod.norm_def, norm_screenVector]

/-- The product on the slots is bounded. -/
theorem abs_sliceDensity_le {q : ℝ × (Fin m → R3)} {C : ℝ}
    (hC : ∀ h ∈ T, ∀ u v, |β h q u v| ≤ C * ‖u‖ * ‖v‖) :
    |sliceDensity hp hT β q| ≤ Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C| ^ T.card :=
  abs_edgeForm_le hp hT β hC _ fun c => by simp [Prod.norm_def, norm_screenVector]

end Manifold3.KKT

end
