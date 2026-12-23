import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesOffRims
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions for a spin-c structure

The data of a path of exact fields that are equal to the field of a plug off its handles have a
spin-c structure. For large perturbations the stationary solutions of bounded energy near a
generator of the Floer complex have no zeros off its lines, so the generator belongs to the spin-c
structure.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_vector_eq_smul_of_form_eq`: exact fields with the
  same one-form.
* `SeibergWitten.HeegaardPlug.IsThinning.eventually_mem_spinGenerators`: **solutions for a spin-c
  structure are near its generators**.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Matrix Set SymmetricProductSpace
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Exact fields with the same one-form have the same lines. -/
theorem ExactField.exists_vector_eq_smul_of_form_eq {o : Manifold.Orientation (𝓡 3) Y}
    {F G : ExactField o} (h : G.form = F.form) (y : Y) :
    ∃ k : ℝ, 0 < k ∧ G.vector (G.field y) y = k • F.vector (F.field y) y := by
  set A := frameMatrix F.isFrame G.frame y
  have hG (i) : G.frame i y = ∑ j, A i j • F.frame j y := (sum_frameMatrix_smul ..).symm
  refine ⟨A.det, det_frameMatrix_pos_of_orientation_eq F.isFrame G.isFrame _ y
    ((F.isPositiveFrame.orientation y).trans (G.isPositiveFrame.orientation y).symm), ?_⟩
  have h1 (k : Fin 3) : G.field y k = F.field y ⬝ᵥ (A (k + 1) ⨯₃ A (k + 2)) := by
    rw [G.field_apply, h, hG, hG, F.extDeriv_apply]
  simp only [ExactField.vector, hG, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [h1, det_fin_three, cross_apply, Fin.sum_univ_three, Matrix.vec3_dotProduct]
  fin_cases j <;> simp <;> ring

/-- The zeros of the field of a plug are on the lines of each generator. -/
theorem PlugField.exists_mem_closedLine {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) Y} {ι : S → Y} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) {y : SymmetricProductSpace S g}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {x : Y}
    (hx : F.field x = 0) : ∃ p ∈ points y, x ∈ F.closedLine p := by
  obtain ⟨⟨q, hq, rfl⟩, p, hp, hpq⟩ := hy
  obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff p q).1 hpq
  have hqτ (k) := hp (τ k)
  obtain ⟨i, rfl | rfl⟩ := F.eq_of_field_eq_zero x hx
  · obtain ⟨⟨k, hk⟩, -⟩ := F.mem_closedLine (σ := 1) hq hqτ i
    exact ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hk⟩
  · obtain ⟨-, k, hk⟩ := F.mem_closedLine (σ := 1) hq hqτ i
    exact ⟨_, mem_points_mk.2 ⟨k, rfl⟩, hk⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  [MeasurableSpace Y] [BorelSpace Y] {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L ε : ℝ} {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}

/-- **Solutions for a spin-c structure** are near its generators. -/
theorem IsThinning.eventually_mem_spinGenerators (hF : IsThinning F)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint) (ht : (F 0).HasTime)
    (hcl : (F 0).HasClasses E.upperBody E.lowerBody) (hA : IsShrinking F A) (hε : (F 0).IsFine ε)
    (μ : ℝ) : ∀ᶠ n in atTop, ∀ G : ℝ → ExactField (-o), IsMildPath G →
      (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (G t) L μ) → ∀ N : ExactField (-o),
      (∀ z ∉ A n, ∀ k, N.frame k z = (F n).frame k z) → ∀ Q, IsFieldPath Q N →
      (∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ (W : ℝ → Y → Fin 3 → ℝ) (τ : ℝ → Y → Fin 3 → Fin 3 → ℝ),
      (∀ t, IsVacuumData (G t).isFrame (fun z => (G t).vector (Q.direction z) z) (G t).field (W t)
        (τ t)) → ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
        IsPath (G t).isFrame (fun z => (G t).vector (Q.direction z) z) (G t).field 0 r
          (fun _ => x) →
        VortexLine.energy (G t).isFrame (fun z => (G t).vector (Q.direction z) z)
          (fun z k => (G t).form z fun _ => (G t).frame k z) (W t) x ≤ L →
        ∀ (y : E.Generator) (k : ℕ), (F n).HasLabel Q.direction ε y.1 k x →
          y ∈ E.spinGenerators s := by
  have := AnalyticBridge.finite_generator E
  have := INV.compactSpace_surface E.isDiagram
  choose V hV hyV hrV hVs using fun y : E.Generator =>
    hcl.exists_isOpen_mem_spinGenerators (s := s) hz y
  have h0 (y : E.Generator) (x : Y) (hx : (F 0).field x = 0) : x ∈ V y := by
    obtain ⟨p, hp, hxp⟩ := (F 0).exists_mem_closedLine ⟨y.2.2, y.2.1⟩ hx
    exact hyV y p hp hxp
  filter_upwards [eventually_all.2 fun y =>
    hF.eventually_exists_mem_outside hD ht hA (hV y) (h0 y) (hrV y)]
    with n hn G hG hGv N hN Q hQ hQ1 hs W τ hW
  have hεn : (F n).IsFine ε := (hF.isFine_iff n).2 hε
  obtain ⟨R₀, hR₀⟩ := (F n).exists_abs_energy_sub_le_of_hasLabel hD hG hGv
    Q.contMDiff_direction hQ1 hW hεn one_pos L
  choose R hR using fun (y : E.Generator) (k : ℕ) => (F n).exists_forall_alphaPart_ne_zero hD
    hG hGv Q.contMDiff_direction hQ1 hW hεn ⟨y.2.2, y.2.1⟩ (hV y) (fun p hp => by
      rw [PlugField.closedLine, hF.page_eq]
      exact hyV y p hp) (fun z hz hz1 => (hn y z hz hz1).imp_right fun h => h.imp_right
        fun h s hs => h (G s) fun x hx => ⟨(hGv s hs).frame_eq x hx, (hGv s hs).field_eq hx⟩) k
  let K (y : E.Generator) : ℕ := ⌈L + (E.genus + 1 - 1 : ℕ) * μ + 1 - (F n).action y.1⌉₊
  obtain ⟨R₁, hR₁⟩ := (finite_iUnion fun y => (finite_Iic (K y)).image (R y)).bddAbove
  refine ⟨max R₀ R₁, fun t ht r hr x hx hE y k hL => ?_⟩
  have hk : k ≤ K y := by
    have h1 := (abs_le.1 (hR₀ t ht r (le_of_max_le_left hr) x hx hE y.1 ⟨y.2.2, y.2.1⟩ k hL)).1
    exact Nat.cast_le.1 ((by linarith : (k : ℝ) ≤ _).trans (Nat.le_ceil _))
  have hne := hR y k t ht r ((hR₁ (mem_iUnion.2 ⟨y, k, hk, rfl⟩)).trans (le_of_max_le_right hr)) x
    hx hE hL
  have hdir := ExactField.direction_eq (G := G t) hQ1
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, Quaternion ℝ) ∞ fun z =>
      alphaPart ((F n).field z) (Q.direction z) (x.2 z) :=
    ((isSmoothFunctionFamily_alphaPath (hdir.symm ▸ Q.contMDiff_direction) (F n).contMDiff
      hx.smooth).contMDiff 0).congr fun z => by rw [alphaPath, hdir]
  refine hVs y N Q hQ hs (F n).field {z | z ∉ A n ∧ alphaPart ((F n).field z) (Q.direction z)
    (x.2 z) ≠ 0} _ (F n).contMDiff (fun z hz => ?_) ⟨(hA.isClosed n).isOpen_compl.inter
      (isOpen_ne_fun hσ.continuous continuous_const), hσ.contMDiffOn, fun z hz => hz.2,
        fun z hz => ?_⟩ fun z hz => ?_
  · rw [← hF.winding_eq n] at hz
    exact ⟨(hn y z hz.1 hz.2).1, hne z hz.1 hz.2⟩
  · have h1 : (F n).field z ⬝ᵥ (F n).field z = 1 :=
      (F n).dotProduct_self z fun h => hz.1 (interior_subset (hA.handles_subset n h))
    rw [ExactField.direction_eq hQ1, h1, Real.sqrt_one, one_smul]
    exact imQ_mul_alphaPart h1 (hQ1 z)
  · obtain ⟨k, hk, h⟩ := ExactField.exists_vector_eq_smul_of_form_eq (hF.form_eq n) z
    refine ⟨k, hk, Eq.trans ?_ h⟩
    simp only [ExactField.vector, hN z hz.1]

end SeibergWitten.HeegaardPlug
