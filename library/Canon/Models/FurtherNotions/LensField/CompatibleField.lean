/-
Compatible gradient-like fields on the diagrams of genus one of the lens spaces `L(p, 1)`.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.Diagrams
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Models.FurtherNotions.LensField.FoldedSphere
import Canon.Models.FurtherNotions.LensField.LensFold

/-!
# Compatible fields on the lens spaces `L(p, 1)`

The projection of the three-sphere onto the lens space `L(p, 1)` has the orbits of the diagonal
action of the `p`-th roots of unity as its fibres.  So near each of the two core circles the lens
space is a copy of a part of the three-sphere, and the Clifford field seen through both copies is
compatible with the Heegaard torus and the standard circles.

## Main results

* `FurtherNotions.LensField.exists_isCompatibleField`: the field.
* `FurtherNotions.LensField.exists_isCompatibleField_lensDiagram`: the field for the diagram with
  analytic data.
* `FurtherNotions.LensField.exists_mem_spinGenerators_lensDiagram`: every generator of this diagram
  belongs to a structure.
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold FloerAnalysis FloerAnalysis.CliffordGradient Manifold3
open FloerAnalysis.LensDiagram
open HeegaardFloer.IsGeneratorSpinClass (IsCompatibleField)
open HeegaardFloer.LensTorus (sphereTorusPoint)
open Lasagna.SphereSquare (complexCoords unitPoint)

noncomputable section

namespace FurtherNotions.LensField

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} {p : ℕ}

section Fold

variable {F : S3 → M} (hF : ∀ y y' : S3, F y = F y' ↔ ∃ ζ : Circle, ζ ^ p = 1 ∧
  complexCoords (y' : E4) = (ζ * (complexCoords (y : E4)).1, ζ * (complexCoords (y : E4)).2))

include hF

/-- A turn of the coordinates whose fibres are the orbits of the roots of unity. -/
private theorem isFold_of_orbits {U : Set ℝ} {D : Set (ℂ × ℂ)} {T : ℂ × ℂ → ℂ × ℂ} (hT : IsTurn D T)
    (hD : ∀ y : S3, normFst y ∈ U → complexCoords (y : E4) ∈ D)
    (hfib : ∀ w ∈ D, ∀ w' ∈ D, T w = T w' ↔ ∃ ζ : Circle, ζ ^ p = 1 ∧
      w' = ((ζ : ℂ) * w.1, (ζ : ℂ) * w.2)) (hs : ∀ z ∈ D, ∃ w ∈ D, T w = z) : IsFold F U D T where
  isTurn := hT
  mem := hD
  eq_iff y y' hy hy' := by
    rw [hF, ← hfib _ (hD y hy) _ (hD y' hy'), Subtype.ext_iff, hT.coe_turnMap (hD y hy),
      hT.coe_turnMap (hD y' hy'), complexCoords.symm.injective.eq_iff]
  exists_eq x hx := by
    obtain ⟨w, hw, hwx⟩ := hs _ (hD x hx)
    have h1 : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 := by
      rw [← hT.norm_fst w hw, ← hT.norm_snd w hw, hwx, norm_sq_add_norm_sq]
    have h2 : complexCoords (unitPoint w : E4) = w := by
      rw [coe_unitPoint h1, complexCoords.apply_symm_apply]
    exact ⟨unitPoint w, h2.symm ▸ hw, by rw [turnMap, h2, hwx, unitPoint_complexCoords]⟩

/-- The fold near the circle where the first coordinate vanishes. -/
private theorem isFold_fst (hp : p ≠ 0) (c : Circle) :
    IsFold F (Iio (11 / 20)) {w | w.2 ≠ 0} (fold p c) := by
  refine isFold_of_orbits hF (isTurn_fold hp) (fun y hy h => ?_)
    (fun w hw w' hw' => fold_eq_iff hw hw') fun z hz => exists_fold_eq hp hz
  have h1 := normSnd_eq_norm_sq (y : E4)
  have h2 : normFst (y : E4) < 11 / 20 := hy
  rw [h, norm_zero] at h1
  linarith [normFst_add_normSnd y]

/-- The fold near the circle where the second coordinate vanishes. -/
private theorem isFold_snd (hp : p ≠ 0) (c : Circle) : IsFold F (Ioi (9 / 20))
    (Prod.swap ⁻¹' {w | w.2 ≠ 0}) (Prod.swap ∘ fold p c ∘ Prod.swap) := by
  refine isFold_of_orbits hF (isTurn_fold hp).swap (fun y hy h => ?_)
    (fun w hw w' hw' => ?_) fun z hz => ?_
  · have h1 := normFst_eq_norm_sq (y : E4)
    have h2 : 9 / 20 < normFst (y : E4) := hy
    have h3 : (complexCoords (y : E4)).1 = 0 := h
    rw [h3, norm_zero] at h1
    linarith
  · refine Prod.swap_injective.eq_iff.trans ((fold_eq_iff hw hw').trans (exists_congr fun ζ =>
      and_congr_right fun _ => ?_))
    rw [← Prod.swap_injective.eq_iff]
    rfl
  · obtain ⟨w, hw, hwz⟩ := exists_fold_eq (c := c) hp hz
    exact ⟨w.swap, hw, by rw [Function.comp_apply, Function.comp_apply, Prod.swap_swap, hwz,
      Prod.swap_swap]⟩

end Fold

/-- The direction of a coordinate of a point of the Clifford torus. -/
private theorem normalize_div (c : Circle) :
    NormedSpace.normalize ((c : ℂ) / (√2 : ℝ)) = c := by
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul,
    NormedSpace.normalize_smul_of_pos (by positivity),
    NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe c)]

/-- The points of the Clifford torus that go to the negative half-line. -/
private theorem fold_torusPoint_iff (c₁ c₂ a : Circle) :
    (fold p a ((c₁ : ℂ) / (√2 : ℝ), (c₂ : ℂ) / (√2 : ℝ))).2.im = 0 ∧
      (fold p a ((c₁ : ℂ) / (√2 : ℝ), (c₂ : ℂ) / (√2 : ℝ))).2.re < 0 ↔
        ∃ ζ : Circle, ζ ^ p = 1 ∧ ζ * c₂ = a := by
  rw [fold_snd_neg_iff (div_ne_zero (Circle.coe_ne_zero c₂)
    (Complex.ofReal_ne_zero.2 (by positivity)))]
  refine exists_congr fun ζ => and_congr_right fun _ => ?_
  rw [normalize_div, ← Circle.coe_mul, Circle.coe_inj]

/-- The points of the Clifford torus in complex coordinates. -/
private theorem exists_torusPoint {y : S3} (hy : normFst (y : E4) = 1 / 2) :
    ∃ c₁ c₂ : Circle, coordSphere (sphereTorusPoint c₁ c₂) = y := by
  have h1 := normFst_eq_norm_sq (y : E4)
  have h2 := normSnd_eq_norm_sq (y : E4)
  have h3 := normFst_add_normSnd y
  have key : ∀ z : ℂ, ‖z‖ ^ 2 = 1 / 2 → ∃ c : Circle, (c : ℂ) / (√2 : ℝ) = z := fun z hz => by
    refine ⟨⟨(√2 : ℝ) * z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_mul, mul_pow, hz, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
      norm_num
    · exact mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.2 (by positivity))
  obtain ⟨c₁, hc₁⟩ := key (complexCoords (y : E4)).1 (by linarith)
  obtain ⟨c₂, hc₂⟩ := key (complexCoords (y : E4)).2 (by linarith)
  exact ⟨c₁, c₂, (Equiv.eq_symm_apply coordSphere.toEquiv).1 (ComplexSphere.ext hc₁ hc₂)⟩

section Lens

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (h : IsLensSpaceProjection (𝓡 3) p 1 f)
  (hp : 0 < p)

include h hp

/-- The fibres of the projection in real coordinates. -/
private theorem apply_eq_iff (y y' : S3) :
    (f ∘ coordSphere.symm) y = (f ∘ coordSphere.symm) y' ↔ ∃ ζ : Circle, ζ ^ p = 1 ∧
      complexCoords (y' : E4) =
        (ζ * (complexCoords (y : E4)).1, ζ * (complexCoords (y : E4)).2) := by
  rw [Function.comp_apply, Function.comp_apply, h.eq_iff_exists_zpow]
  constructor
  · rintro ⟨k, h0, h1⟩
    refine ⟨Circle.exp (2 * Real.pi / p) ^ k, ?_, Prod.ext h0 (by rw [one_mul] at h1; exact h1)⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
      (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne').pow_eq_one, one_zpow]
  · rintro ⟨ζ, hζ, hy⟩
    obtain ⟨k, rfl⟩ := Circle.exists_zpow_exp_two_pi_div_eq hp.ne' hζ
    exact ⟨k, congrArg Prod.fst hy, by rw [one_mul]; exact congrArg Prod.snd hy⟩

/-- The fibres of the projection on the Clifford torus. -/
private theorem apply_torusPoint_eq_iff (c₁ c₂ d₁ d₂ : Circle) :
    f (sphereTorusPoint c₁ c₂) = f (sphereTorusPoint d₁ d₂) ↔
      ∃ ζ : Circle, ζ ^ p = 1 ∧ ζ * c₁ = d₁ ∧ ζ * c₂ = d₂ := by
  have h1 := apply_eq_iff h hp (coordSphere (sphereTorusPoint c₁ c₂))
    (coordSphere (sphereTorusPoint d₁ d₂))
  have hs : ∀ x, (f ∘ coordSphere.symm) (coordSphere x) = f x := fun x =>
    congrArg f (coordSphere.toEquiv.symm_apply_apply x)
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [hs, hs] at h1
  refine h1.trans (exists_congr fun ζ => and_congr_right fun _ => ?_)
  have h3 : ∀ c d : Circle, (d : ℂ) / (√2 : ℝ) = ζ * ((c : ℂ) / (√2 : ℝ)) ↔ ζ * c = d :=
    fun c d => by
      rw [← mul_div_assoc, div_left_inj' h2, ← Circle.coe_mul, Circle.coe_inj, eq_comm]
  rw [← h3, ← h3]
  exact Prod.ext_iff

/-- **A compatible field on the lens space** `L(p, 1)` for any two circles of its Heegaard torus
that are the images of circles of the two families of the Clifford torus. -/
theorem exists_isCompatibleField {α β : Fin 1 → Circle → M} {a b : Circle}
    (hα : range (α 0) = range fun u => f (sphereTorusPoint u a))
    (hβ : range (β 0) = range fun u => f (sphereTorusPoint b u)) :
    ∃ w, IsCompatibleField (lowerBody f) (upperBody f) α β w := by
  have := h.compactSpace
  have := h.t2Space hp
  have hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ coordSphere.symm) := fun y =>
    (coordSphere.symm.isLocalDiffeomorph y).comp (𝓡 3) M (h.1 _)
  have hs : Function.Surjective (f ∘ coordSphere.symm) :=
    h.2.1.comp coordSphere.symm.toEquiv.surjective
  have h₁ := isFold_fst (apply_eq_iff h hp) hp.ne' a
  have h₂ := isFold_snd (apply_eq_iff h hp) hp.ne' b
  obtain ⟨P, k₁, k₂, w, hg, hP, hk₁, hk₂⟩ := exists_isGlued hF hs (fun y y' hy => by
    obtain ⟨ζ, -, hζ⟩ := (apply_eq_iff h hp y y').1 hy
    rw [normFst_eq_norm_sq, normFst_eq_norm_sq, hζ, norm_mul, Circle.norm_coe, one_mul]) h₁ h₂
  have hlow : lowerBody f = {q | P q ≤ 1 / 2} := by
    ext q
    obtain ⟨y, rfl⟩ := hs q
    have h1 := norm_sq_add_norm_sq y
    rw [mem_ofPred_eq, hP, normFst_eq_norm_sq]
    refine (mem_lowerBody_iff h _).trans ?_
    show ‖(complexCoords (y : E4)).1‖ ≤ ‖(complexCoords (y : E4)).2‖ ↔ _
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor <;> intro _ <;> linarith
  have hupp : upperBody f = {q | 1 / 2 ≤ P q} := by
    ext q
    obtain ⟨y, rfl⟩ := hs q
    have h1 := norm_sq_add_norm_sq y
    rw [mem_ofPred_eq, hP, normFst_eq_norm_sq]
    refine (mem_upperBody_iff h _).trans ?_
    show ‖(complexCoords (y : E4)).2‖ ≤ ‖(complexCoords (y : E4)).1‖ ↔ _
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor <;> intro _ <;> linarith
  have hF : ∀ c₁ c₂, f (sphereTorusPoint c₁ c₂) =
      (f ∘ coordSphere.symm) (coordSphere (sphereTorusPoint c₁ c₂)) := fun c₁ c₂ =>
    congrArg f (coordSphere.toEquiv.symm_apply_apply _).symm
  have hn : ∀ c₁ c₂, normFst (coordSphere (sphereTorusPoint c₁ c₂) : E4) = 1 / 2 := fun c₁ c₂ => by
    rw [normFst_eq_norm_sq]
    show ‖(c₁ : ℂ) / (√2 : ℝ)‖ ^ 2 = 1 / 2
    rw [norm_div, div_pow, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two, one_pow]
  have hlt : ∀ c₁ c₂, normFst (coordSphere (sphereTorusPoint c₁ c₂) : E4) < 11 / 20 :=
    fun c₁ c₂ => by norm_num [hn]
  have hgt : ∀ c₁ c₂, 9 / 20 < normFst (coordSphere (sphereTorusPoint c₁ c₂) : E4) :=
    fun c₁ c₂ => by norm_num [hn]
  rw [hlow, hupp]
  refine ⟨w, hg.isCompatibleField ?_ ?_⟩
  · have hk : ∀ c₁ c₂, k₁ (f (sphereTorusPoint c₁ c₂)) ∈ lowerPoints ↔
        ∃ ζ : Circle, ζ ^ p = 1 ∧ ζ * c₂ = a := fun c₁ c₂ => by
      rw [hF, hk₁ _ (hlt c₁ c₂), h₁.isTurn.mem_lowerPoints_iff (h₁.mem _ (hlt c₁ c₂)) (hn c₁ c₂)]
      exact fold_torusPoint_iff c₁ c₂ a
    rw [hα]
    refine Subset.antisymm ?_ fun q ⟨hq, hq'⟩ => ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨(congrArg P (hF u a)).trans ((hP _).trans (hn u a)),
        (hk u a).2 ⟨1, one_pow p, one_mul a⟩⟩
    · obtain ⟨y, rfl⟩ := hs q
      obtain ⟨c₁, c₂, rfl⟩ := exists_torusPoint ((hP y).symm.trans hq)
      rw [← hF] at hq' ⊢
      obtain ⟨ζ, hζ, hc⟩ := (hk c₁ c₂).1 hq'
      exact ⟨ζ * c₁, ((apply_torusPoint_eq_iff h hp _ _ _ _).2 ⟨ζ, hζ, rfl, hc⟩).symm⟩
  · have hk : ∀ c₁ c₂, k₂ (f (sphereTorusPoint c₁ c₂)) ∈ upperPoints ↔
        ∃ ζ : Circle, ζ ^ p = 1 ∧ ζ * c₁ = b := fun c₁ c₂ => by
      rw [hF, hk₂ _ (hgt c₁ c₂), h₂.isTurn.mem_upperPoints_iff (h₂.mem _ (hgt c₁ c₂)) (hn c₁ c₂)]
      exact fold_torusPoint_iff c₂ c₁ b
    rw [hβ]
    refine Subset.antisymm ?_ fun q ⟨hq, hq'⟩ => ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨(congrArg P (hF b u)).trans ((hP _).trans (hn b u)),
        (hk b u).2 ⟨1, one_pow p, one_mul b⟩⟩
    · obtain ⟨y, rfl⟩ := hs q
      obtain ⟨c₁, c₂, rfl⟩ := exists_torusPoint ((hP y).symm.trans hq)
      rw [← hF] at hq' ⊢
      obtain ⟨ζ, hζ, hc⟩ := (hk c₁ c₂).1 hq'
      exact ⟨ζ * c₂, ((apply_torusPoint_eq_iff h hp _ _ _ _).2 ⟨ζ, hζ, hc, rfl⟩).symm⟩

end Lens

/-! ### The diagram with analytic data -/

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
  {o : Manifold.Orientation (𝓡 3) M} (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
  (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))

/-- **A compatible field for the diagram of the lens space** `L(p, 1)`. -/
theorem exists_isCompatibleField_lensDiagram : ∃ w,
    IsCompatibleField (lensDiagram h hp ho).lowerBody (lensDiagram h hp ho).upperBody
      (fun i => (lensDiagram h hp ho).inclusion ∘ (lensDiagram h hp ho).lower i)
      (fun i => (lensDiagram h hp ho).inclusion ∘ (lensDiagram h hp ho).upper i) w :=
  have hK := isPlaneCollar_lensMap (s := 1) h hp rfl ho
  exists_isCompatibleField h hp (range_curveA hK 0) (range_curveC hp rfl hK (by simp) 0)

/-- **Every generator** of the diagram of the lens space `L(p, 1)` belongs to a structure. -/
theorem exists_mem_spinGenerators_lensDiagram (x : (lensDiagram h hp ho).Generator) :
    ∃ s, x ∈ (lensDiagram h hp ho).spinGenerators s := by
  have := h.compactSpace
  obtain ⟨w, hw⟩ := exists_isCompatibleField_lensDiagram h hp ho
  exact SpinClass.exists_mem_spinGenerators _ hw x

end Diagram

end FurtherNotions.LensField

end
