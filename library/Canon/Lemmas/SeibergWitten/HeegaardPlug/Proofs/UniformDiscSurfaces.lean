/-
The uniform surfaces of the rigid discs of a generic Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.CleanMultiplicity
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFieldsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformDisc

/-!
# The uniform surfaces of the rigid discs

For all fine fields there is a moving field that follows a given regular holomorphic disc. Its
surface is rigid, with bounds that do not depend on the height of the barriers on the handles. The
discs of index one of a generic diagram are regular.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_exists_uniformSurface_of_regularDisc`: regular discs.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_uniformSurface`: rigid discs.
-/

open Filter FloerAnalysis FloerAnalysis.Duality FloerAnalysis.GenericCurves
open HeegaardFloer Manifold Metric Set
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rigid discs** of a generic diagram are regular. -/
private theorem IsRigidDisc.nonempty_regularDisc (hE : IsGenericDiagram E) (hp : 2 < p)
    (hp' : p ≠ ⊤) {x y : E.SymProduct} {i : ℤ} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsRigidDisc E.upper E.lower E.basepoint x y i u) :
    Nonempty (RegularDisc p E.upper E.lower E.basepoint x y u 1) := by
  have : IsManifold 𝓘(ℂ, Fin (E.genus + 1 - 1) → ℂ) 1 E.SymProduct :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨hl, hup, hc⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hw, hJ, hμ, -⟩ := hu
  obtain ⟨D⟩ := hE.nonempty_regularDisc hp hp' (isWhitneyDisk_halfTurn hw)
    (isHolomorphicDisk_halfTurn (fun _ _ => rfl) hJ)
    (hasMaslovIndex_halfTurn SymmetricProductSpace.mk_eq_mk_iff hup hl (crosses_symm hc) hw hμ)
  obtain ⟨D'⟩ := D.nonempty_halfTurn
  exact ⟨halfTurn_halfTurn u ▸ D'⟩

/-- **Constant discs** of a generic diagram are regular, with the upper circles first. -/
private theorem IsGenericDiagram.nonempty_regularDisc_upper (hE : IsGenericDiagram E) (hp : 2 < p)
    (hp' : p ≠ ⊤) {x : E.SymProduct}
    (hx : x ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper)) :
    Nonempty (RegularDisc p E.upper E.lower E.basepoint x x (.const _ x) 0) := by
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const hp hp' hx
  exact D.nonempty_halfTurn

variable [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF hcl hv hwind hw hA hx'

/-- **The surfaces of a regular disc** exist for all fine fields. Their bounds do not depend on the
height of the barriers. -/
theorem exists_holds_exists_uniformSurface_of_regularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : E.spinGenerators s} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)} {m : ℕ}
    (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u m) {i : ℤ}
    (hi : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, D.isWhitneyDisk⟩) i) {δ₁ η₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁) : ∃ (j : ℕ)
      (H : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
      (κ ℓ : ℝ) (C : ℕ → ℝ) (e : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ × ℝ → ℂ)
      (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ),
      j = i ∧ D.AreClocks H ∧ 0 < κ ∧ 0 < ℓ ∧
      (∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j) ∧ ∀ s, ∀ r ∈ Ico 0 ℓ, P j (e j (s, r)) ∈
        SymmetricProductSpace.points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) ∧
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) ∧ AreLiftedEnds P (x' x) y' ∧
      HoldsWithScale F w A P ν ε δ fun {n d H' _ _} s' η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → (∃ G₂, N.IsStill η y' G₂) ∧ ∃ v,
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
          (∀ y, v y ≠ 0) ∧ direction N.isFrame v = Q.direction ∧
          (v = fun y => N.vector (Q.direction y) y) ∧
          ∀ G₂, N.IsStill η y' G₂ → ∀ k : ℕ, (k + j : ℕ) < T →
            ∃ R : N.RigidSurface (K d H'.stretch H'.radius) κ ℓ C η
              (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + j) m δ₁ η₁,
                R.HasClocks H ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
                  (fun _ => k) (fun _ => k) (fun _ => k + j) (fun _ => (F n).short.rotation 0)
                  R.ends (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight
                  R.test ∧ R.IsUniform s' e := by
  have : CompactSpace E.Surface := by
    have h := E.isDiagram.complexStructure
    refine ⟨h.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, h.range_eq]
    exact (h.isHeegaardSplitting.isClosed_fst.inter h.isHeegaardSplitting.isClosed_snd).isCompact
  obtain ⟨Dx⟩ := hE.nonempty_regularDisc_upper hp hp' x.1.2
  obtain ⟨Dy⟩ := hE.nonempty_regularDisc_upper hp hp' y.1.2
  rw [← hz] at Dx Dy
  obtain ⟨H, hH, κ, ℓ, C, e, y', K, hκ, hℓ, he, hy', hxy, h⟩ :=
    exists_uniformSurface hD hF hcl hv hwind hA hw D Dx Dy (hx' x) hδ₁ hη₁
  have h' := hA.holds_isStill hD hw (J := Unit) (x := fun _ => y.1.1) (x' := fun _ => y')
    (fun _ => ⟨y.1.2.2, y.1.2.1⟩) fun _ => hy'
  refine ⟨{ζ ∈ verticalStrip 0 1 | c.symm 0 ∈
    SymmetricProductSpace.points (stripForm u (ζ.re, ζ.im))}.ncard, H, κ, ℓ, C, e, y', K,
    ?_, hH, hκ, hℓ, he, hy', hxy, (h.and h'.holdsWithScale).mono ?_⟩
  · have h1 (i) : c.symm 0 ∉ range (E.upper i) := fun h =>
      disjoint_left.1 (hD.disjoint_lower i) h ⟨0, by simp, rfl⟩
    have h2 (i) : c.symm 0 ∉ range (E.lower i) := fun h =>
      disjoint_left.1 (hD.disjoint_upper i) h ⟨0, by simp, rfl⟩
    exact (eq_ncard_of_hasClassMultiplicity D.isWhitneyDisk D.isHolomorphicDisk
      (by simpa [Manifold3.circleSet] using h1) (by simpa [Manifold3.circleSet] using h2)
      D.isCleanAt hi).symm
  · intro n d H' μ B s' η N ⟨h1, h2⟩ G G₀ Q hG hQs
    obtain ⟨t, hv, ht, hts⟩ := hG.isFieldPath.exists_isGeneratorSpinClass hQs x.2
    have hd : direction N.isFrame (fun y => G₀.vector (Q.direction y) y) = Q.direction := by
      simp only [ExactField.vector, hG.frame_eq]
      refine funext fun y => (N.direction_vector Q.direction y).trans ?_
      have h3 : ∑ j, Q.direction y j ^ 2 = 1 := by
        simpa only [dotProduct, sq] using hG.isFitting.dotProduct_self y
      rw [h3, Real.sqrt_one, inv_one, one_smul]
    have h4 := ContMDiff.sum_section (s := Finset.univ) fun k _ =>
      (contMDiff_pi_space.1 Q.contMDiff_direction k).smul_section
        (contMDiff_totalSpace_of_isLocalFrameOn G₀.isFrame k)
    refine ⟨h2.imp' (· ()) fun _ h => h (), _, h4, hv.2.1, hd,
      by simp only [ExactField.vector, hG.frame_eq]; rfl, fun G₂ hG₂ =>
        h1 h4 hv.2.1 (hd.symm ▸ hG.isFitting) (fun t' ht' => ?_) _ _ (hG.isStill x) hG₂⟩
    obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff t t').1 (ht.trans ht'.symm)
    exact hz ▸ SpinClass.isGeneratorSpinClass_comp_perm τ hts

/-- **The surfaces of a rigid disc** exist for all fine fields, with bounds as before. -/
theorem exists_holds_exists_uniformSurface (hp : 2 < p) (hp' : p ≠ ⊤) {x y : E.spinGenerators s}
    {i : ℤ} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i u) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hη₁ : 0 < η₁) : ∃ (j : ℕ) (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
      (H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
      (κ ℓ : ℝ) (C : ℕ → ℝ) (e : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ × ℝ → ℂ)
      (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ),
      j = i ∧ D.AreClocks H ∧ 0 < κ ∧ 0 < ℓ ∧
      (∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j) ∧ ∀ s, ∀ r ∈ Ico 0 ℓ, P j (e j (s, r)) ∈
        SymmetricProductSpace.points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) ∧
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) ∧ AreLiftedEnds P (x' x) y' ∧
      HoldsWithScale F w A P ν ε δ fun {n d H' _ _} s' η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → (∃ G₂, N.IsStill η y' G₂) ∧ ∃ v,
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
          (∀ y, v y ≠ 0) ∧ direction N.isFrame v = Q.direction ∧
          (v = fun y => N.vector (Q.direction y) y) ∧
          ∀ G₂, N.IsStill η y' G₂ → ∀ k : ℕ, (k + j : ℕ) < T →
            ∃ R : N.RigidSurface (K d H'.stretch H'.radius) κ ℓ C η
              (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + j) 1 δ₁ η₁,
                R.HasClocks H ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
                  (fun _ => k) (fun _ => k) (fun _ => k + j) (fun _ => (F n).short.rotation 0)
                  R.ends (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight
                  R.test ∧ R.IsUniform s' e := by
  obtain ⟨D⟩ := hu.nonempty_regularDisc hE hp hp'
  obtain ⟨_, -, -, hi⟩ := hu
  rw [← hz] at D hi
  obtain ⟨j, H, κ, ℓ, C, e, y', K, h⟩ := exists_holds_exists_uniformSurface_of_regularDisc hE hD hz
    hF hcl hv hwind hw hA hx' hp hp' D hi hδ₁ hη₁
  exact ⟨j, D, H, κ, ℓ, C, e, y', K, h⟩

end SeibergWitten.HeegaardPlug
