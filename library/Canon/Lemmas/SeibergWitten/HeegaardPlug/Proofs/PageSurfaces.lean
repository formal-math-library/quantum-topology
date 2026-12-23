/-
The surfaces of pages outside a plug, for all fine fields.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformPage

/-!
# The surface of a generator and a page

A still field leads the lines of a generator of a Heegaard diagram to the handles of a plug. They
form a surface together with a page outside the plug. For all fine fields the linearised
Seiberg-Witten equation can be solved along this surface, with a bound that is the same for all
heights of the barriers.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_isPage`: the surface exists.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.HasEnds.exists_isVariant`: the ends of a
  surface, as the existence of exact solutions near it reads them.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The ends of a rigid surface**, as the existence of exact solutions near it reads them. -/
theorem AlignedField.RigidSurface.HasEnds.exists_isVariant {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
    {σ₀ : Option ℂ} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀} (h : R.HasEnds y)
    (hx : x ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)))
    (hy : y ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j))) :
    ∃ G₁' G₂' : ExactField o, (G₁'.frame = N.frame ∧ G₁'.field = G₁.field) ∧
      (G₂'.frame = N.frame ∧ G₂'.field = G₂.field) ∧
      ∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction N.isFrame u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s := by
  obtain ⟨G₁', h1, h2, h3, h4⟩ := h 0
  obtain ⟨G₂', h1', h2', h3', h4'⟩ := h 1
  refine ⟨G₁', G₂', ⟨h1, h2⟩, ⟨h1', h2'⟩, ?_⟩
  rintro p (rfl | rfl)
  exacts [⟨h3, hx, h4⟩, ⟨h3', hy, h4'⟩]

/-- **The surface of a generator and a page** exists for all fine fields, with a bound that does not
depend on the height of the barriers. -/
theorem exists_holds_isPage {δ₀ η₀ : ℝ} (hδ₀ : 0 < δ₀) (hη₀ : 0 < η₀) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {E : HeegaardFloer.AnalyticDiagram o}
    {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
    {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
    {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
    {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₁ : ℝ}
    (hA : IsAligning F w A P ν ε δ δ₁)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (x : E.spinGenerators s) (X : (F 0).PageDisc) :
    ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ {O' : Set (ℝ × Y)} (Z : X.Clocks O'), O' ⊆ O →
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        HoldsWithScale F w A P ν ε δ fun {_ h H μ B} sc η N => 0 < μ ∧ H.core < B ∧
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
            (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ k : ℕ, (k + 1 : ℕ) < T →
            ∃ (δ₁ η₁ : ℝ) (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x.1.1)
                (fun y => N.vector (m y) y) (G x) (G x) x.1.1 k (k + 1) 2 δ₁ η₁ (some X.time)),
              δ₁ ≤ δ₀ ∧ η₁ ≤ η₀ ∧ R.IsPage (x' x) Z ∧ R.HasEnds x.1.1 ∧
                R.IsUniform sc fun j _ => x' x j := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  have hX : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith [hD.lt]
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  obtain ⟨O, hO, hsurf⟩ := exists_uniformPage hD hF hcl hv hwind hA hw D (hx' x) hδ₀ hη₀ hX
    (X.place 0)
  have h0 : ((0 : ℝ), X.point 0) = (F 0).backMap (2 + I * X.time, X.place 0) := by
    rw [← (F 0).planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  refine ⟨O, h0 ▸ hO, fun {O'} Z hO' => ?_⟩
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hsurf⟩ := hsurf (b₀ := fun i => (Z.weight i.castSucc).1)
    (f := fun i => Z.factor i.castSucc) (f₀ := Z.primitive)
    (fun i => ⟨(Z.weight i.castSucc).2.1, (Z.weight i.castSucc).2.2, Z.contMDiff_factor _,
      (Z.prod_subset _).trans hO', Z.isPlaneTest _⟩) Z.contMDiff_primitive Z.linearIndependent
  have hends := hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ (hx' x)
    (hx' x) hm hm1
  rw [show (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) x.1.1) (ζ.re, ζ.im)) =
    fun _ => x.1.1 from funext fun ζ => by simp [stripForm, diskExtension]] at hends
  refine ⟨κ, ℓ, C, K, hκ, hℓ, ((hsurf.and hends.holdsWithScale).and
    (hA.holds_exists_page_eq hF hD hw hx (hx' x)).holdsWithScale).mono
      fun {n d H μ B} sc η N ⟨⟨hsurf, hends⟩, hd, hμ, hB, _⟩ => ⟨hμ, ?_, ?_⟩⟩
  · linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  intro G G₀ Q hG hQm hs k hk
  -- the spin-c structure
  let u (y : Y) : TangentSpace (𝓡 3) y := N.vector (m y) y
  have hus := N.contMDiff_vector_comp hm
  have hu0 := N.vector_ne_zero hm1
  have hdir : direction N.isFrame u = m := ExactField.direction_eq_of_frame_eq _ rfl hm1
  have hclass (t) (ht : SymmetricProductSpace.mk t = x.1.1) :
      IsGeneratorSpinClass E.upperBody E.lowerBody (fun i => E.inclusion ∘ E.upper i)
        (fun i => E.inclusion ∘ E.lower i) (E.inclusion (c.symm 0)) (E.inclusion ∘ t)
          (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hus hu0)) := by
    obtain ⟨t₀, hu, h1, h2⟩ := hG.isFieldPath.exists_isGeneratorSpinClass hs x.2
    have h3 : (fun z => G₀.vector (Q.direction z) z) = u := funext fun z => by
      rw [hQm, ExactField.vector, hG.frame_eq]
      rfl
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff t₀ t).1 (h1.trans ht.symm)
    simp only [h3] at h2
    rw [hz]
    exact SpinClass.isGeneratorSpinClass_comp_perm τ h2
  obtain ⟨R, hRG, hRc, hRb, hRt, hR, hRu⟩ :=
    hsurf hus hu0 (by rw [hdir, ← hQm]; exact hG.isFitting) hclass (G x) (hG.isStill x) k hk
  exact ⟨_, _, R, le_rfl, le_rfl, ⟨hRG, hRc, hRb, hRt, hR⟩,
    hends R hdir (hG.isStill x) (hG.isStill x), hRu⟩

end SeibergWitten.HeegaardPlug
