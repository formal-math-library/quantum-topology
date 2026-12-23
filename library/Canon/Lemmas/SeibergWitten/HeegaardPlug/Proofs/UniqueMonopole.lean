/-
For large perturbations there is one monopole near each generator of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyNearGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LabelClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformStill

/-!
# One monopole near each generator

A still field leads the lines of a generator of a Heegaard diagram to the handles of a plug. For
large multiples of it the Seiberg-Witten equations have a monopole near this generator, with each
number of turns about the short orbit. It is nondegenerate, and all others are gauge transforms of
it. This holds for all fine fields.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole_of_isStill`: one generator.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_monopole`: all generators of a spin-c structure.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hE hD hz hF hcl ht hv hwind hm hm1 hw hA

/-- **One monopole near each generator** for the field that leads its lines to the handles. -/
theorem exists_holds_exists_monopole_of_isStill : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (x : E.spinGenerators s) (x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ →
      N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        ∃ z ∈ (F n).labelSet m ε₁ r x.1.1 k,
          (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • G.field, 0))
            h).IsNondegenerate z) ∧ ∀ z' ∈ (F n).labelSet m ε₁ r x.1.1 k,
              IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                (fun _ => (r • G.field, 0)) z' → ∃ γ ∈ gaugeGroup Y, gaugeField
                  (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z = z' := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₀, hε₀, hnear⟩ :=
    exists_forall_energy_le_of_hasLabel hD hF hA.toIsShrinking hm hm1
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines (o := -o) (ι := E.inclusion) (L := L) hD
    (by simpa using hE.genus_pos)
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine x x' hx' => ?_⟩
  have hx : x.1.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.1.2.2, x.1.2.1⟩
  -- the surface of the generator
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hsurf⟩ :=
    exists_uniformSurface_const hD hF hcl hv hwind hA hw D hx' (δ₁ := min δ₁ (1 / 10))
      (η₁ := min η₁ (1 / 4)) (by positivity) (by positivity)
  have hn {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => p n :=
    .of_eventually (hp.mono fun n hn _ => hn)
  have hends :=
    hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ hx' hx' hm hm1
  refine ((hsurf.exists_scale.and
    ((hA.holds_exists_isMildSegment hF hD ht hv hw hx hx' one_pos).and hends)).and
    ((hA.holds_exists_page_eq hF hD hw hx hx').and (hn (hnear ε₁ hε₁ hfine)))).mono
      fun {n d H μ B} η N _ h G G₀ Q hG hG₀ hG₀' hQ hfit hQm hs => ?_
  obtain ⟨⟨⟨_, hsurf⟩, hseg, hends⟩, ⟨hd, hμ, hB, hε, hFA, hH, -⟩, hnear⟩ := h
  obtain ⟨G', hG', hGf, hvar, -⟩ := hseg G G₀ hG hG₀ hG₀'
  have hG1 : (G' 1).field = G.field := by rw [(hGf 1).2, one_smul, add_sub_cancel]
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  -- the energies
  choose W τ hW using fun t => (G' t).exists_isVacuumData (n := fun _ => m)
    (hm.comp contMDiff_snd) fun _ => hm0
  obtain ⟨C₀, hC₀⟩ := hnear G' hG'.toIsMildPath 1 hvar (fun t => W t 0) (fun t => τ t 0)
    fun t => (hW t).1 0
  -- the spin-c structure
  let u (y : Y) : TangentSpace (𝓡 3) y := (G' 1).vector (m y) y
  have hus := (G' 1).contMDiff_vector_comp hm
  have hu0 := (G' 1).vector_ne_zero hm1
  have hdir : direction N.isFrame u = m := ExactField.direction_eq_of_frame_eq _ (hGf 1).1 hm1
  have hT : {k : ℕ | (k : ℝ) < T}.Finite :=
    (finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2 hk
  refine (eventually_all_finite hT).2 fun k hk => ?_
  obtain ⟨R, hRG, -, hRz, hR, -⟩ := hsurf hus hu0 (by rwa [hdir, ← hQm])
    (hz ▸ hQ.isGeneratorSpinClass hs x.2 _ (funext fun z => by
      simp only [ExactField.vector, hQm, hG₀, (hGf 1).1])) G hG k hk
  have hGN : (G' 1).frame = G.frame := (hGf 1).1.trans hG.frame_eq.symm
  have hv1 := hvar 1 (right_mem_Icc.2 zero_le_one)
  have hlab (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s,
      (F n).IsLabelSection (G' 1) (direction N.isFrame u) x.1.1 k s ∧
        R.still.IsEndSection R.unit R.length R.σ ς (G' 1).field s := by
    rcases hς with rfl | rfl
    · obtain ⟨G₁, h1, h2, -, s, h3, h4⟩ := hends R hdir hG hG 0
      exact ⟨s, h3.congr ((hGf 1).1.trans h1.symm) (hG1.trans h2.symm), hG1.trans h2.symm ▸ h4⟩
    · obtain ⟨G₁, h1, h2, -, s, h3, h4⟩ := hends R hdir hG hG 1
      exact ⟨s, h3.congr ((hGf 1).1.trans h1.symm) (hG1.trans h2.symm), hG1.trans h2.symm ▸ h4⟩
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hfine' := (hF.isFine_iff n).2 hfine
  obtain ⟨x₁, x₂, z, hz⟩ := hlines R (min_le_left _ _) (min_le_left _ _) hw hμ hcore hu0 hus hfine'
    (G₁' := G' 1) (G₂' := G' 1) ⟨(hGf 1).1, hG1⟩ ⟨(hGf 1).1, hG1⟩ (by
    rintro p (rfl | rfl)
    exacts [⟨⟨_, _, hv1⟩, hx, hlab _ (.inl rfl)⟩, ⟨⟨_, _, hv1⟩, hx, hlab _ (.inr rfl)⟩])
  have hshort : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  have hT : R.toSolvable.HasTimes := by
    refine R.hasTimes hD (hA.isClosed n) hv1.disjoint hFA hκ hℓ hμ hd ⟨hε.1, by linarith [hε.2]⟩ hB
      hH ⟨0, fun ζ _ p hp hpc => ?_⟩
    rw [narrowDisc, show stripForm (.const (closedBall (0 : ℂ) 1) x.1.1) _ = x.1.1 by
      simp [stripForm, diskExtension]] at hp
    exact absurd (image_mono (closedBall_subset_closedBall one_le_two) hpc)
      ((hD.nodup_points hx).2 p hp)
  simp only [hdir] at hlab
  filter_upwards [hz.toSolvable.eventually_exists_monopole hT hRG R.isLabelSection hRz
    (min_le_right _ _) (min_le_right _ _) hR hD hcore hH hshort hx hv1 hGN hG1
    (hG'.hasMildZeros 1 (right_mem_Icc.2 zero_le_one)) hm hm1 rfl hlab ((hW 1).1 0) hfine' ⟨C₀,
      hC₀.mono fun r hr x' h1 => hr 1 (right_mem_Icc.2 zero_le_one) x' h1 x.1.1 hx k hk⟩] with r hr
  exact hr Q.opposite r (fun i y => by
    change -Q.frame r i y = _
    rw [hQ.frame_eq, hG₀]) hQm

/-- **One monopole near each generator** for the fields that lead their lines to the handles. -/
theorem exists_holds_exists_monopole : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ,
    (∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ᶠ r in atTop, ∀ (x : E.spinGenerators s) (k : ℕ), k < T →
        ∃ z ∈ (F n).labelSet m ε₁ r x.1.1 k,
          (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • (G x).field, 0))
            h).IsNondegenerate z) ∧ ∀ z' ∈ (F n).labelSet m ε₁ r x.1.1 k,
              IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
                (fun _ => (r • (G x).field, 0)) z' → ∃ γ ∈ gaugeGroup Y, gaugeField
                  (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z = z' := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  obtain ⟨ε₀, hε₀, h⟩ :=
    exists_holds_exists_monopole_of_isStill (s := s) hE hD hz hF hcl ht hv hwind hm hm1 hw hA
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine x' hx' =>
    (HoldsForFineFields.finite_forall fun x => h ε₁ hε₁ hfine x (x' x) (hx' x)).mono
      fun η N _ h G G₀ Q hG hQm hs => eventually_all.2 fun x => h x (G x) G₀ Q (hG.isStill x)
        hG.frame_eq hG.form_eq hG.isFieldPath hG.isFitting hQm hs⟩

end SeibergWitten.HeegaardPlug
