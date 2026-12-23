/-
Uniquely solvable systems of linearised equations of rigid currents, and their signs.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TurningFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.SignProducts
import Canon.Lemmas.FloerApplications.Taubes.Systems.SurfaceSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.BeforeAfter
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.DroppedSurfaces
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRanks
import Canon.Lemmas.SeibergWitten.VortexSurface.FamilyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.TranslationSigns

/-!
# Systems of linearised equations of a rigid current

A rigid current consists of a curve and of cylinders over closed orbits. Their linearised equations
become uniquely solvable with further unknowns and equations that are given by functions on the
product, both if they are real near the curve and if they are complex linear there. The relative
sign of these two systems is the sign of the current, up to signs of the hyperbolic orbits that do
not depend on the current.

## Main result

* `SeibergWitten.VortexSurface.exists_curveSystems`
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Function Manifold Manifold3 Set
open MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot (BorderFunction sign)
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

section Graphs

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The functions of the systems before and after are test functions. -/
private theorem isTestField_translationBorder {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {Ω : Set (ℝ × Y)} {χ : ℝ → Y → ℝ}
    (hχ : IsTestField Ω χ) {c : FunctionBorder Y} (hc : (∀ i, IsTestField Ω (c.unknown i)) ∧
      ∀ i, IsTestField Ω (c.equation i)) {f : ℝ → Y → ℍ[ℝ]}
    (hf : f ∈ range (translationBorder v χ).unknown ∪ range (translationBorder v χ).equation ∪
      range (c.double (-v)).unknown ∪ range (c.double (-v)).equation) : IsTestField univ f := by
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : IsTestField Ω f) : IsTestField univ f := ⟨hf.1, hf.2.1, subset_univ _⟩
  have h2 {g : ℝ → Y → ℍ[ℝ]} (hg : IsTestField Ω g) (j : Fin 2) :
      IsTestField univ fun t y => if j = 0 then g t y else g t y * imQ ((-v) y) := by
    split_ifs
    exacts [h1 hg, (h1 hg).bilin (.mul ℝ ℍ[ℝ])
      (imQCLM.contMDiff.comp (hv.neg.comp contMDiff_snd))]
  obtain ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩ := hf
  · exact j.elim0
  · exact (h1 hχ).of_eq_zero (hχ.1.smul (imQCLM.contMDiff.comp (hv.comp contMDiff_snd)))
      fun t y h => (congrArg (· • imQ (v y)) h).trans (zero_smul _ _)
  · exact h2 (hc.1 _) _
  · exact h2 (hc.2 _) _

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {m : ℕ} {G : Fin m → NormalGraph α J (leftMul he v) E}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {O : Type} [LinearOrder O] {r : (graphsCurve G).Domain → O}
  {ν : SurfaceSystem (graphsCurve G) → ℤ}

/-- The relative sign of two systems of the same surfaces. -/
private theorem sign_graphsSystem (hν : AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G) r ν)
    {δ κ κ' : ℝ} {θ θ' : ℝ → ℝ} {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    {b b' : FunctionBorder Y}
    (h : (graphsSystem G δ θ A b).IsRegular (isSurfaceField_graphs G) κ)
    (h' : (graphsSystem G δ θ' A b').IsRegular (isSurfaceField_graphs G) κ') :
    sign ((graphsSystem G δ θ A b).operator (isSurfaceField_graphs G) h.isBoundedTerm)
      ((graphsSystem G δ θ' A b').operator (isSurfaceField_graphs G) h'.isBoundedTerm) =
        ν (graphsSystem G δ θ A b) * ν (graphsSystem G δ θ' A b') :=
  (hν.mul_eq_sign h h' (fun _ _ => rfl) fun z _ P => graphsTerm_inr G θ' θ z P).symm

end Graphs

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*} [Finite ι]
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **Systems of linearised equations of rigid currents**, and their signs. -/
theorem exists_curveSystems (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v)) (hL : L < L₁)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, IsTurnable δ (T i).period (framedLoop (T i).period 0 1 fun t => R.flow i (1, t)))
    (hA' : ∀ k, ∀ p ∈ (R.current k).curve.punctures, let C := R.current k
      let c := C.cover p * (T (C.orbit p)).period
      IsTurnable δ c (framedLoop c (C.phase p) (C.twist p) fun t => R.flow (C.orbit p) (1, t)))
    {f f' : ι → ValueBorder (ℝ × ℝ)} (hf : ∀ i, (T i).shear ≠ 0 →
      let A := framedLoop (T i).period 0 1 fun t => R.flow i (1, t)
      (f i).IsTest ∧ (f' i).IsTest ∧ (turningSystem (T i).period δ 1 A (f i)).IsRegular ∧
        (turningSystem (T i).period δ (-1) A (f' i)).IsRegular) :
    ∃ ζ : ι → ℤˣ, ∀ (k : Fin R.card) {n : ℕ}
      {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι},
      (∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
        (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q) →
      Injective i → (∀ j, j ∈ range i ↔ (R.current k).rest (T j).orbit ≠ 0) →
      let C := (R.current k).toNormalGraph hα hJ.1 hX
      let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
        Fin.cons C G
      let Ω : Set (ℝ × Y) := ⋂ i ∈ {i | 1 < (R.current k).rest (T i).orbit},
        (univ ×ˢ (T i).orbit)ᶜ
      ∀ χ : ℝ → Y → ℝ, IsTestField Ω χ → (∀ t y, 0 ≤ χ t y) →
      (∃ z ∈ C.curve.interior, 0 < χ (C.map z).1 (C.map z).2 ∧ ∀ b, curveDeriv (moved R.addition
        C.curve (frameSection α J C.curve C.frame C.function ())) z b ≠ (1, 0)) →
      ∀ s₁ : ℝ, ∃ (A : (graphsCurve G').Domain → ℝ → ℂ →L[ℝ] ℂ) (c : FunctionBorder Y) (s₀ κ : ℝ),
        s₁ ≤ s₀ ∧ ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧
        0 < κ ∧
        ∀ l : ℤˣ → List ι,
        (∀ τ, (l τ).Pairwise (fun i j => (T i).orbit ≠ (T j).orbit ∧
          Precedes d.order (T i).orbit (T j).orbit) ∧ ∀ i, i ∈ l τ ↔ (T i).shear ≠ 0 ∧
            (if τ = 1 then R.upper k else R.lower k).1.1 (T i).orbit ≠ 0) →
        let F τ := tubeBorders T f (l τ)
        let F' := tubeBorders T f' (l (-1))
        let S s s' := graphsSystem G' δ (timeSwitch (-s') (-s)) A
          ((translationBorder v χ).before (F (-1)) F' s s')
        let S' s s' := graphsSystem G' δ (timeSwitch (-s') s) A
          ((F 1).after (c.double (-v)) F' s s')
        (∀ s s', s₀ ≤ s → s₀ ≤ s' → (S' s s').IsRegular (isSurfaceField_graphs G') κ ∧
          (s + s₀ ≤ s' → (S s s').IsRegular (isSurfaceField_graphs G') κ)) ∧
        ∀ h h', sign ((S s₀ (2 * s₀)).operator (isSurfaceField_graphs G') h)
            ((S' s₀ (2 * s₀)).operator (isSurfaceField_graphs G') h') =
          (R.current k).sign * ((l 1).map ζ ++ (l (-1)).map ζ).prod := by
  classical
  obtain ⟨σ₀, dg, hσ⟩ := exists_areLoopSigns
  obtain ⟨ζ, hζ⟩ := exists_orbitSigns hσ hP hα hn hJ hX hL R
    (fun i hi => ⟨(hf i hi).1, (hf i hi).2.2.1⟩)
  refine ⟨ζ, ?_⟩
  intro k n G i hG hi hr C G' Ω χ hχ hχ0 hχ1 s₁
  obtain ⟨N, hNo, hNc, hNp, hNt⟩ := exists_orbitEnds hP hα hn hJ hX k hG
  obtain ⟨rk, q, hrk, hrk', hc, hq, hq'⟩ := exists_ranks hP hα hJ.1 hX k hG N hNo hNc hi hr
  obtain ⟨ν, hν⟩ := hσ.exists_areSurfaceSigns (isSurfaceField_graphs G') (r := rk)
    fun p hp q hq _ => hrk hp hq
  obtain ⟨-, t, -, ht, -⟩ := (R.current k).translation_pos
  -- the limits at the ends
  let A (p) := N.limit p fun i t => R.flow i (1, t)
  have hT (p) (hp : p ∈ (graphsCurve G').punctures) : IsTurnable δ (N.period p) (A p) ∧
      ContDiff ℝ ∞ (N.twist p) ∧ Periodic (N.twist p) 1 ∧ ∀ t, ‖N.twist p t‖ = 1 := by
    obtain ⟨j, p⟩ := p
    have hp' := toSum_mem_punctures.1 hp
    change IsTurnable δ (N.cover _ * (T (N.orbit _)).period) (framedLoop (N.cover _ *
      (T (N.orbit _)).period) (N.phase _) (N.twist _) fun t => R.flow (N.orbit _) (1, t)) ∧ _
    rw [hNo, hNc, hNp, hNt]
    induction j using Fin.cases with
    | zero => exact ⟨hA' k p hp', (R.current k).twist_spec p hp'⟩
    | succ j =>
      have h1 : ((1 : ℕ) : ℝ) * (T (i j)).period = (T (i j)).period := by simp
      have h2 := hA (i j)
      rw [← h1] at h2
      exact ⟨h2, contDiff_const, fun _ => rfl, fun _ => norm_one⟩
  have hf' (p) (hp : p ∈ (graphsCurve G').punctures) (hp' : (T (N.orbit p)).shear ≠ 0) :
      (f (N.orbit p)).IsTest ∧ (f' (N.orbit p)).IsTest ∧
        (turningSystem (N.period p) δ 1 (A p) (N.border p f)).IsRegular ∧
          (turningSystem (N.period p) δ (-1) (A p) (N.border p f')).IsRegular := by
    obtain ⟨-, h1, h2, h3⟩ := hT p hp
    obtain ⟨h4, h5, h6, h7⟩ := hf _ hp'
    obtain ⟨e, -, -, h8⟩ := hσ.exists_signBy_turn h1 h2 h3 (N.phase p / N.period p)
    have h9 : N.period p = (T (N.orbit p)).period := by
      rw [OrbitEnds.period, (hc p hp hp').1, Nat.cast_one, one_mul]
    have h10 {τ : ℤˣ} {b : ValueBorder (ℝ × ℝ)} (hb : (turningSystem (T (N.orbit p)).period δ τ
        (framedLoop (T (N.orbit p)).period 0 1 fun t => R.flow (N.orbit p) (1, t)) b).IsRegular) :
        (turningSystem (N.period p) δ τ (A p)
          (b.turn (N.phase p / N.period p) (N.twist p))).IsRegular := by
      rw [← h9] at hb
      have h11 := (h8 _ hb).1
      rwa [turn_turningSystem h3, ← framedLoop_eq (h9.trans_ne (T _).period_pos.ne') _
        (h1.differentiable (by simp))] at h11
    exact ⟨h4, h5, h10 h6, h10 h7⟩
  -- the systems whose equations are real, and those whose equations are complex linear
  obtain ⟨c, κ₁, hc1, hc2, hc3⟩ := exists_complexBorder_cons hP hα hn hJ hX k hG N hNo hNc hNp hNt
    hi (fun j => (hr _).1 ⟨j, rfl⟩) δ fun p hp => (hT p hp).1.1
  obtain ⟨κ₀, hb, hb'⟩ := exists_isRegular_translationBorder hP hα hn hJ hX k hG N hNo hNc hNp hNt
    hσ ht (χ := χ) ⟨hχ.1, hχ.2.1, subset_univ _⟩ hχ0 δ hχ1 hν
  have hκ {S : SurfaceSystem (graphsCurve G')} {κ : ℝ} (hS : S.IsRegular _ κ) (h : min κ₀ κ₁ ≤ κ) :
      S.IsRegular (isSurfaceField_graphs G') (min κ₀ κ₁) :=
    { hS with
      pos := lt_min hb.pos hc2.pos
      le_norm := fun x => (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans (hS.le_norm x) }
  obtain ⟨s₀, κ, e, he, h⟩ := N.exists_isRegular_before_after hP hα hn hJ.1 hσ hν hδ hc
    (fun p hp _ => (hT p hp).1.2) hf' hq (b := translationBorder v χ) (b' := c.double (-v))
    (fun g hg => isTestField_translationBorder hP.isReebFrame.contMDiff hχ hc1 hg)
    ⟨even_two.mul_left _, even_two.mul_left _⟩ (hκ hb (min_le_left _ _)) (hκ hc2 (min_le_right _ _))
  have hs := le_max_right s₁ (max s₀ 0)
  have hs' := le_max_left s₀ 0
  have hs'' := le_max_right s₀ 0
  refine ⟨A, c, max s₁ (max s₀ 0), κ, le_max_left _ _, hc1, (h s₀ s₀ le_rfl le_rfl).2.1.pos,
    fun l hl => ?_⟩
  obtain rfl : (fun τ => (q τ).map N.orbit) = l := funext (hq' l hl)
  refine ⟨fun s s' h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h3 := h s s' (hs'.trans (hs.trans h1)) (hs'.trans (hs.trans h2))
    exact ⟨h3.2.1, fun h4 => (h3.1 (by linarith)).1⟩
  -- the sign
  obtain ⟨h3, h4, h5⟩ := h (max s₁ (max s₀ 0)) (2 * max s₁ (max s₀ 0)) (by linarith) (by linarith)
  obtain ⟨h6, h7⟩ := h3 (by linarith)
  have h8 := hζ k hG hi hr N hNo hNc hNp hNt hν hrk hrk' t ht
  have h9 {M : Type} [CommMonoid M] (g : (graphsCurve G').Domain → M) :
      ∏ p ∈ (graphsCurve G').punctures with (T (N.orbit p)).shear ≠ 0, g p =
        ((q 1).map g).prod * ((q (-1)).map g).prod := by
    rw [← List.prod_append, ← List.map_append, ← List.prod_toFinset]
    · refine Finset.prod_congr (Finset.ext fun p => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_append, (hq 1).2, (hq (-1)).2]
      have h10 := Int.units_eq_one_or (onSum (.refl _) (fun j => (G' j).side) p)
      tauto
    · refine List.nodup_append.2 ⟨(hq 1).1.imp fun h => ne_of_apply_ne rk h.ne,
        (hq (-1)).1.imp fun h => ne_of_apply_ne rk h.ne, fun a ha b hb hab => ?_⟩
      have h10 := (((hq 1).2 a).1 ha).2.1
      rw [hab, (((hq (-1)).2 b).1 hb).2.1] at h10
      exact absurd h10 (by decide)
  have h10 : ((q (-1)).map fun p => (turningSystem (N.period p) δ (-1) (A p)
      (N.border p f')).signBy σ₀).prod * ((q (-1)).map fun p => (turningSystem (N.period p) δ (-1)
        (A p) (N.border p f')).signBy σ₀).prod = 1 := by
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hp1, -, hp2⟩ := ((hq (-1)).2 p).1 hp
    exact hσ.signBy_mul_self (hf' p hp1 hp2).2.2.2
  have h11 {w a b x : ℤ} (hw : w * w = 1) :
      e * w * (a * x) * (e * w * (b * 1)) = x * (b * a) := by
    linear_combination w * w * a * b * x * he + a * b * x * hw
  dsimp only at h8
  rw [h9, h9] at h8
  rw [List.prod_append, List.map_map, List.map_map]
  refine (sign_graphsSystem hν h6 h4).trans (Eq.trans ?_ h8)
  rw [h7, h5, hc3 hν, hb']
  exact h11 h10

end SeibergWitten.VortexSurface
