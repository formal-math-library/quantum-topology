/-
The orientation of the operator along the image of a pair of triangles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitGauge

/-!
# Signs of split triangles

A map `Φ` of a product carries a pair of triangles to a triangle, and the operator along the second
one is bijective.  Then a border of the operator along the first one is a border of the operator
along the image, and the orientations of the two differ by a sign that depends on the angles at the
three corners only.

## Main results

* `RefinedNotions.SignedNecks.gaugePotential_blockMap`: the potential in a gauge of blocks.
* `RefinedNotions.SignedNecks.triangleOrientationSign_split`: the two orientations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsGeneric gaugePotential shiftEnd changeBorder fieldMul)
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip frameStructure triangleOperator
  triangleSections triangleTargets triangleForms)
open Supplements.ContactIndependence (withAngle shiftEnd_withAngle isGeneric_withAngle)

noncomputable section

namespace RefinedNotions.SignedNecks

section Block

variable {d n m : ℕ} (e : FibreSplitting d n m)
  {X X₂ Y : Type*} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {G₂ : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {p : ℝ × ℝ}

/-- The derivative of a field of blocks. -/
theorem fderivWithin_blockMap (hp : p ∈ triangleStrip) (hG : ContDiffOn ℝ ∞ G triangleStrip)
    (hG₂ : ContDiffOn ℝ ∞ G₂ triangleStrip) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun q => blockMap e (G q) (G₂ q)) strip p v =
      blockMap e (fderivWithin ℝ G strip p v) (fderivWithin ℝ G₂ strip p v) := by
  have hn := isOpen_compl_singleton.mem_nhds hp.2
  have h₁ := (differentiableWithinAt_inter hn).1 ((hG p hp).differentiableWithinAt (by simp))
  have h₂ := (differentiableWithinAt_inter hn).1 ((hG₂ p hp).differentiableWithinAt (by simp))
  have h := (((hasFDerivWithinAt_const e.inl p strip).clm_comp
    (h₁.hasFDerivWithinAt.clm_comp (hasFDerivWithinAt_const e.fst p strip))).add
      ((hasFDerivWithinAt_const e.inr p strip).clm_comp (h₂.hasFDerivWithinAt.clm_comp
        (hasFDerivWithinAt_const e.snd p strip)))).fderivWithin
          (FloerAnalysis.Orientation.uniqueDiffOn_strip p hp.1)
  rw [show fderivWithin ℝ (fun q => blockMap e (G q) (G₂ q)) strip p = _ from h]
  ext w : 1
  simp [blockMap]

/-- **The potential in a gauge of blocks** is one of blocks. -/
theorem gaugePotential_blockMap {ρ : StripRep m Y} {ρ₁ : StripRep d X} {ρ₂ : StripRep n X₂}
    (hp : p ∈ triangleStrip) (hG : ContDiffOn ℝ ∞ G triangleStrip)
    (hG₂ : ContDiffOn ℝ ∞ G₂ triangleStrip) (hu : IsUnit (G p)) (hu₂ : IsUnit (G₂ p))
    (hI : (ρ.coframe p).comp ((FloerAnalysis.Gauge.mulI m).comp (ρ.frame p)) =
      blockMap e ((ρ₁.coframe p).comp ((FloerAnalysis.Gauge.mulI d).comp (ρ₁.frame p)))
        ((ρ₂.coframe p).comp ((FloerAnalysis.Gauge.mulI n).comp (ρ₂.frame p))))
    (hP : ρ.potential p = blockMap e (ρ₁.potential p) (ρ₂.potential p)) :
    gaugePotential ρ (fun q => blockMap e (G q) (G₂ q)) p =
      blockMap e (gaugePotential ρ₁ G p) (gaugePotential ρ₂ G₂ p) := by
  have hI' : ∀ L : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ),
      (ρ.coframe p).comp ((FloerAnalysis.Gauge.mulI m).comp ((ρ.frame p).comp L)) =
        ((ρ.coframe p).comp ((FloerAnalysis.Gauge.mulI m).comp (ρ.frame p))) * L := fun _ => rfl
  rw [gaugePotential, hI', hI, hP, (isUnit_blockMap e hu hu₂).2, fderivWithin_blockMap e hp hG hG₂,
    fderivWithin_blockMap e hp hG hG₂, blockMap_mul]
  have hadd : ∀ (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (C D : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)),
      blockMap e A C + blockMap e B D = blockMap e (A + B) (C + D) := fun A B C D => by
    ext w : 1
    simp only [blockMap, add_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  rw [show (blockMap e (ρ₁.potential p) (ρ₂.potential p)).comp (blockMap e (G p) (G₂ p)) = _ from
    blockMap_mul e _ _ _ _, hadd, hadd]
  exact blockMap_mul e _ _ _ _

/-- A border read in a gauge of blocks is the lifted one. -/
theorem liftBorder_changeBorder_pair (G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (G₂ H₂ : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (f : StripBorder d) :
    liftBorder e (changeBorder G H f) = changeBorder (fun q => blockMap e (G q) (G₂ q))
      (fun q => blockMap e (H q) (H₂ q)) (liftBorder e f) :=
  liftBorder_transport e (fun u => funext fun q => by simp [inclSection])
    (fun u => funext fun q => by simp [projSection]) f

end Block

variable {d : ℕ} {X X₂ Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X₂] [ChartedSpace (Fin 1 → ℂ) X₂] [TopologicalSpace Y]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X₂]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {Tα₂ Tβ₂ Tγ₂ : Set X₂} {x₂ y₂ v₂ : X₂} {ψ₂ : TriangleClass Tα₂ Tβ₂ Tγ₂ x₂ y₂ v₂}
  {Φ : X × X₂ → Y} {Tα' Tβ' Tγ' : Set Y} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r₂ : StripRep 1 X₂}
  {K₂ : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X₂}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The structure of a complex family in a frame. -/
theorem frameStructure_eq_mulI (hK : IsComplexFamily K) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : frameStructure r K p =
      (r.coframe p).comp ((FloerAnalysis.Gauge.mulI d).comp (r.frame p)) := by
  ext w : 1
  exact congrArg (r.coframe p) (hK p hp _ _)

namespace IsSplitTriangle

variable {m : ℕ} {e : FibreSplitting d 1 m} [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] {x' y' v' : Y}
  {ψ' : TriangleClass Tα' Tβ' Tγ' x' y' v'} {r' : StripRep m Y}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin m → ℂ) Y} {t : ℝ}

/-- The structures in the turned frames. -/
theorem frameStructure_turned (h : IsSplitTriangle e Φ r K r₂ r' K') (hr : IsOverTriangle r K ψ)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ') (hI : IsComplexFamily K₂)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    frameStructure (turnRep r' (splitTurn e r K r₂ K₂ r' K' t) (splitPotential e r K r₂ t))
      (scaledFamily t K') p = splitStructure e r K r₂ K₂ t p := by
  rw [frameStructure_turnRep, mul_assoc, frameStructure_mul_splitTurn hr hr₂ hr' hI hK hK' ht hp,
    ← mul_assoc, Ring.inverse_mul_cancel _ (h.isUnit_splitTurn hr hr₂ hr' hI hK hK' ht hp),
    one_mul]

/-- **The operators in the turned frames** are block operators. -/
theorem triangleOperator_turned (h : IsSplitTriangle e Φ r K r₂ r' K') (hr : IsOverTriangle r K ψ)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ') (hI : IsComplexFamily K₂)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (ht : t ∈ Icc (0 : ℝ) 1) :
    triangleOperator (turnRep r' (splitTurn e r K r₂ K₂ r' K' t) (splitPotential e r K r₂ t))
      (scaledFamily t K') =
        triangleFieldOperator (splitStructure e r K r₂ K₂ t) (splitPotential e r K r₂ t) := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleOperator, triangleFieldOperator, if_pos hp,
      h.frameStructure_turned hr hr₂ hr' hI hK hK' ht hp]
    rfl
  · simp only [triangleOperator, triangleFieldOperator, if_neg hp]

end IsSplitTriangle

variable [ChartedSpace (Fin (d + 1) → ℂ) Y] [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X₂] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {ψ' : TriangleClass Tα' Tβ' Tγ' (Φ (x, x₂)) (Φ (y, y₂)) (Φ (v, v₂))}
  {r' : StripRep (d + 1) Y} {K' : EndomorphismFamily 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {F₂ : FramedTriple (d := 1) Tα₂ Tβ₂ Tγ₂}
  {F' : FramedTriple (d := d + 1) Tα' Tβ' Tγ'} {k k₂ : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {G₂ : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {S : Set (X × X₂)} {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)}
  {ν : ℤ} {b f : StripBorder d}

/-- The normal form of a bijective operator is bijective. -/
theorem bijOn_triangleModelOperator (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hI : IsComplexFamily K₂)
    (hG₂ : IsTriangleGauge F₂ r₂ x₂ y₂ v₂ k₂ G₂)
    (hb : BijOn (triangleOperator r₂ K₂) (triangleSections 1) (triangleTargets 1)) :
    BijOn (triangleModelOperator (gaugePotential r₂ G₂)) (triangleSections 1)
      (triangleTargets 1) :=
  ((hG₂.change hr₂ hI).bijOn_out.comp (hb.comp (hG₂.change hr₂ hI).bijOn_back)).congr
    fun u hu => ((hG₂.intertwines hr₂ hI).eq u hu).symm

/-- **The sign at the family `i`**, read in the gauge of blocks. -/
theorem triangleGaugeSign_split (h : IsSplitTriangle (lastSplitting d) Φ r K r₂ r' K')
    (hr : IsOverTriangle r K ψ) (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ')
    (hI : IsComplexFamily K₂) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (ax : F'.ab.angle (Φ (x, x₂)) = withAngle (F₂.ab.angle x₂ 0) (F.ab.angle x))
    (ay : F'.bc.angle (Φ (y, y₂)) = withAngle (F₂.bc.angle y₂ 0) (F.bc.angle y))
    (av : shiftEnd k (F'.ac.angle (Φ (v, v₂))) =
      withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) (shiftEnd k (F.ac.angle v)))
    (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
    (hG₂ : IsTriangleGauge F₂ r₂ x₂ y₂ v₂ k₂ G₂)
    (hb₂ : BijOn (triangleOperator r₂ K₂) (triangleSections 1) (triangleTargets 1))
    (hsgn' : IsTriangleModelSigns sgn')
    (hν : ∀ S g, IsTrianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S →
      IsTriangleFraming g S →
        sgn' (withAngle (F₂.ab.angle x₂ 0) (F.ab.angle x))
            (withAngle (F₂.bc.angle y₂ 0) (F.bc.angle y))
            (withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) (shiftEnd k (F.ac.angle v)))
            (joinPotential S (gaugePotential r₂ G₂)) (liftBorder (lastSplitting d) g) =
          ν * sgn (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v)) S g)
    (hf : f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn' F' (turnRep r' (splitTurn (lastSplitting d) r K r₂ K₂ r' K' 0)
        (splitPotential (lastSplitting d) r K r₂ 0)) (Φ (x, x₂)) (Φ (y, y₂)) (Φ (v, v₂)) k
        (fun p => blockMap (lastSplitting d) (G p) (G₂ p)) (liftBorder (lastSplitting d) f) =
      ν * triangleGaugeSign sgn F (scaledTriangleRep r K 0) x y v k G f := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr0 := hK.isOverTriangle_scaled hr m0
  have hI0 := isComplexFamily_scaledFamily_zero K
  have hS := hG.isTrianglePotential hr0 hI0
  have hS₂ := hG₂.isTrianglePotential hr₂ hI
  have hg := hG.isTriangleFraming hr0 hI0 hf
  have hb := bijOn_triangleModelOperator hr₂ hI hG₂ hb₂
  obtain ⟨ga, gb, gc⟩ := isGeneric_corners (F := F) hr k
  obtain ⟨ga₂, gb₂, gc₂⟩ := isGeneric_corners (F := F₂) hr₂ k₂
  have e₁ : ∀ c : Fin 1 → ℝ, (fun _ => c 0) = c := fun c =>
    funext fun i => congrArg c (Subsingleton.elim _ _)
  have hgen : ∀ {c : Fin 1 → ℝ}, IsGeneric c → IsGeneric fun _ : Fin 1 => c 0 := fun {c} h => by
    rwa [e₁]
  have g₁ := isGeneric_withAngle (hgen ga₂) ga
  have g₂ := isGeneric_withAngle (hgen gb₂) gb
  have g₃ := isGeneric_withAngle (hgen gc₂) gc
  have hlf := isFraming_liftBorder_triangle (lastSplitting d) hb₂ (fun _ _ => rfl) (fun _ _ => rfl)
    (A' := splitStructure (lastSplitting d) r K r₂ K₂ 0)
    (B' := splitPotential (lastSplitting d) r K r₂ 0) hf
  have hB : changeBorder (fun p => blockMap (lastSplitting d) (G p) (G₂ p))
      (fun p => Ring.inverse (blockMap (lastSplitting d) (G p) (G₂ p)))
        (liftBorder (lastSplitting d) f) =
      liftBorder (lastSplitting d) (changeBorder G (fun p => Ring.inverse (G p)) f) := by
    rw [liftBorder_changeBorder_pair _ G _ G₂ fun p => Ring.inverse (G₂ p)]
    exact changeBorder_congr_triangle hlf.1 hlf.2.1 (fun _ _ => rfl) fun p hp =>
      (isUnit_blockMap _ (hG.isUnit hp) (hG₂.isUnit hp)).2
  have hP : EqOn (gaugePotential (turnRep r' (splitTurn (lastSplitting d) r K r₂ K₂ r' K' 0)
      (splitPotential (lastSplitting d) r K r₂ 0)) fun p => blockMap (lastSplitting d) (G p) (G₂ p))
      (joinPotential (gaugePotential (scaledTriangleRep r K 0) G) (gaugePotential r₂ G₂))
      triangleStrip := fun p hp => by
    refine gaugePotential_blockMap _ hp hG.contDiffOn hG₂.contDiffOn (hG.isUnit hp) (hG₂.isUnit hp)
      ?_ rfl
    rw [← frameStructure_eq_mulI (isComplexFamily_scaledFamily_zero K') hp,
      h.frameStructure_turned hr hr₂ hr' hI hK hK' m0 hp, ← frameStructure_eq_mulI hI hp,
      ← frameStructure_eq_mulI hI0 hp]
    rfl
  show sgn' (F'.ab.angle _) (F'.bc.angle _) (shiftEnd k (F'.ac.angle _)) _ _ = _
  rw [ax, ay, av, hB]
  exact ((hsgn' _ _ _ g₁ g₂ g₃).congr g₁ g₂ g₃ (isTrianglePotential_join hS (by
    rw [e₁, e₁, e₁]; exact hS₂)) hP (isTriangleFraming_join hb hg)).trans (hν _ _ hS hg)

variable {ν : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ℤ}

/-- **Signs of split triangles.** -/
theorem triangleOrientationSign_split (h : IsSplitTriangle (lastSplitting d) Φ r K r₂ r' K')
    (hr : IsOverTriangle r K ψ) (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ')
    (hI : IsComplexFamily K₂) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hK₂ : IsTamedTriangleFamily Tα₂ Tβ₂ Tγ₂ K₂) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hs : IsSplitFrame (lastSplitting d) Φ F F₂ F') (hS : IsOpen S)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ S)
    (hx : (x, x₂) ∈ S) (hy : (y, y₂) ∈ S) (hv : (v, v₂) ∈ S)
    (ax : F'.ab.angle (Φ (x, x₂)) = withAngle (F₂.ab.angle x₂ 0) (F.ab.angle x))
    (ay : F'.bc.angle (Φ (y, y₂)) = withAngle (F₂.bc.angle y₂ 0) (F.bc.angle y))
    (av : F'.ac.angle (Φ (v, v₂)) =
      withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) (F.ac.angle v))
    (hG₂ : IsTriangleGauge F₂ r₂ x₂ y₂ v₂ k₂ G₂)
    (hb₂ : BijOn (triangleOperator r₂ K₂) (triangleSections 1) (triangleTargets 1))
    (hsgn : IsTriangleModelSigns sgn) (hsgn' : IsTriangleModelSigns sgn')
    (hν : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S g,
      IsTrianglePotential a b c S → IsTriangleFraming g S →
        sgn' (withAngle (F₂.ab.angle x₂ 0) a) (withAngle (F₂.bc.angle y₂ 0) b)
            (withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) c)
            (joinPotential S (gaugePotential r₂ G₂)) (liftBorder (lastSplitting d) g) =
          ν a b c * sgn a b c S g)
    (hνk : ∀ a b c k, IsGeneric c → ν a b (shiftEnd k c) = ν a b c)
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn' F' (Φ (x, x₂)) (Φ (y, y₂)) (Φ (v, v₂)) K' r'
        (liftBorder (lastSplitting d) b) =
      ν (F.ab.angle x) (F.bc.angle y) (F.ac.angle v) *
        triangleOrientationSign sgn F x y v K r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr0 := hK.isOverTriangle_scaled hr m0
  have hL : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
    (isTriangleFredholmFamily_scaled (r := fun _ => r) (K := fun _ => K) (fun _ _ => ⟨hK, hr⟩)
      (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn
        fun a ha => ha.2) (hK.isContinuousTriangleFamily_const hr) hF).comp
      (γ := fun t => ((0 : ℝ), t)) (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨m0, ht⟩
  obtain ⟨k, G, hG, av'⟩ : ∃ k G, IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
      shiftEnd k (F'.ac.angle (Φ (v, v₂))) =
        withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) (shiftEnd k (F.ac.angle v)) := by
    obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
      (Jac := fun _ => K 0) hF hr0 (isComplexFamily_scaledFamily_zero K)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, G, ⟨hG.contDiffOn, hG.bijective, hG.map_smul_I, hG.edge_one, hG.edge_lower,
        hG.edge_upper, hG.left, hG.corner, ?_⟩, ?_⟩
      · rw [Subsingleton.elim (shiftEnd 0 _) (shiftEnd k (F.ac.angle v))]
        exact hG.right
      · rw [av, FloerAnalysis.Orientation.shiftEnd_zero, FloerAnalysis.Orientation.shiftEnd_zero]
    · exact ⟨k, G, hG, by rw [av, shiftEnd_withAngle hd]⟩
  obtain ⟨f, hf⟩ := hL.exists_framing m0
  obtain ⟨σ, hσ⟩ := hL.exists_transportSign f b
  have hG' := isTriangleGauge_split h hr hr₂ hr' hI hK hK' hs hS hΦ hx hy hv ax ay av' hG hG₂
  obtain ⟨ga, gb, gc⟩ := isGeneric_corners (F := F) hr k
  have key := triangleGaugeSign_split (sgn := sgn) h hr hr₂ hr' hI hK hK' ax ay av' hG hG₂ hb₂ hsgn'
    (hν _ _ _ ga gb gc) hf
  have hb1 : b.IsFraming (triangleScalingOperator r K 1) (triangleSections d) (triangleTargets d)
      (triangleForms d) := by
    rw [triangleScalingOperator, hK.triangleOperator_scaled_one hr]
    exact hb
  have hop := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    h.triangleOperator_turned hr hr₂ hr' hI hK hK' hτ
  have ht := transportSign_liftBorder_triangle (lastSplitting d) hb₂
    (A := fun τ => frameStructure r (scaledFamily τ K))
    (B := fun τ => (scaledTriangleRep r K τ).potential)
    (A' := splitStructure (lastSplitting d) r K r₂ K₂)
    (B' := splitPotential (lastSplitting d) r K r₂) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    hf hb1 hσ
  rw [triangleOrientationSign_eq hr0 hL hsgn hG hf hσ,
    triangleOrientationSign_eq_turned hF' hsgn' hK' hr' (h.isTurning hr hr₂ hr' hI hK hK' hK₂) hG'
      (f := liftBorder (lastSplitting d) f) (σ := σ) ?_ ?_ ?_, key,
    hνk _ _ _ _ (F.ac.isGeneric v (mem_inter_of_isOverTriangle hr).2.2)]
  · ring
  · rw [hop 0 m0]
    exact isFraming_liftBorder_triangle _ hb₂ (fun _ _ => rfl) (fun _ _ => rfl) hf
  · exact isFraming_liftBorder_triangle _ hb₂
      (fun p hp => h.frameStructure_eq hr hr₂ hr' hI hp) h.potential hb
  · exact FloerAnalysis.Orientation.transportSign_congr (fun τ hτ u _ => by rw [hop τ hτ]) ht

end RefinedNotions.SignedNecks

end
