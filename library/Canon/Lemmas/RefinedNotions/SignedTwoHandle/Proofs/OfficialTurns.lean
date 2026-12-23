/-
The maps of two-handles turned around over the integers, as exchanges of circles.
-/
import Canon.Lemmas.FloerTheory.StabilisationExample.PathUnique
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.CrossedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnCarries
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleTurnHoms
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureFamilies
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedStructures

/-!
# Two-handles turned around as exchanges of circles

The triple of a two-handle turned around lies on the surface of its first diagram, and a
diffeomorphism carries the first and the third circles to the second diagram.  So the map of the
Floer groups over the integers counts triangles on one surface, and it is the exchange of the upper
circles there: the absolute signs, the hat top and the regular structures are those of the exchange.

## Main results

* `RefinedNotions.SignedNaturality.exists_circleTurnHom_eq`: the exchange of the upper circles counts
  the triangles of the two-handle.
* `RefinedNotions.SignedNaturality.map_comp_circleCarry_eq`: the map of the two-handle between two
  structures is the exchange.
* `RefinedNotions.SignedNaturality.map_zero_comp_circleCarry_eq`: the exchange is zero, if there are no
  triangles.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FarFloer.ContactIndependence StatementNotions FurtherTheory.FloerNaturality
open FurtherTheory.TriangleEdges FurtherProofs.OpenBook
open FurtherProofs.ContactClass hiding integralGroup
open FurtherProofs.FloerNaturality hiding circleComplex IsCarried
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper withCircles)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A left inverse of a homeomorphism carries back what the homeomorphism carries. -/
theorem carries_iff_of_leftInverse {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {n n' : ℕ} {ψ : S ≃ₜ S'} {Φ : S' → S} (hΦ : ∀ p, Φ (ψ p) = p) {v : SymmetricProductSpace S n}
    {w : SymmetricProductSpace S' n'} : Carries ψ v w ↔ Carries Φ w v := by
  obtain rfl : Φ = ψ.symm := funext fun p =>
    (congrArg Φ (ψ.apply_symm_apply p)).symm.trans (hΦ _)
  exact ⟨Carries.symm, Carries.symm (h := ψ.symm)⟩

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {Z : BasedCobordism X X₀}
  {T : Knot.Tube L} {c : X.carrier × unitInterval → Z.bordism.carrier} {h : Z.IsTwoHandle T c}
  {s₀ : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat s₀} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {hd : 0 < n₀.diagram.genus + 1 - 1} {hd' : 0 < n.diagram.genus + 1 - 1}

/-- **The path of the second diagram** on the surface of the first one. -/
theorem eqOn_and_isRegularPath_turned {J : n₀.diagram.StructurePath}
    (hJ : IntertwinesPaths σ.surfaceEquiv.1 J n.path) :
    EqOn J σ.output (Icc 0 1) ∧
      (tripleData σ.toTripleData hd).IsRegularPath 3 0 2 (by decide) J := by
  have hd' := pos_of_turnedTwoHandle' σ
  have hdd : n₀.diagram.genus + 1 - 1 = n.diagram.genus + 1 - 1 := d_eq_of_range_eq
    (P := pointed n.diagram hd') (Q := (triple σ.toTripleData hd).pair 0 2 (by decide))
      (backwards σ) (range_backwards_lower σ _ _)
  obtain ⟨-, -, -, -, -, hm, hm'⟩ := σ.surfaceEquiv.2.1
  have hc := exists_diffeomorph_carries_of_mdifferentiable hm hm' hdd.symm
  have hσ : EqOn J σ.output (Icc 0 1) := fun t ht =>
    FloerTheory.StabilisationExample.eq_of_intertwinesPaths hdd hm' hm (hJ.symm hc)
      (σ.intertwines.symm hc) ht
  exact ⟨hσ, (isRegularPath_turned (h := h)
    { σ with
      output := J
      intertwines := hJ
      isNearlySymmetric := ⟨σ.isNearlySymmetric.1, σ.isNearlySymmetric.2.congr hσ⟩ } hd hd'
    (FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic)).2⟩

variable {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {W : C(n₀.diagram.Surface, Circle)} {W' : C(n.diagram.Surface, Circle)}
  {ε₀ : n₀.diagram.Generator → ℤˣ} {ε : n.diagram.Generator → ℤˣ}
  {S S' : TupleSystem (pointed n₀.diagram hd)}
  (H : AreTurned (E := pointed n₀.diagram hd) W (0 : Fin 1) S S'
    ![n₀.diagram.lower, n₀.diagram.upper, σ.third] ![0, 1, 2])
  (hs : familySpan (turnedMulti σ) 2 ⊓ (familySpan (turnedMulti σ) 0 ⊔
    familySpan (turnedMulti σ) 1) ≤ familySpan (turnedMulti σ) 2 ⊓ familySpan (turnedMulti σ) 0 ⊔
      familySpan (turnedMulti σ) 1)
  {ha : IsDiagramFamily (pointed n₀.diagram hd) σ.third}
  {hx : CurveFamily.Crosses n₀.diagram.lower σ.third}
  {r : CirclePath (E := pointed n₀.diagram hd) S (isDiagramFamily_lower _) (isDiagramFamily_upper _)
    (pointed n₀.diagram hd).crosses (ownSurface n₀ hd)}
  {q : CirclePath (E := pointed n₀.diagram hd) S' (isDiagramFamily_lower _) ha hx
    (ownSurface n₀ hd)}
  (hr₀ : r.2.1 = n₀.path) (hq₀ : IntertwinesPaths σ.surfaceEquiv.1 q.2.1 n.path)
  (h₀ : IsAbsolute o₀ (classTwist W {n₀.diagram.lower}) (n₀.diagram.spinGenerators s₀) ε₀)
include hs hr₀ hq₀ h₀

/-- **The exchange of the upper circles** of a two-handle turned around counts its triangles. -/
theorem exists_circleTurnHom_eq {J₂ : n₀.diagram.StructurePath}
    {oβ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ n₀.diagram.upper)) (torus (range ∘ σ.third))}
    {oγ : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ n₀.diagram.lower)) (torus (range ∘ σ.third))}
    {θ : ↥(torus (range ∘ n₀.diagram.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (τ : TriangleOrientation o₀ oβ oγ n₀.path J₂ σ.output (triangleFamilies
      (range ∘ n₀.diagram.lower) (range ∘ n₀.diagram.upper) (range ∘ σ.third) σ.marked
        σ.nearDiagonal σ.metric n₀.path J₂ σ.output) ∅)
    {K : EndomorphismFamily 𝓘(ℝ, Fin (n₀.diagram.genus + 1 - 1) → ℂ) n₀.diagram.SymProduct}
    (hθ : IsIntegralTopGenerator _ _ n₀.diagram.basepoint σ.marked oβ J₂ θ)
    (hK : K ∈ triangleFamilies (range ∘ n₀.diagram.lower) (range ∘ n₀.diagram.upper)
      (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric n₀.path J₂ σ.output)
    (hreg : Published5.HasRegularTriangles K (torus (range ∘ n₀.diagram.lower))
      (torus (range ∘ n₀.diagram.upper)) (torus (range ∘ σ.third)))
    {C : Set ((turnedMulti σ).Generator 0 2)} {p : (turnedMulti σ).Generator 0 2 → ℤˣ}
    (hC : FlavourLevels.IsClassClosed ((turnedMulti σ).pair 0 2 (by decide)) C)
    (hC' : ∀ v ∈ C, ∀ v' ∈ C, Nonempty ((turnedMulti σ).DiscClass v v'))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve (turnedMulti σ) 0)
      (isSmoothFamily_curve (turnedMulti σ) 2) ((turnedMulti σ).transverse 0 2 (by decide)) oγ
      (classTwist W {n₀.diagram.lower}) C p) :
    ∃ (μ : ℤˣ) (f : ({x : (pointed n₀.diagram hd).Generator | x.1 ∈ S _ _} →₀ ℤ) →ₗ[ℤ]
        ({v : (withCircles _ ha hx).Generator | v.1 ∈ S' n₀.diagram.lower σ.third} →₀ ℤ))
      (hf : (circleComplex (E := pointed n₀.diagram hd) W (0 : Fin 1) r).IsMap
        (circleComplex (E := pointed n₀.diagram hd) W (0 : Fin 1) q) f),
      circleTurnHom (E := pointed n₀.diagram hd) W (0 : Fin 1) H r q =
        ClassComplex.hom f hf ∧
      (∀ x v, f (.single x 1) v ≠ 0 → ∃ y : torsionGenerators (turnedMulti σ) 0 1 2,
        Nonempty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x.1 y.1 v.1)) ∧
      ∀ x v, x.1 ∈ n₀.diagram.spinGenerators s₀ → v.1 ∈ C → f (.single x 1) v =
        (μ * (ε₀ x.1 * p v.1) : ℤˣ) *
          θ.sum fun t k => k * τ.levelCount n₀.diagram.basepoint K x.1 t.1 v.1 (0 + t.2) := by
  have hf := H.areFamilies
  let M := hf.multi
  let Δ₀ : MultiAnalyticData M := tripleData σ.toTripleData hd
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have hA : M.IsAdmissible := isAdmissible_triple σ hd
  obtain ⟨r₁, r₃⟩ : Δ₀.IsRegularPath 3 0 1 (by decide) n₀.path ∧
      Δ₀.IsRegularPath 3 0 2 (by decide) σ.output := isRegularPath_turned σ hd
    (pos_of_turnedTwoHandle' σ) (FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic)
      (FloerTheory.GenericPaths.isRegular_of_mem _ n.mem_generic)
  obtain ⟨hqσ, r₃'⟩ : EqOn q.2.1 σ.output (Icc 0 1) ∧ Δ₀.IsRegularPath 3 0 2 (by decide) q.2.1 :=
    eqOn_and_isRegularPath_turned hq₀
  have r₂ := isRegularPath_of_isTransverse Δ₀ h2 ENNReal.ofNat_ne_top (i := 1) (j := 2)
    (by decide) hθ.1.1.1 hθ.1.2
  have hK' : Δ₀.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 n₀.path J₂ σ.output) 0 1 2 K :=
    isRegularFamily_of_hasRegularTriangles Δ₀ h2 ENNReal.ofNat_ne_top (i := 0) (j := 1) (l := 2)
      (J := trianglePaths (0 : Fin 3) 2 n₀.path J₂ σ.output) (by decide) (by decide) (by decide)
      r₁.path r₂.path r₃.path hK hreg
  obtain ⟨p₂, hp₂, ht₂⟩ := exists_isHatTop_of_hasSubordinatePosition (D := M) (Δ := Δ₀)
    (m := (0 : Fin 1)) (i := 1) (j := 2) (hij := by decide) rfl
    (hA.pair (by decide)) (hasSubordinatePosition_symm (M.isCurveFamily_curve 2).injective
      (fun i => ⟨(M.isCurveFamily_curve 1).continuous i, (M.isCurveFamily_curve 1).injective i⟩)
      σ.surfaceEquiv.2.2.2.2.1.2) hθ
  have hdeg : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators M (0 : Fin 1) 1 2 := by
    obtain ⟨-, -, _, _, -, h₀, -⟩ := hθ
    exact fun t ht => (h₀ t ht).1
  have hset : IsProductSetting M (0 : Fin 1) .hat .hat .hat (i := 0) (j := 1) (l := 2)
      (n₀.diagram.spinGenerators s₀) (torsionGenerators M (0 : Fin 1) 1 2) C :=
    isProductSetting_hat_of (isProductSetting_of_isClassClosed rfl hA (0 : Fin 1)
      (hij := by decide) (by decide) (hil := by decide) (isClassClosed_spinGenerators hd s₀) hC
        (f := .hat) (by simp [Flavour.hat]))
  obtain ⟨μ, Δ, f, hf', hΔ, hφ, hne, hfe⟩ := exists_isSurfaceUpperHom_levelCount (M := M) (Δ := Δ₀)
    (i := 0) (j := 1) (l := 2) (T := {0}) (W := W)
    (J := trianglePaths (0 : Fin 3) 2 n₀.path J₂ σ.output)
    (L := trianglePaths (0 : Fin 3) 2 r.2.1 J₂ q.2.1) (by decide) (by decide) (by decide) hr₀ rfl
    hqσ hs n₀.mem_generic.1 r₂.path r₁
    r₂ r₃ r₃' hK' rfl (by simp) (by simp)
    (H.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl) hset τ
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators n₀.diagram hx hy) hC' h₀ hp₂ hp hdeg
    ht₂
  have e₁ : (markedMultiData (M := M) (ownSurface n₀ hd) Δ).IsRegularPath 3 0 1 (by decide)
      r.2.1 := by
    rw [hr₀]
    exact hΔ ▸ r₁
  have e₂ : (markedMultiData (M := M) (ownSurface n₀ hd) Δ).IsRegularPath 3 0 2 (by decide)
      q.2.1 := hΔ ▸ r₃'
  have e₃ : circleTurnHom (E := pointed n₀.diagram hd) W (0 : Fin 1) H r q =
      ClassComplex.hom f hf' := by
    refine circleTurnHom_eq (E := pointed n₀.diagram hd) W (0 : Fin 1) hf (i := 0) (j := 1)
      (l := 2) H (mem_singleton _) ?_ ?_ e₁ e₂ hφ
    all_goals simp
  exact ⟨μ, f, hf', e₃, hne, hfe⟩

variable (h₁ : IsAbsolute o (classTwist W' {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
  {Φ₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n₀.diagram.Surface}
  {Φ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n₀.diagram.Surface}
  (hΦ₀ : ∀ p, Φ₀ p = p) (hΦ : ∀ p, Φ (σ.surfaceEquiv.1 p) = p)
  (hr : IsCarried (P := pointed n₀.diagram hd) (Q := pointed n₀.diagram hd) Φ₀ (ownPath n₀ hd) r)
  (hq : IsCarried (P := pointed n.diagram hd') (Q := pointed n₀.diagram hd) Φ (ownPath n hd') q)
include hΦ₀

include hΦ in
/-- **The map of a two-handle turned around** is the exchange of the upper circles, if all triangles
from the first structure that end at points of the exchange end in the second one. -/
theorem map_comp_circleCarry_eq
    (hψ : ∀ x ∈ n₀.diagram.spinGenerators s₀,
      ∀ y ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2,
        ∀ v, v.1 ∈ S' n₀.diagram.lower σ.third →
          Nonempty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x y v) →
            ∀ w, Carries σ.surfaceEquiv.1 v.1 w.1 → w ∈ n.diagram.spinGenerators s)
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup n o}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) {hW hW'} :
    SignedGroup.map e.toAddMonoidHom ≫ (ownIso hd' h₁).hom ≫
        circleCarry (P := pointed n.diagram hd') (Q := pointed n₀.diagram hd) (W := W') (W' := W)
          (0 : Fin 1) (0 : Fin 1) hq hW' =
      (ownIso hd h₀).hom ≫ circleCarry (P := pointed n₀.diagram hd) (Q := pointed n₀.diagram hd)
        (W := W) (W' := W) (0 : Fin 1) (0 : Fin 1) hr hW ≫
          circleTurnHom (E := pointed n₀.diagram hd) W (0 : Fin 1) H r q := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Ψ, hθ, hK, hreg, hΨ, hi, hF⟩ := he
  -- the signs of the generators
  obtain ⟨κ₀, hκ₀, hm₀, -⟩ := hr.path
  have hε₀ := isCarrySign_one (D := pointed n₀.diagram hd) (fun i t => hΦ₀ _) (fun i t => hΦ₀ _)
    (W := W) hκ₀ hm₀
  obtain ⟨η, hη⟩ := hq.exists_isCarrySign hW'
  have hg : ∀ (w : n.diagram.Generator) (v : (turnedMulti σ).Generator 0 2),
      Carries σ.surfaceEquiv.1 v.1 w.1 ↔ hq.diagram.generatorEquiv w = v := fun w v =>
    (carries_iff_of_leftInverse hΦ).trans hq.diagram.carries_iff
  obtain ⟨p, hp⟩ : ∃ p : (turnedMulti σ).Generator 0 2 → ℤˣ, ∀ w : n.diagram.Generator,
      p (hq.diagram.generatorEquiv w) = η w * ε w :=
    ⟨fun v => (η * ε) (hq.diagram.generatorEquiv.symm v), fun w =>
      congrArg (η * ε) (hq.diagram.generatorEquiv.symm_apply_apply w)⟩
  have hp' := hasAbsoluteSigns_image (A := (tripleData σ.toTripleData hd).pairData 0 2 (by decide))
    (ha' := isSmoothFamily_curve (turnedMulti σ) 0)
    (hb' := isSmoothFamily_curve (turnedMulti σ) 2) h₁ hq hη (Ψ := Ψ.symm)
    (fun x => (carries_iff_of_leftInverse hΦ).1 (by simpa using hΨ (Ψ.symm x))) hi.symm hp
  have hjoin := joinedPoints_generatorEquiv_iff hq hη
  have hg' := hq.diagram.generatorEquiv.injective
  obtain ⟨μ, f, hf, hfe, hne, hval⟩ := exists_circleTurnHom_eq H hs hr₀ hq₀ h₀ τ hθ hK hreg
    (C := hq.diagram.generatorEquiv '' n.diagram.spinGenerators s)
    (fun v v' hv => by
      obtain ⟨w, rfl⟩ := hq.diagram.generatorEquiv.surjective v
      obtain ⟨w', rfl⟩ := hq.diagram.generatorEquiv.surjective v'
      exact hg'.mem_set_image.trans ((isClassClosed_spinGenerators hd' s w w'
        ((hjoin w w').1 hv)).trans hg'.mem_set_image.symm))
    (by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
      exact (hjoin w w').2 (SpinClass.joined_of_mem_spinGenerators n.diagram hw hw')) hp'
  rw [hfe]
  have hι : ∀ x : n₀.diagram.spinGenerators s₀, (hr.diagram.member hr.mem x).1 = x.1 := fun x =>
    generatorEquiv_eq_self (D := pointed n₀.diagram hd) (fun i t => hΦ₀ _) hr.diagram x.1
  refine map_comp_ownIso_comp_circleCarry (c := fun (x : n₀.diagram.spinGenerators s₀)
    (y : n.diagram.spinGenerators s) => middleCoefficient τ n₀.diagram.basepoint K
      σ.surfaceEquiv.1 θ 1 x.1 y.1.1) (e := e) h₀ hr hε₀ h₁ hq hη hF hf μ (fun x y => ?_)
        fun x v hv => ?_
  · have hb : middleCoefficient τ n₀.diagram.basepoint K σ.surfaceEquiv.1 θ 1 x.1 y.1.1 0 =
        θ.sum fun t k => k * τ.levelCount n₀.diagram.basepoint K x.1 t.1
          (hq.diagram.generatorEquiv y.1) (0 + t.2) :=
      (finsum_eq_single _ (hq.diagram.generatorEquiv y.1) fun v hv => if_neg fun h =>
        hv ((hg y.1 v).1 h).symm).trans ((if_pos ((hg y.1 _).2 rfl)).trans (one_mul _))
    refine (hval (hr.diagram.member hr.mem x) (hq.diagram.member hq.mem y)
      ((hι x).symm ▸ x.2) (mem_image_of_mem _ y.2)).trans ?_
    rw [hb, hι x]
    refine congrArg (· * _) ((congrArg (fun u : ℤˣ => ((μ * (ε₀ x.1 * u) : ℤˣ) : ℤ))
      (hp y.1)).trans ?_)
    rw [Pi.one_apply]
    push_cast
    ring
  · obtain ⟨y, h⟩ := hne _ v hv
    obtain ⟨w, hw⟩ := hq.diagram.generatorEquiv.surjective v.1
    exact ⟨⟨w, hψ _ ((hι x).symm ▸ x.2) _ y.2 _ v.2 h w ((hg w _).2 hw)⟩, Subtype.ext hw⟩

/-- **The exchange of the upper circles** of a two-handle turned around is zero on a structure, if
no triangle from it ends at a point of the exchange. -/
theorem map_zero_comp_circleCarry_eq {o' : n.diagram.Orientations}
    {e : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
      n.diagram.integralHomology o' n.path .hat univ} (he : IsIntegralTwoHandleMap σ o₀ o' e)
    (hψ : ∀ x ∈ n₀.diagram.spinGenerators s₀,
      ∀ y ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2,
        ∀ v, v.1 ∈ S' n₀.diagram.lower σ.third →
          IsEmpty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x y v)) {hW hW'} :
    SignedGroup.map (0 : integralGroup n₀ o₀ →+ integralGroup n o) ≫ (ownIso hd' h₁).hom ≫
        circleCarry (P := pointed n.diagram hd') (Q := pointed n₀.diagram hd) (W := W') (W' := W)
          (0 : Fin 1) (0 : Fin 1) hq hW' =
      (ownIso hd h₀).hom ≫ circleCarry (P := pointed n₀.diagram hd) (Q := pointed n₀.diagram hd)
        (W := W) (W' := W) (0 : Fin 1) (0 : Fin 1) hr hW ≫
          circleTurnHom (E := pointed n₀.diagram hd) W (0 : Fin 1) H r q := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Ψ, hθ, hK, hreg, -⟩ := he
  obtain ⟨κ₀, hκ₀, hm₀, -⟩ := hr.path
  have hε₀ := isCarrySign_one (D := pointed n₀.diagram hd) (fun i t => hΦ₀ _) (fun i t => hΦ₀ _)
    (W := W) hκ₀ hm₀
  obtain ⟨η, hη⟩ := hq.exists_isCarrySign hW'
  obtain ⟨μ, f, hf, hfe, hne, -⟩ := exists_circleTurnHom_eq H hs hr₀ hq₀ h₀ τ hθ hK hreg (C := ∅)
    (p := 1) (fun _ _ _ => Iff.rfl) (fun _ h => h.elim) (fun _ h => h.elim)
  rw [hfe]
  have hz : ∀ (x : n₀.diagram.spinGenerators s₀) v,
      f (.single (hr.diagram.member hr.mem x) 1) v = 0 := fun x v => by
    by_contra hv
    obtain ⟨y, ⟨ψ⟩⟩ := hne _ v hv
    have hx : (hr.diagram.member hr.mem x).1 = x.1 :=
      generatorEquiv_eq_self (D := pointed n₀.diagram hd) (fun i t => hΦ₀ _) hr.diagram x.1
    exact (hψ _ (hx.symm ▸ x.2) _ y.2 _ v.2).false ψ
  exact map_comp_ownIso_comp_circleCarry (c := fun (_ : n₀.diagram.spinGenerators s₀)
    (_ : n.diagram.spinGenerators s) _ => 0) (e := 0) h₀ hr hε₀ h₁ hq hη
      inducesOnHomology_levelMap_zero hf μ (fun x y => (hz x _).trans (mul_zero _).symm)
        fun x v hv => (hv (hz x v)).elim

end RefinedNotions.SignedNaturality
