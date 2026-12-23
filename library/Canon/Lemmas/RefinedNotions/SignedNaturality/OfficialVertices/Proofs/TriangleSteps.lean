/-
Changes of circles for the signed complexes of vertices.
-/
import Canon.Lemmas.FloerTheory.StabilisationExample.PathUnique
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.SignedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnSurfaces
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.ReorderedMulti

/-!
# Changes of circles for the signed complexes of vertices

The isomorphism of Floer groups over the integers of a change of the lower or of the upper circles
counts the triangles of a regular family with a top generator in one corner.  On the signed
complexes of the two vertices it is the morphism of a hat top between the complexes of two pairs of
families of circles on the first surface, followed by the diffeomorphism of the surfaces.

## Main results

* `RefinedNotions.SignedNaturality.exists_upper_comp_ownIso`: changes of the upper circles.
* `RefinedNotions.SignedNaturality.exists_lower_comp_ownIso`: changes of the lower circles.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence StatementNotions
open FurtherTheory.TriangleEdges FurtherProofs.OpenBook
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerTheory.TriangleEdges (triple tripleData upperOutput lowerOutput isTransport_upperOutput
  isTransport_lowerOutput windingSpan_eq_of_areEquivalentFamilies)
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Orientation (exists_joiningPath)
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}

/-- **The path of the last corner**: another path that is carried to the path of the vertex agrees
with it and is regular, too. -/
theorem eqOn_and_isMinusRegular {E : AnalyticDiagram X.orientation} (hE : 0 < E.genus + 1 - 1)
    (hd' : 0 < n'.diagram.genus + 1 - 1) {J J₁ : E.StructurePath}
    {k : E.Surface ≃ₜ n'.diagram.Surface}
    (ht : IsTransport (BasedDiffeomorphism.id X).toDiffeomorph E J n'.diagram n'.path k)
    (hJ₁ : IntertwinesPaths k J₁ n'.path) :
    EqOn J₁ J (Icc 0 1) ∧ (AnalyticBridge.pointed E hE).IsMinusRegular 3 J₁ := by
  have hc := exists_diffeomorph_carries_of_mdifferentiable (n := E.genus + 1 - 1)
    (n' := n'.diagram.genus + 1 - 1) ht.2.1 ht.2.2.1 (by rw [ht.1.1])
  exact ⟨fun r hr => FloerTheory.StabilisationExample.eq_of_intertwinesPaths
      (congrArg (· + 1 - 1) ht.1.1.symm) ht.2.2.1 (by simpa using ht.2.1) (hJ₁.symm hc)
      (ht.2.2.2.symm hc) hr,
    isMinusRegular_transport (isTransport_id_symm (J := J₁) ⟨ht.1, ht.2.1, ht.2.2.1, hJ₁⟩) hd' hE
      n'.mem_generic.1.1 (FloerTheory.GenericPaths.isRegular_of_mem hd' n'.mem_generic).2⟩

variable {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {ε : n.diagram.Generator → ℤˣ} {ε' : n'.diagram.Generator → ℤˣ}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
  (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
  {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}

/-- **Changes of the upper circles** are morphisms of hat tops in the second corner. -/
theorem exists_upper_comp_ownIso {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedUpperMap σ o o' e.toLinearMap) (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![n.diagram.lower, n.diagram.upper, σ.third] {0} {1, 2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) hc hx (ownSurface n hd)}
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hW} :
    ∃ φ : (ownComplex hd W).group ⟶
        (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) q).group,
      (∃ Δ : MultiAnalyticData H.choose.multi,
        (markedMultiData (M := H.choose.multi) (ownSurface n hd) Δ).IsRegularPath 3 0 1 (by decide)
          (ownPath n hd).2.1 ∧
        (markedMultiData (M := H.choose.multi) (ownSurface n hd) Δ).IsRegularPath 3 0 2 (by decide)
          q.2.1 ∧
        IsSurfaceUpperHom (M := H.choose.multi) (i := 0) (j := 1) (l := 2) W {0} (0 : Fin 1)
          (by decide) (by decide) (by decide) (H.choose.gens (spinTuples s n.diagram) 0 1)
          (H.choose.gens (spinTuples s n.diagram) 0 2) Δ (ownPath n hd).2.1 q.2.1 φ) ∧
      officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫ φ ≫
        circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Φ, hθ, hK, hreg, hΦ, hi, hF⟩ := he
  let M := H.choose.multi
  let Δ₀ : MultiAnalyticData M := tripleData σ.toTripleData hd
  obtain ⟨r₁, r₃⟩ : Δ₀.IsRegularPath 3 0 1 (by decide) n.path ∧
      Δ₀.IsRegularPath 3 0 2 (by decide) σ.output :=
    isRegularPath_upper σ hd n.mem_generic n'.mem_generic
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have r₂ := isRegularPath_of_isTransverse Δ₀ hp ENNReal.ofNat_ne_top (i := 1) (j := 2)
    (by decide) hθ.1.1.1 hθ.1.2
  have hK' : Δ₀.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K :=
    isRegularFamily_of_hasRegularTriangles Δ₀ hp ENNReal.ofNat_ne_top (i := 0) (j := 1) (l := 2)
      (J := trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) (by decide) (by decide) (by decide)
      r₁.path r₂.path r₃.path hK hreg
  -- the path of the last corner
  obtain ⟨κ, -, hm, hqκ⟩ := hq.path
  obtain rfl : κ = σ.surfaceEquiv := Homeomorph.ext fun p => (hm p).trans (hΨ p)
  have ht := isTransport_upperOutput hd σ
  obtain ⟨hqσ, hmin⟩ := eqOn_and_isMinusRegular (E := upperOutput hd σ) hd hd' ht hqκ
  have r₃' : Δ₀.IsRegularPath 3 0 2 (by decide) q.2.1 :=
    isRegularPath_of_isMinusRegular _ _ (σ.isNearlySymmetric.2.congr hqσ) hmin
  -- the absolute signs
  obtain ⟨p₂, hp₂, ht₂⟩ := exists_isHatTop_zeroPart (D := M) (Δ := Δ₀) (m := (0 : Fin 1)) (i := 1)
    (j := 2) (l := 0) H.choose_spec.one H.choose_spec.upper (by decide) (by decide) (by decide)
    hθ
  obtain ⟨r, hr, key⟩ := exists_officialHom_eq h h' hΨ hq hW (ha' := isSmoothFamily_curve M 0)
    (hb' := isSmoothFamily_curve M 2) (𝒥 := nearlySymmetricFor σ.nearDiagonal σ.metric)
    (fun J hJ => isTamedPath_of_mem Δ₀ (i := 0) (j := 2) (by decide) hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath (upperOutput hd σ)
      (show 0 < n.diagram.genus by omega) h₀ h₁)
    hΦ hi fun v y hv => mem_spinGenerators_iff_of_carries (D := upperOutput hd σ)
      (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1 (x := v) hv
  -- the official numbers of triangles
  have hcor : IsUpperCorner M (0 : Fin 1) (H.choose.gens (spinTuples s n.diagram) 0 1)
      (H.choose.gens (spinTuples s n.diagram) 0 2) :=
    isUpperCorner (H.choose_spec.halfUpper (i := 0) rfl) Δ₀ (j := 1) (l := 2) (by simp) (by simp)
      (by decide)
  have hdeg : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators M (0 : Fin 1) 1 2 := by
    obtain ⟨-, -, _, _, -, h₀, -⟩ := hθ
    exact fun t ht => (h₀ t ht).1
  obtain ⟨c, Δ, f, hf, hΔ, hφ, -, hfe⟩ := exists_isSurfaceUpperHom_levelCount (M := M) (Δ := Δ₀)
    (i := 0) (j := 1) (l := 2) (T := {0}) (W := W)
    (J := trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output)
    (L := trianglePaths (0 : Fin 3) 2 n.path J₂ q.2.1) (by decide) (by decide) (by decide) rfl rfl
    hqσ (inf_le_left.trans ((windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent).ge.trans
      le_sup_right)) n.mem_generic.1 r₂.path r₁ r₂ r₃ r₃' hK' rfl (by simp) (by simp) hcor
    hcor.product τ
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators n.diagram hx hy)
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators (upperOutput hd σ) hx hy) h hp₂ hr hdeg
    ht₂
  exact ⟨ClassComplex.hom _ hf, ⟨Δ, hΔ ▸ r₁, hΔ ▸ r₃', hφ⟩, key
    (F := fun x v m => ((1 : Gen n.diagram.lower σ.third → ℤˣ) v : ℤ) *
      θ.sum fun q k => k * τ.levelCount n.diagram.basepoint K x.1 q.1 v (m + (q.2 : ℤ))) hF hf c
    fun x v => (hfe x v x.2 v.2).trans
      (congrArg (((c * (ε x.1 * r v.1) : ℤˣ) : ℤ) * ·) (one_mul _).symm)⟩

/-- **Changes of the lower circles** are morphisms of hat tops in the first corner. -/
theorem exists_lower_comp_ownIso {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedLowerMap σ o o' e.toLinearMap) (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![σ.third, n.diagram.lower, n.diagram.upper] {0, 1} {2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      hc (isDiagramFamily_upper _) hx (ownSurface n hd)}
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hW} :
    ∃ φ : (ownComplex hd W).group ⟶
        (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) q).group,
      (∃ Δ : MultiAnalyticData H.choose.multi,
        (markedMultiData (M := H.choose.multi) (ownSurface n hd) Δ).IsRegularPath 3 1 2 (by decide)
          (ownPath n hd).2.1 ∧
        (markedMultiData (M := H.choose.multi) (ownSurface n hd) Δ).IsRegularPath 3 0 2 (by decide)
          q.2.1 ∧
        IsSurfaceLowerHom (M := H.choose.multi) (i := 0) (j := 1) (l := 2) W {0, 1} (0 : Fin 1)
          (by decide) (by decide) (by decide) (H.choose.gens (spinTuples s n.diagram) 1 2)
          (H.choose.gens (spinTuples s n.diagram) 0 2) Δ (ownPath n hd).2.1 q.2.1 φ) ∧
      officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫ φ ≫
        circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW := by
  obtain ⟨J₂, oα, oγ, θ, τ, K, Φ, hθ, hK, hreg, hΦ, hi, hF⟩ := he
  let M := H.choose.multi
  obtain ⟨u₁, u₃⟩ := isRegularPath_lower σ hd n.mem_generic n'.mem_generic
  have hι : Function.Surjective ![(2 : Fin 3), 0, 1] := by decide
  have hπ : ∀ i k, range (![σ.third, n.diagram.lower, n.diagram.upper] i k) =
      range ((triple σ.toTripleData hd).curve (![2, 0, 1] i) (Equiv.refl _ k)) := by
    intro i k
    fin_cases i <;> rfl
  let Δ₀ : MultiAnalyticData M := AreFamilies.reorderedData (M := triple σ.toTripleData hd) (a := 0)
    (b := 1) (hab := by decide) H.choose hι hπ (tripleData σ.toTripleData hd)
  have r₂ : Δ₀.IsRegularPath 3 1 2 (by decide) n.path :=
    AreFamilies.isRegularPath_reorderedData (M := triple σ.toTripleData hd) (a := 0)
      (b := 1) (hab := by decide) H.choose hι hπ u₁
  have r₃ : Δ₀.IsRegularPath 3 0 2 (by decide) σ.output :=
    AreFamilies.isRegularPath_reorderedData (M := triple σ.toTripleData hd) (a := 0)
      (b := 1) (hab := by decide) H.choose hι hπ u₃
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have r₁ := isRegularPath_of_isTransverse Δ₀ hp ENNReal.ofNat_ne_top (i := 0) (j := 1)
    (by decide) hθ.1.1.1 hθ.1.2
  have hK' : Δ₀.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 J₂ n.path σ.output) 0 1 2 K :=
    isRegularFamily_of_hasRegularTriangles Δ₀ hp ENNReal.ofNat_ne_top (i := 0) (j := 1) (l := 2)
      (J := trianglePaths (0 : Fin 3) 2 J₂ n.path σ.output) (by decide) (by decide) (by decide)
      r₁.path r₂.path r₃.path hK hreg
  -- the path of the last corner
  obtain ⟨κ, -, hm, hqκ⟩ := hq.path
  obtain rfl : κ = σ.surfaceEquiv := Homeomorph.ext fun p => (hm p).trans (hΨ p)
  have ht := isTransport_lowerOutput hd σ
  obtain ⟨hqσ, hmin⟩ := eqOn_and_isMinusRegular (E := lowerOutput hd σ) hd hd' ht hqκ
  have r₃' : Δ₀.IsRegularPath 3 0 2 (by decide) q.2.1 :=
    isRegularPath_of_isMinusRegular _ _ (σ.isNearlySymmetric.2.congr hqσ) hmin
  -- the absolute signs
  obtain ⟨p₁, hp₁, ht₁⟩ := exists_isHatTop_zeroPart (D := M) (Δ := Δ₀) (m := (0 : Fin 1)) (i := 0)
    (j := 1) (l := 2) H.choose_spec.one H.choose_spec.lower (by decide) (by decide) (by decide)
    hθ
  obtain ⟨r, hr, key⟩ := exists_officialHom_eq h h' hΨ hq hW (ha' := isSmoothFamily_curve M 0)
    (hb' := isSmoothFamily_curve M 2) (𝒥 := nearlySymmetricFor σ.nearDiagonal σ.metric)
    (fun J hJ => isTamedPath_of_mem Δ₀ (i := 0) (j := 2) (by decide) hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath (lowerOutput hd σ)
      (show 0 < n.diagram.genus by omega) h₀ h₁)
    hΦ hi fun v y hv => mem_spinGenerators_iff_of_carries (D := lowerOutput hd σ)
      (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1 (x := v) hv
  -- the official numbers of triangles
  have hcor : IsLowerCorner M (0 : Fin 1) (H.choose.gens (spinTuples s n.diagram) 1 2)
      (H.choose.gens (spinTuples s n.diagram) 0 2) :=
    isLowerCorner (H.choose_spec.halfLower (l := 2) rfl) Δ₀ (j := 0) (l := 1) (by simp) (by simp)
      (by decide)
  have hdeg : ∀ t ∈ θ.support, t.1 ∈ torsionGenerators M (0 : Fin 1) 0 1 := by
    obtain ⟨-, -, _, _, -, h₀, -⟩ := hθ
    exact fun t ht => (h₀ t ht).1
  obtain ⟨c, Δ, f, hf, hΔ, hφ, hfe⟩ := exists_isSurfaceLowerHom_levelCount (M := M) (Δ := Δ₀)
    (i := 0) (j := 1) (l := 2) (T := {0, 1}) (W := W)
    (J := trianglePaths (0 : Fin 3) 2 J₂ n.path σ.output)
    (L := trianglePaths (0 : Fin 3) 2 J₂ n.path q.2.1) (by decide) (by decide) (by decide) rfl rfl
    hqσ (inf_le_right.trans (sup_le ((windingSpan_eq_of_areEquivalentFamilies
      σ.isEquivalent).ge.trans le_sup_right) le_sup_right)) r₁.path n.mem_generic.1 r₁ r₂ r₃ r₃' hK'
    (by simp) (by simp) (by simp) hcor τ
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators n.diagram hx hy)
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators (lowerOutput hd σ) hx hy) hp₁ h hr hdeg
    ht₁
  exact ⟨ClassComplex.hom _ hf, ⟨Δ, hΔ ▸ r₂, hΔ ▸ r₃', hφ⟩, key
    (F := fun x v m => ((1 : Gen σ.third n.diagram.upper → ℤˣ) v : ℤ) *
      θ.sum fun q k => k * τ.levelCount n.diagram.basepoint K q.1 x.1 v (m + (q.2 : ℤ))) hF hf c
    fun x v => (hfe x v).trans (congrArg (((c * (ε x.1 * r v.1) : ℤˣ) : ℤ) * ·) (one_mul _).symm)⟩

end RefinedNotions.SignedNaturality
