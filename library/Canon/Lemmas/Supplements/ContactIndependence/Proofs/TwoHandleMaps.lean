/-
The map of a turned two-handle over the integers exists.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.IntegralTriples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedImages
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedPaths
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.ReducedMap

/-!
# The maps of turned two-handles over the integers exist

At regular paths of the two diagrams a turned two-handle has a map over the integers for every path
of the middle corner with a top generator and every regular family over the triangle.  The first
system of orientations is a given one at the generators of one `Spin^c` structure.  The coefficients
of the map are known modulo two, and where there is at most one triangle.

## Main results

* `Supplements.ContactIndependence.exists_inducesOnHomology_hat`: maps of hat homology.
* `Supplements.ContactIndependence.exists_isIntegralTwoHandleMap_of_isRegularFamily`: the map for
  given choices.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FurtherProofs.ContactClass
open FarFloer.ContactIndependence (IsIntegralTwoHandleMap IsIntegralTopGenerator
  IsImageOrientation TriangleOrientation middleCoefficient triangleFamilies)
open FarFloer.Signs (restrictPaths IsTamedTriangleFamily isTamedPath_of_isPath
  diskSign_eq_of_sign_eq)
open FloerTheory.TriangleEdges (triple tripleData levelMap_commute)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace Supplements.ContactIndependence

section Hat

variable {R : Type*} [CommRing R] {A B C : Type*}

/-- The values at zero of coefficients. -/
private def atZero (d : A → B → ℤ → R) (x : A) (y : B) (n : ℤ) : R := if n = 0 then d x y 0 else 0

private theorem atZero_of_neg (d : A → B → ℤ → R) (x : A) (y : B) (n : ℤ) (hn : n < 0) :
    atZero d x y n = 0 :=
  if_neg hn.ne

/-- On hat complexes only the values at zero matter. -/
private theorem levelMap_atZero [Finite B] (d : A → B → ℤ → R) :
    levelMap (atZero d) Flavour.hat.levels = levelMap d Flavour.hat.levels := by
  have hs : ∀ d : A → B → ℤ → R, FlavourLevels.IsSummable d Flavour.hat.levels := fun _ _ _ _ _ =>
    (finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, k⟩ => ?_
  have h0 : (i : ℤ) - k = 0 := by
    rw [show (i : ℤ) = 0 from i.2, show (k : ℤ) = 0 from k.2, sub_zero]
  simp [FlavourLevels.levelMap_single_apply (hs _), h0, atZero]

private theorem convolve_atZero (d : A → B → ℤ → R) (e : B → C → ℤ → R) (x : A) (y : C) (n : ℤ) :
    FlavourLevels.convolve (atZero d) (atZero e) x y n =
      if n = 0 then ∑ᶠ q, d x q 0 * e q y 0 else 0 := by
  unfold FlavourLevels.convolve
  split_ifs with hn
  · subst hn
    simp [atZero]
  · refine finsum_eq_zero_of_forall_eq_zero fun q => Finset.sum_eq_zero fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [atZero, hn]
    · simp [atZero, hk]

/-- **Maps of hat homology** from coefficients that at zero are those of a chain map, read through
names of the generators. -/
theorem exists_inducesOnHomology_hat [Finite A] [Finite B] {A' B' : Type*} (e : A ≃ A')
    (e' : B ≃ B') {c : A → A → ℤ → R} {c' : B → B → ℤ → R} {C : A' → A' → ℤ → R}
    {C' : B' → B' → ℤ → R} {F : A' → B' → ℤ → R}
    (h : FlavourLevels.convolve C F = FlavourLevels.convolve F C')
    (hc : ∀ x y, c x y 0 = C (e x) (e y) 0) (hc' : ∀ x y, c' x y 0 = C' (e' x) (e' y) 0) :
    ∃ m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels,
      ∀ f : A → B → ℤ → R, (∀ x y, f x y 0 = F (e x) (e' y) 0) →
        InducesOnHomology (levelMap f Flavour.hat.levels) m := by
  set f : A → B → ℤ → R := fun x y => F (e x) (e' y)
  have hf : ∀ x y, f x y 0 = F (e x) (e' y) 0 := fun _ _ => rfl
  have hsum : ∀ x y, ∑ᶠ q, c x q 0 * f q y 0 = ∑ᶠ q, f x q 0 * c' q y 0 := fun x y => by
    have := congrFun₃ h (e x) (e' y) 0
    simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_zero] at this
    simp only [hc, hf, hc']
    exact (finsum_comp_equiv e (f := fun q => C (e x) q 0 * F q (e' y) 0)).trans
      (this.trans (finsum_comp_equiv e' (f := fun q => F (e x) q 0 * C' q (e' y) 0)).symm)
  obtain ⟨hd, hU⟩ := levelMap_commute Flavour.hat (atZero_of_neg c) (atZero_of_neg f)
    (atZero_of_neg c') (fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num))
    (funext₃ fun x y n => by rw [convolve_atZero, convolve_atZero, hsum])
  rw [levelMap_atZero f] at hd hU
  have hl : levelDifferential (atZero c) Flavour.hat.levels =
    levelDifferential c Flavour.hat.levels := levelMap_atZero c
  have hl' : levelDifferential (atZero c') Flavour.hat.levels =
    levelDifferential c' Flavour.hat.levels := levelMap_atZero c'
  rw [hl, hl'] at hd
  obtain ⟨m, hm⟩ := exists_inducesOnHomology hd hU
  refine ⟨m, fun f' hf' => ?_⟩
  rwa [← levelMap_atZero f', show atZero f' = atZero f from funext₃ fun x y n => by
    simp only [atZero, hf', hf], levelMap_atZero f]

end Hat

section Coefficient

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P : Set ↥(torus a ∩ torus b)} {S' : Type*} [TopologicalSpace S'] {d' : ℕ}

/-- The coefficients with one generator in the middle corner, read through an identification of the
surfaces. -/
theorem middleCoefficient_single_of_carries
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P) (z : S)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (h : S ≃ₜ S')
    (x : ↥(torus a ∩ torus b)) (t : ↥(torus b ∩ torus c)) {v : ↥(torus a ∩ torus c)}
    {y : SymmetricProductSpace S' d'} (hv : Carries h v.1 y) (n : ℤ) :
    middleCoefficient τ z K h (Finsupp.single (t, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x y n =
      τ.levelCount z K x t v n := by
  refine (finsum_eq_single _ v fun w hw => if_neg fun hw' =>
    hw (Subtype.ext (Carries.unique hw'.symm hv.symm))).trans ((if_pos hv).trans ?_)
  simp

end Coefficient

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **The map of a turned two-handle over the integers for given systems** of orientations of discs
and triangles, with a top generator over the integers from which the discs cancel.  The system of
the second diagram is the image of that of the last corner, and the coefficients `F` of the map are
the numbers of triangles. -/
theorem exists_isIntegralTwoHandleMap_of_triangleOrientation [Fact (1 ≤ (3 : ℝ≥0∞))]
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}
    (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J) {J₂ : D₀.StructurePath}
    (h₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {top : (triple σ.toTripleData hd).Generator 1 2}
    {oab : TamedOrientations ((triple σ.toTripleData hd).pair 0 1 (by decide))}
    {obc : TamedOrientations ((triple σ.toTripleData hd).pair 1 2 (by decide))}
    {oac : TamedOrientations ((triple σ.toTripleData hd).pair 0 2 (by decide))}
    (hθ : IsIntegralTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint σ.marked
      (onData (tripleData σ.toTripleData hd) (a := 1) (b := 2) (by decide) obc) J₂
        (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1))
    {L : (triple σ.toTripleData hd).FamilyOn} (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L)
    {τ : TriangleOrientation oab obc oac J₀ J₂ σ.output {K | IsTamedTriangleFamily
      (torus (range ∘ (triple σ.toTripleData hd).curve 0))
      (torus (range ∘ (triple σ.toTripleData hd).curve 1))
      (torus (range ∘ (triple σ.toTripleData hd).curve 2)) K} ∅}
    (hcomm : FlavourLevels.convolve (discCount (range ∘ (triple σ.toTripleData hd).curve 0)
        (range ∘ (triple σ.toTripleData hd).curve 1) D₀.basepoint oab J₀)
          (fun x v => τ.levelCount D₀.basepoint L x top v) =
      FlavourLevels.convolve (fun x v => τ.levelCount D₀.basepoint L x top v)
        (discCount (range ∘ (triple σ.toTripleData hd).curve 0)
          (range ∘ (triple σ.toTripleData hd).curve 2) D₀.basepoint oac σ.output)) :
    ∃ (o : D.Orientations)
      (m : D₀.integralHomology (restrictPaths oab fun _ => D₀.isTamedPath) J₀ Flavour.hat univ
        →ₗ[ℤ[X]] D.integralHomology o J Flavour.hat univ)
      (F : D₀.Generator → D.Generator → ℤ) (Φ : D₀.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ),
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct),
      IsIntegralTwoHandleMap σ _ o m ∧
      InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
        (y : (univ : Set D.Generator)) (_ : ℤ) => F x.1 y.1) Flavour.hat.levels) m ∧
      (∀ x y (v : (triple σ.toTripleData hd).Generator 0 2), Carries σ.surfaceEquiv.1 v.1 y.1 →
        F x y = τ.levelCount D₀.basepoint L x top v 0 ∧
        (F x y ≠ 0 → ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ 0 ∧
            IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ).Nonempty) ∧
        ({u | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (∀ μ, IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ μ ↔
              μ = 0) ∧
            u ∈ triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ}.ncard = 1 →
          IsUnit (F x y))) ∧
      (∀ x, Carries σ.surfaceEquiv.1 x (Φ x)) ∧
      IsImageOrientation Φ σ.output J
        (onData (tripleData σ.toTripleData hd) (a := 0) (b := 2) (by decide) oac) o ∧
      MatchCounts σ.surfaceEquiv.1 univ D₀.basepoint D.basepoint σ.output J
        (onData (tripleData σ.toTripleData hd) (a := 0) (b := 2) (by decide) oac) o := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let N := triple σ.toTripleData hd
  let Δ : MultiAnalyticData N := tripleData σ.toTripleData hd
  have h₁ := (isRegularPath_turned σ hd hd' hJ₀ hJ).1
  have h₃ := (isRegularPath_turned σ hd hd' hJ₀ hJ).2
  have hL' : L ∈ triangleFamilies (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric J₀ J₂ σ.output := by
    obtain ⟨-, T, -, hT⟩ := id hL
    exact ⟨T, hT⟩
  have t₁ : ∀ P : D₀.StructurePath,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D₀.nearDiagonal D₀.metric P →
        IsTamedPath (torus (range ∘ D₀.lower)) (torus (range ∘ D₀.upper)) P :=
    fun _ => D₀.isTamedPath
  let τ' := StatementNotions.restrictTriangles (G := ∅) τ t₁
    (fun P (h : (Δ.pairData 1 2 h12).IsPath P) => isTamedPath_of_isPath h)
    (fun P (h : (Δ.pairData 0 2 h02).IsPath P) => isTamedPath_of_isPath h)
    (triangleFamilies_subset Δ (i := 0) (j := 1) (l := 2) J₀ J₂ σ.output)
    fun x hx => absurd hx (notMem_empty x)
  have hfr := exists_framedTori (N.pair 0 2 h02).isCurveFamily_lower
    (N.pair 0 2 h02).isCurveFamily_upper (N.pair 0 2 h02).crosses (N.pair 0 2 h02).contMDiff_lower
    (N.pair 0 2 h02).contMDiff_upper
  obtain ⟨F, hF⟩ := hfr
  have hext : ExtendsToTamed {P | (Δ.pairData 0 2 h02).IsPath P} (torus (range ∘ N.curve 0))
      (torus (range ∘ N.curve 2)) :=
    ⟨fun P (h : (Δ.pairData 0 2 h02).IsPath P) => isTamedPath_of_isPath h, fun o =>
      (exists_tamedExtension (A := Δ.pairData 0 2 h02) o).imp fun _ ho J hJ _ _ φ r b hr hb =>
        ho φ J r b hJ hr hb⟩
  have hl := range_backwards_lower σ hd hd'
  have hu := range_backwards_upper σ hd hd'
  have himage := exists_isImageOrientation_of_intertwinesPaths
    (h := σ.surfaceEquiv.1) (a := N.curve 0) (b := N.curve 2) (a' := D.lower) (b' := D.upper)
    σ.surfaceEquiv.2.1.2.2.2.2.2.1 σ.surfaceEquiv.2.1.2.2.2.2.2.2
    (d_eq_of_range_eq (P := pointed D hd') (Q := N.pair 0 2 h02) (backwards σ) hl).symm
    (N.curve_disjoint 0) (N.curve_disjoint 2)
    (disjoint_circles (X := TurnedTwoHandleTriple.reversed X) D).1
    (disjoint_circles (X := TurnedTwoHandleTriple.reversed X) D).2
    σ.surfaceEquiv.2.1.1 σ.surfaceEquiv.2.1.2.1 (FarFloer.Signs.hasTransports_of_tamed hF hext.1)
    hext (extendsToTamed (X := TurnedTwoHandleTriple.reversed X) D) h₃.path
    (fun K hK => hJ.1.congr hK) σ.intertwines σ.surfaceEquiv.2.1.2.2.2.1 univ
  obtain ⟨Φ, hΦ, himg, -⟩ := himage
  have himg := himg (onData Δ h02 oac)
  obtain ⟨o, ho, hmatch⟩ := himg
  -- the coefficients
  have hE := exists_carriedGenerators (P := pointed D hd') (Q := N.pair 0 2 h02) (backwards σ) hl hu
  obtain ⟨E, hE⟩ := hE
  have hcar : ∀ y : D.Generator, Carries σ.surfaceEquiv.1 (E y).1 y.1 := fun y => (hE y).symm
  have hcoeff : ∀ (x : D₀.Generator) (y : D.Generator) (v : N.Generator 0 2) (n : ℤ),
      Carries σ.surfaceEquiv.1 v.1 y.1 → middleCoefficient τ' D₀.basepoint L σ.surfaceEquiv.1
        (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x y.1 n =
          τ.levelCount D₀.basepoint L x top v n := fun x y v n hv =>
    (middleCoefficient_single_of_carries τ' D₀.basepoint L σ.surfaceEquiv.1 x top hv n).trans
      (StatementNotions.signedCount_restrictTriangles τ _ _ _ _ _ hL' _)
  have e₀ : ∀ x q : D₀.Generator, AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ D₀.lower) (range ∘ D₀.upper) D₀.basepoint J₀ x.1 q.1
      (fun φ O => CoherentOrientation.diskSign (restrictPaths oab t₁) (x := x) (y := q) J₀ φ O) 0 =
        discCount (range ∘ N.curve 0) (range ∘ N.curve 1) (N.w 0) oab J₀ x q 0 := fun x q =>
    congrArg (AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D₀.lower)
      (range ∘ D₀.upper) D₀.basepoint J₀ x.1 q.1 · 0) (funext₂ fun φ O =>
        diskSign_eq_of_sign_eq (o := oab) (o' := restrictPaths oab t₁) (t₁ _ hJ₀.1) hJ₀.1
          (fun _ _ _ _ => rfl) O)
  have e₃ : ∀ q y : D.Generator, AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J q.1 y.1
      (fun φ O => CoherentOrientation.diskSign o (x := q) (y := y) J φ O) 0 =
        discCount (range ∘ N.curve 0) (range ∘ N.curve 2) (N.w 0) oac σ.output (E q) (E y) 0 :=
    fun q y => (if_neg (lt_irrefl 0)).trans ((hmatch _ (mem_univ _) _ (mem_univ _) q y (hcar q)
      (hcar y)).trans ((if_neg (lt_irrefl 0)).symm.trans
        (congrFun₃ (pairCount_onData Δ h02 oac h₃.path (N.w 0)) (E q) (E y) 0)))
  have : Finite (univ : Set D₀.Generator) :=
    @Subtype.finite _ (AnalyticBridge.finite_generator D₀) _
  have : Finite (univ : Set D.Generator) := @Subtype.finite _ (AnalyticBridge.finite_generator D) _
  have hmaps := exists_inducesOnHomology_hat (Equiv.Set.univ D₀.Generator)
    ((Equiv.Set.univ D.Generator).trans E) hcomm (fun x y => e₀ x.1 y.1) fun x y => e₃ x.1 y.1
  obtain ⟨m, hm⟩ := hmaps
  have hval := fun (x : D₀.Generator) (y : D.Generator) => hcoeff x y (E y) 0 (hcar y)
  refine ⟨o, m, fun x y => middleCoefficient τ' D₀.basepoint L σ.surfaceEquiv.1
    (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x y.1 0, Φ, ?_,
    hm (fun x y _ => _) fun x y => hval x.1 y.1, fun x y v hv => ⟨hcoeff x y v 0 hv, ?_⟩, hΦ, ho,
    hmatch⟩
  · exact ⟨J₂, onData Δ h12 obc, onData Δ h02 oac, _, τ', L, Φ, hθ, hL',
      hasRegularTriangles_of_isRegularFamily Δ h01 h12 h02 (by norm_num) ENNReal.ofNat_ne_top h₁ h₂
        h₃ hL, hΦ, ho, hm (fun x y => middleCoefficient τ' D₀.basepoint L σ.surfaceEquiv.1
          (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) 1 x.1 y.1.1) fun x y => hval x.1 y.1⟩
  · simp only [hcoeff x y v 0 hv]
    exact ⟨exists_triangle_of_levelCount_ne_zero (N := N) (i := 0) (j := 1) (l := 2) τ D₀.basepoint,
      isUnit_levelCount Δ h01 h12 h02 rfl 0
        (J := FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) τ h₁ h₂ h₃
          hL (triangleFamilies_subset Δ (i := 0) (j := 1) (l := 2) J₀ J₂ σ.output hL')⟩

/-- **The map of a turned two-handle over the integers for given choices**: a path of the middle
corner with a top generator over the integers, and a regular family over the triangle.  Its
coefficients `F` vanish where no triangle of index zero misses the basepoint, are units where one
does, and are the numbers of these triangles modulo two.  The first system of orientations is a
given one at the generators of one `Spin^c` structure. -/
theorem exists_isIntegralTwoHandleMap_of_isRegularFamily [Fact (1 ≤ (3 : ℝ≥0∞))]
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}
    (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J) (o₁ : D₀.Orientations) (s : X₀.SpinClass)
    {J₂ : D₀.StructurePath} (h₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {top : (triple σ.toTripleData hd).Generator 1 2}
    {o₂ : TamedOrientations ((triple σ.toTripleData hd).pair 1 2 (by decide))}
    (htop : IsSignedTop (tripleData σ.toTripleData hd) (by decide) 0 J₂ top o₂)
    {L : (triple σ.toTripleData hd).FamilyOn}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L) :
    ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
      (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ) (F : D₀.Generator → D.Generator → ℤ),
      (∀ ⦃x y : D₀.Generator⦄ (φ : WhitneyClass (torus (range ∘ D₀.lower))
        (torus (range ∘ D₀.upper)) (x : D₀.SymProduct) y), y ∈ D₀.spinGenerators s →
          HasSignRatio (o := o₁) (o' := o₀) φ 1) ∧
      IsIntegralTwoHandleMap σ o₀ o m ∧
      InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
        (y : (univ : Set D.Generator)) (_ : ℤ) => F x.1 y.1) Flavour.hat.levels) m ∧
      ∀ x y (v : (triple σ.toTripleData hd).Generator 0 2), Carries σ.surfaceEquiv.1 v.1 y.1 →
        (F x y ≠ 0 → ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ 0 ∧
            IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ).Nonempty) ∧
        ({u | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (∀ μ, IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ μ ↔
              μ = 0) ∧
            u ∈ triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ}.ncard = 1 →
          IsUnit (F x y)) ∧
        (F x y : ZMod 2) = triangleLevelCount (range ∘ D₀.lower) (range ∘ D₀.upper)
          (range ∘ σ.third) D₀.basepoint L x.1 top.1 v.1 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hext₁ := exists_tamedExtension (A := data D₀ hd) o₁
  obtain ⟨õ, hõ⟩ := hext₁
  have h₁ := (isRegularPath_turned σ hd hd' hJ₀ hJ).1
  have h₃ := (isRegularPath_turned σ hd hd' hJ₀ hJ).2
  have hmap := exists_signedTriangleMap_of_isRegularFamily (tripleData σ.toTripleData hd) h01 h12
    h02 rfl 0 (isAdmissible_triple σ hd)
    (J := FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) h₁ h₂ h₃ hL
    htop õ (S := D₀.spinGenerators s) fun x hx y hy =>
      SpinClass.joined_of_mem_spinGenerators D₀ hx hy
  obtain ⟨oab, obc, oac, τ, hab, hθ, -, hcomm⟩ := hmap
  have hmap := exists_isIntegralTwoHandleMap_of_triangleOrientation σ hJ₀ hJ h₂ hθ hL hcomm
  obtain ⟨o, m, F, -, hm, hF, hval, -⟩ := hmap
  refine ⟨_, o, m, F, fun x y φ hy P r hP hr b hb => (hab φ hy P r
    (isTamedPath_of_isPath (A := data D₀ hd) hP) hr b hb).trans
      (congrArg _ (hõ φ P r b hP hr hb)), hm, hF, fun x y v hv => ⟨(hval x y v hv).2.1,
        (hval x y v hv).2.2, ?_⟩⟩
  rw [(hval x y v hv).1]
  obtain ⟨-, T, -, hT⟩ := id hL
  exact FurtherProofs.OpenBook.cast_levelCount (tripleData σ.toTripleData hd) h01 h12 h02
    (by norm_num) ENNReal.ofNat_ne_top rfl 0 (isAdmissible_triple σ hd)
    (J := FurtherProofs.FloerNaturality.trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) h₁ h₂ h₃ hL
    τ (triangleFamilies_subset (tripleData σ.toTripleData hd) J₀ J₂ σ.output ⟨T, hT⟩) x top v 0

end Supplements.ContactIndependence

end
