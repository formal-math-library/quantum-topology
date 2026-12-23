/-
The map of a turned two-handle at a generator with one triangle.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.AbsoluteMaps
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.ExactClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap

/-!
# The image of a generator with one triangle

If the triangles that miss the basepoint lead from a generator to one generator alone, and one of
them is rigid, then the maps of a turned two-handle carry the class of the first generator to that
of the second one, modulo two and, up to sign, over the integers.

## Main definitions

The names are in the namespace `RefinedNotions.OpenBookClass`.

* `HasOneTriangle`: one triangle for one family of structures.
* `HasTriangleChoice`: one triangle for some choice out of every generic set.
* `CarriesClass`: the maps of a turned two-handle carry one class to another.

## Main result

* `HasTriangleChoice.carriesClass`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
  FurtherProofs.ContactClass Supplements.ContactIndependence
open FarFloer.ContactIndependence (IsIntegralTwoHandleMap)
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.AnalyticBridge (IsRegular)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open RefinedNotions.SignedNaturality (IsAbsoluteFor exists_isIntegralTwoHandleMap_absolute)
open FurtherProofs.FloerNaturality (trianglePaths holdsForGenericTriangleFamily_isRegularFamily)
open scoped Manifold ENNReal Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A map of hat homology whose coefficients lead from `x` to `y` alone carries the class of `x` to
a multiple of that of `y`. -/
theorem hasClass_of_eq_zero {R G Y : Type*} [CommRing R] {c : G → G → ℤ → R} {c' : Y → Y → ℤ → R}
    {f : G → Y → ℤ → R}
    {m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m) {x : G} {y : Y}
    (h0 : ∀ y' ≠ y, f x y' 0 = 0) {a : levelHomology c Flavour.hat.levels}
    (ha : IsGeneratorClass x a) : HasClass (Finsupp.single (y, ⟨0, rfl⟩) (f x y 0)) (m a) := by
  obtain ⟨hx, rfl⟩ := ha
  have key : levelMap f Flavour.hat.levels (Finsupp.single (x, ⟨0, rfl⟩) 1) =
      Finsupp.single (y, ⟨0, rfl⟩) (f x y 0) := by
    rw [levelMap, Finsupp.linearCombination_single, one_smul]
    refine (finsum_eq_single _ (y, ⟨0, rfl⟩) fun q hq => ?_).trans (by simp)
    have hq2 : (q.2 : ℤ) = 0 := q.2.2
    rw [hq2, sub_zero, h0 q.1 fun h => hq (Prod.ext h (Subtype.ext hq2)), Finsupp.single_zero]
  obtain ⟨hfx, e⟩ := hm.2.2 _ hx
  exact key ▸ ⟨hfx, e.symm⟩

/-- It is carried to the class of `y` if the coefficient is one. -/
theorem isGeneratorClass_of_eq_one {R G Y : Type*} [CommRing R] {c : G → G → ℤ → R}
    {c' : Y → Y → ℤ → R} {f : G → Y → ℤ → R}
    {m : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m) {x : G} {y : Y}
    (h0 : ∀ y' ≠ y, f x y' 0 = 0) (h1 : f x y 0 = 1) {a : levelHomology c Flavour.hat.levels}
    (ha : IsGeneratorClass x a) : IsGeneratorClass y (m a) := by
  have h := hasClass_of_eq_zero hm h0 ha
  rwa [h1] at h

/-- Over the integers the multiple is a sign if the coefficient is a unit. -/
theorem exists_isGeneratorClass_of_isUnit {G Y : Type*} {c : G → G → ℤ → ℤ} {c' : Y → Y → ℤ → ℤ}
    {f : G → Y → ℤ → ℤ}
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m) {x : G} {y : Y}
    (h0 : ∀ y' ≠ y, f x y' 0 = 0) (hu : IsUnit (f x y 0)) {a : levelHomology c Flavour.hat.levels}
    (ha : IsGeneratorClass x a) : ∃ b, IsGeneratorClass y b ∧ (m a = b ∨ m a = -b) := by
  have hcl := hasClass_of_eq_zero hm h0 ha
  rcases Int.isUnit_iff.1 hu with hu | hu <;> rw [hu] at hcl
  · exact ⟨m a, hcl, .inl rfl⟩
  · have := hcl.neg
    rw [Finsupp.single_neg, neg_neg] at this
    exact ⟨-m a, this, .inr (neg_neg _).symm⟩

/-- **One triangle**: the triangles of the family `L` that miss the basepoint and have the corners
`x` and `θ` lead to `v` alone, and one of them is rigid. -/
structure HasOneTriangle {n : ℕ} {N : MultiDiagram n} {i j l : Fin n} (m : Fin N.k)
    (L : N.FamilyOn) (x : N.Generator i j) (θ : N.Generator j l) (v : N.Generator i l) : Prop where
  /-- They lead to `v`. -/
  eq_of_nonempty : ∀ (v' : N.Generator i l) (ψ : N.TriClass x θ v'),
    IsTriangleMultiplicity (N.w m) ψ 0 → (triangleModuli 𝓘(ℝ, Fin N.d → ℂ) L ψ).Nonempty → v' = v
  /-- One of them is rigid. -/
  ncard_eq_one : {u | ∃ ψ : N.TriClass x θ v, IsTriangleMultiplicity (N.w m) ψ 0 ∧
    (∀ μ, IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) L ψ}.ncard = 1

/-- The number modulo two of these triangles. -/
theorem HasOneTriangle.triangles_eq {n : ℕ} {N : MultiDiagram n} {i j l : Fin n} (hk : N.k = 1)
    {m : Fin N.k} {L : N.FamilyOn} {x : N.Generator i j} {θ : N.Generator j l}
    {v : N.Generator i l} (h : HasOneTriangle m L x θ v) :
    triangles m L x θ v 0 = 1 ∧ ∀ v' ≠ v, triangles m L x θ v' 0 = 0 := by
  have : Subsingleton (Fin N.k) := by rw [hk]; infer_instance
  refine ⟨(congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) (Set.ext fun u => exists_congr fun ψ =>
    ?_)).trans ((congrArg _ h.ncard_eq_one).trans Nat.cast_one), fun v' hv' =>
      (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) (eq_empty_iff_forall_notMem.2 ?_)).trans
        (by simp)⟩
  · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨(h2 0).2 rfl, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2,
      N.isWFreeTriangle_of_zero (fun i => by rwa [Subsingleton.elim i m]) m, h3⟩⟩
  · rintro u ⟨ψ, -, hψ, hu⟩
    exact hv' (h.eq_of_nonempty v' ψ ((hψ 0).2 rfl) ⟨u, hu⟩)

/-- **One triangle for some choice.**  Every generic set of paths for the last two families has one
with the top generator `θ`, modulo two and over the integers.  With it every generic set of families
of structures over the triangle has one with one triangle from `x` to `v`. -/
def HasTriangleChoice [Fact (1 ≤ (3 : ℝ≥0∞))] {N : MultiDiagram 3} (Δ : MultiAnalyticData N)
    (m : Fin N.k) (J₁ J₃ : N.PathOn) (x : N.Generator 0 1) (θ : N.Generator 1 2)
    (v : N.Generator 0 2) : Prop :=
  ∀ P : N.PathOn → Prop, (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P → ∃ J₂, P J₂ ∧
    Δ.IsRegularPath 3 1 2 (by decide) J₂ ∧
    (∀ t, IsTopGenerator (range ∘ N.curve 1) (range ∘ N.curve 2) (N.w m) J₂ t ↔
      t = Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
    (∃ o₂, IsSignedTop Δ (by decide) m J₂ θ o₂) ∧
    ∀ Q, HoldsForGenericTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q → ∃ L, Q L ∧ HasOneTriangle m L x θ v

/-- Some choice is regular. -/
theorem HasTriangleChoice.exists_isRegularFamily [Fact (1 ≤ (3 : ℝ≥0∞))] {N : MultiDiagram 3}
    {Δ : MultiAnalyticData N} {m : Fin N.k} {J₁ J₃ : N.PathOn} {x : N.Generator 0 1}
    {θ : N.Generator 1 2} {v : N.Generator 0 2} (h : HasTriangleChoice Δ m J₁ J₃ x θ v)
    (h₁ : Δ.IsRegularPath 3 0 1 (by decide) J₁) (h₃ : Δ.IsRegularPath 3 0 2 (by decide) J₃) :
    ∃ J₂ o₂ L, Δ.IsRegularPath 3 1 2 (by decide) J₂ ∧ IsSignedTop Δ (by decide) m J₂ θ o₂ ∧
      Δ.IsRegularFamily 3 (trianglePaths (0 : Fin 3) 2 J₁ J₂ J₃) 0 1 2 L ∧
        HasOneTriangle m L x θ v := by
  obtain ⟨J₂, -, h₂, -, ⟨o₂, hθ⟩, hL⟩ := h _ (Δ.holdsForGenericPath_isRegularPath (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top (i := 1) (j := 2) (by decide))
  obtain ⟨L, hL, hone⟩ := hL _ (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := trianglePaths (0 : Fin 3) 2 J₁ J₂ J₃) (by decide) (by decide) (by decide) (by norm_num)
    ENNReal.ofNat_ne_top h₁.path h₂.path h₃.path)
  exact ⟨J₂, o₂, L, h₂, hθ, hL, hone⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- **The image of a generator with one triangle over the integers**: some map of the turned
two-handle, for systems with the absolute signs, carries its class to that of the end of the
triangle, up to sign. -/
theorem HasOneTriangle.exists_isIntegralTwoHandleMap [Fact (1 ≤ (3 : ℝ≥0∞))]
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}
    (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J) {J₂ : D₀.StructurePath}
    (h₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {θ : (triple σ.toTripleData hd).Generator 1 2}
    {o₂ : TamedOrientations ((triple σ.toTripleData hd).pair 1 2 (by decide))}
    (hθ : IsSignedTop (tripleData σ.toTripleData hd) (by decide) 0 J₂ θ o₂)
    {L : (triple σ.toTripleData hd).FamilyOn}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L)
    {x : D₀.Generator} {v : (triple σ.toTripleData hd).Generator 0 2} {y : D.Generator}
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1)
    (hone : HasOneTriangle (N := triple σ.toTripleData hd) (i := 0) (j := 1) 0 L x θ v) :
    ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
      (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ),
      (∀ s, IsAbsoluteFor (X := reversed X₀) s o₀) ∧ (∀ s, IsAbsoluteFor (X := reversed X) s o) ∧
      IsIntegralTwoHandleMap σ o₀ o m ∧ ∀ a, IsGeneratorClass ⟨x, mem_univ x⟩ a →
        ∃ b, IsGeneratorClass ⟨y, mem_univ y⟩ b ∧ (m a = b ∨ m a = -b) := by
  have hmap := exists_isIntegralTwoHandleMap_absolute σ hJ₀ hJ h₂ hθ hL
  have hcarried := exists_carriedOutput σ hd
  obtain ⟨o₀, o, m, F, u, h₀, ho, hm, hF, hval⟩ := hmap
  obtain ⟨e, he, -⟩ := hcarried
  refine ⟨o₀, o, m, h₀, ho, hm, fun a ha => exists_isGeneratorClass_of_isUnit hF ?_ ?_ ha⟩
  · intro y' hy'
    by_contra h0
    have hc := he (e.symm y')
    rw [e.apply_symm_apply] at hc
    have hv' := (hval x y'.1 (e.symm y').1 hc).2.1 h0
    obtain ⟨ψ, -, hψ, hne⟩ := hv'
    have hvv := hone.eq_of_nonempty (e.symm y').1 ψ hψ hne
    have hcc : Carries σ.surfaceEquiv.1 v.1 y'.1.1 := hvv ▸ hc
    exact hy' (Subtype.ext (Subtype.ext (Carries.unique hcc hv)))
  · exact (hval x y v hv).2.2 hone.ncard_eq_one

/-- The coefficients modulo two of the map of the turned two-handle at such a generator. -/
theorem HasOneTriangle.coefficient_eq (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {hd : 0 < D₀.genus + 1 - 1} {θ : (triple σ.toTripleData hd).Generator 1 2}
    {L : (triple σ.toTripleData hd).FamilyOn} {x : D₀.Generator}
    {v : (triple σ.toTripleData hd).Generator 0 2} {y : D.Generator}
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1)
    (hone : HasOneTriangle (N := triple σ.toTripleData hd) (i := 0) (j := 1) 0 L x θ v)
    (y' : (univ : Set D.Generator)) {r : ZMod 2} (h1 : y'.1 = y → r = 1) (h0 : y'.1 ≠ y → r = 0) :
    σ.coefficient L (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) univ univ ⟨x, mem_univ x⟩ y' 0 =
      r := by
  have hcarried := exists_carriedOutput σ hd
  obtain ⟨e, he, -, hcoeff⟩ := hcarried
  obtain ⟨k1, k0⟩ := hone.triangles_eq rfl
  have hc := he (e.symm y')
  rw [e.apply_symm_apply] at hc
  refine (hcoeff _ _ _ _ _ _).trans
    ((Finsupp.sum_single_index (zero_mul _)).trans ((one_mul _).trans ?_))
  rw [add_zero]
  by_cases hy : y'.1 = y
  · rw [h1 hy, show (e.symm y').1 = v from Subtype.ext (Carries.unique hc.symm (hy ▸ hv.symm))]
    exact k1
  · exact (k0 _ fun h => hy (Subtype.ext (Carries.unique (h ▸ hc) hv))).trans (h0 hy).symm

/-- **The image of a generator with one triangle modulo two** is the class of the end of the
triangle. -/
theorem HasOneTriangle.isGeneratorClass (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {hd : 0 < D₀.genus + 1 - 1} {θ : (triple σ.toTripleData hd).Generator 1 2}
    {L : (triple σ.toTripleData hd).FamilyOn} {x : D₀.Generator}
    {v : (triple σ.toTripleData hd).Generator 0 2} {y : D.Generator}
    (hv : Carries σ.surfaceEquiv.1 v.1 y.1)
    (hone : HasOneTriangle (N := triple σ.toTripleData hd) (i := 0) (j := 1) 0 L x θ v)
    {m : D₀.homology J₀ Flavour.hat univ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat univ}
    (hm : InducesOnHomology (levelMap (fun x y n => σ.coefficient L
      (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1) univ univ x y n) Flavour.hat.levels) m)
    {a : D₀.homology J₀ Flavour.hat univ} (ha : IsGeneratorClass ⟨x, mem_univ x⟩ a) :
    IsGeneratorClass ⟨y, mem_univ y⟩ (m a) := by
  refine isGeneratorClass_of_eq_one hm (fun y' hy' => ?_) ?_ ha
  · exact hone.coefficient_eq σ hv y' (fun h => absurd (Subtype.ext h) hy') fun _ => rfl
  · exact hone.coefficient_eq σ hv ⟨y, mem_univ y⟩ (fun _ => rfl) fun h => absurd rfl h

/-- **The maps of a turned two-handle carry the class of `x` to that of `y`**, modulo two and, up to
sign, over the integers.  There both systems of orientations have the absolute signs. -/
structure CarriesClass (σ : TurnedTwoHandleTriple h D₀ J₀ D J) (x : D₀.Generator)
    (y : D.Generator) : Prop where
  /-- Modulo two. -/
  modTwo : ∀ m : D₀.homology J₀ Flavour.hat univ →ₗ[(ZMod 2)[X]] D.homology J Flavour.hat univ,
    σ.IsMap univ univ m → ∀ a, IsGeneratorClass ⟨x, mem_univ x⟩ a →
      IsGeneratorClass ⟨y, mem_univ y⟩ (m a)
  /-- Over the integers. -/
  integral : ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
      (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ),
      (∀ s, IsAbsoluteFor (X := reversed X₀) s o₀) ∧ (∀ s, IsAbsoluteFor (X := reversed X) s o) ∧
      IsIntegralTwoHandleMap σ o₀ o m ∧ ∀ a, IsGeneratorClass ⟨x, mem_univ x⟩ a →
        ∃ b, IsGeneratorClass ⟨y, mem_univ y⟩ b ∧ (m a = b ∨ m a = -b)

/-- **One triangle carries the class.** -/
theorem HasTriangleChoice.carriesClass [Fact (1 ≤ (3 : ℝ≥0∞))]
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}
    (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J) {x : D₀.Generator}
    {θ : (triple σ.toTripleData hd).Generator 1 2} {v : (triple σ.toTripleData hd).Generator 0 2}
    {y : D.Generator} (hv : Carries σ.surfaceEquiv.1 v.1 y.1)
    (h : HasTriangleChoice (tripleData σ.toTripleData hd) 0 J₀ σ.output x θ v) :
    CarriesClass σ x y where
  modTwo m hm a ha := by
    have hm' := h _ hm
    obtain ⟨J₂, ⟨-, hJ₂⟩, -, htop, -, hL⟩ := hm'
    have hind := hL _ (hJ₂ _ ((htop _).2 rfl))
    obtain ⟨L, hind, hL⟩ := hind
    exact hL.isGeneratorClass σ hv hind ha
  integral := by
    have hreg := isRegularPath_turned σ hd hd' hJ₀ hJ
    have hc := h.exists_isRegularFamily hreg.1 hreg.2
    obtain ⟨J₂, o₂, L, h₂, hθ, hL, hone⟩ := hc
    exact hone.exists_isIntegralTwoHandleMap σ hJ₀ hJ h₂ hθ hL hv

end RefinedNotions.OpenBookClass

end
