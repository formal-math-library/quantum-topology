/-
Mapping classes in lambda lengths.
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyConnected
import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mapping classes in lambda lengths

Given that the lambda lengths of every triangulation are coordinates and obey Ptolemy's relation,
a chain of Ptolemy moves computes the coordinates of a decorated point on the last triangulation
from those on the first, by a map analytic on the positive orthant, and a homeomorphism of the
surface acts in the coordinates of a triangulation by such maps.

## Main results

* `Teichmuller.DecoratedSpace.reflTransGen_isPtolemyMove_iff`: chains of moves.
* `Teichmuller.DecoratedSpace.exists_analytic_change`: the change of coordinates is analytic.
* `Teichmuller.DecoratedSpace.exists_changeMap_mappingClassMap`: the action.
-/

open Topology Set

namespace Teichmuller.DecoratedSpace

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The lambda length of an arc. -/
noncomputable def lambdaValue (h : DecoratedSpace ι) (A : Set S) : ℝ :=
  Real.sqrt 2 * Real.exp (signedLength h A / 2)

/-- Lambda lengths are positive. -/
theorem lambdaValue_pos (h : DecoratedSpace ι) (A : Set S) : 0 < lambdaValue h A := by
  unfold lambdaValue
  positivity

/-- The lambda lengths of the classes in `σ`. -/
noncomputable def lambdaCoord (σ : Set (IsotopyClass S)) (h : DecoratedSpace ι) :
    σ → {r : ℝ // 0 < r} :=
  fun c => ⟨lambdaValue h (Quot.out c.1), lambdaValue_pos _ _⟩

/-- The weighted triangulation of a decorated point. -/
noncomputable def lambdaPoint (σ : Set (IsotopyClass S)) (h : DecoratedSpace ι) :
    Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r} :=
  ⟨σ, lambdaCoord σ h⟩

/-- The coordinate of a class is the lambda length of each of its members. -/
theorem coe_lambdaCoord (hS : Surface.IsPuncturedSurface ι g n) (σ : Set (IsotopyClass S))
    (h : DecoratedSpace ι) {A : Set S} (hA : IsotopyClass.mk A ∈ σ) :
    (lambdaCoord σ h ⟨_, hA⟩ : ℝ) = lambdaValue h A :=
  congrArg (fun δ => Real.sqrt 2 * Real.exp (δ / 2))
    (signedLength_eq_of_mk_eq hS h (Quot.out_eq _))

/-- The coordinates of an image point on an image class. -/
theorem lambdaCoord_map (hS : Surface.IsPuncturedSurface ι g n) (σ : Set (IsotopyClass S))
    (m : S ≃ₜ S) (h : DecoratedSpace ι) (c : σ)
    (hc : IsotopyClass.map m c ∈ IsotopyClass.map m '' σ) :
    lambdaCoord (IsotopyClass.map m '' σ) (map m h) ⟨_, hc⟩ = lambdaCoord σ h c := by
  obtain ⟨c, hcσ⟩ := c
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  refine Subtype.ext ?_
  change (lambdaCoord _ _ ⟨IsotopyClass.mk (m '' A), hc⟩ : ℝ) = _
  rw [coe_lambdaCoord hS _ _ hc]
  exact (congrArg (fun δ => Real.sqrt 2 * Real.exp (δ / 2))
    (signedLength_map_image hS m h A)).trans (coe_lambdaCoord hS σ h hcσ).symm

/-- A homeomorphism carries triangulations to triangulations. -/
theorem _root_.Teichmuller.IsotopyClass.IsIdealTriangulation.map {τ : Set (IsotopyClass S)}
    (hτ : IsotopyClass.IsIdealTriangulation τ) (m : S ≃ₜ S) :
    IsotopyClass.IsIdealTriangulation (IsotopyClass.map m '' τ) := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  refine ⟨F, E, T.congr m, ?_⟩
  rw [← range_comp]
  exact congrArg range (funext fun e => congrArg IsotopyClass.mk (T.congr_edgeSet m e).symm)

/-- The coordinates of every triangulation are those of exactly one point. -/
def HasLambdaCoordinates (ι : S → Sbar) : Prop :=
  ∀ (F E : Type) (T : Surface.IdealTriangulation S F E), Finite E ∧
    Function.Bijective fun (h : DecoratedSpace ι) e =>
      (⟨Real.exp (signedLength h (T.edgeSet e) / 2), Real.exp_pos _⟩ : {r : ℝ // 0 < r})

/-- Lambda lengths obey Ptolemy's relation under every flip. -/
def HasPtolemyRelation (ι : S → Sbar) : Prop :=
  ∀ (F E : Type) [DecidableEq F] (T T' : Surface.IdealTriangulation S F E) (f₁ f₂ : F)
    (k₁ k₂ : Fin 3), f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ → ∀ h : DecoratedSpace ι,
      lambdaValue h (T.edgeSet (T.side f₁ k₁)) * lambdaValue h (T'.edgeSet (T.side f₁ k₁)) =
          lambdaValue h (T.edgeSet (T.side f₁ (k₁ + 1))) *
              lambdaValue h (T.edgeSet (T.side f₂ (k₂ + 1))) +
            lambdaValue h (T.edgeSet (T.side f₁ (k₁ + 2))) *
              lambdaValue h (T.edgeSet (T.side f₂ (k₂ + 2))) ∧
        ∀ e, e ≠ T.side f₁ k₁ → lambdaValue h (T'.edgeSet e) = lambdaValue h (T.edgeSet e)

variable (hS : Surface.IsPuncturedSurface ι g n)
include hS

/-- Each system of positive numbers on a triangulation is the coordinates of exactly one point. -/
theorem lambdaCoord_bijective (hcoord : HasLambdaCoordinates ι) {τ : Set (IsotopyClass S)}
    (hτ : IsotopyClass.IsIdealTriangulation τ) :
    Function.Bijective (lambdaCoord (ι := ι) τ) := by
  obtain ⟨F, E, T, rfl⟩ := hτ
  obtain ⟨-, hinj, hsurj⟩ := hcoord F E T
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hmem : ∀ e, IsotopyClass.mk (T.edgeSet e) ∈ range fun e => IsotopyClass.mk (T.edgeSet e) :=
    fun e => ⟨e, rfl⟩
  refine ⟨fun h h' hh => hinj (funext fun e => Subtype.ext (mul_left_cancel₀ h2.ne' ?_)),
    fun f => ?_⟩
  · exact (coe_lambdaCoord hS _ h (hmem e)).symm.trans
      ((congrArg Subtype.val (congrFun hh ⟨_, hmem e⟩)).trans (coe_lambdaCoord hS _ h' (hmem e)))
  · obtain ⟨h, hh⟩ := hsurj fun e => ⟨(f ⟨_, hmem e⟩ : ℝ) / Real.sqrt 2, div_pos (f _).2 h2⟩
    refine ⟨h, funext fun c => ?_⟩
    obtain ⟨c, e, rfl⟩ := c
    refine Subtype.ext ((coe_lambdaCoord hS _ h (hmem e)).trans ?_)
    have he := congrArg Subtype.val (congrFun hh e)
    simp only at he
    rw [lambdaValue, he, mul_div_cancel₀ _ h2.ne']

/-- A move keeps the decorated point. -/
theorem lambdaPoint_of_isPtolemyMove (hptol : HasPtolemyRelation ι)
    {a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}} (hab : IsotopyClass.IsPtolemyMove a b)
    {h : DecoratedSpace ι} (ha : a.2 = lambdaCoord a.1 h) : b.2 = lambdaCoord b.1 h := by
  classical
  obtain ⟨F, E, T, T', f₁, f₂, k₁, k₂, x, y, hne, hex, ha₁, hb, hx, hy, hother, hdiag⟩ := hab
  obtain ⟨hp, hsame⟩ := hptol F E T T' f₁ f₂ k₁ k₂ hne hex h
  have hxe : ∀ e, x e = lambdaValue h (T.edgeSet e) := fun e => by
    have he : IsotopyClass.mk (T.edgeSet e) ∈ a.1 := ha₁ ▸ ⟨e, rfl⟩
    rw [← hx e, IsotopyClass.weightValue, dif_pos he, ha, coe_lambdaCoord hS _ _ he]
  refine funext fun c => ?_
  obtain ⟨e, he⟩ : c.1 ∈ range fun e => IsotopyClass.mk (T'.edgeSet e) := by
    rw [← hb]
    exact c.2
  have hm : IsotopyClass.mk (T'.edgeSet e) ∈ b.1 := hb ▸ ⟨e, rfl⟩
  have hym := hy e
  rw [IsotopyClass.weightValue, dif_pos hm] at hym
  have hc : c = ⟨_, hm⟩ := Subtype.ext he.symm
  subst hc
  refine Subtype.ext (hym.trans ?_)
  rw [coe_lambdaCoord hS _ _ hm]
  rcases eq_or_ne e (T.side f₁ k₁) with rfl | hne'
  · rw [hdiag, hxe, hxe, hxe, hxe, hxe, div_eq_iff (lambdaValue_pos _ _).ne',
      mul_comm (lambdaValue h (T'.edgeSet _)), hp]
  · rw [hother e hne', hxe, hsame e hne']

/-- Chains of moves keep the decorated point. -/
theorem lambdaPoint_of_reflTransGen (hptol : HasPtolemyRelation ι)
    {a b : Σ τ : Set (IsotopyClass S), τ → {r : ℝ // 0 < r}}
    (hab : Relation.ReflTransGen IsotopyClass.IsPtolemyMove a b)
    {h : DecoratedSpace ι} (ha : a.2 = lambdaCoord a.1 h) : b.2 = lambdaCoord b.1 h := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact lambdaPoint_of_isPtolemyMove hS hptol hbc ih

/-- A flip gives a move between the coordinates of a point. -/
theorem isPtolemyMove_of_isDiagonalExchange (hptol : HasPtolemyRelation ι) {N : ℕ} {E : Type}
    {A B : Surface.IdealTriangulation S (Fin N) E} {f₁ f₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : f₁ ≠ f₂) (hex : A.IsDiagonalExchange B f₁ k₁ f₂ k₂) (h : DecoratedSpace ι) :
    IsotopyClass.IsPtolemyMove (lambdaPoint (range fun e => IsotopyClass.mk (A.edgeSet e)) h)
      (lambdaPoint (range fun e => IsotopyClass.mk (B.edgeSet e)) h) := by
  obtain ⟨hp, hsame⟩ := hptol _ E A B f₁ f₂ k₁ k₂ hne hex h
  refine ⟨Fin N, E, A, B, f₁, f₂, k₁, k₂, fun e => lambdaValue h (A.edgeSet e),
    fun e => lambdaValue h (B.edgeSet e), hne, by convert hex, rfl, rfl,
    fun e => (dif_pos ⟨e, rfl⟩).trans (coe_lambdaCoord hS
      (range fun e => IsotopyClass.mk (A.edgeSet e)) h (A := A.edgeSet e) ⟨e, rfl⟩),
    fun e => (dif_pos ⟨e, rfl⟩).trans (coe_lambdaCoord hS
      (range fun e => IsotopyClass.mk (B.edgeSet e)) h (A := B.edgeSet e) ⟨e, rfl⟩), hsame, ?_⟩
  rw [eq_div_iff (lambdaValue_pos _ _).ne']
  linear_combination hp

/-- Flips join two triangulations up to isotopy. -/
theorem exists_chain {σ τ : Set (IsotopyClass S)} (hσ : IsotopyClass.IsIdealTriangulation σ)
    (hτ : IsotopyClass.IsIdealTriangulation τ) :
    ∃ (N : ℕ) (E : Type) (A B : Surface.IdealTriangulation S (Fin N) E),
      σ = range (fun e => IsotopyClass.mk (A.edgeSet e)) ∧
      τ = range (fun e => IsotopyClass.mk (B.edgeSet e)) ∧
      Relation.ReflTransGen (fun A B => ∃ (f₁ f₂ : Fin N) (k₁ k₂ : Fin 3), f₁ ≠ f₂ ∧
        A.IsDiagonalExchange B f₁ k₁ f₂ k₂) A B := by
  obtain ⟨F, E, T, rfl⟩ := hσ
  obtain ⟨F', E', T', rfl⟩ := hτ
  obtain ⟨N, A, B, π, hA, hAB, hB⟩ := T.exists_reflTransGen_isDiagonalExchange hS T'
  refine ⟨N, E, A, B, by simp only [hA], ?_, hAB⟩
  have : ∀ e, IsotopyClass.mk (B.edgeSet e) = IsotopyClass.mk (T'.edgeSet (π e)) := fun e => by
    obtain ⟨k, hk, hk'⟩ := hB e
    exact Quot.sound ⟨k, hk, hk'⟩
  simp only [this]
  exact (π.surjective.range_comp fun e => IsotopyClass.mk (T'.edgeSet e)).symm

/-- **Chains of moves between two triangulations.** -/
theorem reflTransGen_isPtolemyMove_iff (hptol : HasPtolemyRelation ι) {σ τ : Set (IsotopyClass S)}
    (hσ : IsotopyClass.IsIdealTriangulation σ) (hτ : IsotopyClass.IsIdealTriangulation τ)
    (h : DecoratedSpace ι) (y : τ → {r : ℝ // 0 < r}) :
    Relation.ReflTransGen IsotopyClass.IsPtolemyMove (lambdaPoint σ h) ⟨τ, y⟩ ↔
      y = lambdaCoord τ h := by
  refine ⟨fun hab => lambdaPoint_of_reflTransGen hS hptol hab rfl, ?_⟩
  rintro rfl
  obtain ⟨N, E, A, B, rfl, rfl, hAB⟩ := exists_chain hS hσ hτ
  clear hσ hτ
  induction hAB with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨f₁, f₂, k₁, k₂, hne, hex⟩ := hbc
    exact ih.tail (isPtolemyMove_of_isDiagonalExchange hS hptol hne hex h)

/-- **The change of coordinates is analytic on the positive orthant.** -/
theorem exists_analytic_change (hcoord : HasLambdaCoordinates ι) (hptol : HasPtolemyRelation ι)
    {σ τ : Set (IsotopyClass S)} (hσ : IsotopyClass.IsIdealTriangulation σ)
    (hτ : IsotopyClass.IsIdealTriangulation τ) :
    ∀ [Fintype σ] [Fintype τ], ∃ G : (σ → ℝ) → τ → ℝ,
      AnalyticOnNhd ℝ G {u | ∀ c, 0 < u c} ∧
      ∀ h : DecoratedSpace ι, G (fun c => (lambdaCoord σ h c : ℝ)) =
        fun c => (lambdaCoord τ h c : ℝ) := by
  intro _ _
  obtain ⟨N, E, A, B, rfl, rfl, hAB⟩ := exists_chain hS hσ hτ
  have := (hcoord _ E A).1
  have := Fintype.ofFinite E
  obtain ⟨G, hG, -, hGh⟩ : ∃ G : (E → ℝ) → E → ℝ, AnalyticOnNhd ℝ G {u | ∀ e, 0 < u e} ∧
      MapsTo G {u | ∀ e, 0 < u e} {u | ∀ e, 0 < u e} ∧
      ∀ h : DecoratedSpace ι, G (fun e => lambdaValue h (A.edgeSet e)) =
        fun e => lambdaValue h (B.edgeSet e) := by
    clear hσ hτ
    induction hAB with
    | refl => exact ⟨id, analyticOnNhd_id, mapsTo_id _, fun _ => rfl⟩
    | @tail C D _ hbc ih =>
      obtain ⟨G, hG, hGm, hGh⟩ := ih
      obtain ⟨f₁, f₂, k₁, k₂, hne, hex⟩ := hbc
      classical
      set d := C.side f₁ k₁
      set a := C.side f₁ (k₁ + 1)
      set b := C.side f₁ (k₁ + 2)
      set a' := C.side f₂ (k₂ + 1)
      set b' := C.side f₂ (k₂ + 2)
      let M : (E → ℝ) → E → ℝ := fun u e => if e = d then (u a * u a' + u b * u b') / u d else u e
      have hM : AnalyticOnNhd ℝ M {u | ∀ e, 0 < u e} := by
        refine analyticOnNhd_pi_iff.2 fun e => ?_
        have hproj : ∀ i : E, AnalyticOnNhd ℝ (fun u : E → ℝ => u i) {u | ∀ e, 0 < u e} :=
          fun i => (ContinuousLinearMap.proj i : (E → ℝ) →L[ℝ] ℝ).analyticOnNhd _
        by_cases he : e = d
        · simp only [he, if_true]
          exact (((hproj a).mul (hproj a')).add ((hproj b).mul (hproj b'))).div (hproj d)
            fun u hu => (hu d).ne'
        · simp only [he, if_false]
          exact hproj e
      refine ⟨M ∘ G, hM.comp hG hGm, fun u hu e => ?_, fun h => funext fun e => ?_⟩
      · have hp := hGm hu
        simp only [Function.comp_apply, M]
        split_ifs
        · exact div_pos (add_pos (mul_pos (hp a) (hp a')) (mul_pos (hp b) (hp b'))) (hp d)
        · exact hp e
      · obtain ⟨hp, hsame⟩ := hptol _ E C D f₁ f₂ k₁ k₂ hne hex h
        simp only [Function.comp_apply, hGh, M]
        split_ifs with he
        · rw [he, div_eq_iff (lambdaValue_pos _ _).ne']
          linear_combination -hp
        · exact (hsame e he).symm
  choose idx hidx using fun c : range (fun e => IsotopyClass.mk (B.edgeSet e)) => c.2
  let L : ((range fun e => IsotopyClass.mk (A.edgeSet e)) → ℝ) →L[ℝ] E → ℝ :=
    ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj
      (⟨IsotopyClass.mk (A.edgeSet e), e, rfl⟩ : range fun e => IsotopyClass.mk (A.edgeSet e))
  let R : (E → ℝ) →L[ℝ] (range fun e => IsotopyClass.mk (B.edgeSet e)) → ℝ :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (idx c)
  refine ⟨R ∘ G ∘ L, (R.analyticOnNhd univ).comp (hG.comp (L.analyticOnNhd _)
    fun u hu e => hu _) (mapsTo_univ _ _), fun h => funext fun c => ?_⟩
  have hLh : L (fun c => (lambdaCoord _ h c : ℝ)) = fun e => lambdaValue h (A.edgeSet e) :=
    funext fun e => coe_lambdaCoord hS (range fun e => IsotopyClass.mk (A.edgeSet e)) h
      (A := A.edgeSet e) ⟨e, rfl⟩
  simp only [Function.comp_apply, hLh, hGh]
  have hic : (⟨IsotopyClass.mk (B.edgeSet (idx c)), idx c, rfl⟩ :
      range fun e => IsotopyClass.mk (B.edgeSet e)) = c := Subtype.ext (hidx c)
  change lambdaValue h (B.edgeSet (idx c)) = _
  rw [← coe_lambdaCoord hS (range fun e => IsotopyClass.mk (B.edgeSet e)) h
    (A := B.edgeSet (idx c)) ⟨idx c, rfl⟩, hic]

/-- **Mapping classes in lambda lengths.** -/
theorem exists_changeMap_mappingClassMap (hcoord : HasLambdaCoordinates ι)
    (hptol : HasPtolemyRelation ι) :
    let Pos := {r : ℝ // 0 < r}
    ∃ (Θ : ∀ σ τ : Set (IsotopyClass S), (σ → Pos) → τ → Pos)
      (ρ : ∀ τ : Set (IsotopyClass S), (S ≃ₜ S) → (τ → Pos) → τ → Pos),
      (∀ σ τ, IsotopyClass.IsIdealTriangulation σ → IsotopyClass.IsIdealTriangulation τ →
        ∀ (x : σ → Pos) (y : τ → Pos),
          Relation.ReflTransGen IsotopyClass.IsPtolemyMove ⟨σ, x⟩ ⟨τ, y⟩ ↔ y = Θ σ τ x) ∧
      ∀ τ, IsotopyClass.IsIdealTriangulation τ →
        (∀ (m : S ≃ₜ S) (f : τ → Pos), ∃ f' : ↥(IsotopyClass.map m '' τ) → Pos,
          (∀ (c : τ) (hc : IsotopyClass.map m c ∈ IsotopyClass.map m '' τ), f' ⟨_, hc⟩ = f c) ∧
            ρ τ m f = Θ (IsotopyClass.map m '' τ) τ f') ∧
        (∀ (m : S ≃ₜ S) (h : DecoratedSpace ι) (f f' : τ → Pos),
          (∀ A (hA : IsotopyClass.mk A ∈ τ), IsIdealArc ι A →
            (f ⟨_, hA⟩ : ℝ) = lambdaValue h A ∧
              (f' ⟨_, hA⟩ : ℝ) = lambdaValue (map m h) A) →
            f' = ρ τ m f) ∧
        (∀ m m' : S ≃ₜ S, m.IsotopicB m' → ρ τ m = ρ τ m') ∧
        (∀ f, ρ τ (Homeomorph.refl S) f = f) ∧
        (∀ (m m' : S ≃ₜ S) f, ρ τ (m'.trans m) f = ρ τ m (ρ τ m' f)) ∧
        (∀ m : S ≃ₜ S, Function.Bijective (ρ τ m)) ∧
        (∃ _ : Fintype τ, ∀ m : S ≃ₜ S,
          ∃ G : (τ → ℝ) → τ → ℝ, AnalyticOnNhd ℝ G {u | ∀ c, 0 < u c} ∧
            ∀ f : τ → Pos, G (fun c => (f c : ℝ)) = fun c => (ρ τ m f c : ℝ)) ∧
        ∀ σ, IsotopyClass.IsIdealTriangulation σ → ∀ (m : S ≃ₜ S) (f : τ → Pos),
          ρ σ m (Θ τ σ f) = Θ τ σ (ρ τ m f) := by
  intro Pos
  classical
  let Θ : ∀ σ τ : Set (IsotopyClass S), (σ → Pos) → τ → Pos := fun σ τ x =>
    if hx : ∃ h : DecoratedSpace ι, lambdaCoord σ h = x then lambdaCoord τ hx.choose
    else fun _ => ⟨1, one_pos⟩
  let ρ : ∀ τ : Set (IsotopyClass S), (S ≃ₜ S) → (τ → Pos) → τ → Pos := fun τ m f =>
    if hf : ∃ h : DecoratedSpace ι, lambdaCoord τ h = f then lambdaCoord τ (map m hf.choose)
    else f
  have hΘ : ∀ σ τ, IsotopyClass.IsIdealTriangulation σ → ∀ h : DecoratedSpace ι,
      Θ σ τ (lambdaCoord σ h) = lambdaCoord τ h := fun σ τ hσ h => by
    have hx : ∃ h' : DecoratedSpace ι, lambdaCoord σ h' = lambdaCoord σ h := ⟨h, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos hx, (lambdaCoord_bijective hS hcoord hσ).1 hx.choose_spec]
  have hρ : ∀ τ, IsotopyClass.IsIdealTriangulation τ → ∀ (m : S ≃ₜ S) (h : DecoratedSpace ι),
      ρ τ m (lambdaCoord τ h) = lambdaCoord τ (map m h) := fun τ hτ m h => by
    have hx : ∃ h' : DecoratedSpace ι, lambdaCoord τ h' = lambdaCoord τ h := ⟨h, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos hx, (lambdaCoord_bijective hS hcoord hτ).1 hx.choose_spec]
  refine ⟨Θ, ρ, fun σ τ hσ hτ x y => ?_, fun τ hτ => ?_⟩
  · obtain ⟨h, rfl⟩ := (lambdaCoord_bijective hS hcoord hσ).2 x
    rw [hΘ σ τ hσ]
    exact reflTransGen_isPtolemyMove_iff hS hptol hσ hτ h y
  have hsurj := (lambdaCoord_bijective hS hcoord hτ).2
  refine ⟨fun m f => ?_, fun m h f f' hff' => ?_, fun m m' hmm' => funext fun f => ?_,
    fun f => ?_, fun m m' f => ?_, fun m => ?_, ?_, fun σ hσ m f => ?_⟩
  · obtain ⟨h, rfl⟩ := hsurj f
    refine ⟨lambdaCoord (IsotopyClass.map m '' τ) (map m h),
      fun c hc => lambdaCoord_map hS τ m h c hc, ?_⟩
    rw [hρ τ hτ, hΘ _ τ (hτ.map m)]
  · obtain ⟨F, E, T, rfl⟩ := hτ
    have hideal : ∀ c : range (fun e => IsotopyClass.mk (T.edgeSet e)),
        ∃ (A : Set S) (hA : IsotopyClass.mk A ∈ range fun e => IsotopyClass.mk (T.edgeSet e)),
          c = ⟨_, hA⟩ ∧ IsIdealArc ι A := fun ⟨c, e, he⟩ => by
      obtain ⟨a, ha, hr, h0, h1⟩ := T.exists_embedding_edgeSet hS e
      exact ⟨T.edgeSet e, ⟨e, rfl⟩, Subtype.ext he.symm,
        a, ha, hr, h0, h1, T.not_exists_disc_edgeSet hS e⟩
    have hf : f = lambdaCoord _ h := funext fun c => by
      obtain ⟨A, hA, rfl, hI⟩ := hideal c
      exact Subtype.ext ((hff' A hA hI).1.trans (coe_lambdaCoord hS _ h hA).symm)
    have hf' : f' = lambdaCoord _ (map m h) := funext fun c => by
      obtain ⟨A, hA, rfl, hI⟩ := hideal c
      exact Subtype.ext ((hff' A hA hI).2.trans (coe_lambdaCoord hS _ (map m h) hA).symm)
    rw [hf, hf', hρ _ ⟨F, E, T, rfl⟩]
  · obtain ⟨h, rfl⟩ := hsurj f
    rw [hρ τ hτ, hρ τ hτ, map_eq_of_isotopicB hS hmm']
  · obtain ⟨h, rfl⟩ := hsurj f
    rw [hρ τ hτ, map_refl hS]
  · obtain ⟨h, rfl⟩ := hsurj f
    rw [hρ τ hτ, hρ τ hτ, hρ τ hτ, map_trans hS]
  · refine Function.bijective_iff_has_inverse.2 ⟨ρ τ m.symm, fun f => ?_, fun f => ?_⟩
    · obtain ⟨h, rfl⟩ := hsurj f
      rw [hρ τ hτ, hρ τ hτ, map_symm_map hS]
    · obtain ⟨h, rfl⟩ := hsurj f
      rw [hρ τ hτ, hρ τ hτ, ← map_trans hS, Homeomorph.symm_trans_self, map_refl hS]
  · obtain ⟨F, E, T, hT⟩ := id hτ
    have : Finite E := (hcoord F E T).1
    let : Fintype τ := (show τ.Finite from hT ▸ Set.finite_range _).fintype
    refine ⟨this, fun m => ?_⟩
    · let : Fintype (IsotopyClass.map m '' τ) := Set.fintypeImage τ (IsotopyClass.map m)
      obtain ⟨G, hG, hGh⟩ := exists_analytic_change hS hcoord hptol (hτ.map m) hτ
      have hinv : ∀ c : ↥(IsotopyClass.map m '' τ), ∃ b : τ, IsotopyClass.map m b = c :=
        fun ⟨c, b, hb, e⟩ => ⟨⟨b, hb⟩, e⟩
      choose back hback using hinv
      let P : (τ → ℝ) →L[ℝ] ↥(IsotopyClass.map m '' τ) → ℝ :=
        ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (back c)
      refine ⟨G ∘ P, hG.comp (P.analyticOnNhd _) fun u hu c => hu _, fun f => ?_⟩
      obtain ⟨h, rfl⟩ := hsurj f
      rw [hρ τ hτ, ← hGh (map m h), Function.comp_apply]
      refine congrArg G (funext fun c => ?_)
      have hc : IsotopyClass.map m (back c) ∈ IsotopyClass.map m '' τ := ⟨_, (back c).2, rfl⟩
      have := lambdaCoord_map hS τ m h (back c) hc
      rw [show (⟨_, hc⟩ : ↥(IsotopyClass.map m '' τ)) = c from Subtype.ext (hback c)] at this
      exact congrArg Subtype.val this.symm
  · obtain ⟨h, rfl⟩ := hsurj f
    rw [hΘ τ σ hτ, hρ σ hσ, hρ τ hτ, hΘ τ σ hτ]

end Teichmuller.DecoratedSpace
