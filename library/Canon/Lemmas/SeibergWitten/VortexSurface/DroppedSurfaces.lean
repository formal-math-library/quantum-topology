/-
The linearised equations of surfaces after some of the surfaces are left out.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.PartSystems
import Canon.Lemmas.FloerApplications.Taubes.Systems.SumOperators
import Canon.Lemmas.FloerApplications.Taubes.Systems.TermOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphSystem

/-!
# Surfaces that are left out

Some surfaces can be left out of a system of linearised equations if the functions of the further
unknowns and equations are zero on them and the equations are complex linear there: then the system
stays uniquely solvable, and relative signs do not change.

Conversely, the system is uniquely solvable if it is so without these surfaces and if the equations
for each of them are.

## Main results

* `SeibergWitten.VortexSurface.exists_isInvertible_of_injective`: **surfaces can be left out**.
* `SeibergWitten.VortexSurface.isInvertible_of_bijective`: **surfaces can be added**.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Function Manifold MonopoleFloer Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (approximable relSign relSign_eq_one_of_complex)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Equations that are uniquely solvable on each part are so on the surface. -/
private theorem isInvertible_termOperator {M : Type u} {n : ℕ} {u : Fin n → Parametrisation M}
    [∀ k, CompactSpace (u k).Domain] [∀ k, T2Space (u k).Domain]
    [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] {v : Parametrisation M} [CompactSpace v.Domain]
    [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
    {X : v.Domain → ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {σ' : (k : Fin n) → (u k).Domain → ℤˣ}
    {l' : (k : Fin n) → (u k).Domain → ℤ} {X' : (k : Fin n) → (u k).Domain → ℂ}
    {B' : (k : Fin n) → (u k).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    {j : (k : Fin n) → (u k).Domain → v.Domain} (hS : ∀ k, IsSubsurface (u k) v (j k))
    (hj : ∀ z, ∃! k, z ∈ range (j k))
    (h : ∀ k z, σ (j k z) = σ' k z ∧ l (j k z) = l' k z ∧ X (j k z) = X' k z ∧ B (j k z) = B' k z)
    (hX : IsSurfaceField v σ l X) (hX' : ∀ k, IsSurfaceField (u k) (σ' k) (l' k) (X' k))
    (hB : IsBoundedTerm v B) {hB' : ∀ k, IsBoundedTerm (u k) (B' k)}
    (hT : ∀ k, Bijective (termOperator (hX' k) (hB' k))) :
    (termOperator hX hB).IsInvertible := by
  obtain rfl : (fun k z => σ (j k z)) = σ' := funext₂ fun k z => (h k z).1
  obtain rfl : (fun k z => l (j k z)) = l' := funext₂ fun k z => (h k z).2.1
  obtain rfl : (fun k z => X (j k z)) = X' := funext₂ fun k z => (h k z).2.2.1
  obtain rfl : (fun k z => B (j k z)) = B' := funext₂ fun k z => (h k z).2.2.2
  obtain ⟨a, b, -, h2⟩ := exists_partsEquiv hS hj hX hX'
  have h3 : b ∘ termOperator hX hB = Pi.map (fun k => termOperator _ (hB' k)) ∘ a :=
    funext (h2 hB hB')
  have h4 : Bijective (termOperator hX hB) :=
    (b.bijective.of_comp_iff' _).1 (h3 ▸ (Bijective.piMap hT).comp a.bijective)
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h4.1) (LinearMap.range_eq_top.2 h4.2), rfl⟩

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} {m n n' : ℕ} (G : Fin m → NormalGraph α J (leftMul he v) E)
  {f : Fin n → Fin m} {f' : Fin n' → Fin m}

/-- Functions that are zero at a point of the surface. -/
private theorem graphUnknown_eq_zero (C : NormalGraph α J (leftMul he v) E) {H : ℝ → Y → ℍ[ℝ]}
    {z : C.curve.Domain} (h : H (C.map z).1 (C.map z).2 = 0) :
    graphUnknown C H z = 0 ∧ graphEquation C H z = 0 := by
  refine ⟨?_, ?_⟩
  · rw [graphUnknown, h]
    simp only [tangentVector, zero_mul, Quaternion.re_zero, Quaternion.imI_zero,
      Quaternion.imJ_zero, Quaternion.imK_zero, zero_smul, add_zero]
    exact (congrArg _ (map_zero _)).trans (mul_zero _)
  · simp only [graphEquation, h]
    simp
    rfl

/-- The deformation changes the terms of order zero. -/
theorem graphsTerm_inr {δ : ℝ} (θ θ' : ℝ → ℝ) (z : (graphsCurve G).Domain) (P : ℂ × ℂ) :
    graphsTerm G δ θ' z (0, P) = graphsTerm G δ θ z (0, P) := by
  have h1 (A : ℂ × ℂ × ℂ →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) (a : ℝ) :
      (A + a • L.comp (.fst ℝ ℂ (ℂ × ℂ))) (0, P) = A (0, P) := by simp
  exact (h1 _ _ _).trans (h1 _ _ _).symm

private theorem isBoundedTerm_graphsTerm_comp (hf : Injective f) {δ : ℝ} {θ : ℝ → ℝ}
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ)) :
    IsBoundedTerm (graphsCurve fun k => G (f k)) (graphsTerm (fun k => G (f k)) δ θ) :=
  (isSubsurface_sum (u := fun k => (G k).curve) hf).isBoundedTerm (B := graphsTerm G δ θ) h

/-- The equations of some of the surfaces. -/
private theorem exists_isSumWith_graphs (hf : Injective f) (hf' : Injective f')
    (hff : range f' = (range f)ᶜ) :
    ∃ (a : GraphsSobolev G ≃L[ℝ] GraphsSobolev (fun k => G (f k)) × GraphsSobolev fun k => G (f' k))
      (d : GraphsSquare G ≃L[ℝ] GraphsSquare (fun k => G (f k)) × GraphsSquare fun k => G (f' k)),
      ∀ {δ : ℝ} {θ : ℝ → ℝ} (A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) {b : FunctionBorder Y},
        (∀ k, ∀ z ∈ (G (f' k)).curve.interior, ∀ h ∈ range b.unknown ∪ range b.equation,
          h ((G (f' k)).map z).1 ((G (f' k)).map z).2 = 0) →
        ∀ (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
          (h₁ : IsBoundedTerm (graphsCurve fun k => G (f k)) (graphsTerm (fun k => G (f k)) δ θ))
          (h₂ : IsBoundedTerm (graphsCurve fun k => G (f' k)) (graphsTerm (fun k => G (f' k)) δ θ)),
          IsSumWith a d ((graphsSystem G δ θ A b).operator (isSurfaceField_graphs G) h)
            (b.lift (graphsOperator h₁) (functionVector _) (functionForm _) 0)
            (graphsOperator h₂) := by
  have h₁ : IsSubsurface (graphsCurve fun k => G (f k)) (graphsCurve G) fun z => ⟨f z.1, z.2⟩ :=
    isSubsurface_sum (u := fun k => (G k).curve) hf
  have h₂ : IsSubsurface (graphsCurve fun k => G (f' k)) (graphsCurve G) fun z => ⟨f' z.1, z.2⟩ :=
    isSubsurface_sum (u := fun k => (G k).curve) hf'
  obtain ⟨a, d, hab⟩ := exists_isSumWith (isSurfaceField_graphs G)
    (isSurfaceField_graphs fun k => G (f k)) (isSurfaceField_graphs fun k => G (f' k)) h₁ h₂ <| by
      ext ⟨k, z⟩
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨⟨i, w⟩, hw⟩ ⟨⟨i', w'⟩, hw'⟩
        have h3 : f' i ∈ (range f)ᶜ := hff ▸ mem_range_self i
        exact h3 ⟨i', congrArg Sigma.fst (hw'.trans hw.symm)⟩
      · obtain ⟨i, rfl⟩ : k ∈ range f' := hff ▸ fun ⟨i, hi⟩ => by
          subst hi
          exact hz ⟨⟨i, z⟩, rfl⟩
        exact ⟨⟨i, z⟩, rfl⟩
  refine ⟨a, d, fun {δ θ} A {b} hb h h₁ h₂ => ?_⟩
  refine hab h h₁ h₂ (c := fun i => onSum (.refl _) fun k => graphUnknown (G k) (b.unknown i))
    (d := fun i => onSum (.refl _) fun k => graphEquation (G k) (b.equation i)) ?_
  rintro ⟨k, z⟩ hz
  have h3 := hb k z (toSum_mem_interior.1 hz)
  exact ⟨fun i => (graphUnknown_eq_zero (G (f' k)) (h3 _ (.inl ⟨i, rfl⟩))).1,
    fun i => (graphUnknown_eq_zero (G (f' k)) (h3 _ (.inr ⟨i, rfl⟩))).2⟩

/-- The equations for one of the surfaces. -/
private theorem graphsTerm_toSum (δ : ℝ) (θ : ℝ → ℝ) (k : Fin m) (z : (G k).curve.Domain) :
    graphsTerm G δ θ (toSum (.refl _) (fun k => (G k).curve) k z) = deformedTerm α J (leftMul he v)
      E (G k).curve (G k).frame (G k).field (G k).function δ θ z := by
  dsimp only [graphsTerm, onSum, toSum, Equiv.refl_apply]

variable {G} in
/-- Equations that are uniquely solvable on each surface are so on the family. -/
private theorem isInvertible_graphsOperator {δ : ℝ} {θ : ℝ → ℝ}
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    (hT : ∀ k, ∀ hB : IsBoundedTerm (G k).curve (deformedTerm α J (leftMul he v) E (G k).curve
      (G k).frame (G k).field (G k).function δ θ),
        Bijective (termOperator (G k).isFramedCurve.isSurfaceField hB)) :
    (graphsOperator h).IsInvertible := by
  have h1 k : IsSubsurface (G k).curve (graphsCurve G) (toSum (.refl _) (fun k => (G k).curve) k) :=
    ⟨isOpenEmbedding_toSum, fun _ => toSum_mem_punctures,
      chartAt_toSum (e := .refl _) (u := fun k => (G k).curve) (k := k)⟩
  exact isInvertible_termOperator (u := fun k => (G k).curve) h1
    (fun z => ⟨z.1, ⟨z.2, rfl⟩, fun k ⟨y, hy⟩ => hy ▸ rfl⟩)
    (fun k z => ⟨rfl, rfl, rfl, graphsTerm_toSum G δ θ k z⟩) (isSurfaceField_graphs G)
    (fun k => (G k).isFramedCurve.isSurfaceField) h fun k =>
      hT k (funext (graphsTerm_toSum G δ θ k) ▸ (h1 k).isBoundedTerm h)

variable {G} in
/-- **Surfaces can be added** if the further unknowns and equations are zero on them and the
equations for each of them are uniquely solvable. -/
theorem isInvertible_of_bijective (hf : Injective f) (hf' : Injective f')
    (hff : range f' = (range f)ᶜ) {δ : ℝ} {θ : ℝ → ℝ} {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    {b : FunctionBorder Y} (hb : ∀ k, ∀ z ∈ (G (f' k)).curve.interior,
      ∀ h ∈ range b.unknown ∪ range b.equation, h ((G (f' k)).map z).1 ((G (f' k)).map z).2 = 0)
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    {h₁ : IsBoundedTerm (graphsCurve fun k => G (f k)) (graphsTerm (fun k => G (f k)) δ θ)}
    (hS : (b.lift (graphsOperator h₁) (functionVector _) (functionForm _) 0).IsInvertible)
    (hT : ∀ k, ∀ hB : IsBoundedTerm (G (f' k)).curve (deformedTerm α J (leftMul he v) E
      (G (f' k)).curve (G (f' k)).frame (G (f' k)).field (G (f' k)).function δ θ),
        Bijective (termOperator (G (f' k)).isFramedCurve.isSurfaceField hB)) :
    ((graphsSystem G δ θ A b).operator (isSurfaceField_graphs G) h).IsInvertible := by
  have h₂ := isBoundedTerm_graphsTerm_comp G hf' h
  obtain ⟨a, d, hab⟩ := exists_isSumWith_graphs G hf hf' hff
  exact (hab A hb h h₁ h₂).isInvertible_of_isInvertible hS (isInvertible_graphsOperator h₂ hT)

/-- Complex linear equations have the relative sign `1`. -/
private theorem relSign_graphsOperator {δ : ℝ} {θ θ' : ℝ → ℝ}
    (hG : ∀ k, ∀ z ∈ (G k).curve.interior, ∀ θ₁ ∈ ({θ, θ'} : Set (ℝ → ℝ)), ∀ q : ℂ × ℂ × ℂ,
      let B := deformedTerm α J (leftMul he v) E (G k).curve (G k).frame (G k).field
        (G k).function δ θ₁ z
      B (I • q) = I * B q)
    (h : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ))
    (h' : IsBoundedTerm (graphsCurve G) (graphsTerm G δ θ')) (hi : (graphsOperator h).IsInvertible)
    (hi' : (graphsOperator h').IsInvertible)
    (hm : graphsOperator h' - graphsOperator h ∈ approximable (GraphsSobolev G) (GraphsSquare G)) :
    relSign (graphsOperator h) (graphsOperator h') = 1 := by
  have h1 {θ₁ : ℝ → ℝ} (hθ : θ₁ ∈ ({θ, θ'} : Set (ℝ → ℝ))) :
      ∀ z ∈ (graphsCurve G).interior, ∀ q : ℂ × ℂ × ℂ,
        graphsTerm G δ θ₁ z (I • q) = I * graphsTerm G δ θ₁ z q := by
    rintro ⟨k, z⟩ hz q
    have h2 : graphsTerm G δ θ₁ ⟨k, z⟩ = _ := graphsTerm_toSum G δ θ₁ k z
    rw [h2]
    exact hG k z (toSum_mem_interior.1 hz) θ₁ hθ q
  exact relSign_eq_one_of_complex (jetsI_comp_jetsI_surface _) hi hi' hm
    (termOperator_comp_jetsI (isSurfaceField_graphs G) h (h1 (.inl rfl)))
    (termOperator_comp_jetsI (isSurfaceField_graphs G) h' (h1 (.inr rfl)))

/-- **Surfaces can be left out** if the further unknowns and equations are zero on them and the
equations are complex linear there: the equations for the other surfaces stay uniquely solvable, and
relative signs do not change. -/
theorem exists_isInvertible_of_injective (hf : Injective f) (hf' : Injective f')
    (hff : range f' = (range f)ᶜ) : ∃ c > 0, ∀ {δ : ℝ} {θ θ' : ℝ → ℝ}
    {A : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ} {b b' : FunctionBorder Y} {κ : ℝ},
    (∀ k, ∀ z ∈ (G (f' k)).curve.interior, (∀ h ∈ range b.unknown ∪ range b.equation ∪
      range b'.unknown ∪ range b'.equation, h ((G (f' k)).map z).1 ((G (f' k)).map z).2 = 0) ∧
      ∀ θ₁ ∈ ({θ, θ'} : Set (ℝ → ℝ)), ∀ q : ℂ × ℂ × ℂ,
        let B := deformedTerm α J (leftMul he v) E (G (f' k)).curve (G (f' k)).frame
          (G (f' k)).field (G (f' k)).function δ θ₁ z
        B (I • q) = I * B q) →
    ∀ (hS : (graphsSystem G δ θ A b).IsRegular (isSurfaceField_graphs G) κ)
      (hS' : (graphsSystem G δ θ' A b').IsRegular (isSurfaceField_graphs G) κ)
      (h : IsBoundedTerm (graphsCurve fun k => G (f k)) (graphsTerm (fun k => G (f k)) δ θ))
      (h' : IsBoundedTerm (graphsCurve fun k => G (f k)) (graphsTerm (fun k => G (f k)) δ θ')),
      let S := b.lift (graphsOperator h) (functionVector _) (functionForm _) 0
      let S' := b'.lift (graphsOperator h') (functionVector _) (functionForm _) 0
      (S.IsInvertible ∧ ∀ x, c * κ * ‖x‖ ≤ ‖S x‖) ∧ (S'.IsInvertible ∧ ∀ x, c * κ * ‖x‖ ≤ ‖S' x‖) ∧
        sign S S' = sign
          ((graphsSystem G δ θ A b).operator (isSurfaceField_graphs G) hS.isBoundedTerm)
          ((graphsSystem G δ θ' A b').operator (isSurfaceField_graphs G) hS'.isBoundedTerm) := by
  obtain ⟨a, d, hab⟩ := exists_isSumWith_graphs G hf hf' hff
  refine ⟨(max 1 ‖a.toContinuousLinearMap‖ * max 1 ‖d.symm.toContinuousLinearMap‖)⁻¹, by positivity,
    fun {δ θ θ' A b b' κ} hG hS hS' h h' => ?_⟩
  have hB := isBoundedTerm_graphsTerm_comp G hf' hS.isBoundedTerm
  have hB' := isBoundedTerm_graphsTerm_comp G hf' hS'.isBoundedTerm
  have h3 := hab A (b := b) (fun k z hz g hg => (hG k z hz).1 g (.inl (.inl hg)))
    hS.isBoundedTerm h hB
  have h4 := hab A (b := b') (fun k z hz g hg => (hG k z hz).1 g
    (hg.elim (fun hg => .inl (.inr hg)) .inr)) hS'.isBoundedTerm h' hB'
  refine ⟨⟨(h3.isInvertible hS.isInvertible).1, h3.le_norm hS.pos.le hS.le_norm⟩,
    ⟨(h4.isInvertible hS'.isInvertible).1, h4.le_norm hS'.pos.le hS'.le_norm⟩, ?_⟩
  have h5 := hS.corner_sub_mem (isSurfaceField_graphs G) hS' rfl fun z _ P =>
    graphsTerm_inr G θ' θ z P
  have h6 := relSign_graphsOperator (fun k => G (f' k)) (fun k z hz => (hG k z hz).2) hB hB'
    (h3.isInvertible hS.isInvertible).2 (h4.isInvertible hS'.isInvertible).2 (h3.sub_mem h4 h5).2
  have h7 := h3.sign_eq h4 hS.isInvertible hS'.isInvertible h5
  rw [h6, mul_one] at h7
  exact h7.symm

end SeibergWitten.VortexSurface
