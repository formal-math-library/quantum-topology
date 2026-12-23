/-
The reference curves of all lifts of generators have one bound.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FiniteLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LiftCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaleBounds

/-!
# The reference curves of all lifts

Each lift of a generator of a Heegaard diagram has a reference curve in the plug. There are finitely
many lifts with bounded places on the collars, so these curves have one bound, and it is found
before the height of the barriers.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_isEndCurve_endCurve`: one bound for all reference curves.
* `SeibergWitten.HeegaardPlug.holdsForStars_hasEndCurve`: **reference curves exist.**
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open MonopoleFloer FurtherProofs.MonopoleKnot Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : HeegaardFloer.AnalyticDiagram o}
  {or : E.Orientations} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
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
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)
include hE hD hz hF hcl ht hv hwind hm hm1 hw hA

/-- **All bounded lifts have reference curves**, with one bound. -/
theorem exists_holds_isEndCurve_endCurve (n₀ : ℕ) :
    ∃ k₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k₀ n { s with bound := K } = k₀ n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s η N => k₀ n s ≤ s.bound ∧
        ∀ (G₀ : ExactField (-o)) (Q : DataPath Y) (t : Manifold.VectorFieldClass (𝓡 3) Y),
        G₀.frame = N.frame → G₀.form = (F n).form → IsFieldPath Q G₀ → N.IsFitting Q.direction →
        Q.direction = m → (Q.opposite.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) →
        ∀ x ∈ E.spinGenerators t, ∀ u, IsEndLabel P n₀ x u → u.2 < T →
          N.IsEndCurve Ω s (k₀ n s) Q.direction (N.liftEnd η x u)
            (N.endCurve Ω s Q.direction (N.liftEnd η x u)) := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : {l : E.Generator × EndLabel (E.genus + 1 - 1) | IsEndLabel P n₀ l.1 l.2}.Finite :=
    (finite_univ.biUnion fun (x : E.Generator) _ => (finite_singleton x).prod
      ((finite_lifts hA.isCollar hw hA.pos x.1 n₀).prod (finite_Iic n₀))).subset
        fun l hl => mem_biUnion (mem_univ l.1) ⟨rfl, hl⟩
  have := this.to_subtype
  obtain ⟨k₀, hk₀, h⟩ := HoldsWithScale.exists_bound (F := F) (w := w) (A := A) (P := P) (ν := ν)
    (ε := ε) (δ := δ)
    (J := {l : E.Generator × EndLabel (E.genus + 1 - 1) | IsEndLabel P n₀ l.1 l.2})
    (Q := fun l k {n _ _ _ _} s η N => ∀ (G₀ : ExactField (-o)) (Q : DataPath Y)
        (t : Manifold.VectorFieldClass (𝓡 3) Y), G₀.frame = N.frame → G₀.form = (F n).form →
        IsFieldPath Q G₀ → N.IsFitting Q.direction → Q.direction = m → l.1.1 ∈ E.spinGenerators t →
        (Q.opposite.datum 0).IsOver o t (.refl (𝓡 3) Y ∞) → (l.1.2.2 : ℝ) < T →
          ∃ X, N.IsEndCurve Ω s k Q.direction (N.liftEnd η l.1.1 l.1.2) X)
    (fun l k k' hk {n _ _ _ _} s η N h G₀ Q t h1 h2 h3 h4 h5 h6 h7 h8 =>
      (h G₀ Q t h1 h2 h3 h4 h5 h6 h7 h8).imp fun X hX => hX.mono hk) fun l => by
      obtain ⟨k₀, hk₀, h⟩ := exists_holds_exists_isEndCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA
        Ω l.1.1 fun j => (l.2.1 j).1
      exact ⟨k₀, hk₀, h.mono fun {n _ _ _ _} s η N h G₀ Q t h1 h2 h3 h4 h5 h6 h7 =>
        h G₀ Q t h1 h2 h3 h4 h5 h6 h7 _⟩
  refine ⟨k₀, hk₀, ((holdsWithScale_le_bound F w A P ν ε δ (fun n _ s => k₀ n s) fun n _ s K => by
    rw [hk₀]).and h).mono fun {n _ _ _ _} s η N ⟨hk, h⟩ => ⟨hk, fun G₀ Q t h1 h2 h3 h4 h5 ht x hx u
      hu huT => ?_⟩⟩
  obtain ⟨X, hX⟩ := h ⟨(x, u), hu⟩ G₀ Q t h1 h2 h3 h4 h5 hx ht huT
  exact hX.isEndCurve_endCurve

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Reference curves exist** for all bounded lifts of the generators of a class. -/
theorem holdsForStars_hasEndCurve {s : Manifold.VectorFieldClass (𝓡 3) Y} {a : ℝ}
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (n₀ : ℕ) :
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {_ _ _ _ _} σ η N Q _ _ _ _ _ =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ (x : E.spinGenerators s) u, IsEndLabel P n₀ x.1 u → (u.2 : ℝ) < T →
        N.HasEndCurve Ω σ Q.direction (N.liftEnd η x.1 u) := by
  borelize Y
  refine ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => ?_⟩
  obtain ⟨k₀, -, h⟩ := exists_holds_isEndCurve_endCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω
    n₀
  exact h.mono fun σ η N ⟨hk, h⟩ G G₀ Q hG hQ _ hs _ _ => .of_forall fun r _ _ x u hu huT =>
    ⟨_, hk, _, h G₀ Q s hG.frame_eq hG.form_eq hG.isFieldPath hG.isFitting hQ hs x.1 x.2 u hu huT⟩

end SeibergWitten.HeegaardPlug
