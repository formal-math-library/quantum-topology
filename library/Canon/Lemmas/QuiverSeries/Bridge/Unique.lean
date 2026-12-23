/-
The symmetrically coloured invariants of a link are unique.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.QuiverSeries.Bridge.Model
import Canon.Lemmas.QuiverSeries.Bridge.TraceValue

/-!
# Uniqueness of symmetrically coloured invariants of links

The value of the cable of a braid word with one symmetriser on every cycle does not depend on the
strand that carries the symmetriser: it is the trace of the braid on the symmetric power.  With the
specialisations at odd rank this makes the invariants of a link independent of all choices.

## Main results

* `QuiverSeries.rowCableTrace_congr`: independence of the strand.
* `QuiverSeries.eq_of_isSymmetricColouredHomfly`: uniqueness for links.
-/

open CategoryTheory MonoidalCategory
open Homfly QuiverSeries.RibbonSkein QuiverSeries.SkeinModel BraidRep
open Homfly.SymColour (Specialises powHom)
open scoped Manifold

noncomputable section

namespace QuiverSeries

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory Idempotents.Karoubi.linear

universe w v u

/-- The value of the cable does not depend on the strands chosen in the cycles. -/
theorem rowCableTrace_congr {K : Type w} [Field K] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C]
    [MonoidalPreadditive C] [Linear K C] [MonoidalLinear K C] [IsIdempotentComplete C]
    {θ : 𝟭 C ≅ 𝟭 C} {X : C} {q a : Kˣ} (hX : IsHeckeObject θ X (q : K) (a : K))
    (ha : (a : K) ^ 2 ≠ 1) (ε : (𝟙_ C ⟶ 𝟙_ C) →ₗ[K] K) (hε : ε (𝟙 (𝟙_ C)) = 1) {k : ℕ}
    (w : List (Fin (k - 1) × Bool)) {p : ℕ} {f g : Fin p → Fin k}
    (hf : ∀ j, ∃! c, (Braid.strandPerm w).SameCycle (f c) j)
    (hg : ∀ j, ∃! c, (Braid.strandPerm w).SameCycle (g c) j) (r : ℕ) :
    rowCableTrace a⁻¹ q r w f = rowCableTrace a⁻¹ q r w g := by
  obtain ⟨V⟩ := hX.nonempty_symPowerData r
  rw [rowCableTrace_eq_ribbonTrace hX ha ε hε V w hf,
    rowCableTrace_eq_ribbonTrace hX ha ε hε V w hg]

/-- **The symmetrically coloured invariants of a link are unique.** -/
theorem eq_of_isSymmetricColouredHomfly {p : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p} {P P' : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly L P) (hP' : IsSymmetricColouredHomfly L P') : P = P' := by
  obtain ⟨k, w, e, hfc⟩ :=
    (⟨L.toSphere, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) p).exists_isFramedClosure
  funext r
  refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  set n := 2 * B + 1 with hn
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set u := SLnSkein.qParam n t with hu
  have hn2 : 0 < 2 * n := by omega
  have huQ : Transcendental ℚ (u : RatFunc ℚ) := by
    simpa [hu, SLnSkein.qParam, t] using SymColour.transcendental_t.2.pow hn2
  have huZ : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (u : RatFunc ℚ) :=
    (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).1 _ hn2
  have hq : ∀ m, 0 < m → (u : RatFunc ℚ) ^ m ≠ 1 :=
    fun m hm => (transcendental_int_unit_pow huZ).2 m hm.ne'
  obtain ⟨f, hf, hPf⟩ := specialises_rowCableTrace hP hfc r huZ (show 0 < n by omega)
  obtain ⟨g, hg, hPg⟩ := specialises_rowCableTrace hP' hfc r huZ (show 0 < n by omega)
  refine ⟨u, n, _, huQ, by simp; omega, hPf, ?_⟩
  have : MonoidalLinear (RatFunc ℚ)
      (Idempotents.Karoubi (SLnSkein.HeckeCat (RatFunc ℚ) n t)) :=
    Idempotents.Karoubi.monoidalLinear _
  have hX := SLnSkein.HeckeCat.isHeckeObject_envelopeStrand t ⟨B, hn⟩ hq
  rw [rowCableTrace_congr hX ?_ (SLnSkein.HeckeCat.unitEntry n t)
    (SLnSkein.HeckeCat.unitEntry_id t) w hf hg r]
  · exact hPg
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  exact hq _ (by omega)

end QuiverSeries
