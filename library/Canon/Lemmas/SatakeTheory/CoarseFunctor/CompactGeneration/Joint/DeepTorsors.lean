import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.FrameEulerTrace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Dictionary.AdjointRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.DeltaTensor

/-!
# Contracting elements at deep torsors

Let a family of torsors on a curve be versal at its points.  At a point where a high twist of the
bundle of a faithful representation has first cohomology, some infinitesimal automorphism of the
family contracts towards the point, with negative roots on the fibre of a good bundle of large
weight.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_isContracting_goodBundle`
-/

noncomputable section

open RightComodule TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (PointDerivation adjointCoact antipode)
open SatakeTheory.CoarseFunctor.FamilyDerivation SatakeTheory.CoarseFunctor.Point

universe u

namespace SatakeTheory.CoarseFunctor.Joint

/-- A multiple of a large trace exceeds the other contributions to a root. -/
theorem neg_of_abs_sub_le {c₀ A : ℕ} {w τ ρ i e l a : ℤ} (hw : 0 < w) (hA : (A + 1 : ℕ) * w ≤ τ)
    (hρ : |ρ| ≤ c₀ * τ) (hl : c₀ * |i| + |e| < l)
    (ha : |a - (i * ρ - 2 * l * τ)| ≤ (e + l * A) * w) : a < 0 := by
  have h₁ : |i * ρ| ≤ |i| * (c₀ * τ) := (abs_mul i ρ).trans_le (by gcongr)
  have h₂ := le_abs_self (i * ρ)
  have h₃ := le_abs_self (a - (i * ρ - 2 * l * τ))
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self e) hw.le
  have hl₀ : 0 < l := lt_of_le_of_lt (by positivity) hl
  push_cast at hA
  have h₅ : l * ((A + 1) * w) ≤ l * τ := mul_le_mul_of_nonneg_left hA hl₀.le
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) hA
  have h₆ : (c₀ * |i|) * τ < l * τ :=
    mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg e)) hl) hτ
  have h₇ : |e| * w < l * w :=
    mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hl) hw
  nlinarith

/-- **Deep torsors have a contracting element.**  Here `χ` is half the character of the adjoint
bundle, `m` is large, and the first cohomology of the `m - 1`-st twist does not vanish. -/
theorem exists_isContracting_goodBundle {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (C : TwoChartCurve k) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hdet : (Matrix.of c).det = 1) {r : ℕ} (b : Module.Basis (Fin r) k (PointDerivation k H))
    {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hdetd : (Matrix.of d).det = 1) :
    ∃ c₀ : ℕ, ∀ A : ℕ, ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ {S : Type u} [CommRing S] [Algebra k S]
      [Algebra.FormallySmooth k S] {T : TwoChartTorsor H C S} {F : TwoChartTorsor H C k}
      {z : S →ₐ[k] k} {h : TwoChartTorsor.Hom z T F} (_ : IsVersal h)
      (_ : ¬ Function.Surjective (F.cech c (m - 1)))
      {a : ℕ} {m₁ : ℤ} {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m₁ v)
      (_ : Function.Surjective (T.cech c m₁)) {χ : closedForms S (Atiyah T)}
      (_ : ∀ {x s}, ofSource h x = ofTarget h s →
        2 * z (χ.1 x) = s.eulerTrace (fun i j ↦ antipode k (d j i)) 0)
      (J : Ideal C.A₀) {i e : ℤ} {l j : ℕ}, c₀ * |i| + |e| < l → j = e + l * A →
      ∃ x : Atiyah T, IsContracting (RingHom.ker z) (GoodBundle hv χ J i l j) x := by
  have h₀ := Lambda.exists_atiyah_grading hμ C hc htop hdet b hd hdetd
  obtain ⟨c₀, hc₀⟩ := h₀
  refine ⟨c₀, fun A ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := hc₀ (A + 1)
  refine ⟨m₀, fun m hm S _ _ _ T F z h hver hF a m₁ v hv hT χ hχ J i e l j hl hj ↦ ?_⟩
  obtain ⟨g, w, τ, ρ, l', l₀, l₁, ⟨hw, hτ, hρ⟩, ⟨hl', hg⟩, ⟨hl₀, hg₀⟩, ⟨hl₁, hg₁⟩, htr, htr'⟩ :=
    hm₀ F fun h₁ ↦ hF (TwoChartTorsor.surjective_cech_mono h₁ (by omega))
  obtain ⟨x, hx, hxz, hx₀, hx₁⟩ := hver.exists_lift hμ g hg₀
    fun η ↦ isAdjointCoboundary_applyRoots hd hg₁
  have hχx : (goodForm hv χ i l).1 x - (i * ρ - 2 * l * τ : ℤ) ∈ RingHom.ker z := by
    have h₁ : (goodForm hv χ i l).1 x = i * χ.1 x - 2 * l * (frameTrace hv).1 x := by
      simp [goodForm, mul_assoc]
    have h₂ := (hχ hx).trans htr'
    rw [RingHom.mem_ker, h₁, map_sub, map_sub, map_mul, map_mul, map_mul, map_intCast, map_natCast,
      map_intCast, map_ofNat, apply_frameTrace hc hT hv hx, htr,
      mul_left_cancel₀ (two_ne_zero (α := k)) h₂]
    simp
  obtain ⟨l₂, hl₂, hE⟩ := exists_applyRoots_twist_tensorPower hxz hl'
    (applyRoots_evalModule₀_mem hc hx hg (I := J)) j hχx
  exact ⟨x, hxz, ⟨l₀, hl₀, hx₀⟩, ⟨_, List.forall_mem_map.2 fun a ha ↦ neg_nonneg.2 (hl₁ a ha), hx₁⟩,
    l₂, fun a ha ↦ neg_of_abs_sub_le hw hτ hρ hl (hj ▸ hl₂ a ha), hE⟩

end SatakeTheory.CoarseFunctor.Joint
