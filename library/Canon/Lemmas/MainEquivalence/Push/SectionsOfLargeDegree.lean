import Canon.ClassicalLanglands.Representation.Character
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Push.LineDegree
import Canon.Lemmas.MainEquivalence.Push.UniversalSections

/-!
# Universal sections near the points of large degree

A line of degree `d > 2g - 2` on the curve has no first cohomology, and `d + 1 - g` sections. Both
spread out to a neighbourhood in each family of lines, and there is a universal section there.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isFrame_of_surjective_point`: near a point without
  first cohomology the sections have a frame.
* `MainEquivalence.exists_forall_isUniversalSection`: universal sections exist near the points of
  large degree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Module
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.MainEquivalence (curveGenus)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {T : TwoChartTorsor H C R}

/-- Near a point with an onto Čech map the Čech map is onto and the sections have a frame. -/
theorem exists_isFrame_of_surjective_point (hc : FDComod.IsComatrix (k := k) c) {q : R →ₐ[k] k}
    {T₀ : TwoChartTorsor H C k} (h : Hom q T T₀) (hs : Function.Surjective (T₀.cech c m)) :
    ∃ g, q g ≠ 0 ∧ ∃ b : ℕ, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        Function.Surjective (T'.cech c m) ∧ ∃ v : Fin b → _, T'.IsFrame c m v := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' - 1 := ⟨m + 1, by ring⟩
  let p : Ideal R := RingHom.ker q
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R p.ResidueField)
  obtain ⟨h', -⟩ := h.existsUnique_factor (χ := Algebra.ofId k p.ResidueField) (fun z ↦ by
    have hz : z - algebraMap k R (q z) ∈ p := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    have := (Ideal.algebraMap_residueField_eq_zero (I := p)).2 hz
    rw [map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply] at this
    exact this) h₁
  obtain ⟨g, hg, _, b, hb⟩ :=
    T.exists_frames_of_surjective_residue hc p h₁ (h'.surjective_cech hc hs)
  exact ⟨g, hg, b, fun R' _ _ f T' h hu ↦ ⟨(hb R' f T' h hu).1, (hb R' f T' h hu).2.2⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace MainEquivalence

/-- The comatrix of the standard character. -/
theorem antipode_coeff_character {k : Type u} [Field k]
    (e : Basis (Fin 1) k (FDComod.character k (1 : ℤ))) (i l : Fin 1) :
    HopfAlgebra.antipode k (FDComod.coeff _ e l i) = lineComatrix k i l := by
  have : FDComod.coeff _ e l i = .single 1 1 := by
    refine (FDComod.coordTensor_basis_tmul _ _ _ _).trans (if_pos (Subsingleton.elim l i))
  rw [this]
  simp

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ℓ : BunPoint X (lineUnits k)}

/-- **Universal sections exist** near the points of large degree. -/
theorem exists_forall_isUniversalSection [CharZero k]
    {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (q : ℓ ⟶ ⟨.of k k, T⟩) {d : ℕ}
    (hT : (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
      (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d) (hd : 2 * curveGenus X < d + 2) :
    ∃ f, q.map f ≠ 0 ∧ ∃ n, d + 1 = n + curveGenus X ∧ ∀ {ℓ' : BunPoint X (lineUnits k)}
      (g : ℓ ⟶ ℓ'), IsUnit (g.map f) → ∃ (w : BunPoint X (lineUnits k)) (m : ℓ' ⟶ w)
        (s : SectionOfLine w.torsor) (x : Fin n → w.algebra) (z : w ⟶ ℓ')
        (s₀ : SectionOfLine ℓ'.torsor), IsUniversalSection m s ∧ IsSectionCoordinates m s x ∧
          m ≫ z = 𝟙 ℓ' ∧ z.torsor.hom ≫ s.toFun = (s₀.smul 0).toFun := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let A := restriction C ℓ
  let A₀ := restriction C ⟨.of k k, T⟩
  obtain ⟨h₁, h₂⟩ := A₀.isRealisation.surjective_cech_of_hasLineDegree (K := k)
    (show Basis (Fin 1) k (FDComod.character k (1 : ℤ)) from .singleton (Fin 1) k) hT hd
    (antipode_coeff_character _)
  obtain ⟨f, hf, n, hn⟩ := TwoChartTorsor.exists_isFrame_of_surjective_point
    (isComatrix_lineComatrix k) (A.hom A₀ q) h₁
  obtain ⟨-, v, hv⟩ := hn k q.map.hom A₀.family (A.hom A₀ q) (isUnit_iff_ne_zero.2 hf)
  refine ⟨f, hf, n, h₂ hv, fun {ℓ'} g hg ↦ ?_⟩
  obtain ⟨h, w, hw⟩ := hn _ g.map.hom _ (A.hom (restriction C ℓ') g) hg
  exact exists_isUniversalSection _ h hw

end MainEquivalence
