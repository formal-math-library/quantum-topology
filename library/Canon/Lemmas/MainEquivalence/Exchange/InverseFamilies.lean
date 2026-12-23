import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsTheory.LoopFamilies.CellArc
import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains

/-!
# Families of loops in the orbit of an inverse

For a dominant cocharacter `l` of a connected reductive group the orbit of `t ^ (-l)` in the affine
Grassmannian has a family of loops of its dimension `⟨2ρ, l⟩`.

## Main results

* `SatakeTheory.MainEquivalence.exists_inverseFamily`: the family.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsTheory
open SatakeTheory.OneLabel (FramedChain framedChains DiscChange)
open MainEquivalence (loopTranslation_neg map_loopTranslation toLoopGroup_arcMap)
open FurtherNotions.SchubertVariety (loopTranslation_self)

namespace SatakeTheory.MainEquivalence

/-- A family of loops that is injective modulo arcs on rational points has finite fibres. -/
theorem hasFiniteRationalFibres_of_loop {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {A : CommAlgCat.{u} k} {g : LoopGroup k H A}
    (hg : ∀ z z' : A →ₐ[k] k, (LoopGroup.map k H z g)⁻¹ * LoopGroup.map k H z' g ∈
      (ArcGroup.toLoopGroup k H k).range → z = z') :
    HasFiniteRationalFibres (framedChains k H 1) (⟨A, fun _ => g⟩ : FramedChain k H 1) := by
  rintro (b : FramedChain k H 1) ⟨e⟩
  have key (φ : (⟨A, fun _ => g⟩ : FramedChain k H 1) ⟶ b) :=
    FramedChain.Hom.isArc (φ ≫ FramedChain.toPush b e.hom) 0
  refine @Finite.of_subsingleton _ ⟨?_⟩
  rintro ⟨_, φ, rfl⟩ ⟨_, φ', rfl⟩
  refine Subtype.ext ((cancel_mono e.hom).1 (CommAlgCat.hom_ext (hg _ _ ?_)))
  have h := mul_mem (inv_mem (key φ)) (key φ')
  rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, DiscChange.loops_ofUnit_one,
    DiscChange.loops_ofUnit_one] at h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X) {l : X →+ ℤ}
  (hl : P.IsDominant l)

include hH hl

/-- The inverse of a dominant translation is, up to arcs, a dominant translation with an orbit of
the same dimension. -/
theorem exists_loopPoint_neg_eq_mul : ∃ (m : X →+ ℤ) (x y : ArcGroup k H k), P.IsDominant m ∧
    m P.twoRho = l P.twoRho ∧ P.loopPoint (-l) =
      ArcGroup.toLoopGroup k H k x * P.loopPoint m * ArcGroup.toLoopGroup k H k y := by
  obtain ⟨m, ⟨hm, x, hx⟩, -⟩ := P.existsUnique_mem_arcOrbit hH (P.grassmannianPoint (-l))
  obtain ⟨y, hy⟩ := loopQuotientPoint_ground_eq_iff.1 hx
  obtain ⟨w, -, -, hw, -, hlow⟩ := P.exists_longest hH
  have h₀ (c : X →+ ℤ) (hc : c ∈ AddSubmonoid.closure P.positiveCoroots) : 0 ≤ c P.twoRho :=
    (P.twoRho_nonneg_and_eq_zero hH hc).1
  have h₁ := h₀ _ (hlow m hm (-l) ⟨x, hx⟩)
  have h₂ := h₀ _ (hlow l hl (-m) ⟨y, ?_⟩)
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, hw] at h₁ h₂
    exact ⟨m, x, y, hm, by lia, by rw [hy]; group⟩
  · refine loopQuotientPoint_ground_eq_iff.2 ⟨x, ?_⟩
    rw [← loopTranslation_self, ← loopTranslation_self, loopTranslation_neg] at hy ⊢
    rw [hy, loopTranslation_self, loopTranslation_self]
    group

/-- **A family of loops in the orbit of the inverse of `t ^ l`**, of the dimension of the orbit. -/
theorem exists_inverseFamily : ∃ (d : ℕ) (u : ArcGroup k H (MvPolynomial (Fin d) k)),
    (d : ℤ) = l P.twoRho ∧ HasFiniteRationalFibres (framedChains k H 1)
      (⟨.of k (MvPolynomial (Fin d) k), fun _ => ArcGroup.toLoopGroup k H _ u *
        (loopTranslation P l _)⁻¹⟩ : FramedChain k H 1) := by
  obtain ⟨m, x, y, hm, hml, e⟩ := exists_loopPoint_neg_eq_mul hH P hl
  obtain ⟨d, a, hd, ha⟩ := LoopFamilies.exists_cellArc P hH hm
  refine ⟨d, a * ArcGroup.map k H (Algebra.ofId k _) x⁻¹, hd.trans hml,
    hasFiniteRationalFibres_of_loop fun z z' h => ha z z' ?_⟩
  have key (z : MvPolynomial (Fin d) k →ₐ[k] k) : LoopGroup.map k H z
      (ArcGroup.toLoopGroup k H _ (a * ArcGroup.map k H (Algebra.ofId k _) x⁻¹) *
        (loopTranslation P l _)⁻¹) = ArcGroup.toLoopGroup k H k (ArcGroup.map k H z a) *
          loopTranslation P m k * ArcGroup.toLoopGroup k H k y := by
    have h (v : ArcGroup k H k) : ArcGroup.map k H z (ArcGroup.map k H (Algebra.ofId k _) v) = v :=
      Points.toAlgHom_injective (AlgHom.ext fun f => PowerSeries.ext fun n => by
        simp [ArcGroup.map, Points.toAlgHom_pointsMap, PowerSeries.mapAlgHom_apply])
    rw [map_mul, ← toLoopGroup_arcMap, map_mul, h, map_inv, map_loopTranslation,
      ← loopTranslation_neg, loopTranslation_self, e, loopTranslation_self, map_mul, map_inv]
    group
  rw [key, key] at h
  have h' := mul_mem (mul_mem (⟨y, rfl⟩ : ArcGroup.toLoopGroup k H k y ∈
    (ArcGroup.toLoopGroup k H k).range) h) (⟨y⁻¹, rfl⟩ : ArcGroup.toLoopGroup k H k y⁻¹ ∈
      (ArcGroup.toLoopGroup k H k).range)
  convert h' using 1
  rw [map_inv]
  group

end SatakeTheory.MainEquivalence
