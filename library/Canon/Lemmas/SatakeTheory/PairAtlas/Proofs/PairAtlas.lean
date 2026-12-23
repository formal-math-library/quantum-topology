import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.MovedArcs
import Canon.Lemmas.SatakeTheory.ArcOrbits.TorusSeries
import Canon.Lemmas.SatakeTheory.PairAtlas.DeepCharacters
import Canon.Lemmas.SatakeTheory.PairAtlas.ExistsTwistCharts
import Canon.Lemmas.SatakeTheory.PairAtlas.PairFunctionals
import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.ArcAtlas
import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.ArcPoint
import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.LoopFrameTwists
import Canon.Lemmas.SatakeTheory.PairAtlas.Proofs.TransitionFrames

/-!
# Atlases by arcs for a pair and its twist

A torus bundle with maps of the simple roots is twisted at a point of the curve. The bundles over
the torus bundle and those over its twist have atlases by arcs at the point, whose points are
changes of one bundle. The characters of both are residues of arcs.

## Main result

* `LanglandsStatement.CharacterPair.IsTwist.exists_isArcAtlas`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SplitTorus BunUnipotent
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement Module PositiveGradedBialgebra

/-- A coefficient of a product of power series. -/
theorem PowerSeries.sum_range_coeff_smul {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (q : PowerSeries k) (f : PowerSeries A) {m n : ℤ} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n.toNat, (if (j : ℤ) < m then coeff (m - 1 - j).toNat q else 0) • coeff j f =
      coeff (m - 1).toNat (f * map (algebraMap k A) q) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j ↦ coeff i f * coeff j (map (algebraMap k A) q)]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [Finset.mem_range] at hj
    rw [if_neg (by omega), zero_smul]
  · rw [Finset.mem_range] at hj
    rw [if_pos (by omega), coeff_map, Algebra.smul_def, mul_comm,
      show (m - 1 - j).toNat = (m - 1).toNat - j by omega]

namespace SatakeTheory.PointedCover

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : testScheme (.of k k) ⟶ X}
  (D : PointedCover x) {Λ : Type u} [AddCommGroup Λ]

theorem power_add (l l' : Λ →+ ℤ) : D.power (l + l') = D.power l * D.power l' :=
  MonoidHom.ext fun _ ↦ congrArg Units.val (zpow_add _ _ _)

theorem mul_power_neg_mul_power (t : Multiplicative Λ →* D.R) (l : Λ →+ ℤ) :
    t * D.power (-l) * D.power l = t := by
  have h : D.power (0 : Λ →+ ℤ) = 1 := MonoidHom.ext fun _ ↦ congrArg Units.val (zpow_zero _)
  rw [mul_assoc, ← power_add, neg_add_cancel, h, mul_one]

end SatakeTheory.PointedCover

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : specOver (.of k k) ⟶ X} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : IsReductive k H) {P : Pinning k H Λ} {w w' : CharacterPair P X} {l₀ : Λ →+ ℤ}
  {U₀ U₁ : X.left.Opens} {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {ψ : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {ψ' : (bunUnipotentStack P.toBorelTorus X w'.torsor).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

include hG in
/-- **Arcs at a point are atlases for a pair and for its twist**, by changes of one bundle. -/
theorem _root_.LanglandsStatement.CharacterPair.IsTwist.exists_isArcAtlas
    (h : w.IsTwist w' (-Finsupp.single x l₀)) (hl₀ : P.IsDominant l₀)
    (hw : ∀ p, w.IsRegularAt (x.left p)) (hr : IsCechTrace U₀ U₁ r)
    (hψ : IsCharacterOn P w.map ψ U₀ U₁ r) (hψ' : IsCharacterOn P w'.map ψ' U₀ U₁ r) (m : ℤ) :
    ∃ (V : X.left.Opens) (s : Γ(X.left, V)) (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
      (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (E₁ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver (.of k k)))
      (σ : DiscFrame hV hs hx E₁) (a : P.simpleRoots → H ⧸ P.radical) (μ : Λ →+ ℤ) (N : ℕ)
      (y : BunUnipotentPoint P.toBorelTorus X w.torsor)
      (y' : BunUnipotentPoint P.toBorelTorus X w'.torsor),
      (∀ α, a α ∈ P.radicalGrading α.1 ∧ a α ≠ 0) ∧ (∀ β ∈ P.positiveRoots, m ≤ μ β) ∧
        IsArcAtlas σ a μ μ N ψ y ∧ IsArcAtlas σ a μ (μ + l₀) N ψ' y' := by
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨K⟩ := nonempty_twistCharts h
  obtain ⟨l, a, q, ha, hread, hread', hl⟩ := exists_functionals hG K hw hr hψ hψ'
  obtain ⟨μ, hμ, hμm, hμs⟩ :=
    exists_deep K.toPointedCover hG P.toBorelTorus K.charts.point (max m 1)
  let t := K.charts.point * K.power (-μ)
  have ht₀ : K.charts.point = t * K.power μ :=
    (PointedCover.mul_power_neg_mul_power K.toPointedCover _ μ).symm
  have ht₁ : K.charts'.point = t * K.power (μ + l₀) :=
    K.point_eq.trans ((congrArg (· * K.power l₀) ht₀).trans ((mul_assoc _ _ _).trans
      (congrArg (t * ·) (PointedCover.power_add _ μ l₀).symm)))
  have hμ₁ (β) (hβ : β ∈ P.positiveRoots) : 0 < μ β := (le_max_right m 1).trans (hμm β hβ)
  obtain ⟨E₁, σ, hσ⟩ := exists_hasTransition K.toPointedCover
    (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t)
  obtain ⟨θ, hθ⟩ := exists_powerSeries_character hG P.toBorelTorus q fun α ↦ (ha α).2.2
  obtain ⟨σ', hσ'⟩ := σ.exists_act P.toBorelTorus θ
  have key {F : SchemeTorsor P.toBorelTorus.torusGroup X}
      (c : TwoCharts Λ X F K.R₀ K.R₁ K.R K.a₀ K.a₁) (hc₀ : c.chart₀ = chartι K.isAffineOpen₀)
      (hc₁ : c.chart₁ = chartι K.isAffineOpen₁) {ν : Λ →+ ℤ}
      (hν : ∀ β ∈ P.positiveRoots, μ β ≤ ν β) (hc : c.point = t * K.power ν)
      {ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
      (hψ : K.ReadsCoordinates c ψ l a) : ∃ y, IsArcAtlas σ' a μ ν
        (∑ᶠ β : P.positiveRoots, finrank k (LinearMap.ker
          (lineDifference K.a₀ K.a₁ (t (Multiplicative.ofAdd β.1))))) ψ y := by
    obtain ⟨n, y, u, hn, hu, hb, hy, hv⟩ := exists_arcPoint K.toPointedCover hG c hc₀ hc₁
      (fun β hβ ↦ (hμ β hβ).trans (hν β hβ)) hc hμs hσ
    refine ⟨y, ⟨n, hn⟩, ⟨_, hu.act θ, hσ' _ _ _ hb, ?_⟩, hy⟩
    rw [hv ψ l a (fun α ↦ (ha α).1) hψ, arcResidue_eq_finsum (fun α ↦ (ha α).1)
      fun α hα ↦ hμ₁ α (P.simpleRoots_subset hα)]
    refine finsum_congr fun α ↦ ?_
    have hα := P.simpleRoots_subset α.2
    rw [CharacterAction.pointHom_act_apply, (CharacterAction.mem_grading _).1 (ha α).1,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
    refine (Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) (hl μ α j)).trans
      ((PowerSeries.sum_range_coeff_smul (A := y.borel.algebra) (q α) _ (hμ₁ _ hα)
        (hν _ hα)).trans ?_)
    rw [← hθ α]
    rfl
  obtain ⟨y, hy⟩ := key K.charts K.chart₀_eq K.chart₁_eq (fun _ _ ↦ le_rfl) ht₀ hread
  obtain ⟨y', hy'⟩ := key K.charts' K.chart₀_eq' K.chart₁_eq' (ν := μ + l₀)
    (fun β hβ ↦ le_add_of_nonneg_right (hl₀ β hβ)) ht₁ hread'
  exact ⟨_, _, _, _, _, E₁, σ', a, μ, _, y, y', fun α ↦ ⟨(ha α).1, (ha α).2.1⟩,
    fun β hβ ↦ (le_max_left m 1).trans (hμm β hβ), hy, hy'⟩

end SatakeTheory.HeckeSlices

end
