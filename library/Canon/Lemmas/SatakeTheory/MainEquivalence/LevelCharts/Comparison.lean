import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalFiniteness
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.ConstantAlgebra
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.FrameMatrix

/-!
# The comparison of level charts

On the coproduct of a level chart and a chart with a level frame, in the gerbe of square roots of a
line on the stack of bundles, the changes of the frame and the translations act by derivations.
They are a basis of the derivations over the functions of the other chart, and multiply the matrix
between the two frames.

## Main results

* `SatakeTheory.MainEquivalence.base_mem_of_map_eq`: invariant ideals are stable under derivations.
* `SatakeTheory.MainEquivalence.exists_frameComparison`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory.CoarseFunctor.FamilyDerivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {a w d : SquareRootPoint L}
  {i : a ⟶ d} {j : w ⟶ d} (h2 : IsUnit (2 : k)) (A : Restriction C a.point)
  (W : Restriction C w.point)
  (hd : ∀ {y : SquareRootPoint L} (f : a ⟶ y) (g : w ⟶ y), ∃! t : d ⟶ y, i ≫ t = f ∧ j ≫ t = g)
  (ha : (squareRootGerbe L).HasInfinitesimalLifting a) [Algebra.Smooth k a.point.algebra]

include h2 ha in
/-- **Invariant ideals are stable under derivations**: an ideal of a smooth chart that generates the
same ideal along all maps is stable under the derivations of the family. -/
theorem base_mem_of_map_eq {I : Ideal a.point.algebra}
    (hI : ∀ {b : SquareRootPoint L} (m m' : a ⟶ b), I.map m.point.map.hom = I.map m'.point.map.hom)
    (x : Atiyah A.family) {f : a.point.algebra} (hf : f ∈ I) : x.base f ∈ I := by
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj a) := ‹Algebra.Smooth k a.point.algebra›
  obtain ⟨e, n, m, he, hm, -⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L ha a
  have he' {y} (f g : a ⟶ y) : ∃! t : e ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    simpa only [and_comm] using he g f
  let := m.point.map.hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat a.point.algebra e.point.algebra :=
    ClassicalPrestack.faithfullyFlat_of_coproduct (X := squareRootGerbe L) he' hm
  obtain ⟨z, hz⟩ := (bijective_ofTarget_of_coproduct h2 A A (restriction C e.point) he').2
    (ofSource (A.hom (restriction C e.point) m.point) x, 0)
  have h₁ (b) : z.base (m.point.map.hom b) = m.point.map.hom (x.base b) :=
    LinearMap.congr_fun (congrArg (base ·.1) hz) b
  have h₂ (b) : z.base (n.point.map.hom b) = 0 := LinearMap.congr_fun (congrArg (base ·.2) hz) b
  rw [← I.comap_map_eq_self_of_faithfullyFlat (B := e.point.algebra), Ideal.mem_comap]
  refine (hI m n).ge ?_
  refine (congrArg (· ∈ I.map n.point.map.hom) (h₁ f)).mp ?_
  refine Submodule.span_induction (p := fun b _ ↦ z.base b ∈ I.map n.point.map.hom) ?_ ?_ ?_ ?_
    ((hI m n).le (Ideal.mem_map_of_mem _ hf))
  · rintro _ ⟨b, -, rfl⟩
    exact (h₂ b).symm ▸ zero_mem _
  · simp
  · exact fun b b' _ _ h h' ↦ map_add z.base b b' ▸ add_mem h h'
  · intro s b hb h
    exact (z.leibniz s b).symm ▸ add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hb)

variable {n ℓ N r : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {φ : Fin ℓ → EvalModule A.family.P₀ c (Ideal.span {C.t ^ N})} {x : Fin r → a.point.algebra}
  (hφ : IsLevelChart A.family φ x) {ψ : Fin ℓ → EvalModule W.family.P₀ c (Ideal.span {C.t ^ N})}
  (hψ : IsLevelFrame W.family ψ) [Algebra a.point.algebra d.point.algebra]
  [Algebra w.point.algebra d.point.algebra] [IsScalarTower k w.point.algebra d.point.algebra]
  (hi : ∀ r, algebraMap a.point.algebra d.point.algebra r = i.point.map.hom r)
  (hj : ∀ r, algebraMap w.point.algebra d.point.algebra r = j.point.map.hom r)

include h2 hd ha hc hφ hψ hi hj in
/-- **The comparison of a level chart with a chart with a level frame.**  On the coproduct the
derivations along the level chart are the changes of its frame and the translations; the comparison
`g` of the two frames is an invertible matrix on which they act from the right. -/
theorem exists_frameComparison :
    ∃ (κ : LevelAlgebra k N ℓ × (Fin r → k) →ₗ[k]
        Derivation w.point.algebra d.point.algebra d.point.algebra)
      (g : d.point.algebra ⊗[k] LevelAlgebra k N ℓ)
      (δ : LevelAlgebra k N ℓ × (Fin r → k) →ₗ[k] Derivation k a.point.algebra a.point.algebra),
      IsBaseChange d.point.algebra κ ∧ (∀ u v, κ ⁅u, v⁆ = ⁅κ u, κ v⁆) ∧ IsUnit g ∧
      (∀ u, (((κ u : d.point.algebra →ₗ[w.point.algebra] d.point.algebra).restrictScalars k).rTensor
        (LevelAlgebra k N ℓ)) g = g * (1 ⊗ₜ u.1)) ∧
      (∀ u l, κ u (algebraMap _ _ (x l)) = algebraMap k _ (u.2 l)) ∧
      (∀ u v, δ ⁅u, v⁆ = ⁅δ u, δ v⁆) ∧
      (∀ u b, κ u (algebraMap _ _ b) = algebraMap _ _ (δ u b)) ∧
      (∀ b : d.point.algebra, ∃ M : Submodule a.point.algebra d.point.algebra, M.FG ∧ b ∈ M ∧
        ∀ u, ∀ y ∈ M, κ u y ∈ M) ∧
      ∀ I : Ideal a.point.algebra, (∀ {b : SquareRootPoint L} (m m' : a ⟶ b),
        I.map m.point.map.hom = I.map m'.point.map.hom) → ∀ u, ∀ f ∈ I, δ u f ∈ I := by
  obtain ⟨θ, hθ, hθφ, hθx⟩ := hφ.exists_isConstantAlgebra hc
  let D := restriction C d.point
  have hwa := bijective_ofTarget_of_coproduct h2 W A D (i := j) (j := i) fun f g ↦ by
    simpa only [and_comm] using hd g f
  choose Y hY using fun u ↦ hwa.2 (0, ofSource (A.hom D i.point) (θ u))
  have hYw (u) : ofTarget (W.hom D j.point) (Y u) = 0 := congrArg Prod.fst (hY u)
  have hYa (u) : ofTarget (A.hom D i.point) (Y u) = ofSource (A.hom D i.point) (θ u) :=
    congrArg Prod.snd (hY u)
  obtain ⟨κ, hκ, hκ'⟩ := exists_isBaseChange_derivation hj hwa hθ hYw hYa
  obtain ⟨g, hg, hgD⟩ := exists_frameMatrix (hφ.isLevelFrame.map hc (A.hom D i.point))
    (hψ.map hc (W.hom D j.point))
  let δ : LevelAlgebra k N ℓ × (Fin r → k) →ₗ[k] Derivation k a.point.algebra a.point.algebra :=
    { toFun := fun u ↦ .mk' (θ u).base (θ u).leibniz
      map_add' := fun u v ↦ by rw [map_add]; rfl
      map_smul' := fun s u ↦ Derivation.ext fun b ↦
        (LinearMap.congr_fun (congrArg base (map_smul θ s u)) b).trans
          (algebraMap_smul a.point.algebra s ((θ u).base b)) }
  have hκδ (u b) : κ u (algebraMap _ _ b) = algebraMap _ _ (δ u b) := by
    rw [hκ, hi, hi]
    exact LinearMap.congr_fun (congrArg base (hYa u)) b
  refine ⟨κ, g, δ, hκ', fun u v ↦ ?_, hg, fun u ↦ ?_, fun u l ↦ ?_, fun u v ↦ ?_, hκδ, fun b ↦ ?_,
    fun I hI u f hf ↦ base_mem_of_map_eq h2 A ha hI (θ u) hf⟩
  · have h : Y ⁅u, v⁆ = ⁅Y u, Y v⁆ := by
      refine hwa.1 (Prod.ext ((hYw _).trans ?_) ((hYa _).trans ?_))
      · rw [← map_zero (ofSource (W.hom D j.point)), ← lie_self 0]
        exact ofSource_lie _ ((map_zero _).trans (hYw u).symm) ((map_zero _).trans (hYw v).symm)
      · exact θ.map_lie u v ▸ ofSource_lie _ (hYa u).symm (hYa v).symm
    refine Derivation.ext fun b ↦ ?_
    rw [Derivation.commutator_apply, hκ, hκ, hκ, hκ, hκ, h]
    rfl
  · have h : ((κ u : d.point.algebra →ₗ[w.point.algebra] d.point.algebra).restrictScalars k) =
        (Y u).base := LinearMap.ext (hκ u)
    rw [h]
    refine hgD (Y u) u.1 (fun l ↦ ?_) fun l ↦ ?_
    · exact (ofTarget_eval₀ (Y u) (ψ l)).symm.trans
        (congrFun ((congrArg (onSections ψ) (hYw u)).trans (map_zero _)) l)
    · exact (ofTarget_eval₀ (Y u) (φ l)).symm.trans ((congrArg (eval₀ · (φ l)) (hYa u)).trans
        ((ofSource_eval₀ (θ u) _).trans ((congrArg _ (hθφ u l)).trans (map_changeFrame _ φ u.1 l))))
  · rw [hκδ, hi]
    exact (congrArg _ (hθx u l)).trans (i.point.map.hom.commutes _)
  · refine Derivation.ext fun b ↦ ?_
    rw [Derivation.commutator_apply]
    exact LinearMap.congr_fun (congrArg base (θ.map_lie u v)) b
  · obtain ⟨M, hM, hb, h⟩ := exists_fg_forall_base_mem h2 A W D hd ha hi b
    exact ⟨M, hM, hb, fun u y hy ↦ (hκ u y).symm ▸ h (θ u) (Y u) (hYa u) (hYw u) y hy⟩

end SatakeTheory.MainEquivalence
