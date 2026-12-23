/-
Lemmas only: over the field with two elements all coherent systems have one group along one path.
-/
import Canon.Sutured.Floer.Proofs.InvarianceClauses

/-!
# Coherent systems do not matter modulo two

Two coherent systems of orientations of a balanced diagram differ by a sign over each class of
disks, so their counts agree modulo two for every path.  Hence the homology over the field with two
elements is one group for all systems along one generic path, on all admissible diagrams.

## Main results

* `StatementNotions.SuturedFloer.cast_signedCount_eq`: the counts of two systems modulo two.
* `StatementNotions.SuturedFloer.exists_groupModTwo_systems`: the group.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace StatementNotions.SuturedFloer

/-- Signs do not change a sum modulo two. -/
theorem cast_finsum_eq {ι : Type*} {f g : ι → ℤ} (h : ∀ i, ∃ ε : ℤˣ, g i = ε * f i) :
    ((∑ᶠ i, g i : ℤ) : ZMod 2) = ((∑ᶠ i, f i : ℤ) : ZMod 2) := by
  choose ε hε using h
  have hs : Function.support g = Function.support f := by
    ext i
    simp [hε i]
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum_of_support_subset g (s := hf.toFinset) (by rw [hs, hf.coe_toFinset]),
      finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by rw [hf.coe_toFinset]),
      Int.cast_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hε i]
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  · rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **The counts of two systems agree modulo two**, for every path. -/
theorem cast_signedCount_eq (or or' : T.Orientations) (J : T.Path) (x y : D.Generator) :
    ((or'.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) =
      ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2) := by
  classical
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have h := D.not_isCounted_of_size_eq_zero hs x y
    simp [CoherentOrientation.signedCount, h]
  have : NeZero D.size := ⟨hs.ne'⟩
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  obtain ⟨χ, hχ, -, -⟩ := FarFloer.Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ hJ => SurfaceFloerData.isTamedPath hJ)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJi hi or or'
  refine cast_finsum_eq fun φ => ⟨χ φ, ?_⟩
  simp only [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (hχ φ)]
  split_ifs
  · rcases Int.units_eq_one_or (χ φ) with h | h <;> simp [h, finsum_neg_distrib]
  · simp

/-- **One group modulo two for all systems along one path**: all admissible diagrams and data have
one group over the field with two elements, for all systems along each generic path. -/
theorem exists_groupModTwo_systems (hγ : γ.IsBalanced) : ∃ G : ModuleCat.{0} ℤ,
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper),
        T.HoldsForGenericPath fun J => ∀ or : T.Orientations,
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ G) := by
  obtain ⟨G, hG⟩ := FarFloer.Sutured.exists_groupModTwo_forall hγ
  refine ⟨G, fun D _ hD T => ?_⟩
  obtain ⟨or₀⟩ := SurfaceFloerData.nonempty_orientations T
  refine (hG D hD T or₀).mono fun J hJ or => ?_
  rw [FurtherNotions.suturedFloerHomology, show (fun x : D.Generator => ∑ᶠ y : D.Generator,
      Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : ZMod 2)) = _ from
    funext fun x => finsum_congr fun y => congrArg _ (cast_signedCount_eq or₀ or J x y)]
  exact hJ

end StatementNotions.SuturedFloer

end
