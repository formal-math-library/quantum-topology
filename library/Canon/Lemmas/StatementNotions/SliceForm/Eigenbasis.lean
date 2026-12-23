/-
The graded eigenbasis of root vectors that belongs to a principal triple.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.StatementNotions.SliceForm.Basic
import Canon.Lemmas.StatementNotions.Transporter.RootLine

/-!
# The graded eigenbasis of a principal triple

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group.  The
root vectors of the Cartan subalgebra that contains `h`, with the heights as degrees, and a basis of
this subalgebra are a graded eigenbasis for each of its general elements.

## Main results

* `StatementNotions.exists_isGradedEigenbasis`: this basis, in which `e` has degree one and the
  elements killed by `f` have degree at most zero.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An eigenvector only has coordinates at the basis vectors with its eigenvalue. -/
theorem eq_of_repr_ne_zero {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] (b : Basis ι k L)
    {x : L} {c : ι → k} (hc : ∀ i, ⁅x, b i⁆ = c i • b i) {z : L} {r : k} (hz : ⁅x, z⁆ = r • z)
    {i : ι} (hi : b.repr z i ≠ 0) : c i = r := by
  have h : b.coord i ∘ₗ (ad k L x : L →ₗ[k] L) = c i • b.coord i := b.ext fun j ↦ by
    rcases eq_or_ne j i with rfl | hij
    · simp [hc]
    · simp [hc, Finsupp.single_eq_of_ne hij.symm]
  have h1 := LinearMap.congr_fun h z
  rw [LinearMap.comp_apply, ad_apply, hz, map_smul, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul] at h1
  exact (mul_right_cancel₀ hi h1).symm

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H}

/-- **The graded eigenbasis of a principal triple.** -/
theorem exists_isGradedEigenbasis (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) =
      rank k (PointDerivation k H)) :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι k (PointDerivation k H)) (d : ι → ℤ) (w : ι → k)
      (y : PointDerivation k H), IsGradedEigenbasis b d w y ∧ (∀ i, b.repr e i ≠ 0 → d i = 1) ∧
        ∀ x, ⁅f, x⁆ = 0 → ∀ i, 0 < d i → b.repr x i = 0 := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, y₀, rfl, hF⟩ := exists_isPrincipalFrame t he
  have := Fintype.ofFinite ι
  let T := PointDerivation k (AddMonoidAlgebra k X)
  have : FiniteDimensional k T :=
    Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm
  -- the basis
  let Φ : T × (ι → k) →ₗ[k] PointDerivation k H :=
    (PointDerivation.map φ).toLinearMap.coprod (Fintype.linearCombination k F.rootVec)
  have hΦ (x c) : Φ (x, c) = PointDerivation.map φ x + ∑ i, c i • F.rootVec i := rfl
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun p hp ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨l, hl⟩ := exists_torusVector_eq p.1
      rw [← Prod.mk.eta (p := p), ← hl, hΦ, map_torusVector] at hp
      obtain ⟨h1, h2⟩ := F.eq_zero_of_torusLie_add_sum_eq_zero hp
      have h3 : l = 0 :=
        torusLieHom_injective φ F.surjective (h1.trans (map_zero (torusLieHom φ)).symm)
      refine Prod.ext (hl.symm.trans ?_) h2
      rw [h3]
      exact PointDerivation.ext fun a ↦ by simp [torusVector]
    · obtain ⟨l, c, rfl⟩ := F.exists_eq_add_sum z
      exact ⟨(torusVector k X l, c), by rw [hΦ, map_torusVector]⟩
  let B := ((finBasis k T).prod (Pi.basisFun k ι)).map (LinearEquiv.ofBijective Φ hbij)
  have hinl (a) : B (Sum.inl a) = PointDerivation.map φ (finBasis k T a) := by
    simp [B, hΦ]
  have hinr (i) : B (Sum.inr i) = F.rootVec i := by
    classical
    simp [B, hΦ, Pi.single_apply]
  -- degrees and eigenvalues
  obtain ⟨D, hD0, hD⟩ := exists_forall_ne_zero k R
  obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra! h0
    exact hD0 (FunctionRing.ext h0)
  obtain ⟨hx0, hxne⟩ := hD x hx
  let d : Fin (finrank k T) ⊕ ι → ℤ := Sum.elim 0 b.height
  let w : Fin (finrank k T) ⊕ ι → k := Sum.elim 0 fun i ↦ characterDifferential (R.root i) x
  have hdeg (i) : ⁅halfNeutral k (PointDerivation.map φ y₀), B i⁆ = (d i : k) • B i := by
    rw [← mem_weightPiece]
    rcases i with a | i
    · exact hinl a ▸ IsPrincipalFrame.map_mem_weightPiece_zero _
    · exact hinr i ▸ hF.rootVec_mem_weightPiece i
  have hcomm (x x') : ⁅PointDerivation.map φ x, PointDerivation.map φ x'⁆ = 0 := by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    obtain ⟨l', rfl⟩ := exists_torusVector_eq x'
    rw [map_torusVector, map_torusVector, lie_torusLie_torusLie]
  have hd (i) (hi : d i = 0) : ∃ a, B i = PointDerivation.map φ a := by
    rcases i with a | i
    · exact ⟨_, hinl a⟩
    · exact absurd hi (b.height_ne_zero i)
  have heq {z : PointDerivation k H} {n : ℤ}
      (hz : ⁅halfNeutral k (PointDerivation.map φ y₀), z⁆ = (n : k) • z) (i) (hi : B.repr z i ≠ 0) :
      d i = n := by
    exact_mod_cast eq_of_repr_ne_zero B hdeg hz hi
  refine ⟨_, inferInstance, B, d, w, PointDerivation.map φ x, ⟨fun i j l hl ↦ ?_,
    fun i j hi hj ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun i hi ↦ ?_,
    fun z hz i hi ↦ ?_⟩
  · refine heq (z := ⁅B i, B j⁆) ?_ l hl
    rw [leibniz_lie, hdeg, hdeg, smul_lie, lie_smul, Int.cast_add, add_smul]
  · obtain ⟨a, ha⟩ := hd i hi
    obtain ⟨a', ha'⟩ := hd j hj
    rw [ha, ha', hcomm]
  · exact heq (by rw [smul_lie, hcomm, smul_zero, Int.cast_zero, zero_smul]) i hi
  · rcases i with a | i
    · rw [hinl, hcomm]
      exact (zero_smul k _).symm
    · rw [hinr]
      exact F.lie_map_rootVec x i
  · rcases i with a | i <;> rcases j with a' | j
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hij.symm (hx0 j)
    · exact absurd hij (hx0 i)
    · refine Or.inl (congrArg Sum.inr ?_)
      by_contra hne
      exact hxne j i hne hij
  · exact heq ((mem_weightPiece _).1 (e_mem_weightPiece t)) i hi
  · refine weightPart_induction _ (p := fun z ↦ B.repr z i = 0) (fun n hn z hz ↦ ?_) (by simp)
      (fun z z' h h' ↦ by rw [map_add, Finsupp.add_apply, h, h', add_zero])
      (ker_ad_f_le hF.iSup_weightPiece_eq_top t hz)
    by_contra h0
    have h1 := heq ((mem_weightPiece _).1 hz) i h0
    exact absurd (h1 ▸ hi) (not_lt.2 hn)

end StatementNotions
