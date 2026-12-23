import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorLocal
import Canon.Other.Proofs.Category.GradedProjective.Rank
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Graded dimensions of maps between outer tensor products

Over a field the maps of degree `n` between `X ⊠ Y` and `X' ⊠ Y'` are the sum over `d` of the
tensor products of those of degree `d` and `n - d`, so that graded dimensions multiply.

## Main statements

* `Canon.GradedProjective.homRank_boxObj`: `gdim HOM(X ⊠ Y, X' ⊠ Y')` is the product of
  `gdim HOM(X, X')` and `gdim HOM(Y, Y')`.
-/

noncomputable section

namespace Canon

open CategoryTheory TensorProduct

/-- The union of bases of independent submodules is independent. -/
lemma linearIndependent_sigma_basis {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
    {κ : ι → Type*} (U : ι → Submodule k M) (hU : iSupIndep U)
    (b : ∀ d, Module.Basis (κ d) k (U d)) :
    LinearIndependent k fun x : Σ d, κ d => (b x.1 x.2 : M) := by
  have hspan : ∀ d, Submodule.span k (Set.range fun a => (b d a : M)) ≤ U d := fun d =>
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (b d a).2)
  exact linearIndependent_iUnion_finite
    (fun d => (b d).linearIndependent.map' (U d).subtype (Submodule.ker_subtype _))
    fun d t _ hd => (hU d).mono (hspan d) (iSup₂_le fun e he =>
      le_iSup₂_of_le e (fun h : e = d => hd (h ▸ he)) (hspan e))

/-- Products of independent families in two index sets, along an injection, are independent. -/
lemma linearIndependent_tmul_comp {k M N α β γ : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {u : α → M} {w : β → N} (hu : LinearIndependent k u)
    (hw : LinearIndependent k w) (f : γ → α × β) (hf : Function.Injective f) :
    LinearIndependent k fun x => u (f x).1 ⊗ₜ[k] w (f x).2 :=
  (LinearIndependent.tmul_of_flat_left hu hw).comp f hf

/-- The dimension of the sum of the `S d ⊗ T d`, for independent `S` and independent `T`. -/
lemma finrank_span_tmul {k M N ι : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (S : ι → Submodule k M) (T : ι → Submodule k N) (hS : iSupIndep S)
    (hT : iSupIndep T) [∀ d, FiniteDimensional k (S d)] [∀ d, FiniteDimensional k (T d)]
    (W : Finset ι) :
    Module.finrank k (Submodule.span k {z : M ⊗[k] N | ∃ d ∈ W, ∃ s ∈ S d, ∃ t ∈ T d,
        s ⊗ₜ[k] t = z}) =
      ∑ d ∈ W, Module.finrank k (S d) * Module.finrank k (T d) := by
  classical
  let bS := fun d => Module.finBasis k (S d)
  let bT := fun d => Module.finBasis k (T d)
  let v : (Σ d : W, Fin (Module.finrank k (S d)) × Fin (Module.finrank k (T d))) → M ⊗[k] N :=
    fun x => (bS x.1 x.2.1 : M) ⊗ₜ (bT x.1 x.2.2 : N)
  have hv : LinearIndependent k v := by
    refine linearIndependent_tmul_comp (linearIndependent_sigma_basis S hS bS)
      (linearIndependent_sigma_basis T hT bT)
      (fun x : (Σ d : W, Fin (Module.finrank k (S d)) × Fin (Module.finrank k (T d))) =>
        (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)) ?_
    rintro ⟨⟨d, hd⟩, a, b⟩ ⟨⟨d', hd'⟩, a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 h2
    obtain rfl : a = a' := eq_of_heq h1
    obtain rfl : b = b' := eq_of_heq h2
    rfl
  have hrange : Submodule.span k {z : M ⊗[k] N | ∃ d ∈ W, ∃ s ∈ S d, ∃ t ∈ T d, s ⊗ₜ[k] t = z} =
      Submodule.span k (Set.range v) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨d, hd, s, hs, t, ht, rfl⟩
      rw [show s = ((⟨s, hs⟩ : S d) : M) from rfl, show t = ((⟨t, ht⟩ : T d) : N) from rfl,
        ← (bS d).sum_repr ⟨s, hs⟩, ← (bT d).sum_repr ⟨t, ht⟩, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum]
      simp only [Submodule.coe_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      refine sum_mem fun a _ => Submodule.smul_mem _ _ (sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨Sigma.mk (⟨d, hd⟩ : W) (b, a), rfl⟩
    · rintro _ ⟨⟨⟨d, hd⟩, a, b⟩, rfl⟩
      exact ⟨d, hd, _, (bS d a).2, _, (bT d b).2, rfl⟩
  rw [hrange, finrank_span_eq_card hv, Fintype.card_sigma, ← Finset.sum_coe_sort W]
  simp

namespace GradedProjective

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid 𝒜]
  [SetLike.GradedMonoid ℬ]

/-- The maps of degree `d` are the homogeneous maps out of the shift by `d`. -/
def homPieceEquiv (X X' : GradedProjective 𝒜) (d : ℤ) :
    ((shift d).obj X ⟶ X') ≃ₗ[k] homPiece X X' d where
  toFun f := ⟨matrix (X := (shift d).obj X) (Y := X') f,
    fun i j => by
      show matrix (X := (shift d).obj X) (Y := X') f i j ∈ 𝒜 (X.deg i - X'.deg j + d)
      rw [show X.deg i - X'.deg j + d = X.deg i + d - X'.deg j by ring]
      exact matrix_mem (X := (shift d).obj X) (Y := X') f i j,
    idem_mul_matrix (X := (shift d).obj X) (Y := X') f,
    matrix_mul_idem (X := (shift d).obj X) (Y := X') f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M := homMk (X := (shift d).obj X) (Y := X') M.1
    (fun i j => by
      show M.1 i j ∈ 𝒜 (X.deg i + d - X'.deg j)
      rw [show X.deg i + d - X'.deg j = X.deg i - X'.deg j + d by ring]
      exact M.2.1 i j) M.2.2.1 M.2.2.2
  left_inv _ := hom_ext rfl
  right_inv _ := rfl

omit [SetLike.GradedMonoid 𝒜] in
lemma iSupIndep_homPiece (hind : iSupIndep 𝒜) (X X' : GradedProjective 𝒜) :
    iSupIndep (homPiece X X') := by
  intro d
  rw [Submodule.disjoint_def]
  intro M hM hM'
  refine Matrix.ext fun i j => Submodule.disjoint_def.1 (hind (X.deg i - X'.deg j + d)) _
    (hM.1 i j) ?_
  have hle : (⨆ (e) (_ : e ≠ d), homPiece X X' e) ≤
      (⨆ (m) (_ : m ≠ X.deg i - X'.deg j + d), 𝒜 m).comap (Matrix.entryLinearMap k A i j) :=
    iSup₂_le fun e he N hN => Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem (fun h => he (add_left_cancel h)) (hN.1 i j))
  exact hle hM'

/-- Graded dimensions of maps multiply under outer tensor products. -/
theorem homRank_boxObj (hindA : iSupIndep 𝒜) (hindB : iSupIndep ℬ) (hfA : ∀ n, (𝒜 n).FG)
    (hbA : ∃ b, ∀ n < b, 𝒜 n = ⊥) (hfB : ∀ n, (ℬ n).FG) (hbB : ∃ b, ∀ n < b, ℬ n = ⊥)
    (hbAB : ∃ b, ∀ n < b, tensorPiece 𝒜 ℬ n = ⊥)
    (X X' : GradedProjective 𝒜) (Y Y' : GradedProjective ℬ) :
    homRank hbAB (boxObj X Y) (boxObj X' Y') = homRank hbA X X' * homRank hbB Y Y' := by
  classical
  ext n
  rw [HahnSeries.coeff_mul, coeff_homRank]
  obtain ⟨a, ha⟩ := bddBelow_support_finrank hbA X X'
  obtain ⟨b, hb⟩ := bddBelow_support_finrank hbB Y Y'
  set W := Finset.Icc a (n - b)
  have (d : ℤ) : FiniteDimensional k (homPiece X X' d) :=
    have := finiteDimensional_hom hfA ((shift d).obj X) X'
    (homPieceEquiv X X' d).finiteDimensional
  have (d : ℤ) : FiniteDimensional k (homPiece Y Y' d) :=
    have := finiteDimensional_hom hfB ((shift d).obj Y) Y'
    (homPieceEquiv Y Y' d).finiteDimensional
  set φ := NonUnitalAlgHom.id k (A ⊗[k] B)
  let κ : Matrix X.index X'.index A ⊗[k] Matrix Y.index Y'.index B →ₗ[k]
      Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B) :=
    TensorProduct.lift (pairMatrix φ)
  have hκ : κ = (kroneckerTMulLinearEquiv X.index X'.index Y.index Y'.index k k A B).toLinearMap :=
    TensorProduct.ext' fun M N => Matrix.ext fun i j => by simp [κ, φ]
  set U := Submodule.span k {z : Matrix X.index X'.index A ⊗[k] Matrix Y.index Y'.index B |
    ∃ d ∈ W, ∃ M ∈ homPiece X X' d, ∃ N ∈ homPiece Y Y' (n - d), M ⊗ₜ[k] N = z}
  let g : ((shift n).obj (boxObj X Y) ⟶ boxObj X' Y') →ₗ[k]
      Matrix (X.index × Y.index) (X'.index × Y'.index) (A ⊗[k] B) :=
    { toFun := fun f => matrix (X := (shift n).obj (boxObj X Y)) (Y := boxObj X' Y') f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : LinearMap.range g = U.map κ := by
    rw [Submodule.map_span]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨f, rfl⟩
      refine (Submodule.span_le.2 ?_ : Submodule.span k _ ≤ Submodule.span k _)
        (mem_span_pairMatrix (homPieceEquiv (boxObj X Y) (boxObj X' Y') n f).2)
      rintro _ ⟨d, M, hM, N, hN, rfl⟩
      by_cases hd : d ∈ W
      · exact Submodule.subset_span ⟨_, ⟨d, hd, M, hM, N, hN, rfl⟩, rfl⟩
      · suffices pairMatrix φ M N = 0 by rw [this]; exact Submodule.zero_mem _
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
        rcases hd with hd | hd
        · have : Subsingleton ((shift d).obj X ⟶ X') :=
            have := finiteDimensional_hom hfA ((shift d).obj X) X'
            Module.finrank_zero_iff.1 (ha d hd)
          have h0 : (⟨M, hM⟩ : homPiece X X' d) = 0 :=
            (homPieceEquiv X X' d).symm.injective (Subsingleton.elim _ _)
          rw [show M = 0 from congrArg Subtype.val h0, map_zero, LinearMap.zero_apply]
        · have : Subsingleton ((shift (n - d)).obj Y ⟶ Y') :=
            have := finiteDimensional_hom hfB ((shift (n - d)).obj Y) Y'
            Module.finrank_zero_iff.1 (hb (n - d) (by omega))
          have h0 : (⟨N, hN⟩ : homPiece Y Y' (n - d)) = 0 :=
            (homPieceEquiv Y Y' (n - d)).symm.injective (Subsingleton.elim _ _)
          rw [show N = 0 from congrArg Subtype.val h0, map_zero]
    · rintro _ ⟨_, ⟨d, -, M, hM, N, hN, rfl⟩, rfl⟩
      refine ⟨homMk (X := (shift n).obj (boxObj X Y)) (Y := boxObj X' Y') (pairMatrix φ M N)
        (fun i j => ?_) ((pairMatrix_mul _ X.idem M Y.idem N).trans (by rw [hM.2.1, hN.2.1]))
        ((pairMatrix_mul _ M X'.idem N Y'.idem).trans (by rw [hM.2.2, hN.2.2])), rfl⟩
      show M i.1 j.1 ⊗ₜ[k] N i.2 j.2 ∈
        tensorPiece 𝒜 ℬ (X.deg i.1 + Y.deg i.2 + n - (X'.deg j.1 + Y'.deg j.2))
      convert tmul_mem_tensorPiece (hM.1 i.1 j.1) (hN.1 i.2 j.2) using 2
      ring
  have key : Module.finrank k ((shift n).obj (boxObj X Y) ⟶ boxObj X' Y') =
      ∑ d ∈ W, Module.finrank k ((shift d).obj X ⟶ X') *
        Module.finrank k ((shift (n - d)).obj Y ⟶ Y') := by
    rw [← LinearMap.finrank_range_of_inj (f := g) fun f f' h => hom_ext h, hg, hκ,
      LinearEquiv.finrank_map_eq, finrank_span_tmul (homPiece X X')
      (fun d => homPiece Y Y' (n - d)) (iSupIndep_homPiece hindA X X')
      ((iSupIndep_homPiece hindB Y Y').comp sub_right_injective) W]
    exact Finset.sum_congr rfl fun d _ => by
      rw [(homPieceEquiv X X' d).finrank_eq, (homPieceEquiv Y Y' (n - d)).finrank_eq]
  rw [key, Nat.cast_sum]
  simp only [Nat.cast_mul]
  set anti := Finset.antidiagonal (homRank hbA X X').isPWO_support
    (homRank hbB Y Y').isPWO_support n
  have hinj : Set.InjOn Prod.fst (anti : Set (ℤ × ℤ)) := fun p hp q hq h => by
    simp only [anti, Finset.mem_coe, Finset.mem_antidiagonal] at hp hq
    exact Prod.ext h (by omega)
  symm
  calc ∑ p ∈ anti, (homRank hbA X X').coeff p.1 * (homRank hbB Y Y').coeff p.2
      = ∑ d ∈ anti.image Prod.fst, (homRank hbA X X').coeff d *
          (homRank hbB Y Y').coeff (n - d) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [anti, Finset.mem_antidiagonal] at hp
        rw [show n - p.1 = p.2 by omega]
    _ = _ := by
        refine Finset.sum_subset (fun d hd => ?_) fun d hd hd' => ?_
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          simp only [anti, Finset.mem_antidiagonal, HahnSeries.mem_support, coeff_homRank] at hp
          rw [Finset.mem_Icc]
          refine ⟨not_lt.1 fun h => hp.1 ?_, not_lt.1 fun h => hp.2.1 ?_⟩
          · rw [ha _ h, Nat.cast_zero]
          · rw [hb _ (by omega), Nat.cast_zero]
        · by_contra hne
          exact hd' (Finset.mem_image.2 ⟨(d, n - d), by
            simpa [anti, Finset.mem_antidiagonal] using mul_ne_zero_iff.1 hne, rfl⟩)

end GradedProjective

end Canon

end
