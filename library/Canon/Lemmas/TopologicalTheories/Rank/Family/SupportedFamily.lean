/-
The supported families of the pieces in a closed model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Obstruction
import Canon.Lemmas.TopologicalTheories.Rank.Family.Base
import Canon.Lemmas.TopologicalTheories.Rank.Family.Dependence
import Canon.Lemmas.TopologicalTheories.Rank.Family.Hyperbolic
import Canon.Lemmas.TopologicalTheories.Rho.Solution.SurfaceCocycle
import Canon.Lemmas.TopManifold.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The supported families of the pieces in a closed model

Over a quotient of the fundamental group by a rational derived term of index at most `n` the system
is trivial on the bases and on the covering of the solution that carries the Lagrangian and its
duals.  The cocycles of these dual classes and the classes of the bases then have an
invertible intersection matrix and are as many as the rank of the second homology, and each is
supported inside or outside a piece that holds or misses every base.

## Main results

* `FarTopology.Rank.hasFamilies_of_bases`.
-/

open Supplements
open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing Set Metric SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo
open Finsupp (linearCombination)
open scoped Matrix

noncomputable section

namespace FarTopology.Rank

/-- The two classes of every base, over a system that is trivial on their loops. -/
theorem exists_bases_classes {Y : Type} [TopologicalSpace Y] [T2Space Y] {Γ : Type} [Group Γ]
    {a : singularCochain Y Γ 1} (ha : IsGroupCocycle a) {z : singularChain Y 4}
    (hz : singularChainBoundary Y 4 z = 0) {N : ℕ} {w : Fin N → ℕ} {s : Fin N → ℤ}
    {M₀ P₀ : Fin N → Type} [∀ x, TopologicalSpace (M₀ x)] [∀ x, TopologicalSpace (P₀ x)]
    {i₀ : ∀ x, C(M₀ x, P₀ x)} {z₀ : ∀ x, singularChain (P₀ x) 4} {e₀ : ∀ x, C(P₀ x, Y)}
    (hbase : ∀ x, IsBase (w x) (i₀ x) (z₀ x) ∧ IsPiece (e₀ x) ∧ Agrees (e₀ x) (s x) (z₀ x) z)
    (hkill : ∀ x p g, Linking.cocycleHom ha (e₀ x p) (FundamentalGroup.map (e₀ x) p g) = 1)
    (hdisj : ∀ x x', x ≠ x' →
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (e₀ x' '' (boundary 4 (P₀ x'))ᶜ)) :
    ∃ (ψ : Fin 2 × Fin N → singularCochain Y (MonoidAlgebra ℂ Γ) 2) (K : Fin N → Set Y),
      (∀ x, IsCompact (K x) ∧ K x ⊆ e₀ x '' (boundary 4 (P₀ x))ᶜ) ∧
      (∀ q, ψ q ∈ equivariantCocycles a (K q.2)ᶜ) ∧
      Matrix.of (fun q q' => equivariantPairing a z (ψ q) (ψ q')) =
        Matrix.blockDiagonal fun x =>
          s x • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ)) := by
  choose g ψ K hK hKe hψ hG hg using fun x => exists_base_classes ha (hbase x).1 (hbase x).2.1
    (hbase x).2.2 fun p g h => by rw [hkill x p g, hkill x p h]
  have hg1 : ∀ x, g x = 1 := fun x => by
    obtain ⟨-, -, -, μ, -, -, hμ, -⟩ := (hbase x).1
    refine (hg x μ hμ).2 ?_
    rw [← InfectionModule.map_loopClass, FundamentalGroup.map_comp_apply]
    exact hkill x _ _
  refine ⟨fun q => ψ q.2 q.1, K, fun x => ⟨hK x, hKe x⟩, fun q => hψ q.2 q.1, ?_⟩
  refine Matrix.ext fun q q' => ?_
  rcases eq_or_ne q.2 q'.2 with h | h
  · obtain ⟨k, x⟩ := q
    obtain ⟨l, x'⟩ := q'
    obtain rfl : x = x' := h
    rw [Matrix.blockDiagonal_apply_eq, ← baseForm_one (Γ := Γ) (w x)]
    show equivariantPairing a z (ψ x k) (ψ x l) = _
    rw [← hg1 x]
    exact congrFun (congrFun (hG x) k) l
  · rw [Matrix.blockDiagonal_apply, if_neg h, Matrix.of_apply, equivariantPairing_eq_cupValue]
    exact Rho.cupValue_eq_zero_of_disjoint ha (hK _).isClosed (hK _).isClosed
      ((hdisj _ _ h).mono (hKe _) (hKe _)) (hψ _ _).2 (hψ _ _).2 (hψ _ _).1 (hψ _ _).1
      (by rw [hz]; exact zero_mem _)

/-- The hyperbolic blocks with signs are their own inverse. -/
theorem blockDiagonal_mul_self {R : Type*} [Ring R] {N : ℕ} {s : Fin N → ℤ}
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    (Matrix.blockDiagonal fun x => s x • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R)) *
      (Matrix.blockDiagonal fun x => s x • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  refine congrArg Matrix.blockDiagonal (funext fun x => ?_)
  rcases hs x with h | h <;> rw [h] <;> simp <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- **The supported family** of a system that is trivial `n` terms deep. -/
theorem hasSupportedFamily_of_bases {n m : ℕ} {Y M V W : Type} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace W] {iV : C(M, V)} {iW : C(M, W)}
    {zV : singularChain V 4} {zW : singularChain W 4} (S : ClosedModel iV iW zV zW Y)
    [CompactSpace V] [PathConnectedSpace V] (hV : IsTopologicalManifold 4 V)
    (hL : HasDualClasses m n V) (hzV : IsRelativeFundamentalCycle zV)
    {N : ℕ} {w : Fin N → ℕ} {s : Fin N → ℤ}
    {M₀ P₀ : Fin N → Type} [∀ x, TopologicalSpace (M₀ x)] [∀ x, TopologicalSpace (P₀ x)]
    {i₀ : ∀ x, C(M₀ x, P₀ x)} {z₀ : ∀ x, singularChain (P₀ x) 4} {e₀ : ∀ x, C(P₀ x, Y)}
    (hbase : ∀ x, IsBase (w x) (i₀ x) (z₀ x) ∧ IsPiece (e₀ x) ∧ Agrees (e₀ x) (s x) (z₀ x) S.z)
    (hinW : ∀ x, e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ S.eW '' (boundary 4 W)ᶜ)
    (hdeep : ∀ x p g, FundamentalGroup.map (e₀ x) p g ∈
      rationalDerivedSeries (FundamentalGroup Y (e₀ x p)) n)
    (hs : ∀ x, s x = 1 ∨ s x = -1)
    (hdisj : ∀ x x', x ≠ x' →
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (e₀ x' '' (boundary 4 (P₀ x'))ᶜ))
    (hrankW : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N)
    {Γ : Type} [Group Γ] (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    {a : singularCochain Y Γ 1} (ha : IsGroupCocycle a)
    (hdie : ∀ (q : Y) (g : FundamentalGroup Y q),
      g ∈ rationalDerivedSeries (FundamentalGroup Y q) n → Linking.cocycleHom ha q g = 1)
    {P : Type} [TopologicalSpace P] {e : C(P, Y)} (hrange : Set.range e ⊆ Set.range S.eW)
    (hside : ∀ x, e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ e '' (boundary 4 P)ᶜ ∨
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (Set.range e)) :
    HasSupportedFamily e S.z a := by
  classical
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hY : IsTopologicalManifold 4 Y :=
    isTopologicalManifold_of_forall_exists_euclidean_chart S.exists_chart
  have hzS : ∀ T : Set Y, singularChainBoundary Y 4 S.z ∈ singularChainsIn Y T 3 := fun T => by
    rw [S.isLocallyGenerating.1]
    exact zero_mem _
  -- the classes of the solution and of the bases
  obtain ⟨ι, _, _, x, B, hk, hx, hB, hB'⟩ := exists_invertible_family hV hzV hL
    (Rho.isGroupCocycle_pullCochain ha S.eV) fun v γ hγ => by
      have h := hdie (S.eV v) _ (derivedSeries_le_rationalDerivedSeries' n
        (map_derivedSeries_le_derivedSeries (FundamentalGroup.map S.eV v) n ⟨_, hγ, rfl⟩))
      rw [← loopValue_pullCochain ha S.eV] at h
      exact inv_eq_one.1 h
  obtain ⟨ψV, KV, hKV, hKVV, hψV, hψVG⟩ := exists_piece_extension hV S.isPiece_eV S.agrees_eV
    hzV.1 ha x hx
  obtain ⟨ψ, K, hK, hψ, hG⟩ := exists_bases_classes ha S.isLocallyGenerating.1 hbase
    (fun x p g => hdie _ _ (hdeep x p g)) hdisj
  have hVW : Disjoint (S.eV '' (boundary 4 V)ᶜ) (range S.eW) := S.disjoint_eW.symm
  set D : Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) (MonoidAlgebra ℂ Γ) :=
    Matrix.blockDiagonal fun x => s x • (!![0, 1; 1, 0] :
      Matrix (Fin 2) (Fin 2) (MonoidAlgebra ℂ Γ))
  have hD : D * D = 1 := blockDiagonal_mul_self hs
  set A : Matrix ι ι (MonoidAlgebra ℂ Γ) := Matrix.of fun i j =>
    equivariantPairing (pullCochain S.eV a) zV (x i) (x j)
  have hsAB : ∀ A' B' : Matrix ι ι (MonoidAlgebra ℂ Γ), A' * B' = 1 →
      (S.sV • A') * (S.sV • B') = 1 := fun A' B' h => by
    rcases S.sV_unit with hs | hs <;> rw [hs] <;> simp [h]
  let σ : Fin (Fintype.card (ι ⊕ Fin 2 × Fin N)) ≃ ι ⊕ Fin 2 × Fin N := (Fintype.equivFin _).symm
  let C : ι ⊕ Fin 2 × Fin N → singularCochain Y (MonoidAlgebra ℂ Γ) 2 := Sum.elim ψV ψ
  let L : ι ⊕ Fin 2 × Fin N → Set Y := Sum.elim (fun _ => KV) fun q => K q.2
  have hCL : ∀ q, IsCompact (L q) ∧ C q ∈ equivariantCocycles a (L q)ᶜ := by
    rintro (i | q)
    exacts [⟨hKV, hψV i⟩, ⟨(hK q.2).1, hψ q⟩]
  have hoffd : ∀ i q, equivariantPairing a S.z (ψV i) (ψ q) = 0 ∧
      equivariantPairing a S.z (ψ q) (ψV i) = 0 := fun i q => by
    have hd' : Disjoint KV (K q.2) := (hVW.mono_left hKVV).mono_right
      ((hK q.2).2.trans ((hinW q.2).trans (image_subset_range _ _)))
    exact ⟨Rho.cupValue_eq_zero_of_disjoint ha hKV.isClosed (hK q.2).1.isClosed hd' (hψV i).2
        (hψ q).2 (hψV i).1 (hψ q).1 (hzS _),
      Rho.cupValue_eq_zero_of_disjoint ha (hK q.2).1.isClosed hKV.isClosed hd'.symm (hψ q).2
        (hψV i).2 (hψ q).1 (hψV i).1 (hzS _)⟩
  have hgram : Matrix.of (fun p q => equivariantPairing a S.z (C p) (C q)) =
      Matrix.fromBlocks (S.sV • A) 0 0 D := by
    refine Matrix.ext fun p q => ?_
    rcases p with i | q₁ <;> rcases q with j | q₂
    exacts [hψVG i j, (hoffd i q₂).1, (hoffd j q₁).2, congrFun (congrFun hG q₁) q₂]
  have hσgram : Matrix.of (fun i j => equivariantPairing a S.z (C (σ i)) (C (σ j))) =
      (Matrix.fromBlocks (S.sV • A) 0 0 D).submatrix σ σ := by
    rw [← hgram]
    rfl
  refine ⟨_, C ∘ σ, L ∘ σ, (Matrix.fromBlocks (S.sV • B) 0 0 D).submatrix σ σ,
    fun i => ⟨(hCL _).1, (hCL _).2, ?_⟩, ?_, ?_, fun φ hφ => ?_⟩
  · show Disjoint (L (σ i)) _ ∨ L (σ i) ⊆ _
    rcases σ i with j | q
    · exact Or.inl ((hVW.mono_left hKVV).mono_right hrange)
    · exact (hside q.2).symm.imp (fun h => h.mono_left (hK q.2).2) fun h => (hK q.2).2.trans h
  · show Matrix.of (fun i j => equivariantPairing a S.z (C (σ i)) (C (σ j))) * _ = 1
    rw [hσgram, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [hsAB A B hB, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · show _ * Matrix.of (fun i j => equivariantPairing a S.z (C (σ i)) (C (σ j))) = 1
    rw [hσgram, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [hsAB B A hB', hD, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · refine exists_relation_of_rank_lt hY hΓ ha (S.rank_homology.trans (Nat.cast_le.2 ?_)) φ hφ
    rw [hrankW, hk]
    simp

/-- **The supported families.** -/
theorem hasFamilies_of_bases {n : ℕ} {Y M V W : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [PathConnectedSpace Y] [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace W] {iV : C(M, V)} {iW : C(M, W)}
    {zV : singularChain V 4} {zW : singularChain W 4} (S : ClosedModel iV iW zV zW Y)
    [CompactSpace V] [PathConnectedSpace V] (hV : IsTopologicalManifold 4 V) {m : ℕ}
    (hL : HasDualClasses m n V) (hzV : IsRelativeFundamentalCycle zV)
    {N : ℕ} {w : Fin N → ℕ} {s : Fin N → ℤ}
    {M₀ P₀ : Fin N → Type} [∀ x, TopologicalSpace (M₀ x)] [∀ x, TopologicalSpace (P₀ x)]
    {i₀ : ∀ x, C(M₀ x, P₀ x)} {z₀ : ∀ x, singularChain (P₀ x) 4} {e₀ : ∀ x, C(P₀ x, Y)}
    (hbase : ∀ x, IsBase (w x) (i₀ x) (z₀ x) ∧ IsPiece (e₀ x) ∧ Agrees (e₀ x) (s x) (z₀ x) S.z)
    (hinW : ∀ x, e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ S.eW '' (boundary 4 W)ᶜ)
    (hdeep : ∀ x p g, FundamentalGroup.map (e₀ x) p g ∈
      rationalDerivedSeries (FundamentalGroup Y (e₀ x p)) n)
    (hs : ∀ x, s x = 1 ∨ s x = -1)
    (hdisj : ∀ x x', x ≠ x' →
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (e₀ x' '' (boundary 4 (P₀ x'))ᶜ))
    (hrankW : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N)
    {P : Type} [TopologicalSpace P] {e : C(P, Y)} (hrange : Set.range e ⊆ Set.range S.eW)
    (hside : ∀ x, e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ e '' (boundary 4 P)ᶜ ∨
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (Set.range e)) :
    HasFamilies S.z n e := by
  intro t ht y a ha hφ
  refine hasSupportedFamily_of_bases S hV hL hzV hbase hinW hdeep hs hdisj hrankW
    (isPolyTorsionFreeAbelian_quotient_rationalDerivedSeries (t + 1)) ha (fun q g hg => ?_)
    hrange hside
  exact rationalDerivedSeries_le_ker_loopValue ha (QuotientGroup.ker_mk' _).ge hφ q
    (antitone_rationalDerivedSeries (show t + 1 ≤ n from ht) hg)

end FarTopology.Rank

end
