import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.MainEquivalence.Chart.RootWeights
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame

/-!
# Derivations of the cocycles of the positive roots

Bases of the first cohomology of the lines of the positive roots give derivations over the overlap
of the bundle glued by a point of the torus. Up to differences of derivations over the charts they
are a basis of the derivations of positive weight.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.weightDerivations_le`: they span.
* `LanglandsStatement.TorusFrame.RootCocycles.linearIndependent_derivations`: they are independent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG
open HopfAlgebra.AffineTorsor (translateLeft unit)
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace LanglandsStatement.TorusFrame.RootCocycles

open SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)

variable [Fintype ι] [DecidableEq ι] {T₀ : TwoChartTorsor H w.curve k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁}
  (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
    T₀.ι₀.mapTrivialisation τ₀) {η : Fin c.number → nilpotentDerivations T₀.P}
  (hη : ∀ j, (η j).1 = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
    (0, Pi.single (c.index j) (-1 ⊗ₜ c.value j))).1)

include hT hη

/-- **The derivations of the cocycles span** those of positive weight, up to differences of
derivations over the charts. -/
theorem weightDerivations_le (hG : IsReductive k H) (hD : D.torus = P.torus) {ν : Λ →+ ℤ}
    (hν : ∀ α ∈ P.positiveRoots, ν α < 0) {e : Module.End k T₀.P}
    (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      ((Int.castAddHom (k ⊗[k] w.curve.A)).comp ν, 0)).1) {m : ℤ} (hm : 0 < m) :
    weightDerivations T₀.P e m ≤ extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ⊔
      Submodule.span k (Set.range fun i ↦ (η i).1) := by
  intro δ hδ
  obtain ⟨⟨c', a⟩, hc⟩ := (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)).surjective ⟨δ, hδ.1⟩
  obtain rfl : (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c', a)).1 = δ :=
    congrArg Subtype.val hc
  obtain ⟨h₀, h⟩ := (cellDerivation_mem_weightDerivations_iff D _ he m c' a).1 hδ
  obtain rfl : c' = 0 := AddMonoidHom.ext fun x ↦
    (smul_eq_zero.1 (DFunLike.congr_fun h₀ x)).resolve_left (by exact_mod_cast hm.ne')
  let M : (ι → k ⊗[k] w.curve.A) →ₗ[k] Module.End k T₀.P := (verticalDerivations T₀.P).subtype ∘ₗ
    (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)).toLinearMap ∘ₗ LinearMap.inr k _ _
  let L (i : ι) : w.curve.A →ₗ[k] Module.End k T₀.P :=
    M ∘ₗ LinearMap.single k _ i ∘ₗ TensorProduct.mk k k w.curve.A 1
  have hL (i : ι) (hi : D.P.root i ∈ P.positiveRoots) (f : w.curve.A) :
      L i f ∈ extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ⊔
        Submodule.span k (Set.range fun i ↦ (η i).1) := by
    have hf : f ∈ (⊤ : Submodule k w.curve.A) := trivial
    rw [← c.span_sup_coboundaries i hi] at hf
    obtain ⟨f₀, h₀, f₁, h₁, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add, add_comm]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · have := (cellDerivation_mem_sup_extensions_iff D hT (Pi.single i f₁)).2 fun j ↦ by
        by_cases hj : j = i
        · subst hj
          rw [Pi.single_eq_same]
          exact h₁
        · simp [hj]
      have hs : (fun j ↦ (1 : k) ⊗ₜ[k] (Pi.single i f₁ : ι → w.curve.A) j) =
          Pi.single i (1 ⊗ₜ f₁) := funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      rw [hs] at this
      exact this
    · clear hf
      induction h₀ using Submodule.span_induction with
      | mem f h =>
        obtain ⟨j, rfl, rfl⟩ := h
        have : L (c.index j) (c.value j) = -(η j).1 := by
          rw [hη, Pi.single_neg, ← neg_zero (G := Λ →+ k ⊗[k] w.curve.A), ← Prod.neg_mk,
            map_neg, Submodule.coe_neg, neg_neg]
          rfl
        exact this ▸ neg_mem (Submodule.subset_span ⟨j, rfl⟩)
      | zero => exact (map_zero (L i)).symm ▸ zero_mem _
      | add f g _ _ hf hg => exact (map_add (L i) f g).symm ▸ add_mem hf hg
      | smul r f _ hf => exact (map_smul (L i) r f).symm ▸ Submodule.smul_mem _ r hf
  choose b hb using fun i ↦ (Algebra.TensorProduct.lid k w.curve.A).symm.surjective (a i)
  have hs : M a = ∑ i, L i (b i) := by
    rw [← Finset.univ_sum_single a, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ M (Pi.single i x)) (hb i).symm
  refine (show M a ∈ _ from hs ▸ sum_mem fun i _ ↦ ?_)
  obtain h₁ | h₁ := smul_eq_zero.1 (h i)
  · refine hL i ((CellDatum.root_mem_positiveRoots_or P hG D hD i).resolve_right fun h₂ ↦ ?_) _
    have h₂ := hν _ h₂
    rw [map_neg] at h₂
    have h₁ : m + ν (D.P.root i) = 0 := by exact_mod_cast h₁
    omega
  · rw [← hb, EmbeddingLike.map_eq_zero_iff] at h₁
    rw [h₁, map_zero]
    exact zero_mem _

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The derivations of the cocycles are independent** up to differences of derivations over the
charts. -/
theorem linearIndependent_derivations :
    LinearIndependent k fun i ↦ (extensions T₀.ι₀ ⊔ extensions T₀.ι₁).mkQ (η i).1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  let g' (l : ι) (i : Fin c.number) : k := if c.index i = l then g i else 0
  have h : ∑ i, g i • (η i).1 = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
      (0, fun l ↦ 1 ⊗ₜ (-∑ i, g' l i • c.value i))).1 := by
    simp only [hη, ← Submodule.coe_smul, ← Submodule.coe_sum, ← map_smul, ← map_sum]
    refine congrArg (fun x ↦ (cellDerivation D _ x).1) (Prod.ext (by simp [Prod.fst_sum])
      (funext fun l ↦ ?_))
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, tmul_neg, tmul_sum, g',
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c.index i = l
    · subst h
      simp
    · simp [h, Ne.symm h]
  have h' : ∑ i, g i • (η i).1 ∈ extensions T₀.ι₀ ⊔ extensions T₀.ι₁ := by
    rw [← Submodule.ker_mkQ (extensions T₀.ι₀ ⊔ extensions T₀.ι₁), LinearMap.mem_ker, map_sum]
    simpa only [map_smul] using hg
  rw [h, cellDerivation_mem_sup_extensions_iff D hT] at h'
  have := c.eq_zero_of_mem_coboundaries (c.index j) (g' (c.index j)) (fun i hi ↦ if_neg hi)
    (neg_mem_iff.1 (h' (c.index j)))
  simpa [g'] using congrFun this j

end LanglandsStatement.TorusFrame.RootCocycles
