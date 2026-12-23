/-
Survival of an infection curve below a separating boundary.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Survival.LoopBoundary
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.Splitting

/-!
# Survival of a curve in the rational derived series

Let a closed space be cut by a collared hypersurface into `A` and `B`, let the class `ε` of degree
two on the cut be dual to a loop `γ` and generate modulo coboundaries, let only multiples of `p` of
it extend over `A` and none of the form `ε (1 + p y)` over `B`.  If duality holds on the closed
space, no multiple of the loop bounds: otherwise the coboundary of `ε` would be exact and `ε` would
split.  So for the system of the quotient by a term of the rational derived series the loop is not
in the next term.

## Main results

* `FarTopology.Rank.smul_loopValue_notMem`: no multiple of the loop bounds.
* `FarTopology.Rank.notMem_rationalDerivedSeries_of_separated`: the loop survives.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- The functional of a boundary multiplied on the right is that of a boundary. -/
theorem mul_right_mem_boundaryFunctionals {n : ℕ}
    {F : singularCochain X (MonoidAlgebra ℂ Γ) n → MonoidAlgebra ℂ Γ}
    (hF : F ∈ boundaryFunctionals a n) (r : MonoidAlgebra ℂ Γ) :
    (fun φ => F φ * r) ∈ boundaryFunctionals a n := by
  obtain ⟨c, hc⟩ := mem_boundaryFunctionals.1 hF
  refine mem_boundaryFunctionals.2
    ⟨Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulRight r) c, fun φ => ?_⟩
  rw [hc φ]
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, Pi.add_apply, add_mul, h, h']
  | single σ b =>
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, chainValue_single,
      chainValue_single, AddMonoidHom.mulRight_apply, mul_assoc]

/-- The values of products with a fixed second cochain on a chain are those of a chain. -/
theorem exists_chainValue_eq_cupValue {p q n : ℕ} (z : singularChain X n)
    (ε : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    ∃ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ MonoidAlgebra ℂ Γ,
      ∀ ψ, cupValue a p q n z ψ ε = chainValue p c ψ := by
  let d : ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) →
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ MonoidAlgebra ℂ Γ) := fun σ =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op σ)
      (edgeFromZero a ((backFace q n).toOrderHom 0) σ *
        ε ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op σ))
  refine ⟨Finsupp.linearCombination ℤ d z, fun φ => ?_⟩
  induction z using Finsupp.induction_linear with
  | zero => simp [cupValue_apply]
  | add c c' h h' =>
    rw [map_add, map_add, Pi.add_apply, ← h, ← h']
    simp only [cupValue_apply, map_add]
  | single σ b =>
    rw [cupValue_apply, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_zsmul, Pi.smul_apply, chainValue_single]
    rfl

/-- The twisted product with a fixed second cochain, of coboundaries, is a boundary functional. -/
theorem cupValue_coboundary_mem_boundaryFunctionals {p q n : ℕ} (c : singularChain X n)
    (ε : singularCochain X (MonoidAlgebra ℂ Γ) q) :
    (fun φ => cupValue a (p + 1) q n c (equivariantCoboundary a φ) ε) ∈
      boundaryFunctionals a p :=
  let ⟨w, hw⟩ := exists_chainValue_eq_cupValue (a := a) (p := p + 1) c ε
  mem_boundaryFunctionals.2 ⟨w, fun _ => hw _⟩

variable {A B : Set X} {zA zB : singularChain X 4}
  {ε : singularCochain X (MonoidAlgebra ℂ Γ) 2} {p : MonoidAlgebra ℂ Γ} {x : X} {γ : Path x x}

/-- **No multiple of the curve bounds.** -/
theorem smul_loopValue_notMem (c : Collapse A B) (ha : IsGroupCocycle a)
    (hzA : zA ∈ singularChainsIn X A 4) (hzB : zB ∈ singularChainsIn X B 4)
    (hε : equivariantCoboundary a ε ∈ vanishingCochains (A ∩ B) 3)
    {g₀ : MonoidAlgebra ℂ Γ}
    (hdual : (fun ψ => cupValue a 1 2 3 (singularChainBoundary X 4 zA) ψ ε) -
      (fun ψ => loopValue γ ψ * g₀) ∈ boundaryFunctionals a 1)
    (hclosed : ∀ θ : singularCochain X (MonoidAlgebra ℂ Γ) 3, equivariantCoboundary a θ = 0 →
      (fun ψ => cupValue a 1 3 4 (zA + zB) ψ θ) ∈ boundaryFunctionals a 1 →
        ∃ F, equivariantCoboundary a F = θ)
    (hgen : ∀ v : singularCochain X (MonoidAlgebra ℂ Γ) 2,
      equivariantCoboundary a v ∈ vanishingCochains (A ∩ B) 3 →
        ∃ (r : MonoidAlgebra ℂ Γ) (b : singularCochain X (MonoidAlgebra ℂ Γ) 1),
          v - op r • ε - equivariantCoboundary a b ∈ vanishingCochains (A ∩ B) 2)
    (hA : ∀ (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (r : MonoidAlgebra ℂ Γ),
      equivariantCoboundary a u ∈ vanishingCochains A 3 →
        u - op r • ε ∈ vanishingCochains (A ∩ B) 2 → ∃ y, r = p * y)
    (hB : ∀ (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (y : MonoidAlgebra ℂ Γ),
      equivariantCoboundary a u ∈ vanishingCochains B 3 →
        u - op (1 + p * y) • ε ∉ vanishingCochains (A ∩ B) 2)
    {k : ℕ} (hk : 0 < k) : k • loopValue (Γ := Γ) γ ∉ boundaryFunctionals a 1 := by
  intro hγ
  obtain ⟨θ, hθ, hθA, hθB⟩ := c.exists_coboundary_extension ha ε hε
  have hval : ∀ ψ, cupValue a 1 3 4 (zA + zB) ψ θ =
      cupValue a 2 2 4 zA (equivariantCoboundary a ψ) ε -
        cupValue a 1 2 3 (singularChainBoundary X 4 zA) ψ ε := fun ψ => by
    have hadd : cupValue a 1 3 4 (zA + zB) ψ θ =
        cupValue a 1 3 4 zA ψ θ + cupValue a 1 3 4 zB ψ θ := by simp only [cupValue_apply, map_add]
    rw [hadd, cupValue_eq_zero_of_right hzB ψ hθB, add_zero, cupValue_congr_right hzA ψ hθA,
      cupValue_singularChainBoundary ha 1 2 zA ψ ε, pow_one, neg_one_smul]
    abel
  let T : singularCochain X (MonoidAlgebra ℂ Γ) 1 → MonoidAlgebra ℂ Γ :=
    fun ψ => cupValue a 1 3 4 (zA + zB) ψ θ
  have hT : T + (fun ψ => loopValue γ ψ * g₀) ∈ boundaryFunctionals a 1 := by
    have h := sub_mem (cupValue_coboundary_mem_boundaryFunctionals (a := a) (p := 1) zA ε) hdual
    convert h using 1
    funext ψ
    simp only [T, Pi.add_apply, Pi.sub_apply, hval]
    abel
  have hT' : T ∈ boundaryFunctionals a 1 := by
    have hγ' := mul_right_mem_boundaryFunctionals hγ g₀
    simp only [Pi.smul_apply, smul_mul_assoc] at hγ'
    have h := sub_mem (AddSubgroup.nsmul_mem _ hT k) hγ'
    have hh := mul_right_mem_boundaryFunctionals h (MonoidAlgebra.single 1 ((k : ℂ)⁻¹))
    convert hh using 1
    funext ψ
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ← smul_sub, add_sub_cancel_right]
    rw [smul_mul_assoc, ← mul_smul_comm, MonoidAlgebra.smul_single, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), ← MonoidAlgebra.one_def, mul_one]
  obtain ⟨F, hF⟩ := hclosed θ hθ hT'
  obtain ⟨u, u', huu, hu, hu'⟩ := Collapse.exists_split hθA hθB hF
  have hu2 : equivariantCoboundary a u ∈ vanishingCochains (A ∩ B) 3 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ =>
      mem_relativeCochains_iff_forall.1 hu σ fun s => (hσ s).1
  obtain ⟨r, b, hr⟩ := hgen u hu2
  obtain ⟨y, rfl⟩ := hA (u - equivariantCoboundary a b) r
    (by
      rw [← twistedCoboundary_apply, map_sub, twistedCoboundary_apply, twistedCoboundary_apply,
        twistedCoboundary_twistedCoboundary ha, sub_zero]
      exact hu)
    (by rwa [sub_right_comm] at hr)
  refine hB (u' + equivariantCoboundary a b) (-y)
    (by
      rw [← twistedCoboundary_apply, map_add, twistedCoboundary_apply, twistedCoboundary_apply,
        twistedCoboundary_twistedCoboundary ha, add_zero]
      exact hu') ?_
  have h : u' + equivariantCoboundary a b - op (1 + p * -y) • ε =
      -(u - op (p * y) • ε - equivariantCoboundary a b) := by
    rw [← huu, mul_neg, MulOpposite.op_add, MulOpposite.op_neg, add_smul, neg_smul,
      MulOpposite.op_one, one_smul]
    abel
  rw [h]
  exact (relativeCochains ℤ X (MonoidAlgebra ℂ Γ) (A ∩ B) 2).neg_mem hr

/-- **The curve survives.** The system comes from the quotient of the fundamental group by the
term of index `i` of the rational derived series; then the loop is not in the next term. -/
theorem notMem_rationalDerivedSeries_of_separated (c : Collapse A B) (ha : IsGroupCocycle a)
    {i : ℕ} {φ : FundamentalGroup X x →* Γ}
    (hker : φ.ker = rationalDerivedSeries (FundamentalGroup X x) i)
    (hφ : ∀ δ : Path x x, a (ofPath δ) = (φ (FundamentalGroup.fromPath ⟦δ⟧))⁻¹)
    (hzA : zA ∈ singularChainsIn X A 4) (hzB : zB ∈ singularChainsIn X B 4)
    (hε : equivariantCoboundary a ε ∈ vanishingCochains (A ∩ B) 3)
    {g₀ : MonoidAlgebra ℂ Γ}
    (hdual : (fun ψ => cupValue a 1 2 3 (singularChainBoundary X 4 zA) ψ ε) -
      (fun ψ => loopValue γ ψ * g₀) ∈ boundaryFunctionals a 1)
    (hclosed : ∀ θ : singularCochain X (MonoidAlgebra ℂ Γ) 3, equivariantCoboundary a θ = 0 →
      (fun ψ => cupValue a 1 3 4 (zA + zB) ψ θ) ∈ boundaryFunctionals a 1 →
        ∃ F, equivariantCoboundary a F = θ)
    (hgen : ∀ v : singularCochain X (MonoidAlgebra ℂ Γ) 2,
      equivariantCoboundary a v ∈ vanishingCochains (A ∩ B) 3 →
        ∃ (r : MonoidAlgebra ℂ Γ) (b : singularCochain X (MonoidAlgebra ℂ Γ) 1),
          v - op r • ε - equivariantCoboundary a b ∈ vanishingCochains (A ∩ B) 2)
    (hA : ∀ (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (r : MonoidAlgebra ℂ Γ),
      equivariantCoboundary a u ∈ vanishingCochains A 3 →
        u - op r • ε ∈ vanishingCochains (A ∩ B) 2 → ∃ y, r = p * y)
    (hB : ∀ (u : singularCochain X (MonoidAlgebra ℂ Γ) 2) (y : MonoidAlgebra ℂ Γ),
      equivariantCoboundary a u ∈ vanishingCochains B 3 →
        u - op (1 + p * y) • ε ∉ vanishingCochains (A ∩ B) 2) :
    FundamentalGroup.fromPath ⟦γ⟧ ∉ rationalDerivedSeries (FundamentalGroup X x) (i + 1) :=
  fun h => by
    obtain ⟨k, hk, hk'⟩ :=
      exists_smul_loopValue_mem_of_rationalDerivedSeries ha hker hφ γ h
    exact smul_loopValue_notMem c ha hzA hzB hε hdual hclosed hgen hA hB hk hk'

end FarTopology.Rank

end
