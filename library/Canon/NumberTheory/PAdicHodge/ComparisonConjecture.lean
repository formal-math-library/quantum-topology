import Canon.NumberTheory.PAdicHodge.PotentiallySemistable
import Canon.AlgebraicGeometry.LogScheme.Basic

universe u

open TensorProduct CategoryTheory
noncomputable section

namespace PhiNGModule

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} {G : Type*}
  [Group G] [MulSemiringAction G L₀] {D : Type*} [AddCommGroup D] [Module L₀ D]
  (L : Type*) [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  (hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a)
  (K : Type*) [Field K] [Algebra K L] [SMulCommClass L₀ K L]
  (hK : ∀ (g : G) (a : K), g • algebraMap K L a = algebraMap K L a)

/-- The `G`-invariants `(L ⊗_{L₀} D)^G` of `D_L` under `g ⊗ g`, a `K`-subspace (`G` fixes `K`);
for `D = H^m_st(X)`, `L = K̄`, `G = G_K` it is the space identified with `H^m_dR(X)`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.11, unnumbered (Remarque) (p. 178).
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
def galoisInvariants (M : PhiNGModule p σ G D) : Submodule K (L ⊗[L₀] D) where
  carrier := {x | ∀ g, TensorProduct.map (galoisSemilinear L hG g) (M.act g) x = x}
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' a x hx g := by
    have key : ∀ y : L ⊗[L₀] D, TensorProduct.map (galoisSemilinear L hG g) (M.act g) (a • y) =
        a • TensorProduct.map (galoisSemilinear L hG g) (M.act g) y := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul l d =>
        rw [smul_tmul', map_tmul, map_tmul, smul_tmul']
        congr 1
        simp only [galoisSemilinear, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, smul_mul',
          hK]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    change TensorProduct.map (galoisSemilinear L hG g) (M.act g) (a • x) = a • x
    rw [key, hx g]

/-- Membership in `(L ⊗_{L₀} D)^G`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.11, unnumbered (Remarque) (p. 178).
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
@[simp]
theorem mem_galoisInvariants (M : PhiNGModule p σ G D) (x : L ⊗[L₀] D) :
    x ∈ M.galoisInvariants L hG K hK ↔
      ∀ g, TensorProduct.map (galoisSemilinear L hG g) (M.act g) x = x :=
  Iff.rfl

/-- The monodromy `N` induced on `(L ⊗_{L₀} D)^G`: the restriction of `1 ⊗ N`, which commutes
with `g ⊗ g` because `N` commutes with `G`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.11, unnumbered (Remarque) (p. 178).
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
def invariantsMonodromy (M : PhiNGModule p σ G D) :
    M.galoisInvariants L hG K hK →ₗ[K] M.galoisInvariants L hG K hK :=
  ((M.monodromy.baseChange L).restrictScalars K).restrict fun x hx ↦ by
    rw [mem_galoisInvariants] at hx ⊢
    intro g
    have key : ∀ y, TensorProduct.map (galoisSemilinear L hG g) (M.act g)
        (M.monodromy.baseChange L y) =
        M.monodromy.baseChange L (TensorProduct.map (galoisSemilinear L hG g) (M.act g) y) :=
      fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul l d => simp only [LinearMap.baseChange_tmul, map_tmul, M.act_monodromy]
        | add y z hy hz => simp only [map_add, hy, hz]
    rw [LinearMap.restrictScalars_apply, key, hx g]

end PhiNGModule

namespace AlgebraicGeometry.DeRhamEtaleCohomology

variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  [IsProper f] [Smooth f] {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀}
  [MulSemiringAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) L₀]
  [Algebra L₀ (AlgebraicClosure K)] [SMulCommClass L₀ K (AlgebraicClosure K)]
  {hG : ∀ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : L₀),
    algebraMap L₀ (AlgebraicClosure K) (g • a) = g • algebraMap L₀ (AlgebraicClosure K) a}
  {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- The monodromy `N` of `H^m_dR(X)` (depending on the valuation `v` through `N` of `H^m_st(X)`):
given a discrete filtered `(φ, N, G_K)`-module `D = H^m_st(X)` and an identification `e` of
`H^m_dR(X)` with `(K̄ ⊗_{P₀} D)^{G_K}` respecting the filtrations, `N = e⁻¹ ∘ (1 ⊗ N) ∘ e`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.2.11, unnumbered (Remarque) (p. 178).
Catalogue: nt-con-the-induced-monodromy-operator-n-on-de-rham-cohomology. -/
def monodromy (H : DeRhamEtaleCohomology p f) (m : ℕ)
    (M : FilteredPhiNModule p σ (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (AlgebraicClosure K) hG D)
    (e : H.deRham m ≃ₗ[K] M.galoisInvariants (AlgebraicClosure K) hG K fun g a ↦ g.commutes a)
    (_he : ∀ i x, x ∈ H.hodgeFil m i ↔ (e x : AlgebraicClosure K ⊗[L₀] D) ∈ M.fil i) :
    H.deRham m →ₗ[K] H.deRham m :=
  e.symm.conj (M.invariantsMonodromy (AlgebraicClosure K) hG K fun g a ↦ g.commutes a)

end AlgebraicGeometry.DeRhamEtaleCohomology

namespace PAdicHodge.PAdicRealization

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {𝓜 : Type*} [Category 𝓜]
  {Kbar : Type*} [NormedField Kbar] {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] [MulSemiringAction G Kbar] {BdR : Type*}
  [Field BdR] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra ℚ_[p] K₀]
  [IsScalarTower ℚ_[p] K₀ Bcris]

/-- A motive `M` is potentially semi-stable over `K`: `H_p(M)` is potentially semi-stable.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1, unnumbered (p. 179).
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
def IsPotentiallySemistable (R : PAdicRealization p G 𝓜) (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : 𝓜) : Prop :=
  _root_.PAdicHodge.IsPotentiallySemistable p P (R.functor.obj M)

/-- A motive `M` is semi-stable over `K`: `H_p(M)` is semi-stable (`B_st`-admissible).
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1, unnumbered (p. 179).
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
def IsSemistable (R : PAdicRealization p G 𝓜) (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : 𝓜) : Prop :=
  repSt p P (R.functor.obj M)

/-- A motive `M` has good reduction over `K`: `H_p(M)` is crystalline (`B_cris`-admissible).
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1, unnumbered (p. 179).
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
def HasGoodReduction (R : PAdicRealization p G 𝓜) (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : 𝓜) : Prop :=
  repCris p P (R.functor.obj M)

/-- A motive `M` has potentially good reduction over `K`: `H_p(M)` is potentially crystalline.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1, unnumbered (p. 179).
Catalogue: nt-def-potentially-semi-stable-semi-stable-good-reduction-and-poten. -/
def HasPotentiallyGoodReduction (R : PAdicRealization p G 𝓜)
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (M : 𝓜) : Prop :=
  IsPotentiallyCrystalline p P (R.functor.obj M)

end PAdicHodge.PAdicRealization
