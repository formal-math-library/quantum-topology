/-
The multiplicativity of torsions along an exact sequence of integral cohomology.
-/
import Canon.Lemmas.Triangulation.TorsionPeriods

/-!
# The gluing of torsions of triangulated pairs

Let three triangulated pairs have a long exact sequence of integral cohomology, as two pieces and
the space glued from them do.  If the coordinates of their classes by periods are adapted to the
sequence, the squared torsion of the middle pair is the product of those of the other two
(`TriangulationB.sq_value_eq_mul_of_exact`).
-/

open AlgebraicTopology Matrix
open Gauge.IsReidemeisterTorsion (Face constCoboundary laplacian value)

noncomputable section

namespace Module

/-- The covolume does not depend on the names of the coordinates. -/
theorem latticeVolume_funLeft {X ι κ : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (u : X →ₗ[ℤ] ι → ℝ) (c : ι → X) :
    latticeVolume (LinearMap.funLeft ℤ ℝ e ∘ₗ u) (c ∘ e) = latticeVolume u c := by
  rw [latticeVolume, latticeVolume,
    show (Matrix.of fun i j => (LinearMap.funLeft ℤ ℝ e ∘ₗ u) ((c ∘ e) j) i) =
      (Matrix.of fun i j => u (c j) i).submatrix e e from rfl, det_submatrix_equiv_self]

end Module

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] [T2Space X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)
  (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F) {k : ℕ → ℕ}
  (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ)

include hF hup in
/-- There is no relative cohomology above the number of vertices. -/
theorem subsingleton_relativeCohomology {q : ℕ} (hq : T.numVertices ≤ q) :
    Subsingleton (relativeCohomology ℤ X ℤ (T.outsideUnion F) q) := by
  obtain ⟨π, hπ, -⟩ := T.exists_faceClass hF hup
  have := Gauge.IsReidemeisterTorsion.isEmpty_face (F := F) hq
  exact (hπ q).subsingleton

/-- The coordinates `u` are the periods: on every relative simplicial cycle a class has the value
of the combination of the columns of `Z` with these coordinates, named by `e`. -/
def HasPeriodCoordinates {ι : ℕ → Type} (e : ∀ q, Fin (k q) ≃ ι q)
    (u : ∀ q, relativeCohomology ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ] ι q → ℝ) : Prop :=
  ∀ q (φ : relativeCocycles ℤ X ℤ (T.outsideUnion F) q) (a : Face F q →₀ ℤ),
    T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
      ((Finsupp.linearCombination ℤ φ.1 (T.faceChain hF q a) : ℤ) : ℝ) =
        a.sum fun s m => (m : ℝ) * (Z q *ᵥ (u q (Submodule.Quotient.mk φ) ∘ e q)) (s, 0)

include hup in
/-- **The torsion as a product of covolumes over any large range of degrees.** -/
theorem exists_sq_value_eq_prod_range
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)] (e : ∀ q, Fin (k q) ≃ ι q)
    {u : ∀ q, relativeCohomology ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ] ι q → ℝ}
    (hu : T.HasPeriodCoordinates hF Z e u) {n : ℕ} (hn : T.numVertices + 1 ≤ n) :
    ∃ (bH : ∀ q, Module.Basis (ι q) ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q)))
      (c : ∀ q, ι q → relativeCohomology ℤ X ℤ (T.outsideUnion F) q),
      (∀ q j, (Submodule.torsion ℤ _).mkQ (c q j) = bH q j) ∧
        (∀ q, Module.latticeVolume (u q) (c q) ≠ 0) ∧
        value F (fun _ _ => 1) Z ^ 2 =
          ∏ q ∈ Finset.range n, Module.latticeVolume (u q) (c q) ^ ((-1 : ℤ) ^ q) := by
  classical
  obtain ⟨bH, c, hc, hne, hval⟩ := T.exists_sq_value_eq_prod_latticeVolume hF hup Z hZ hdet
    (fun q => LinearMap.funLeft ℤ ℝ (e q) ∘ₗ u q) hu
  have hvol : ∀ q, Module.latticeVolume (LinearMap.funLeft ℤ ℝ (e q) ∘ₗ u q) (c q) =
      Module.latticeVolume (u q) (c q ∘ (e q).symm) := fun q => by
    conv_lhs => rw [show c q = (c q ∘ (e q).symm) ∘ e q from funext fun j => by simp]
    exact Module.latticeVolume_funLeft (e q) (u q) _
  refine ⟨fun q => (bH q).reindex (e q), fun q => c q ∘ (e q).symm,
    fun q j => by rw [Module.Basis.reindex_apply]; exact hc q _,
    fun q => hvol q ▸ hne q, ?_⟩
  rw [hval, Finset.prod_congr rfl fun q _ => show _ = Module.latticeVolume (u q)
    (c q ∘ (e q).symm) ^ ((-1 : ℤ) ^ q) by rw [hvol q]]
  refine Finset.prod_subset (Finset.range_mono hn) fun q _ hq => ?_
  have hq' : T.numVertices ≤ q := by
    rw [Finset.mem_range, not_lt] at hq
    omega
  have := T.subsingleton_relativeCohomology hF hup hq'
  have : IsEmpty (ι q) := ⟨fun j => (bH q).ne_zero ((e q).symm j) (Subsingleton.elim _ _)⟩
  rw [Module.latticeVolume, det_isEmpty,
    Nat.card_of_subsingleton (0 : Submodule.torsion ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q))]
  simp

variable {XA XC : Type} [TopologicalSpace XA] [T2Space XA] [TopologicalSpace XC] [T2Space XC]
  (TA : TriangulationB XA) {FA : Finset (Finset (Fin TA.numVertices))}
  (hFA : (FA : Set (Finset (Fin TA.numVertices))) ⊆ TA.faces)
  (hupA : ∀ s ∈ FA, ∀ t ∈ TA.faces, s ⊆ t → t ∈ FA) {kA : ℕ → ℕ}
  (ZA : ∀ q, Matrix (Face FA q × Fin 1) (Fin (kA q)) ℝ)
  (TC : TriangulationB XC) {FC : Finset (Finset (Fin TC.numVertices))}
  (hFC : (FC : Set (Finset (Fin TC.numVertices))) ⊆ TC.faces)
  (hupC : ∀ s ∈ FC, ∀ t ∈ TC.faces, s ⊆ t → t ∈ FC) {kC : ℕ → ℕ}
  (ZC : ∀ q, Matrix (Face FC q × Fin 1) (Fin (kC q)) ℝ)

include hup hupA hupC in
/-- **The multiplicativity of the torsion.**  Let `TA`, `T`, `TC` triangulate pairs with an exact
sequence `⋯ → H^q(A) → H^q(X) → H^q(C) → H^{q+1}(A) → ⋯` of integral cohomology, and let
coordinates by periods of their classes be adapted to it: each map carries the second part of
the coordinates to the first part of the next ones.  Then the squared torsion of `T` is the
product of those of `TA` and `TC`. -/
theorem sq_value_eq_mul_of_exact
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (hZA : ∀ q p, constCoboundary FA ℝ p q * ZA q = 0 ∧ (constCoboundary FA ℝ q p)ᵀ * ZA q = 0)
    (hdetA : ∀ q, (laplacian FA (fun _ _ => 1) q + ZA q * (ZA q)ᵀ).det ≠ 0 ∧
      ((ZA q)ᵀ * ZA q).det ≠ 0)
    (hZC : ∀ q p, constCoboundary FC ℝ p q * ZC q = 0 ∧ (constCoboundary FC ℝ q p)ᵀ * ZC q = 0)
    (hdetC : ∀ q, (laplacian FC (fun _ _ => 1) q + ZC q * (ZC q)ᵀ).det ≠ 0 ∧
      ((ZC q)ᵀ * ZC q).det ≠ 0)
    {r s t : ℕ → ℕ} (hr : r 0 = 0)
    {a : ∀ q, relativeCohomology ℤ XA ℤ (TA.outsideUnion FA) q →ₗ[ℤ]
      relativeCohomology ℤ X ℤ (T.outsideUnion F) q}
    {b : ∀ q, relativeCohomology ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ]
      relativeCohomology ℤ XC ℤ (TC.outsideUnion FC) q}
    {δ : ∀ q, relativeCohomology ℤ XC ℤ (TC.outsideUnion FC) q →ₗ[ℤ]
      relativeCohomology ℤ XA ℤ (TA.outsideUnion FA) (q + 1)}
    (hinj : Function.Injective (a 0))
    (hab : ∀ q, LinearMap.range (a q) = LinearMap.ker (b q))
    (hbδ : ∀ q, LinearMap.range (b q) = LinearMap.ker (δ q))
    (hδa : ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1)))
    (eA : ∀ q, Fin (kA q) ≃ Fin (r q) ⊕ Fin (s q)) (eB : ∀ q, Fin (k q) ≃ Fin (s q) ⊕ Fin (t q))
    (eC : ∀ q, Fin (kC q) ≃ Fin (t q) ⊕ Fin (r (q + 1)))
    {uA : ∀ q, relativeCohomology ℤ XA ℤ (TA.outsideUnion FA) q →ₗ[ℤ]
      Fin (r q) ⊕ Fin (s q) → ℝ}
    {uB : ∀ q, relativeCohomology ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ] Fin (s q) ⊕ Fin (t q) → ℝ}
    {uC : ∀ q, relativeCohomology ℤ XC ℤ (TC.outsideUnion FC) q →ₗ[ℤ]
      Fin (t q) ⊕ Fin (r (q + 1)) → ℝ}
    (huA : TA.HasPeriodCoordinates hFA ZA eA uA) (huB : T.HasPeriodCoordinates hF Z eB uB)
    (huC : TC.HasPeriodCoordinates hFC ZC eC uC)
    (hua : ∀ q x i, uB q (a q x) (.inl i) = uA q x (.inr i))
    (hub : ∀ q x i, uC q (b q x) (.inl i) = uB q x (.inr i))
    (huδ : ∀ q x i, uA (q + 1) (δ q x) (.inl i) = uC q x (.inr i)) :
    value F (fun _ _ => 1) Z ^ 2 =
      value FA (fun _ _ => 1) ZA ^ 2 * value FC (fun _ _ => 1) ZC ^ 2 := by
  classical
  set n := T.numVertices + TA.numVertices + TC.numVertices + 1 with hn
  obtain ⟨bA, cA, hcA, hneA, hvA⟩ :=
    TA.exists_sq_value_eq_prod_range hFA hupA ZA hZA hdetA eA huA (n := n) (by omega)
  obtain ⟨bB, cB, hcB, hneB, hvB⟩ :=
    T.exists_sq_value_eq_prod_range hF hup Z hZ hdet eB huB (n := n) (by omega)
  obtain ⟨bC, cC, hcC, hneC, hvC⟩ :=
    TC.exists_sq_value_eq_prod_range hFC hupC ZC hZC hdetC eC huC (n := n) (by omega)
  have := T.finite_relativeCohomology hF hup
  have := TA.finite_relativeCohomology hFA hupA
  have := TC.finite_relativeCohomology hFC hupC
  have key := Module.prod_latticeVolume_of_exact hinj hab hbδ hδa hr hua hub huδ bA bB bC hcA hcB hcC
    (fun q => ⟨hneA q, hneB q⟩) (n := n)
    (TA.subsingleton_relativeCohomology hFA hupA (by omega))
  rw [Finset.prod_congr rfl fun q _ => show (_ / _) ^ ((-1 : ℤ) ^ q) = _ by
    rw [div_zpow, mul_zpow], Finset.prod_div_distrib, Finset.prod_mul_distrib, ← hvA, ← hvB,
    ← hvC] at key
  exact (eq_of_div_eq_one key).symm

end TriangulationB
