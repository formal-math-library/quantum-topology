/-
The homomorphisms into a finitely generated graded lattice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.GradedLattices

/-!
# Homomorphisms into a graded lattice

## Main result

* `StatementNotions.GenusOne.exists_fg_homLattice`: the homomorphisms from a lattice into a finitely
  generated graded lattice are a finitely generated graded lattice.
-/

namespace StatementNotions.GenusOne

/-- The homomorphisms into a finitely generated graded lattice are such a lattice. -/
theorem exists_fg_homLattice {R K V W B ι : Type*} [CommRing R] [IsNoetherianRing R] [Field K]
    [Algebra R K] [Fintype ι] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W] [Ring B] [Algebra R B]
    [Module B W] [SMulCommClass K B W] [IsScalarTower R B W] {x : ι → K} {Q : Submodule R V}
    (hQ : Q.FG) (hQV : Submodule.span K (Q : Set V) = ⊤) {Z : ℕ → Submodule B W}
    (hZ : ∀ i n, ∀ w ∈ Z n, x i • w ∈ Z (n + 1)) {m : ℕ} (hZm : ((Z m).restrictScalars R).FG)
    (hgen : ∀ n ≥ m, ∀ w ∈ Z (n + 1), ∃ v : ι → W, (∀ i, v i ∈ Z n) ∧ w = ∑ i, x i • v i) :
    ∃ m', ((homLattice K Q (Z m')).restrictScalars R).FG ∧
      ∀ n ≥ m', ∀ φ ∈ homLattice K Q (Z (n + 1)), ∃ ψ : ι → V →ₗ[K] W,
        (∀ i, ψ i ∈ homLattice K Q (Z n)) ∧ φ = ∑ i, x i • ψ i := by
  obtain ⟨T, rfl⟩ := hQ
  -- the values on the generators
  let ev : (V →ₗ[K] W) →ₗ[K] T → W := LinearMap.pi fun v => LinearMap.applyₗ (v : V)
  have hev : Function.Injective ev := fun φ ψ h =>
    LinearMap.ext_on (by rwa [Submodule.span_span_of_tower] at hQV) fun v hv => congrFun h ⟨v, hv⟩
  let N (n : ℕ) : Submodule R (T → W) := Submodule.pi Set.univ fun _ => (Z n).restrictScalars R
  let N' (n : ℕ) : Submodule R (T → W) :=
    ((homLattice K (Submodule.span R (T : Set V)) (Z n)).restrictScalars R).map
      (ev.restrictScalars R)
  have hle (n : ℕ) : N' n ≤ N n := by
    rintro _ ⟨φ, hφ, rfl⟩ v -
    exact hφ v (Submodule.subset_span v.2)
  have hN' (i n) : ∀ w ∈ N' n, x i • w ∈ N' (n + 1) := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨x i • φ, fun v hv => hZ i n _ (hφ v hv), map_smul ev _ _⟩
  obtain ⟨m', hfg, hgen'⟩ := exists_fg_of_le x hle hN' (Submodule.fg_pi fun _ => hZm)
    fun n hn w hw => by
      choose v hv h using fun j => hgen n hn (w j) (hw j trivial)
      refine ⟨fun i j => v j i, fun i j _ => hv j i, funext fun j => ?_⟩
      rw [Finset.sum_apply]
      exact h j
  refine ⟨m', Submodule.fg_of_fg_map_injective (ev.restrictScalars R) hev hfg, fun n hn φ hφ => ?_⟩
  obtain ⟨v, hv, h⟩ := hgen' n hn (ev φ) ⟨φ, hφ, rfl⟩
  choose ψ hψ hψv using hv
  refine ⟨ψ, hψ, hev ?_⟩
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hψv i]; rfl

end StatementNotions.GenusOne
