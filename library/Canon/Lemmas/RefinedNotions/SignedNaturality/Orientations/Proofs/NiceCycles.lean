/-
The cycles over the integers of the nice model for a given system of orientations.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCycles
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.NicePolygons
import Canon.Lemmas.FloerApplications.Signs.Nice.FreeHomology

/-!
# The cycles of the nice model for a given system

In a realisation of the nice model let a system of orientations give opposite signs to two polygons
between the same generators, and the sign one to the product of the four polygons from the top
cycle to the next two generators. Then, near the complex structure, every cycle modulo two of the
model lifts to a cycle of the signed hat count of this system, and its homology is free of rank
`2 ^ (n + 2)` for `n` thin pairs. No twist of the system is needed.

## Main results

* `RefinedNotions.eventually_niceCycles`.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.NiceModel
open FarFloer.Based FarFloer.Signs FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {N : BasedDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The cycles of the nice model for a given system**, near the complex structure. -/
theorem eventually_niceCycles (R : NiceRealisation N ι) (A : FarFloer.Based.AnalyticData N)
    (o : Systems A) {s : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤ}
    (hs : ∀ x y c, s x y c =
      polygonSign A o (R.generator x) (R.generator y) (R.table.spread (ofCoeff c)))
    (hbigons : ∀ x y c c', IsIndexOne x y c → IsIndexOne x y c' → c ≠ c' → s x y c = -s x y c')
    (htop : ∀ r, s (genPF true true, r) (genPF true false, r) (⟨0, 0, 1, 0, 0, 0, 0⟩, 0) *
      s (genPF true true, r) (genQE true true, r) (⟨0, 0, 0, 0, 0, 1, 0⟩, 0) *
      (s (genQE false true, r) (genPF true false, r) (⟨0, 0, 0, 1, 0, 0, 1⟩, 0) *
        s (genQE false true, r) (genQE true true, r) (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)) = 1) :
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := N.d) (SymmetricProductSpace N.Surface N.d),
      HasHatPairSums o J →
      (∀ x y, (hatSigned o J (Finsupp.single ⟨R.generator x, mem_univ _⟩ 1)
        ⟨R.generator y, mem_univ _⟩ : ZMod 2) = if x.2 = y.2 then matrix x.1 y.1 else 0) ∧
      (∀ (r : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
        (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
          hatSigned o J (∑ g, Finsupp.single ⟨R.generator (g, r), mem_univ _⟩ (co g)) = 0) ∧
      (hatSigned o J ∘ₗ hatSigned o J = 0 →
        Module.Free ℤ (hatGroup o J) ∧
          Module.finrank ℤ (hatGroup o J) = 2 ^ (Fintype.card ι + 2)) := by
  classical
  have := N.finite_generator
  have hunit : ∀ x y c, IsIndexOne x y c → IsUnit (s x y c) := fun x y c h => by
    obtain ⟨⟨φ, hφ⟩, hclass, hpoly⟩ := isPolygonDomain_spread R h
    obtain ⟨ψ, u, hψ, hu, -⟩ := exists_class_of_isPolygonDomain A hpoly
    rw [hs]
    exact (polygonSign_eq A o hφ (((hclass φ hφ).1 1).2 rfl) hpoly hψ hu).2
  let σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ := fun x y c =>
    if h : IsIndexOne x y c then (hunit x y c h).unit else 1
  have hσ : ∀ {x y c}, IsIndexOne x y c → (σ x y c : ℤ) = s x y c := fun {x y c} h => by
    simp [σ, dif_pos h]
  have hev : ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := N.d) (SymmetricProductSpace N.Surface N.d),
      ∀ x y c, IsIndexOne x y c → ∀ φ : WhitneyClass (TR.lowerTorus N) (TR.upperTorus N)
        (R.generator x).1 (R.generator y).1, IsHatClass N (R.generator x) (R.generator y) φ →
        IsDomain (range ∘ N.lower) (range ∘ N.upper) φ (R.table.spread (ofCoeff c)) →
        ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (TR.lowerTorus N) (TR.upperTorus N)
          (R.generator x).1 (R.generator y).1 φ, o.diskSign J φ O = s x y c := by
    refine eventually_all.2 fun x => eventually_all.2 fun y =>
      (eventually_all_finite (natCast_card_isIndexOne x y).1).2 fun c _ => ?_
    filter_upwards [eventually_diskSign_eq_polygonSign A R.isNiceDiagram (R.generator x)
      (R.generator y) (R.table.spread (ofCoeff c))] with J hJ φ hφ hdom O hO
    rw [hs]
    exact hJ φ hφ hdom O hO o
  have mem : ∀ {g g' : Gen} (r : ι → Bool) {d : Coeff}, d ∈ indexOne g g' →
      IsIndexOne (g, r) (g', r) (d, 0) := fun r _ hd =>
    (isIndexOne_iff _ _ _).2 (.inl ⟨rfl, hd, rfl⟩)
  have hσbigons : ∀ x y c c', IsIndexOne x y c → IsIndexOne x y c' → c ≠ c' →
      σ x y c = -σ x y c' := fun x y c c' h h' hne =>
    Units.ext (by rw [Units.val_neg, hσ h, hσ h', hbigons x y c c' h h' hne])
  filter_upwards [hev, eventually_hasPolygonCounts A R.isNiceDiagram] with J hJ hcounts hpairs
  obtain ⟨Ω⟩ := nonempty_niceOrbits R hcounts
  have hΩ : ∀ x y c h, o.diskSign J (Ω.cls x y c h) (Ω.orbit x y c h) = σ x y c :=
    fun x y c h => (hJ x y c h _ (Ω.isHatClass x y c h) (Ω.isDomain x y c h) _
      (by rw [Ω.moduli_eq]; exact mem_singleton _)).trans (hσ h).symm
  have hentry := Ω.hatSigned_apply o hΩ
  have hcycles : ∀ (r : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        hatSigned o J (∑ g, Finsupp.single ⟨R.generator (g, r), mem_univ _⟩ (co g)) = 0 := by
    intro r i
    obtain ⟨co, hco, hzero⟩ := exists_niceCycle (Ω.mul_eq_neg o hΩ hpairs) hσbigons
      (fun r => Units.ext (by
        push_cast
        rw [hσ (mem r (by decide +kernel)), hσ (mem r (by decide +kernel)),
          hσ (mem r (by decide +kernel)), hσ (mem r (by decide +kernel)), htop r])) r i
    exact ⟨co, hco, hatSigned_sum_single_eq_zero R o hentry hzero⟩
  refine ⟨fun x y => by rw [hentry, cast_niceEntry], hcycles, fun hsq => ?_⟩
  obtain ⟨D, hD, hDentry, hDzero, ⟨e⟩⟩ := exists_modelComplex R o J hsq
  obtain ⟨hfree, hrank⟩ := free_niceHomology hσbigons (fun x y => by rw [hDentry, hentry])
    (fun r i => by
      obtain ⟨co, hco, h⟩ := hcycles r i
      exact ⟨co, hco, hDzero r co h⟩) hD
  exact ⟨Module.Free.of_equiv e, by rw [← e.finrank_eq, hrank]⟩

end RefinedNotions
