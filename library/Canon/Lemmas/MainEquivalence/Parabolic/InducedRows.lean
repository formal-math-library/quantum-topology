import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along

/-!
# Lattices of induced torsors

Let `r : L → H` be a homomorphism of Hopf algebras. The torsor that the group of `H` induces along
`r` has the same associated bundles, over rings and over the smaller rings of modifications.

## Main results

* `MainEquivalence.exists_map_rowsImage_eq`: the lattices of the sections are the same.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral

namespace MainEquivalence

variable {k H L S K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [CommRing S] [Algebra k S] {r : L →ₐc[k] H} {n : ℕ} {d : Fin n → Fin n → L}
  [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
  {W : AffineTorsor k L K} {F : AffineTorsor k H K} [Algebra S W] [IsScalarTower S K W]
  [Algebra S F] [IsScalarTower S K F]

/-- The lattices of the sections of an associated bundle do not change when torsors are induced. -/
theorem exists_map_rowsImage_eq (q : HomAlong r (AlgHom.id k K) W F)
    (hd : FDComod.IsComatrix (k := k) d) : ∃ Q : (Fin n → W.A) →ₗ[S] Fin n → F.A,
      ∀ {V : AffineTorsor k L S} {E : AffineTorsor k H S} (p : HomAlong r (AlgHom.id k S) V E)
        {φ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E F}
        {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W},
        q.toAlgHom.comp ψ.toAlgHom = φ.toAlgHom.comp p.toAlgHom →
          (ψ.rowsImage d).map Q = φ.rowsImage fun a b ↦ r (d a b) := by
  let q' : W.A →ₗ[S] F.A :=
    { q.toAlgHom with
      map_smul' := fun s a ↦ by
        change q.toAlgHom (s • a) = s • q.toAlgHom a
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S K W.A, map_mul, q.map_algebraMap,
          Algebra.smul_def, IsScalarTower.algebraMap_apply S K F.A, AlgHom.id_apply] }
  refine ⟨q'.compLeft _, fun {V E} p {φ ψ} h ↦ ?_⟩
  have h' (v : Fin n → V.A) : q'.compLeft _ (ψ.toAlgHom ∘ v) = φ.toAlgHom ∘ p.toAlgHom ∘ v :=
    funext fun b ↦ DFunLike.congr_fun h (v b)
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, p.comp_mem_rows hv, (h' v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := (p.bijective_mapRows hd).2 ⟨v, hv⟩
    obtain rfl : p.toAlgHom ∘ (w : Fin n → V.A) = v := congrArg Subtype.val hw
    exact ⟨_, ⟨w, w.2, rfl⟩, h' w⟩

end MainEquivalence
