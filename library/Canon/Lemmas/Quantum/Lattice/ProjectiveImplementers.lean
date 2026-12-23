/-
Projective implementers of a symmetry on a region, and the index they define.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Implementers
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Canon.Lemmas.RepresentationTheory.ProjectiveClass
import Canon.Quantum.Lattice.ProjectiveIndex

/-!
# The index of a pure symmetric split state exists and is unique

For a group of automorphisms mapping the algebra of a set `Γ` of sites onto itself and keeping a
pure split state, every irreducible representation of this algebra quasi-equivalent to a GNS
representation of the restricted state carries projective unitaries implementing the symmetry,
unique up to phases, and all these representations give one class.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.apply_apply`: on-site actions are actions.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_restrictAut`: the restriction of an automorphism.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_implements`,
  `Quantum.Lattice.IsQuasiLocalAlgebra.Implements.exists_circle_smul`,
  `Quantum.Lattice.IsQuasiLocalAlgebra.Implements.exists_circle_smul_mul`: implementers.
* `Quantum.Lattice.IsQuasiLocalAlgebra.eq_of_hasProjectiveClass`: one class for all.
* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_isSymmetryIndex`: the index.
-/

open groupCohomology

universe u v

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type v} [DecidableEq V] {A : Type u} [CStarAlgebra A]

/-- An on-site action composes as the group does. -/
theorem IsOnSiteAction.apply_apply {n : ℕ} {G : Type*} [Group G]
    {κ : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
    {hκ : IsQuasiLocalAlgebra (fun _ => n) κ} {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V}
    {β : G → A ≃⋆ₐ[ℂ] A} (hβ : hκ.IsOnSiteAction U Γ β) (g h : G) (a : A) :
    β g (β h a) = β (g * h) a := by
  classical
  have : ((β g : A →⋆ₐ[ℂ] A).comp (β h : A →⋆ₐ[ℂ] A)) = (β (g * h) : A →⋆ₐ[ℂ] A) :=
    hκ.hom_ext fun X c => by
      show β g (β h (κ X c)) = β (g * h) (κ X c)
      rw [hβ h X c, hβ g X, hβ (g * h) X c]
      refine congrArg (κ X) ?_
      have h1 : ∀ x : X,
          (if (x : V) ∈ Γ then ((U g : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
            else 1) * (if (x : V) ∈ Γ then (U h : Matrix (Fin n) (Fin n) ℂ) else 1) =
            if (x : V) ∈ Γ then (U (g * h) : Matrix (Fin n) (Fin n) ℂ) else 1 := fun x => by
        split_ifs
        · rw [← Matrix.UnitaryGroup.mul_val, ← map_mul]
        · rw [one_mul]
      simp only [← mul_assoc, productOp_mul, h1]
      rw [mul_assoc, ← star_mul, productOp_mul]
      simp only [h1]
  exact DFunLike.congr_fun this a

variable {d : V → ℕ} {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}

omit [DecidableEq V] in
/-- An automorphism mapping a subalgebra onto itself restricts to one of it. -/
theorem exists_restrictAut (S : StarSubalgebra ℂ A) (f : A ≃⋆ₐ[ℂ] A)
    (hf : f '' (S : Set A) = S) : ∃ f' : S ≃⋆ₐ[ℂ] S, ∀ a : S, (f' a : A) = f a := by
  have h1 : ∀ a : S, f a ∈ S := fun a => hf.subset ⟨a, a.2, rfl⟩
  have h2 : ∀ a : S, f.symm a ∈ S := fun a => by
    obtain ⟨b, hb, hba⟩ := hf.symm.subset a.2
    rw [← hba, StarAlgEquiv.symm_apply_apply]
    exact hb
  exact ⟨StarAlgEquiv.ofStarAlgHom ((f.toStarAlgHom.comp S.subtype).codRestrict S h1)
    ((f.symm.toStarAlgHom.comp S.subtype).codRestrict S h2)
    (StarAlgHom.ext fun x => Subtype.ext (f.symm_apply_apply _))
    (StarAlgHom.ext fun x => Subtype.ext (f.apply_symm_apply _)), fun a => rfl⟩

section Implementers

variable {G : Type} [Group G] {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)}

omit [Group G] in
/-- Implementers exist on every irreducible representation quasi-equivalent to a GNS
representation of the restriction of an invariant state. -/
theorem exists_implements (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hinv : ∀ g a, ω (β g a) = ω a) (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω)
    (hρ : ρ.IsIrreducibleRep) (he : ρ.IsQuasiEquivalent π) :
    ∃ w, hι.Implements Γ β ρ w := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  choose f hf using fun g => exists_restrictAut (hι.regionAlgebra Γ) (β g) (hβ g)
  choose w hw using fun g => hρ.exists_implementer hπ he (f g) fun a => by
    show ω (f g a : A) = ω (a : A)
    rw [hf, hinv]
  refine ⟨w, fun g a b hab => ?_⟩
  rw [show b = f g a from Subtype.ext (hab.trans (hf g a).symm)]
  exact hw g a

omit [Group G] in
/-- Implementers on an irreducible representation are unique up to phases. -/
theorem Implements.exists_circle_smul
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hρ : ρ.IsIrreducibleRep) {w w' : G → unitary (K →L[ℂ] K)} (hw : hι.Implements Γ β ρ w)
    (hw' : hι.Implements Γ β ρ w') (g : G) :
    ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K) := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  refine hρ.exists_circle_smul fun a => ?_
  obtain ⟨f, hf⟩ := exists_restrictAut (hι.regionAlgebra Γ) (β g) (hβ g)
  exact (hw g a (f a) (hf a)).symm.trans (hw' g a (f a) (hf a))

/-- Implementers of a group action on an irreducible representation multiply up to phases. -/
theorem Implements.exists_circle_smul_mul
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a)
    (hρ : ρ.IsIrreducibleRep) {w : G → unitary (K →L[ℂ] K)} (hw : hι.Implements Γ β ρ w)
    (g h : G) :
    ∃ z : Circle, (w g : K →L[ℂ] K) * w h = (z : ℂ) • (w (g * h) : K →L[ℂ] K) := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  refine hρ.exists_circle_smul (u := w (g * h)) (u' := w g * w h) fun a => ?_
  choose f hf using fun k => exists_restrictAut (hι.regionAlgebra Γ) (β k) (hβ k)
  rw [Submonoid.coe_mul, star_mul, ← hw (g * h) a (f g (f h a))
    (by rw [hf, hf, hgrp g h a a.2])]
  calc ρ (f g (f h a)) = (w g : K →L[ℂ] K) * ρ (f h a) * star (w g : K →L[ℂ] K) :=
        hw g (f h a) _ (hf g _)
    _ = _ := by simp only [hw h a (f h a) (hf h a), mul_assoc]

/-- The implementers on all irreducible representations quasi-equivalent to GNS representations
of the restricted state have one class. -/
theorem eq_of_hasProjectiveClass
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω) (hρ : ρ.IsIrreducibleRep)
    (he : ρ.IsQuasiEquivalent π) {w : G → unitary (K →L[ℂ] K)} (hw : hι.Implements Γ β ρ w)
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ : Representation.HasProjectiveClass w κ)
    {H' : Type u} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {π' : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H' →L[ℂ] H')} {Ω' : H'}
    (hπ' : π'.IsGNSTriple (hι.restrictRegion Γ ω) Ω')
    {K' : Type u} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {ρ' : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K' →L[ℂ] K')} (hρ' : ρ'.IsIrreducibleRep)
    (he' : ρ'.IsQuasiEquivalent π') {w' : G → unitary (K' →L[ℂ] K')}
    (hw' : hι.Implements Γ β ρ' w')
    {κ' : H2 (Rep.trivial ℤ G (Additive Circle))}
    (hκ' : Representation.HasProjectiveClass w' κ') : κ = κ' := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  obtain ⟨F, hF⟩ := hρ.exists_starAlgEquiv hρ'
    ((he.trans (hπ.isQuasiEquivalent hπ')).trans he'.symm)
  have := hρ'.1
  set w₁ : G → unitary (K' →L[ℂ] K') := fun g =>
    ⟨F (w g : K →L[ℂ] K), Unitary.map_mem F (w g).2⟩ with hw₁
  refine (hκ.map F (u' := w₁) fun g => rfl).eq_of_smul hκ' fun g => ?_
  refine Implements.exists_circle_smul hβ hρ' (fun k a b hab => ?_) hw' g
  show ρ' b = F (w k : K →L[ℂ] K) * ρ' a * star (F (w k : K →L[ℂ] K))
  rw [← hF, ← hF, hw k a b hab, map_mul, map_mul, map_star]

/-- An irreducible representation quasi-equivalent to a GNS representation of the restriction of
a pure split state exists. -/
theorem IsSplit.exists_isIrreducibleRep (hs : hι.IsSplit Γ ω) (hω : CStarAlgebra.IsPureState ω)
    (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (L →L[ℂ] L)),
      σ.IsIrreducibleRep ∧ σ.IsQuasiEquivalent π := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  obtain ⟨-, L, _, _, _, ⟨e⟩⟩ := IsSplit.isTypeI_generatedVonNeumannAlgebra hs hω hπ
  have : Nontrivial H := ⟨⟨Ω, 0, hπ.ne_zero (by exact hω.1.apply_one)⟩⟩
  obtain ⟨σ, -, hσ, hσπ⟩ := StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv e
  exact ⟨L, inferInstance, inferInstance, inferInstance, σ, hσ, hσπ⟩

/-- A pure split state invariant under a group action preserving the algebra of `Γ` has exactly
one index. -/
theorem existsUnique_isSymmetryIndex
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a)
    (hω : CStarAlgebra.IsPureState ω) (hinv : ∀ g a, ω (β g a) = ω a)
    (hs : hι.IsSplit Γ ω) : ∃! κ, hι.IsSymmetryIndex Γ β ω κ := by
  obtain ⟨L, _, _, _, π₀, Ω₀, h₀⟩ := IsSplit.exists_isGNSTriple_of_isState hω.1
  obtain ⟨H₀, _, _, _, π₁, Ω₁, hπ⟩ := StarAlgHom.exists_isGNSTriple_of_vector
    (π₀.comp (hι.regionAlgebra Γ).subtype) Ω₀ (hι.restrictRegion Γ ω)
    fun b => h₀.inner_apply (b : A)
  obtain ⟨K₀, _, _, _, σ, hσ, hσπ⟩ := IsSplit.exists_isIrreducibleRep hs hω hπ
  obtain ⟨w, hw⟩ := exists_implements hβ hinv hπ hσ hσπ
  have := hσ.1
  obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class w
    (Implements.exists_circle_smul_mul hβ hgrp hσ hw)
  refine ⟨κ, ⟨H₀, inferInstance, inferInstance, inferInstance, π₁, Ω₁, K₀, inferInstance,
    inferInstance, inferInstance, σ, w, hπ, hσ, hσπ, hw, hκ⟩, ?_⟩
  rintro κ' ⟨H', _, _, _, π', Ω', K', _, _, _, σ', w', hπ', hσ', hσπ', hw', hκ'⟩
  exact (eq_of_hasProjectiveClass hβ hπ hσ hσπ hw hκ hπ' hσ' hσπ' hw' hκ').symm

end Implementers

end Quantum.Lattice.IsQuasiLocalAlgebra
