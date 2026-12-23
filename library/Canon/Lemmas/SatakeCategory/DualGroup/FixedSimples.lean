/-
Monoidal endofunctors of the representations of a reductive group that fix every irreducible one.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Representation.PeterWeyl
import Canon.Lemmas.SatakeCategory.DualGroup.InnerAutomorphism

/-!
# Endofunctors fixing every irreducible representation

An endomorphism of an affine algebraic group along which every irreducible representation
restricts to an isomorphic one keeps the matrix coefficients of each, so, if all representations
are semisimple, it is surjective on functions, hence bijective as the functions form a Noetherian
ring. For a connected reductive group it is therefore inner: a monoidal functor from the
representations to themselves that respects the exchange of factors and fixes every irreducible
representation is monoidally isomorphic to the identity, and the isomorphisms form a torsor under
the central points.

## Main results

* `FDComod.bijective_of_forall_iso_corestrict`: such an endomorphism is bijective.
* `HopfAlgebra.IsReductive.exists_monoidal_iso_id`: such a functor is the identity.
-/

noncomputable section

open CategoryTheory MonoidalCategory WithConv Functor.LaxMonoidal HopfAlgebra

universe u

namespace FDComod

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A surjective endomorphism of a Noetherian ring is injective. -/
theorem injective_of_surjective_endomorphism {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  let K : ℕ →o Ideal R :=
    ⟨fun n => RingHom.ker (f ^ n), monotone_nat_of_le_succ fun n x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx, map_zero]⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› K
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ : ∃ y, (f ^ n) y = x := by
    rw [RingHom.coe_pow]
    exact hf.iterate n x
  have hy : y ∈ K (n + 1) := by
    change (f ^ (n + 1)) y = 0
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hx]
  rw [← hn (n + 1) n.le_succ] at hy
  exact hy

/-- An endomorphism fixing every simple comodule of an algebraic group with semisimple comodules is
bijective. -/
theorem bijective_of_forall_iso_corestrict [Algebra.FiniteType k H]
    (hss : ∀ M : FDComod k H, IsActSemisimple M) (f : H →ₐc[k] H)
    (hf : ∀ M : FDComod k H, Simple M → Nonempty (corestrictObj f.toCoalgHom M ≅ M)) :
    Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨N, hN⟩ := exists_mem_coeffSpan (k := k) x
    have hx : x ∈ LinearMap.range f.toCoalgHom.toLinearMap := by
      suffices h : (⨆ Z : {Z : FDComod k H // Simple Z}, coeffSpan Z.1) ≤
          LinearMap.range f.toCoalgHom.toLinearMap from h (coeffSpan_le_iSup
            (W := fun Z : {Z : FDComod k H // Simple Z} => Z.1)
            (fun Z hZ => ⟨⟨Z, hZ⟩, ⟨Iso.refl _⟩⟩) N (hss N) hN)
      refine iSup_le fun j => iSup_le fun ξ => ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨e⟩ := hf j.1 j.2
      obtain ⟨w, rfl⟩ : ∃ w, Hom.toLinearMap e.hom w = v := ⟨Hom.toLinearMap e.inv v, by
        rw [← LinearMap.comp_apply, ← toLinearMap_comp, e.inv_hom_id, toLinearMap_id,
          LinearMap.id_apply]⟩
      rw [coeffMap_comp]
      let q : j.1 →ₗ[k] j.1 :=
        Hom.toLinearMap (M := corestrictObj f.toCoalgHom j.1) (N := j.1) e.hom
      refine ⟨coeffMap j.1 (ξ ∘ₗ q) w, ?_⟩
      rw [coeffMap_apply, coeffMap_apply]
      change _ = TensorProduct.lid k H ((ξ ∘ₗ q).rTensor H
        (f.toCoalgHom.toLinearMap.lTensor j.1 (j.1.coact w)))
      induction j.1.coact w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p r => simp
    exact hx
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  exact ⟨injective_of_surjective_endomorphism (f : H →ₐ[k] H).toRingHom hsurj, hsurj⟩

end FDComod

namespace HopfAlgebra

open FDComod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- An automorphism of a connected reductive group fixing every irreducible representation is
conjugation by a point. -/
theorem IsReductive.exists_eq_pointConjugationEquiv (hH : IsReductive k H) (a : H ≃ₐc[k] H)
    (ha : ∀ M : FDComod k H, Simple M →
      Nonempty (corestrictObj (a : H →ₐc[k] H).toCoalgHom M ≅ M)) :
    ∃ g : H →ₐ[k] k, a = pointConjugationEquiv g := by
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, hR, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ
    fun ξ hξ => hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  have := hR
  have := Fintype.ofFinite ι
  obtain ⟨b, -⟩ := RootPairing.IsPointed.exists_base (P := R) (S := ∅) fun x hx _ => by
    simpa using hx
  obtain ⟨T, -, -⟩ := F.exists_triangularFrame b (fun i : b.support => F.rootVec i)
    (fun i l => F.lie_torus l i) fun i => F.rootVec_ne_zero i
  exact T.exists_eq_pointConjugationEquiv F a ha

/-- **A monoidal endofunctor of the representations of a connected reductive group that fixes every
irreducible representation is monoidally isomorphic to the identity.** -/
theorem IsReductive.exists_monoidal_iso_id (hH : IsReductive k H)
    (F : FDComod k H ⥤ FDComod k H) [F.Monoidal] [F.Additive] [F.Linear k]
    [(F ⋙ forgetModule).PreservesMonomorphisms] [(F ⋙ forgetModule).PreservesEpimorphisms]
    (hF : ∀ M N : FDComod k H,
      μ F M N ≫ F.map (FDComod.flip M N) = FDComod.flip (F.obj M) (F.obj N) ≫ μ F N M)
    (hfix : ∀ M : FDComod k H, Simple M → Nonempty (F.obj M ≅ M)) :
    ∃ e : 𝟭 (FDComod k H) ≅ F, NatTrans.IsMonoidal e.hom := by
  obtain ⟨f, e, he⟩ := exists_monoidal_iso_corestrict F hF
  have hf : ∀ M : FDComod k H, Simple M → Nonempty (corestrictObj f.toCoalgHom M ≅ M) :=
    fun M hM => (hfix M hM).map fun i => (e.app M).symm ≪≫ i
  let a : H ≃ₐc[k] H := BialgEquiv.ofBijective f
    (bijective_of_forall_iso_corestrict hH.isActSemisimple f hf)
  obtain ⟨g, hg⟩ := hH.exists_eq_pointConjugationEquiv a hf
  obtain ⟨e', he'⟩ := (exists_monoidal_iso_id_corestrict_iff f).2 ⟨g, fun ψ => by
    have h := pointConjugationEquiv_relation g ψ
    rwa [← hg] at h⟩
  refine ⟨e' ≪≫ e.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end HopfAlgebra
