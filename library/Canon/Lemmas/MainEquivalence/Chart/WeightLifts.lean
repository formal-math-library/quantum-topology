import Canon.Lemmas.MainEquivalence.Chart.Grading
import Canon.Lemmas.MainEquivalence.Chart.InducedDerivations
import Canon.Lemmas.MainEquivalence.Chart.Isotropy

/-!
# Vertical derivations of one weight at a point

Let the multiplicative group act on a family of torsors and on its restriction to a point of the
parameters. Vertical derivations of the restriction lift to derivations of the same weight. The
action of a cocharacter on a torsor with a reduction to a torus is determined on the reduction, so
it commutes with restrictions.

## Main results

* `SatakeTheory.CoarseFunctor.exists_weightDerivation_lift`
* `SatakeTheory.CoarseFunctor.apply_eq_of_reduction`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (HomAlong)

universe u

/-- If a sum of vectors of several weights has an image of one weight, this is the image of one of
these vectors. -/
theorem Module.End.exists_mem_of_apply_mem_eigenspace {k V W : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {f : V →ₗ[k] W}
    {d : Module.End k W} {E : ℤ → Submodule k V}
    (hE : ∀ i, ∀ v ∈ E i, f v ∈ d.eigenspace (i : k)) {v : V} (hv : v ∈ ⨆ i, E i) {m : ℤ}
    (h : f v ∈ d.eigenspace (m : k)) : ∃ v' ∈ E m, f v' = f v := by
  classical
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 hv
  refine ⟨g m, hg m, (sub_eq_zero.1 (Submodule.disjoint_def.1
    ((d.eigenspaces_iSupIndep.comp Int.cast_injective) m) _ (sub_mem h (hE _ _ (hg m))) ?_)).symm⟩
  rw [← map_sub, ← Finsupp.add_sum_erase' g m _ fun _ ↦ rfl, add_sub_cancel_left, Finsupp.sum,
    map_sum]
  refine sum_mem fun i hi ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem ?_ ?_)
  · rintro rfl
    simp at hi
  · rw [Finsupp.erase_apply]
    split_ifs
    · simp
    · exact hE _ _ (hg _)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **Vertical derivations of one weight lift** along surjective changes of the parameters. -/
theorem exists_weightDerivation_lift [CharZero k] [Algebra.FiniteType k H] {R R' A : Type u}
    [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A]
    {φ : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (hφ : Function.Surjective φ)
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map φ (AlgHom.id k A)) P P')
    {e : Module.End k P} {e' : Module.End k P'} (he : IsGrading P e)
    (hf : ∀ a, f.toAlgHom (e a) = e' (f.toAlgHom a)) {m : ℤ} {η : Module.End k P'}
    (hη : η ∈ weightDerivations P' e' m) :
    ∃ η' ∈ weightDerivations P e m, ∀ a, f.toAlgHom (η' a) = η (f.toAlgHom a) := by
  obtain ⟨δ, hδ, hδη⟩ := exists_verticalDerivation_lift hφ f hη.1
  let F : Module.End k P →ₗ[k] P →ₗ[k] P' := f.toAlgHom.toLinearMap.compRight k
  let d : Module.End k (P →ₗ[k] P') := e'.compRight k - LinearMap.lcomp k P' e
  obtain ⟨η', hη', h⟩ := Module.End.exists_mem_of_apply_mem_eigenspace (f := F) (d := d) (m := m)
    (E := weightDerivations P e) (v := δ)
    (fun i v hv ↦ Module.End.mem_eigenspace_iff.2 (LinearMap.ext fun a ↦ by
      change e' (f.toAlgHom (v a)) - f.toAlgHom (v (e a)) = (i : k) • f.toAlgHom (v a)
      rw [← hf, ← map_sub, hv.2, map_smul]))
    (he.iSup_weightDerivations ▸ hδ) (Module.End.mem_eigenspace_iff.2 (LinearMap.ext fun a ↦ by
      change e' (f.toAlgHom (δ a)) - f.toAlgHom (δ (e a)) = (m : k) • f.toAlgHom (δ a)
      rw [hδη, hδη, hf, hη.2]))
  exact ⟨η', hη', fun a ↦ (LinearMap.congr_fun h a).trans (hδη a)⟩

variable {X B B' : Type u} [AddCommGroup X] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {ψ : B →ₐ[k] B'} {π : H →ₐc[k] AddMonoidAlgebra k X} {P : AffineTorsor k H B}
  {F : AffineTorsor k (AddMonoidAlgebra k X) B} {P' : AffineTorsor k H B'}
  {F' : AffineTorsor k (AddMonoidAlgebra k X) B'} {ν : X →+ ℤ}

/-- An endomorphism that acts on the functions of each weight on a reduction to a torus as a
cocharacter does so on all functions. -/
theorem apply_eq_cocharacterEnd {r : HomAlong π (AlgHom.id k B) P F}
    (hr : Function.Surjective r.toAlgHom) {e : Module.End k P}
    (he : ∀ a χ, F.coaction.coact (r.toAlgHom a) = r.toAlgHom a ⊗ₜ .single χ 1 →
      r.toAlgHom (e a) = (ν χ : k) • r.toAlgHom a) (a : P) :
    r.toAlgHom (e a) = cocharacterEnd F.coaction ν (r.toAlgHom a) := by
  suffices h : ∀ b, ∀ a, r.toAlgHom a = b → r.toAlgHom (e a) = cocharacterEnd F.coaction ν b from
    h _ a rfl
  intro b
  induction b using weight_induction F.coaction with
  | mem χ b hb =>
    rintro a rfl
    rw [he a χ hb, cocharacterEnd_apply hb]
  | add b b' hb hb' =>
    intro a ha
    obtain ⟨c, rfl⟩ := hr b
    have h := hb' (a - c) (by rw [map_sub, ha, add_sub_cancel_left])
    rw [map_sub, map_sub, hb c rfl, sub_eq_iff_eq_add] at h
    rw [h, map_add, add_comm]

/-- **The action of a cocharacter** on torsors with reductions to a torus commutes with maps of
the torsors and of their reductions. -/
theorem apply_eq_of_reduction {r : HomAlong π (AlgHom.id k B) P F}
    {r' : HomAlong π (AlgHom.id k B') P' F'} (hr : Function.Surjective r.toAlgHom)
    (hr' : Function.Surjective r'.toAlgHom) {f : AffineTorsor.Hom ψ P P'}
    {g : AffineTorsor.Hom ψ F F'} (h : ∀ a, r'.toAlgHom (f.toAlgHom a) = g.toAlgHom (r.toAlgHom a))
    {e : Module.End k P} {e' : Module.End k P'} (he : e ∈ verticalDerivations P)
    (he' : e' ∈ verticalDerivations P')
    (her : ∀ a χ, F.coaction.coact (r.toAlgHom a) = r.toAlgHom a ⊗ₜ .single χ 1 →
      r.toAlgHom (e a) = (ν χ : k) • r.toAlgHom a)
    (her' : ∀ a χ, F'.coaction.coact (r'.toAlgHom a) = r'.toAlgHom a ⊗ₜ .single χ 1 →
      r'.toAlgHom (e' a) = (ν χ : k) • r'.toAlgHom a) (a : P) :
    f.toAlgHom (e a) = e' (f.toAlgHom a) := by
  refine LinearMap.congr_fun (r'.eq_of_apply_eq (f := f.toAlgHom.toLinearMap ∘ₗ e)
    (f' := e' ∘ₗ f.toAlgHom.toLinearMap) (f.isEquivariant.comp he.isEquivariant)
    (he'.isEquivariant.comp f.isEquivariant) fun a ↦ ?_) a
  change r'.toAlgHom (f.toAlgHom (e a)) = r'.toAlgHom (e' (f.toAlgHom a))
  rw [h, apply_eq_cocharacterEnd hr her, apply_eq_cocharacterEnd hr' her', h]
  exact apply_cocharacterEnd g.isEquivariant _

end SatakeTheory.CoarseFunctor
