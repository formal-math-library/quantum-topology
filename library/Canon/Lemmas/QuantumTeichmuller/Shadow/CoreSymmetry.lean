/-
A compatible family of representations and a symmetry of the Farey set.
-/
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTeichmuller.Shadow.CompatibleStep

/-!
# Compatible families of representations and symmetries

A symmetry `φ` of the Farey set identifies the Chekhov–Fock algebra of a triangulation `T` with
that of `φ • T`, generator to generator, and these identifications commute with the coordinate
changes.  So for a compatible family of representations `ρ` an automorphism `g` of the target
with `ρ (φ • T₀) = g ∘ ρ T₀` under the identification at one triangulation satisfies this at
every triangulation: the intertwiner of a representation of the polynomial core with its pull
back by a mapping class is found at a single triangulation (Bonahon–Liu, Theorem 40).

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.apply_symm_eq_of_eq`: propagation.
* `FareySet.IdealTriangulation.symmAlgEquiv_gen`: the identification on the generators.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace CentralFractionEval

variable {k A A' K K' B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [DivisionRing K] [Algebra k K] [DivisionRing K'] [Algebra k K'] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B'] {j : A →ₐ[k] K} {j' : A' →ₐ[k] K'} {ρ : A →ₐ[k] B}

/-- Values are moved along an isomorphism of the algebra that extends to the fractions. -/
theorem TakesValue.of_algEquiv (eA : A' ≃ₐ[k] A) (f : K' ≃ₐ[k] K)
    (hj : ∀ a, j (eA a) = f (j' a)) {x : K'} {M : B} (h : TakesValue j ρ (f x) M) :
    TakesValue j' (ρ.comp eA.toAlgHom) x M := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := h
  refine ⟨eA.symm a, eA.symm z, ?_, ?_, f.injective ?_, ?_⟩
  · refine Subalgebra.mem_center_iff.2 fun b => eA.injective ?_
    rw [map_mul, map_mul, eA.apply_symm_apply]
    exact Subalgebra.mem_center_iff.1 hz (eA b)
  · simpa using hzu
  · rw [map_mul, ← hj, ← hj, eA.apply_symm_apply, eA.apply_symm_apply, hxa]
  · simpa using hMa

/-- Values are carried along a homomorphism of the target. -/
theorem TakesValue.algHom_comp (g : B →ₐ[k] B') {x : K} {M : B} (h : TakesValue j ρ x M) :
    TakesValue j (g.comp ρ) x (g M) := by
  obtain ⟨a, z, hz, hzu, hxa, hMa⟩ := h
  refine ⟨a, z, hz, hzu.map g, hxa, ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul, hMa]

end CentralFractionEval

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {k : Type*} [Field k] {κ : kˣ}

/-- The identification of the Chekhov–Fock algebra of a triangulation with that of its image
under a symmetry of the Farey set. -/
noncomputable def symmAlgEquiv (κ : kˣ) (φ : orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    T.InnerChekhovFock k κ ≃ₐ[k] (φ • T).InnerChekhovFock k κ :=
  FractionField.mapEquiv (innerSymmMap φ T) (edgeFormInner_innerSymmMap φ T)

/-- The identification on monomials. -/
theorem symmAlgEquiv_e (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (a : {j : ι // T.IsInnerEdge j} → ℤ) :
    symmAlgEquiv κ φ T (e κ T.edgeFormInner a) =
      e κ (φ • T).edgeFormInner (innerSymmMap φ T a) :=
  FractionField.mapEquiv_e _ _ a

variable [DecidableEq ι]

/-- The identification sends the generator of an edge to the generator of the edge with the same
index. -/
theorem symmAlgEquiv_gen (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (h : ι)
    (hh : T.IsInnerEdge h) (hh' : (φ • T).IsInnerEdge h) :
    symmAlgEquiv κ φ T (InnerChekhovFock.gen κ T h hh) =
      InnerChekhovFock.gen κ (φ • T) h hh' := by
  unfold InnerChekhovFock.gen
  rw [symmAlgEquiv_e, innerSymmMap_single]

variable {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
  {B : Type*} [Ring B] [Algebra k B]
  {ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] B}

/-- **Propagation along the triangulations.** An automorphism of the target that carries the
member of a compatible family at `T₀` to the member at `φ • T₀` carries the member at every `T`
to the member at `φ • T`. -/
theorem IsCoordinateChange.apply_symm_eq_of_eq (hΘ : IsCoordinateChange κ Θ)
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (φ : orderNormalizer G C) (g : B →ₐ[k] B) (T₀ : IdealTriangulation G p cusp ι)
    (h0 : ∀ a, ρ (φ • T₀) (symmAlgEquiv κ φ T₀ a) = g (ρ T₀ a))
    (T : IdealTriangulation G p cusp ι) (a : T.InnerChekhovFock k κ) :
    ρ (φ • T) (symmAlgEquiv κ φ T a) = g (ρ T a) := by
  have hj : ∀ (U : IdealTriangulation G p cusp ι) (b : U.InnerChekhovFock k κ),
      innerFractionSymmEquiv κ φ U (toFractionField κ U.edgeFormInner b) =
        toFractionField κ (φ • U).edgeFormInner (symmAlgEquiv κ φ U b) :=
    fun U b => FractionField.congr_toFractionField _ b
  have heq : (ρ (φ • T₀)).comp (symmAlgEquiv κ φ T₀).toAlgHom = g.comp (ρ T₀) :=
    AlgHom.ext h0
  have h1 := hρ (φ • T₀) (φ • T) (symmAlgEquiv κ φ T a)
  rw [← hj] at h1
  erw [hΘ.smul_apply φ T₀ T] at h1
  have h2 := h1.of_algEquiv (j' := toFractionField κ T₀.edgeFormInner) (symmAlgEquiv κ φ T₀)
    (innerFractionSymmEquiv κ φ T₀) fun b => (hj T₀ b).symm
  rw [heq] at h2
  exact h2.unique toFractionField_injective ((hρ T₀ T a).algHom_comp g)

end IdealTriangulation

end FareySet
