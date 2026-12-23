import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Dilatation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Scaling
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete

/-!
# The lattice of the integral core in one leg

For a family `e` of elements of `U_ℏ` indexed as the PBW monomials, the lattice of the integral
core in one leg is spanned over the ring of the integral core by the `√(q; q)_J • e J`. It is
closed under products when both the lattice of `e` and that of `(q; q)_J • e J` over `ℤ[v, v⁻¹]`
are; for the integral PBW basis these are Lusztig's and De Concini–Procesi's integral forms.

## Main definitions

* `Canon.FormalQuantumGroup.integralSpan`, `scaledSpan`: the two lattices of a family in `U_ℏ`.
* `Canon.FormalQuantumGroup.legLattice`: the lattice of the integral core in one leg.

## Main results

* `Canon.FormalQuantumGroup.legLattice_mul_mem`: stability under products.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) {w : List I}

/-- The span over `ℤ[v, v⁻¹]` of a family in `U_ℏ`. -/
def integralSpan (e : PBWIndex w → FormalQuantumGroup D.a d) :
    Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range e)

/-- The span over `ℤ[v, v⁻¹]` of a family in `U_ℏ` scaled by the factors `(q; q)_J`. -/
def scaledSpan (e : PBWIndex w → FormalQuantumGroup D.a d) :
    Submodule ↥formalParameterHom.range (FormalQuantumGroup D.a d) :=
  Submodule.span _ (Set.range fun J ↦ formalParameterHom (pbwScale D J) • e J)

/-- The lattice of the integral core in `U_√ℏ`. -/
def legLattice (e : PBWIndex w → FormalQuantumGroup D.a d) :
    Submodule ↥rootCyclotomicRing (RootPower D.a d 1) :=
  dilatation (fun J ↦ rootLeg D.a d 0 (e J)) (pbwScaleRoot D)

variable {D d}

omit [Fintype I] [DecidableEq I] in
/-- The inclusion carries spans over `ℤ[v, v⁻¹]` to spans. -/
theorem rootLeg_mem_parameterSpan {ι : Type*} {f : ι → FormalQuantumGroup D.a d}
    {x : FormalQuantumGroup D.a d}
    (hx : x ∈ Submodule.span ↥formalParameterHom.range (Set.range f)) :
    rootLeg D.a d (0 : Fin 1) x ∈ parameterSpan fun i ↦ rootLeg D.a d (0 : Fin 1) (f i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy =>
    obtain ⟨_, c, rfl⟩ := r
    rw [Subring.smul_def, rootLeg_smul]
    exact Submodule.smul_mem _ (⟨parameterHom c, c, rfl⟩ : ↥parameterHom.range) hy

variable {e : PBWIndex w → FormalQuantumGroup D.a d}

omit [DecidableEq I] in
/-- An element of `U_ℏ` that stays in the scaled span when multiplied by a factor gives, times a
square root of that factor, an element of the lattice. -/
theorem smul_rootLeg_mem_legLattice
    (he : LinearIndependent (PowerSeries ℂ) fun J ↦ rootLeg D.a d (0 : Fin 1) (e J))
    {x : FormalQuantumGroup D.a d} {a : ℤ[T;T⁻¹]} {s : PowerSeries ℂ}
    (hs : s ^ 2 = parameterHom a) (h1 : x ∈ integralSpan D d e)
    (h2 : formalParameterHom a • x ∈ scaledSpan D d e) :
    s • rootLeg D.a d (0 : Fin 1) x ∈ legLattice D d e := by
  refine smul_mem_dilatation_of_mem he (pbwScale_ne_zero D) (pbwScaleRoot_sq D) hs
    (rootLeg_mem_parameterSpan h1) ?_
  have := rootLeg_mem_parameterSpan h2
  simp only [rootLeg_smul] at this
  exact this

omit [DecidableEq I] in
/-- The lattice is closed under products when both spans are. -/
theorem legLattice_mul_mem
    (he : LinearIndependent (PowerSeries ℂ) fun J ↦ rootLeg D.a d (0 : Fin 1) (e J))
    (h1 : ∀ J K, e J * e K ∈ integralSpan D d e)
    (h2 : ∀ J K, formalParameterHom (pbwScale D J * pbwScale D K) • (e J * e K) ∈
      scaledSpan D d e)
    {x y : RootPower D.a d 1} (hx : x ∈ legLattice D d e) (hy : y ∈ legLattice D d e) :
    x * y ∈ legLattice D d e := by
  refine map₂_mem_dilatation (LinearMap.mul (PowerSeries ℂ) (RootPower D.a d 1)) he
    (pbwScale_ne_zero D) (pbwScaleRoot_sq D) (pbwScaleRoot_sq D) (pbwScaleRoot_sq D)
    (fun J K ↦ ?_) (fun J K ↦ ?_) hx hy
  · simpa using rootLeg_mem_parameterSpan (h1 J K)
  · have := rootLeg_mem_parameterSpan (h2 J K)
    simp only [rootLeg_smul, map_mul] at this
    simpa [parameterHom] using this

end Canon.FormalQuantumGroup

end
