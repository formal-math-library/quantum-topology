/-
The trace of the category of the connections of a graph to itself: cyclic and non-degenerate.
-/
import Canon.Lemmas.Subfactor.Connection.Category
import Canon.Lemmas.Sector.TraceFamily

/-!
# The trace of the category of connections

The endomorphisms of a connection of a graph `K` to itself, in the category of the connections,
have a trace: the trace of the sector functor with respect to the trace of the string algebra.
It is cyclic, and it is non-degenerate because the sectors of connections are star sectors and
the trace of the string algebra is positive and faithful.

## Main definitions and results

* `Subfactor.Connection.isStar_toSect`: the sector of a connection is a star sector.
* `Subfactor.ConnCat.trace K γ`: the trace of the endomorphisms of the connection `γ`.
* `Subfactor.ConnCat.trace_comp_comm`: the trace is cyclic.
* `Subfactor.ConnCat.exists_trace_comp_ne_zero`: the trace is non-degenerate.
-/

open CategoryTheory Matrix

namespace Subfactor

namespace Connection

variable {K : StringGraph}

/-- The sector of a connection of a graph to itself is a star sector of the string algebra. -/
theorem isStar_toSect (γ : Connection K K) : γ.toSect.IsStar :=
  fun x => γ.sector_star x

end Connection

variable (K : StringGraph)

/-- The trace of an endomorphism of a connection: the sum of the traces of the diagonal entries
of its matrix over the string algebra, the trace of the sector functor with respect to the trace
of the string algebra. -/
noncomputable def ConnCat.trace (γ : ConnCat K) : (γ ⟶ γ) →ₗ[ℂ] ℂ :=
  Sect.functorTrace K.tr (ConnCat.toSect K) γ

/-- The trace is cyclic. -/
theorem ConnCat.trace_comp_comm {γ γ' : ConnCat K} (f : γ ⟶ γ') (g : γ' ⟶ γ) :
    ConnCat.trace K γ (f ≫ g) = ConnCat.trace K γ' (g ≫ f) :=
  Sect.functorTrace_comp_comm K.tr (ConnCat.toSect K) K.tr_mul_comm f g

/-- The trace is non-degenerate: for a non-zero morphism `f` there is a morphism `g` in the
opposite direction with a non-zero trace of `f ≫ g`, the morphism whose matrix over the string
algebra is the conjugate transpose of the matrix of `f`. -/
theorem ConnCat.exists_trace_comp_ne_zero {γ γ' : ConnCat K} (f : γ ⟶ γ') (hf : f ≠ 0) :
    ∃ g : γ' ⟶ γ, ConnCat.trace K γ (f ≫ g) ≠ 0 :=
  Sect.exists_functorTrace_comp_ne_zero K.tr (ConnCat.toSect K)
    (fun γ => Connection.isStar_toSect γ) K.tr_star_mul_self_nonneg
    K.eq_zero_of_tr_star_mul_self f hf

end Subfactor
