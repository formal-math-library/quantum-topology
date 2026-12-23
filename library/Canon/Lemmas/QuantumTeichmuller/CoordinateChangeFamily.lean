import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.InnerCoordinateChange

/-!
# The family of Chekhov–Fock coordinate changes: existence and uniqueness

For the ideal triangulations of a surface with edges indexed by a finite type, over a
commutative domain `R` with a unit `κ`, there is exactly one family of Chekhov–Fock coordinate
changes in the sense of `FareySet.IdealTriangulation.IsCoordinateChange`.  This is the theorem of
Chekhov–Fock, Kashaev and Liu, in the form in which definitions can use it: the quantum
Teichmüller space is glued from the fraction algebras of the triangulations along this family.

## Main results

* `FareySet.IdealTriangulation.exists_isCoordinateChange`: a family exists.
* `FareySet.IdealTriangulation.IsCoordinateChange.unique`: two families are equal.
* `FareySet.IdealTriangulation.IsCoordinateChange.apply_apply`,
  `FareySet.IdealTriangulation.IsCoordinateChange.symm_eq`: the coordinate change back is the
  inverse.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ Θ' : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

variable (G p cusp ι R κ) in
/-- A family of Chekhov–Fock coordinate changes exists for the triangulations of every surface
with edges indexed by a finite type, over every commutative domain and for every unit `κ`. -/
theorem exists_isCoordinateChange :
    ∃ Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ, IsCoordinateChange κ Θ := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  swap
  · exact ⟨fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim,
      fun T => (hne ⟨T⟩).elim, fun T => (hne ⟨T⟩).elim⟩
  obtain ⟨T₁⟩ := hne
  have := T₁.isFareyAction
  obtain ⟨Θ, ⟨h1, h2, h3⟩, -⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R) κ
  exact ⟨Θ, isCoordinateChange_of_innerFlipHom κ Θ h1 h2 h3⟩

/-- Going to another triangulation and back by a family of coordinate changes is the identity. -/
theorem IsCoordinateChange.apply_apply (hΘ : IsCoordinateChange κ Θ)
    (T T' : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ) :
    Θ T T' (Θ T' T x) = x :=
  (hΘ.2.1 T T' T x).symm.trans (hΘ.1 T x)

/-- In a family of coordinate changes, the coordinate change from `T` to `T'` is the inverse of
the one from `T'` to `T`. -/
theorem IsCoordinateChange.symm_eq (hΘ : IsCoordinateChange κ Θ)
    (T T' : IdealTriangulation G p cusp ι) : (Θ T T').symm = Θ T' T := by
  ext x
  apply (Θ T T').injective
  rw [AlgEquiv.apply_symm_apply, hΘ.apply_apply]

/-- Two families of coordinate changes agree on every diagonal exchange: the formulas determine
the isomorphism. -/
theorem IsCoordinateChange.eq_of_isFlip (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') {T T' : IdealTriangulation G p cusp ι} {i : ι}
    (hf : T.IsFlip T' i) : Θ T T' = Θ' T T' := by
  have := T.isFareyAction
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  obtain ⟨a1, a2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  obtain ⟨b1, b2⟩ := hΘ'.2.2.2 T T' i hi hi' hf
  have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
  have key : (Θ T T' : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      (Θ' T T' : T'.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) := by
    refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
    rintro ⟨h, hh'⟩
    change Θ T T' (T'.innerFractionGen κ h hh') = Θ' T T' (T'.innerFractionGen κ h hh')
    by_cases hne : h = i
    · subst hne
      rw [a1, b1]
    · have hh : T.IsInnerEdge h := (hf.isInnerEdge_iff h).2 hh'
      obtain ⟨a3, a4, a5, a6⟩ := a2 h hh hh' hne
      obtain ⟨b3, b4, b5, b6⟩ := b2 h hh hh' hne
      rcases lt_trichotomy 0 (T.adjacency h i) with h0 | h0 | h0
      · rw [a3 h0, b3 h0]
      · by_cases hc : T.cornerCount i h = 0
        · rw [a5 h0.symm hc, b5 h0.symm hc]
        · rw [a6 h0.symm hc, b6 h0.symm hc]
      · rw [a4 h0, b4 h0]
  exact AlgEquiv.coe_toAlgHom_injective key

/-- Two families of coordinate changes agree on every re-indexing: the values on the generators
determine the isomorphism. -/
theorem IsCoordinateChange.eq_reindex (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    Θ T (T.reindex α) = Θ' T (T.reindex α) := by
  have : Fintype {i : ι // (T.reindex α).IsInnerEdge i} := Fintype.ofFinite _
  have key : (Θ T (T.reindex α) :
      (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      (Θ' T (T.reindex α) :
        (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) := by
    refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
    rintro ⟨h, hh'⟩
    have hh : T.IsInnerEdge (α h) := (isInnerEdge_reindex_iff T α h).1 hh'
    exact (hΘ.2.2.1 T α h hh hh').trans (hΘ'.2.2.1 T α h hh hh').symm
  exact AlgEquiv.coe_toAlgHom_injective key

/-- **Uniqueness of the coordinate changes.** Two families of Chekhov–Fock coordinate changes
are equal, because the diagonal exchanges and the re-indexings lead from any triangulation to
any other. -/
theorem IsCoordinateChange.unique (hΘ : IsCoordinateChange κ Θ)
    (hΘ' : IsCoordinateChange κ Θ') : Θ = Θ' := by
  by_cases hne : Nonempty (IdealTriangulation G p cusp ι)
  swap
  · funext T
    exact (hne ⟨T⟩).elim
  obtain ⟨T₁⟩ := hne
  have := T₁.isFareyAction
  obtain ⟨Θ₀, ⟨c1, c2, c3⟩, huniq⟩ :=
    existsUnique_innerCoordinateChange (G := G) (p := p) (cusp := cusp) (ι := ι) (R := R) κ
  have h0 : IsCoordinateChange κ Θ₀ := isCoordinateChange_of_innerFlipHom κ Θ₀ c1 c2 c3
  have key : ∀ Ψ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ,
      IsCoordinateChange κ Ψ → Ψ = Θ₀ := by
    intro Ψ hΨ
    refine huniq Ψ ⟨fun T T' T'' x => (hΨ.2.1 T T' T'' x).symm, fun T T' i h x => ?_,
      fun T α x => ?_⟩
    · rw [hΨ.eq_of_isFlip h0 h]
      exact c2 T T' i h x
    · rw [hΨ.eq_reindex h0 T α]
      exact c3 T α x
  rw [key Θ hΘ, key Θ' hΘ']

end IdealTriangulation

end FareySet
