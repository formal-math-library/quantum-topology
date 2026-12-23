import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteType

/-!
# The stalks of a constant sheaf on the closure of a stratum

## Main result

* `WebsterWilliamson.Weil.finite_of_isConstructibleAlongStrata_closureComplex`: if the sheaf is
  constructible along the strata, then its values are finitely generated.
-/

open CategoryTheory DerivedCategory Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] {R : Type}
  [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- If a constant sheaf on a closed subset is locally constant of finite type near a point of this
subset, then its values are finitely generated. -/
theorem finite_of_isLocallyConstantOfFiniteType [Algebra.IsAlgebraic k F] {S : QuotientStack k}
    {Z : Set (SemiInvariant S)} {m : ℕ} {p : LisseEtale S F} {D : Set (PrimeSpectrum p.ring)}
    (h : Weil.IsLocallyConstantOfFiniteType
      (((toSystem S F R).obj (locallyConstantSheaf F M θ Z)).obj.a.obj (op m)) D)
    {P : PrimeSpectrum p.ring} (hP : P ∈ D) (hPZ : P ∈ (p.toChart m).locus Z) :
    Module.Finite R (M.obj (op m)) := by
  obtain ⟨q, f, hf, ⟨T, rfl⟩, V, hV, h⟩ := h P hP
  have hT : T ∈ (q.toChart m).locus Z :=
    (Chart.comap_mem_locus Z (f := LisseEtale.chartMap f (le_refl m))).1 hPZ
  let φ : LocallyConstant ((q.toChart m).locus Z) (M.obj (op m)) →ₗ[R] M.obj (op m) :=
    { toFun s := s ⟨T, hT⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have : Module.Finite R V := Module.Finite.iff_fg.2 hV
  refine Module.Finite.of_surjective (φ ∘ₗ V.subtype) fun x ↦ ?_
  let K := ((toSystem S F R).obj (locallyConstantSheaf F M θ Z)).obj.a.obj (op m)
  let c : K.obj.obj (op q) :=
    (LocallyConstant.const _ x : LocallyConstant ((q.toChart m).locus Z) (M.obj (op m)))
  obtain ⟨v, hv, -⟩ := h q (𝟙 q) .id c T (by simpa using hP)
  have hv : Weil.VanishesAt K (c - v.1) T := by simpa using hv
  exact ⟨v, (sub_eq_zero.1 ((exists_map_eq_zero_iff M θ Z (p := q.toChart m) _ T).1
    ((vanishesAt_levelSheaf_iff _ _).1 hv) hT)).symm⟩

variable [IsAlgClosure k F] {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- If a constant sheaf on the closure of a stratum is constructible along the strata, then its
values are finitely generated. -/
theorem Weil.finite_of_isConstructibleAlongStrata_closureComplex {S : Finset (Fin w.length)} {a : ℤ}
    (h : IsConstructibleAlongStrata ((closureComplex (k := k) F θ S)⟦a⟧)) (m : ℕᵒᵖ) :
    Module.Finite R (M.obj m) := by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F) θ S
  obtain ⟨i⟩ := nonempty_homology_iso ⟨(shiftFunctor _ a).mapIso
    (e.symm ≪≫ (singlePlusIso (toSystem _ F R)).app _)⟩ rfl
  obtain ⟨P, hP, -⟩ := exists_rationalPoint (k := k) (F := F) (w := w) .univ
  exact finite_of_isLocallyConstantOfFiniteType θ
    ((h (-a) m P.scheme .univ).of_iso ((member m).mapIso i)) (P := P.prime) hP
      fun c ⟨b, _, hc⟩ ↦ hc ▸ (hP b).2 (Finset.mem_univ b)

end WebsterWilliamson
