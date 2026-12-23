import Canon.Lemmas.LanglandsStatement.SupportedExtUniv
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.CompactDeRham.Point

/-!
# Values of the cohomology of a closed subset

The cohomology of the point is the field in degree zero and nothing in the other degrees. On a
smooth proper variety whose parts have dimension at most `d` the cohomology of a closed subset
vanishes above degree `2 d`, and in dimension `n` the top de Rham cohomology `Ext^{2n}(O_n, O_n)`
injects into the cohomology of degree `2 n` of the whole variety.

## Main results

* `SatakeTheory.nonempty_linearEquiv_closedCohomology_point`: `H^0` of the point is `k`.
* `SatakeTheory.subsingleton_closedCohomology_point`: the point has no other cohomology.
* `SatakeTheory.subsingleton_closedCohomology_of_lt`: nothing above twice the dimension.
* `SatakeTheory.exists_injective_closedCohomology_univ`: the top degree is twice the dimension.
-/

universe u

open CategoryTheory Abelian Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section Variety

variable (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- Maps on extensions into a zero object are zero. -/
theorem subsingleton_equivariant_of_isZero {O M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hO : IsZero O) {Z : Set X.left} (hZ : IsLocallyClosed Z) (n : ℕ) (j : ℤ) :
    Subsingleton ((SupportDual.equivariantFunctor (R := differentialOperatorSheaf X) k O hZ n j).obj M) :=
  ⟨fun φ ψ => Subtype.ext (LinearMap.ext fun b => by
    obtain rfl : b = 0 := funext fun m => by
      rw [← Ext.comp_mk₀_id (b m), hO.eq_of_src (𝟙 O) 0]
      simp
    exact (map_zero _).trans (map_zero _).symm)⟩

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- **Above twice the dimension a closed subset has no cohomology.** -/
theorem subsingleton_closedCohomology_of_lt {d : ℕ}
    (hd : ∀ n, d < n → IsZero (structureModuleOfDim X n)) {Z : Set X.left} (hZ : IsClosed Z)
    {a : ℕ} (ha : 2 * d < a) : Subsingleton (Paired.closedCohomology X hZ a) := by
  refine ⟨fun φ ψ => funext fun n => ?_⟩
  by_cases hn : d < n
  · exact (subsingleton_equivariant_of_isZero X (hd n hn) hZ.isLocallyClosed n _).elim _ _
  · refine Subtype.ext (LinearMap.ext fun b => ?_)
    obtain rfl : b = 0 := funext fun m => by
      have := m.2
      omega
    exact (map_zero _).trans (map_zero _).symm

/-- The extensions of degree `2 n` of the part of dimension `n` by itself give classes of degree
`2 n` of the whole variety. -/
def topClass (n : ℕ) : IntExt (structureModuleOfDim X n) (structureModuleOfDim X n)
      ((n : ℤ) + (((2 * n : ℕ) : ℤ) - n)) →ₗ[k]
    Paired.closedCohomology X (isClosed_univ (X := X.left)) (2 * n) :=
  (LinearMap.single k (fun p : ℕ => ((SupportDual.equivariantFunctor
      (R := differentialOperatorSheaf X) k (structureModuleOfDim X p)
      (isClosed_univ (X := X.left)).isLocallyClosed p (((2 * n : ℕ) : ℤ) - p)).obj
        (structureModuleOfDim X p) : Type u)) n).comp
    ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X)
      (structureModuleOfDim X n) (isClosed_univ (X := X.left)) n (((2 * n : ℕ) : ℤ) - n)).app
        (structureModuleOfDim X n)).hom

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- **The top degree of the whole variety is twice the dimension**: the top de Rham cohomology
injects into it. -/
theorem exists_injective_closedCohomology_univ (n : ℕ) :
    ∃ f : Ext (structureModuleOfDim X n) (structureModuleOfDim X n) (2 * n) →ₗ[k]
      Paired.closedCohomology X (isClosed_univ (X := X.left)) (2 * n), Function.Injective f := by
  let O := structureModuleOfDim X n
  let E := intExtEquiv (k := k) O O (i := (n : ℤ) + (((2 * n : ℕ) : ℤ) - n)) (m := 2 * n)
    (by omega)
  refine ⟨(topClass X n).comp E.symm.toLinearMap, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have : IsIso (restrictToClosed O (isClosed_univ (X := X.left))) :=
    isIso_restrictToClosed_univ O
  let r := restrictToClosed O (isClosed_univ (X := X.left))
  let b : IntExt ((extendByZero (R := differentialOperatorSheaf X)
      (isClosed_univ (X := X.left)).isLocallyClosed).obj O) O
      ((n : ℤ) - (((2 * n : ℕ) : ℤ) - n)) :=
    (intExtEquiv (k := k) _ _ (m := 0) (by omega)).symm (Ext.mk₀ (inv r))
  have h0 : IntExt.comp (k := k) O O ((n : ℤ) + (((2 * n : ℕ) : ℤ) - n))
      ((n : ℤ) - (((2 * n : ℕ) : ℤ) - n)) (2 * n) (by omega) (E.symm x)
        (IntExt.precomp (k := k) r O _ b) = 0 := by
    have h1 : ((SupportDual.equivariantOfExt (k := k) (R := differentialOperatorSheaf X) O
        (isClosed_univ (X := X.left)) n (((2 * n : ℕ) : ℤ) - n)).app O).hom (E.symm x) = 0 :=
      (Pi.single_eq_same (M := fun p : ℕ => ((SupportDual.equivariantFunctor
        (R := differentialOperatorSheaf X) k (structureModuleOfDim X p)
        (isClosed_univ (X := X.left)).isLocallyClosed p (((2 * n : ℕ) : ℤ) - p)).obj
          (structureModuleOfDim X p) : Type u)) n _).symm.trans (congrFun hx n)
    exact LinearMap.congr_fun (congrArg Subtype.val h1) b
  have key : ∀ {p q : ℤ} (hp : ((2 * n : ℕ) : ℤ) = p) (hq : ((0 : ℕ) : ℤ) = q)
      (h : p + q = (2 * n : ℕ)) (α : IntExt O O p) (β : IntExt O O q),
      IntExt.comp (k := k) O O p q (2 * n) h α β =
        (α ⟨2 * n, hp⟩).comp (β ⟨0, hq⟩) (add_zero _) := by
    intro p q hp hq h α β
    subst hp hq
    exact intExt_comp_apply O O (2 * n) 0 (2 * n) h α β
  rw [key (by omega) (by omega)] at h0
  have hE : E.symm x ⟨2 * n, by omega⟩ = x := E.apply_symm_apply x
  have hb : b ⟨0, by omega⟩ = Ext.mk₀ (inv r) :=
    (intExtEquiv (k := k) _ _ (m := 0) (by omega)).apply_symm_apply _
  change (E.symm x ⟨2 * n, _⟩).comp ((Ext.mk₀ r).comp (b ⟨0, _⟩) (zero_add 0)) _ = 0 at h0
  rw [hE, hb, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id] at h0
  exact h0

end Variety

local instance : SmoothOfRelativeDimension 0 (Point.point k).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))

local instance : Smooth (Point.point k).hom := inferInstanceAs (Smooth (𝟙 _))

local instance : IsProper (Point.point k).hom := inferInstanceAs (IsProper (𝟙 _))

omit [CharZero k] in
/-- **The point has no cohomology in positive degrees.** -/
theorem subsingleton_closedCohomology_point {Z : Set (Point.point k).left} (hZ : IsClosed Z)
    {a : ℕ} (ha : a ≠ 0) : Subsingleton (Paired.closedCohomology (Point.point k) hZ a) :=
  subsingleton_closedCohomology_of_lt (Point.point k) (d := 0)
    (fun _ hn => isZero_structureModuleOfDim (by omega)) hZ (by omega)

omit [CharZero k] in
/-- **The cohomology of degree zero of the point is the field.** -/
theorem nonempty_linearEquiv_closedCohomology_point {Z : Set (Point.point k).left} (hZ : IsClosed Z)
    (hZu : Z = Set.univ) : Nonempty (Paired.closedCohomology (Point.point k) hZ 0 ≃ₗ[k] k) := by
  obtain ⟨τ, hτ⟩ := exists_perfect_of_line _ (bijective_smul_mk₀_id (k := k))
  let O := structureModuleOfDim (Point.point k) 0
  let e : ℤ := ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)
  have hbij := bijective_equivariantOfExt_univ hZ hZu τ hτ (hτ 0 0 rfl).1
    (fun i hi => subsingleton_ext (by omega)) (fun i hi => subsingleton_ext (by omega)) e
  let C := fun n : ℕ => ((SupportDual.equivariantFunctor
    (R := differentialOperatorSheaf (Point.point k)) k (structureModuleOfDim (Point.point k) n)
    hZ.isLocallyClosed n (((0 : ℕ) : ℤ) - n)).obj (structureModuleOfDim (Point.point k) n) : Type u)
  have hproj : Function.Bijective (LinearMap.proj (R := k) (φ := C) 0) := by
    refine ⟨fun a b h => funext fun n => ?_, Function.surjective_eval (β := C) 0⟩
    obtain rfl | hn := eq_or_ne n 0
    · exact h
    · exact (subsingleton_equivariant_of_isZero (Point.point k)
        (isZero_structureModuleOfDim (k := k) hn) hZ.isLocallyClosed n _).elim _ _
  have hO : Function.Bijective fun c : k => c • 𝟙 O := by
    have h := (Ext.mk₀_bijective O O).1
    refine ⟨fun c c' hc => (bijective_smul_mk₀_id (k := k)).1 ?_, fun f => ?_⟩
    · simpa only [Ext.mk₀_smul] using congrArg Ext.mk₀ hc
    · obtain ⟨c, hc⟩ := (bijective_smul_mk₀_id (k := k)).2 (Ext.mk₀ f)
      exact ⟨c, h (by simpa only [Ext.mk₀_smul] using hc)⟩
  obtain ⟨l⟩ := nonempty_linearEquiv_intExt_of_line (k := k) (Iso.refl O)
    (i := ((0 : ℕ) : ℤ) + e) (by simp [e]) hO
  exact ⟨((LinearEquiv.ofBijective _ hproj).trans (LinearEquiv.ofBijective _ hbij).symm).trans l⟩

end SatakeTheory

end
