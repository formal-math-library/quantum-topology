import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.SharedLemmasB.Presemisimple
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ScalarEndomorphisms
import Canon.Lemmas.Semisimple.AdditiveExtension

/-!
# The choices in the Satake category

The Schubert varieties of a connected reductive group at a level are the closures of the orbits of
the arc group, whichever Borel subgroup and maximal torus number them. So the objects of the Satake
category are the same for all of these. The simple objects are the `IC_l`, `l` dominant, whose
endomorphisms are scalars. So there is, the category being semisimple, at most one functor to the
Satake category of another matrix realisation that takes `IC_l` to `IC_l`.

## Main results

* `SatakeTheory.isSatakeSystem_eq`: the Borel subgroup and torus do not matter.
* `SatakeTheory.nonempty_iso_of_isIntersectionCohomologySystem`: the functor is unique.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement

namespace SatakeTheory

section Scalars

open StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {A : StableSystemCat R F} {n : ℕ}

/-- A scalar at a level where a system is stable extends to the scalar on the system. -/
theorem extendHom_smul_id (hA : StableSystem.start A ≤ n) (r : R) :
    extendHom (R := R) hA hA (r • 𝟙 (StableSystem.obj A n)) = r • 𝟙 A :=
  (germ_eq_extendHom hA hA
    (f := r • (⟨fun _ => 𝟙 _, n, fun _ _ _ _ => by simp⟩ : StableSystem.compatibleFamilies R A A))
    fun _ _ _ _ => by simp).symm

end Scalars

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

section Borel

variable {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
  (P' : HopfAlgebra.BorelTorus k H X') (ρ : MatrixRealisation k H)

omit [CharZero k] in
/-- Of two orbits of the arc group with a common point the first lies in the second. -/
theorem arcOrbit_subset_of_mem {l : X →+ ℤ} {l' : X' →+ ℤ}
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (h : y ∈ P.arcOrbit l)
    (h' : y ∈ P'.arcOrbit l') : P.arcOrbit l ⊆ P'.arcOrbit l' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨a', h'⟩ := h'
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 h'
  rintro _ ⟨c, rfl⟩
  refine ⟨c * a⁻¹ * a', loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
  rw [map_mul, map_mul, map_inv, mul_assoc _ _ (P'.loopPoint l'), hb]
  group

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
include hG

/-- An orbit numbered by a cocharacter of one torus is numbered by one of the other. -/
theorem exists_arcOrbit_eq (l : X →+ ℤ) : ∃ l' : X' →+ ℤ, P.arcOrbit l = P'.arcOrbit l' := by
  have h : P.grassmannianPoint l ∈ P.arcOrbit l :=
    ⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩
  obtain ⟨l', ⟨-, h'⟩, -⟩ := P'.existsUnique_mem_arcOrbit hG (P.grassmannianPoint l)
  exact ⟨l', (arcOrbit_subset_of_mem P P' h h').antisymm (arcOrbit_subset_of_mem P' P h' h)⟩

/-- The piece of the Satake category at a level does not depend on the Borel subgroup and torus. -/
theorem isSatakeModule_of_isSatakeModule {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : ρ.IsSatakeModule P N M) : ρ.IsSatakeModule P' N M := by
  classical
  obtain ⟨h1, ⟨S, hS⟩, h3⟩ := h
  choose f hf using exists_arcOrbit_eq P P' hG
  refine ⟨h1, ⟨S.image f, fun V hV => hS V (hV.mono_right ?_)⟩, h3⟩
  refine Set.iUnion₂_subset fun l hl => ?_
  refine Set.Subset.trans (Eq.subset ?_)
    (Set.subset_iUnion₂_of_subset (f l) (Finset.mem_image_of_mem f hl) le_rfl)
  simp only [MatrixRealisation.schubertVariety, MatrixRealisation.schubertPoints, hf]

/-- **The Satake category does not depend on the Borel subgroup and torus.** -/
theorem isSatakeSystem_eq : ρ.IsSatakeSystem P = ρ.IsSatakeSystem P' := by
  ext A
  exact ⟨fun ⟨m, h⟩ => ⟨m, fun n hn => isSatakeModule_of_isSatakeModule P P' ρ hG (h n hn)⟩,
    fun ⟨m, h⟩ => ⟨m, fun n hn => isSatakeModule_of_isSatakeModule P' P ρ hG (h n hn)⟩⟩

end Borel

section Realisation

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H)
include hG

/-- The endomorphisms of `IC_l` are the scalars. -/
theorem exists_eq_smul_id_of_isIntersectionCohomologySystem {l : X →+ ℤ} (hl : P.IsDominant l)
    {A : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P l A) (f : A ⟶ A) :
    ∃ r : k, f = r • 𝟙 A := by
  obtain ⟨N, hN⟩ := hA
  obtain ⟨m, hm⟩ := StableSystemCat.exists_eq_extendHom f.hom
  let n := max (max m N) (StableSystem.start A.obj)
  have hs : StableSystem.start A.obj ≤ n := le_max_right _ _
  obtain ⟨g, hg⟩ := hm n ((le_max_left _ _).trans (le_max_left _ _)) hs hs
  have h := hN n ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨r, rfl⟩ := exists_eq_smul_id_of_isIntermediateExtension
    (ρ.isLocallyClosed_schubertCell P l) (ρ.isIrreducible_schubertCell hG P hl h.1) h.2 g
  exact ⟨r, ObjectProperty.hom_ext _ (hg.trans (extendHom_smul_id hs r))⟩

/-- In a semisimple Satake category every object is a finite direct sum of the objects `IC_l`, which
have scalar endomorphisms and no maps between each other. -/
theorem exists_family_satakeCategory [IsSemisimpleCategory (ρ.SatakeCategory P)] :
    ∃ S : {l // P.IsDominant l} → ρ.SatakeCategory P,
      (∀ l : {l // P.IsDominant l}, ρ.IsIntersectionCohomologySystem P l (S l)) ∧
      HomOrthogonal S ∧
      (∀ l, Function.Bijective (algebraMap k (End (S l)))) ∧
      ∀ A, Nonempty (Semisimple.Decomposition S A) := by
  choose S hS using fun l : {l // P.IsDominant l} =>
    MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ l.2
  have hs l : Simple (S l) :=
    MatrixRealisation.simple_intersectionCohomologySystem hG P ρ l.2 (hS l)
  have hiso l m (e : Nonempty (S l ≅ S m)) : l = m := Subtype.ext
    ((MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ l.2 m.2 (hS l)
      (hS m)).1 e)
  refine ⟨S, hS, fun l m hlm => ⟨fun f g => ?_⟩, fun l => ⟨?_, fun f => ?_⟩, fun A => ?_⟩
  · have h (f : S l ⟶ S m) : f = 0 := by_contra fun hf =>
      have := SharedLemmasB.isIso_of_ne_zero (hs l) (hs m) hf
      hlm (hiso l m ⟨asIso f⟩)
    rw [h f, h g]
  · have := hs l
    have : Nontrivial (End (S l)) := ⟨⟨𝟙 _, 0, id_nonzero (S l)⟩⟩
    exact (algebraMap k (End (S l))).injective
  · obtain ⟨r, hr⟩ := exists_eq_smul_id_of_isIntersectionCohomologySystem P hG ρ l.2 (hS l) f
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).trans hr.symm⟩
  · obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
    choose l hl hTl using fun j =>
      have := hT j
      MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ (T j)
    have i (j : Fin n) : S ⟨l j, hl j⟩ ≅ T j :=
      ((MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ (hl j) (hl j)
        (hS ⟨l j, hl j⟩) (hTl j)).2 rfl).some
    refine ⟨{ n := n
              idx := fun j => ⟨l j, hl j⟩
              ι := fun j => (i j).hom ≫ b.ι j ≫ e.hom
              π := fun j => e.inv ≫ b.π j ≫ (i j).inv
              ι_π := fun j => by simp
              ι_π_ne := fun j j' h => by simp [reassoc_of% b.ι_π, dif_neg h]
              total := ?_ }⟩
    have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

variable {ρ} in
/-- **Such a functor is unique**: linear functors that take `IC_l` to `IC_l` are isomorphic. -/
theorem nonempty_iso_of_isIntersectionCohomologySystem [IsSemisimpleCategory (ρ.SatakeCategory P)]
    {σ : MatrixRealisation k H} (F F' : ρ.SatakeCategory P ⥤ σ.SatakeCategory P)
    [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k]
    (h : ∀ l A, P.IsDominant l → ρ.IsIntersectionCohomologySystem P l A →
      σ.IsIntersectionCohomologySystem P l (F.obj A) ∧
        σ.IsIntersectionCohomologySystem P l (F'.obj A)) : Nonempty (F ≅ F') := by
  obtain ⟨S, hS, oS, bS, dS⟩ := exists_family_satakeCategory P hG ρ
  have e l : F.obj (S l) ≅ F'.obj (S l) :=
    ((MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P σ l.2 l.2
      (h _ _ l.2 (hS l)).1 (h _ _ l.2 (hS l)).2).2 rfl).some
  obtain ⟨τ, -⟩ := Semisimple.exists_natIso_of_additive dS F F' e fun {l m} u => by
    by_cases hlm : l = m
    · subst hlm
      obtain ⟨r, rfl⟩ := (bS l).2 u
      rw [Algebra.algebraMap_eq_smul_one, Functor.map_smul, Functor.map_smul]
      simp [End.one_def]
    · simp [oS.eq_zero hlm u]
  exact ⟨τ⟩

end Realisation

end SatakeTheory

end
