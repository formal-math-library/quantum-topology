import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ZeroPartsExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.EmptyVertex

/-!
# The part where functions are invertible

The restrictions of a sheaf to the common zeros of some of finitely many functions form a cube. The
cycles of degree zero of its complex are the sections that vanish on the zeros of each function.
They are supported on the part where all functions are invertible, and there they are all sections.
So their extensions are the extensions on that part.

## Main definitions

* `StatementNotions.WebsterWilliamson.cyclesVertex`: the cycles of degree zero of the complex of a
  cube, as part of the first vertex.
* `StatementNotions.WebsterWilliamson.toCubeCycles`: the values of a functor on the first vertex, as
  values on the cycles.

## Main results

* `WebsterWilliamson.QuotientStack.isSupportedOn_cubeCycles`: the support of the cycles.
* `WebsterWilliamson.QuotientStack.bijective_extPull_toCubeCycles`: the extensions of the cycles.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Cube

variable {A : Type u} [Category.{v} A] [Abelian A] [HasFiniteBiproducts A] {N : ℕ}
  (P : Finset (Fin N) ⥤ A)

theorem card_empty_layer : ((∅ : Finset (Fin N)).card : ℤ) = (0 : ℕ) := rfl

theorem vertexOut_vertexIn_empty :
    vertexOut P card_empty_layer ≫ vertexIn P card_empty_layer = 𝟙 _ := by
  refine .trans ?_ (sum_vertexOut_vertexIn P)
  refine (Finset.sum_eq_single_of_mem (f := fun B : Layer N (0 : ℕ) ↦ vertexOut P B.2 ≫
    vertexIn P B.2) ⟨∅, rfl⟩ (Finset.mem_univ _) fun B _ h ↦ (h (Subtype.ext ?_)).elim).symm
  exact Finset.card_eq_zero.1 (Nat.cast_inj.1 B.2)

theorem vertexIn_d_vertexOut_empty {i : Fin N} (hi : ((insert i ∅ : Finset _).card : ℤ) = (1 : ℕ)) :
    vertexIn P card_empty_layer ≫ (cubeComplex.obj P).d (0 : ℕ) (1 : ℕ) ≫ vertexOut P hi =
      P.map (homOfLE (Finset.subset_insert i ∅)) := by
  rw [← Category.assoc, vertexIn_d P (c' := (1 : ℕ)) (by simp), Preadditive.sum_comp]
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun s _ hs ↦ ?_).trans ?_
  · rw [dif_pos (Finset.notMem_empty s), Preadditive.zsmul_comp, Category.assoc]
    have h := vertexIn_vertexOut_ne P (B := ⟨insert s ∅, by simp⟩) (B' := ⟨insert i ∅, hi⟩)
      fun h ↦ hs (by simpa using h)
    exact (congrArg (edgeSign s ∅ • P.map _ ≫ ·) h).trans
      ((congrArg _ comp_zero).trans (smul_zero _))
  · rw [dif_pos (Finset.notMem_empty i), Preadditive.zsmul_comp, Category.assoc,
      vertexIn_vertexOut, Category.comp_id]
    exact one_zsmul _

/-- The cycles of degree zero of the complex of a cube. -/
abbrev cubeCycles : A := (cubeComplex.obj P).cycles (0 : ℕ)

/-- The cycles of degree zero of the complex of a cube, as part of the first vertex. -/
def cyclesVertex : cubeCycles P ⟶ P.obj ∅ := toEmptyVertex.app P

instance : Mono (cyclesVertex P) :=
  have : IsIso (vertexOut P card_empty_layer) :=
    ⟨_, vertexOut_vertexIn_empty P, vertexIn_vertexOut P _⟩
  mono_comp ((cubeComplex.obj P).iCycles (0 : ℕ)) (vertexOut P card_empty_layer)

/-- The edges from the first vertex of a cube vanish on the cycles of degree zero. -/
theorem cyclesVertex_map (i : Fin N) :
    cyclesVertex P ≫ P.map (homOfLE (Finset.subset_insert i ∅)) = 0 := by
  have h : cyclesVertex P ≫ vertexIn P card_empty_layer =
      (cubeComplex.obj P).iCycles (0 : ℕ) := (Category.assoc _ _ _).trans
    ((congrArg _ (vertexOut_vertexIn_empty P)).trans (Category.comp_id _))
  rw [← vertexIn_d_vertexOut_empty P (by simp), ← Category.assoc, h, ← Category.assoc,
    HomologicalComplex.iCycles_d, zero_comp]

variable {B : Type u'} [Category.{v'} B] {G : A ⥤ B}

theorem isIso_map_cyclesVertex [Abelian B] [G.Additive] [PreservesFiniteLimits G]
    (h : ∀ i, IsZero (G.obj (P.obj {i}))) : IsIso (G.map (cyclesVertex P)) :=
  isIso_map_toEmptyVertex G P h

variable {X : A} (s : X ⟶ P.obj ∅) (h : IsIso (G.map (cyclesVertex P)))

/-- The values of a functor on the first vertex of a cube, as values on the cycles of degree zero
of the complex. -/
def toCubeCycles : G.obj X ⟶ G.obj (cubeCycles P) := G.map s ≫ inv (G.map (cyclesVertex P))

theorem toCubeCycles_cyclesVertex : toCubeCycles P s h ≫ G.map (cyclesVertex P) = G.map s := by
  rw [toCubeCycles, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem isIso_toCubeCycles (hs : IsIso s) : IsIso (toCubeCycles P s h) := IsIso.comp_isIso

end Cube

/-- Bijective maps have bijective base changes. -/
theorem bijective_baseChange {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {f : M →ₗ[R] M'}
    (hf : Function.Bijective f) : Function.Bijective (f.baseChange K) :=
  ((LinearEquiv.ofBijective f hf).baseChange R K _ _).bijective

/-- Let an exact functor be bijective on the extensions of an object. Then these are the extensions
of every object that is isomorphic to the value of the functor. -/
theorem bijective_extPull {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
    [Abelian B] {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {R : Type} [CommRing R] [Linear R A] [Linear R B] [G.Linear R] [HasExt.{w} A] [HasExt.{w'} B]
    {K : Type} [Field K] [Algebra R K] {X L : A} {X' L' : B} {n : ℕ}
    (h : Function.Bijective (G.mapExtAddHom X L n)) (e : G.obj L ≅ L') {g : X' ⟶ G.obj X}
    (hg : IsIso g) : Function.Bijective (extPull G R K (Ext.mk₀ e.hom) g (add_zero n)) := by
  have h' : extPull G R K (Ext.mk₀ e.hom) g (add_zero n) =
      (extMap R G (asIso g).symm e n).baseChange K := by
    rw [extMap, extCongr, LinearMap.baseChange_comp]
    exact congrArg (· ∘ₗ _) (LinearMap.baseChange_comp _ _).symm
  rw [h']
  exact bijective_baseChange ⟨(injective_extMap_iff R _).2 h.1, (surjective_extMap_iff R _).2 h.2⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.QuotientStack

open Chart

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {S U : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {N : ℕ} {t : Fin N → SemiInvariant S}
  {X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}

/-- Without functions, the restriction to the common zeros is the sheaf. -/
instance isIso_toClosedPart_empty :
    IsIso (toClosedPart (noCommonZero_of_hom (F := F) (t := t) (I := ∅)) X) := by
  have h (q : Chart S F) (hq : noCommonZero F t ∅ q) : (⊥ : Sieve q) ∈ etaleTopology S F q :=
    fun P ↦ (P.2.ne_top (top_le_iff.1 (hq.ge.trans (by simp)))).elim
  have h' : IsOpenQuotient (noCommonZero_of_hom (F := F) (t := t) (I := ∅)) (𝟙 X) := .of_isIso h _
  have : IsIso (toClosedPart noCommonZero_of_hom X ≫ h'.closedPartIso.hom) := by
    rw [h'.toClosedPart_closedPartIso_hom]
    infer_instance
  exact IsIso.of_isIso_comp_right _ h'.closedPartIso.hom

/-- The restriction of the sheaf to the zeros of one function. -/
theorem isOpenQuotient_zeroParts_map (i : Fin N) :
    IsOpenQuotient (noCommonZero_of_hom (F := F) (t := t) (I := insert i ∅))
      (((zeroParts F R t).flip.obj X).map (homOfLE (Finset.subset_insert i ∅))) :=
  (congrArg (IsOpenQuotient _) ((IsIso.inv_comp_eq _).2
    (toClosedPart_zeroParts_map (homOfLE (Finset.subset_insert i ∅)) X).symm)).mp
      ((isOpenQuotient_toClosedPart (noCommonZero_of_hom (t := t) (I := insert i ∅)) X).iso_comp
        (inv (toClosedPart (noCommonZero_of_hom (t := t) (I := ∅)) X)))

variable {φ : Map U S} (hφ : φ.IsSmooth)
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ Set.range φ.onPoints ↔ ∀ i, IsUnit ((t i).value x))

include hU in
/-- The sections that vanish on the zeros of each function are supported where all functions are
invertible. -/
theorem isSupportedOn_cubeCycles : IsSupportedOn φ (cubeCycles ((zeroParts F R t).flip.obj X)) := by
  let P := (zeroParts F R t).flip.obj X
  intro q x Q
  by_cases hQ : ∃ i, (t i).value q.point ∈ Q.asIdeal
  · obtain ⟨i, hi⟩ := hQ
    obtain ⟨q', f, h, hf, hQ⟩ := ((isOpenQuotient_zeroParts_map i).app_eq_zero_iff
      ((cyclesVertex P).hom.app (op q) x)).1
        (ConcreteCategory.congr_hom (congr(($(cyclesVertex_map P i)).hom.app (op q))) x) Q
    have h₂ : (P.obj ∅).obj.map f.op ((cyclesVertex P).hom.app (op q) x) = 0 := by
      refine h.resolve_left fun h ↦ ?_
      obtain ⟨Q, rfl⟩ := hQ
      refine Q.2.ne_top (top_le_iff.1 (h.ge.trans (Ideal.span_le.2 ?_)))
      rintro _ ⟨j, hj, rfl⟩
      obtain rfl : j = i := by simpa using hj
      exact Ideal.mem_of_dvd _ (Chart.associated_value (t j) f).dvd hi
    refine ⟨q', f, hf, hQ, .inr ?_⟩
    have := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q')).map_mono (cyclesVertex P)
    refine (ModuleCat.mono_iff_injective ((cyclesVertex P).hom.app (op q'))).1 this ?_
    exact (ConcreteCategory.congr_hom ((cyclesVertex P).hom.naturality f.op) x).trans
      (h₂.trans (map_zero _).symm)
  · push Not at hQ
    obtain ⟨q', f, hf, hQ, h⟩ := exists_isEtale_of_isOpen (PrimeSpectrum.basicOpen
      (∏ i, (t i).value q.point)).isOpen (P := Q) fun h ↦ by
        obtain ⟨i, -, hi⟩ := Q.2.prod_mem_iff.1 h
        exact hQ i hi
    refine ⟨q', f, hf, hQ, .inl ((hU _ _).2 fun i ↦ (associated_value (t i) f).isUnit ?_)⟩
    by_contra h'
    obtain ⟨I, hI, h'⟩ := exists_max_ideal_of_mem_nonunits h'
    exact h ⟨⟨I, hI.isPrime⟩, rfl⟩ ((PrimeSpectrum.comap f.algHom.toRingHom
      ⟨I, hI.isPrime⟩).2.prod_mem_iff.2 ⟨i, Finset.mem_univ i, h'⟩)

include hU in
/-- Where all functions are invertible, all sections vanish on the zeros of each function. -/
theorem isIso_inverseImage_cyclesVertex :
    IsIso ((inverseImage hφ R).map (cyclesVertex ((zeroParts F R t).flip.obj X))) := by
  refine isIso_map_cyclesVertex _ fun i ↦ ?_
  have h (p : Chart U F) : noCommonZero F t {i} ((chartMap hφ).obj p) :=
    noCommonZero_singleton_iff.2 ((hU _ _).1 ⟨p.point, rfl⟩ i)
  let s := toClosedPart (noCommonZero_of_hom (t := t) (I := {i})) X
  have := (inverseImage (F := F) hφ R).map_epi s
  refine @IsZero.of_epi_eq_zero _ _ _ _ _ ((inverseImage hφ R).map s) this
    (ObjectProperty.hom_ext _ ?_)
  ext q x
  exact (isOpenQuotient_toClosedPart _ X).app_eq_zero (h q.unop) x

variable (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A))
  (h₂ : ∀ (A : Type) [CommRing A] [Algebra k A],
    Function.Injective (φ.onPoints : U.Points A → S.Points A))
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
  [HasExt.{w'} (Sheaf (etaleTopology U F) (ModuleCat.{0} R))]
  {L : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
  {L' : Sheaf (etaleTopology U F) (ModuleCat.{0} R)} (e : (inverseImage hφ R).obj L ≅ L')
  (K : Type) [Field K] [Algebra R K] (n : ℕ)

include h₁ h₂ in
/-- **The part where all functions are invertible.** The extensions of the sections that vanish on
the zeros of each function are the extensions of the sheaf on that part. -/
theorem bijective_extPull_toCubeCycles : Function.Bijective (extPull (inverseImage hφ R) R K
    (Ext.mk₀ e.hom) (toCubeCycles _ (toClosedPart (noCommonZero_of_hom (t := t) (I := ∅)) X)
      (isIso_inverseImage_cyclesVertex hφ hU)) (add_zero n)) :=
  bijective_extPull (bijective_mapExtAddHom_of_isSupportedOn hφ h₁ h₂
    (isSupportedOn_cubeCycles hU) L n) e (isIso_toCubeCycles _ _ _ isIso_toClosedPart_empty)

end WebsterWilliamson.QuotientStack
