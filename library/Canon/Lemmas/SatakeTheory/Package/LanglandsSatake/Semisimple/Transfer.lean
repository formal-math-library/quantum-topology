import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SelfExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologySystemSimple

/-!
# From the levels to the Satake category

A short exact sequence of stable systems along exact functors is short exact at all high enough
levels, so an extension of one object `IC` by another in the Satake category splits once the
extensions at the levels do.  When the category is semisimple, each of its objects is a finite
sum of objects `IC`, these being its simple objects.

## Main results

* `LanglandsSatake.exists_forall_shortExact_obj`: short exact sequences of systems at the levels.
* `LanglandsSatake.exists_retraction_of_levels`: the splitting.
* `LanglandsSatake.exists_retraction_systems_selfExtension`: self-extensions of `IC` split.
* `LanglandsSatake.exists_simpleObject`: a choice of the objects `IC`, the simple objects.
* `LanglandsSatake.isSumOfIntersectionCohomology_of_isSemisimpleCategory`.
-/

noncomputable section

universe w v u

open CategoryTheory Limits StableSystem

namespace SatakePackage.LanglandsSatake

open SatakePackage

section Levels

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Abelian (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] [∀ n, PreservesFiniteLimits (F n)]
  [∀ n, PreservesFiniteColimits (F n)] {A B D : StableSystemCat R F}

/-- A short exact sequence of systems is short exact at all high enough levels. -/
theorem exists_forall_shortExact_obj (f : compatibleFamilies R A B)
    (g : compatibleFamilies R B D)
    (w : StableSystemCat.germ f ≫ StableSystemCat.germ g = 0)
    (hS : (ShortComplex.mk (StableSystemCat.germ f) (StableSystemCat.germ g) w).ShortExact) :
    ∃ m, ∀ n, m ≤ n → ∃ wn : f.1 n ≫ g.1 n = 0,
      (ShortComplex.mk (f.1 n) (g.1 n) wn).ShortExact := by
  let _ := StableSystemCat.abelian R F
  have : Mono (StableSystemCat.germ f) := hS.mono_f
  have : Epi (StableSystemCat.germ g) := hS.epi_g
  obtain ⟨a, ha⟩ := StableSystemCat.exists_mono_of_mono_germ f
  obtain ⟨b, hb⟩ := StableSystemCat.exists_epi_of_epi_germ g
  have h0 := w
  rw [StableSystemCat.germ_comp_germ, StableSystemCat.germ_hom_eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  obtain ⟨d, hd⟩ := g.2
  let K : StableSystemCat R F := kernelSystem g.1 d hd
  let i : compatibleFamilies R K B :=
    ⟨fun n => kernel.ι (g.1 n), 0, fun n _ hK hB => by simp [K, kernelSystem]⟩
  have hig : StableSystemCat.germ i ≫ StableSystemCat.germ g = 0 := by
    rw [StableSystemCat.germ_comp_germ, StableSystemCat.germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => kernel.condition (g.1 n)⟩
  obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (StableSystemCat.germ i) hig
  change K ⟶ A at t
  change t ≫ StableSystemCat.germ f = StableSystemCat.germ i at ht
  obtain ⟨t, rfl⟩ := StableSystemCat.exists_germ_eq t
  rw [StableSystemCat.germ_comp_germ] at ht
  obtain ⟨e, he⟩ := Hom.mk_eq_mk.1 ht
  refine ⟨a + b + c + e, fun n hn => ⟨hc n (by omega), ?_⟩⟩
  have := ha n (by omega)
  have := hb n (by omega)
  refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have h : t.1 n ≫ f.1 n = kernel.ι (g.1 n) := he n (by omega)
  change kernel.ι (g.1 n) ≫ cokernel.π (f.1 n) = 0
  rw [← h]
  exact (Category.assoc _ _ _).trans ((congrArg (t.1 n ≫ ·) (cokernel.condition _)).trans
    comp_zero)

end Levels

open AlgebraicGeometry _root_.AlgebraicGeometry ClassicalLanglands _root_.ClassicalLanglands
  DerivedGeometry _root_.DerivedGeometry LanglandsStatement _root_.LanglandsStatement

open LanglandsStatement.MatrixRealisation _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A short exact sequence in the Satake category is short exact at all high enough levels. -/
theorem exists_forall_shortExact_level (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) :
    ∃ (f : compatibleFamilies k A.obj E.obj) (g : compatibleFamilies k E.obj B.obj) (m : ℕ),
      StableSystemCat.germ f = i.hom ∧ StableSystemCat.germ g = q.hom ∧
      StableSystem.CompatibleFrom A.obj E.obj m f.1 ∧
      ∀ n, m ≤ n → ∃ wn : f.1 n ≫ g.1 n = 0,
        (ShortComplex.mk (f.1 n) (g.1 n) wn).ShortExact := zeta% clean% by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion n
  let _ : Abelian (StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) :=
    StableSystemCat.abelian k _
  have := isClosedUnderKernels_satakeSystem ρ P
  have := isClosedUnderCokernels_satakeSystem ρ P
  have := (ρ.IsSatakeSystem P).preservesKernels_ι
  have := (ρ.IsSatakeSystem P).preservesCokernels_ι
  have : (ρ.IsSatakeSystem P).ι.PreservesHomology := {}
  obtain ⟨f, hf⟩ := StableSystemCat.exists_germ_eq i.hom
  obtain ⟨g, hg⟩ := StableSystemCat.exists_germ_eq q.hom
  obtain ⟨a, ha⟩ := f.2
  have := hS.mono_f
  have := hS.epi_g
  let _ := ρ.hasFiniteBiproducts_satakeCategory P
  have w' : StableSystemCat.germ f ≫ StableSystemCat.germ g = 0 := by
    rw [hf, hg]; exact congrArg (fun φ => φ.hom) w
  have hS' : (ShortComplex.mk _ _ w').ShortExact := by
    have : Mono ((ρ.IsSatakeSystem P).ι.map i) := (ρ.IsSatakeSystem P).ι.map_mono i
    have : Epi ((ρ.IsSatakeSystem P).ι.map q) := (ρ.IsSatakeSystem P).ι.map_epi q
    have h2 : ((ShortComplex.mk i q w).map (ρ.IsSatakeSystem P).ι).ShortExact :=
      hS.map (ρ.IsSatakeSystem P).ι
    refine ShortComplex.shortExact_of_iso ?_ h2
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (hf.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (hg.trans (Category.comp_id _).symm))
  obtain ⟨m, hm⟩ := exists_forall_shortExact_obj f g w' hS'
  exact ⟨f, g, a + m, hf, hg, fun n hn => ha n (by omega), fun n hn => hm n (by omega)⟩

/-- **An extension of `IC_m` by `IC_l` in the Satake category splits when those at the levels
do.** -/
theorem exists_retraction_of_levels (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {l m : X →+ ℤ}
    (hext : ∀ {N : ℕ}
      {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
      {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0}, (ShortComplex.mk i q w).ShortExact →
      ρ.IsSatakeModule P N M → ρ.IsIntersectionCohomology P N l A →
      ρ.IsIntersectionCohomology P N m B → ∃ r, i ≫ r = 𝟙 A)
    {A E B : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) : ∃ r : E ⟶ A, i ≫ r = 𝟙 A := by
  obtain ⟨a, hA⟩ := hA
  obtain ⟨b, hB⟩ := hB
  obtain ⟨c, hc⟩ := E.property
  obtain ⟨f, g, d, hf, -, hcomp, hlev⟩ := exists_forall_shortExact_level hG hS
  let n := a + b + c + d + StableSystem.start A.obj + StableSystem.start E.obj
  have hAs : StableSystem.start A.obj ≤ n := by omega
  have hEs : StableSystem.start E.obj ≤ n := by omega
  obtain ⟨wn, hSn⟩ := hlev n (by omega)
  obtain ⟨r, hr⟩ := hext hSn (hc n (by omega)) (hA n (by omega)) (hB n (by omega))
  refine ⟨ObjectProperty.homMk (StableSystemCat.extendHom hEs hAs r),
    ObjectProperty.hom_ext _ ?_⟩
  change i.hom ≫ _ = 𝟙 _
  rw [← hf, StableSystemCat.germ_eq_extendHom hAs hEs fun j hj => hcomp j (by omega)]
  exact (StableSystemCat.extendHom_comp ..).trans (by rw [hr, StableSystemCat.extendHom_id])

/-- **Self-extensions of `IC_l` in the Satake category split.** -/
theorem exists_retraction_systems_selfExtension (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) {l : X →+ ℤ} (hl : P.IsDominant l)
    (hA : ρ.IsIntersectionCohomologySystem P l A) (hB : ρ.IsIntersectionCohomologySystem P l B) :
    ∃ r : E ⟶ A, i ≫ r = 𝟙 A :=
  exists_retraction_of_levels hG (fun hS' hM hA' hB' =>
    exists_retraction_of_selfExtension hG P ρ hl hS' hM hA' hB') hA hB hS

/-- **The objects `IC`:** one can be chosen for each dominant cocharacter; they are simple, and
every simple object is isomorphic to one of them. -/
theorem exists_simpleObject (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) :
    ∃ S : (X →+ ℤ) → ρ.SatakeCategory P,
      (∀ l, P.IsDominant l → ρ.IsIntersectionCohomologySystem P l (S l) ∧ Simple (S l)) ∧
      ∀ Z : ρ.SatakeCategory P, Simple Z → ∃ l, P.IsDominant l ∧ Nonempty (Z ≅ S l) := by
  classical
  choose S hS using fun l (hl : P.IsDominant l) =>
    ρ.exists_isIntersectionCohomologySystem hG P hl
  have h0 : P.IsDominant 0 := fun x _ => le_rfl
  refine ⟨fun l => if hl : P.IsDominant l then S l hl else S 0 h0, fun l hl => ?_,
    fun Z hZ => ?_⟩
  · simp only [dif_pos hl]
    exact ⟨hS l hl, simple_intersectionCohomologySystem hG P ρ hl (hS l hl)⟩
  · obtain ⟨l, hl, hZl⟩ := exists_isIntersectionCohomologySystem_of_simple hG P ρ Z
    refine ⟨l, hl, ?_⟩
    simp only [dif_pos hl]
    exact (nonempty_iso_intersectionCohomologySystem_iff hG P ρ hl hl hZl (hS l hl)).2 rfl

/-- **In a semisimple Satake category every object is a sum of objects `IC`.** -/
theorem isSumOfIntersectionCohomology_of_isSemisimpleCategory (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
    [IsSemisimpleCategory (ρ.SatakeCategory P)] (A : ρ.SatakeCategory P) :
    ρ.IsSumOfIntersectionCohomology P A := by
  obtain ⟨r, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
  choose l hl using fun j =>
    haveI := hS j
    exists_isIntersectionCohomologySystem_of_simple hG P ρ (S j)
  refine ⟨r, l, S, hl,
    { pt := A
      π := fun j => e.inv ≫ b.π j
      ι := fun j => b.ι j ≫ e.hom
      ι_π := fun j j' => by simpa using b.ι_π j j' }, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  change ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 A
  simp only [Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp,
    show ∑ j, b.π j ≫ b.ι j = 𝟙 _ from CategoryTheory.Limits.IsBilimit.total hb]
  simp

end SatakePackage.LanglandsSatake

end
