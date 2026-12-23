import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.LevelCohomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.Transfer

/-!
# Exactness of cohomology on the Satake category

A short exact sequence of the Satake category is one of Satake modules at every level far enough
out, so cohomology is exact when the total pushforwards to the point are exact on these.

## Main results

* `LanglandsSatake.exact_cohomology_of_levels`
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- Injectivity, exactness and surjectivity pass along a ladder with bijective rungs. -/
theorem exact_of_bijective_ladder {R A E B A' E' B' : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid E] [AddCommMonoid B] [AddCommMonoid A'] [AddCommMonoid E'] [AddCommMonoid B']
    [Module R A] [Module R E] [Module R B] [Module R A'] [Module R E'] [Module R B']
    {f : A →ₗ[R] E} {g : E →ₗ[R] B} {f' : A' →ₗ[R] E'} {g' : E' →ₗ[R] B'}
    {a : A →ₗ[R] A'} {e : E →ₗ[R] E'} {b : B →ₗ[R] B'} (ha : Function.Bijective a)
    (he : Function.Bijective e) (hb : Function.Bijective b) (hf : ∀ x, f' (a x) = e (f x))
    (hg : ∀ x, g' (e x) = b (g x)) (h : Function.Injective f ∧ Function.Exact f g ∧
      Function.Surjective g) :
    Function.Injective f' ∧ Function.Exact f' g' ∧ Function.Surjective g' :=
  have hf' : f' ∘ₗ a = e ∘ₗ f := LinearMap.ext hf
  have hg' : g' ∘ₗ e = b ∘ₗ g := LinearMap.ext hg
  ⟨fun x y hxy => by
      obtain ⟨x, rfl⟩ := ha.2 x
      obtain ⟨y, rfl⟩ := ha.2 y
      rw [hf, hf] at hxy
      exact congrArg a (h.1 (he.1 hxy)),
    (Function.Exact.iff_of_ladder_linearEquiv (f₁₂ := f) (f₂₃ := g)
      (e₁ := LinearEquiv.ofBijective a ha) (e₂ := LinearEquiv.ofBijective e he)
      (e₃ := LinearEquiv.ofBijective b hb) hf' hg').2 h.2.1,
    fun z => by
      obtain ⟨z, rfl⟩ := hb.2 z
      obtain ⟨y, rfl⟩ := h.2.2 z
      exact ⟨e y, hg y⟩⟩

/-- Injectivity, exactness and surjectivity pass along a ladder between the values of two functors,
the bottom row being given up to equality. -/
theorem exact_map_of_bijective_ladder {R : Type*} [Field R] {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] {T : C ⥤ ModuleCat R} {K : D ⥤ ModuleCat R} {A E B : D} {i : A ⟶ E}
    {q : E ⟶ B} {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {a : T.obj U →ₗ[R] K.obj A}
    {e : T.obj V →ₗ[R] K.obj E} {b : T.obj W →ₗ[R] K.obj B} (ha : Function.Bijective a)
    (he : Function.Bijective e) (hb : Function.Bijective b)
    (hf : ∀ x, (K.map i).hom (a x) = e ((T.map f).hom x))
    (hg : ∀ x, (K.map q).hom (e x) = b ((T.map g).hom x)) {S : ShortComplex C}
    (hU : S.X₁ = U) (hV : S.X₂ = V) (hW : S.X₃ = W) (hf' : HEq S.f f) (hg' : HEq S.g g)
    (h : Function.Injective (T.map S.f).hom ∧ Function.Exact (T.map S.f).hom (T.map S.g).hom ∧
      Function.Surjective (T.map S.g).hom) :
    Function.Injective (K.map i).hom ∧ Function.Exact (K.map i).hom (K.map q).hom ∧
      Function.Surjective (K.map q).hom := by
  subst hU hV hW
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  exact exact_of_bijective_ladder ha he hb hf hg h

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- Cohomology keeps short exact sequences when the levels keep those of Satake modules. -/
theorem shortExact_map_cohomology_of_levels [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    (hex : ∀ n (S : ShortComplex (SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient n k)))), S.ShortExact →
      ρ.IsSatakeModule P n S.X₁ → ρ.IsSatakeModule P n S.X₂ → ρ.IsSatakeModule P n S.X₃ →
        Function.Injective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom ∧
        Function.Exact ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom
          ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom ∧
        Function.Surjective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom)
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) :
    Function.Injective ((ρ.cohomology P γ).map i).hom ∧
    Function.Exact ((ρ.cohomology P γ).map i).hom ((ρ.cohomology P γ).map q).hom ∧
    Function.Surjective ((ρ.cohomology P γ).map q).hom := by
  obtain ⟨f, g, m, hf, hg, hfc, hlev⟩ := exists_forall_shortExact_level hG hS
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨e, he⟩ := E.property
  obtain ⟨b, hb⟩ := B.property
  obtain ⟨m', hgc⟩ := g.2
  obtain ⟨n, hn⟩ : ∃ n, m + m' + a + e + b + StableSystem.start A.obj + StableSystem.start E.obj +
      StableSystem.start B.obj ≤ n := ⟨_, le_rfl⟩
  obtain ⟨wn, hSn⟩ := hlev n (by omega)
  have h := hex n _ hSn (ha n (by omega)) (he n (by omega)) (hb n (by omega))
  have hA : StableSystem.start A.obj ≤ n := by omega
  have hE : StableSystem.start E.obj ≤ n := by omega
  have hB : StableSystem.start B.obj ≤ n := by omega
  exact exact_map_of_bijective_ladder (bijective_cohomologyLevel P ρ γ hγ A hA)
    (bijective_cohomologyLevel P ρ γ hγ E hE) (bijective_cohomologyLevel P ρ γ hγ B hB)
    (cohomology_map_cohomologyLevel P ρ γ i f hf (fun r hr => hfc r (by omega)) hA hE)
    (cohomology_map_cohomologyLevel P ρ γ q g hg (fun r hr => hgc r (by omega)) hE hB)
    (S := ShortComplex.mk (f.1 n) (g.1 n) wn) rfl rfl rfl HEq.rfl HEq.rfl h

include hγ in
/-- **Cohomology is exact** when it is at the levels. -/
theorem exact_cohomology_of_levels [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    (hex : ∀ n (S : ShortComplex (SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient n k)))), S.ShortExact →
      ρ.IsSatakeModule P n S.X₁ → ρ.IsSatakeModule P n S.X₂ → ρ.IsSatakeModule P n S.X₃ →
        Function.Injective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom ∧
        Function.Exact ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom
          ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom ∧
        Function.Surjective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom) :
    PreservesFiniteLimits (ρ.cohomology P γ) ∧ PreservesFiniteColimits (ρ.cohomology P γ) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  have := additive_cohomology ρ P γ
  refine ((ρ.cohomology P γ).exact_tfae.out 0 3).1 fun S hS => ?_
  obtain ⟨h₁, h₂, h₃⟩ := shortExact_map_cohomology_of_levels P ρ γ hγ hG hex (w := S.zero) hS
  exact { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h₂
          mono_f := (ModuleCat.mono_iff_injective _).2 h₁
          epi_g := (ModuleCat.epi_iff_surjective _).2 h₃ }

end SatakePackage.LanglandsSatake

end
