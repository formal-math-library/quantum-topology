import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GeneratorAlgebra
import Mathlib.RingTheory.RingHom.Smooth

/-!
# The bundle of generators of a line on a prestack

Let `L` be a line on a prestack in groupoids and `a` a point. The maps out of `a` together with a
generator of the line at their target are the maps out of one point over an algebra smooth over
that of `a`.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.exists_generatorPoint`: the point.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace SatakeTheory.CoarseFunctor.Presentation

open DerivedGeometry LanglandsStatement

/-- Two elements of a module agree if their products with elements generating the unit ideal do. -/
theorem eq_of_forall_smul_eq {ι S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] {g : ι → S}
    (hg : Ideal.span (Set.range g) = ⊤) {m m' : M} (h : ∀ i, g i • m = g i • m') : m = m' := by
  have key : ∀ r ∈ Ideal.span (Set.range g), r • m = r • m' := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr => obtain ⟨i, rfl⟩ := hr; exact h i
    | zero => simp
    | add r r' _ _ hr hr' => rw [add_smul, add_smul, hr, hr']
    | smul a r _ hr => rw [smul_eq_mul, mul_smul, mul_smul, hr]
  simpa using key 1 (hg ▸ Submodule.mem_top)

section Semilinear

variable {R S N M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module S M] {f : N →+ M}

/-- A semilinear map out of an invertible module is the coordinate `q`, whose values generate the
unit ideal, times a generator. -/
theorem exists_generator [Module.Invertible R N]
    (hf : ∀ (r : R) x, f (r • x) = algebraMap R S r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) {q : N →ₗ[R] S}
    (hq : Ideal.span (Set.range q) = ⊤) :
    ∃ e : M, Submodule.span S {e} = ⊤ ∧ ∀ x, f x = q x • e := by
  let F : N ⊗[R] N →+ M := TensorProduct.liftAddHom
    { toFun := fun x => (DistribSMul.toAddMonoidHom M (q x)).comp f
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_smul] }
    fun r x y => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
        DistribSMul.toAddMonoidHom_apply, hf, map_smul, Algebra.smul_def, smul_smul, mul_comm]
  have hswap : ∀ x y, q x • f y = q y • f x := fun x y =>
    congrArg F (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y))
  have key : ∀ r ∈ Ideal.span (Set.range q), ∃ e : M, ∀ x, r • f x = q x • e := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr => obtain ⟨y, rfl⟩ := hr; exact ⟨f y, fun x => hswap y x⟩
    | zero => exact ⟨0, by simp⟩
    | add r r' _ _ hr hr' =>
      obtain ⟨e, he⟩ := hr
      obtain ⟨e', he'⟩ := hr'
      exact ⟨e + e', fun x => by rw [add_smul, smul_add, he, he']⟩
    | smul a r _ hr =>
      obtain ⟨e, he⟩ := hr
      exact ⟨a • e, fun x => by rw [smul_eq_mul, mul_smul, he, smul_comm]⟩
  obtain ⟨e, he⟩ := key 1 (hq ▸ Submodule.mem_top)
  simp only [one_smul] at he
  refine ⟨e, top_unique (hspan ▸ Submodule.span_le.2 ?_), he⟩
  rintro _ ⟨x, rfl⟩
  exact he x ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)

/-- A semilinear map whose image spans is its coordinate with respect to a generator times the
generator. -/
theorem exists_coordinate [Module.Invertible S M]
    (hf : ∀ (r : R) x, f (r • x) = algebraMap R S r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) {e : M} (he : Submodule.span S {e} = ⊤) :
    ∃ g : N →ₗ[R] S, Ideal.span (Set.range g) = ⊤ ∧ ∀ x, f x = g x • e := by
  let ε : S ≃ₗ[S] M := .ofBijective (LinearMap.toSpanSingleton S M e)
    (Module.Invertible.bijective_of_surjective fun y =>
      Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top))
  let g : N →ₗ[R] S :=
    { toFun := fun x => ε.symm (f x)
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp [hf, Algebra.smul_def] }
  have hg : ∀ x, ε (g x) = f x := fun x => ε.apply_symm_apply (f x)
  refine ⟨g, Submodule.map_injective_of_injective (f := ε.toLinearMap) ε.injective ?_,
    fun x => (hg x).symm⟩
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range, ← hspan]
  exact congrArg (fun h => Submodule.span S (Set.range h)) (funext hg)

/-- Generators of invertible modules lift along surjections with kernel of square zero. -/
theorem exists_generator_lift {R S N M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module S M] {f : N →+ M}
    [Module.Invertible R N] [Module.Invertible S M]
    (hf : ∀ (r : R) x, f (r • x) = algebraMap R S r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) (hs : Function.Surjective (algebraMap R S))
    (hz : ∀ x y, algebraMap R S x = 0 → algebraMap R S y = 0 → x * y = 0) {e : M}
    (he : Submodule.span S {e} = ⊤) : ∃ x : N, Submodule.span R {x} = ⊤ ∧ f x = e := by
  have hsurj : Function.Surjective f := fun z => by
    have h : z ∈ Submodule.span S (Set.range f) := hspan ▸ Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem z hz => exact hz
    | zero => exact ⟨0, map_zero _⟩
    | add z w _ _ hz hw =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨y, rfl⟩ := hw
      exact ⟨x + y, map_add _ _ _⟩
    | smul r z _ hz =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨r, rfl⟩ := hs r
      exact ⟨r • x, hf r x⟩
  obtain ⟨x, rfl⟩ := hsurj e
  obtain ⟨n, y, ξ, hy⟩ := exists_coordinates (R := R) (N := N)
  have hr : ∀ i, ∃ r : R, algebraMap R S r • f x = f (y i) := fun i => by
    obtain ⟨s, hs'⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := f (y i)))
    obtain ⟨r, rfl⟩ := hs s
    exact ⟨r, hs'⟩
  choose r hr using hr
  choose η hη _ using fun i => existsUnique_semilinear_factor (σ := algebraMap R S)
    (τ := RingHom.id S) f hf hspan
    ((algebraMap R S).toAddMonoidHom.comp (ξ i).toAddMonoidHom) fun r z => by simp
  let ψ : Module.Dual R N := ∑ i, r i • ξ i
  have hψ : algebraMap R S (ψ x - 1) = 0 := by
    have h : ∀ i, algebraMap R S (r i * ξ i x) = algebraMap R S (ξ i (y i)) := fun i => by
      have h₁ := (hη i).1 (algebraMap R S (r i)) (f x)
      rw [hr, (hη i).2, (hη i).2] at h₁
      rw [map_mul]
      exact h₁.symm
    rw [← sum_apply_eq_one hy, map_sub, map_sum, ← Finset.sum_congr rfl fun i _ => h i, ← map_sum,
      ← map_sub]
    simp [ψ]
  have hu : IsUnit (ψ x) := IsUnit.of_mul_eq_one (2 - ψ x) (by
    linear_combination -(hz _ _ hψ hψ))
  exact ⟨x, span_singleton_eq_top (σ := RingHom.id R) (AddMonoidHom.id N) (fun _ _ => rfl) (by simp)
    x ψ hu, rfl⟩

end Semilinear

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X)

/-- **The bundle of generators of a line over a point.** -/
theorem exists_generatorPoint (a : X.obj) :
    ∃ (b : X.obj) (m : a ⟶ b) (e : L.module b), (X.p.map m).hom.toRingHom.Smooth ∧
      Submodule.span (X.p.obj b) {e} = ⊤ ∧
      ∀ {y : X.obj} (f : a ⟶ y) (e' : L.module y), Submodule.span (X.p.obj y) {e'} = ⊤ →
        ∃! g : b ⟶ y, m ≫ g = f ∧ L.map g e = e' := by
  obtain ⟨P, _, _, q, hsm, hq, huniv⟩ := exists_generatorAlgebra (X.p.obj a) (L.module a)
  let _ : Algebra k P := ((algebraMap (X.p.obj a) P).comp (algebraMap k (X.p.obj a))).toAlgebra
  have : IsScalarTower k (X.p.obj a) P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨b, m, ε, hm⟩ := X.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) P))
  let _ : Algebra (X.p.obj a) (X.p.obj b) := (X.p.map m).hom.toRingHom.toAlgebra
  have hmr : ∀ r, (X.p.map m).hom r = ε.hom.hom (algebraMap (X.p.obj a) P r) := fun r => by
    rw [hm]; rfl
  let εa : P ≃ₐ[X.p.obj a] X.p.obj b :=
    { (CommAlgCat.algEquivOfIso ε).toRingEquiv with commutes' := fun r => (hmr r).symm }
  obtain ⟨e, he, hLm⟩ := exists_generator (L.map_smul m) (L.span_range_map m)
    (q := εa.toLinearMap ∘ₗ q) (by
      rw [LinearMap.coe_comp, Set.range_comp]
      exact (Ideal.map_span εa _).symm.trans (hq ▸ Ideal.map_top εa))
  replace hLm : ∀ x, L.map m x = ε.hom.hom (q x) • e := hLm
  refine ⟨b, m, e, ?_, he, fun {y} f e' he' => ?_⟩
  · exact RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_equiv εa)
  let _ : Algebra (X.p.obj a) (X.p.obj y) := (X.p.map f).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj a) (X.p.obj y) :=
    IsScalarTower.of_algebraMap_eq fun r => ((X.p.map f).hom.commutes r).symm
  obtain ⟨g, hg, hfg⟩ := exists_coordinate (L.map_smul f) (L.span_range_map f) he'
  obtain ⟨F, hF, hFu⟩ := huniv (X.p.obj y) g hg
  obtain ⟨χ, hχ, hmχ⟩ := X.exists_factor m f (ε.inv ≫ CommAlgCat.ofHom (F.restrictScalars k)) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    exact CommAlgCat.hom_ext (AlgHom.ext fun r => (F.commutes r).symm))
  have hχε : ∀ p, (X.p.map χ).hom (ε.hom.hom p) = F p := fun p => by
    rw [hχ]
    exact congrArg F (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ε.hom_inv_id) p)
  refine ⟨χ, ⟨hmχ, eq_of_forall_smul_eq hg fun x => ?_⟩, fun χ' ⟨hmχ', he''⟩ => ?_⟩
  · rw [← hfg, ← hF, ← hχε, ← L.map_smul, ← hLm, ← L.map_comp, hmχ]
  let F' : P →ₐ[X.p.obj a] X.p.obj y :=
    { ((X.p.map χ').hom.comp ε.hom.hom).toRingHom with
      commutes' := fun r => by
        change (X.p.map χ').hom (ε.hom.hom (algebraMap (X.p.obj a) P r)) = (X.p.map f).hom r
        rw [← hmr, ← hmχ', Functor.map_comp]
        rfl }
  have hF' : F' = F := hFu F' fun x => smul_left_injective_of_span_eq_top he' (by
    rw [← hfg, ← hmχ', L.map_comp, hLm, L.map_smul, he'']
    rfl)
  refine X.hom_ext_of_factor m ?_ (hmχ'.trans hmχ.symm)
  rw [← cancel_epi ε.hom]
  exact CommAlgCat.hom_ext (AlgHom.ext fun p => (DFunLike.congr_fun hF' p).trans (hχε p).symm)

end SatakeTheory.CoarseFunctor.Presentation

end
