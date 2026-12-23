import Canon.Lemmas.SatakeTheory.Existence.Idle.Determinant
import Canon.Lemmas.SatakeTheory.Existence.Signs.RootMaps

/-!
# Idle chains with roots of square one

The relative determinant of an idle run is the algebra, so a root of it may have a generator of
square one.  Chains with one idle run and such generators, natural in the chains, have one choice of
roots: transformations of the chains lift to those with roots.

## Main definitions and results

* `SatakeTheory.IdleGenerators A`: generators of square one for the roots of an idle chain.
* `SatakeTheory.IdleRoots K`: natural ones for the chains of a functor.
* `SatakeTheory.IdleGenerators.existsUnique_hom`: maps of chains lift to the roots.
* `SatakeTheory.IdleRoots.exists_natTrans`: transformations lift to the roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory (exists_runPushMap)
open scoped TensorProduct

namespace SatakeTheory

/-- An element of an invertible module whose square generates the square of the module is a
generator. -/
theorem span_singleton_eq_top_of_tmul_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] {f : M ⊗[R] M →ₗ[R] R} (hf : Function.Bijective f) {m : M}
    (hm : f (m ⊗ₜ m) = 1) : Submodule.span R {m} = ⊤ := by
  have h : Function.Surjective ((LinearMap.toSpanSingleton R M m).lTensor M) := fun t =>
    ⟨f t • (m ⊗ₜ 1), hf.1 (by
      rw [map_smul, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul, map_smul, hm,
        smul_eq_mul, mul_one])⟩
  refine top_unique fun x _ => Submodule.mem_span_singleton.2 ?_
  exact (Module.Invertible.lTensor_surjective_iff (M := M)).1 h x

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Generators

variable [IsProper X.hom]

/-- The element of the relative determinant of an idle run is one. -/
def IsIdleRun.IsOne {A : ChainPoint.{u, w} X (hopfGroup k H)} {D : RootSet A.operation}
    (hD : IsIdleRun A D) (x : A.RunDet D) : Prop :=
  hD.scalar x = 1

/-- The runs of the chain are idle, with generators of square one of their roots. -/
structure IdleGenerators (A : RootedChainPoint.{u, w} k H X) where
  isIdleRun (D : RootSet A.chain.operation) : IsIdleRun A.chain D
  /-- The generators. -/
  root (D : RootSet A.chain.operation) : A.root D
  isOne_square (D : RootSet A.chain.operation) :
    (isIdleRun D).IsOne (A.square D (root D ⊗ₜ root D))

/-- The morphism takes generators to generators. -/
def IdleGenerators.IsMap {A B : RootedChainPoint.{u, w} k H X} (a : IdleGenerators A)
    (b : IdleGenerators B) (f : A ⟶ B) : Prop :=
  ∀ ⦃D : RootSet A.chain.operation⦄ ⦃D' : RootSet B.chain.operation⦄
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D D'),
    f.root h (a.root D) = b.root D'

/-- Natural generators of square one for the roots of idle chains. -/
structure IdleRoots {𝒟 : Type*} [Category* 𝒟] (K : 𝒟 ⥤ RootedChainPoint.{u, w} k H X) where
  /-- The generators of a chain. -/
  generators (d : 𝒟) : IdleGenerators (K.obj d)
  isMap {d d' : 𝒟} (φ : d ⟶ d') : (generators d).IsMap (generators d') (K.map φ)

/-- The generators for the chains of a composite. -/
def IdleRoots.comp {𝒟 ℰ : Type*} [Category* 𝒟] [Category* ℰ]
    {K : 𝒟 ⥤ RootedChainPoint.{u, w} k H X} (a : IdleRoots K) (T : ℰ ⥤ 𝒟) : IdleRoots (T ⋙ K) where
  generators d := a.generators (T.obj d)
  isMap φ := a.isMap (T.map φ)

end Generators

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {A B : RootedChainPoint.{u, w} k H X}

include hH

/-- A map of roots from generators with related squares, that takes them to each other. -/
theorem exists_hom_map_generator [Subsingleton (RootSet A.chain.operation)]
    [Subsingleton (RootSet B.chain.operation)] (f : A.chain ⟶ B.chain)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E) {m : A.root D} {n : B.root E}
    (hm : Submodule.span A.chain.algebra {m} = ⊤) (hn : Submodule.span B.chain.algebra {n} = ⊤)
    (hmn : ChainPoint.IsRunPushed f h (A.square D (m ⊗ₜ m)) (B.square E (n ⊗ₜ n))) :
    ∃ l : A ⟶ B, (RootedChainPoint.toChain k H X).map l = f ∧
      ∀ h : RootSet.IsComap (RootedChainPoint.Hom.chain l).operation D E, l.root h m = n := by
  have := A.invertible D
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  let g := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A.chain.algebra (A.root D) m)
    (Module.Invertible.bijective_of_surjective fun x =>
      Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x)))
  let σ : A.chain.algebra →+* B.chain.algebra := (ChainPoint.Hom.map f).hom.toRingHom
  let r : A.root D →ₛₗ[σ] B.root E :=
    (LinearMap.toSpanSingleton _ _ n).comp (σ.toSemilinearMap.comp g.symm.toLinearMap)
  have hr (a : A.chain.algebra) : r (a • m) = σ a • n :=
    congrArg (σ · • n) (g.symm_apply_apply a)
  have hr' : r m = n := by simpa using hr 1
  have hx (x : A.root D) : ∃ a : A.chain.algebra, a • m = x :=
    Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x))
  have hspan : Submodule.span B.chain.algebra (Set.range r) = ⊤ :=
    top_unique (hn ▸ Submodule.span_mono (Set.singleton_subset_iff.2 ⟨m, hr'⟩))
  have hsq (x y : A.root D) : ChainPoint.IsRunPushed f h (A.square D (x ⊗ₜ y))
      (B.square E (r x ⊗ₜ r y)) := by
    obtain ⟨a, rfl⟩ := hx x
    obtain ⟨b, rfl⟩ := hx y
    rw [hp, hr, hr, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul,
      map_smulₛₗ, ← (hp _ _).1 hmn, ← map_mul]
  have key {D' : RootSet A.chain.operation} {E' : RootSet B.chain.operation}
      (h' : RootSet.IsComap (ChainPoint.Hom.operation f) D' E') :
      ∃ r' : A.root D' →ₛₗ[σ] B.root E',
        Submodule.span B.chain.algebra (Set.range r') = ⊤ ∧
          ChainPoint.IsRootSquare f h' (A.isRoot D') (B.isRoot E') r' ∧
            ∀ (e : D = D') (e' : E = E'), r' (A.rootCast e m) = B.rootCast e' n := by
    obtain rfl := Subsingleton.elim D' D
    obtain rfl := Subsingleton.elim E' E
    exact ⟨r, hspan, hsq, fun _ _ => hr'⟩
  choose r' h₁ h₂ h₃ using @key
  exact ⟨{ chain := f
           root := fun h => r' h
           span_root := fun h => h₁ h
           root_square := fun h => h₂ h
           root_mul := fun _ _ _ h => absurd h not_isSplit_of_subsingleton }, rfl,
    fun h => h₃ h rfl rfl⟩

/-- **A map of chains with one idle run lifts to roots with generators of square one**, in one way
that keeps these. -/
theorem IdleGenerators.existsUnique_hom [Subsingleton (RootSet A.chain.operation)]
    [Subsingleton (RootSet B.chain.operation)] [Nonempty (RootSet B.chain.operation)]
    (a : IdleGenerators A) (b : IdleGenerators B) (f : A.chain ⟶ B.chain) :
    ∃! l : A ⟶ B, (RootedChainPoint.toChain k H X).map l = f ∧ a.IsMap b l := by
  let E : RootSet B.chain.operation := Classical.arbitrary _
  let D := RootSet.comap (ChainPoint.Hom.operation f) E
  have h : RootSet.IsComap (ChainPoint.Hom.operation f) D E := RootSet.isComap_comap _ _
  have := A.invertible D
  have := B.invertible E
  have hm : (a.isIdleRun D).scalar (A.square D (a.root D ⊗ₜ a.root D)) = 1 := a.isOne_square D
  have hn : (b.isIdleRun E).scalar (B.square E (b.root E ⊗ₜ b.root E)) = 1 := b.isOne_square E
  have hD : Submodule.span A.chain.algebra {a.root D} = ⊤ := span_singleton_eq_top_of_tmul_self
    (f := (a.isIdleRun D).scalar ∘ₗ A.square D)
    (((a.isIdleRun D).bijective_scalar hH).comp (A.square_bijective D)) hm
  have hE : Submodule.span B.chain.algebra {b.root E} = ⊤ := span_singleton_eq_top_of_tmul_self
    (f := (b.isIdleRun E).scalar ∘ₗ B.square E)
    (((b.isIdleRun E).bijective_scalar hH).comp (B.square_bijective E)) hn
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  have hpm := (hp (A.square D (a.root D ⊗ₜ a.root D)) _).2 rfl
  have e : p (A.square D (a.root D ⊗ₜ a.root D)) = B.square E (b.root E ⊗ₜ b.root E) :=
    ((b.isIdleRun E).bijective_scalar hH).1 (by
      rw [(a.isIdleRun D).scalar_of_isRunPushed hH (b.isIdleRun E) f h hpm, hm, hn, map_one])
  obtain ⟨l, hl, hlm⟩ := exists_hom_map_generator hH f h hD hE (e ▸ hpm)
  refine ⟨l, ⟨hl, fun D' E' h' => ?_⟩, fun l' ⟨hl', hlm'⟩ => ?_⟩
  · obtain rfl := Subsingleton.elim D D'
    obtain rfl := Subsingleton.elim E E'
    exact hlm h'
  · have hc : RootedChainPoint.Hom.chain l' = RootedChainPoint.Hom.chain l := hl'.trans hl.symm
    refine RootedChainPoint.Hom.ext' hc fun {D' E'} h₁ h₂ x => ?_
    obtain rfl := Subsingleton.elim D D'
    obtain rfl := Subsingleton.elim E E'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hD ▸ Submodule.mem_top (x := x))
    rw [map_smulₛₗ, map_smulₛₗ, hlm', hlm, hc]

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hH in
theorem IdleGenerators.IsMap.comp {C : RootedChainPoint.{u, w} k H X} {a : IdleGenerators A}
    {b : IdleGenerators B} {c : IdleGenerators C} {f : A ⟶ B} {g : B ⟶ C} (hf : a.IsMap b f)
    (hg : b.IsMap c g) : a.IsMap c (f ≫ g) := fun _ E h => by
  have h' := RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation E
  refine (RootedChainPoint.Hom.comp_root f g h h.of_comp h' _).trans ?_
  rw [hf, hg]

/-- **Transformations of idle chains lift to roots with natural generators of square one.** -/
theorem IdleRoots.exists_natTrans {𝒟 : Type*} [Category* 𝒟]
    {K L : 𝒟 ⥤ RootedChainPoint.{u, w} k H X} (a : IdleRoots K) (b : IdleRoots L)
    (hK : ∀ d, Subsingleton (RootSet (K.obj d).chain.operation))
    (hL : ∀ d, Subsingleton (RootSet (L.obj d).chain.operation))
    (hL' : ∀ d, Nonempty (RootSet (L.obj d).chain.operation))
    (α : K ⋙ RootedChainPoint.toChain k H X ⟶ L ⋙ RootedChainPoint.toChain k H X) :
    ∃ β : K ⟶ L, Functor.whiskerRight β (RootedChainPoint.toChain k H X) = α := by
  have key {d d' : 𝒟} (f : (K.obj d).chain ⟶ (L.obj d').chain) :=
    (a.generators d).existsUnique_hom hH (b.generators d') f
  choose l hl using fun d => (key (d := d) (α.app d)).exists
  refine ⟨{ app := l, naturality := fun {d d'} φ => ?_ }, NatTrans.ext (funext fun d => (hl d).1)⟩
  refine (key (d := d) (d' := d') ((RootedChainPoint.toChain k H X).map (K.map φ) ≫
    α.app d')).unique ⟨?_, (a.isMap φ).comp (hl d').2⟩ ⟨?_, (hl d).2.comp (b.isMap φ)⟩
  · exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (hl d').1)
  · rw [Functor.map_comp, (hl d).1]
    exact (α.naturality φ).symm

end SatakeTheory
