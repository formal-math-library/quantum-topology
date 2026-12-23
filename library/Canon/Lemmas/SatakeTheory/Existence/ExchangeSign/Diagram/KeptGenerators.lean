import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RunMaps
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.RunGenerators

/-!
# Maps of chains that keep generators of relative determinants

A map of chains with generators of the relative determinants of all runs may take generators to
multiples of generators, or to generators.  It is enough to see this at the runs of one input.
Generators can be pushed along any map of chains and pulled along maps to parts over isomorphisms
of algebras.  Square roots of the factors make a map of chains one of chains with trivial roots.

## Main definitions

* `SatakeTheory.RunGenerators.IsScaledAt`: the factor of the generator of a run.
* `SatakeTheory.RunGenerators.IsKept`: generators go to generators.
* `SatakeTheory.RunGenerators.scalarsOf`: square roots of the factors as units for the roots.

## Main results

* `SatakeTheory.RunGenerators.isScaledAt_of_subsingleton`: the runs of one input are enough.
* `SatakeTheory.RunGenerators.exists_isKept`: generators are pushed along a map.
* `SatakeTheory.RunGenerators.exists_isKept_family`: generators are pulled along maps to parts.
* `SatakeTheory.RunGenerators.isNegation_hom`: the sign of the only root.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.Hecke (runPush isRunPushed_iff runPush_comp span_runPush)
open scoped TensorProduct

namespace SatakeTheory.RunGenerators

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {C C' : ChainPoint.{u, w} X (hopfGroup k H)}
  (g : RunGenerators C) (g' : RunGenerators C') (f : ChainPoint.Hom C C')

/-- The generator of the run over a run of a part goes to a multiple of that of the run. -/
def IsScaledAt (D' : RootSet C'.operation) (c : C'.algebra) : Prop :=
  ∀ ⦃D : RootSet C.operation⦄ (h : RootSet.IsComap f.operation D D'),
    ChainPoint.IsRunPushed f h (g.gen D) (c • g'.gen D')

/-- The generators of the runs of a chain go to those of the runs of a part. -/
def IsKept : Prop :=
  ∀ D' : RootSet C'.operation, IsScaledAt g g' f D' 1

variable {g g' f}

theorem Scalars.isScaledAt (s : Scalars g g' f) (D' : RootSet C'.operation) :
    IsScaledAt g g' f D' ((s.scalar D' : C'.algebra) ^ 2) :=
  fun _ h => s.isRunPushed h

/-- **Multiplicative units whose squares are the factors of generators** are units for the roots. -/
@[simps scalar]
def scalarsOf (c : RootSet C'.operation → C'.algebraˣ)
    (hc : ∀ {D₁ D₂ D₃ : RootSet C'.operation}, RootSet.IsSplit D₁ D₂ D₃ → c D₃ = c D₁ * c D₂)
    (h : ∀ D', IsScaledAt g g' f D' ((c D' : C'.algebra) ^ 2)) : Scalars g g' f where
  scalar := c
  isRunPushed {_ D'} hD := h D' hD
  scalar_mul := hc

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C C' C'' : ChainPoint.{u, w} X (hopfGroup k H)} {g : RunGenerators C} {g' : RunGenerators C'}
  {g'' : RunGenerators C''} {f : ChainPoint.Hom C C'} {f' : ChainPoint.Hom C' C''}

variable (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Factors of generators are multiplicative. -/
theorem IsScaledAt.mul {D₁ D₂ D₃ : RootSet C'.operation} (hs : RootSet.IsSplit D₁ D₂ D₃)
    {c₁ c₂ : C'.algebra} (ih₁ : IsScaledAt g g' f D₁ c₁) (ih₂ : IsScaledAt g g' f D₂ c₂) :
    IsScaledAt g g' f D₃ (c₁ * c₂) := by
  intro D hD
  have h₁ := RootSet.isComap_comap f.operation D₁
  have h₂ := RootSet.isComap_comap f.operation D₂
  have hs' := hs.comap h₁ h₂ hD
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f hD
  obtain ⟨q, -, hq⟩ := RunMul.exists_bijective_runCompositeMap hH C' hs
  have e₁ := isRunComposite_of_isRunPushed hH f h₁ h₂ hD hs' hs (ih₁ h₁) (ih₂ h₂)
    ((hp _ _).2 rfl) (g.isRunComposite hs')
  have e₂ := isRunComposite_smul hH hs (g'.isRunComposite hs) c₁ c₂
  exact (hp _ _).2 (((hq _ _ _).1 e₂).trans ((hq _ _ _).1 e₁).symm)

include hH in
/-- **The runs of one input are enough** to see multiplicative factors of generators. -/
theorem isScaledAt_of_subsingleton {c : RootSet C'.operation → C'.algebra}
    (hc : ∀ {D₁ D₂ D₃ : RootSet C'.operation}, RootSet.IsSplit D₁ D₂ D₃ → c D₃ = c D₁ * c D₂)
    (h : ∀ D' : RootSet C'.operation, D'.carrier.Subsingleton → IsScaledAt g g' f D' (c D'))
    (D' : RootSet C'.operation) : IsScaledAt g g' f D' (c D') := by
  refine runs_induction (P := fun D' => IsScaledAt g g' f D' (c D')) h ?_ D'
  intro D₁ D₂ D₃ hs ih₁ ih₂
  rw [hc hs]
  exact ih₁.mul hH hs ih₂

include hH in
/-- Maps keep generators when they keep those of the runs of one input. -/
theorem isKept_of_subsingleton
    (h : ∀ D' : RootSet C'.operation, D'.carrier.Subsingleton → IsScaledAt g g' f D' 1) :
    IsKept g g' f :=
  isScaledAt_of_subsingleton hH (c := fun _ => 1) (fun _ => (mul_one 1).symm) h

theorem isRunPushed_iff_push {D : RootSet C.operation} {D' : RootSet C'.operation}
    (h : RootSet.IsComap f.operation D D') (x : C.RunDet D) (y : C'.RunDet D') :
    ChainPoint.IsRunPushed f h x y ↔ runPush (exists_runPushMap hH) f h x = y :=
  (isRunPushed_iff (exists_runPushMap hH) f h (x := x) (y := y)).trans eq_comm

theorem isScaledAt_iff {D : RootSet C.operation} {D' : RootSet C'.operation}
    (h : RootSet.IsComap f.operation D D') (c : C'.algebra) :
    IsScaledAt g g' f D' c ↔ runPush (exists_runPushMap hH) f h (g.gen D) = c • g'.gen D' := by
  have key := isRunPushed_iff_push hH h (g.gen D) (c • g'.gen D')
  refine ⟨fun H => ?_, fun H E hE => ?_⟩
  · have H' := H h
    exact key.1 (by with_reducible exact H')
  · obtain rfl : D = E := h.eq_comap.trans hE.eq_comap.symm
    have H' := key.2 H
    with_reducible exact H'

theorem push_comp {D : RootSet C.operation} {D' : RootSet C'.operation}
    {D'' : RootSet C''.operation} (h : RootSet.IsComap f.operation D D')
    (h' : RootSet.IsComap f'.operation D' D'')
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp f f').operation D D'') (x : C.RunDet D) :
    runPush (exists_runPushMap hH) (ChainPoint.Hom.comp f f') h'' x =
      runPush (exists_runPushMap hH) f' h' (runPush (exists_runPushMap hH) f h x) :=
  (runPush_comp (exists_runPushMap hH) f' h' rfl h'' x).symm

include hH in
/-- Factors of generators along composites. -/
theorem IsScaledAt.comp {D'' : RootSet C''.operation} {c : C'.algebra} {c' : C''.algebra}
    (h : IsScaledAt g g' f (RootSet.comap f'.operation D'') c)
    (h' : IsScaledAt g' g'' f' D'' c') :
    IsScaledAt g g'' (ChainPoint.Hom.comp f f') D'' (f'.map.hom c * c') := by
  have h₂ := RootSet.isComap_comap f'.operation D''
  have h₁ := RootSet.isComap_comap f.operation (RootSet.comap f'.operation D'')
  have h₃ : RootSet.IsComap (ChainPoint.Hom.comp f f').operation _ D'' := h₁.comp h₂
  rw [isScaledAt_iff hH h₁] at h
  rw [isScaledAt_iff hH h₂] at h'
  rw [isScaledAt_iff hH h₃, push_comp hH h₁ h₂, h, map_smulₛₗ, h', smul_smul]
  rfl

include hH in
/-- After a map that keeps a generator, the factor is that of the composite. -/
theorem isScaledAt_comp_iff {D'' : RootSet C''.operation} {c : C''.algebra}
    (h : IsScaledAt g g' f (RootSet.comap f'.operation D'') 1) :
    IsScaledAt g g'' (ChainPoint.Hom.comp f f') D'' c ↔ IsScaledAt g' g'' f' D'' c := by
  have h₂ := RootSet.isComap_comap f'.operation D''
  have h₁ := RootSet.isComap_comap f.operation (RootSet.comap f'.operation D'')
  have h₃ : RootSet.IsComap (ChainPoint.Hom.comp f f').operation _ D'' := h₁.comp h₂
  rw [isScaledAt_iff hH h₁, one_smul] at h
  rw [isScaledAt_iff hH h₃, isScaledAt_iff hH h₂, push_comp hH h₁ h₂, h]

include hH in
/-- Before a map over an injective map of algebras that keeps a generator, the factor is that of the
composite. -/
theorem isScaledAt_of_comp {D'' : RootSet C''.operation} {c : C'.algebra}
    (h' : IsScaledAt g' g'' f' D'' 1) (hf' : Function.Injective f'.map.hom)
    (h : IsScaledAt g g'' (ChainPoint.Hom.comp f f') D'' (f'.map.hom c)) :
    IsScaledAt g g' f (RootSet.comap f'.operation D'') c := by
  have h₂ := RootSet.isComap_comap f'.operation D''
  have h₁ := RootSet.isComap_comap f.operation (RootSet.comap f'.operation D'')
  have h₃ : RootSet.IsComap (ChainPoint.Hom.comp f f').operation _ D'' := h₁.comp h₂
  rw [isScaledAt_iff hH h₂, one_smul] at h'
  rw [isScaledAt_iff hH h₃, push_comp hH h₁ h₂] at h
  rw [isScaledAt_iff hH h₁]
  obtain ⟨a, ha⟩ := (g'.bijective_smul (RootSet.comap f'.operation D'')).2
    (runPush (exists_runPushMap hH) f h₁ (g.gen _))
  have ha' : a • g'.gen (RootSet.comap f'.operation D'') =
      runPush (exists_runPushMap hH) f h₁ (g.gen _) := ha
  rw [← ha', map_smulₛₗ, h'] at h
  have e := (g''.bijective_smul D'').1 h
  rw [← ha', hf' e]

include hH in
/-- An element that spans the relative determinant of a run is a generator. -/
theorem bijective_smul_of_span {D : RootSet C.operation} {z : C.RunDet D}
    (hz : Submodule.span C.algebra {z} = ⊤) : Function.Bijective fun r : C.algebra => r • z := by
  have := invertible_runDet_chainPoint hH C D
  refine Module.Invertible.bijective_of_surjective (R := C.algebra)
    (f := LinearMap.toSpanSingleton C.algebra (C.RunDet D) z) ?_
  rw [← LinearMap.range_eq_top, ← LinearMap.span_singleton_eq_range, hz]

include hH in
/-- The image of a generator is a generator. -/
theorem bijective_smul_push (g : RunGenerators C) (f : ChainPoint.Hom C C')
    {D : RootSet C.operation} {D' : RootSet C'.operation}
    (h : RootSet.IsComap f.operation D D') :
    Function.Bijective fun r : C'.algebra => r • runPush (exists_runPushMap hH) f h (g.gen D) := by
  refine bijective_smul_of_span hH (top_unique ?_)
  rw [← span_runPush (exists_runPushMap hH) f h, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := (g.bijective_smul D).2 x
  exact Submodule.mem_span_singleton.2 ⟨_, (map_smulₛₗ _ a (g.gen D)).symm⟩

include hH in
/-- **Generators are pushed along a map of chains.** -/
theorem exists_isKept (g : RunGenerators C) (f : ChainPoint.Hom C C') :
    ∃ g' : RunGenerators C', IsKept g g' f := by
  refine ⟨⟨fun D' =>
      runPush (exists_runPushMap hH) f (RootSet.isComap_comap f.operation D') (g.gen _),
    fun D' => bijective_smul_push hH g f (RootSet.isComap_comap f.operation D'),
    fun {D₁ D₂ D₃} hs => ?_⟩, fun D' => ?_⟩
  · have h₁ := RootSet.isComap_comap f.operation D₁
    have h₂ := RootSet.isComap_comap f.operation D₂
    have h₃ := RootSet.isComap_comap f.operation D₃
    have hs' := hs.comap h₁ h₂ h₃
    exact isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ hs' hs
      ((isRunPushed_iff_push hH h₁ _ _).2 rfl) ((isRunPushed_iff_push hH h₂ _ _).2 rfl)
      ((isRunPushed_iff_push hH h₃ _ _).2 rfl) (g.isRunComposite hs')
  · rw [isScaledAt_iff hH (RootSet.isComap_comap f.operation D'), one_smul]

include hH in
/-- Over an isomorphism of algebras relative determinants of runs have one image. -/
theorem bijective_push {f : ChainPoint.Hom C C'} (hf : IsIso f.map) {D : RootSet C.operation}
    {D' : RootSet C'.operation} (h : RootSet.IsComap f.operation D D') :
    Function.Bijective (runPush (exists_runPushMap hH) f h) := by
  have := invertible_runDet_chainPoint hH C D
  have := invertible_runDet_chainPoint hH C' D'
  have hσ : Function.Bijective f.map.hom.toRingHom := ConcreteCategory.bijective_of_isIso f.map
  obtain ⟨q, hq, hq'⟩ := Hecke.exists_inverse_of_span
    (τ := (RingEquiv.ofBijective _ hσ).symm.toRingHom)
    (fun r => (RingEquiv.ofBijective _ hσ).symm_apply_apply r)
    (fun s => (RingEquiv.ofBijective _ hσ).apply_symm_apply s)
    (span_runPush (exists_runPushMap hH) f h)
  exact ⟨Function.LeftInverse.injective hq, Function.RightInverse.surjective hq'⟩

include hH in
/-- **Generators are pulled along maps to parts** over isomorphisms of algebras, when each run of
one input lies over one run of one of the parts. -/
theorem exists_isKept_family {ι : Type*} {A : ι → ChainPoint.{u, w} X (hopfGroup k H)}
    (gA : ∀ a, RunGenerators (A a)) (p : ∀ a, ChainPoint.Hom C (A a)) (hp : ∀ a, IsIso (p a).map)
    (he : ∀ D : RootSet C.operation, D.carrier.Subsingleton →
      ∃ a, ∃ D' : RootSet (A a).operation, RootSet.IsComap (p a).operation D D')
    (hu : ∀ {D : RootSet C.operation} {a b : ι} {D' : RootSet (A a).operation}
      {E' : RootSet (A b).operation}, RootSet.IsComap (p a).operation D D' →
        RootSet.IsComap (p b).operation D E' →
          (⟨a, D'⟩ : Σ a, RootSet (A a).operation) = ⟨b, E'⟩)
    (hs : ∀ {D : RootSet C.operation} {a : ι} {D' : RootSet (A a).operation},
      RootSet.IsComap (p a).operation D D' → D'.carrier.Subsingleton → D.carrier.Subsingleton) :
    ∃ g : RunGenerators C, ∀ a, IsKept g (gA a) (p a) := by
  choose i I hI using he
  have hγ : ∀ D hD, ∃ x : C.RunDet D,
      runPush (exists_runPushMap hH) (p (i D hD)) (hI D hD) x = (gA _).gen (I D hD) :=
    fun D hD => (bijective_push hH (hp _) (hI D hD)).2 _
  choose γ hγ using hγ
  obtain ⟨g, hg⟩ := exists_runGenerators hH C γ fun D hD => by
    have hb := bijective_push hH (hp _) (hI D hD)
    have hσ : Function.Bijective (p (i D hD)).map.hom.toRingHom :=
      have := hp (i D hD)
      ConcreteCategory.bijective_of_isIso (p (i D hD)).map
    have hm : ∀ r : C.algebra, runPush (exists_runPushMap hH) (p (i D hD)) (hI D hD) (r • γ D hD) =
        (p (i D hD)).map.hom.toRingHom r • (gA _).gen (I D hD) := fun r => by
      rw [map_smulₛₗ, hγ]
    refine ⟨fun r s e => hσ.1 (((gA _).bijective_smul (I D hD)).1 ?_), fun z => ?_⟩
    · have e' := congrArg (runPush (exists_runPushMap hH) (p (i D hD)) (hI D hD)) e
      exact (hm r).symm.trans (e'.trans (hm s))
    · obtain ⟨t, ht⟩ := ((gA _).bijective_smul (I D hD)).2
        (runPush (exists_runPushMap hH) (p (i D hD)) (hI D hD) z)
      obtain ⟨r, rfl⟩ := hσ.2 t
      exact ⟨r, hb.1 ((hm r).trans ht)⟩
  refine ⟨g, fun a => isKept_of_subsingleton hH fun D' hD' => ?_⟩
  have h := RootSet.isComap_comap (p a).operation D'
  have hD := hs h hD'
  rw [isScaledAt_iff hH h, one_smul, hg _ hD]
  have key : ∀ (x : Σ a, RootSet (A a).operation)
      (hx : RootSet.IsComap (p x.1).operation (RootSet.comap (p a).operation D') x.2),
      x = ⟨i _ hD, I _ hD⟩ →
        runPush (exists_runPushMap hH) (p x.1) hx (γ _ hD) = (gA x.1).gen x.2 := by
    rintro _ hx rfl
    exact hγ _ hD
  exact key ⟨a, D'⟩ h (hu h (hI _ hD))

/-- A map that keeps generators, with the trivial units. -/
@[reducible] def IsKept.scalars (h : IsKept g g' f) : Scalars g g' f :=
  scalarsOf (fun _ => 1) (fun _ => (mul_one 1).symm) fun D' => by
    rw [Units.val_one, one_pow]
    exact h D'

/-- Units for the roots of a composite. -/
@[simps! scalar]
def Scalars.comp (s : Scalars g g' f) (s' : Scalars g' g'' f') :
    Scalars g g'' (ChainPoint.Hom.comp f f') :=
  scalarsOf (fun D => Units.map f'.map.hom.toRingHom.toMonoidHom
    (s.scalar (RootSet.comap f'.operation D)) * s'.scalar D) (fun {D₁ D₂ D₃} h => by
      rw [s'.scalar_mul h, s.scalar_mul (h.comap (RootSet.isComap_comap _ D₁)
        (RootSet.isComap_comap _ D₂) (RootSet.isComap_comap _ D₃)), map_mul, mul_mul_mul_comm])
    fun D => by
      have h := (s.isScaledAt (RootSet.comap f'.operation D)).comp hH (s'.isScaledAt D)
      rw [map_pow, ← mul_pow] at h
      exact h

/-- Morphisms with the trivial roots are equal when the maps of chains and the units are. -/
theorem hom_congr {f₁ f₂ : ChainPoint.Hom C C'} (e : f₁ = f₂) (s₁ : Scalars g g' f₁)
    (s₂ : Scalars g g' f₂) (hs : ∀ D, s₁.scalar D = s₂.scalar D) : hom hH s₁ = hom hH s₂ := by
  subst e
  obtain ⟨c₁, _, _⟩ := s₁
  obtain ⟨c₂, _, _⟩ := s₂
  obtain rfl : c₁ = c₂ := funext hs
  rfl

theorem hom_comp_hom (s : Scalars g g' f) (s' : Scalars g' g'' f') :
    hom hH s ≫ hom hH s' = hom hH (s.comp hH s') :=
  hom_comp hH s s' (s.comp hH s') rfl fun _ => rfl

/-- Squares of morphisms with the trivial roots commute when those of the chains and of the units
do. -/
theorem hom_comp_eq {C₁ C₂ : ChainPoint.{u, w} X (hopfGroup k H)} {g₁ : RunGenerators C₁}
    {g₂ : RunGenerators C₂} {f₁ : ChainPoint.Hom C C₁} {f₁' : ChainPoint.Hom C₁ C'}
    {f₂ : ChainPoint.Hom C C₂} {f₂' : ChainPoint.Hom C₂ C'} (s₁ : Scalars g g₁ f₁)
    (s₁' : Scalars g₁ g' f₁') (s₂ : Scalars g g₂ f₂) (s₂' : Scalars g₂ g' f₂')
    (e : ChainPoint.Hom.comp f₁ f₁' = ChainPoint.Hom.comp f₂ f₂')
    (hs : ∀ D, (s₁.comp hH s₁').scalar D = (s₂.comp hH s₂').scalar D) :
    hom hH s₁ ≫ hom hH s₁' = hom hH s₂ ≫ hom hH s₂' := by
  rw [hom_comp_hom, hom_comp_hom]
  exact hom_congr hH e _ _ hs

include hH in
/-- The identity keeps generators. -/
theorem isKept_id (g : RunGenerators C) : IsKept g g (ChainPoint.Hom.id C) := by
  intro D
  rw [isScaledAt_iff hH (RootSet.isComap_id_iff.2 rfl), one_smul]
  exact Hecke.runPush_id (exists_runPushMap hH) (RootSet.isComap_id_iff.2 rfl) (g.gen D)

/-- The map of a root over the identity. -/
theorem hom_root_id (s : Scalars g g (ChainPoint.Hom.id C)) {D : RootSet C.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id C).operation D D) (x : C.algebra) :
    RootedChainPoint.Hom.root (hom hH s) h x = x * (s.scalar D : C.algebra) :=
  rfl

/-- The identity with the trivial units. -/
theorem hom_eq_id (s : Scalars g g (ChainPoint.Hom.id C)) (hs : ∀ D, s.scalar D = 1) :
    hom hH s = 𝟙 (g.rooted hH) := by
  refine RootedChainPoint.Hom.ext' rfl fun {D D'} h h' (x : C.algebra) => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h
  refine (hom_root_id hH s h x).trans ?_
  rw [hs, Units.val_one, mul_one]
  rfl

/-- **The sign of the only root.** -/
theorem isNegation_hom {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : RunGenerators C}
    (s : Scalars g g (ChainPoint.Hom.id C)) (hs : ∀ D, s.scalar D = -1)
    (h₀ : Nonempty (RootSet C.operation)) (h₁ : Subsingleton (RootSet C.operation)) :
    RootedChainPoint.IsNegation (hom hH s) := by
  refine ⟨h₀, h₁, rfl, fun {D D'} h e (x : C.algebra) => ?_⟩
  subst e
  refine (hom_root_id hH s h x).trans ?_
  rw [hs, Units.val_neg, Units.val_one, mul_neg_one]
  rfl

end SatakeTheory.RunGenerators
