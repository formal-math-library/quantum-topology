import Canon.Lemmas.SatakeTheory.Factorisation.ChainHom
import Canon.Lemmas.SatakeTheory.Factorisation.RootMaps
import Canon.Lemmas.SatakeTheory.Factorisation.RootSets
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem

/-!
# Morphisms into a chain with roots are morphisms into its parts

A chain with roots over an operation in which no Hecke input precedes another, with morphisms to
chains with roots over the parts of the inputs: the root of a run is the product of those of its
inputs, so a morphism into it over given maps of operations and of algebras is the same as
compatible morphisms into all parts.  Where the roots are concerned existence uses that relative
determinants are invertible, have images along morphisms and compose compatibly.

## Main results

* `SatakeTheory.Factorisation.rootedHom_ext`, `existsUnique_rootedHom`
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Factorisation

/-- A semilinear map of invertible modules with spanning image over an isomorphism of rings is
bijective. -/
theorem bijective_of_span {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
    (hσ : Function.Bijective σ) {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] [Module.Invertible R M] [Module.Invertible S N] {i : M →ₛₗ[σ] N}
    (hi : Submodule.span S (Set.range i) = ⊤) : Function.Bijective i := by
  let e := RingEquiv.ofBijective σ hσ
  obtain ⟨r, hr, -⟩ := existsUnique_semilinear_extension (τ := e.symm.toRingHom) hi
    (fun c => (e.symm_apply_apply c).symm) (LinearMap.id : M →ₗ[R] M)
  refine ⟨Function.LeftInverse.injective (g := r) hr, fun z => ?_⟩
  refine Submodule.span_induction (p := fun z _ => ∃ y, i y = z) (fun _ h => h)
    ⟨0, map_zero i⟩ (fun _ _ _ _ ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [map_add, hy, hy']⟩)
    (fun c _ _ ⟨y, hy⟩ => ?_) (hi.ge (Submodule.mem_top (x := z)))
  obtain ⟨d, rfl⟩ := hσ.2 c
  exact ⟨d • y, by rw [i.map_smulₛₗ, hy]⟩

/-- A composite of semilinear maps through an inverse is semilinear. -/
theorem exists_semilinear_lift {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {σ : R →+* S} {τ : S →+* T} {ν : R →+* T} (hν : ∀ c, ν c = τ (σ c)) {M N P : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]
    {p : N →ₛₗ[τ] P} (hp : Function.Bijective p) (g : M →ₛₗ[ν] P) :
    ∃ r : M →ₛₗ[σ] N, ∀ x, p (r x) = g x := by
  choose f hf using fun x => hp.2 (g x)
  exact ⟨{ toFun := f
           map_add' := fun x y => hp.1 (by rw [map_add, hf, hf, hf, map_add])
           map_smul' := fun c x => hp.1 (by rw [p.map_smulₛₗ, hf, hf, g.map_smulₛₗ, hν]) }, hf⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : RootedChainPoint.{u, w} k H X} (hρ : ∀ a b, ¬ Precedes A.chain.operation a b)
  {A' : heckeInputs A.chain.operation → RootedChainPoint.{u, w} k H X} (π : ∀ a, A ⟶ A' a)
  (hπ : ∀ a, IsInputPart (RootedChainPoint.Hom.chain (π a)).operation a.1)
  [∀ a, IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (π a)))]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The product of roots over the runs under given ones. -/
theorem isRootProduct_comap [IsProper X.hom] (B : RootedChainPoint.{u, w} k H X)
    {σ : FactorisationOperation.{w}} (o : B.chain.operation ⟶ σ) :
    IsRootProduct (M := fun D : RootSet σ => B.root (RootSet.comap o D)) fun {D₁ D₂ D₃} h =>
      B.mul (h.comap (RootSet.isComap_comap o D₁) (RootSet.isComap_comap o D₂)
        (RootSet.isComap_comap o D₃)) :=
  ⟨fun _ _ _ _ => B.mul_mul _ _ _ _, fun _ _ => B.mul_swap _ _⟩

omit [IsAlgClosed k] in
include π in
/-- The map of a root to the part of its input is bijective. -/
theorem bijective_partRoot (a : heckeInputs A.chain.operation) {D : RootSet A.chain.operation}
    {D' : RootSet (A' a).chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain (π a)).operation D D') :
    Function.Bijective ((π a).root h) := by
  have := A.invertible D
  have := (A' a).invertible D'
  exact bijective_of_span (ConcreteCategory.bijective_of_isIso
    (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (π a))))
    (RootedChainPoint.Hom.span_root (π a) h)

include hρ hπ in
/-- **A morphism into a chain with roots is determined by the operation, the map of algebras and
the composites with the morphisms to the parts.** -/
theorem rootedHom_ext {g g' : B ⟶ A}
    (ho : (RootedChainPoint.Hom.chain g).operation = (RootedChainPoint.Hom.chain g').operation)
    (hm : (RootedChainPoint.Hom.chain g).map = (RootedChainPoint.Hom.chain g').map)
    (h : ∀ a, g ≫ π a = g' ≫ π a) : g = g' := by
  have hc : RootedChainPoint.Hom.chain g = RootedChainPoint.Hom.chain g' :=
    chainHom_ext hρ (fun a => RootedChainPoint.Hom.chain (π a)) hπ ho hm
      fun a => congrArg RootedChainPoint.Hom.chain (h a)
  obtain ⟨c, r, hspan, hsq, hmul⟩ := g
  obtain ⟨c', r', hspan', hsq', hmul'⟩ := g'
  dsimp only at hc
  subst hc
  refine RootedChainPoint.Hom.ext' rfl fun {E D} e e' x => ?_
  obtain rfl := e.eq_comap
  refine LinearMap.congr_fun (?_ : r e = r' e') x
  clear x
  induction D using rootSet_induction hρ with
  | h₁ D hD =>
    obtain ⟨a, ha⟩ := exists_carrier_eq_singleton hD
    obtain ⟨D', hD'⟩ := (hπ a).exists_isComap ha
    refine LinearMap.ext fun x => (bijective_partRoot π a hD').1 ?_
    let g : B ⟶ A := ⟨c, r, hspan, hsq, hmul⟩
    let g' : B ⟶ A := ⟨c, r', hspan', hsq', hmul'⟩
    have e₁ : RootSet.IsComap (RootedChainPoint.Hom.chain (g ≫ π a)).operation
      (RootSet.comap c.operation D) D' := (RootSet.isComap_comap _ D).comp hD'
    exact (RootedChainPoint.Hom.comp_root g (π a) e₁ e hD' x).symm.trans
      ((rootedHom_root_congr (h a) e₁ e₁ x).trans
        (RootedChainPoint.Hom.comp_root g' (π a) e₁ e' hD' x))
  | @h₂ D₁ D₂ D₃ hs e₁ e₂ =>
    refine LinearMap.ext fun z => ?_
    have h₁ := RootSet.isComap_comap c.operation D₁
    have h₂ := RootSet.isComap_comap c.operation D₂
    obtain ⟨t, rfl⟩ := (B.mul_bijective (hs.comap h₁ h₂ e)).2 z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul x y =>
      rw [hmul h₁ h₂ e _ hs, hmul' h₁ h₂ e' _ hs, e₁ h₁ h₁, e₂ h₂ h₂]

include hρ hπ in
/-- **Compatible morphisms into the parts come from one into the chain with roots.** -/
theorem existsUnique_rootedHom
    (hinv : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (o : B.chain.operation ⟶ A.chain.operation) (φ : B.chain.algebra ⟶ A.chain.algebra)
    (hp : ∀ i, A.chain.points i = testHom φ ≫ B.chain.points (labelMap o i))
    (g : ∀ a, B ⟶ A' a)
    (hgo : ∀ a, (RootedChainPoint.Hom.chain (g a)).operation =
      o ≫ (RootedChainPoint.Hom.chain (π a)).operation)
    (hgm : ∀ a, (RootedChainPoint.Hom.chain (g a)).map =
      φ ≫ (RootedChainPoint.Hom.chain (π a)).map) :
    ∃! f : B ⟶ A, (RootedChainPoint.Hom.chain f).operation = o ∧
      (RootedChainPoint.Hom.chain f).map = φ ∧ ∀ a, f ≫ π a = g a := by
  obtain ⟨c, ⟨rfl, rfl, hc⟩, -⟩ := existsUnique_chainHom hρ
    (fun a => RootedChainPoint.Hom.chain (π a)) hπ o φ hp
    (fun a => RootedChainPoint.Hom.chain (g a)) hgo hgm
  let σ := c.map.hom.toRingHom
  have hg : ∀ a {D : RootSet A.chain.operation} {D' : RootSet (A' a).chain.operation},
      RootSet.IsComap (RootedChainPoint.Hom.chain (π a)).operation D D' →
        RootSet.IsComap (RootedChainPoint.Hom.chain (g a)).operation
          (RootSet.comap c.operation D) D' := fun a D D' h => by
    rw [hgo a]
    exact (RootSet.isComap_comap _ D).comp h
  have hν : ∀ a s, (RootedChainPoint.Hom.chain (g a)).map.hom.toRingHom s =
      (RootedChainPoint.Hom.chain (π a)).map.hom.toRingHom (σ s) := fun a s => by
    rw [hgm a]
    rfl
  choose a ha using fun (D : RootSet A.chain.operation) (hD : D.carrier.Subsingleton) =>
    exists_carrier_eq_singleton hD
  choose D' hD' using fun (D : RootSet A.chain.operation) (hD : D.carrier.Subsingleton) =>
    (hπ (a D hD)).exists_isComap (ha D hD)
  choose r₀ hr₀ using fun (D : RootSet A.chain.operation) (hD : D.carrier.Subsingleton) =>
    exists_semilinear_lift (σ := σ) (hν (a D hD)) (bijective_partRoot π _ (hD' D hD))
      ((g (a D hD)).root (hg _ (hD' D hD)))
  obtain ⟨r, ⟨hr, hrm⟩, -⟩ := existsUnique_rootMaps hρ (isRootProduct_comap B c.operation)
    (fun _ => B.mul_bijective _) (T := fun D => A.root D) (ν := fun h => A.mul h)
    ⟨fun _ _ _ _ => A.mul_mul _ _ _ _, fun _ _ => A.mul_swap _ _⟩ r₀
  -- on the run of one input the map is the given one followed by the inverse of the part's
  have hr' : ∀ (b : heckeInputs A.chain.operation) {D : RootSet A.chain.operation}
      {E : RootSet (A' b).chain.operation}
      (h : RootSet.IsComap (RootedChainPoint.Hom.chain (π b)).operation D E) (x),
      (π b).root h (r D x) = (g b).root (hg b h) x := fun b D E h x => by
    have hD : D.carrier.Subsingleton := (hπ b).carrier_eq_of_isComap h ▸ Set.subsingleton_singleton
    obtain rfl : b = a D hD := Subtype.ext (Set.singleton_eq_singleton_iff.1
      (((hπ b).carrier_eq_of_isComap h).symm.trans (ha D hD)))
    obtain rfl := (hπ _).eq_of_rootSet E (D' D hD)
    rw [hr D hD]
    exact hr₀ D hD x
  choose p hp_span hp_iff using fun D =>
    hpush c (D := RootSet.comap c.operation D) (E := D) (RootSet.isComap_comap _ D)
  have hsq : ∀ D x y, A.square D (r D x ⊗ₜ r D y) = p D (B.square _ (x ⊗ₜ y)) := by
    intro D
    induction D using rootSet_induction hρ with
    | h₁ D hD =>
      intro x y
      obtain ⟨b, hb⟩ := exists_carrier_eq_singleton hD
      obtain ⟨E, hE⟩ := (hπ b).exists_isComap hb
      obtain ⟨q, hq, hq'⟩ := hpush (RootedChainPoint.Hom.chain (π b)) hE
      have := hinv A.chain D
      have := hinv (A' b).chain E
      refine (bijective_of_span (ConcreteCategory.bijective_of_isIso
        (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (π b)))) hq).1 ?_
      obtain ⟨q₁, -, hq₁⟩ := hpush (RootedChainPoint.Hom.chain (g b)) (hg b hE)
      have e₁ : q₁ (B.square _ (x ⊗ₜ y)) = q (p D (B.square _ (x ⊗ₜ y))) := by
        refine (hq' _ _).1 ?_
        have e₂ : RootSet.IsComap (ChainPoint.Hom.comp c
            (RootedChainPoint.Hom.chain (π b))).operation (RootSet.comap c.operation D) E :=
          (RootSet.isComap_comap _ D).comp hE
        obtain ⟨q₂, -, hq₂⟩ := hpush (ChainPoint.Hom.comp c
          (RootedChainPoint.Hom.chain (π b))) e₂
        have e₃ := (hq₂ _ _).1 (isRunPushed_comp c _ (RootSet.isComap_comap _ D) hE e₂
          ((hp_iff D _ _).2 rfl) ((hq' _ _).2 (rfl : q (p D (B.square _ (x ⊗ₜ y))) = _)))
        have key : ∀ {f : ChainPoint.Hom B.chain (A' b).chain}
            (e : ChainPoint.Hom.comp c (RootedChainPoint.Hom.chain (π b)) = f)
            (h : RootSet.IsComap f.operation (RootSet.comap c.operation D) E) {u v},
            ChainPoint.IsRunPushed f h u v → v = q₂ u := by
          rintro _ rfl h u v huv
          exact (hq₂ u v).1 huv
        refine (hq' _ _).2 ?_
        exact (key (hc b) (hg b hE) ((hq₁ _ _).2 rfl)).trans e₃.symm
      rw [← (hq' _ _).1 (RootedChainPoint.Hom.root_square (π b) hE (r D x) (r D y)), hr' b hE,
        hr' b hE, (hq₁ _ _).1 (RootedChainPoint.Hom.root_square (g b) (hg b hE) x y), e₁]
    | @h₂ D₁ D₂ D₃ h e₁ e₂ =>
      intro x y
      have h₁' := RootSet.isComap_comap c.operation D₁
      have h₂' := RootSet.isComap_comap c.operation D₂
      have h₃' := RootSet.isComap_comap c.operation D₃
      obtain ⟨t, rfl⟩ := (B.mul_bijective (h.comap h₁' h₂' h₃')).2 x
      obtain ⟨s, rfl⟩ := (B.mul_bijective (h.comap h₁' h₂' h₃')).2 y
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
      | tmul x₁ x₂ =>
        induction s using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.tmul_zero]
        | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, hs, hs']
        | tmul y₁ y₂ =>
          obtain ⟨m, hm⟩ := hmul A.chain h
          rw [hrm h, hrm h, (hm _ _ _).1 (A.square_mul h (r D₁ x₁) (r D₁ y₁) (r D₂ x₂) (r D₂ y₂)),
            e₁, e₂]
          exact ((hm _ _ _).1 (hcomp c h₁' h₂' h₃' _ h ((hp_iff D₁ _ _).2 rfl)
            ((hp_iff D₂ _ _).2 rfl) ((hp_iff D₃ _ _).2 rfl)
            (B.square_mul (h.comap h₁' h₂' h₃') x₁ y₁ x₂ y₂))).symm
  let f : B ⟶ A :=
    { chain := c
      root := fun {E D} h => (r D).comp (B.rootCast h.eq_comap)
      span_root := fun {E D} h => by
        obtain rfl := h.eq_comap
        have := A.invertible D
        have := hinv A.chain D
        exact LanglandsTheory.Hecke.span_range_of_square (B.square_bijective _).surjective
          (A.square_bijective D).surjective (hp_span D) (hsq D)
      root_square := fun {E D} h => by
        obtain rfl := h.eq_comap
        exact fun x y => (hp_iff D _ _).2 (hsq D x y)
      root_mul := fun {E₁ E₂ E₃ D₁ D₂ D₃} e₁ e₂ e₃ h h' x y => by
        obtain rfl := e₁.eq_comap
        obtain rfl := e₂.eq_comap
        obtain rfl := e₃.eq_comap
        exact hrm h' x y }
  have hf : ∀ b, f ≫ π b = g b := fun b => RootedChainPoint.Hom.ext' (hc b) fun {E D} h h' x => by
    obtain rfl := h.of_comp.eq_comap.trans rfl
    obtain ⟨D₀, hD₀⟩ : ∃ D₀, RootSet.IsComap (RootedChainPoint.Hom.chain (π b)).operation D₀ D :=
      ⟨_, RootSet.isComap_comap _ D⟩
    obtain rfl := hD₀.eq_comap
    exact (RootedChainPoint.Hom.comp_root f (π b) h (RootSet.isComap_comap _ _)
      (RootSet.isComap_comap _ D) x).trans (hr' b (RootSet.isComap_comap _ D) x)
  refine ⟨f, ⟨rfl, rfl, hf⟩, fun f' ⟨ho', hm', hf'⟩ => rootedHom_ext hρ π hπ ho' hm' fun b => ?_⟩
  rw [hf' b, hf b]

end SatakeTheory.Factorisation
