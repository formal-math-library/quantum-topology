import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.KeptGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.LineUnits
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignSteps
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignDiagram

/-!
# Turns of steps are joined to the identity

An automorphism of a step by units on its discs is joined to the identity by the automorphisms by
the units on the line from one to them, over the part of the line where their value is invertible.
On the root of the step these act by a power of the value.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.isJoinedToId_hom`: automorphisms of chains with trivial roots.
* `SatakeTheory.SpacedSteps.exists_scalars_turn`: the action on the root of a step.
* `SatakeTheory.SpacedSteps.isJoinedToId_turn`: automorphisms of steps by units.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsTheory.UnitAssociative (steps)
open scoped Polynomial

namespace SatakeTheory

/-- **The line over a field without the zero of a function** that is one at zero and invertible at
one, with its points zero and one. -/
theorem exists_line {k : Type u} [Field k] (R : CommAlgCat.{u} k) (hR : IsField R) (c : Rˣ) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (f : K[X]) (eK : R ≅ CommAlgCat.of k K)
      (β : R ⟶ CommAlgCat.of k (Localization.Away f)) (t : Localization.Away f)
      (ψ : Fin 2 → (CommAlgCat.of k (Localization.Away f) ⟶ R)), f ≠ 0 ∧
        (∀ r, β.hom (eK.inv.hom r) = algebraMap K[X] _ (Polynomial.C r)) ∧
        (∀ i, β ≫ ψ i = 𝟙 R) ∧ (ψ 0).hom t = 0 ∧ (ψ 1).hom t = 1 ∧
        IsUnit (1 + t * (β.hom (c : R) - 1)) := by
  let F : Field R := hR.toField
  let f : R[X] := 1 + Polynomial.X * (Polynomial.C (c : R) - 1)
  have hf : ∀ r : R, (Polynomial.aeval r f : R) = 1 + r * (c - 1) := fun r => by simp [f]
  let θ : R →ₐ[k] Localization.Away f :=
    (IsScalarTower.toAlgHom k R[X] _).comp ((Polynomial.CAlgHom : R →ₐ[R] R[X]).restrictScalars k)
  have hi : ∀ i : Fin 2, IsUnit (Polynomial.aeval (i : R) f : R) := fun i => by
    rw [hf]
    match i with
    | 0 => simp
    | 1 => simp
  let e (i : Fin 2) : Localization.Away f →ₐ[k] R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f)
      (f := (Polynomial.aeval (i : R)).restrictScalars k) (by
        rintro ⟨_, n, rfl⟩
        exact (map_pow (Polynomial.aeval (i : R)) f n) ▸ (hi i).pow n)
  have he : ∀ i (g : R[X]), e i (algebraMap R[X] _ g) = Polynomial.aeval (i : R) g := fun i g =>
    IsLocalization.lift_eq _ g
  refine ⟨R, F, inferInstance, f, Iso.refl _, CommAlgCat.ofHom θ,
    algebraMap R[X] _ Polynomial.X, fun i => CommAlgCat.ofHom (e i), fun h => ?_, fun r => rfl,
    fun i => ?_, (he 0 _).trans (by simp), (he 1 _).trans (by simp), ?_⟩
  · have := hf 0
    rw [h] at this
    simp at this
  · refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    exact (he i _).trans (Polynomial.aeval_C _ _)
  · have h : algebraMap R[X] (Localization.Away f) f =
      1 + algebraMap R[X] _ Polynomial.X * (algebraMap R[X] _ (Polynomial.C (c : R)) - 1) := by
      simp [f]
    exact h ▸ IsLocalization.Away.algebraMap_isUnit f

namespace SpacedSteps

section Step

variable {k : Type u} [Field k] {K R R' : CommAlgCat.{u} k} {X : Over (Spec (CommRingCat.of k))}
  {p : ChartedPoint K X} {a : Fin 2} {φ : K ⟶ R}

/-- Runs of multiplicity one are no composites. -/
theorem not_isSplit_of_multiplicity {ρ : FactorisationOperation.{w}}
    {e : Fin ρ.src.index.card → Label ρ → ℤ} {j : Label ρ}
    (h : ∀ D : RootSet ρ, setMultiplicity e D.carrier j = 1) {D₁ D₂ D₃ : RootSet ρ} :
    ¬ RootSet.IsSplit D₁ D₂ D₃ := fun hs => by
  have h₃ : setMultiplicity e D₁.carrier j + setMultiplicity e D₂.carrier j = 1 :=
    (finsum_mem_union hs.disjoint (Set.toFinite _) (Set.toFinite _)).symm.trans
      (hs.union_eq ▸ h D₃)
  rw [h, h] at h₃
  exact absurd h₃ (by decide)

/-- A run of a step is the step. -/
theorem carrier_step (D : RootSet (partAt (𝟙 (steps.{w} 2)) a)) : D.carrier = {a} := by
  have h : ∀ b ∈ D.carrier, b = a := fun b hb =>
    Option.some_injective _ (D.subset_heckeInputs hb).2
  obtain ⟨b, hb⟩ := D.nonempty
  exact Set.Subset.antisymm h fun b' hb' => (hb'.trans (h b hb).symm) ▸ hb

/-- A step has multiplicity one. -/
theorem setMultiplicity_step (D : RootSet (partAt (𝟙 (steps.{w} 2)) a)) :
    setMultiplicity (stepAt (c := p.value) a φ).multiplicity D.carrier (0 : Fin 1) = 1 := by
  rw [carrier_step D]
  exact finsum_mem_singleton.trans (if_pos rfl)

/-- Units on the discs of a step return under a retraction of algebras. -/
theorem mapUnits_stepMap [IsProper X.hom] {φ' : K ⟶ R'} {β : R ⟶ R'} {ψ : R' ⟶ R} (h : φ ≫ β = φ')
    (h' : φ' ≫ ψ = φ) (e : β ≫ ψ = 𝟙 R) (w : DiscUnits ((stepAt.{u, w} a φ).disjoint_points p)) :
    (stepMap ψ a h').mapUnits p ((stepMap β a h).mapUnits p w) = w := by
  refine DiscUnits.ext (funext fun n => ?_)
  refine (mapUnit_mapUnit _ _ (nodeLift _ _ ((stepMap β a h).points_eq p) _ ≫
    nodeLift _ _ ((stepMap ψ a h').points_eq p) n) rfl _).trans ?_
  exact w.mapUnit_of_eq ((ChainNode.lift_id _).trans (ChainNode.lift_id n)) _ e

end Step

end SpacedSteps

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

/-- **Automorphisms of chains with trivial roots are joined to the identity** by automorphisms over
a localisation of the line. -/
theorem isJoinedToId_hom {C P : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : RunGenerators C}
    {g' : RunGenerators P} {m : ChainPoint.Hom C C} (s : RunGenerators.Scalars g g m) {K : Type u}
    [Field K] [Algebra k K] {f : K[X]} (hf : f ≠ 0) (eK : C.algebra ≅ CommAlgCat.of k K)
    (eP : P.algebra ≅ CommAlgCat.of k (Localization.Away f)) {β : ChainPoint.Hom C P}
    (hβ : RunGenerators.IsKept g g' β) (e : Fin 2 → ChainPoint.Hom P C)
    (he : ∀ i, ChainPoint.Hom.comp β (e i) = ChainPoint.Hom.id C)
    (he' : ∀ i, (e i).operation ≫ β.operation = 𝟙 P.operation)
    (hK : ∀ c, eP.hom.hom (β.map.hom (eK.inv.hom c)) = algebraMap K[X] _ (Polynomial.C c))
    {f' : ChainPoint.Hom P P} (ho : f'.operation = 𝟙 _) (hm : f'.map = 𝟙 _)
    (s' : RunGenerators.Scalars g' g' f') (h₀ : ChainPoint.Hom.comp f' (e 0) = e 0)
    (h₁ : ChainPoint.Hom.comp f' (e 1) = ChainPoint.Hom.comp (e 1) m)
    (hs₀ : ∀ D, (e 0).map.hom (s'.scalar (RootSet.comap (e 0).operation D) : P.algebra) = 1)
    (hs₁ : ∀ D, (e 1).map.hom (s'.scalar (RootSet.comap (e 1).operation D) : P.algebra) =
      s.scalar D) : IsJoinedToId (RunGenerators.hom hH s) := by
  have hk : ∀ i, RunGenerators.IsKept g' g (e i) := fun i D =>
    (RunGenerators.isScaledAt_comp_iff hH (hβ _)).1
      ((congrArg (fun f => RunGenerators.IsScaledAt g g f D 1) (he i)).mpr
        (RunGenerators.isKept_id hH g D))
  refine ⟨K, _, _, f, g'.rooted hH, eK, eP, RunGenerators.hom hH hβ.scalars,
    fun i => RunGenerators.hom hH (hk i).scalars, RunGenerators.hom hH s', hf, fun i => ?_, he', hK,
    ho, hm, ?_, ?_⟩
  · rw [RunGenerators.hom_comp_hom]
    exact (RunGenerators.hom_congr hH (he i) _ (RunGenerators.isKept_id hH g).scalars fun D =>
      (mul_one _).trans (map_one _)).trans (RunGenerators.hom_eq_id hH _ fun _ => rfl)
  · rw [RunGenerators.hom_comp_hom]
    exact RunGenerators.hom_congr hH h₀ _ _ fun D => (mul_one _).trans (Units.ext (hs₀ D))
  · refine RunGenerators.hom_comp_eq hH _ _ _ _ h₁ fun D => ?_
    refine (mul_one _).trans ((Units.ext (hs₁ D)).trans ?_)
    exact ((congrArg (· * s.scalar D) (map_one _)).trans (one_mul _)).symm

namespace SpacedSteps

variable {K R : CommAlgCat.{u} k} {p : ChartedPoint K X} {a : Fin 2} {φ : K ⟶ R}
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)
  {m : ℤ} (hm : ∀ (A : SpacedSteps.{u, u + 1} p.value) (w : DiscUnits (A.disjoint_points p))
    {c : A.algebraˣ} (_ : A.HasValue p w c) {D : RootSet A.operation}
    (h : RootSet.IsComap (𝟙 A.operation) D D) (j : Label A.operation) (_ : ∀ i, i = j)
    (_ : setMultiplicity A.multiplicity D.carrier j = 1) (ω : (A.chain p T l).RunDet D),
    ChainPoint.IsRunPushed (turn p T l w) h ω
      ((show (A.chain p T l).algebra from (c ^ (2 * m) : A.algebraˣ).val) • ω))

include hH hm in
/-- Units for the roots of runs of multiplicity one under the automorphism by units on the discs. -/
theorem exists_scalars_turn {A : SpacedSteps.{u, u + 1} p.value} {j : Label A.operation}
    (hj : ∀ i, i = j)
    (hA : ∀ D : RootSet A.operation, setMultiplicity A.multiplicity D.carrier j = 1)
    {w : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ} (hc : A.HasValue p w c)
    (g : RunGenerators (A.chain p T l)) :
    ∃ s : RunGenerators.Scalars g g (turn p T l w), ∀ D, s.scalar D = c ^ m := by
  have e : (c ^ (2 * m) : A.algebraˣ).val = (c ^ m : A.algebraˣ).val ^ 2 := by
    rw [mul_comm, zpow_mul]
    rfl
  refine ⟨RunGenerators.scalarsOf (fun _ => c ^ m) (fun {D₁ D₂ D₃} h => ?_) fun D => ?_,
    fun _ => rfl⟩
  · exact (not_isSplit_of_multiplicity hA h).elim
  · have h : RootSet.IsComap (𝟙 A.operation) D D := RootSet.isComap_id_iff.2 rfl
    have key := hm A w hc h j hj (hA D) (g.gen D)
    rw [e] at key
    exact (RunGenerators.isScaledAt_iff hH h _).2
      ((RunGenerators.isRunPushed_iff_push hH h _ _).1 key)

include hm in
/-- **The automorphism of a step by units on its discs is joined to the identity.** -/
theorem isJoinedToId_turn (hR : IsField R)
    {w : DiscUnits ((stepAt.{u, u + 1} a φ).disjoint_points p)} {c : Rˣ}
    (hc : (stepAt a φ).HasValue p w c) {g : RunGenerators ((stepAt a φ).chain p T l)}
    (s : RunGenerators.Scalars g g (turn p T l w)) (hs : ∀ D, s.scalar D = c ^ m) :
    IsJoinedToId (RunGenerators.hom hH s) := by
  obtain ⟨K', _, _, f, eK, β, t, ψ, hf, hβ, hψ, h₀, h₁, ht⟩ := exists_line R hR c
  let A := stepAt.{u, u + 1} (c := p.value) a φ
  let B := stepAt.{u, u + 1} (c := p.value) a (φ ≫ β)
  let b : A.Hom B := stepMap β a rfl
  let e (i : Fin 2) : B.Hom A := stepMap (ψ i) a (by rw [Category.assoc, hψ, Category.comp_id])
  obtain ⟨g', hg'⟩ := RunGenerators.exists_isKept hH g (b.chain p T l)
  have hv := hc.mapUnits b
  let y := (b.mapUnits p w).lineUnits t
    (hv.isUnit_lineFunction (j := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) ht)
  have hy : B.HasValue p y ht.unit := hv.lineUnits _ ht.unit_spec
  obtain ⟨s', hs'⟩ := exists_scalars_turn hH T l hm (A := B) (j := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) setMultiplicity_step hy g'
  have hy₀ : (e 0).mapUnits p y = 1 := (e 0).mapUnits_lineUnits_of_eq_zero p _ t _ h₀
  have hy₁ : (e 1).mapUnits p y = w := ((e 1).mapUnits_lineUnits_of_eq_one p _ t _ h₁).trans
    (mapUnits_stepMap rfl _ (hψ 1) w)
  have h₀' : (ψ 0).hom (ht.unit : Localization.Away f) = 1 := by
    rw [ht.unit_spec, map_add, map_one, map_mul, h₀, zero_mul, add_zero]
  have h₁' : (ψ 1).hom (ht.unit : Localization.Away f) = c := by
    have e₁ : (ψ 1).hom (β.hom (c : R)) = c := congrArg (fun f => f.hom (c : R)) (hψ 1)
    rw [ht.unit_spec, map_add, map_one, map_mul, h₁, one_mul, map_sub, map_one, e₁, add_sub_cancel]
  have hz : ∀ (i : Fin 2) {r : Rˣ}, (ψ i).hom (ht.unit : Localization.Away f) = r →
      (ψ i).hom (ht.unit ^ m : (Localization.Away f)ˣ).val = (r ^ m : Rˣ).val := fun i r h =>
    congrArg Units.val ((map_zpow (Units.map (ψ i).hom.toRingHom.toMonoidHom) ht.unit m).trans
      (congrArg (· ^ m) (Units.ext h)))
  refine isJoinedToId_hom hH s hf eK (Iso.refl _) hg' (fun i => (e i).chain p T l) (fun i => ?_)
    (fun i => Category.comp_id (𝟙 (partAt (𝟙 (steps.{u + 1} 2)) a))) (fun r => hβ r)
    (f' := turn p T l y) rfl rfl s' ?_ ?_ (fun D => ?_) fun D => ?_
  · exact (Hom.comp_chain p T l b (e i) (isExact_id_left _)).trans ((congrArg (Hom.chain p T l)
      (Hom.ext (Category.comp_id _) (hψ i))).trans (Hom.id_chain p T l A))
  · rw [turn_comp_chain, hy₀, turn_one, ChainPoint.Hom.comp_id]
  · rw [turn_comp_chain, hy₁]
  · rw [hs']
    exact (hz 0 (r := 1) h₀').trans (congrArg Units.val (one_zpow m))
  · rw [hs', hs]
    exact hz 1 h₁'

end SpacedSteps

end SatakeTheory
