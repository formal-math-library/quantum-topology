import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.DeepBundles.InducedZeroSection
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalChart
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPointNear

/-!
# Contracting charts of the stack of bundles for a parabolic subgroup

Let `P` be the attractor of a one-parameter group of a torus in an affine group `G` in
characteristic zero, with Levi subgroup `M`. Let `V` be a bundle for `M` such that the radical of
`Lie P` has no sections. Then, for a smooth chart of the stack of `M`-bundles near `V`, the bundles
for `P` with a bundle of the chart for `M` form a contracting chart of the stack of `P`-bundles.
Its zero section consists of the bundles that come from `M`.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.of_isInitial`: universal points.
* `MainEquivalence.exists_contractingChart_parabolic`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Tori
open scoped TensorProduct

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra

namespace DerivedGeometry.ClassicalPrestack

/-- Universal points over points that lift infinitesimally lift infinitesimally. -/
theorem HasInfinitesimalLifting.of_isInitial {k : Type u} [CommRing k] {P M : ClassicalPrestack k}
    {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory} {x : M.obj} (hx : M.HasInfinitesimalLifting x)
    {b : StructuredArrow x q.toFunctor} (hb : Limits.IsInitial b) :
    P.HasInfinitesimalLifting b.right := fun t t₀ p hp hp' f ↦ by
  obtain ⟨g, hg⟩ := hx (q.map p) (q.w ▸ hp :) (q.w ▸ hp' :) (b.hom ≫ q.map f)
  let g' := hb.to (StructuredArrow.mk g)
  have hg' : b.hom ≫ q.map (g'.right ≫ p) = b.hom ≫ q.map f := by
    rw [q.map_comp, ← Category.assoc, StructuredArrow.w g']
    exact hg
  exact ⟨g'.right, congrArg (·.right) (hb.hom_ext
    (StructuredArrow.homMk (f' := StructuredArrow.mk (b.hom ≫ q.map f)) (g'.right ≫ p) hg')
    (StructuredArrow.homMk f rfl))⟩

/-- Infinitesimal lifting passes along isomorphisms of points. -/
theorem hasInfinitesimalLifting_of_iso {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {a b : X.obj} (e : a ≅ b) (ha : X.HasInfinitesimalLifting a) : X.HasInfinitesimalLifting b :=
  fun t t₀ p hp hp' f ↦ by
    obtain ⟨g, hg⟩ := ha p hp hp' (e.hom ≫ f)
    exact ⟨e.inv ≫ g, by rw [Category.assoc, hg, e.inv_hom_id_assoc]⟩

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

/-- Transformations of maps of prestacks in groupoids are isomorphisms at all points. -/
theorem isIso_app {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (c : F ⟶ G) (a : Y.obj) : IsIso (c.app a) := by
  have : IsIso (Z.p.map (c.app a)) := by
    rw [map_app_eq_eqToHom]
    infer_instance
  exact ClassicalPrestack.isIso_of_isIso_map _

/-- Induction along the identity is the identity. -/
theorem exists_iso_inducedFunctor_self {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {q : G ⟶ G} [IsMonHom q] (hq : q = 𝟙 G)
    (F : BunPoint X G) :
    ∃ m : F ≅ (inducedFunctor X q).obj F, m.hom.map = 𝟙 F.algebra := by
  subst hq
  obtain ⟨a⟩ := nonempty_hom_bunStackMap_id X G
  have : IsIso (a.app F) := isIso_app a F
  exact ⟨@asIso _ _ _ _ (a.app F) this, map_app_eq_eqToHom a F⟩

variable {k H Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **The contracting chart of the stack of bundles for a parabolic subgroup** at a bundle of its
Levi subgroup. -/
theorem exists_contractingChart_parabolic
    {F V : BunPoint X (leviGroup (innerAction φ) l)} (v : F ⟶ V)
    (hV : Function.Bijective (algebraMap k V.algebra))
    (A : Restriction C V) {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {y : Fin n → Y}
    (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (y j)) {c : Fin n → Fin n → H}
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    (h₀ : ∀ {m : ℕ} (s : Fin m → Fin n), Function.Injective s →
      (∀ i, i ∈ Set.range s ↔ 0 < l (y i)) → A.family.sections
        (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
          (normalComatrix _ l c s i j)) 0 = ⊥) :
    ∃ s : F.algebra, IsUnit (v.map.hom s) ∧
      ∀ {F' : BunPoint X (leviGroup (innerAction φ) l)} (p : F ⟶ F'), IsUnit (p.map.hom s) →
        Algebra.Smooth k F'.algebra →
        (bunStack X (leviGroup (innerAction φ) l)).HasInfinitesimalLifting F' →
        ∃ (E : Reductions F')
          (d : (bunStack X (parabolicGroup (innerAction φ) l)).ContractingChart)
          (g : E.right ≅ d.point) (q : F'.algebra →ₐ[k] d.base),
          Nonempty (Limits.IsInitial E) ∧ Function.Bijective q ∧
          (∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
            MvPolynomial.C (q a)) ∧
          ∀ (e : BunPoint X (parabolicGroup (innerAction φ) l)) (f : E.right ⟶ e),
            Function.Bijective (algebraMap k e.algebra) →
            (d.zeroIdeal.map ((bunStack X _).p.map (g.inv ≫ f)).hom ≠ ⊤ ↔
              ∃ W, Nonempty
                ((inducedFunctor X (leviToParabolic (innerAction φ) l)).obj W ⟶ e)) := by
  classical
  let e := Fintype.equivFin {i // 0 < l (y i)}
  have hs₀ : Function.Injective fun j ↦ (e.symm j).1 :=
    Subtype.val_injective.comp e.symm.injective
  have hr₀ (i) : (i ∈ Set.range fun j ↦ (e.symm j).1) ↔ 0 < l (y i) :=
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).2, fun h ↦ ⟨e ⟨i, h⟩, by simp⟩⟩
  let B := restriction C F
  let f₀ : (⟨F.algebra, B.family⟩ : ChartFamily _ C.toTwoChartCurve) ⟶ ⟨V.algebra, A.family⟩ :=
    ⟨v.map, B.hom A v⟩
  have hV' : IsField V.algebra :=
    (RingEquiv.ofBijective (algebraMap k V.algebra) hV).symm.toMulEquiv.isField (Field.toIsField k)
  obtain ⟨g₀, hg₀, d, w, hw, hU⟩ :=
    exists_forall_isUniversalPoint φ l hb hc hs₀ hr₀ f₀ hV' (h₀ _ hs₀ hr₀)
  refine ⟨g₀, ?_, fun {F'} p hp hs hF' ↦ ?_⟩
  · let := hV'.toField
    exact isUnit_iff_ne_zero.2 hg₀
  let A' := restriction C F'
  let p' : (⟨F.algebra, B.family⟩ : ChartFamily _ C.toTwoChartCurve) ⟶ ⟨F'.algebra, A'.family⟩ :=
    ⟨p.map, B.hom A' p⟩
  let J := BialgHom.id k (H ⧸ attractorIdeal (innerAction φ) l)
  have hJ : groupMap J = 𝟙 _ := algHomEquivSpec_id
  obtain ⟨E, d, g, q, hI, hq, hg, hz⟩ := exists_contractingChart_of_isUniversalPoint (π := J)
    (inclusionHom_leviHom _ l) (exists_homAlong_comp_eq_id _) hs A' hw
    (fun u e he ↦ hU p' u e hp he) fun {E} hE ↦ by
      obtain ⟨κ, -⟩ := exists_iso_inducedFunctor_self hJ E.right
      exact ClassicalPrestack.hasInfinitesimalLifting_of_iso κ
        (hF'.of_isInitial (q := bunStackMap X (parabolicToLevi _ l)) hE)
  obtain ⟨κ, hκ⟩ := exists_iso_inducedFunctor_self hJ E.right
  have hκ' : κ.inv.map = 𝟙 E.right.algebra := by
    have := congrArg BunPoint.Hom.map κ.inv_hom_id
    exact (Category.comp_id _).symm.trans ((congrArg (κ.inv.map ≫ ·) hκ).symm.trans this)
  exact ⟨E, d, κ ≪≫ g, q, hI, hq, fun a ↦ (congrArg (fun m ↦ d.coordinates
    ((m ≫ g.hom.map).hom (E.hom.map.hom a))) hκ).trans (hg a), fun e f he ↦ (iff_of_eq (congrArg
      (fun m ↦ d.zeroIdeal.map ((g.inv.map ≫ m) ≫ f.map).hom ≠ ⊤) hκ')).trans (hz e f he)⟩

end MainEquivalence

end
