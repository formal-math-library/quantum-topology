/-
Functors of Turaev's construction up to isomorphism and rescaled glueings.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Which rescalings of glueings are harmless

The relation of Turaev's construction is one up to isomorphism of modular functors.  Scaling the
space of a labelled surface by the product of scalars of the labels at its points carries a
modular functor to the one whose glueing is rescaled by the products at dual labels, so every
rescaling with equal scalars at dual labels gives an isomorphic functor of the construction.

## Main results

* `QuantisationTheory.SkeinFunctor.isTuraevModularFunctor_of_isomorphism`: the invariance.
* `QuantisationTheory.SkeinFunctor.nonempty_isomorphism_rescale`: symmetric rescalings.
* `QuantisationTheory.SkeinFunctor.isTuraevModularFunctor_rescale`: they stay in the construction.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The product of the scalars of the labels at the marked points. -/
def pointWeight (a : Λ → ℂˣ) (X : Labeled Λ) : ℂˣ :=
  ∏ x : X.toMarkedSurface.points, a (X.label x)

omit [LabelSet Λ] [Finite Λ] in
/-- A morphism keeps the weight. -/
theorem pointWeight_eq_of_hom (a : Λ → ℂˣ) {X Y : Labeled Λ} (f : X ⟶ Y) :
    pointWeight a X = pointWeight a Y := by
  obtain ⟨h, hh⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  let g : X.toMarkedSurface.points → Y.toMarkedSurface.points := fun x =>
    ⟨h.1 x, (h.2.apply_mem_points_iff x).2 x.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x x' e => Subtype.ext (h.1.injective (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := h.1.surjective (y : Y.toMarkedSurface.surface.carrier)
    exact ⟨⟨x, (h.2.apply_mem_points_iff x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  exact (Fintype.prod_bijective g hg _ _ fun x => congrArg a (f.preservesLabels h hh x).symm)

omit [LabelSet Λ] [Finite Λ] in
/-- The weight of a union is the product. -/
theorem pointWeight_sum (a : Λ → ℂˣ) (X Y : Labeled Λ) :
    pointWeight a (X.sum Y) = pointWeight a X * pointWeight a Y := by
  let g : X.toMarkedSurface.points ⊕ Y.toMarkedSurface.points → (X.sum Y).toMarkedSurface.points :=
    Sum.elim (X.toMarkedSurface.sumInl Y.toMarkedSurface)
      (X.toMarkedSurface.sumInr Y.toMarkedSurface)
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (x | y) (x' | y') e <;> have e' := congrArg Subtype.val e
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective e'))
      · exact absurd e' Sum.inl_ne_inr
      · exact absurd e' Sum.inr_ne_inl
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective e'))
    · rintro ⟨x | y, h⟩
      · exact ⟨Sum.inl ⟨x, Finset.inl_mem_disjSum.1 h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨y, Finset.inr_mem_disjSum.1 h⟩, rfl⟩
  exact (Fintype.prod_bijective g hg
    (Sum.elim (fun x => a (X.label x)) fun y => a (Y.label y))
    (fun z => a ((X.sum Y).label z)) (by rintro (x | y) <;> rfl)).symm.trans
      (Fintype.prod_sum_type _)

omit [Finite Λ] in
/-- Cutting a glued surface multiplies the weight by the scalars of the two new labels. -/
theorem pointWeight_label (a : Λ → ℂˣ) {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (μ : Λ) :
    pointWeight a (Labeled.mk S (G.label l μ)) =
      a μ * a (LabelSet.dual μ) * pointWeight a (Labeled.mk S' l) := by
  classical
  let g : Bool ⊕ S'.points → S.points :=
    Sum.elim (fun b => if b then p else q) fun y => ⟨G.collapse y, ((G.mem_points_iff y).1 y.2).2⟩
  have hne : ∀ y : S'.points, G.collapse y ≠ p ∧ G.collapse y ≠ q := fun y => by
    simpa using G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1
  have hpq : p ≠ q := G.isGlueingMap.1
  have hg : Function.Bijective g := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (b | y) (b' | y') e
      · cases b <;> cases b' <;> simp_all [g, hpq.symm]
      · cases b
        · exact absurd (congrArg Subtype.val e).symm (hne y').2
        · exact absurd (congrArg Subtype.val e).symm (hne y').1
      · cases b'
        · exact absurd (congrArg Subtype.val e) (hne y).2
        · exact absurd (congrArg Subtype.val e) (hne y).1
      · exact congrArg Sum.inr (Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff y).1 y.2).1
          ((G.mem_points_iff y').1 y'.2).1 (congrArg Subtype.val e)))
    · by_cases hp : x = p
      · exact ⟨Sum.inl true, hp.symm⟩
      by_cases hq : x = q
      · exact ⟨Sum.inl false, hq.symm⟩
      obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
      exact ⟨Sum.inr y, Subtype.ext hy⟩
  refine (Fintype.prod_bijective g hg
    (Sum.elim (fun b : Bool => if b then a μ else a (LabelSet.dual μ)) fun y => a (l y))
    (fun x => a (G.label l μ x)) ?_).symm.trans ?_
  · rintro ((_ | _) | y)
    · exact (congrArg a (G.label_right l μ)).symm
    · exact (congrArg a (G.label_left l μ)).symm
    · exact (congrArg a (G.label_collapse l μ y _ rfl)).symm
  · rw [Fintype.prod_sum_type]
    simp [pointWeight]
    rfl

/-- Scaling by the weights carries a modular functor to its rescaling by the products of the
scalars at dual labels. -/
theorem nonempty_isomorphism_rescale_mul_dual (V : BordismB.ModularFunctor Λ) (a : Λ → ℂˣ) :
    Nonempty (BordismB.ModularFunctor.Isomorphism V
      (rescale (fun μ => a μ * a (LabelSet.dual μ)) V)) := by
  refine ⟨{
    natIso := NatIso.ofComponents (fun X => LinearEquiv.toFGModuleCatIso
      (LinearEquiv.smulOfUnit (pointWeight a X) : V.obj X ≃ₗ[ℂ] V.obj X)) fun {X Y} f => ?_
    unionIso_app := fun X Y x => ?_
    glueIso_app := fun {S S' p q c} G l x μ => ?_ }⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change (pointWeight a Y : ℂ) • V.map f x = V.map f ((pointWeight a X : ℂ) • x)
    rw [pointWeight_eq_of_hom a f, map_smul]
  · change V.unionIso X Y ((pointWeight a (X.sum Y) : ℂ) • x) = _
    rw [map_smul, pointWeight_sum, Units.val_mul]
    generalize V.unionIso X Y x = z
    induction z with
    | zero => exact (smul_zero _).trans (map_zero _).symm
    | tmul u v => exact (TensorProduct.smul_tmul_smul _ _ u v).symm
    | add u v hu hv =>
      exact (smul_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ u v).symm)
  · change ((a μ * a (LabelSet.dual μ) : ℂˣ) : ℂ) •
        V.glueIso G l ((pointWeight a (Labeled.mk S' l) : ℂ) • x) μ =
      (pointWeight a (Labeled.mk S (G.label l μ)) : ℂ) • V.glueIso G l x μ
    rw [map_smul, pointWeight_label, Units.val_mul _ (pointWeight a _), mul_smul]
    rfl

omit [LabelSet Λ] in
/-- Scalars which agree at the two ends of an involution are products along it. -/
theorem exists_mul_dual_eq [LabelSet Λ] {r : Λ → ℂˣ} (hr : ∀ μ, r (LabelSet.dual μ) = r μ) :
    ∃ a : Λ → ℂˣ, ∀ μ, a μ * a (LabelSet.dual μ) = r μ := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Λ
  choose s hs using fun μ : Λ => IsAlgClosed.exists_pow_nat_eq (r μ : ℂ) two_pos
  have hs0 : ∀ μ, s μ ≠ 0 := fun μ h => (r μ).ne_zero (by rw [← hs μ, h, zero_pow two_ne_zero])
  refine ⟨fun μ => if LabelSet.dual μ = μ then Units.mk0 (s μ) (hs0 μ)
    else if e μ < e (LabelSet.dual μ) then r μ else 1, fun μ => ?_⟩
  have hdd : LabelSet.dual (LabelSet.dual μ) = μ := LabelSet.dual_dual μ
  by_cases h : LabelSet.dual μ = μ
  · simp only [h, if_true]
    exact Units.ext (by rw [Units.val_mul, Units.val_mk0, ← sq, hs])
  · have h' : ¬ μ = LabelSet.dual μ := Ne.symm h
    simp only [h, h', hdd, if_false, hr]
    rcases lt_or_gt_of_ne (fun he => h' (e.injective he)) with hlt | hlt
    · simp [hlt, hlt.not_gt]
    · simp [hlt, hlt.not_gt]

/-- **Rescaling the glueing by equal scalars at dual labels changes nothing** up to
isomorphism. -/
theorem nonempty_isomorphism_rescale (V : BordismB.ModularFunctor Λ) {r : Λ → ℂˣ}
    (hr : ∀ μ, r (LabelSet.dual μ) = r μ) :
    Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale r V)) := by
  obtain ⟨a, ha⟩ := exists_mul_dual_eq hr
  exact funext ha ▸ nonempty_isomorphism_rescale_mul_dual V a

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C}
  {V W : BordismB.ModularFunctor Λ}

/-- **The construction determines its functor only up to isomorphism**: a modular functor
isomorphic to one of the construction is one. -/
theorem isTuraevModularFunctor_of_isomorphism (I : BordismB.ModularFunctor.Isomorphism V W)
    (h : IsTuraevModularFunctor θ D col V) : IsTuraevModularFunctor θ D col W := by
  classical
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, hunion, hglue⟩ := h
  let J : ∀ X : Labeled Λ, V.obj X ≃ₗ[ℂ] W.obj X := fun X =>
    FGModuleCat.isoToLinearEquiv (I.natIso.app X)
  have hJ : ∀ (X : Labeled Λ) (x : V.obj X), J X x = I.natIso.hom.app X x := fun _ _ => rfl
  refine ⟨obj, map, m, η, hZ, δ, fun X => (J X).symm.trans (e X), φ, fun X Y f => ?_,
    fun X Y => ?_, fun {S S' p q c} G l μ => ?_⟩
  · obtain ⟨M, hM, he⟩ := hmor X Y f
    refine ⟨M, hM, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (J X).surjective x
    have hn : W.map f (J X x) = J Y (V.map f x) :=
      (ConcreteCategory.congr_hom (I.natIso.hom.naturality f) x).symm
    simp only [LinearEquiv.trans_apply, hn, LinearEquiv.symm_apply_apply, he]
  · obtain ⟨M, hM, he⟩ := hunion X Y
    refine ⟨M, hM, fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := (J X).surjective x
    obtain ⟨y, rfl⟩ := (J Y).surjective y
    have hu : (W.unionIso X Y).symm (J X x ⊗ₜ J Y y) =
        J (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ y)) := by
      rw [LinearEquiv.symm_apply_eq, hJ (X.sum Y), I.unionIso_app, LinearEquiv.apply_symm_apply]
      rfl
    simp only [LinearEquiv.trans_apply, hu, LinearEquiv.symm_apply_apply, he]
  · obtain ⟨M, hM, he⟩ := hglue G l μ
    refine ⟨M, hM, fun y => ?_⟩
    obtain ⟨y, rfl⟩ := (J (Labeled.mk S (G.label l μ))).surjective y
    have hu : (W.glueIso G l).symm
        (DirectSum.lof ℂ Λ (fun ν => W.obj (Labeled.mk S (G.label l ν))) μ (J _ y)) =
        J _ ((V.glueIso G l).symm
          (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S (G.label l ν))) μ y)) := by
      rw [LinearEquiv.symm_apply_eq]
      refine DFinsupp.ext fun ν => ?_
      rw [hJ (Labeled.mk S' l), I.glueIso_app, LinearEquiv.apply_symm_apply]
      by_cases hν : μ = ν
      · subst hν
        simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        rfl
      · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν)]
        exact (map_zero (I.natIso.hom.app _).hom.hom).symm
    simp only [LinearEquiv.trans_apply, hu, LinearEquiv.symm_apply_apply, he]

/-- **Symmetric rescalings of the glueing stay in the construction**, as the choice of the
isomorphisms of the labels allows. -/
theorem isTuraevModularFunctor_rescale (h : IsTuraevModularFunctor θ D col V) {r : Λ → ℂˣ}
    (hr : ∀ μ, r (LabelSet.dual μ) = r μ) : IsTuraevModularFunctor θ D col (rescale r V) :=
  let ⟨I⟩ := nonempty_isomorphism_rescale V hr
  isTuraevModularFunctor_of_isomorphism I h

end QuantisationTheory.SkeinFunctor

end
