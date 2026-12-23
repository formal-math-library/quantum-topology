import Canon.Lemmas.MainEquivalence.Chart.GluedSections
import Canon.Lemmas.MainEquivalence.Gluing.FamilyAutomorphisms
import Canon.MainEquivalence.TorsorTwist

/-!
# The coproduct of a glued bundle with itself

Let a bundle on a curve be glued by a point of the group over the ground field. Maps of it to
another bundle differ by automorphisms of the gluing. So it has a coproduct with itself in the stack
of bundles as soon as the gluing has a universal automorphism, and then the algebra of the coproduct
is that of the parameters of the universal automorphism.

## Main definitions

* `MainEquivalence.GluingAutomorphism.Takes`: an automorphism that takes one map to another.

## Main results

* `MainEquivalence.exists_coproduct_of_isGluedBy`: the coproduct, and its points that are given by
  central points of the group.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra HopfAlgebra.AffineTorsor TensorProduct
  LanglandsStatement ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (trivialSection trivialSection_translateLeft trivialSection_algebraMap)
open SatakeTheory.MainEquivalence (bunCentre)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace MainEquivalence.GluingAutomorphism

section

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {x y z : BunPoint X (hopfGroup k H)} (A : Restriction C x) (B : Restriction C y)
  (τ₀ : Hom (Algebra.ofId k _) (unit k H) A.family.P₀)
  (τ₁ : Hom (Algebra.ofId k _) (unit k H) A.family.P₁) {γ : Points k H C.toTwoChartCurve.A}

/-- An automorphism of the gluing takes a map of a glued bundle to another one. -/
def Takes (u : GluingAutomorphism γ y.algebra) (f g : x ⟶ y) : Prop :=
  translateLeft u.fst ((A.hom B f).hom₀.mapTrivialisation τ₀) =
      (A.hom B g).hom₀.mapTrivialisation τ₀ ∧
    translateLeft u.snd ((A.hom B f).hom₁.mapTrivialisation τ₁) =
      (A.hom B g).hom₁.mapTrivialisation τ₁

variable {A B τ₀ τ₁} {D : Restriction C z} {u v : GluingAutomorphism γ y.algebra} {f g g' : x ⟶ y}

/-- There is only one such automorphism. -/
theorem Takes.eq (h : u.Takes A B τ₀ τ₁ f g) (h' : v.Takes A B τ₀ τ₁ f g) : u = v :=
  GluingAutomorphism.ext ((existsUnique_translateLeft_eq _ _).unique h.1 h'.1)
    ((existsUnique_translateLeft_eq _ _).unique h.2 h'.2)

/-- Change of the parameters. -/
theorem Takes.comp (h : u.Takes A B τ₀ τ₁ f g) (t : y ⟶ z) :
    (u.map t.map.hom).Takes A D τ₀ τ₁ (f ≫ t) (g ≫ t) := by
  have e₀ (f : x ⟶ y) : (A.hom D (f ≫ t)).hom₀.mapTrivialisation τ₀ =
      (B.hom D t).hom₀.mapTrivialisation ((A.hom B f).hom₀.mapTrivialisation τ₀) := by
    rw [A.hom_comp B D]
    rfl
  have e₁ (f : x ⟶ y) : (A.hom D (f ≫ t)).hom₁.mapTrivialisation τ₁ =
      (B.hom D t).hom₁.mapTrivialisation ((A.hom B f).hom₁.mapTrivialisation τ₁) := by
    rw [A.hom_comp B D]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e₀, e₀, ← h.1, Hom.mapTrivialisation_translateLeft]
    rfl
  · rw [e₁, e₁, ← h.2, Hom.mapTrivialisation_translateLeft]
    rfl

/-- It determines the second map, up to the map of the algebras. -/
theorem Takes.eq_right (h : u.Takes A B τ₀ τ₁ f g) (h' : u.Takes A B τ₀ τ₁ f g')
    (hg : g.map = g'.map) : g = g' := by
  obtain ⟨g, t⟩ := g
  obtain ⟨g', t'⟩ := g'
  obtain rfl : g = g' := hg
  exact A.eq_of_hom_eq B (eq_of_mapTrivialisation (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))

/-- A map of a glued bundle and its image under the universal automorphism make the target a
coproduct of the bundle with itself. -/
theorem Takes.existsUnique (hx : Function.Bijective (algebraMap k x.algebra))
    (hτ : translateLeft (pointsMap k H (Algebra.TensorProduct.includeRight :
      _ →ₐ[k] x.algebra ⊗[k] _) γ) (A.family.ι₁.mapTrivialisation τ₁) =
        A.family.ι₀.mapTrivialisation τ₀)
    (hu : u.IsUniversal) (h : u.Takes A B τ₀ τ₁ f g) (f' g' : x ⟶ z) :
    ∃! t : y ⟶ z, f ≫ t = f' ∧ g ≫ t = g' := by
  have hx' {R : CommAlgCat.{u} k} (a b : x.algebra ⟶ R) : a = b := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun y ↦ ?_)
    obtain ⟨y, rfl⟩ := hx.2 y
    rw [AlgHom.commutes, AlgHom.commutes]
  let D := restriction C z
  obtain ⟨v, h'⟩ := exists_translateLeft_eq hτ (A.hom D f') (A.hom D g')
  obtain ⟨θ, hθ, hθ'⟩ := hu z.algebra v
  have ht (t : y ⟶ z) : f ≫ t = f' ∧ g ≫ t = g' ↔ f ≫ t = f' ∧ t.map = CommAlgCat.ofHom θ := by
    refine and_congr_right fun hf ↦ ?_
    have ht := h.comp (D := D) t
    rw [hf] at ht
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · rw [hg] at ht
      exact CommAlgCat.hom_ext (hθ' _ (ht.eq h'))
    · have hu : u.map t.map.hom = v := by rw [hg, ← hθ, CommAlgCat.hom_ofHom]
      rw [hu] at ht
      exact ht.eq_right h' (hx' _ _)
  simp only [ht]
  have hf : f'.map = f.map ≫ CommAlgCat.ofHom θ := hx' _ _
  have hw : X ◁ (algSpec _).map (CommAlgCat.ofHom θ).op ≫ X ◁ (algSpec _).map f.map.op =
      X ◁ (algSpec _).map f'.map.op := by
    rw [hf, op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  refine ⟨⟨_, f.torsor.lift f'.torsor _ hw⟩, ⟨BunPoint.Hom.ext hf.symm
    (MapOver.lift_hom_fst f.torsor f'.torsor _ hw), rfl⟩, fun t' ht' ↦ ?_⟩
  refine BunPoint.Hom.ext ht'.2 (f.torsor.isPullback.hom_ext ?_ ?_)
  · exact (congrArg (fun t ↦ t.torsor.hom) ht'.1).trans
      (MapOver.lift_hom_fst f.torsor f'.torsor _ hw).symm
  · rw [t'.torsor.isPullback.w, (f.torsor.lift f'.torsor _ hw).isPullback.w, ht'.2]

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {x : BunPoint X (hopfGroup k H)}
  (A : Restriction C x) (τ₀ : Hom (Algebra.ofId k _) (unit k H) A.family.P₀)
  {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]
  (hj : IsCentralPoint j)

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
/-- Points of a central subgroup act on the points of a bundle. -/
theorem comp_bunCentre (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)
    {S : Over (Spec (CommRingCat.of k))} (e : S ⟶ x.torsor.tot) :
    e ≫ ((bunCentre hj z).1.app x).torsor.hom = lift e (toUnit _ ≫ z ≫ j) ≫ x.torsor.act := by
  have h : ((bunCentre hj z).1.app x).torsor.hom =
      lift (𝟙 _) (x.torsor.proj ≫ (toUnit _ ≫ z) ≫ j) ≫ x.torsor.act := rfl
  rw [h, comp_lift_assoc, Category.comp_id]
  congr 2
  simp only [← Category.assoc]
  rw [toUnit_unique ((e ≫ _) ≫ _) (toUnit _)]

/-- Points of a central subgroup translate the trivialisations of a bundle. -/
theorem mapTrivialisation_bunCentre (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) :
    (A.hom A ((bunCentre hj z).1.app x)).hom₀.mapTrivialisation τ₀ =
      translateLeft (constantPoint (z ≫ j) _) τ₀ := by
  refine trivialSection_injective ?_
  rw [trivialSection_translateLeft]
  let c : Points k H (x.algebra ⊗[k] C.toTwoChartCurve.A₀) := constantPoint (z ≫ j) _
  let φ := A.hom A ((bunCentre hj z).1.app x)
  let s := trivialSection (φ.hom₀.mapTrivialisation τ₀)
  have hc : algHomEquivSpec (c : WithConv (H →ₐ[k] x.algebra ⊗[k] C.toTwoChartCurve.A₀)).ofConv =
      toUnit _ ≫ z ≫ j := by
    change algHomEquivSpec ((Algebra.ofId k _).comp (algHomEquivSpec.symm _)) = _
    rw [algHomEquivSpec_comp, Equiv.apply_symm_apply, ← Category.assoc, toUnit_unique (_ ≫ _)]
  have hb := A.isRealisation.isBaseChange₀
  have key : A.family.P₀.isAlgebraCoaction.act s (c : WithConv (H →ₐ[k] _)) =
      trivialSection τ₀ := by
    refine algHomEquivSpec.injective (hb.isPullback.hom_ext ?_ ?_)
    · refine (congrArg (· ≫ _) (SchemeTorsor.lift_specAct _ _ _).symm).trans
        ((Category.assoc _ _ _).trans ((hb.lift_act (algHomEquivSpec s) _).symm.trans ?_))
      refine .trans ?_ ((trivialSection_specMap_comp φ.hom₀ τ₀ A.map₀).trans ?_)
      · refine .trans ?_ (congrArg (algHomEquivSpec s ≫ ·)
          (A.hom_spec A ((bunCentre hj z).1.app x)).1).symm
        exact (congrArg (lift (algHomEquivSpec s ≫ A.map₀) · ≫ x.torsor.act) hc).trans
          ((comp_bunCentre hj z (algHomEquivSpec s ≫ A.map₀)).symm.trans (Category.assoc _ _ _))
      · refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
        exact (congrArg _ Algebra.TensorProduct.map_id).trans algHomEquivSpec_id
    · refine (algHomEquivSpec_comp _ _).symm.trans (.trans (congrArg _ (AlgHom.ext fun b => ?_))
        (algHomEquivSpec_comp _ _))
      exact (A.family.P₀.isAlgebraCoaction.act_algebraMap A.family.P₀.isTorsor.isInvariantOver
        _ _ _).trans ((trivialSection_algebraMap _ _).trans (trivialSection_algebraMap _ _).symm)
  change s = A.family.P₀.isAlgebraCoaction.act (trivialSection τ₀) _
  rw [← key, RightComodule.IsAlgebraCoaction.act_act]
  exact ((congrArg _ (congrArg Units.val (mul_inv_cancel c))).trans
    (RightComodule.IsAlgebraCoaction.act_one _ _)).symm

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {F : Over (Spec (CommRingCat.of k))}
  [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j] (hj : IsCentralPoint j)

/-- **A bundle glued over the ground field has a coproduct with itself**, whose algebra consists of
the parameters of the universal automorphism of the gluing. The point of it given by a central
subgroup is the point where the universal automorphism is this central point. -/
theorem _root_.MainEquivalence.exists_coproduct_of_isGluedBy {x : BunPoint X (hopfGroup k H)}
    (hx : Function.Bijective (algebraMap k x.algebra)) (r : Restriction C x)
    {γ : Points k H C.toTwoChartCurve.A} (hr : r.family.IsGluedBy
      (pointsMap k H (Algebra.TensorProduct.includeRight : _ →ₐ[k] x.algebra ⊗[k] _) γ))
    {W : Type u} [CommRing W] [Algebra k W] {U : GluingAutomorphism γ W} (hU : U.IsUniversal) :
    ∃ (c : BunPoint X (hopfGroup k H)) (m m' : x ⟶ c) (φ : c.algebra ≃ₐ[k] W),
      (∀ {z : BunPoint X (hopfGroup k H)} (f g : x ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g) ∧
        ∀ (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) (i : c ⟶ x), m ≫ i = 𝟙 x →
          m' ≫ i = (bunCentre hj z).1.app x → ∃ θ : W →ₐ[k] k,
            (∀ w, i.map.hom (φ.symm w) = algebraMap k x.algebra (θ w)) ∧
              (U.map θ).fst = constantPoint (z ≫ j) _ := by
  obtain ⟨τ₀, τ₁, hτ⟩ := hr
  let e : k ≃ₐ[k] x.algebra := AlgEquiv.ofBijective (Algebra.ofId k x.algebra) hx
  let c : BunPoint X (hopfGroup k H) := ⟨.of k W, x.torsor.pullback (X ◁ (algSpec _).map
    (CommAlgCat.ofHom ((Algebra.ofId k W).comp e.symm.toAlgHom)).op)⟩
  let m : x ⟶ c := ⟨CommAlgCat.ofHom ((Algebra.ofId k W).comp e.symm.toAlgHom), .ofPullback _ _⟩
  let B := restriction C c
  obtain ⟨ψ, h₀, h₁⟩ := exists_hom hτ (r.hom B m) U
  obtain ⟨t, rfl⟩ := r.exists_hom_eq B ψ
  let m' : x ⟶ c := ⟨m.map, t⟩
  have hm : U.Takes r B τ₀ τ₁ m m' := ⟨h₀, h₁⟩
  refine ⟨c, m, m', AlgEquiv.refl, fun {z} f g ↦ ?_, fun z i hi hi' ↦ ?_⟩
  · exact hm.existsUnique hx hτ hU f g
  · refine ⟨e.symm.toAlgHom.comp i.map.hom, fun w ↦ (e.apply_symm_apply _).symm, ?_⟩
    have h := (hm.comp (D := r) i).1
    have h' : (r.hom r (𝟙 x)).hom₀.mapTrivialisation τ₀ = τ₀ := by
      rw [r.hom_id]
      exact Hom.ext (AlgHom.id_comp _)
    rw [hi, hi', mapTrivialisation_bunCentre, h'] at h
    have h₀ := congrArg (pointsMap k H (Algebra.TensorProduct.map e.symm.toAlgHom (.id k _)))
      ((existsUnique_translateLeft_eq _ _).unique h rfl)
    rw [constantPoint_naturality] at h₀
    exact (congrArg GluingAutomorphism.fst (U.map_map _ _)).symm.trans h₀

end

end MainEquivalence.GluingAutomorphism

end
