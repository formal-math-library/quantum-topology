import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward

/-!
# Étale coordinates and elements over the line

A map out of an algebra with an étale coordinate is the same as its reduction together with the
value at the coordinate.  So among the points over reduced algebras whose coordinate is prescribed
there is an initial one.

## Main results

* `SatakeTheory.HeckeUnit.existsUnique_lift_of_etale_aeval`: lifting along the nilradical;
* `SatakeTheory.HeckeUnit.exists_isInitial_elementsFibre_line`: the initial point;
* `SatakeTheory.HeckeUnit.exists_isStronglyInitial_of_isPullback_elements`: its point in a pullback.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial InfinityCat
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints LanglandsSpectral

noncomputable section

namespace SatakeTheory.HeckeUnit

/-- A map out of an algebra with an étale coordinate is its reduction and the value at the
coordinate. -/
theorem existsUnique_lift_of_etale_aeval {k O B : Type*} [CommRing k] [CommRing O] [CommRing B]
    [Algebra k O] [Algebra k B] {t : O} (ht : (Polynomial.aeval t : k[X] →ₐ[k] O).toRingHom.Etale)
    (s : B) (f : O →ₐ[k] B ⧸ nilradical B) (hf : f t = Ideal.Quotient.mk _ s) :
    ∃! g : O →ₐ[k] B, g t = s ∧ ∀ x, Ideal.Quotient.mk (nilradical B) (g x) = f x := by
  let := (Polynomial.aeval t : k[X] →ₐ[k] O).toRingHom.toAlgebra
  let := (Polynomial.aeval s : k[X] →ₐ[k] B).toRingHom.toAlgebra
  have : Algebra.Etale k[X] O := ht
  have : IsScalarTower k k[X] O := IsScalarTower.of_algebraMap_eq fun c =>
    ((Polynomial.aeval t : k[X] →ₐ[k] O).commutes c).symm
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun c =>
    ((Polynomial.aeval s : k[X] →ₐ[k] B).commutes c).symm
  have htX : algebraMap k[X] O Polynomial.X = t := Polynomial.aeval_X t
  have hsX : algebraMap k[X] B Polynomial.X = s := Polynomial.aeval_X s
  let f' : O →ₐ[k[X]] B ⧸ nilradical B :=
    { f.toRingHom with
      commutes' := fun r => DFunLike.congr_fun (Polynomial.algHom_ext
        (f := f.comp (IsScalarTower.toAlgHom k k[X] O))
        (g := IsScalarTower.toAlgHom k k[X] (B ⧸ nilradical B))
        ((congrArg f htX).trans (hf.trans (congrArg (Ideal.Quotient.mk _) hsX.symm)))) r }
  obtain ⟨g, hg, huniq⟩ := existsUnique_etaleLift_of_ker_le_nilradical
    (Ideal.Quotient.mkₐ k[X] (nilradical B)) Ideal.Quotient.mk_surjective
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) f'
  refine ⟨g.restrictScalars k, ⟨?_, DFunLike.congr_fun hg⟩, fun g' hg' => ?_⟩
  · exact (congrArg g htX.symm).trans ((g.commutes Polynomial.X).trans hsX)
  · let l : O →ₐ[k[X]] B :=
      { g'.toRingHom with
        commutes' := fun r => DFunLike.congr_fun (Polynomial.algHom_ext
          (f := g'.comp (IsScalarTower.toAlgHom k k[X] O)) (g := IsScalarTower.toAlgHom k k[X] B)
          ((congrArg g' htX).trans (hg'.1.trans hsX.symm))) r }
    have hl : l = g := huniq l (AlgHom.ext hg'.2)
    exact AlgHom.ext fun x => DFunLike.congr_fun hl x

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ Type u} {O : CommAlgCat.{u} k}
  {η₀ : G.obj O} (hη : ∀ B, Function.Bijective fun f : O ⟶ B => G.map f η₀)
  (α : G ⟶ forget (CommAlgCat.{u} k))
  (hα : (Polynomial.aeval (α.app O η₀ : O) : k[X] →ₐ[k] O).toRingHom.Etale)

include hη hα in
/-- **An étale coordinate is initial among its fibres over the line**: where `τ` is a coordinate of
`a`, the algebra of the coordinate under `a` has the universal point over its reduction. -/
theorem exists_isInitial_elementsFibre_line {a b : CommAlgCat.{u} k} {τ : a}
    (hτ : Function.Bijective (Polynomial.aeval τ : k[X] →ₐ[k] a)) (ψ : a ⟶ b) (θ : O ≅ b)
    (h : ψ.hom τ = θ.hom.hom (α.app O η₀)) :
    ∃ y : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α)
        (reductionElements τ)).obj (Under.mk ψ),
      y.1 = G.map (θ.hom ≫ (CommAlgCat.toReduction k).app b) η₀ ∧
        Nonempty (IsInitial (Functor.elementsMk _ (Under.mk ψ) y)) := by
  let t₀ : O := α.app O η₀
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (reductionElements τ)
  have hpt : ∀ {B : CommAlgCat.{u} k} (f : O ⟶ B), α.app B (G.map f η₀) = f.hom t₀ := fun f =>
    NatTrans.naturality_apply α f η₀
  let j : O ⟶ (CommAlgCat.nilradicalReduction k).obj b := θ.hom ≫ (CommAlgCat.toReduction k).app b
  let y : F.obj (Under.mk ψ) := ⟨G.map j η₀, (hpt j).trans (congrArg (Ideal.Quotient.mk _) h.symm)⟩
  refine ⟨y, rfl, ?_⟩
  have key : ∀ q : F.Elements, Nonempty (Unique (Functor.elementsMk F (Under.mk ψ) y ⟶ q)) := by
    rintro ⟨Y, w, hw⟩
    obtain ⟨f, hf⟩ := (hη ((CommAlgCat.nilradicalReduction k).obj Y.right)).2 w
    have hft : f.hom t₀ = Ideal.Quotient.mk _ (Y.hom.hom τ) :=
      (hpt f).symm.trans ((congrArg (α.app _) hf).trans hw)
    obtain ⟨g, hg, huniq⟩ := existsUnique_lift_of_etale_aeval hα (Y.hom.hom τ) f.hom hft
    let r : b ⟶ Y.right := θ.inv ≫ CommAlgCat.ofHom g
    have hr : ψ ≫ r = Y.hom := by
      have hτ' : ∀ (u v : a ⟶ Y.right), u.hom τ = v.hom τ → u = v := fun u v huv =>
        CommAlgCat.hom_ext (AlgHom.ext fun x => by
          obtain ⟨p, rfl⟩ := hτ.2 x
          rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, huv])
      refine hτ' _ _ ?_
      change g (θ.inv.hom (ψ.hom τ)) = _
      rw [h, show θ.inv.hom (θ.hom.hom (α.app O η₀)) = t₀ from
        ConcreteCategory.congr_hom θ.hom_inv_id t₀]
      exact hg.1
    have hpoint : ∀ m : Under.mk ψ ⟶ Y, F.map m y = ⟨w, hw⟩ ↔
        ∀ x, Ideal.Quotient.mk (nilradical Y.right) (m.right.hom (θ.hom.hom x)) = f.hom x := by
      intro m
      have hj : j ≫ (reduction.map m.right).hom =
          (θ.hom ≫ m.right) ≫ (CommAlgCat.toReduction k).app Y.right := rfl
      refine ⟨fun e x => ?_, fun e => Subtype.ext ?_⟩
      · have h₁ : G.map (j ≫ (reduction.map m.right).hom) η₀ = G.map f η₀ := by
          rw [Functor.map_comp_apply]
          exact (congrArg Subtype.val e).trans hf.symm
        exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hj.symm.trans ((hη _).1 h₁))) x
      · refine Eq.trans ?_ hf
        change G.map (reduction.map m.right).hom (G.map j η₀) = _
        rw [← Functor.map_comp_apply, hj]
        exact congrArg (fun φ => G.map φ η₀) (CommAlgCat.hom_ext (AlgHom.ext e))
    refine ⟨{
      default := CategoryOfElements.homMk _ _ (Under.homMk r hr) ((hpoint _).2 fun x =>
        (congrArg (fun y => Ideal.Quotient.mk (nilradical Y.right) (g y))
          (ConcreteCategory.congr_hom θ.hom_inv_id x)).trans (hg.2 x))
      uniq := fun n => CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext
        ((Iso.eq_inv_comp θ).2 (CommAlgCat.hom_ext (huniq _ ⟨?_, (hpoint n.1).1 n.2⟩)))) }⟩
    exact (congrArg (Under.Hom.right n.1).hom h.symm).trans
      (ConcreteCategory.congr_hom (Under.w n.1) τ)
  exact ⟨@IsInitial.ofUnique _ _ _ fun q => (key q).some⟩

/-- A strongly initial vertex of a pullback to elements, with its two images. -/
theorem exists_isStronglyInitial_of_isPullback_elements {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] {G K : C ⥤ Type u} {f : G ⟶ K} {Φ : D ⥤ K.Elements} {X F : SSet.{u + 1}}
    {a : F ⟶ nerve G.Elements} {ρ : F ⟶ X} {π : X ⟶ nerve D}
    (sq : IsPullback a ρ (nerveMap (CategoryOfElements.map f)) (π ≫ nerveMap Φ)) {s : X _⦋0⦌}
    (hs : IsInitialOver π s) {p : (elementsFibre f Φ).Elements} (hp : Nonempty (IsInitial p))
    (hps : π.app _ s = nerveEquiv.symm p.1) :
    ∃ v : F _⦋0⦌, IsStronglyInitial v ∧ ρ.app _ v = s ∧
      a.app _ v = nerveEquiv.symm ((elementsFibreMap f Φ).obj p) := by
  have hh := isPullback_nerveMap_elementsFibre f Φ
  let u := hh.lift a (ρ ≫ π) (sq.w.trans (Category.assoc _ _ _).symm)
  have squ : IsPullback u ρ (nerveMap (CategoryOfElements.π (elementsFibre f Φ))) π :=
    IsPullback.of_right ((hh.lift_fst _ _ _).symm ▸ sq) (hh.lift_snd _ _ _) hh
  obtain ⟨v, hv₁, hv₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (squ.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 (nerveEquiv.symm p) s
      ((ComposableArrows.ext₀ rfl).trans hps.symm)
  refine ⟨v, fun n σ hσ => ?_, hv₂, ?_⟩
  · obtain ⟨l, hl⟩ := nerve_boundary_extension_of_isInitial (Classical.choice hp) n (σ ≫ u)
      ((congrArg (u.app _) hσ).trans hv₁)
    obtain ⟨L, hL, -⟩ := IsInitialOver.of_isPullback squ
      ((congrArg (IsInitialOver π) hv₂).mpr hs) n σ l hl.symm hσ
    exact ⟨L, hL⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (hh.lift_fst a (ρ ≫ π) (sq.w.trans (Category.assoc _ _ _).symm)) (op ⦋0⦌)) v
    exact h.symm.trans ((congrArg ((nerveMap (elementsFibreMap f Φ)).app (op ⦋0⦌)) hv₁).trans
      (nerveMap_app_symm _ _))

end SatakeTheory.HeckeUnit
