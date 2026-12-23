import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct
import Canon.MainEquivalence.SplitStep

/-!
# The zero section of a chart of bundles for a parabolic subgroup

The bundles for an attractor with a given bundle `F` for its fixed points form a chart. Its zero
section is the bundle that `F` induces.

## Main results

* `MainEquivalence.exists_hom_inducedFunctor`: induction in two steps.
* `MainEquivalence.exists_zeroSection`: the zero section.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands LanglandsTheory.BunPicard MonoidalCategory SatakeTheory.Tori

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra ClassicalPrestack.ContractingChart.smooth

namespace MainEquivalence

/-- Transformations of maps of prestacks in groupoids do not move the algebras. -/
theorem map_app_eq_eqToHom {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (c : F ⟶ G) (a : Y.obj) :
    Z.p.map (c.app a) = eqToHom ((F.w_obj a).trans (G.w_obj a).symm) := by
  have := c.isHomLift' a
  simpa using IsHomLift.fac' Z.p (𝟙 (Y.p.obj a)) (c.app a)

/-- A map that is the identity on the coefficients and 0 on the variables is the projection to the
zero section. -/
theorem ker_eq_span_of_coordinates {k R A B : Type*} [CommRing k] [CommRing R] [CommRing A]
    [CommRing B] [Algebra k R] [Algebra k A] [Algebra k B] {σ : Type*}
    (e : R ≃ₐ[k] MvPolynomial σ B) {q : A →ₐ[k] B} (hq : Function.Surjective q) {s : R →ₐ[k] A}
    (h : ∀ a, s (e.symm (MvPolynomial.C (q a))) = a)
    (h' : ∀ i, s (e.symm (MvPolynomial.X i)) = 0) :
    RingHom.ker s = Ideal.span (Set.range fun i => e.symm (MvPolynomial.X i)) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · have key (p : MvPolynomial σ B) : e.symm p - e.symm (MvPolynomial.C (q (s (e.symm p)))) ∈
        Ideal.span (Set.range fun i => e.symm (MvPolynomial.X i)) := by
      induction p using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨a, rfl⟩ := hq a
        simp [h]
      | add p p' hp hp' =>
        convert add_mem hp hp' using 1
        simp only [map_add]
        abel
      | mul_X p i _ =>
        simpa [h'] using Ideal.mul_mem_left _ (e.symm p)
          (Ideal.subset_span (Set.mem_range_self i))
    have := key (e x)
    rw [e.symm_apply_apply, show s x = 0 from hx] at this
    simpa using this
  · rintro _ ⟨i, rfl⟩
    exact h' i

section Induced

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {G₁ G₂ G₃ : Over (Spec (CommRingCat.of k))} [GrpObj G₁] [GrpObj G₂] [GrpObj G₃] {i : G₁ ⟶ G₂}
  [IsMonHom i] [IsAffineHom G₂.hom] [Flat G₂.hom] [LocallyOfFinitePresentation G₂.hom]

/-- Induction in two steps is induction along the composite. -/
theorem exists_hom_inducedFunctor [IsAffineHom G₃.hom] [Flat G₃.hom]
    [LocallyOfFinitePresentation G₃.hom] {p : G₂ ⟶ G₃} [IsMonHom p] {q : G₁ ⟶ G₃} [IsMonHom q]
    (w : i ≫ p = q) (F : BunPoint X G₁) :
    ∃ m : (inducedFunctor X p).obj ((inducedFunctor X i).obj F) ⟶ (inducedFunctor X q).obj F,
      m.map = 𝟙 F.algebra := by
  subst w
  obtain ⟨c⟩ := nonempty_bunStackMap_comp X i p
  exact ⟨c.app F, map_app_eq_eqToHom c F⟩

variable [IsAffineHom G₁.hom] [Flat G₁.hom] [LocallyOfFinitePresentation G₁.hom] {r : G₂ ⟶ G₁}
  [IsMonHom r] (hr : i ≫ r = 𝟙 G₁)

include hr

/-- Induction along a homomorphism and back is the identity. -/
theorem exists_hom_inducedFunctor_self (F : BunPoint X G₁) :
    ∃ m : F ⟶ (inducedFunctor X r).obj ((inducedFunctor X i).obj F), m.map = 𝟙 F.algebra := by
  obtain ⟨c, hc⟩ := exists_hom_inducedFunctor hr F
  obtain ⟨a⟩ := nonempty_hom_bunStackMap_id X G₁
  have ha : (a.app F).map = 𝟙 F.algebra := map_app_eq_eqToHom a F
  obtain ⟨t, ⟨ht, -⟩, -⟩ := (bunStack X G₁).existsUnique_factor c (𝟙 _) (𝟙 F.algebra)
    ((Category.comp_id _).trans hc)
  exact ⟨a.app F ≫ t, (congrArg₂ (· ≫ ·) ha ht).trans (Category.comp_id _)⟩

/-- **The zero section of a chart of reductions**, for any retraction of groups. -/
theorem exists_zeroSection_of_retraction [IsAlgClosed k] [IsAffineHom G₃.hom] [Flat G₃.hom]
    [LocallyOfFinitePresentation G₃.hom] {p : G₂ ⟶ G₃} [IsMonHom p] {j : G₁ ⟶ G₃} [IsMonHom j]
    (hj : i ≫ p = j) {F : BunPoint X G₁} {E : StructuredArrow F (inducedFunctor X r)}
    (hE : Limits.IsInitial E) {d : (bunStack X G₃).ContractingChart}
    (g : (inducedFunctor X p).obj E.right ≅ d.point)
    {q : F.algebra →ₐ[k] d.base} (hq : Function.Bijective q)
    (hg : ∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
      MvPolynomial.C (q a))
    (h : ∀ {e : BunPoint X G₂} (f : E.right ⟶ e), Function.Bijective (algebraMap k e.algebra) →
      (∃ W, Nonempty ((inducedFunctor X i).obj W ⟶ e)) →
      d.zeroIdeal.map ((bunStack X _).p.map (g.inv ≫ (inducedFunctor X p).map f)).hom ≠ ⊤) :
    ∃ m : d.point ⟶ (inducedFunctor X j).obj F,
      Function.Surjective m.map.hom ∧ RingHom.ker m.map.hom = d.zeroIdeal := by
  obtain ⟨c, hc⟩ := exists_hom_inducedFunctor_self hr F
  obtain ⟨b, hb⟩ := exists_hom_inducedFunctor hj F
  let σ := hE.to (StructuredArrow.mk c)
  have hσ : E.hom.map ≫ σ.right.map = 𝟙 F.algebra :=
    (congrArg BunPoint.Hom.map (StructuredArrow.w σ)).trans hc
  let m := g.inv ≫ (inducedFunctor X p).map σ.right ≫ b
  have hm : m.map = g.inv.map ≫ σ.right.map :=
    (congrArg (g.inv.map ≫ σ.right.map ≫ ·) hb).trans
      (congrArg (g.inv.map ≫ ·) (Category.comp_id _))
  have e₁ (x : E.right.algebra) : g.inv.map.hom (g.hom.map.hom x) = x :=
    congrArg (fun f => f.map.hom x) g.hom_inv_id
  have e₂ (a : F.algebra) : σ.right.map.hom (E.hom.map.hom a) = a :=
    congrArg (fun f => f.hom a) hσ
  have hm' (x : d.point.algebra) : m.map.hom x = σ.right.map.hom (g.inv.map.hom x) :=
    congrArg (fun f => f.hom x) hm
  have h₁ (a : F.algebra) : m.map.hom (d.coordinates.symm (MvPolynomial.C (q a))) = a := by
    rw [← hg, AlgEquiv.symm_apply_apply]
    exact (hm' _).trans ((congrArg _ (e₁ _)).trans (e₂ a))
  have : Algebra.Smooth k F.algebra := .of_equiv (AlgEquiv.ofBijective q hq).symm
  have h₂ (z) : m.map.hom (d.coordinates.symm (MvPolynomial.X z)) = 0 := by
    refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k)
      (S := F.algebra) fun φ => ?_
    by_contra hφ
    let W : BunPoint X G₁ :=
      ⟨.of k k, F.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom φ).op)⟩
    let t : F ⟶ W := { map := CommAlgCat.ofHom φ, torsor := .ofPullback _ _ }
    refine h (σ.right ≫ (inducedFunctor X i).map t) Function.bijective_id ⟨W, ⟨𝟙 _⟩⟩ ?_
    refine Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self z))) ?_
    exact (isUnit_iff_ne_zero (G₀ := k)).2 fun h₀ => hφ ((congrArg φ (hm' _)).trans h₀)
  exact ⟨m, fun a => ⟨_, h₁ a⟩, ker_eq_span_of_coordinates d.coordinates hq.2 h₁ h₂⟩

end Induced

variable {k H Y : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Y] {T : CharacterAction k H Y} {l : Y →+ ℤ}
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))}

/-- **The zero section of a chart of reductions of a bundle is the induced bundle.** -/
theorem exists_zeroSection {F : BunPoint X (leviGroup T l)} {E : Reductions F}
    (hE : Limits.IsInitial E)
    {d : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart}
    (g : (inducedFunctor X (parabolicInclusion T l)).obj E.right ≅ d.point)
    {q : F.algebra →ₐ[k] d.base} (hq : Function.Bijective q)
    (hg : ∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
      MvPolynomial.C (q a))
    (h : ∀ {e : BunPoint X (parabolicGroup T l)} (f : E.right ⟶ e),
      Function.Bijective (algebraMap k e.algebra) →
      (∃ W, Nonempty ((inducedFunctor X (leviToParabolic T l)).obj W ⟶ e)) →
      d.zeroIdeal.map ((bunStack X _).p.map
        (g.inv ≫ (inducedFunctor X (parabolicInclusion T l)).map f)).hom ≠ ⊤) :
    ∃ m : d.point ⟶ (inducedFunctor X (leviInclusion T l)).obj F,
      Function.Surjective m.map.hom ∧ RingHom.ker m.map.hom = d.zeroIdeal :=
  exists_zeroSection_of_retraction (leviToParabolic_parabolicToLevi T l)
    (leviToParabolic_parabolicInclusion T l) hE g hq hg h

end MainEquivalence
