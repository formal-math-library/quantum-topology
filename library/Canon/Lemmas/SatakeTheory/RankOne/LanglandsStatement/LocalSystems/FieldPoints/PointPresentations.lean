import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ChartPoints

/-!
# Classical points under points with values in algebras

A point of a smooth curve with values in any algebra is close to the image of the lift of a
classical point, as the algebra is the union of its subalgebras of finite type.  Two classical
points that map to close points have a common image, which can be taken in a subalgebra.

## Main results

* `AlgebraicGeometry.hom_ext_of_injective`: points of a separated scheme with values in a
  subalgebra are determined by their values in the algebra.
* `LanglandsStatement.exists_isClose_pointLift`, `LanglandsStatement.exists_refinement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal

namespace SatakeTheory.RankOne.AlgebraicGeometry

variable {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))} [IsSeparated Z.hom]
  {B T : Type u} [CommRing B] [Algebra k B] [CommRing T] [Algebra k T] {ι : B →ₐ[k] T}
  {a b : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Z}

/-- **A point of a separated scheme is determined by the point with values in a larger
algebra.** -/
theorem hom_ext_of_injective (hι : Function.Injective ι)
    (h : algHomEquivSpec ι ≫ a = algHomEquivSpec ι ≫ b) : a = b := by
  let l := equalizer.lift (algHomEquivSpec ι) h
  have hl : l ≫ equalizer.ι a b = algHomEquivSpec ι := equalizer.lift_ι _ _
  have hker : (algHomEquivSpec ι).left.ker = ⊥ := by
    change (Spec.map (CommRingCat.ofHom ι.toRingHom)).ker = ⊥
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      ← RingHom.injective_iff_ker_eq_bot]
    intro u v huv
    refine (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.injective (hι ?_)
    have h := fun w => congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι.toRingHom)).hom w)
    exact (h u).symm.trans ((congrArg (Scheme.ΓSpecIso (.of T)).hom.hom huv).trans (h v))
  have hle : (equalizer.ι a b).left.ker = ⊥ :=
    le_bot_iff.1 (hker ▸ hl ▸ l.left.le_ker_comp (equalizer.ι a b).left)
  have : IsIso (equalizer.ι a b).left := IsClosedImmersion.isIso_iff_ker_eq_bot.2 hle
  have : IsIso ((Over.forget _).map (equalizer.ι a b)) := this
  have : IsIso (equalizer.ι a b) := isIso_of_reflects_iso _ (Over.forget _)
  exact (cancel_epi (equalizer.ι a b)).1 (equalizer.condition a b)

/-- Points are close if they are close with values in a larger algebra. -/
theorem IsClose.of_comp_injective (hι : Function.Injective ι)
    (h : IsClose (algHomEquivSpec ι ≫ a) (algHomEquivSpec ι ≫ b)) : IsClose a b := by
  let ψ : (B ⧸ nilradical B) →ₐ[k] T ⧸ nilradical T :=
    Ideal.Quotient.liftₐ (nilradical B) ((Ideal.Quotient.mkₐ k _).comp ι) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ((mem_nilradical.1 hx).map ι))
  have hψ : ψ.comp (Ideal.Quotient.mkₐ k _) = (Ideal.Quotient.mkₐ k (nilradical T)).comp ι :=
    AlgHom.ext fun x => rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hx
    obtain ⟨n, hn⟩ : IsNilpotent (ι x) := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (mem_nilradical.2 ⟨n, hι ((map_pow ι x n).trans (hn.trans (map_zero ι).symm))⟩)
  refine hom_ext_of_injective hinj ?_
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, hψ, algHomEquivSpec_comp_assoc,
    algHomEquivSpec_comp_assoc]
  exact h

end SatakeTheory.RankOne.AlgebraicGeometry

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {x x' : ReductionPoint X}

/-- The lifts of classical points connected by a map are close. -/
theorem isClose_pointLift (f : x ⟶ x') :
    IsClose (pointLift x') (algHomEquivSpec f.1.hom.hom ≫ pointLift x) := by
  refine (reductionInclusion_pointLift x').trans (f.2.symm.trans ?_)
  refine (congrArg (_ ≫ ·) (reductionInclusion_pointLift x).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pointLift x)
    (ReductionPoint.reductionInclusion_naturality f.1.hom)).trans (Category.assoc _ _ _))

/-- A map of algebras carrying the lift of a point close to that of another is a map of points. -/
theorem exists_hom_of_isClose (β : x.1.obj →ₐ[k] x'.1.obj)
    (h : IsClose (pointLift x') (algHomEquivSpec β ≫ pointLift x)) :
    ∃ f : x ⟶ x', f.1.hom.hom = β :=
  exists_hom_of_comp_eq (reductionInclusion_pointLift x)
    (Eq.trans h.symm (reductionInclusion_pointLift x')) β rfl

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Maps of points into a point of a subalgebra are determined by the maps to the algebra. -/
theorem hom_ext_of_comp_injective {T : Type u} [CommRing T] [Algebra k T] {f f' : x ⟶ x'}
    {γ : x'.1.obj →ₐ[k] T} (hγ : Function.Injective γ)
    (h : γ.comp f.1.hom.hom = γ.comp f'.1.hom.hom) : f = f' :=
  CategoryOfElements.ext _ f f' (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
    (AlgHom.ext fun a => hγ (DFunLike.congr_fun h a))))

variable {T : Type u} [CommRing T] [Algebra k T]

/-- **Every point is close to one coming from a classical point.** -/
theorem exists_isClose_pointLift (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) :
    ∃ (x : ReductionPoint X) (β : x.1.obj →ₐ[k] T),
      IsClose (algHomEquivSpec β ≫ pointLift x) a := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨S, b, hb⟩ :=
    Scheme.exists_subalgebra_point (A := CommAlgCat.of k T) (X := X) a
  have : Algebra.FiniteType k S.1 := (Subalgebra.fg_iff_finiteType _).1 S.2
  refine ⟨chartPoint S.1 b, S.1.val, ?_⟩
  have h : IsClose (pointLift (chartPoint S.1 b)) b :=
    reductionInclusion_pointLift (chartPoint S.1 b)
  exact (h.comp S.1.val).trans (congrArg (_ ≫ ·) hb)

/-- **Classical points under close points have a common image.** -/
theorem exists_refinement (β : x.1.obj →ₐ[k] T) (β' : x'.1.obj →ₐ[k] T)
    (h : IsClose (algHomEquivSpec β ≫ pointLift x) (algHomEquivSpec β' ≫ pointLift x')) :
    ∃ (y : ReductionPoint X) (f : x ⟶ y) (f' : x' ⟶ y) (γ : y.1.obj →ₐ[k] T),
      Function.Injective γ ∧ γ.comp f.1.hom.hom = β ∧ γ.comp f'.1.hom.hom = β' := by
  have : Algebra.FiniteType k x.1.obj := x.1.property
  have : Algebra.FiniteType k x'.1.obj := x'.1.property
  let S : Subalgebra k T := β.range ⊔ β'.range
  have hS : S.FG := by
    simp only [S, ← Algebra.map_top]
    exact (Algebra.FiniteType.out.map _).sup (Algebra.FiniteType.out.map _)
  have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType _).1 hS
  let δ : x.1.obj →ₐ[k] S := β.codRestrict S fun a => le_sup_left (α := Subalgebra k T) ⟨a, rfl⟩
  let δ' : x'.1.obj →ₐ[k] S := β'.codRestrict S fun a => le_sup_right (α := Subalgebra k T) ⟨a, rfl⟩
  let y := chartPoint (X := X) S (algHomEquivSpec δ ≫ pointLift x)
  have hy : IsClose (pointLift y) (algHomEquivSpec δ ≫ pointLift x) :=
    reductionInclusion_pointLift y
  obtain ⟨f, hf⟩ := exists_hom_of_isClose (x' := y) δ hy
  obtain ⟨f', hf'⟩ := exists_hom_of_isClose (x' := y) δ' <| hy.trans <| by
    refine IsClose.of_comp_injective (ι := S.val) Subtype.val_injective ?_
    have e : algHomEquivSpec S.val ≫ algHomEquivSpec δ ≫ pointLift x =
        algHomEquivSpec β ≫ pointLift x := (algHomEquivSpec_comp_assoc _ _ _).symm.trans
      (congrArg (algHomEquivSpec · ≫ pointLift x) (AlgHom.val_comp_codRestrict _ _ _))
    have e' : algHomEquivSpec S.val ≫ algHomEquivSpec δ' ≫ pointLift x' =
        algHomEquivSpec β' ≫ pointLift x' := (algHomEquivSpec_comp_assoc _ _ _).symm.trans
      (congrArg (algHomEquivSpec · ≫ pointLift x') (AlgHom.val_comp_codRestrict _ _ _))
    exact (congrArg₂ IsClose e e').mpr h
  exact ⟨y, f, f', S.val, Subtype.val_injective,
    (congrArg S.val.comp hf).trans (AlgHom.val_comp_codRestrict _ _ _),
    (congrArg S.val.comp hf').trans (AlgHom.val_comp_codRestrict _ _ _)⟩

/-- Two common images have a common image in which the maps agree. -/
theorem exists_refinement_comp {y y' : ReductionPoint X} (f : x ⟶ y) (f' : x ⟶ y')
    (γ : y.1.obj →ₐ[k] T) (γ' : y'.1.obj →ₐ[k] T)
    (h : γ.comp f.1.hom.hom = γ'.comp f'.1.hom.hom) :
    ∃ (z : ReductionPoint X) (g : y ⟶ z) (g' : y' ⟶ z) (δ : z.1.obj →ₐ[k] T),
      Function.Injective δ ∧ δ.comp g.1.hom.hom = γ ∧ δ.comp g'.1.hom.hom = γ' ∧
        f ≫ g = f' ≫ g' := by
  have hclose : IsClose (algHomEquivSpec γ ≫ pointLift y) (algHomEquivSpec γ' ≫ pointLift y') := by
    refine ((isClose_pointLift f).comp γ).trans
      (IsClose.trans ?_ ((isClose_pointLift f').comp γ').symm)
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, h]
    exact .refl _
  obtain ⟨z, g, g', δ, hδ, hg, hg'⟩ := exists_refinement γ γ' hclose
  refine ⟨z, g, g', δ, hδ, hg, hg', hom_ext_of_comp_injective hδ ?_⟩
  change δ.comp (g.1.hom.hom.comp f.1.hom.hom) = δ.comp (g'.1.hom.hom.comp f'.1.hom.hom)
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hg, hg', h]

end SatakeTheory.RankOne.LanglandsStatement

end
