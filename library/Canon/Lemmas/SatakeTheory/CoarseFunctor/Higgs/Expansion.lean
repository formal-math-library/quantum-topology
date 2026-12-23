import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm

/-!
# Expansions of functions on an open set of a curve

The functions on an affine open set of a curve over an algebra have expansions in the coordinate at
every point, also at a moving one.

## Main result

* `SatakeTheory.CoarseFunctor.exists_isDiscExpansion`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement
open LanglandsStatement.PuncturedDiscData
open scoped PowerSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

/-- The constant term of a power series over an algebra. -/
private def constantTerm (R : CommAlgCat.{u} k) : (R : Type u)⟦X⟧ →ₐ[k] R :=
  { (PowerSeries.constantCoeff : (R : Type u)⟦X⟧ →+* R) with
    commutes' := fun a => by
      rw [PowerSeries.algebraMap_apply]
      exact PowerSeries.constantCoeff_C _ }

/-- The centre of the disc around a point is the point. -/
private theorem centre_discι {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) : algHomEquivSpec (constantTerm R) ≫ (pointCover hx hV hs).discι =
      lift x (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec (constantTerm R) ≫ ·)
      (pointCover_discι_fst hx hV hs)).trans (Eq.trans ?_ (lift_fst _ _).symm))
    have hq : ⊤ ≤ (algHomEquivSpec (constantTerm R) ≫ discPoint hx hV hs).left ⁻¹ᵁ V := fun p _ =>
      le_preimage_discPoint hx hV hs (trivial : (algHomEquivSpec (constantTerm R)).left p ∈
        (⊤ : (testScheme (CommAlgCat.of k (R : Type u)⟦X⟧)).left.Opens))
    refine eq_of_curveValue (T := R) hV hq hx fun a => ?_
    exact (map_curveValue (φ := CommAlgCat.ofHom (constantTerm R)) rfl _ hq a).symm.trans
      (constantCoeff_curveValue_discPoint hx hV hs a)
  · refine (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec (constantTerm R) ≫ ·)
      (pointCover_discι_snd hx hV hs)).trans (Eq.trans ?_ (lift_snd _ _).symm))
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
      algHomEquivSpec_id)
    exact AlgHom.ext fun a => PowerSeries.constantCoeff_C a

variable {A B : CommAlgCat.{u} k} (f : A ⟶ B) {x : testScheme B ⟶ X} {R : CommAlgCat.{u} k}
  (q : B ⟶ R) (hq : ⊤ ≤ (testHom q ≫ x).left ⁻¹ᵁ V)

/-- The centre of the disc in the curve over the parameters. -/
private theorem centre_comp : algHomEquivSpec (constantTerm R) ≫ (pointCover hq hV hs).discι ≫
    X ◁ testHom (f ≫ q) = testHom q ≫ lift x (testHom f) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (centre_discι hV hs hq)).trans
    ((lift_whiskerLeft (testHom q ≫ x) (𝟙 (testScheme R)) (testHom (f ≫ q))).trans
      ((congrArg (lift _) ?_).trans (comp_lift _ _ _).symm)))
  exact (Category.id_comp _).trans (testHom_comp f q)

variable [IsOpenImmersion (lift x (testHom f)).left]

/-- **Functions on an open set of the curve have expansions** at all points. -/
theorem exists_isDiscExpansion : ∃ τ, IsDiscExpansion hV hs f q hq τ := by
  let i := lift x (testHom f)
  let g : testScheme (CommAlgCat.of k (R : Type u)⟦X⟧) ⟶ X ⊗ testScheme A :=
    (pointCover hq hV hs).discι ≫ X ◁ testHom (f ≫ q)
  have hr : Set.range g.left ⊆ Set.range i.left := by
    have key : ⊤ ≤ g.left ⁻¹ᵁ i.left.opensRange := by
      rintro (p : PrimeSpectrum (R : Type u)⟦X⟧) -
      have hp : p.asIdeal ⊔ RingHom.ker (constantTerm R) ≠ ⊤ := by
        intro h
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := 1)))
        refine p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
          (PowerSeries.isUnit_iff_constantCoeff.2 ?_))
        have h1 := congrArg (constantTerm R) hab
        rw [map_add, (RingHom.mem_ker).1 hb, add_zero, map_one] at h1
        exact (congrArg IsUnit h1).mpr isUnit_one
      obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal _ hp
      obtain ⟨m', hm'⟩ : (⟨m, hm.isPrime⟩ : PrimeSpectrum (R : Type u)⟦X⟧) ∈
          Set.range (PrimeSpectrum.comap (constantTerm R).toRingHom) :=
        (range_comap_of_surjective _ (constantTerm R).toRingHom
          PowerSeries.constantCoeff_surj).ge (le_sup_right.trans hpm)
      have h1 : g.left (⟨m, hm.isPrime⟩ : PrimeSpectrum (R : Type u)⟦X⟧) ∈ i.left.opensRange := by
        refine ⟨(testHom q).left m', ?_⟩
        have h2 := congrArg (fun h => h.left m') (centre_comp hV hs f q hq)
        refine h2.symm.trans ?_
        rw [← hm']
        rfl
      have h3 : p ⤳ (⟨m, hm.isPrime⟩ : PrimeSpectrum (R : Type u)⟦X⟧) :=
        (PrimeSpectrum.le_iff_specializes _ _).1 (le_sup_left.trans hpm)
      exact h3.mem_open (g.left ⁻¹ᵁ i.left.opensRange).2 h1
    rintro _ ⟨p, rfl⟩
    exact key (Set.mem_univ p)
  let t : testScheme (CommAlgCat.of k (R : Type u)⟦X⟧) ⟶ testScheme B :=
    Over.homMk (IsOpenImmersion.lift i.left g.left hr) (by
      rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w g])
  refine ⟨CommAlgCat.ofHom (algHomEquivSpec.symm t), ?_⟩
  refine Eq.trans (congrArg (· ≫ i) (algHomEquivSpec.apply_symm_apply t)) ?_
  exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)

variable {hV hs f q hq} {τ τ' : B ⟶ CommAlgCat.of k (R : Type u)⟦X⟧}

namespace IsDiscExpansion

/-- The expansion is unique. -/
theorem unique (h : IsDiscExpansion hV hs f q hq τ) (h' : IsDiscExpansion hV hs f q hq τ') : τ = τ' := by
  have : Mono (lift x (testHom f)) := Over.mono_of_mono_left _
  have h1 : testHom τ = testHom τ' := (cancel_mono (lift x (testHom f))).1 (h.trans h'.symm)
  exact CommAlgCat.hom_ext (algHomEquivSpec.injective h1)

/-- The constant terms are the values at the point. -/
theorem constantCoeff (h : IsDiscExpansion hV hs f q hq τ) (b : B) :
    PowerSeries.constantCoeff (τ.hom b) = q.hom b := by
  have : Mono (lift x (testHom f)) := Over.mono_of_mono_left _
  have h1 : algHomEquivSpec (constantTerm R) ≫ testHom τ = testHom q :=
    (cancel_mono (lift x (testHom f))).1 ((Category.assoc _ _ _).trans ((congrArg
      (algHomEquivSpec (constantTerm R) ≫ ·) h).trans (centre_comp hV hs f q hq)))
  have h2 : (constantTerm R).comp τ.hom = q.hom :=
    algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans h1)
  exact AlgHom.congr_fun h2 b

omit [IsOpenImmersion (lift x (testHom f)).left] in
/-- The expansion is linear over the parameters. -/
theorem apply_parameter (h : IsDiscExpansion hV hs f q hq τ) (a : A) :
    τ.hom (f.hom a) = PowerSeries.C (q.hom (f.hom a)) := by
  have h1 : testHom τ ≫ testHom f =
      algHomEquivSpec (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧) ≫ testHom (f ≫ q) := by
    refine (congrArg (testHom τ ≫ ·) (lift_snd x (testHom f))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd X (testScheme A)) h).trans
        ((Category.assoc _ _ _).trans ((congrArg ((pointCover hq hV hs).discι ≫ ·)
          (whiskerLeft_snd X (testHom (f ≫ q)))).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ testHom (f ≫ q)) (pointCover_discι_snd hq hV hs)))))))
  have h2 : τ.hom.comp f.hom = (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧).comp (f ≫ q).hom :=
    algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans (h1.trans
      (algHomEquivSpec_comp _ _).symm))
  exact AlgHom.congr_fun h2 a

omit [IsOpenImmersion (lift x (testHom f)).left] in
/-- The expansion of the coordinate. -/
theorem apply_coordinate (h : IsDiscExpansion hV hs f q hq τ) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) :
    τ.hom (curveValue x hx s) = PowerSeries.C (q.hom (curveValue x hx s)) + PowerSeries.X := by
  have h1 : testHom τ ≫ x = discPoint hq hV hs :=
    (congrArg (testHom τ ≫ ·) (lift_fst x (testHom f))).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst X (testScheme A)) h).trans
        ((Category.assoc _ _ _).trans ((congrArg ((pointCover hq hV hs).discι ≫ ·)
          (whiskerLeft_fst X (testHom (f ≫ q)))).trans (pointCover_discι_fst hq hV hs)))))
  rw [map_curveValue h1 hx (le_preimage_discPoint hq hV hs), curveValue_discPoint_coordinate,
    map_curveValue (φ := q) rfl hx hq]

end IsDiscExpansion

end SatakeTheory.CoarseFunctor

end
