import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCover

/-!
# Maps of the covers of a curve by the complement of a moving point and a disc

The covers of a curve by the complement of a point and the disc around it are compatible with base
change.  A point that moves by a nilpotent function has the same complement, and its disc is the
same one with another coordinate.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pointCover_hom`: maps of the covers, from maps of series.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement
open LanglandsStatement.PuncturedDiscData
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}

/-- Coefficients of powers of the ideal of series with constant term in an ideal. -/
theorem coeff_mem_pow {A : Type*} [CommRing A] (J : Ideal A) (N : ℕ) {f : A⟦X⟧}
    (hf : f ∈ J.comap PowerSeries.constantCoeff ^ N) (i : ℕ) :
    PowerSeries.coeff i f ∈ J ^ (N - i) := by
  induction N generalizing f i with
  | zero => simp
  | succ N ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun f hf g hg => ?_) fun f g hf hg => ?_
    · rw [PowerSeries.coeff_mul]
      refine sum_mem fun ⟨a, b⟩ hab => ?_
      replace hab : a + b = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · have h := Ideal.mul_mem_mul (ih hf a) (show PowerSeries.coeff 0 g ∈ J by
          simpa using hg)
        rw [← pow_succ] at h
        exact Ideal.pow_le_pow_right (by omega) h
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_right _ _ (ih hf a))
    · rw [map_add]
      exact add_mem hf hg

/-- Series are separated by the powers of the ideal of those with nilpotent constant term. -/
theorem isHausdorff_comap_constantCoeff {A : Type*} [CommRing A] {J : Ideal A}
    (hJ : IsNilpotent J) :
    IsHausdorff (J.comap PowerSeries.constantCoeff) A⟦X⟧ := by
  obtain ⟨n, hn⟩ := hJ
  refine ⟨fun f hf => PowerSeries.ext fun i => ?_⟩
  have h := hf (n + i)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h
  simpa [hn] using coeff_mem_pow J _ h i

section Change

/-- Points that agree on a surjection have the same graph. -/
theorem range_graph_eq {B : Scheme.{u}} {X S T : Over B} (p : T ⟶ S)
    (hp : Function.Surjective p.left) {y y' : S ⟶ X} (h : p ≫ y = p ≫ y') :
    Set.range (pullback.lift y.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) =
      Set.range (pullback.lift y'.left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) := by
  have key : p.left ≫ pullback.lift (f := X.hom) (g := S.hom) y.left (𝟙 S.left) (by simp) =
      p.left ≫ pullback.lift y'.left (𝟙 S.left) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      exact congrArg CommaMorphism.left h
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hr (f : S.left ⟶ pullback X.hom S.hom) : Set.range f = Set.range (p.left ≫ f) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, hp.range_comp]
  rw [hr, hr (pullback.lift y'.left _ _), key]

/-- Maps of covers are given by those of the spaces and of the discs. -/
theorem DiscCover.exists_hom {Y' Y : Over (Spec (.of k))} {C' : DiscCover Y'} {C : DiscCover Y}
    (f : Y' ⟶ Y) (d : C'.disc ⟶ C.disc) (p : C'.punctured ⟶ C.punctured)
    (hd : d ≫ C.discι = C'.discι ≫ f)
    (hp : p ≫ C.toDisc = C'.toDisc ≫ d)
    (hr : Set.range (C'.offι ≫ f).left ⊆ Set.range C.offι.left) :
    ∃ m : Hom f C' C, m.disc = d ∧ m.punctured = p := by
  have := C.hasGlueCharts.1
  have : Mono C.offι := Over.mono_of_mono_left _
  let o : C'.off ⟶ C.off := Over.homMk (IsOpenImmersion.lift C.offι.left (C'.offι ≫ f).left hr)
    (by rw [← Over.w C.offι, IsOpenImmersion.lift_fac_assoc, Over.w])
  have ho : o ≫ C.offι = C'.offι ≫ f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  refine ⟨⟨o, d, p, ho, hd, (cancel_mono C.offι).1 ?_, hp⟩, rfl, rfl⟩
  rw [Category.assoc, C.isPullback.w, ← Category.assoc, hp, Category.assoc, hd, ← Category.assoc,
    ← C'.isPullback.w, Category.assoc, Category.assoc, ho]

variable {R R' : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {x' : testScheme R' ⟶ X}

/-- The complement of a point does not see nilpotent functions. -/
theorem preimage_graphsComplementOpens_onePoint [IsSeparated X.hom] (φ : R ⟶ R') {J : Ideal R'}
    (hJ : IsNilpotent J)
    (h : testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) ≫ testHom φ ≫ x =
      testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) ≫ x') :
    (X ◁ testHom φ).left ⁻¹ᵁ graphsComplementOpens (PointFibre.pointTuple (onePoint x)) =
      graphsComplementOpens (PointFibre.pointTuple (onePoint x')) := by
  have hp : Function.Surjective (testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).left := by
    intro p
    have h0 : J ≤ p.asIdeal := by
      obtain ⟨n, hn⟩ := hJ
      exact p.isPrime.le_of_pow_le (hn.trans_le bot_le)
    exact (range_comap_of_surjective _ (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective).ge (by rw [Ideal.mk_ker]; exact h0)
  have hr := range_graph_eq _ hp h
  rw [preimage_graphsComplementOpens]
  ext z
  refine (mem_graphsComplementOpens _ z).trans (Iff.trans ?_ (mem_graphsComplementOpens _ z).symm)
  refine ⟨fun hz i => ?_, fun hz i => ?_⟩
  · rw [show i = ⟨x', Finset.mem_singleton_self _⟩ from Subtype.ext (Finset.mem_singleton.1 i.2)]
    exact hr ▸ hz ⟨x, Finset.mem_singleton_self _⟩
  · rw [show i = ⟨x, Finset.mem_singleton_self _⟩ from Subtype.ext (Finset.mem_singleton.1 i.2)]
    exact hr ▸ hz ⟨x', Finset.mem_singleton_self _⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)

/-- **Maps of the covers** of points that agree modulo nilpotent functions, from maps of series. -/
theorem exists_pointCover_hom (φ : R ⟶ R') {J : Ideal R'} (hJ : IsNilpotent J)
    (h : ∀ a, curveValue x' hx' a - φ.hom (curveValue x hx a) ∈ J)
    (ψ : (R : Type u)⟦X⟧ →ₐ[k] (R' : Type u)⟦X⟧) (ψ' : (R : Type u)⸨X⸩ →ₐ[k] (R' : Type u)⸨X⸩)
    (hψ : ψ'.comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
      (LaurentSeries.ofPowerSeriesAlgHom k R').comp ψ)
    (hC : ∀ c, ψ (PowerSeries.C c) = PowerSeries.C (φ.hom c))
    (hX : PowerSeries.C (φ.hom (curveValue x hx s)) + ψ PowerSeries.X =
      PowerSeries.C (curveValue x' hx' s) + PowerSeries.X) :
    ∃ m : DiscCover.Hom (X ◁ testHom φ) (pointCover hx' hV hs) (pointCover hx hV hs),
      m.disc = algHomEquivSpec ψ ∧ m.punctured = algHomEquivSpec ψ' := by
  have hdisc : algHomEquivSpec ψ ≫ (pointCover hx hV hs).discι =
      (pointCover hx' hV hs).discι ≫ X ◁ testHom φ := by
    have h0 (f) : PowerSeries.constantCoeff (ψ f) - φ.hom (PowerSeries.constantCoeff f) ∈ J := by
      have h1 : PowerSeries.constantCoeff (ψ PowerSeries.X) ∈ J := by
        have h2 := congrArg PowerSeries.constantCoeff hX
        simp only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          add_zero] at h2
        rw [← eq_sub_iff_add_eq'] at h2
        exact h2 ▸ h s
      rw [PowerSeries.eq_X_mul_shift_add_const f, map_add, map_mul, hC]
      simpa using Ideal.mul_mem_right _ _ h1
    have := isHausdorff_comap_constantCoeff hJ
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec ψ ≫ ·)
        (pointCover_discι_fst hx hV hs)).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
          (congrArg ((pointCover hx' hV hs).discι ≫ ·) (whiskerLeft_fst X (testHom φ)))).trans
            (pointCover_discι_fst hx' hV hs)).symm))
      have hq : ⊤ ≤ (algHomEquivSpec ψ ≫ discPoint hx hV hs).left ⁻¹ᵁ V := fun p _ =>
        le_preimage_discPoint hx hV hs (trivial : (algHomEquivSpec ψ).left p ∈
          (⊤ : (testScheme (CommAlgCat.of k (R : Type u)⟦X⟧)).left.Opens))
      have hval (a) : ψ (curveValue (discPoint hx hV hs) (le_preimage_discPoint hx hV hs) a) =
          curveValue (R := CommAlgCat.of k (R' : Type u)⟦X⟧) _ hq a :=
        map_curveValue (φ := CommAlgCat.ofHom ψ) rfl _ hq a
      refine eq_of_isCoordinate (T := CommAlgCat.of k (R' : Type u)⟦X⟧) hV hs hq
        (le_preimage_discPoint hx' hV hs) ?_ (J.comap PowerSeries.constantCoeff) fun a => ?_
      · rw [← hval, curveValue_discPoint_coordinate, curveValue_discPoint_coordinate,
          map_add, hC, hX]
      · rw [← hval, Ideal.mem_comap, map_sub, constantCoeff_curveValue_discPoint]
        have h1 := sub_mem (h0 (curveValue (discPoint hx hV hs) (le_preimage_discPoint hx hV hs) a))
          (h a)
        rwa [constantCoeff_curveValue_discPoint, sub_sub_sub_cancel_right] at h1
    · refine (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec ψ ≫ ·)
        (pointCover_discι_snd hx hV hs)).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
          (congrArg ((pointCover hx' hV hs).discι ≫ ·) (whiskerLeft_snd X (testHom φ)))).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ testHom φ)
              (pointCover_discι_snd hx' hV hs)))).symm))
      refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
        (algHomEquivSpec_comp _ φ.hom))
      exact AlgHom.ext hC
  have hq : testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) ≫ testHom φ ≫ x =
      testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) ≫ x' := by
    refine eq_of_curveValue hV (fun p _ => hx (trivial : (testHom φ).left
      ((testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).left p) ∈
        (⊤ : (testScheme R).left.Opens))) (fun p _ => hx' (trivial :
          (testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).left p ∈
            (⊤ : (testScheme R').left.Opens))) fun a => ?_
    have h1 := map_curveValue (q := x) (φ := φ ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))
      (q' := testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) ≫ testHom φ ≫ x)
      (by rw [testHom_comp, Category.assoc]) hx (fun p _ => hx (trivial : (testHom φ).left
      ((testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).left p) ∈
        (⊤ : (testScheme R).left.Opens))) a
    have h2 := map_curveValue (q := x') (φ := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)) rfl hx'
      (fun p _ => hx' (trivial :
          (testHom (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).left p ∈
            (⊤ : (testScheme R').left.Opens))) a
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact ((Ideal.Quotient.eq (I := J)).2 (h a)).symm
  have hr : Set.range ((pointCover hx' hV hs).offι ≫ X ◁ testHom φ).left ⊆
      Set.range (pointCover hx hV hs).offι.left := by
    rintro _ ⟨p, rfl⟩
    refine (Set.ext_iff.1 (Scheme.Opens.range_ι (graphsComplementOpens
      (PointFibre.pointTuple (onePoint x)))) _).2 ?_
    exact (preimage_graphsComplementOpens_onePoint φ hJ hq).ge p.2
  exact DiscCover.exists_hom (C' := pointCover hx' hV hs) (C := pointCover hx hV hs) _ _
    (algHomEquivSpec ψ') hdisc ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec hψ).trans (algHomEquivSpec_comp _ _))) hr

end Change

end SatakeTheory.CoarseFunctor
