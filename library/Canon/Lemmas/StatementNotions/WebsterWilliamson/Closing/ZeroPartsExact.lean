import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.VertexClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ZeroParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeExact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The complex of the restrictions to common zeros

The restrictions of a sheaf to the zeros of some of finitely many functions form a cube. Its complex
is exact in positive degrees.

## Main definitions

* `WebsterWilliamson.QuotientStack.toZeroParts`: the maps from the sheaf to its restrictions.

## Main results

* `WebsterWilliamson.exactAt_cubeComplex_of_isOpenQuotient`: the same for open parts of any site.
* `WebsterWilliamson.QuotientStack.exactAt_zeroParts`
-/

universe w v u

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  [HasSheafify J (ModuleCat.{w} R)]

/-- The kernel of one quotient has a quotient in the kernel of another one. -/
theorem IsOpenQuotient.of_exact {P Q : ObjectProperty C} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X}
    {hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → Q Y → Q X} {X X' Y Y' K L : Sheaf J (ModuleCat.{w} R)}
    {s : X ⟶ Y} {t : Y ⟶ Y'} (hs : IsOpenQuotient hP s) (hst : IsOpenQuotient hQ (s ≫ t))
    {u : X ⟶ X'} {i : K ⟶ X} {w : i ≫ u = 0} (hi : (ShortComplex.mk i u w).Exact) [Mono i]
    {j : L ⟶ Y} [Mono j] (hj : j ≫ t = 0) {n : K ⟶ L} (hn : n ≫ j = i ≫ s)
    (h : ∀ q, Q q → ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f →
      P q' ∨ ∀ x : X.obj.obj (op q'), u.hom.app (op q') x = 0) : IsOpenQuotient hP n := by
  have inj {K X : Sheaf J (ModuleCat.{w} R)} (i : K ⟶ X) [Mono i] (q : Cᵒᵖ) :
      Function.Injective (i.hom.app q) :=
    have := (sheafToPresheaf J (ModuleCat.{w} R) ⋙ (evaluation _ _).obj q).map_mono i
    (ModuleCat.mono_iff_injective (i.hom.app q)).1 this
  refine ⟨Preadditive.epi_of_cancel_zero _ fun {Z} a ha ↦ ?_, fun {q} x ↦ ?_⟩
  · have := hs.epi
    let m := pullback.fst s j
    let l := pullback.snd s j
    have hml : m ≫ s = l ≫ j := pullback.condition
    rw [← cancel_epi l, comp_zero]
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    have key {r : Cᵒᵖ} (g : q ⟶ r) (hg : s.hom.app r (X.obj.map g (m.hom.app q x)) = 0 ∨
        u.hom.app r (X.obj.map g (m.hom.app q x)) = 0) :
        Z.obj.map g ((l ≫ a).hom.app q x) = 0 := by
      let x' := (pullback s j).obj.map g x
      have h₁ : m.hom.app r x' = X.obj.map g (m.hom.app q x) :=
        ConcreteCategory.congr_hom (m.hom.naturality g) x
      have h₂ : s.hom.app r (m.hom.app r x') = j.hom.app r (l.hom.app r x') :=
        ConcreteCategory.congr_hom congr(($hml).hom.app r) x'
      refine (ConcreteCategory.congr_hom ((l ≫ a).hom.naturality g) x).symm.trans ?_
      rw [← h₁] at hg
      obtain hg | hg := hg
      · have h₃ : l.hom.app r x' = 0 :=
          inj j r (h₂.symm.trans (hg.trans (map_zero (j.hom.app r).hom).symm))
        exact (congrArg (a.hom.app r) h₃).trans (map_zero (a.hom.app r).hom)
      · obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hi.map_of_mono_of_preservesKernel
          (sheafToPresheaf J (ModuleCat.{w} R) ⋙ (evaluation _ _).obj r) ‹_› inferInstance) _ hg
        have h₃ : n.hom.app r y = l.hom.app r x' := inj j r
          ((ConcreteCategory.congr_hom congr(($hn).hom.app r) y).trans
            ((congrArg (s.hom.app r) hy).trans h₂))
        exact (congrArg (a.hom.app r) h₃).symm.trans
          (ConcreteCategory.congr_hom congr(($ha).hom.app r) y)
    have hx : m ≫ s ≫ t = 0 := by
      rw [← Category.assoc, hml, Category.assoc, hj, comp_zero]
    refine section_ext Z ((hst.app_eq_zero_iff _).1 (ConcreteCategory.congr_hom
      congr(($hx).hom.app q) x)) fun q₁ f₁ hf₁ ↦ .trans ?_ (map_zero (Z.obj.map f₁.op).hom).symm
    obtain hf₁ | hf₁ := hf₁
    · obtain ⟨T, hT, hT'⟩ := h q₁ hf₁
      refine section_ext Z hT fun q₂ f₂ hf₂ ↦ .trans ?_ (map_zero (Z.obj.map f₂.op).hom).symm
      exact (ConcreteCategory.congr_hom (Z.obj.map_comp f₁.op f₂.op) _).symm.trans
        (key _ ((hT' f₂ hf₂).imp (fun h ↦ hs.app_eq_zero h _) fun h ↦ h _))
    · exact key _ (.inl ((congrArg (s.hom.app _) hf₁).trans (map_zero (s.hom.app _).hom)))
  · have h₁ : n.hom.app (op q) x = 0 ↔ s.hom.app (op q) (i.hom.app (op q) x) = 0 :=
      (map_eq_zero_iff (j.hom.app (op q)).hom (inj j (op q))).symm.trans
        (Eq.congr_left (ConcreteCategory.congr_hom congr(($hn).hom.app (op q)) x))
    refine h₁.trans ((hs.app_eq_zero_iff _).trans (iff_of_eq (congrArg (· ∈ J q) ?_)))
    ext q' f
    exact or_congr_right ((Eq.congr_left
      (ConcreteCategory.congr_hom (i.hom.naturality f.op) x)).symm.trans
        (map_eq_zero_iff (i.hom.app (op q')).hom (inj i (op q'))))

/-- Let a cube consist of the quotients of a sheaf by the sections that vanish off unions of open
parts. Then its complex is exact in positive degrees. -/
theorem exactAt_cubeComplex_of_isOpenQuotient [HasFiniteBiproducts (Sheaf J (ModuleCat.{w} R))]
    {m : ℕ} {O : Finset (Fin m) → ObjectProperty C} {hO : ∀ I ⦃X Y : C⦄, (X ⟶ Y) → O I Y → O I X}
    (h : ∀ (a : Fin m) (I : Finset (Fin m)) (q : C), O (insert a I) q →
      ∃ T ∈ J q, ∀ ⦃q' : C⦄ (f : q' ⟶ q), T f → O I q' ∨ O {a} q')
    {X : Sheaf J (ModuleCat.{w} R)} {P : Finset (Fin m) ⥤ Sheaf J (ModuleCat.{w} R)}
    (π : (Functor.const _).obj X ⟶ P) (hπ : ∀ I, IsOpenQuotient (hO I) (π.app I)) {c : ℤ}
    (hc : 0 < c) : (cubeComplex.obj P).ExactAt c := by
  induction m generalizing X with
  | zero =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc.le
    exact ShortComplex.exact_of_isZero_X₂ _ (isZero_cubeComplex P n (by omega))
  | succ m ih =>
    let r := Functor.whiskerRight lowerToUpper P
    let u := π.app (upper.obj ∅)
    have hπ' {I I' : Finset (Fin (m + 1))} (f : I ⟶ I') : π.app I ≫ P.map f = π.app I' :=
      (π.naturality f).symm.trans (Category.id_comp _)
    have hr (I : Finset (Fin m)) : Epi (r.app I) :=
      have := (hπ (upper.obj I)).epi
      epi_of_epi_fac (hπ' (lowerToUpper.app I))
    let α : (Functor.const (Finset (Fin m))).obj (kernel u) ⟶ lower ⋙ P :=
      { app I := kernel.ι u ≫ π.app (lower.obj I)
        naturality I I' f := (Category.id_comp _).trans
          ((congrArg (kernel.ι u ≫ ·) (hπ' (lower.map f))).symm.trans (Category.assoc _ _ _).symm) }
    have hα : α ≫ r = 0 := by
      ext I : 2
      have h₁ := hπ' (lowerToUpper.app I)
      have h₂ := hπ' (upper.map (homOfLE (Finset.empty_subset I)))
      refine (Category.assoc _ _ _).trans ((congrArg (kernel.ι u ≫ ·) (h₁.trans h₂.symm)).trans ?_)
      exact (kernel.condition_assoc u _).trans zero_comp
    refine exactAt_cubeComplex_of_shortExact (kernel.ι r) (kernel.condition r) (fun I ↦
      { exact := (ShortComplex.exact_kernel r).map ((evaluation _ _).obj I)
        mono_f := inferInstance
        epi_g := hr I }) (ih (O := fun I ↦ O (lower.obj I)) (hO := fun I ↦ hO _) (fun a I q hq ↦ ?_)
          (kernel.lift r α hα) fun I ↦ ?_)
    · rw [← insert_succ_lower] at hq
      simpa [lower] using h _ _ q hq
    · refine (hπ (lower.obj I)).of_exact (j := (kernel.ι r).app I) (t := r.app I)
        (hQ := hO (upper.obj I)) ((hπ' (lowerToUpper.app I)).symm ▸ hπ _)
        (ShortComplex.exact_kernel u)
        congr(($(kernel.condition r)).app I) congr(($(kernel.lift_ι r α hα)).app I) fun q hq ↦ ?_
      obtain ⟨T, hT, hT'⟩ := h 0 (lower.obj I) q hq
      exact ⟨T, hT, fun q' f hf ↦ (hT' f hf).imp_right fun h ↦ (hπ (upper.obj ∅)).app_eq_zero h⟩

end Site

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section Cover

variable {ι : Type} {t : ι → SemiInvariant S}

theorem noCommonZero_singleton_iff {i : ι} {q : Chart S F} :
    noCommonZero F t {i} q ↔ IsUnit ((t i).value q.point) := by
  simp [noCommonZero]

/-- Where some functions have no common zero, one of them is locally a unit. -/
theorem exists_isEtale_of_noCommonZero {I : Finset ι} {q : Chart S F} (h : noCommonZero F t I q)
    (P : PrimeSpectrum q.ring) : ∃ i ∈ I, ∃ (q' : Chart S F) (f : q' ⟶ q), noCommonZero F t {i} q' ∧
      Chart.IsEtale f ∧ P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) := by
  obtain ⟨_, ⟨i, hi, rfl⟩, hP⟩ := Set.not_subset.1 fun h' ↦ P.2.ne_top
    (top_le_iff.1 (h.ge.trans (Ideal.span_le.2 h')))
  let s := (t i).value q.point
  have : Algebra.Etale q.ring (Localization.Away s) := .of_isLocalizationAway s
  let f := q.ofEtaleMap (Localization.Away s)
  exact ⟨i, hi, _, f, noCommonZero_singleton_iff.2 ((Chart.associated_value (t i) f).isUnit_iff.1
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s)), q.isEtale_ofEtaleMap _,
    (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).ge hP⟩

theorem exists_cover_of_noCommonZero_insert [DecidableEq ι] {a : ι} {I : Finset ι} {q : Chart S F}
    (h : noCommonZero F t (insert a I) q) : ∃ T ∈ etaleTopology S F q,
      ∀ ⦃q' : Chart S F⦄ (f : q' ⟶ q), T f → noCommonZero F t I q' ∨ noCommonZero F t {a} q' := by
  refine ⟨⟨fun q' _ ↦ _ ∨ _, fun h g ↦ h.imp (noCommonZero_of_hom g) (noCommonZero_of_hom g)⟩,
    fun P ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨i, hi, q', f, hq, hf⟩ := exists_isEtale_of_noCommonZero h P
  refine ⟨q', f, ?_, hf⟩
  obtain rfl | hi := Finset.mem_insert.1 hi
  · exact .inr hq
  · exact .inl (noCommonZero_mono (Finset.singleton_subset_iff.2 hi) _ hq)

end Cover

variable {R : Type} [CommRing R] {m : ℕ} (t : Fin m → SemiInvariant S)
  (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R))

/-- The maps from a sheaf to its restrictions to common zeros. -/
def toZeroParts : (Functor.const _).obj X ⟶ (zeroParts F R t).flip.obj X where
  app I := toClosedPart (noCommonZero_of_hom (t := t) (I := I)) X
  naturality _ _ f := (Category.id_comp _).trans (toClosedPart_zeroParts_map f X).symm

/-- **The complex of the restrictions to common zeros is exact in positive degrees.** -/
theorem exactAt_zeroParts [HasFiniteBiproducts (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]
    {c : ℤ} (hc : 0 < c) : (cubeComplex.obj ((zeroParts F R t).flip.obj X)).ExactAt c :=
  exactAt_cubeComplex_of_isOpenQuotient (O := noCommonZero F t) (hO := fun _ ↦ noCommonZero_of_hom)
    (fun _ _ _ h ↦ exists_cover_of_noCommonZero_insert h) (toZeroParts t X)
    (fun _ ↦ isOpenQuotient_toClosedPart _ X) hc

end QuotientStack

end WebsterWilliamson
