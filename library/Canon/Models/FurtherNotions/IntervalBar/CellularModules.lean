import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.FoundationalLemmas.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.InfinityCat.TruthValuesBar
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Models.FurtherNotions.IntervalBar.CellularOperators
import Canon.Models.FurtherNotions.IntervalBar.Pushforward

/-!
# The relative tensor product of a pair of modules over the cellular objects over `[2]`

A right and a left module over one algebra are an algebra over `AssocRL`, or an algebra over the
cellular objects over `[2]`, a pair of bimodules.  Every algebra of the first kind yields one of the
second kind, with equivalent families `(M, A, …, A, N)`.  If these families are equivalent, then the
relative tensor products are the same.

## Main results

* `ComparisonTheorems.IntervalModules.exists_cellular_families`
* `ComparisonTheorems.IntervalModules.isBarConstruction_iff_of_families`
* `ComparisonTheorems.IntervalModules.isRelativeTensorProduct_iff_of_families`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

open Cellular

/-- An edge from a pointed finite set to `{*, 1}` that sends no other point to the base point. -/
theorem exists_eq_fold {X : FinPtd.{u}} {Y : FinPtd.{u}} {f : X ⟶ Y} (hf : ∀ i, f i ≠ none)
    (h : NFin.{u}.δ 0 (ComposableArrows.mk₁ f) = NFin.pt 1) :
    ∃ n, ComposableArrows.mk₁ f = (NFin.fold n).edge := by
  obtain rfl : Y = FinPtd.of 1 := congrArg (fun z : NFin.{u} _⦋0⦌ => z.left) h
  refine ⟨X.card, congrArg ComposableArrows.mk₁ (funext fun i => ?_)⟩
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hf i)
  exact hk.trans (congrArg some (Subsingleton.elim (α := Fin 1) k 0))

/-- The cut functor sends an active edge to `[1]` to the map of pointed finite sets that sends every
point but the base point to `1`. -/
theorem exists_cut_eq_fold {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e)
    (h : (NDelta.{u} 1).δ 0 e = NDelta.corolla 1) :
    ∃ n, (NDelta.cut 1).app _ e = (NFin.fold n).edge := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : Y = op (DeltaN.corolla 1) := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h
  obtain ⟨n, hn⟩ := exists_eq_fold (f := (DeltaN.cut 1).map f)
    (DeltaN.cut_map_ne_none_of_isActive he) (ComposableArrows.ext₀ rfl)
  exact ⟨n, (nerveMap_app_mk₁ (DeltaN.cut 1) f).trans hn⟩

/-- An isomorphism of pointed finite sets followed by a map that sends every point but the base
point to `1` is such a map. -/
theorem exists_δ_one_eq_fold {t : NFin.{u} _⦋2⦌} (h₂ : NFin.{u}.IsInvertibleEdge (NFin.δ 2 t))
    (h₀ : ∃ n, NFin.δ 0 t = (NFin.fold n).edge) : ∃ n, NFin.δ 1 t = (NFin.fold n).edge := by
  obtain ⟨X, Y, Z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  obtain ⟨n, hn⟩ := h₀
  have e₁ : NFin.δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) :=
    nerve.δ₁_mk₂_eq f g
  have hg : ∀ i, (ComposableArrows.mk₁ g).hom i ≠ none := by
    rw [(nerve.δ₀_mk₂_eq f g).symm.trans hn]
    exact fun _ => Option.some_ne_none _
  have : IsIso f := isIso_of_isInvertibleEdge_nerve_mk₁ f (nerve.δ₂_mk₂_eq f g ▸ h₂)
  rw [e₁]
  refine exists_eq_fold (fun i => ?_) ?_
  · have hi : (f i).bind (inv f) = some i := congrFun (IsIso.hom_inv_id f) i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h : f i = none => by simp [h] at hi
    exact (congrArg (Option.bind · g) hj).trans_ne (hg j)
  · have e₀ : NFin.δ 0 (ComposableArrows.mk₁ (f ≫ g)) = NFin.δ 0 (ComposableArrows.mk₁ g) :=
      ComposableArrows.ext₀ rfl
    rw [e₀, (nerve.δ₀_mk₂_eq f g).symm.trans hn]
    exact (NFin.fold n).tgt_eq

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {E : assocRL.{u}.1 ⟶ V}
  {B : NDelta.cellOver.{u} DeltaN.two ⟶ associativeMonoidalTotal q}

/-- Let the families `(M, A, …, A, N)` of `E` and of `B` be equivalent.  Then the two-sided bar
construction of `E` is equivalent to every simplicial object to which the bar construction of `B` is
actively pushed forward. -/
theorem areNaturallyEquivalent_of_isActivePushforward
    (hEB : AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
      (NDelta.bar ≫ B ≫ pullback.fst q _))
    {S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
    (hS : IsBarConstruction q E S)
    {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u})}
    {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ associativeMonoidalTotal q}
    (hG : IsActivePushforward (associativeMonoidal q) G) (h₀ : ι₀ ≫ G = NDelta.bar ≫ B)
    (h₁ : ι₁ ≫ G = d ≫ (deltaUnderlying 1 (associativeMonoidal q)).ι) :
    AreNaturallyEquivalent (simplexMap ≫ S) (d ≫ associativeUnderlying q) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  obtain ⟨hq, -, G', h₀', h₁', hG'⟩ := hS
  have hq := hq.isCoCartesianFibration
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨H, H₀, H₁, hH⟩ := hEB
  let a : NDelta.{u} 1 ⊗ Δ[1] ⟶ V := simplexMap ▷ Δ[1] ≫ G'
  let b : NDelta.{u} 1 ⊗ Δ[1] ⟶ V := G ≫ pullback.fst q _
  have a₀ : ι₀ ≫ a = simplexMap ≫ barFamilies ≫ E := by rw [ι₀_comp_assoc, h₀']
  have a₁ : ι₁ ≫ a = (simplexMap ≫ S) ≫ (underlying q).ι := by
    rw [ι₁_comp_assoc, h₁', Category.assoc]
  have b₀ : ι₀ ≫ b = NDelta.bar ≫ B ≫ pullback.fst q _ := by
    rw [← Category.assoc, h₀, Category.assoc]
  have b₁ : ι₁ ≫ b = (d ≫ associativeUnderlying q) ≫ (underlying q).ι := by
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc, associativeUnderlying,
      Subcomplex.lift_ι]
  have hb (k) : ∃ n, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b ≫ q) =
      (NFin.fold n).edge := by
    obtain ⟨n, hn⟩ := exists_cut_eq_fold (hG k).2 (by
      rw [← component_comp, δ_zero_component, reassoc_of% h₁, fibre_ι_comp, comp_const,
        SSet.const_app_vertex])
    refine ⟨n, Eq.trans ?_ hn⟩
    rw [← component_comp, ← component_comp]
    exact congrArg (fun f => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ f))
      ((Category.assoc _ _ _).trans ((congrArg (G ≫ ·) sq.w).trans (Category.assoc _ _ _).symm))
  have : InnerFibration (terminal.from NFin.{u}) := (quasicategory_iff_innerFibration _).1 ‹_›
  obtain ⟨π, π₂, π₀, -⟩ := exists_prism_over (q := terminal.from NFin.{u}) (H ≫ q) (b ≫ q)
    (by rw [← Category.assoc, ← Category.assoc, H₁, b₀]) (terminal.from _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  obtain ⟨c, cq, c₀, c₁, hc⟩ := exists_composite_over hq.1 H b (H₁.trans b₀.symm) π π₂ π₀
    (fun k => isCoCartesianEdge_of_isInvertibleEdge hq.1 _ ((isInvertibleEdge_iff_edge _).1 (hH k)))
    fun k => by
      rw [component_comp]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2 (hG k).1
  have hac : a ≫ q = c ≫ q := by
    refine foldHomotopy_ext ?_ ?_ (fun k => ?_) fun k => ?_
    · rw [reassoc_of% a₀, reassoc_of% c₀, reassoc_of% H₀]
    · rw [reassoc_of% a₁, reassoc_of% c₁, reassoc_of% b₁, fibre_ι_comp]
      simp only [comp_const]
    · rw [component_comp, HoCat.component_whiskerRight]
      exact (hG' _).2
    · have face (i : Fin 3) : NFin.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ π)) =
          SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ NDelta.{u} 1 ◁ stdSimplex.δ i ≫ π) := by
        rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
      rw [cq, ← face]
      refine exists_δ_one_eq_fold ?_ ?_
      · rw [face, π₂, component_comp]
        exact LocalizationExistence.isInvertibleEdge_app q ((isInvertibleEdge_iff_edge _).1 (hH k))
      · rw [face, π₀]
        exact hb k
  obtain ⟨e, e₀, e₁, eq, he⟩ := hq.exists_invertible_between_ends a c hac.symm (by rw [a₀, c₀, H₀])
    (fun k => by
      rw [HoCat.component_whiskerRight]
      exact (hG' _).1) hc
  refine SatakeTheory.areNaturallyEquivalent_of_fibre ?_
  rw [← a₁, ← b₁, ← c₁]
  exact areNaturallyEquivalentOver_of_transformation e e₀ e₁ eq he

/-- The bar construction of a pair of modules over the cellular objects over `[2]` is actively
pushed forward to a simplicial object. -/
theorem exists_isActivePushforward [InfinityCat.IsSymmetricMonoidal q]
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}))
      (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ associativeMonoidalTotal q),
      IsActivePushforward (associativeMonoidal q) G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 (associativeMonoidal q)).ι := by
  obtain ⟨G, hGp, hG₀, hG⟩ :=
    (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration.exists_coCartesian_homotopy
      (NDelta.bar ≫ B) (nerveHomotopy PropFam.barEnds) ((ι₀_nerveHomotopy PropFam.barEnds).trans
        (congrArg (NDelta.bar ≫ ·) hB.1).symm)
  have h₁ : (ι₁ ≫ G) ≫ associativeMonoidal q = SSet.const (NDelta.corolla 1) := by
    rw [Category.assoc, hGp]
    exact (ι₁_nerveHomotopy PropFam.barEnds).trans (nerveMap_const _)
  refine ⟨Subcomplex.lift (ι₁ ≫ G) (range_le_fibre _ _ _ h₁), G, fun k => ⟨hG k, ?_⟩, hG₀,
    (Subcomplex.lift_ι _ _).symm⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
  have hX : NDelta.IsActiveEdge (ComposableArrows.mk₁ (PropFam.barEnds.{u}.app X)) :=
    show DeltaN.IsActive (PropFam.barEnds.app X).unop from fun _ => ⟨rfl, rfl⟩
  exact (congrArg NDelta.IsActiveEdge ((component_comp _ _ _).symm.trans
    ((congrArg (fun H => SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ H)) hGp).trans
      (component_nerveHomotopy PropFam.barEnds X)))).mpr hX

/-- Let `E` be an algebra over `AssocRL` and `B` an algebra over the cellular objects over `[2]`,
with equivalent families `(M, A, …, A, N)`.  Then a simplicial object is the two-sided bar
construction of `E` if and only if the bar construction of `B` is actively pushed forward to it. -/
theorem isBarConstruction_iff_of_families [hq : InfinityCat.IsSymmetricMonoidal q]
    (hE : IsOperadMap assocRL.2 q E)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B)
    (hEB : AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
      (NDelta.bar ≫ B ≫ pullback.fst q _))
    (S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶
      (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u})) :
    IsBarConstruction q E (S ≫ associativeUnderlying q) ↔
      ∃ G : NDelta.{u} 1 ⊗ Δ[1] ⟶ associativeMonoidalTotal q,
        IsActivePushforward (associativeMonoidal q) G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
          ι₁ ≫ G = simplexMap ≫ S ≫ (deltaUnderlying 1 (associativeMonoidal q)).ι := by
  have := isIso_associativeUnderlying q
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hp := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration
  have := hp.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) :=
    quasicategory_fibre _ _
  constructor
  · intro hS
    obtain ⟨d, G, hG, h₀, h₁⟩ := exists_isActivePushforward hB
    have e := areNaturallyEquivalent_of_isActivePushforward hEB hS hG h₀ h₁
    rw [← Category.assoc, areNaturallyEquivalent_comp_isIso_iff] at e
    obtain ⟨G', hG', hGp, h₀', h₁'⟩ := exists_coCartesian_homotopy_of_areNaturallyEquivalent hp
      (fun k => (hG k).1) h₁ e.symm
    refine ⟨G', fun k => ⟨hG' k, ?_⟩, h₀'.trans h₀, h₁'.trans (Category.assoc _ _ _)⟩
    have := (hG k).2
    rwa [← component_comp, ← hGp, component_comp] at this
  · rintro ⟨G, hG, h₀, h₁⟩
    obtain ⟨S', hS'⟩ := exists_isBarConstruction hq hE
    refine hS'.iff_areNaturallyEquivalent.2 ?_
    have e := areNaturallyEquivalent_of_isActivePushforward hEB hS' hG h₀
      (h₁.trans (Category.assoc _ _ _).symm)
    simpa using e.comp_left (inv simplexMap)

/-- Let `E` be an algebra over `AssocRL` and `B` an algebra over the cellular objects over `[2]`,
with equivalent families `(M, A, …, A, N)`.  Then their relative tensor products are the same. -/
theorem isRelativeTensorProduct_iff_of_families [hq : InfinityCat.IsSymmetricMonoidal q]
    (hE : IsOperadMap assocRL.2 q E)
    (hB : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B)
    (hEB : AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
      (NDelta.bar ≫ B ≫ pullback.fst q _))
    (x : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) _⦋0⦌) :
    IsRelativeTensorProduct q E ((associativeUnderlying q).app _ x) ↔
      InfinityCat.IsRelativeTensorProduct (associativeMonoidal q) B x := by
  have := isIso_associativeUnderlying q
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have key {S : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ (underlying q : SSet.{u})}
      (hS : IsBarConstruction q E S)
      {d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u})}
      {G : NDelta.{u} 1 ⊗ Δ[1] ⟶ associativeMonoidalTotal q}
      (hG : IsActivePushforward (associativeMonoidal q) G) (h₀ : ι₀ ≫ G = NDelta.bar ≫ B)
      (h₁ : ι₁ ≫ G = d ≫ (deltaUnderlying 1 (associativeMonoidal q)).ι) :
      (∃ h, ι₀ ≫ h = S ∧ IsColimitCocone h ((associativeUnderlying q).app _ x)) ↔
        ∃ h, ι₀ ≫ h = d ∧ IsColimitCocone h x := by
    have e := areNaturallyEquivalent_of_isActivePushforward hEB hS hG h₀ h₁
    constructor
    · rintro ⟨h, rfl, hx⟩
      have hx := hx.iso_comp (asIso simplexMap)
      obtain ⟨h', hh', hx'⟩ := hx.exists_of_areNaturallyEquivalent_of_apex
        (by rwa [asIso_hom, ι₀_comp_assoc])
      exact ⟨h' ≫ inv (associativeUnderlying q),
        by rw [← Category.assoc, hh', Category.assoc, IsIso.hom_inv_id, Category.comp_id],
        (isColimitCocone_comp_iso_iff (associativeUnderlying q) _ _).1
          (by rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩
    · rintro ⟨h, rfl, hx⟩
      obtain ⟨h', hh', hx'⟩ := ((isColimitCocone_comp_iso_iff (associativeUnderlying q) _ _).2
        hx).exists_of_areNaturallyEquivalent_of_apex (by rw [← Category.assoc]; exact e.symm)
      exact ⟨inv simplexMap ▷ Δ[1] ≫ h', by rw [ι₀_comp_assoc, hh', IsIso.inv_hom_id_assoc],
        hx'.iso_comp (asIso simplexMap).symm⟩
  constructor
  · rintro ⟨S, hS, hX⟩
    obtain ⟨d, G, hG, h₀, h₁⟩ := exists_isActivePushforward hB
    obtain ⟨h, hh, hx⟩ := (key hS hG h₀ h₁).1 hX
    exact ⟨isDeltaMonoidal_associativeMonoidal q, hB, d, G, h, hG, h₀, h₁, hh, hx⟩
  · rintro ⟨-, -, d, G, h, hG, h₀, h₁, hh, hx⟩
    obtain ⟨S, hS⟩ := exists_isBarConstruction hq hE
    exact ⟨S, hS, (key hS hG h₀ h₁).2 ⟨h, hh, hx⟩⟩

/-- A bijection of the members is an isomorphism of pointed finite sets. -/
theorem isIso_of_bijective {X Y : FinPtd.{u}} {f : X ⟶ Y} {g : Fin X.card → Fin Y.card}
    (hg : Function.Bijective g) (hf : ∀ i, f i = some (g i)) : IsIso f := by
  obtain rfl : f = fun i => some (g i) := funext hf
  let e := Equiv.ofBijective g hg
  exact ⟨fun j => some (e.symm j), funext fun i => congrArg some (e.symm_apply_apply i),
    funext fun i => congrArg some (e.apply_symm_apply i)⟩

/-- **Every algebra over `AssocRL` yields an algebra over the cellular objects over `[2]`** with
equivalent families `(M, A, …, A, N)`. -/
theorem exists_cellular_families [hq : InfinityCat.IsSymmetricMonoidal q]
    (hE : IsOperadMap assocRL.2 q E) :
    ∃ B : NDelta.cellOver.{u} DeltaN.two ⟶ associativeMonoidalTotal q,
      IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (associativeMonoidal q) B ∧
        AreNaturallyEquivalent (simplexMap ≫ barFamilies ≫ E)
          (NDelta.bar ≫ B ≫ pullback.fst q _) := by
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hq := hq.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨G, hGq, hG₀, hG⟩ := hq.exists_coCartesian_homotopy (nerveMap steps ≫ E)
    (nerveHomotopy stepsIncl) ((ι₀_nerveHomotopy stepsIncl).trans
      (congrArg (nerveMap steps ≫ ·) hE.1).symm)
  have h₁ : (ι₁ ≫ G) ≫ q = NDelta.cellOverProj DeltaN.two ≫ NDelta.cut 1 := by
    rw [Category.assoc, hGq]
    exact ι₁_nerveHomotopy stepsIncl
  have hB : pullback.lift (ι₁ ≫ G) (NDelta.cellOverProj DeltaN.two) h₁ ≫ pullback.fst q _ =
    ι₁ ≫ G := pullback.lift_fst _ _ _
  refine ⟨pullback.lift (ι₁ ≫ G) (NDelta.cellOverProj DeltaN.two) h₁,
    ⟨pullback.lift_snd _ _ _, fun e _ he => IsCoCartesianEdge.of_isPullback sq ?_⟩, ?_⟩
  · rw [← NatTrans.comp_app_apply, hB]
    refine isCoCartesianEdge_app_of_homotopy hq.1 G hG e ?_
    rw [hG₀]
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (congrArg (fun z => IsCoCartesianEdge q (E.app _ z)) (nerveMap_app_mk₁ steps f)).mpr
      (hE.2 _ ((isInertEdgeOver_assocRL_iff (steps.map f)).2 (isInert_steps_map f he))).2
  · rw [hB]
    have key {K : SSet.{u}} (H : K ⊗ Δ[1] ⟶ V) (hH : ∀ k, ∃ (X Y : FinPtd.{u}) (f : X ⟶ Y),
        IsIso f ∧ q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) =
          ComposableArrows.mk₁ f ∧
          IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) :
        AreNaturallyEquivalent (ι₀ ≫ H) (ι₁ ≫ H) := by
      refine ⟨H, rfl, rfl, fun k => (isInvertibleEdge_iff_edge _).2 ?_⟩
      obtain ⟨X, Y, f, hf, h, h'⟩ := hH k
      exact h'.isInvertibleEdge_of_base hq.1 (Edge.mk' _)
        ((congrArg _ h).mpr (isInvertibleEdge_nerve_mk₁ f))
    have H₁ := key (nerveHomotopy barSteps ≫ E) fun k => by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
      have hc : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫
          nerveHomotopy barSteps ≫ E) = E.app (op ⦋1⦌) (ComposableArrows.mk₁ (barSteps.app X)) :=
        (component_comp _ _ _).trans
          (congrArg (E.app (op ⦋1⦌)) (component_nerveHomotopy barSteps X))
      have hE' := hE.2 _ ((isInertEdgeOver_assocRL_iff _).2 (isInert_barSteps_app X))
      refine ⟨_, _, AssocRL.Operators.forget.map (barSteps.app X),
        isIso_of_bijective (barStep_bijective X) fun i => rfl, ?_, ?_⟩
      · rw [hc]
        refine Eq.trans ?_ (nerveMap_app_mk₁ AssocRL.Operators.forget (barSteps.app X))
        exact congrArg (fun F => F.app (op ⦋1⦌) (ComposableArrows.mk₁ (barSteps.app X))) hE.1
      · rw [hc]
        exact hE'.2
    have H₂ := key (NDelta.bar ▷ Δ[1] ≫ G) fun k => by
      rw [HoCat.component_whiskerRight]
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
      refine ⟨_, _, stepsIncl.app (DeltaN.bar.op.obj X), isIso_of_bijective
        ⟨step_injective _, fun i => exists_step_eq _ (mem_midSteps_bar X i)⟩ fun i => rfl, ?_, hG _⟩
      rw [← component_comp, hGq]
      exact (congrArg (fun z => SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫
        nerveHomotopy stepsIncl)) (nerveMap_app_mk₀ DeltaN.bar.op X)).trans
          (component_nerveHomotopy stepsIncl (DeltaN.bar.op.obj X))
    have a₀ : ι₀ ≫ nerveHomotopy barSteps ≫ E = simplexMap ≫ barFamilies ≫ E :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E) (ι₀_nerveHomotopy barSteps))
    have a₁ : ι₁ ≫ nerveHomotopy barSteps ≫ E = NDelta.bar ≫ nerveMap steps ≫ E :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E) (ι₁_nerveHomotopy barSteps))
    rw [a₀, a₁] at H₁
    rw [ι₀_comp_assoc, ι₁_comp_assoc, hG₀] at H₂
    exact H₁.trans H₂

end ComparisonTheorems.IntervalModules
