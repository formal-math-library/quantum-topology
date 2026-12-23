import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique

/-!
# The map between the ends for naturally equivalent diagrams

Naturally equivalent diagrams of infinity-categories classify equivalent coCartesian fibrations.  If
the natural equivalence is constant on a part of the shape, then the equivalence is the identity
over this part.  So two diagrams on `K × Δ¹` have the same map between the ends if there is a
natural equivalence between them that is constant over the first end.

## Main results

* `Supplements.AlgebrasUnder.exists_isEquivalenceOver_of_constant`
* `Supplements.AlgebrasUnder.isMapOfEnds_of_homotopy`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat FurtherTheory InfinityCat.transportArrows

namespace Supplements.AlgebrasUnder

section Transfer

variable {K E E' F Y : SSet.{u}} [Quasicategory K] {P : E ⟶ K ⊗ Δ[1]} {P' : E' ⟶ K ⊗ Δ[1]}
  {a : F ⟶ E} {p : F ⟶ K} {q : Y ⟶ K}

/-- An equivalence of fibrations that respects the parts over the first end keeps the map between
the ends. -/
theorem isMapOfEnds_of_isEquivalenceOver (hP : IsCoCartesianFibration P)
    (hP' : IsCoCartesianFibration P') (sq : IsPullback a p P ι₀) {g : E ⟶ E'}
    (sq' : IsPullback (a ≫ g) p P' ι₀) (hg : IsEquivalenceOver P P' g) {f : F ⟶ Y}
    (h : IsMapOfEnds P' (a ≫ g) q f) : IsMapOfEnds P a q f := by
  have hgc := (CatTransfer.exists_inverse_preserving hP hP' hg).2.1
  obtain ⟨l, hl, hl'⟩ := hg.exists_baseChange hP hP'
    (FurtherNotions.AssociatedMap.isPullback_lastPart P)
    (FurtherNotions.AssociatedMap.isPullback_lastPart P')
  obtain rfl := hg.1
  obtain ⟨s, t, hs, ht, hst⟩ := h
  let m := coCartesianArrowsOver.map g P' (cylinderArrows K) hgc
  have hm₀ : m ≫ s = sq.lift _ _ start_comp := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, hs, sq.lift_fst_assoc]
      exact coCartesianArrowsOver.map_start _ _ _ _
    · rw [sq.lift_snd, eq_lift_of_start sq' hs, Category.assoc, sq'.lift_snd]
      exact coCartesianArrowsOver.map_proj _ _ _ _
  have hm₁ : m ≫ target _ = target _ ≫ l := by
    rw [← cancel_mono (lastPart P').ι, Category.assoc, target_ι, Category.assoc, hl,
      ← Category.assoc (target _), target_ι]
    exact coCartesianArrowsOver.map_finish _ _ _ _
  refine ⟨sq.lift _ _ start_comp, l ≫ t, sq.lift_fst _ _ _,
    hl'.comp ht (isCoCartesianFibration_lastPart hP), ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left m hst
  rwa [← Category.assoc, hm₀, ← Category.assoc, hm₁, Category.assoc] at h

end Transfer

section Homotopic

variable {N M X : SSet.{u}}

/-- The cylinder on a map, along the coherent isomorphism. -/
noncomputable abbrev isoCylinder (f : X ⟶ M) : X ⊗ Δ[1] ⟶ coherentIso.{u} ⊗ M :=
  (β_ X Δ[1]).hom ≫ (forwardEdge ⊗ₘ f)

/-- It starts at the source of the coherent isomorphism. -/
theorem ι₀_isoCylinder (f : X ⟶ M) :
    ι₀ ≫ isoCylinder f = f ≫ lift (SSet.const coherentIso.x₀) (𝟙 M) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext ?_ rfl
  exact coherentIso_ext fun l => rfl

/-- It ends at the target of the coherent isomorphism. -/
theorem ι₁_isoCylinder (f : X ⟶ M) :
    ι₁ ≫ isoCylinder f = f ≫ lift (SSet.const coherentIso.x₁) (𝟙 M) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext ?_ rfl
  exact coherentIso_ext fun l => rfl

/-- The cylinder on a map is natural in its source. -/
theorem whiskerRight_isoCylinder (g : N ⟶ X) (f : X ⟶ M) :
    g ▷ Δ[1] ≫ isoCylinder f = isoCylinder (g ≫ f) :=
  rfl

/-- The cylinder on a map in the next universe. -/
theorem map_isoCylinder (f : X ⟶ M) :
    SSet.uliftFunctor.{u + 1, u}.map (isoCylinder f) ≫ coherentIsoTensorUlift M =
      (LeftStraighten.Family.uliftTensorIso X ⦋1⦌).inv ≫
        isoCylinder (SSet.uliftFunctor.{u + 1, u}.map f) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext (coherentIso_ext fun l => ?_) rfl
  change (WalkingIso.fromIso.{u} (WalkingIso.iso.{u + 1})).obj
    ((coherentIso.hom.edge : ComposableArrows WalkingIso.{u} 1).obj
      (stdSimplex.asOrderHom x.down.2 l)) =
    (coherentIso.hom.edge : ComposableArrows WalkingIso.{u + 1} 1).obj
      (stdSimplex.asOrderHom x.down.2 l)
  generalize stdSimplex.asOrderHom x.down.2 l = k
  fin_cases k <;> rfl

/-- A product with a vertex of the coherent isomorphism is an equivalence. -/
theorem isEquivalence_isoVertex [Quasicategory M] (x : coherentIso.{u} _⦋0⦌) :
    IsEquivalence (lift (SSet.const x) (𝟙 M)) := by
  have := quasicategory_tensorObj coherentIso.{u} M
  have h : IsEquivalence (snd coherentIso.{u} M) := by
    obtain ⟨h₁, h₂, g, hg, hg'⟩ := isEquivalence_coherentIso_start (K := M)
    have e := hg'.comp_right (snd coherentIso.{u} M)
    rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp] at e
    exact IsEquivalence.of_areNaturallyEquivalent ⟨h₂, h₁, _, hg'.symm, hg.symm⟩ e
  exact h.of_comp_right (by rw [lift_snd]; exact isEquivalence_of_isIso _)

variable {H : SSet.uliftFunctor.{u + 1, u}.obj M ⊗ Δ[1] ⟶ CatInfty.{u}}

/-- An invertible transformation of diagrams extends to the coherent isomorphism. -/
theorem exists_isoDiagram (hH : IsInvertibleTransformation H) :
    ∃ ω : SSet.uliftFunctor.{u + 1, u}.obj (coherentIso.{u} ⊗ M) ⟶ CatInfty.{u},
      ∀ {X : SSet.{u}} (f : X ⟶ M), SSet.uliftFunctor.{u + 1, u}.map (isoCylinder f) ≫ ω =
        (LeftStraighten.Family.uliftTensorIso X ⦋1⦌).inv ≫
          SSet.uliftFunctor.{u + 1, u}.map f ▷ Δ[1] ≫ H := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  let L := SSet.uliftFunctor.{u + 1, u}.obj M
  obtain ⟨G, -, hG⟩ := exists_extension_coherentIso (⊥ : L.Subcomplex)
    { app := fun d => ↾fun x => x.2.2.elim
      naturality := fun d d' g => by ext x; exact x.2.2.elim } ((β_ Δ[1] L).hom ≫ H)
    (by ext d x; exact x.2.2.elim) fun k => by
      refine (congrArg CatInfty.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mp
        ((isInvertibleEdge_iff_edge _).1 (hH k))
      rw [lift_braiding_hom_assoc]
  refine ⟨coherentIsoTensorUlift M ≫ G, fun f => ?_⟩
  have e : (β_ L Δ[1]).hom ≫ forwardEdge ▷ L ≫ G = H := by
    rw [hG, SymmetricCategory.symmetry_assoc]
  rw [← Category.assoc, map_isoCylinder, Category.assoc, ← e]
  rfl

variable [Quasicategory N] [Quasicategory M] {i : N ⟶ M} [Mono i]
  {φ : SSet.uliftFunctor.{u + 1, u}.obj N ⟶ CatInfty.{u}}
  {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj M ⟶ CatInfty.{u}}

/-- **Naturally equivalent diagrams have equivalent fibrations.**  If the natural equivalence is
constant on a part `N` of the shape, then the equivalence is the identity over `N`. -/
theorem exists_isEquivalenceOver_of_constant (h₀ : ι₀ ≫ H = χ) (h₁ : ι₁ ≫ H = χ')
    (hH : IsInvertibleTransformation H)
    (hφ : SSet.uliftFunctor.{u + 1, u}.map i ▷ Δ[1] ≫ H = fst _ _ ≫ φ)
    (hχ : φ = SSet.uliftFunctor.{u + 1, u}.map i ≫ χ)
    (hχ' : φ = SSet.uliftFunctor.{u + 1, u}.map i ≫ χ') :
    ∃ g : catElements χ ⟶ catElements χ',
      IsEquivalenceOver (catElements.proj χ) (catElements.proj χ') g ∧
        partOf hχ ≫ g = partOf hχ' := by
  have := quasicategory_tensorObj coherentIso.{u} M
  obtain ⟨ω, hω⟩ := exists_isoDiagram hH
  have hp : χ = SSet.uliftFunctor.{u + 1, u}.map (lift (SSet.const coherentIso.x₀) (𝟙 M)) ≫ ω := by
    rw [← Category.id_comp (lift _ _), ← ι₀_isoCylinder, Functor.map_comp, Category.assoc, hω,
      ← h₀]
    rfl
  have hp' : χ' = SSet.uliftFunctor.{u + 1, u}.map (lift (SSet.const coherentIso.x₁) (𝟙 M)) ≫
      ω := by
    rw [← Category.id_comp (lift _ _), ← ι₁_isoCylinder, Functor.map_comp, Category.assoc, hω,
      ← h₁]
    rfl
  have hr : SSet.uliftFunctor.{u + 1, u}.map (fst N Δ[1]) ≫ φ =
      SSet.uliftFunctor.{u + 1, u}.map (isoCylinder i) ≫ ω := by
    rw [hω, hφ]
    rfl
  have hP := isCoCartesianFibration_catElementsProj ω
  have := hP.1
  have ht {ψ : SSet.uliftFunctor.{u + 1, u}.obj M ⟶ CatInfty.{u}} {x}
      (h : ψ = SSet.uliftFunctor.{u + 1, u}.map (lift (SSet.const x) (𝟙 M)) ≫ ω) :
      IsEquivalence (partOf h) := by
    obtain ⟨-, -, g, -, hg⟩ := isEquivalence_isoVertex (M := M) x
    exact (hP.exists_isEquivalence_lift_of_isPullback (isPullback_partOf h)
      (isEquivalence_isoVertex x) hg.symm).1
  -- the constant families of elements over `N` begin at the first diagram and end at the second
  have c₀ : ι₀ ≫ constantFamily φ ≫ partOf hr = partOf hχ ≫ partOf hp :=
    (comp_constantFamily hr (ι₀_fst _) (ι₀_fst _) (SSet.ι₀_comp _)
      (hχ.trans (by rw [hp, ι₀_isoCylinder, Functor.map_comp, Category.assoc]))).trans
        ((partOf_congr (ι₀_isoCylinder i) _ _).trans (partOf_comp hp hχ).symm)
  have c₁ : ι₁ ≫ constantFamily φ ≫ partOf hr = partOf hχ' ≫ partOf hp' :=
    (comp_constantFamily hr (ι₁_fst _) (ι₁_fst _) (SSet.ι₁_comp _)
      (hχ'.trans (by rw [hp', ι₁_isoCylinder, Functor.map_comp, Category.assoc]))).trans
        ((partOf_congr (ι₁_isoCylinder i) _ _).trans (partOf_comp hp' hχ').symm)
  -- they extend to a family of coCartesian edges on all elements of the first diagram
  have : Mono (partOf hχ) := (isPullback_partOf hχ).mono_fst_of_mono
  let j := Subcomplex.toRange (partOf hχ)
  have hj : inv j ≫ partOf hχ = Subcomplex.ι _ :=
    (IsIso.inv_comp_eq j).2 (Subcomplex.toRange_ι _).symm
  have h₂ : partOf hp ≫ catElements.proj ω = ι₀ ≫ isoCylinder (catElements.proj χ) := by
    rw [ι₀_isoCylinder, (isPullback_partOf hp).w]
  obtain ⟨V, hVA, hV₀, hV, hVc⟩ := exists_coCartesian_homotopy_extension (p := catElements.proj ω)
    (Subcomplex.range (partOf hχ)) (inv j ▷ Δ[1] ≫ constantFamily φ ≫ partOf hr) (partOf hp)
    (isoCylinder (catElements.proj χ))
    (by rw [reassoc_of% SSet.ι₀_comp (inv j), c₀, reassoc_of% hj])
    (by
      rw [Category.assoc, Category.assoc, (isPullback_partOf hr).w,
        ← Category.assoc (constantFamily φ), constantFamily_proj, whiskerRight_isoCylinder,
        whiskerRight_isoCylinder, whiskerRight_isoCylinder, ← (isPullback_partOf hχ).w,
        reassoc_of% hj])
    h₂ (fun k => by
      have h := isCoCartesianEdge_constantFamily hr ((inv j).app _ k)
      rwa [← SSet.const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc]
        at h) fun b _ => hP.2 _ _ ((δ_one_component _ b).trans
          (congrArg (fun φ : catElements χ ⟶ _ => φ.app _ b) h₂.symm))
  have hVj : partOf hχ ▷ Δ[1] ≫ V = constantFamily φ ≫ partOf hr := by
    rw [← Subcomplex.toRange_ι (partOf hχ), MonoidalCategory.comp_whiskerRight, Category.assoc, hVA,
      ← MonoidalCategory.comp_whiskerRight_assoc, IsIso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have sq := isPullback_partOf hp'
  have hV₁ : (ι₁ ≫ V) ≫ catElements.proj ω =
      catElements.proj χ ≫ lift (SSet.const coherentIso.x₁) (𝟙 M) := by
    rw [Category.assoc, hV, ι₁_isoCylinder]
  refine ⟨sq.lift _ _ hV₁, ?_, sq.hom_ext ?_ ?_⟩
  · have := (ht hp).2.1
    refine ((ht hp').of_comp_right ?_).isEquivalenceOver (isCoCartesianFibration_catElementsProj _)
      (isCoCartesianFibration_catElementsProj _) (sq.lift_snd _ _ _)
    rw [sq.lift_fst]
    refine (ht hp).of_areNaturallyEquivalent
      ⟨V, hV₀, rfl, fun k => (isInvertibleEdge_iff_edge _).2 ?_⟩
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hP.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ V))) (hVc k) ?_
    have hk : (catElements.proj ω).app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ V)) =
        (forwardEdge.app _ (SSet.yonedaEquiv (𝟙 Δ[1])), M.σ 0 ((catElements.proj χ).app _ k)) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hV, component_eq_app_σ]
      exact Prod.ext rfl (σ_naturality_apply (catElements.proj χ) 0 k)
    exact (congrArg _ hk).mpr
      (isInvertibleEdge_mk (isInvertibleEdge_coherentIso _) (isInvertibleEdge_σ _))
  · rw [Category.assoc, sq.lift_fst, ← c₁, ← reassoc_of% SSet.ι₁_comp (partOf hχ), hVj]
  · rw [Category.assoc, sq.lift_snd, (isPullback_partOf hχ).w, (isPullback_partOf hχ').w]

omit [Mono i] [Quasicategory M] in
/-- **Naturally equivalent diagrams have the same map between the ends**, if the natural equivalence
is constant over the first end. -/
theorem isMapOfEnds_of_homotopy {q : X ⟶ N}
    {χ χ' : SSet.uliftFunctor.{u + 1, u}.obj (N ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {H : SSet.uliftFunctor.{u + 1, u}.obj (N ⊗ Δ[1]) ⊗ Δ[1] ⟶ CatInfty.{u}}
    (h₀ : ι₀ ≫ H = χ) (h₁ : ι₁ ≫ H = χ') (hH : IsInvertibleTransformation H)
    (hφ : SSet.uliftFunctor.{u + 1, u}.map ι₀ ▷ Δ[1] ≫ H = fst _ _ ≫ φ)
    (hχ : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ)
    (hχ' : φ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ') {f : catElements φ ⟶ X}
    (h : IsMapOfEnds (catElements.proj χ') (firstPart hχ') q f) :
    IsMapOfEnds (catElements.proj χ) (firstPart hχ) q f := by
  have := quasicategory_cylinder N
  have : IsSplitMono (ι₀ : N ⟶ N ⊗ Δ[1]) := ⟨⟨fst _ _, ι₀_fst _⟩⟩
  obtain ⟨g, hg, hg'⟩ := exists_isEquivalenceOver_of_constant h₀ h₁ hH hφ hχ hχ'
  change IsMapOfEnds _ (partOf hχ') q f at h
  rw [← hg'] at h
  exact isMapOfEnds_of_isEquivalenceOver (isCoCartesianFibration_catElementsProj χ)
    (isCoCartesianFibration_catElementsProj χ') (isPullback_partOf hχ)
      (hg'.symm ▸ isPullback_partOf hχ') hg h

end Homotopic

end Supplements.AlgebrasUnder
