import Canon.Lemmas.MicrolocalSheaf.Derived.ProperSupport

/-!
# Germs along the fibres of a square

For a commutative square `q' ≫ g = g' ≫ q`, a complex `J` on the source of `q` supported on a set
`S` on which `q` is closed, and `u : J ⟶ g'_* J'` whose adjunct is a quasi-isomorphism, the adjunct
of `q_* J ⟶ g_* q'_* J'` is a quasi-isomorphism as soon as `g'` maps the compact trace of each
fibre of `q'` bijectively onto that of the fibre of `q`.

## Main results

* `TopCat.Sheaf.Microlocal.quasiIso_adjunct_square`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.CohomologicalSystem

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']

/-- A class that vanishes on a neighbourhood of the trace of `S` restricts to zero. -/
theorem VanishesOff.res_eq_zero {B : CohomologicalSystem.{u} X} {S : Set X} (hB : B.VanishesOff S)
    (hS : IsClosed S) {i : ℤ} {U V T : Opens X} (hVU : V ≤ U) (hTU : T ≤ U)
    (hT : (T : Set X) ∩ S ⊆ V) {a : B.H i U} (ha : B.res i hVU a = 0) : B.res i hTU a = 0 := by
  refine hB.eq_zero hS (inf_le_right : V ⊓ T ≤ T) (fun z hz ↦ ⟨hT hz, hz.1⟩) ?_
  rw [B.res_res, ← B.res_res i (inf_le_left : V ⊓ T ≤ V) hVU, ha, map_zero]

/-- Classes with a common restriction have images agreeing where both restrictions are defined. -/
theorem Comparison.res_app_eq {A : CohomologicalSystem.{u} X} {B : CohomologicalSystem.{u} X'}
    {g : C(X', X)} (φ : Comparison A B g) {i : ℤ} {U₁ U₂ U : Opens X} {W W' O : Opens X'}
    {a₁ : A.H i U₁} {a₂ : A.H i U₂} {b : B.H i W} (h₁ : U ≤ U₁) (h₂ : U ≤ U₂)
    (ha : A.res i h₁ a₁ = A.res i h₂ a₂) (k₁ : W' ≤ Opens.comap g U₂) (k₂ : W' ≤ W)
    (hb : B.res i k₁ (φ.app i U₂ a₂) = B.res i k₂ b) (hOW : O ≤ W') (hOU : O ≤ Opens.comap g U)
    (l₁ : O ≤ Opens.comap g U₁) (l₂ : O ≤ W) :
    B.res i l₁ (φ.app i U₁ a₁) = B.res i l₂ b := by
  have e₁ := congrArg (fun t ↦ B.res i hOU (φ.app i U t)) ha
  simp only [φ.app_res, B.res_res] at e₁
  have e₂ := congrArg (B.res i hOW) hb
  simp only [B.res_res] at e₂
  exact e₁.trans e₂

/-- Lifts near the trace of `S` on a fibre extend to preimages of neighbourhoods. -/
theorem Comparison.exists_preimage_lift {A : CohomologicalSystem.{u} X}
    {B : CohomologicalSystem.{u} X'} {g' : C(X', X)} (φ : Comparison A B g') {Y Y' : Type u}
    [TopologicalSpace Y] [TopologicalSpace Y'] {q : C(X, Y)} {q' : C(X', Y')} {g : C(Y', Y)}
    (w : g.comp q' = q.comp g') {S : Set X} (hS : IsClosed S)
    (hq : IsClosedMap (S.domRestrict q)) (hq' : IsClosedMap ((g' ⁻¹' S).domRestrict q'))
    (hA : A.VanishesOff S) (hB : B.VanishesOff (g' ⁻¹' S)) {i : ℤ} {y' : Y'}
    (hboot : φ.GermSurjective (q' ⁻¹' {y'} ∩ g' ⁻¹' S) i (q ⁻¹' {g y'} ∩ S))
    {W : Opens Y'} (hW : y' ∈ W) (b : B.H i (Opens.comap q' W)) :
    ∃ (V : Opens Y) (Y₀ : Opens Y') (a : A.H i (Opens.comap q V)), y' ∈ Y₀ ∧ g y' ∈ V ∧
      ∃ (hW₀ : Y₀ ≤ W) (_ : Y₀ ≤ Opens.comap g V)
        (h : Opens.comap q' Y₀ ≤ Opens.comap g' (Opens.comap q V)),
        B.res i h (φ.app i _ a) = B.res i (OrderHomClass.mono (Opens.comap q') hW₀) b := by
  have hy : ∀ z' ∈ q' ⁻¹' {y'}, q (g' z') = g y' := fun z' hz' ↦
    (ContinuousMap.congr_fun w z').symm.trans (congrArg g hz')
  obtain ⟨V₁, hLV₁, a, W', h₁, h₂, h₃, ha⟩ := hboot (Opens.comap q' W)
    (fun z' hz' ↦ show q' z' ∈ W by rw [hz'.1.1]; exact hW) b
  obtain ⟨V, hyV, hV⟩ := exists_opens_preimage_inter_subset hq V₁.isOpen (y := g y') hLV₁
  obtain ⟨a₂, ha₂⟩ := hA.exists_res_eq hS (T := Opens.comap q V)
    (W := Opens.comap q V ⊓ V₁) inf_le_left (fun z hz ↦ ⟨hz.1, hV hz⟩) (A.res i inf_le_right a)
  obtain ⟨V', hyV', hV'⟩ := exists_opens_preimage_inter_subset hq'
    (W' ⊓ Opens.comap g' (Opens.comap q V ⊓ V₁)).isOpen (y := y')
    (fun z' hz' ↦ ⟨h₃ ⟨hz', show g' z' ∈ q ⁻¹' {g y'} ∩ S from ⟨hy z' hz'.1, hz'.2⟩⟩,
      show q (g' z') ∈ V by rw [hy z' hz'.1]; exact hyV, hLV₁ ⟨hy z' hz'.1, hz'.2⟩⟩)
  have hY₁ : Opens.comap q' (V' ⊓ W ⊓ Opens.comap g V) ≤ Opens.comap g' (Opens.comap q V) :=
    fun z hz ↦ show q (g' z) ∈ V from (ContinuousMap.congr_fun w z) ▸ hz.2
  refine ⟨V, V' ⊓ W ⊓ Opens.comap g V, a₂, ⟨⟨hyV', hW⟩, hyV⟩, hyV,
    inf_le_left.trans inf_le_right, inf_le_right, hY₁, ?_⟩
  exact hB.res_eq_res (hS.preimage g'.continuous) hY₁ _
    (inf_le_right.trans (OrderHomClass.mono (Opens.comap g') inf_le_left))
    (inf_le_left.trans h₁) (fun z' hz' ↦ hV' ⟨hz'.1.1.1, hz'.2⟩)
    (φ.res_app_eq _ _ ha₂ _ _ ha inf_le_left inf_le_right _ _)

end TopCat.CohomologicalSystem

namespace TopCat.Sheaf.Microlocal

open CohomologicalSystem SheafComplex

variable (R : Type u) [Ring R] {Z Y Z' Y' : TopCat.{u}}
  {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z} (w : q' ≫ g = g' ≫ q)

/-- The direct images of sheaves along the two sides of a square. -/
def pushforwardSquareIso :
    pushforward (ModuleCat.{u} R) g' ⋙ pushforward (ModuleCat.{u} R) q ≅
      pushforward (ModuleCat.{u} R) q' ⋙ pushforward (ModuleCat.{u} R) g :=
  (Iso.refl _ : pushforward (ModuleCat.{u} R) g' ⋙ pushforward (ModuleCat.{u} R) q ≅
      pushforward (ModuleCat.{u} R) (g' ≫ q)) ≪≫
    eqToIso (congrArg (pushforward (ModuleCat.{u} R)) w.symm)

variable {R}

omit w in
theorem comap_comap_le (w : q' ≫ g = g' ≫ q) (V : Opens Y) :
    Opens.comap q'.hom (Opens.comap g.hom V) ≤ Opens.comap g'.hom (Opens.comap q.hom V) :=
  fun z hz ↦ show (g' ≫ q) z ∈ V by rw [← w]; exact hz

variable {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
  {J' : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z') ℤ}
  (v : J ⟶ ((pushforward (ModuleCat.{u} R) g').mapHomologicalComplex _).obj J')

/-- The map `q_* J ⟶ g_* q'_* J'` given by the square and a map `J ⟶ g'_* J'`. -/
def squareMap :
    ((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex (ComplexShape.up ℤ)).obj J ⟶
      ((pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj
        (((pushforward (ModuleCat.{u} R) q').mapHomologicalComplex _).obj J') :=
  ((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).map v ≫
    (NatTrans.mapHomologicalComplex (pushforwardSquareIso R w).hom _).app J'

theorem pushforwardSquareIso_hom_app_app (F : TopCat.Sheaf (ModuleCat.{u} R) Z') (V : Opens Y)
    (s : F.presheaf.obj (op ((Opens.map g').obj ((Opens.map q).obj V)))) :
    ((pushforwardSquareIso R w).hom.app F).hom.app (op V) s =
      F.presheaf.map (homOfLE (comap_comap_le w V)).op s := by
  have key : ∀ (h : Z' ⟶ Y) (e : g' ≫ q = h),
      ((eqToHom (congrArg (pushforward (ModuleCat.{u} R)) e)).app F).hom.app (op V) s =
        F.presheaf.map (eqToHom (show ((Opens.map h).obj V) = (Opens.map (g' ≫ q)).obj V by
          rw [e])).op s := by
    rintro h rfl
    simp
    exact (ConcreteCategory.congr_hom (F.presheaf.map_id _) s).symm
  simp only [pushforwardSquareIso, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  exact key _ w.symm

theorem sectionsMap_squareMap (i : ℤ) (V : Opens Y) (s : sec J i (Opens.comap q.hom V)) :
    sectionsMap (squareMap w v) i V s =
      SheafComplex.res J' (comap_comap_le w V) (sectionsMap v i (Opens.comap q.hom V) s) :=
  pushforwardSquareIso_hom_app_app w (J'.X i) V _

variable {S : Set Z}

/-- Injectivity on germs of `q_* J ⟶ g_* q'_* J'` from that of `J ⟶ g'_* J'` along the fibres. -/
theorem germInjective_squareMap
    (hflJ : ∀ i, (J.X i).IsFlasque) {n₀ : ℤ} (hbJ : ∀ i < n₀, IsZero (J.X i))
    (hflJ' : ∀ i, (J'.X i).IsFlasque) {m₀ : ℤ} (hbJ' : ∀ i < m₀, IsZero (J'.X i))
    (hS : IsClosed S) (hq : IsClosedMap (S.domRestrict q))
    (hoffJ : (sectionsSystem J hflJ hbJ).VanishesOff S) {i : ℤ} {y' : Y'}
    (hboot : (sectionsComparison v hflJ hbJ hflJ' hbJ').GermInjective
      (q' ⁻¹' {y'} ∩ g' ⁻¹' S) i (q ⁻¹' {g y'} ∩ S)) :
    (sectionsComparison (squareMap w v) (isFlasque_pushforward_X hflJ) (isZero_pushforward_X hbJ)
      (isFlasque_pushforward_X hflJ') (isZero_pushforward_X hbJ')).GermInjective {y'} i {g y'} := by
  intro V hV a W hW hyW ha
  obtain ⟨c, rfl⟩ := cohomologyClass_surjective _ a
  let c₀ : cocycles J i (Opens.comap q.hom V) := ⟨c.1, c.2⟩
  have hle : Opens.comap q'.hom W ≤ Opens.comap g'.hom (Opens.comap q.hom V) :=
    (OrderHomClass.mono (Opens.comap q'.hom) hW).trans (comap_comap_le w V)
  obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff _ _).1 ha
  have he' : diff J' (i - 1) i (Opens.comap q'.hom W) e =
      SheafComplex.res J' hle (sectionsMap v i _ c₀.1) := by
    refine he.trans ?_
    exact (congrArg (SheafComplex.res J' (OrderHomClass.mono (Opens.comap q'.hom) hW))
      (sectionsMap_squareMap w v i V c₀.1)).trans (SheafComplex.res_res _ _ _)
  obtain ⟨V₁, hV₁, hLV₁, hc₀⟩ := hboot (Opens.comap q.hom V)
    (fun z hz ↦ show q z ∈ V by rw [hz.1]; exact hV rfl) (cohomologyClass J c₀)
    (Opens.comap q'.hom W) hle
    (fun z' hz' ↦ show q' z' ∈ W by rw [hz'.1.1]; exact hyW ⟨rfl, rfl⟩)
    ((cohomologyClass_eq_zero_iff J' _).2 ⟨e, isRel_bot _, he'⟩)
  obtain ⟨V', hyV', hV'⟩ := exists_opens_preimage_inter_subset hq V₁.isOpen (y := g y') hLV₁
  let T : Opens Z := Opens.comap q.hom (V' ⊓ V)
  have h := hoffJ.res_eq_zero hS hV₁
    (OrderHomClass.mono (Opens.comap q.hom) inf_le_right : T ≤ Opens.comap q.hom V)
    (fun z hz ↦ hV' ⟨hz.1.1, hz.2⟩) hc₀
  obtain ⟨f, -, hf⟩ := (cohomologyClass_eq_zero_iff J _).1 h
  exact ⟨V' ⊓ V, inf_le_right, Set.singleton_subset_iff.2 ⟨hyV', hV rfl⟩,
    (cohomologyClass_eq_zero_iff _ _).2 ⟨f, isRel_bot _, hf⟩⟩

/-- Surjectivity on germs of `q_* J ⟶ g_* q'_* J'` from that of `J ⟶ g'_* J'` along the fibres. -/
theorem germSurjective_squareMap
    (hflJ : ∀ i, (J.X i).IsFlasque) {n₀ : ℤ} (hbJ : ∀ i < n₀, IsZero (J.X i))
    (hflJ' : ∀ i, (J'.X i).IsFlasque) {m₀ : ℤ} (hbJ' : ∀ i < m₀, IsZero (J'.X i))
    (hS : IsClosed S) (hq : IsClosedMap (S.domRestrict q))
    (hq' : IsClosedMap ((g' ⁻¹' S).domRestrict q'))
    (hoffJ : (sectionsSystem J hflJ hbJ).VanishesOff S)
    (hoffJ' : (sectionsSystem J' hflJ' hbJ').VanishesOff (g' ⁻¹' S)) {i : ℤ} {y' : Y'}
    (hboot : (sectionsComparison v hflJ hbJ hflJ' hbJ').GermSurjective
      (q' ⁻¹' {y'} ∩ g' ⁻¹' S) i (q ⁻¹' {g y'} ∩ S)) :
    (sectionsComparison (squareMap w v) (isFlasque_pushforward_X hflJ) (isZero_pushforward_X hbJ)
      (isFlasque_pushforward_X hflJ') (isZero_pushforward_X hbJ')).GermSurjective {y'} i {g y'} := by
  intro W hyW b
  obtain ⟨c, rfl⟩ := cohomologyClass_surjective _ b
  let c₀ : cocycles J' i (Opens.comap q'.hom W) := ⟨c.1, c.2⟩
  obtain ⟨V, Y₀, a, hyY₀, hyV, hW₀, hV₀, h₀, ha⟩ :=
    (sectionsComparison v hflJ hbJ hflJ' hbJ').exists_preimage_lift (g := g.hom) (q := q.hom)
      (q' := q'.hom) (congrArg (fun f : Z' ⟶ Y ↦ f.hom) w) hS hq hq' hoffJ hoffJ' hboot
      (hyW ⟨rfl, rfl⟩) (cohomologyClass J' c₀)
  obtain ⟨d, rfl⟩ := cohomologyClass_surjective J a
  let d₀ : cocycles (((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J) i V :=
    ⟨d.1, d.2⟩
  obtain ⟨f, -, hf⟩ := (cohomologyClass_eq_iff J' _ _).1 ha
  refine ⟨V, Set.singleton_subset_iff.2 hyV, cohomologyClass _ d₀, Y₀, hW₀, hV₀,
    fun p hp ↦ by rw [Set.mem_singleton_iff.1 hp.1]; exact hyY₀,
    (cohomologyClass_eq_iff _ _ _).2 ⟨f, isRel_bot _, hf.trans ?_⟩⟩
  exact congrArg (· - _) (((congrArg (SheafComplex.res J' (OrderHomClass.mono (Opens.comap q'.hom) hV₀))
    (sectionsMap_squareMap w v i V d.1)).trans (SheafComplex.res_res _ _ _)).symm)

/-- **Base change on complexes.** The adjunct of `q_* J ⟶ g_* q'_* J'` is a quasi-isomorphism. -/
theorem quasiIso_adjunct_square [T2Space Z] [T2Space Z'] (hflJ : ∀ i, (J.X i).IsFlasque) {n₀ : ℤ}
    (hbJ : ∀ i < n₀, IsZero (J.X i)) (hflJ' : ∀ i, (J'.X i).IsFlasque) {m₀ : ℤ}
    (hbJ' : ∀ i < m₀, IsZero (J'.X i))
    (hv : QuasiIso
      (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g').mapComplexes.homEquiv J J').symm v))
    (hS : IsClosed S) (hq : IsClosedMap (S.domRestrict q))
    (hq' : IsClosedMap ((g' ⁻¹' S).domRestrict q'))
    (hoff : ∀ z ∉ S, ∀ k,
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt k)
    (hK : ∀ y', IsCompact (q' ⁻¹' {y'} ∩ g' ⁻¹' S))
    (hinj : ∀ y', Set.InjOn g' (q' ⁻¹' {y'} ∩ g' ⁻¹' S))
    (hsurj : ∀ y', Set.SurjOn g' (q' ⁻¹' {y'} ∩ g' ⁻¹' S) (q ⁻¹' {g y'} ∩ S)) :
    QuasiIso (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv _ _).symm
      (squareMap w v)) := by
  have hpt := (quasiIso_adjunct_iff_germBijective (g := g') (u := v) hflJ hbJ hflJ' hbJ').1 hv
  have hoff' : ∀ z ∉ g' ⁻¹' S, ∀ k,
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J').ExactAt k := by
    intro z hz k
    have := (quasiIsoAt_stalkComparison_iff (g := g') (u := v) hflJ hbJ hflJ' hbJ' z k).2 (hpt k z)
    exact (exactAt_iff_of_quasiIsoAt (stalkComparison g' v z) k).1 (hoff _ hz k)
  have hoffJ := vanishesOff_sectionsSystem hflJ hbJ hoff
  have hoffJ' := vanishesOff_sectionsSystem hflJ' hbJ' hoff'
  rw [quasiIso_adjunct_iff_germBijective (g := g) (u := squareMap w v)
    (isFlasque_pushforward_X hflJ) (isZero_pushforward_X hbJ)
    (isFlasque_pushforward_X hflJ') (isZero_pushforward_X hbJ')]
  intro i y'
  have hy : ∀ z' ∈ q' ⁻¹' {y'}, q (g' z') = g y' := fun z' hz' ↦ by
    change (g' ≫ q) z' = _
    rw [← w]
    exact congrArg g hz'
  have himg : g' '' (q' ⁻¹' {y'} ∩ g' ⁻¹' S) = q ⁻¹' {g y'} ∩ S :=
    Set.Subset.antisymm (Set.image_subset_iff.2 fun z' hz' ↦ ⟨hy z' hz'.1, hz'.2⟩) (hsurj y')
  have hboot := Comparison.germBijective_image (φ := sectionsComparison v hflJ hbJ hflJ' hbJ') (hK y')
    (fun j z hz ↦ by
      obtain ⟨z', hz', rfl⟩ := hz
      refine ⟨fun V hV a W hW hLW ha ↦ (hpt j z').1 V hV a W hW
        (fun p hp ↦ hLW ⟨by rw [Set.mem_singleton_iff.1 hp.1]; exact hz', hp.2⟩) ha,
        fun W hLW b ↦ ?_⟩
      obtain ⟨V, hV, a, W', h₁, h₂, h₃, ha⟩ := (hpt j z').2 W
        (fun p hp ↦ hLW ⟨by rw [Set.mem_singleton_iff.1 hp.1]; exact hz', hp.2⟩) b
      refine ⟨V, hV, a, W', h₁, h₂, fun p hp ↦ ?_, ha⟩
      rw [hinj y' hp.1 hz' hp.2]
      exact h₃ ⟨rfl, rfl⟩) i
  rw [himg] at hboot
  exact ⟨germInjective_squareMap w v hflJ hbJ hflJ' hbJ' hS hq hoffJ hboot.1,
    germSurjective_squareMap w v hflJ hbJ hflJ' hbJ' hS hq hq' hoffJ hoffJ' hboot.2⟩

end TopCat.Sheaf.Microlocal
