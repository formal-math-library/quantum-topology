import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSupport

/-!
# Integration over a cell with a section

Along a map `f` with `f_*` left adjoint to `f^!`, let `G` be the part of `Q'` supported on a closed
`Z` and `F` that of `f^! Q'` supported on a closed `S` over it, with the trace `f_* F ⟶ G`. If near
an open piece `C` of `Z` the map takes `S` isomorphically onto `C`, the trace is invertible there.
If moreover the part on the boundary of `S` receives nothing from `Q` in degree one, every map
`Q ⟶ G` agrees near `C` with one through the trace.

## Main results

* `SatakeTheory.isIso_pull_trace`
* `SatakeTheory.exists_pull_map_eq`
* `SatakeTheory.exists_comp_trace_pull_eq`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X Y : SmoothVariety k}

/-- Morphisms into a direct image from an open are morphisms on the open. -/
theorem bijective_pull_map_of_iso_push (j : X ⟶ Y) [IsOpenImmersion (toSchemeHom j)] {A : H X}
    {M : H Y} (e : M ≅ (O.push j).obj A) (K : H Y) :
    Function.Bijective fun g : K ⟶ M => (O.pull j).map g := by
  have := O.isIso_openAdj_counit j
  have h : (fun g : K ⟶ M => (O.pull j).map g) = fun g =>
      ((O.openAdj j).homEquiv K A).symm (g ≫ e.hom) ≫ inv ((O.openAdj j).counit.app A) ≫
        (O.pull j).map e.inv := by
    funext g
    rw [Adjunction.homEquiv_counit]
    simp [← Functor.map_comp]
  rw [h]
  have := (((asIso ((O.openAdj j).counit.app A)).symm ≪≫ (O.pull j).mapIso e.symm).homToEquiv
    (Z := (O.pull j).obj K)).bijective.comp
    ((e.homToEquiv (Z := K)).trans ((O.openAdj j).homEquiv K A).symm).bijective
  convert this using 1
  funext g
  simp [Iso.homToEquiv]

variable (f : X ⟶ Y) (U Ω : Y.obj.left.Opens) (V : X.obj.left.Opens)

/-- **The trace is invertible over a piece onto which the support maps isomorphically.** -/
theorem isIso_pull_trace [IsAlgClosed k] (e : O.bang f ≅ O.push f) {C : SmoothVariety k}
    (s : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ Ω)) [IsClosedImmersion (toSchemeHom s)]
    (i : C ⟶ restrictOpen Y Ω) [IsClosedImmersion (toSchemeHom i)]
    (hsi : s ≫ restrictHom f Ω _ le_rfl = i)
    (hs : ∀ p, p ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ Ω)) ⁻¹ᵁ V ↔
      p ∉ Set.range (toSchemeHom s))
    (hi : ∀ p, p ∈ toSchemeHom (openInclusion Y Ω) ⁻¹ᵁ U ↔ p ∉ Set.range (toSchemeHom i))
    (hle : toSchemeHom f ⁻¹ᵁ U ≤ V) {Q' G : H Y} {F : H X} {ε : G ⟶ Q'}
    {δ : F ⟶ (O.pull f).obj Q'} (hG : O.vanishesOn Y U G)
    (hε : ∀ K, O.vanishesOn Y U K → Function.Bijective fun a : K ⟶ G => a ≫ ε)
    (hF : O.vanishesOn X V F)
    (hδ : ∀ K, O.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ)
    {t : (O.push f).obj F ⟶ G}
    (ht : t ≫ ε = (((O.bangAdj f).ofNatIsoLeft e).homEquiv F Q').symm δ) :
    IsIso ((O.pull (openInclusion Y Ω)).map t) := by
  let adj := (O.bangAdj f).ofNatIsoLeft e
  let W := toSchemeHom f ⁻¹ᵁ Ω
  let jY := openInclusion Y Ω
  let jX := openInclusion X W
  let f' := restrictHom f Ω W le_rfl
  have := (O.pushFullyFaithful_of_isClosedImmersion i)
  have hY : ∀ {M : H X}, O.vanishesOn X V M →
      O.vanishesOn (restrictOpen Y Ω) (toSchemeHom jY ⁻¹ᵁ U)
        ((O.pull jY).obj ((O.push f).obj M)) :=
    fun hM => O.vanishesOn_pull jY (O.vanishesOn_push f (O.vanishesOn_mono hle hM))
  -- test objects: extensions by zero of objects on the piece
  have key : ∀ G₀ : H (restrictOpen Y Ω), O.vanishesOn _ (toSchemeHom jY ⁻¹ᵁ U) G₀ →
      Function.Bijective fun a : G₀ ⟶ (O.pull jY).obj ((O.push f).obj F) =>
        a ≫ (O.pull jY).map t := by
    intro G₀ hG₀
    obtain ⟨N, ⟨eN⟩⟩ := exists_iso_push_of_vanishesOn O i hi hG₀
    let N' := (O.push s).obj N
    let K := (O.bang jX).obj N'
    have hN' : O.vanishesOn _ (toSchemeHom jX ⁻¹ᵁ V) N' :=
      O.vanishesOn_push s <| O.vanishesOn_mono (X := C) (U := ⊥)
        (U' := toSchemeHom s ⁻¹ᵁ (toSchemeHom jX ⁻¹ᵁ V))
        (fun p hp => ((hs (toSchemeHom s p)).1 hp ⟨p, rfl⟩).elim) (O.vanishesOn_bot _)
    have hK : O.vanishesOn X V K := O.vanishesOn_bang jX hN'
    have hfK : O.vanishesOn Y U ((O.push f).obj K) :=
      O.vanishesOn_push f (O.vanishesOn_mono hle hK)
    let eK : (O.push f).obj K ≅ (O.bang jY).obj G₀ :=
      e.symm.app K ≪≫ (O.bangComp jX f).some.app N' ≪≫
        (O.nonempty_bangComp_eq f' jY (restrictHom_comp f Ω W le_rfl)).some.symm.app N' ≪≫
        (O.bang jY).mapIso ((O.bang f').mapIso
            ((O.bangIsoPush_of_isClosedImmersion s).some.symm.app N) ≪≫
          (O.nonempty_bangComp_eq s f' hsi).some.app N ≪≫
          (O.bangIsoPush_of_isClosedImmersion i).some.app N ≪≫ eN.symm)
    -- direct image is bijective on morphisms from the test object
    have hpush : Function.Bijective fun a : K ⟶ F => (O.push f).map a := by
      obtain ⟨c⟩ := O.nonempty_push_pull f Ω
      have h₁ := bijective_pull_map_of_iso_bang O jX (Iso.refl K) F
      obtain ⟨P, ⟨eP⟩⟩ := exists_iso_push_of_vanishesOn O s hs (O.vanishesOn_pull jX hK)
      obtain ⟨R, ⟨eR⟩⟩ := exists_iso_push_of_vanishesOn O s hs (O.vanishesOn_pull jX hF)
      have h₂ := bijective_map_of_comp_iso (O.nonempty_pushComp_eq s f' hsi).some
        (O.pushFullyFaithful_of_isClosedImmersion i) (O.pushFullyFaithful_of_isClosedImmersion s)
        eP eR
      have h₃ := bijective_pull_map_of_iso_bang O jY eK ((O.push f).obj F)
      refine (Function.Bijective.of_comp_iff' h₃ _).1 ?_
      let cK : (O.pull jY).obj ((O.push f).obj K) ≅ (O.push f').obj ((O.pull jX).obj K) := c.app K
      let cF : (O.pull jY).obj ((O.push f).obj F) ≅ (O.push f').obj ((O.pull jX).obj F) := c.app F
      have hc : ((fun g : (O.push f).obj K ⟶ (O.push f).obj F => (O.pull jY).map g) ∘
          fun a : K ⟶ F => (O.push f).map a) =
          fun a : K ⟶ F => cK.hom ≫ (O.push f').map ((O.pull jX).map a) ≫ cF.inv := by
        funext a
        exact (NatIso.naturality_2 c a).symm
      rw [hc]
      exact (cK.symm.homCongr cF.symm).bijective.comp (h₂.comp h₁)
    -- so the trace is bijective on morphisms from its direct image
    have htr : Function.Bijective fun a : (O.push f).obj K ⟶ (O.push f).obj F => a ≫ t := by
      refine (Function.Bijective.of_comp_iff _ hpush).1 ?_
      refine (Function.Bijective.of_comp_iff' (hε _ hfK) _).1 ?_
      have := ((adj.homEquiv K Q').symm.bijective.comp (hδ K hK))
      convert this using 1
      funext a
      exact (Category.assoc _ _ _).trans ((congrArg ((O.push f).map a ≫ ·) ht).trans
        (adj.homEquiv_naturality_left_symm a δ).symm)
    have hpull : Function.Bijective fun a : (O.pull jY).obj ((O.push f).obj K) ⟶
        (O.pull jY).obj ((O.push f).obj F) => a ≫ (O.pull jY).map t := by
      refine (Function.Bijective.of_comp_iff _
        (bijective_pull_map_of_iso_bang O jY eK ((O.push f).obj F))).1 ?_
      have := (bijective_pull_map_of_iso_bang O jY eK G).comp htr
      convert this using 1
      funext a
      exact ((O.pull jY).map_comp a t).symm
    have := O.isIso_openAdj_counit jY
    let e' : O.bang jY ⋙ O.pull jY ≅ 𝟭 _ :=
      (((O.bangAdj jY).comp (O.openAdj jY)).ofNatIsoRight
        (asIso (O.openAdj jY).counit)).leftAdjointUniq Adjunction.id
    let eG : (O.pull jY).obj ((O.push f).obj K) ≅ G₀ := (O.pull jY).mapIso eK ≪≫ e'.app G₀
    have hc : ∀ Z, Function.Bijective fun a : G₀ ⟶ Z => eG.hom ≫ a := fun Z =>
      (eG.symm.homFromEquiv (Z := Z)).bijective
    refine (Function.Bijective.of_comp_iff' (hc _) _).1 ?_
    convert hpull.comp (hc _) using 1
    funext a
    exact (Category.assoc _ _ _).symm
  obtain ⟨r, hr⟩ := (key _ (O.vanishesOn_pull jY hG)).2 (𝟙 _)
  refine ⟨r, (key _ (hY hF)).1 ?_, hr⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Maps on an open of the target lift to a direct image when the part over the rest receives
nothing in degree one.** -/
theorem exists_pull_map_eq {Q : H Y} {Q₀ F : H X} {δ : F ⟶ Q₀} (hF : O.vanishesOn X V F)
    (hδ : ∀ K, O.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ)
    (hT : ∀ (T : H X) (θ : T ⟶ Q₀), O.vanishesOn X V T →
      O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) T →
      (∀ K, O.vanishesOn X V K → O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) K →
        Function.Bijective fun a : K ⟶ T => a ≫ θ) →
      Subsingleton (Q ⟶ ((O.push f).obj T)⟦(1 : ℤ)⟧))
    (g : (O.pull (openInclusion Y Ω)).obj Q ⟶
      (O.pull (openInclusion Y Ω)).obj ((O.push f).obj F)) :
    ∃ φ : Q ⟶ (O.push f).obj F, (O.pull (openInclusion Y Ω)).map φ = g := by
  let W := toSchemeHom f ⁻¹ᵁ Ω
  let jY := openInclusion Y Ω
  let jX := openInclusion X W
  obtain ⟨T, θ, hTW, hθ, h, hD⟩ := exists_supportedPart O W F
  have hTV : O.vanishesOn X V T := by
    have h₃ : O.vanishesOn X V ((O.push jX).obj ((O.pull jX).obj F)) :=
      O.vanishesOn_push jX (O.vanishesOn_pull jX hF)
    refine Triangle.isZero₁_of_isIso₂ _ ((O.pull (openInclusion X V)).map_distinguished _ hD) ?_
    exact ⟨0, hF.eq_of_src _ _, h₃.eq_of_src _ _⟩
  have := hT T (θ ≫ δ) hTV hTW fun K hKV hKW => by
    simpa [Function.comp_def] using (hδ K hKV).comp (hθ K hKW)
  let a := (O.push f).map ((O.openAdj jX).unit.app F)
  have hD' := (O.push f).map_distinguished _ hD
  have ha : IsIso ((O.pull jY).map a) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((O.pull jY).map_distinguished _ hD')).1
      (O.vanishesOn_push f hTW)
  let eA : (O.push f).obj ((O.push jX).obj ((O.pull jX).obj F)) ≅
      (O.push jY).obj ((O.push (restrictHom f Ω W le_rfl)).obj ((O.pull jX).obj F)) :=
    (O.pushComp jX f).some.app _ ≪≫
      (O.nonempty_pushComp_eq (restrictHom f Ω W le_rfl) jY
        (restrictHom_comp f Ω W le_rfl)).some.symm.app _
  obtain ⟨b, hb⟩ := (bijective_pull_map_of_iso_push O jY eA Q).2 (g ≫ (O.pull jY).map a)
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ hD') b
    (this.elim _ _)
  refine ⟨φ, (cancel_mono ((O.pull jY).map a)).1 ?_⟩
  exact ((O.pull jY).map_comp φ a).symm.trans ((congrArg (O.pull jY).map hφ.symm).trans hb)

/-- **Over a cell with a section every map comes through the trace.** -/
theorem exists_comp_trace_pull_eq [IsAlgClosed k] (e : O.bang f ≅ O.push f) {C : SmoothVariety k}
    (s : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ Ω)) [IsClosedImmersion (toSchemeHom s)]
    (i : C ⟶ restrictOpen Y Ω) [IsClosedImmersion (toSchemeHom i)]
    (hsi : s ≫ restrictHom f Ω _ le_rfl = i)
    (hs : ∀ p, p ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ Ω)) ⁻¹ᵁ V ↔
      p ∉ Set.range (toSchemeHom s))
    (hi : ∀ p, p ∈ toSchemeHom (openInclusion Y Ω) ⁻¹ᵁ U ↔ p ∉ Set.range (toSchemeHom i))
    (hle : toSchemeHom f ⁻¹ᵁ U ≤ V) {Q Q' G : H Y} {F : H X} {ε : G ⟶ Q'}
    {δ : F ⟶ (O.pull f).obj Q'} (hG : O.vanishesOn Y U G)
    (hε : ∀ K, O.vanishesOn Y U K → Function.Bijective fun a : K ⟶ G => a ≫ ε)
    (hF : O.vanishesOn X V F)
    (hδ : ∀ K, O.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ)
    {t : (O.push f).obj F ⟶ G}
    (ht : t ≫ ε = (((O.bangAdj f).ofNatIsoLeft e).homEquiv F Q').symm δ)
    (hT : ∀ (T : H X) (θ : T ⟶ (O.pull f).obj Q'), O.vanishesOn X V T →
      O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) T →
      (∀ K, O.vanishesOn X V K → O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) K →
        Function.Bijective fun a : K ⟶ T => a ≫ θ) →
      Subsingleton (Q ⟶ ((O.push f).obj T)⟦(1 : ℤ)⟧))
    (d : Q ⟶ G) :
    ∃ φ : Q ⟶ (O.push f).obj F,
      (O.pull (openInclusion Y Ω)).map (φ ≫ t) = (O.pull (openInclusion Y Ω)).map d := by
  have := isIso_pull_trace O f U Ω V e s i hsi hs hi hle hG hε hF hδ ht
  obtain ⟨φ, hφ⟩ := exists_pull_map_eq O f Ω V hF hδ hT
    ((O.pull (openInclusion Y Ω)).map d ≫ inv ((O.pull (openInclusion Y Ω)).map t))
  exact ⟨φ, by rw [Functor.map_comp, hφ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end SatakeTheory

end
