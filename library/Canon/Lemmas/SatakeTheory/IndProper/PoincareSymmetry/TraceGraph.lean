import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Support

/-!
# The trace of a variety with a graph in a product

Let `π : P ⟶ X` and `m : P ⟶ Q` be smooth, with `Q` having a trace, and let a closed set `C` of
`P` map to `Q` by a closed immersion and be a section of `π` over a non-empty open `U`. If maps
from the constant object to the parts of it supported on `C` outside `U` vanish in the degree of
the obstruction, and maps out of objects supported on `C` are seen through `m`, then the point
classes of `X` in `U` are not zero, so `X` has a trace.

## Main results

* `SatakeTheory.TraceOperations.hasTrace_of_graph`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X P Q : SmoothVariety k}

/-- A non-zero map between direct images along a closed immersion that a further direct image
makes fully faithful stays non-zero there. -/
theorem push_map_ne_zero_of_supported {S T : SmoothVariety k} (γ : S ⟶ P)
    [hγ : IsClosedImmersion (toSchemeHom γ)] (ρ : P ⟶ T)
    [hρ : IsClosedImmersion (toSchemeHom (γ ≫ ρ))] {A B : H P}
    (hA : IsIso ((O.closedAdj γ hγ).counit.app A)) (hB : IsIso ((O.closedAdj γ hγ).counit.app B))
    {f : A ⟶ B} (hf : f ≠ 0) : (O.push ρ).map f ≠ 0 := by
  have := (O.pushFullyFaithful γ).full
  have : (O.push γ ⋙ O.push ρ).Faithful :=
    have := (O.pushFullyFaithful (γ ≫ ρ)).faithful
    Functor.Faithful.of_iso (O.pushComp γ ρ hγ).some.symm
  exact Functor.map_ne_zero_of_comp_faithful (O.push γ) (O.push ρ)
    (asIso ((O.closedAdj γ hγ).counit.app A)) (asIso ((O.closedAdj γ hγ).counit.app B)) hf

/-- A lift of a map through the unit of an open, when the obstruction vanishes. -/
theorem exists_lift_of_distTriang {C : H X} {T : Triangle (H X)} (hT : T ∈ distTriang (H X))
    (h : Subsingleton (C ⟶ T.obj₁⟦(1 : ℤ)⟧)) (g : C ⟶ T.obj₃) :
    ∃ σ : C ⟶ T.obj₂, σ ≫ T.mor₂ = g := by
  obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₃ _ hT g (Subsingleton.elim _ _)
  exact ⟨σ, hσ.symm⟩

/-- The point classes in the open over which a graph is a section are not killed by the map
given by a trace of the target. -/
theorem hasTrace_of_graph [IsIntegral X.obj.left] {d N : ℕ}
    [SmoothOfRelativeDimension d (toSchemeHom (toPoint X))]
    [SmoothOfRelativeDimension N (toSchemeHom (toPoint Q))]
    (π : P ⟶ X) [hπ : SmoothOfRelativeDimension N (toSchemeHom π)]
    (m : P ⟶ Q) [hm : SmoothOfRelativeDimension d (toSchemeHom m)] (hQ : O.HasTrace Q)
    {Z : Scheme.{u}} (i : Z ⟶ P.obj.left) [IsClosedImmersion i] (U : X.obj.left.Opens)
    (γ : restrictOpen X U ⟶ restrictOpen P (toSchemeHom π ⁻¹ᵁ U))
    (hγ : γ ≫ restrictHom π U _ le_rfl = 𝟙 _)
    (hrange : ∀ w, w ∈ Set.range (toSchemeHom γ) ↔ (toSchemeHom π ⁻¹ᵁ U).ι w ∈ Set.range i)
    (hsemipurity : ∀ (K : H P) (κ : K ⟶ O.constant P),
      (∀ p : point ⟶ P, pointImage p ∈ toSchemeHom π ⁻¹ᵁ U ∨ pointImage p ∉ Set.range i →
        IsZero ((O.pull p).obj K)) →
      (∀ p : point ⟶ P, pointImage p ∉ toSchemeHom π ⁻¹ᵁ U → pointImage p ∈ Set.range i →
        IsIso ((O.pull p).map κ)) →
      Subsingleton ((O.constant P)⟦(-(2 * N : ℤ))⟧ ⟶ K⟦(1 : ℤ)⟧))
    (η : 𝟭 (H P) ⟶ O.push m ⋙ O.pull m)
    (hsurj : ∀ K : H P,
      O.vanishesOn P ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩ K →
      ∀ B : H Q, Function.Surjective fun ψ : (O.push m).obj K ⟶ B =>
        η.app K ≫ (O.pull m).map ψ)
    (x : point ⟶ X) (hx : pointImage x ∈ U) : O.HasTrace X := by
  let W := toSchemeHom π ⁻¹ᵁ U
  let j := openInclusion X U
  let j₁ := openInclusion P W
  let ρ := restrictHom π U W le_rfl
  have hρ : SmoothOfRelativeDimension N (toSchemeHom ρ) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange N
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension N)
      (Operations.isPullback_restrictHom π U) hπ
  have hγc : IsClosedImmersion (toSchemeHom γ) := isClosedImmersion_of_comp_eq_id hγ
  have hγρ : IsClosedImmersion (toSchemeHom (γ ≫ ρ)) := by
    rw [show γ ≫ ρ = 𝟙 _ from hγ]
    exact inferInstanceAs (IsClosedImmersion (𝟙 _))
  let Oc : P.obj.left.Opens :=
    ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨K, κ, -, -, hK, hκ⟩ := O.exists_supportPart Oc (O.constant P)
  have hκ' : ∀ p : point ⟶ P, pointImage p ∈ Set.range i → IsIso ((O.pull p).map κ) :=
    fun p hp => hκ p fun h => h hp
  -- on the part over `U` the support part is the direct image of the constant object of `U`
  have hsupp : ∀ (M : H P), O.vanishesOn P Oc M →
      IsIso ((O.closedAdj γ hγc).counit.app ((O.pull j₁).obj M)) := fun M hM =>
    O.isIso_counit_app_of_points γ fun y hy =>
      (O.isZero_pull_of_vanishesOn hM (y ≫ j₁) fun h => hy ((hrange _).2 h)).of_iso
        ((O.pullComp y j₁).some.app M)
  have hγi : ∀ y : point ⟶ restrictOpen X U,
      pointImage (y ≫ γ ≫ j₁) ∈ Set.range i := fun y => (hrange _).1 ⟨_, rfl⟩
  have : IsIso ((O.pull (γ ≫ j₁)).map κ) := O.isIso_of_point _ fun y =>
    (NatIso.isIso_map_iff (O.pullComp y (γ ≫ j₁)).some κ).2 (hκ' _ (hγi y))
  let eγK : (O.pull γ).obj ((O.pull j₁).obj K) ≅ O.constant (restrictOpen X U) :=
    (O.pullComp γ j₁).some.app K ≪≫ asIso ((O.pull (γ ≫ j₁)).map κ) ≪≫
      (O.nonempty_pull_constant (γ ≫ j₁)).some
  have := hsupp K hK
  let eρK : (O.push ρ).obj ((O.pull j₁).obj K) ≅ O.constant (restrictOpen X U) :=
    (O.push ρ).mapIso (asIso ((O.closedAdj γ hγc).counit.app ((O.pull j₁).obj K))).symm ≪≫
      ((O.nonempty_pushComp_eq γ ρ hγ).some ≪≫ (O.push_id _).some).app _ ≪≫ eγK
  -- a lift `σ` of the restriction of the constant object
  obtain ⟨K', κ', δ, hT, hK', hκ''⟩ := O.exists_supportPart W K
  let eπ : (O.push π).obj ((O.push j₁).obj ((O.pull j₁).obj K)) ≅
      (O.push j).obj (O.constant (restrictOpen X U)) :=
    ((O.nonempty_pushComp_smooth j₁ π (h := j₁ ≫ π) rfl 0 N).some.app _) ≪≫
      ((O.nonempty_pushComp_smooth ρ j (restrictHom_comp π U W le_rfl) N 0).some.app _).symm ≪≫
        (O.push j).mapIso eρK
  have hobs : Subsingleton (O.constant X ⟶ ((O.push π).obj K')⟦(1 : ℤ)⟧) := by
    have : Subsingleton ((O.constant P)⟦(-(2 * N : ℤ))⟧ ⟶ K'⟦(1 : ℤ)⟧) := by
      refine hsemipurity K' (κ' ≫ κ) (fun p hp => ?_) fun p hp hpi => ?_
      · by_cases hpW : pointImage p ∈ W
        · exact O.isZero_pull_of_vanishesOn hK' p hpW
        · have := hκ'' p hpW
          exact (O.isZero_pull_of_vanishesOn hK p (hp.resolve_left hpW)).of_iso
            (asIso ((O.pull p).map κ'))
      · have := hκ'' p hp
        have := hκ' p hpi
        rw [Functor.map_comp]
        infer_instance
    exact ((Iso.homCongr (Iso.refl (O.constant X))
      (((O.push π).commShiftIso (1 : ℤ)).app K').symm).trans
        (((O.smoothAdj π N hπ).homEquiv _ _).symm.trans (Iso.homCongr
          ((shiftFunctor (H P) (-(2 * N : ℤ))).mapIso (O.nonempty_pull_constant π).some)
          (Iso.refl _)))).injective.subsingleton
  obtain ⟨σ, hσ⟩ := exists_lift_of_distTriang ((O.push π).map_distinguished _ hT) hobs
    ((O.openAdj j).unit.app (O.constant X) ≫
      (O.push j).map (O.nonempty_pull_constant j).some.hom ≫ eπ.inv)
  -- the point classes
  obtain ⟨x₀, hx₀⟩ := exists_lift_openInclusion x hx
  obtain ⟨c, hc⟩ := O.exists_point_hom_ne_zero x (O.nonempty_pull_constant_point x).some
  have he : c ≫ σ ≠ 0 := fun h => O.pull_map_ne_zero j x₀ hx₀ hc <| by
    have h₁ : c ≫ (O.openAdj j).unit.app (O.constant X) = 0 := by
      rw [← cancel_mono ((O.push j).map (O.nonempty_pull_constant j).some.hom ≫ eπ.inv),
        Category.assoc, zero_comp]
      exact (congrArg (c ≫ ·) hσ).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp))
    apply ((O.openAdj j).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    exact ((O.openAdj j).unit.naturality c).symm.trans h₁
  let p₀ := x₀ ≫ γ ≫ j₁
  have hp₀π : p₀ ≫ π = x := by
    simp only [p₀, Category.assoc]
    rw [show j₁ ≫ π = ρ ≫ j from (restrictHom_comp π U W le_rfl).symm, ← Category.assoc γ,
      show γ ≫ ρ = 𝟙 _ from hγ, Category.id_comp]
    exact hx₀
  have hp₀i := hγi x₀
  have := hκ' p₀ hp₀i
  obtain ⟨c', hc'⟩ := O.exists_point_hom_ne_zero p₀
    (B := K) (asIso ((O.pull p₀).map κ) ≪≫ (O.nonempty_pull_constant_point p₀).some)
  let φ := (O.nonempty_pushComp_eq p₀ π hp₀π).some.app O.unitObject
  have hπc' : φ.inv ≫ (O.push π).map c' ≠ 0 := fun h => by
    have h₁ : (O.push ρ).map ((O.pull j₁).map c') = 0 := by
      obtain ⟨bc⟩ := O.nonempty_baseChange j₁ ρ π j N (Operations.isPullback_restrictHom π U)
      rw [← cancel_epi (bc.hom.app _), comp_zero]
      refine (bc.hom.naturality c').symm.trans ?_
      rw [Functor.comp_map, (cancel_epi φ.inv).1 (h.trans comp_zero.symm), Functor.map_zero,
        zero_comp]
    refine O.push_map_ne_zero_of_supported γ ρ (hsupp _ ?_) (hsupp K hK)
      (O.pull_map_ne_zero j₁ (x₀ ≫ γ) (Category.assoc _ _ _) hc') h₁
    exact O.vanishesOn_push_point p₀
      (fun (h' : pointImage p₀ ∈ Oc) => (h' : pointImage p₀ ∉ Set.range i) hp₀i) _
  let bx : (O.pull x).obj ((O.push π).obj K) ≅ O.unitObject :=
    ((O.nonempty_pullComp_eq x₀ j hx₀).some.app _).symm ≪≫
      (O.pull x₀).mapIso ((O.nonempty_baseChange j₁ ρ π j N
        (Operations.isPullback_restrictHom π U)).some.app K ≪≫ eρK) ≪≫
      (O.nonempty_pull_constant_point x₀).some
  obtain ⟨g, hg⟩ := O.exists_comp_eq_of_ne_zero x bx hπc' he
  -- the trace
  obtain ⟨TQ, hTQ⟩ := hQ
  obtain ⟨μ, hμ⟩ := hsurj K hK (O.constant Q) (κ ≫ (O.nonempty_pull_constant m).some.inv)
  dsimp only at hμ
  let νX := (O.nonempty_pushComp_smooth π (toPoint X) (eq_toPoint (π ≫ toPoint X)) N d).some
  let νQ := (O.nonempty_pushComp_smooth m (toPoint Q) (eq_toPoint (m ≫ toPoint Q)) d N).some
  let ν := νX ≪≫ νQ.symm
  refine O.hasTrace_of_isIntegral d
    ((O.push (toPoint X)).map σ ≫ ν.hom.app K ≫ (O.push (toPoint Q)).map μ ≫ TQ) x c ?_
  have hnat : (O.push (toPoint X)).map ((O.push π).map c') ≫ ν.hom.app K =
      ν.hom.app ((O.push p₀).obj O.unitObject) ≫ (O.push (toPoint Q)).map ((O.push m).map c') :=
    ν.hom.naturality c'
  intro h0
  have h1 : (O.push (toPoint Q)).map ((O.push m).map c' ≫ μ) ≫ TQ = 0 := by
    rw [← Category.assoc, ← Functor.map_comp, ← hg] at h0
    erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc] at h0
    erw [reassoc_of% hnat] at h0
    rwa [← cancel_epi (ν.hom.app ((O.push p₀).obj O.unitObject)), comp_zero,
      ← cancel_epi ((O.push (toPoint X)).map φ.inv), comp_zero,
      ← cancel_epi ((O.push (toPoint X)).map ((O.push x).map g.hom)), comp_zero,
      Functor.map_comp, Category.assoc]
  let ψ := (O.nonempty_pushComp_eq p₀ m (h := p₀ ≫ m) rfl).some.app O.unitObject
  refine hTQ (p₀ ≫ m) (ψ.inv ≫ (O.push m).map c' ≫ μ) (fun h2 => ?_) ?_
  · refine O.comp_ne_zero_of_isIso p₀ hc' κ ?_
    have h3 : c' ≫ κ ≫ (O.nonempty_pull_constant m).some.inv = 0 := by
      rw [← hμ, ← Category.assoc]
      refine (congrArg (· ≫ _) (η.naturality c')).trans ?_
      rw [Category.assoc, Functor.comp_map, ← Functor.map_comp,
        (cancel_epi ψ.inv).1 (h2.trans comp_zero.symm), Functor.map_zero, comp_zero]
    rwa [← Category.assoc, ← cancel_mono (O.nonempty_pull_constant m).some.hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, zero_comp] at h3
  · erw [Functor.map_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans comp_zero)

end SatakeTheory.TraceOperations
