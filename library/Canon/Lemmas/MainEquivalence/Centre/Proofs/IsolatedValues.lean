import Canon.Lemmas.MainEquivalence.Centre.IsotypicValues
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointEndomorphisms
import Canon.Lemmas.MainEquivalence.Centre.Proofs.SplitCharts
import Canon.Lemmas.MainEquivalence.Centre.SimpleGenerators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.SplitUnit

/-!
# Crystals with the values at an isolated point

Let the automorphisms of a rational point of a prestack in groupoids be a finite disjoint union of
affine spaces, with an element of a finite central group in each of them, and let a smooth chart
meet this point once.  Let the group act on a crystal by a character, and let the maps from this
crystal to those of the same character be as many as the sections of a shift of their values at the
point.  Then the crystal has only scalar endomorphisms and no other maps to its shifts.

## Main results

* `SatakeTheory.MainEquivalence.exists_bijective_map_crystalsAlong`: crystals at a closed point.
* `SatakeTheory.MainEquivalence.nonempty_sections_equiv_of_homs`: crystals at a rational point with
  the maps of a shift of the structure sheaf.
* `SatakeTheory.MainEquivalence.hom_shift_of_values`: the maps to the shifts.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Pretriangulated
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh point
  preservesSmallColimits_underlyingPullback_field toPoint)
open SatakeTheory.CoarseFunctor (exists_eq_smul_unitObject hoPull hoPull_obj_unitObject
  isSplitMono_point unitObject)
open scoped IsMulCommutative

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The structure sheaf of the point has no maps to its other shifts. -/
theorem hom_shift_point {i : ℤ} (hi : i ≠ 0)
    (f : unitObject (point k) ⟶ (unitObject (point k))⟦i⟧) : f = 0 := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O, rfl, -, -, -, -, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  let e := (shiftFunctorZero (StableHomotopy (isStableCategory_qcoh (point k))) ℤ).app
    (unitObject (point k))
  have h : e.hom ≫ f = 0 := hsh 0 i hi.symm (e.hom ≫ f)
  exact (cancel_epi e.hom).1 (h.trans comp_zero.symm)

variable {X : ClassicalPrestack k}

/-- **Crystals at a rational point with the maps of a shift of the structure sheaf** have the
sections of this shift. -/
theorem nonempty_sections_equiv_of_homs {x : X.obj}
    (hx : Function.Bijective (algebraMap k (X.p.obj x))) {U : crystalsAt x} {n : ℤ}
    (hU : ∀ V, Nonempty ((U ⟶ V) ≃ₗ[k] ((unitObject _ : crystalsAt x) ⟶ V⟦n⟧))) (i : ℤ) :
    Nonempty (((unitObject _ : crystalsAt x) ⟶ U⟦i + n⟧) ≃ₗ[k]
      (unitObject (point k) ⟶ (unitObject (point k))⟦i⟧)) := by
  have := quasicategory_dgAlgebra k
  let Y := (elementsPrestack X (coyoneda.obj (op x))).deRham
  let T := hoPull (toPoint Y)
  have : T.IsEquivalence := isEquivalence_hoPull_toPoint hx
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field (toPoint Y))
  let ψ (V V' : StableHomotopy (isStableCategory_qcoh (point k))) :
      (V ⟶ V') ≃ₗ[k] (T.obj V ⟶ T.obj V') :=
    .ofBijective (T.mapLinearMap k) ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective V V')
  obtain ⟨O, rfl, -, ⟨σ, hσ⟩, -, hgen, -⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  let j : T.obj (T.objPreimage U) ≅ U := T.objObjPreimageIso U
  let u : T.obj (unitObject (point k)) ≅ unitObject Y :=
    eqToIso (hoPull_obj_unitObject (toPoint Y))
  have h₀ : 𝟙 (unitObject (point k)) ≠ 0 := fun h => one_ne_zero
    (hσ.1 (((IsZero.iff_id_eq_zero _).2 h).eq_of_src (σ 1) (σ 0)))
  obtain ⟨e⟩ : Nonempty ((unitObject (point k))⟦-n⟧ ≅ T.objPreimage U) :=
    nonempty_iso_shift_of_homs h₀ exists_eq_smul_unitObject (fun _ hi => hom_shift_point hi)
      isSplitMono_point hgen fun V => by
        obtain ⟨e⟩ := hU (T.obj V)
        exact ⟨(ψ _ V).trans <| (Linear.homCongr k j (Iso.refl _)).trans <| e.trans <|
          (Linear.homCongr k u.symm ((T.commShiftIso n).app V).symm).trans (ψ _ _).symm⟩
  exact ⟨(Linear.homCongr k u.symm ((shiftFunctor _ (i + n)).mapIso (j.symm ≪≫ T.mapIso e.symm) ≪≫
    ((T.commShiftIso (i + n)).app _).symm ≪≫ T.mapIso
      ((shiftFunctorAdd' _ (-n) (i + n) i (by omega)).symm.app _))).trans (ψ _ _).symm⟩

/-- **Crystals at a closed point** are values of crystals whose maps are those of the values. -/
theorem exists_bijective_map_crystalsAlong {a x : X.obj} {s : a ⟶ x}
    (hs : Function.Surjective (X.p.map s).hom) [IsNoetherianRing (X.p.obj a)] (V : crystalsAt x) :
    ∃ M : crystalsAt a, Nonempty ((crystalsAlong s).obj M ≅ V) ∧
      ∀ N, Function.Bijective fun f : M ⟶ N => (crystalsAlong s).map f := by
  let G : (elementsPrestack X (coyoneda.obj (op x))).toBasedCategory ⥤ᵇ
      (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory :=
    ⟨CategoryOfElements.map (coyoneda.map s.op), rfl⟩
  have hG (z) : G.obj z ∈ killing s := fun y hy => (RingHom.mem_ker ..).2 <| by
    have h := congrArg (fun m => m.hom y) (X.p.map_comp s z.2)
    exact h.trans ((congrArg (X.p.map z.2).hom hy).trans (map_zero _))
  obtain ⟨L, hL, hLff, -⟩ := (cutOut_killing s).exists_isLeftAdjoint_dmodPullback G
    (fun z _ => hG z)
    (fun z z' _ => ⟨fun f g h => Subtype.ext (congrArg Subtype.val h :),
      fun g => ⟨⟨g.1, hom_ext_of_surjective hs ((Category.assoc _ _ _).symm.trans g.2)⟩, rfl⟩⟩)
    fun z hz _ => (exists_comp_eq_of_ker_le hs hz).elim fun f hf =>
      ⟨⟨z.1, f⟩, ⟨⟨𝟙 z.1, (Category.comp_id _).trans hf⟩⟩⟩
  have := (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op a))).deRham).quasicategory
  have := (isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op x))).deRham).quasicategory
  obtain ⟨M', hM', hi⟩ := hL.exists_app_iso hLff V.as.as
  exact ⟨SSet.hoObj M', hi, hL.bijective_map_of_mem_essentialImage hLff hM'⟩

/-- **Crystals with the values at an isolated point** have only scalar endomorphisms and no other
maps to their shifts. The spaces of maps and of sections need not be isomorphic naturally. -/
theorem hom_shift_of_values {x c : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x)))
    {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ] {m m' : x ⟶ c} {r : ℕ}
    (φ : X.p.obj c ≃ₐ[k] (Γ → MvPolynomial (Fin r) k)) (ρ : Γ →* X.baseCenter)
    (hc : ∀ {z : X.obj} (f g : x ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g)
    (hφ : ∀ (γ : Γ) (i : c ⟶ x), m ≫ i = 𝟙 x → m' ≫ i = (ρ γ).1.app x →
      (X.p.map i).hom (φ.symm (Pi.single γ 1)) = 1)
    {a : X.obj} [IsNoetherianRing (X.p.obj a)]
    (ha : ∀ y : X.obj, ∃ (d : X.obj) (m : y ⟶ d) (n : a ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {z : X.obj} (f : y ⟶ z) (g : a ⟶ z), ∃! t : d ⟶ z, m ≫ t = f ∧ n ≫ t = g)
    {s : a ⟶ x} (hs : ∀ {z : X.obj} (_ : x ⟶ z) (g : a ⟶ z), ∃ h : x ⟶ z, s ≫ h = g)
    {χ : Γ →* kˣ} {y : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hy : ∀ γ, (crystalAction X (ρ γ)).app y = (χ γ : k) • 𝟙 y) {n : ℤ}
    (hn : ∀ F, (∀ γ, (crystalAction X (ρ γ)).app F = (χ γ : k) • 𝟙 F) → ∀ i : ℤ,
      Nonempty ((y ⟶ F⟦i⟧) ≃ₗ[k]
        ((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦i + n⟧))) :
    (∀ f : y ⟶ y, ∃ c : k, f = c • 𝟙 y) ∧ ∀ i : ℤ, i ≠ 0 → ∀ f : y ⟶ y⟦i⟧, f = 0 := by
  have := quasicategory_dgAlgebra k
  have hs' : Function.Surjective (X.p.map s).hom := fun y => by
    obtain ⟨b, rfl⟩ := hx.2 y
    exact ⟨algebraMap k _ b, AlgHom.commutes _ b⟩
  -- maps out of the restriction to the chart
  have h₁ (Z : crystalsAt a) : Nonempty (((valuesAt a).obj y ⟶ Z) ≃ₗ[k]
      ((unitObject _ : crystalsAt x) ⟶ ((crystalsAlong s).obj Z)⟦n⟧)) := by
    obtain ⟨M, ε, h, h'⟩ := exists_couniversal_split hx φ ρ hc hφ ha hs Z
    let τ : Γ →* CatCenter (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
      (crystalAction X).comp ρ
    let F := (isotypicPart τ χ).obj M
    let i : F ⟶ M := (fixedPartι k (twistAction τ χ)).app M
    let q : M ⟶ F := (fixedPartπ k (twistAction τ χ)).app M
    have hi : i ≫ q = 𝟙 F := fixedPartι_π_app k (twistAction τ χ) M
    have : IsIso ((crystalsAlong s).map ((valuesAt a).map i ≫ ε)) :=
      isIso_map_isotypicPart (ρ := τ) (w := valuesAt a) (s := crystalsAlong s) h'
    obtain ⟨e⟩ := hn F (app_isotypicPart τ χ M) 0
    let e₁ := LinearEquiv.ofBijective
      ((Linear.rightComp k _ ε).comp ((valuesAt a).mapLinearMap k)) (h y)
    have : IsSplitMono i := ⟨⟨⟨q, hi⟩⟩⟩
    let e₂ := LinearEquiv.ofBijective (Linear.rightComp k y i)
      ⟨fun f f' hf => (cancel_mono i).1 hf, fun f => ⟨f ≫ q, (Category.assoc _ _ _).trans
        (comp_map_isotypicPart (𝟭 _) fun γ => (CatCenter.naturality _ f).trans (by
          rw [show (τ γ).app y = _ from hy γ, Linear.smul_comp, Category.id_comp]))⟩⟩
    let j : (valuesAt x).obj F ≅ (crystalsAlong s).obj Z :=
      eqToIso (Functor.congr_obj (valuesAt_comp_crystalsAlong s) F).symm ≪≫
        asIso ((crystalsAlong s).map ((valuesAt a).map i ≫ ε))
    exact ⟨e₁.symm.trans <| e₂.symm.trans <|
      (Linear.homCongr k (Iso.refl y) ((shiftFunctorZero _ ℤ).symm.app F)).trans <| e.trans <|
        Linear.homCongr k (Iso.refl _) (eqToIso (by rw [zero_add]) ≪≫ (shiftFunctor _ n).mapIso j)⟩
  -- maps out of the value at the point
  let W := (valuesAt a).obj y
  let Y := (elementsPrestack X (coyoneda.obj (op x))).deRham
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (elementsPrestack X (coyoneda.obj (op a))).deRham)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field
      (deRhamMap (⟨CategoryOfElements.map (coyoneda.map s.op), rfl⟩ :
        (elementsPrestack X (coyoneda.obj (op x))).toBasedCategory ⥤ᵇ
          (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory)))
  have h₂ (V : crystalsAt x) : Nonempty (((crystalsAlong s).obj W ⟶ V) ≃ₗ[k]
      ((unitObject _ : crystalsAt x) ⟶ V⟦n⟧)) := by
    obtain ⟨M, ⟨i⟩, hM⟩ := exists_bijective_map_crystalsAlong hs' ((crystalsAlong s).obj W)
    obtain ⟨N, ⟨j⟩, -⟩ := exists_bijective_map_crystalsAlong hs' V
    obtain ⟨e⟩ := h₁ N
    have h := bijective_map_of_orthogonal (crystalsAlong s) i hM (W := W) (fun Z hZ f => by
      obtain ⟨e⟩ := h₁ Z
      exact (map_eq_zero_iff e e.injective).1 (((shiftFunctor _ n).map_isZero hZ).eq_of_tgt _ _)) N
    exact ⟨(Linear.homCongr k (Iso.refl _) j.symm).trans <|
      (LinearEquiv.ofBijective ((crystalsAlong s).mapLinearMap k) h).symm.trans <| e.trans <|
        Linear.homCongr k (Iso.refl _) ((shiftFunctor _ n).mapIso j)⟩
  -- maps to the shifts
  have h₃ (i : ℤ) : Nonempty ((y ⟶ y⟦i⟧) ≃ₗ[k]
      (unitObject (point k) ⟶ (unitObject (point k))⟦i⟧)) := by
    obtain ⟨e⟩ := hn y hy i
    obtain ⟨e'⟩ := nonempty_sections_equiv_of_homs hx h₂ i
    exact ⟨e.trans <| (Linear.homCongr k (Iso.refl _) ((shiftFunctor _ (i + n)).mapIso (eqToIso
      (Functor.congr_obj (valuesAt_comp_crystalsAlong s) y).symm))).trans e'⟩
  refine ⟨fun f => ?_, fun i hi f => ?_⟩
  · obtain ⟨L⟩ := h₃ 0
    let L' := (Linear.homCongr k (Iso.refl y) ((shiftFunctorZero _ ℤ).symm.app y)).trans
      (L.trans (Linear.homCongr k (Iso.refl _) ((shiftFunctorZero _ ℤ).app _)))
    obtain ⟨c, hc⟩ := exists_eq_smul_unitObject (L' (𝟙 y))
    obtain ⟨d, hd⟩ := exists_eq_smul_unitObject (L' f)
    by_cases hc₀ : c = 0
    · have h : 𝟙 y = 0 := L'.injective (by rw [hc, hc₀, zero_smul, map_zero])
      exact ⟨0, ((IsZero.iff_id_eq_zero y).2 h).eq_of_src _ _⟩
    · exact ⟨d / c, L'.injective (by rw [map_smul, hc, hd, smul_smul, div_mul_cancel₀ _ hc₀])⟩
  · obtain ⟨L⟩ := h₃ i
    exact (map_eq_zero_iff L L.injective).1 (hom_shift_point hi _)

end SatakeTheory.MainEquivalence

end
