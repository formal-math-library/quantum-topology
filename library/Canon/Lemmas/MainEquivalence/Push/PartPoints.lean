import Canon.Lemmas.MainEquivalence.Push.PartArrows
import Canon.Lemmas.MainEquivalence.Zeros.RegularIdeal

/-!
# Points at which a section of a line is invertible

The points of a line at which a section is invertible lie over the part where the section has no
zeros. If the zeros of a function have regular equations, then a map to a torsor under an affine
group is determined at the points where the function is invertible, and a map lies in a closed
subscheme if it does so at these points.

## Main results

* `MainEquivalence.SectionOfLine.exists_partMap_eq`: points at which the section is invertible.
* `MainEquivalence.HasRegularEquations.isFlatlyDense`: these points are dense.
* `MainEquivalence.HasRegularEquations.torsor_hom_ext`: maps to torsors.
* `MainEquivalence.HasRegularEquations.exists_lift`: maps to closed subschemes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian (IsFlatlyDense isFlatlyDense_of_exists_regular)
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

/-- The inclusion of a flatly dense open set has no kernel. -/
theorem BeilinsonDrinfeldGrassmannian.IsFlatlyDense.ker_eq_bot {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsFlatlyDense U) : U.ι.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext (funext fun V => le_bot_iff.1 fun t ht => ?_)
  have h₁ : U.ι.app V.1 t = 0 := U.ι.ideal_ker_le V ht
  rw [Scheme.Opens.ι_app] at h₁
  have e : V.1.ι ''ᵁ V.1.ι ⁻¹ᵁ U = U.ι ''ᵁ U.ι ⁻¹ᵁ V.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, inf_comm]
  have key {W W' : Y.Opens} (e : W = W') (h : W ≤ V.1) (h' : W' ≤ V.1)
      (h₀ : Y.presheaf.map (homOfLE h').op t = 0) : Y.presheaf.map (homOfLE h).op t = 0 := by
    subst e
    exact h₀
  have h₂ := hU V.1.ι (a₁ := Y.presheaf.map (eqToHom V.1.ι_image_top).op t) (a₂ := 0) (by
    rw [map_zero]
    refine Eq.trans ?_ (key e (V.1.ι_image_le _) _ h₁)
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (Y.presheaf.map_comp _ _).symm t))
  exact (ConcreteCategory.bijective_of_isIso
    (Y.presheaf.map (eqToHom V.1.ι_image_top).op)).1 (h₂.trans (map_zero _).symm)

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- **Points at which a section is invertible** lie on the part where it has no zeros. -/
theorem SectionOfLine.exists_partMap_eq {X : Over (Spec (CommRingCat.of k))} {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {A : CommAlgCat.{u} k} {f : S ⟶ A}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
    (m : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hm : m.hom ≫ s.toFun = s'.toFun)
    {T : Over (Spec (CommRingCat.of k))} {l : T ⟶ L.tot} {u : T ⟶ lineUnits k}
    (hl : l ≫ s'.toFun = u ≫ lineUnitsInclusion k) :
    ∃ a : T ⟶ familyPullback s.partToBase f, a ≫ s.partMap f = l ≫ L.proj := by
  have h₁ : (lift (l ≫ m.hom) u ≫ ℓ.act) ≫ s.toFun = toUnit T ≫ η := by
    have h := s.lift_act_mul (l ≫ m.hom) u
    rw [Category.assoc l, hm, hl] at h
    exact eq_of_mul_lineUnitsInclusion u (by rw [Category.assoc, h]; exact (one_mul _).symm)
  have h₂ : (lift (l ≫ m.hom) u ≫ ℓ.act) ≫ ℓ.proj =
      l ≫ L.proj ≫ X ◁ (algSpec (.of k)).map f.op := by
    rw [Category.assoc, ℓ.lift_act_proj, Category.assoc, m.isPullback.w]
  let b : T ⟶ s.part := Limits.pullback.lift _ (toUnit T) h₁
  have hb : b ≫ Limits.pullback.fst _ _ ≫ ℓ.proj = l ≫ L.proj ≫ X ◁ (algSpec (.of k)).map f.op := by
    rw [← h₂, ← Category.assoc]
    exact congrArg (· ≫ ℓ.proj) (Limits.pullback.lift_fst _ _ _)
  have hb' : b ≫ s.partToBase = (l ≫ L.proj ≫ snd _ _) ≫ (algSpec (.of k)).map f.op := by
    have h := congrArg (· ≫ snd _ _) hb
    simpa only [Category.assoc, whiskerLeft_snd] using h
  refine ⟨Limits.pullback.lift b _ hb', ?_⟩
  ext
  · have h := congrArg (· ≫ fst _ _) hb
    simp only [Category.assoc, whiskerLeft_fst] at h
    rw [Category.assoc, SectionOfLine.partMap, familyPullbackToCurve, lift_fst,
      Limits.pullback.lift_fst_assoc, h, Category.assoc]
  · rw [Category.assoc, SectionOfLine.partMap, familyPullbackToCurve, lift_snd,
      Limits.pullback.lift_snd, Category.assoc]

/-- A function is invertible on its basic open set. -/
theorem exists_openInclusion_comp_eq {Z : Over (Spec (CommRingCat.of k))} (w : Z ⟶ lineMonoid k) :
    ∃ u, openInclusion (Z.left.basicOpen (coordinateOfMap w)) ≫ w = u ≫ lineUnitsInclusion k := by
  let U := Z.left.basicOpen (coordinateOfMap w)
  have hu : IsUnit (coordinateOfMap (openInclusion U ≫ w)) := by
    have h := (RingedSpace.isUnit_res_basicOpen Z.left.toRingedSpace (coordinateOfMap w)).map
      (Z.left.presheaf.map (eqToHom U.ι_image_top).op).hom
    rw [coordinateOfMap_comp]
    refine (congrArg IsUnit ?_).mp h
    refine Eq.trans ?_ (congrArg (fun g => g.hom (coordinateOfMap w))
      (Scheme.Opens.ι_appTop U)).symm
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (Z.left.presheaf.map_comp _ _).symm (coordinateOfMap w))
  obtain ⟨u, hu⟩ := MultiplicativePoint.exists_coordinate_eq hu.unit
  exact ⟨u, coordinateOfMap_injective ((coordinateOfMap_lineUnitsInclusion u).trans hu).symm⟩

namespace HasRegularEquations

variable {Z : Over (Spec (CommRingCat.of k))} {w : Z ⟶ lineMonoid k}
  (hw : HasRegularEquations ((lineZero k).comap w.left))

include hw

/-- The open set on which a function is invertible is dense if its zeros have regular equations. -/
theorem isFlatlyDense : IsFlatlyDense (Z.left.basicOpen (coordinateOfMap w)) :=
  isFlatlyDense_of_exists_regular fun y => by
    obtain ⟨V, hy, -, t, ht, hV⟩ := hw.exists_le (U := ⊤) (y := y) trivial
    refine ⟨V.1, V.2, hy, Z.left.presheaf.map (homOfLE le_top).op (coordinateOfMap w), ?_, ?_⟩
    · rw [ideal_comap_lineZero] at hV
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hV ▸ Ideal.mem_span_singleton_self t)
      rw [← hd] at ht
      exact ht.of_mul
    · rw [Scheme.basicOpen_res]
      exact inf_le_right

/-- **Maps to torsors under affine groups** are determined at the points where the function is
invertible. -/
theorem torsor_hom_ext {G Y : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom]
    {Q : SchemeTorsor G Y} {f g : Z ⟶ Q.tot} (hfg : f ≫ Q.proj = g ≫ Q.proj)
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} (y : T ⟶ Z) (u : T ⟶ lineUnits k),
      y ≫ w = u ≫ lineUnitsInclusion k → y ≫ f = y ≫ g) : f = g := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  obtain ⟨u, hu⟩ := exists_openInclusion_comp_eq w
  let P := Q.pullback (f ≫ Q.proj)
  let f' : Z ⟶ P.tot := (Q.isPullback_pullbackFst _).lift f (𝟙 Z) (Category.id_comp _).symm
  let g' : Z ⟶ P.tot := (Q.isPullback_pullbackFst _).lift g (𝟙 Z)
    (hfg.symm.trans (Category.id_comp _).symm)
  have hf : f' ≫ Q.pullbackFst _ = f := IsPullback.lift_fst ..
  have hg : g' ≫ Q.pullbackFst _ = g := IsPullback.lift_fst ..
  have hf' : f' ≫ P.proj = 𝟙 Z := IsPullback.lift_snd ..
  have hg' : g' ≫ P.proj = 𝟙 Z := IsPullback.lift_snd ..
  have : Flat (𝟙 Z : Z ⟶ Z).left := inferInstanceAs (Flat (𝟙 Z.left))
  rw [← hf, ← hg]
  refine congrArg (· ≫ _) (hw.isFlatlyDense.torsor_hom_ext P (𝟙 Z) hf' hg' ?_)
  refine (Q.isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hf, hg]
    exact h _ u hu
  · rw [Category.assoc, Category.assoc, hf', hg']

/-- **Maps into closed subschemes** are given by the points where the function is invertible. -/
theorem exists_lift {A B : Over (Spec (CommRingCat.of k))} {i : A ⟶ B} [IsClosedImmersion i.left]
    {f : Z ⟶ B} (h : ∀ {T : Over (Spec (CommRingCat.of k))} (y : T ⟶ Z) (u : T ⟶ lineUnits k),
      y ≫ w = u ≫ lineUnitsInclusion k → ∃ a, a ≫ i = y ≫ f) : ∃ a, a ≫ i = f := by
  obtain ⟨u, hu⟩ := exists_openInclusion_comp_eq w
  obtain ⟨a, ha⟩ := h _ u hu
  let U := Z.left.basicOpen (coordinateOfMap w)
  let σ : U.toScheme ⟶ Limits.pullback f.left i.left := Limits.pullback.lift U.ι a.left
    (congrArg CommaMorphism.left ha).symm
  have hσ : σ ≫ Limits.pullback.fst f.left i.left = U.ι := Limits.pullback.lift_fst _ _ _
  have hk : (Limits.pullback.fst f.left i.left).ker = ⊥ :=
    le_bot_iff.1 ((σ.le_ker_comp _).trans (by rw [hσ, hw.isFlatlyDense.ker_eq_bot]))
  have : IsIso (Limits.pullback.fst f.left i.left) := IsClosedImmersion.isIso_iff_ker_eq_bot.2 hk
  have e : (inv (Limits.pullback.fst f.left i.left) ≫ Limits.pullback.snd _ _) ≫ i.left =
      f.left := by
    rw [Category.assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨Over.homMk _ (by rw [← Over.w i, ← Category.assoc, e, Over.w]), Over.OverMorphism.ext e⟩

end HasRegularEquations

end MainEquivalence

end
