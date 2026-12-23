import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.MainEquivalence.Zeros.LineFunctions
import Canon.MainEquivalence.PushOff

/-!
# The push of a bundle off the zeros of the section

## Main results

* `MainEquivalence.PushMap.existsUnique_isOffMap`: where the section is invertible, the push is the
  bundle.
* `MainEquivalence.SectionOfLine.HasZeros.exists_units`: a section is invertible off its zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- The inclusion of the multiplicative group is a monomorphism. -/
theorem eq_of_comp_lineUnitsInclusion {Z : Over (Spec (CommRingCat.of k))} {u v : Z ⟶ lineUnits k}
    (h : u ≫ lineUnitsInclusion k = v ≫ lineUnitsInclusion k) : u = v :=
  MultiplicativePoint.coordinate_injective (by
    rw [← coordinateOfMap_lineUnitsInclusion, h, coordinateOfMap_lineUnitsInclusion])

section Off

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P] {c : Contraction P}
  {Y Y₀ V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- The image under the push, moved by the value of the section, is equivariant and does not depend
on the frame of the line. -/
theorem PushMap.act_units (m : PushMap c s E q F) {T : Over (Spec (CommRingCat.of k))}
    {x x' : T ⟶ (E.prod L).tot} {p : T ⟶ P} {w u u' : T ⟶ lineUnits k}
    (hx : lift x (lift p w) ≫ (E.prod L).act = x')
    (hu : x ≫ E.prodSnd L ≫ s.toFun = u ≫ lineUnitsInclusion k)
    (hu' : x' ≫ E.prodSnd L ≫ s.toFun = u' ≫ lineUnitsInclusion k) :
    lift (x' ≫ m.hom) (u' ≫ c.cocharacter) ≫ F.act =
      lift (lift (x ≫ m.hom) (u ≫ c.cocharacter) ≫ F.act) p ≫ F.act := by
  have := c.isMonHom
  subst hx
  have h : w * u' = u := by
    refine eq_of_comp_lineUnitsInclusion ?_
    rw [mul_comm, mul_comp_lineUnitsInclusion, ← hu', ← hu, Category.assoc,
      SchemeTorsor.act_prodSnd_assoc]
    simpa using s.lift_act_mul (x ≫ E.prodSnd L) w
  rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_pushCocycle, hu, c.units_act]
  refine (F.action.act_mul _ _ _).symm.trans (Eq.trans ?_ (F.action.act_mul _ _ _))
  refine congrArg (fun g => lift (x ≫ m.hom) g ≫ F.act) ?_
  rw [mul_assoc, ← MonObj.mul_comp, h, inv_mul_cancel_right]

/-- **The push is the bundle where the section is invertible.** -/
theorem PushMap.existsUnique_isOffMap (m : PushMap c s E q F) {v : V ⟶ Y}
    (hv : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k) :
    ∃! a : MapOver v (F.pullback (v ≫ q)) E, m.IsOffMap v a := by
  obtain ⟨u₀, hu₀⟩ := hv
  let EV := E.pullback v
  let LV := L.pullback v
  let y : (EV.prod LV).tot ⟶ (E.prod L).tot :=
    pairs (E.isPullback_pullbackFst v).w (.ofPullback L v)
  have hy₁ : y ≫ E.prodFst L = EV.prodFst LV ≫ E.pullbackFst v := pairs_fst _ _
  have hy₂ : y ≫ E.prodSnd L = EV.prodSnd LV ≫ L.pullbackFst v := pairs_snd _ _
  have hy : y ≫ (E.prod L).proj = (EV.prod LV).proj ≫ v := pairs_proj _ _
  have hu : y ≫ E.prodSnd L ≫ s.toFun = (EV.prodSnd LV ≫ u₀) ≫ lineUnitsInclusion k := by
    rw [reassoc_of% hy₂, hu₀, Category.assoc]
  have ha : (EV.prod LV).act ≫ y = lift (fst _ _ ≫ y) (snd _ _) ≫ (E.prod L).act := by
    have h := act_pairs (π := 𝟙 P) (E.isPullback_pullbackFst v).w (.ofPullback L v)
      (by simpa using E.act_pullbackFst v)
    simpa using h
  -- the image of `(x, l)`, moved by `λ (s (l))`, gives a map from the restriction of `E` to `F`
  obtain ⟨m', hm', -⟩ := SchemeTorsor.existsUnique_mapOver_of_equivariant (E := EV.prod LV)
    (T := EV) (F := F) (q := v ≫ q) (κ := snd _ _ ≫ fst P (lineUnits k)) (t := EV.prodFst LV)
    (h := lift (y ≫ m.hom) ((EV.prodSnd LV ≫ u₀) ≫ c.cocharacter) ≫ F.act) rfl
    (EV.act_prodFst LV) (by
      rw [Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, m.hom_proj, reassoc_of% hy])
    (by
      rw [comp_lift_assoc, comp_lift_assoc, ← Category.assoc _ y,
        ← Category.assoc _ _ c.cocharacter, ← Category.assoc _ _ c.cocharacter,
        ← Category.assoc _ y]
      refine m.act_units (w := snd _ _ ≫ snd _ _) ?_ ?_ ?_
      · rw [ha]
        congr 2
        ext <;> simp
      · simp only [Category.assoc, hu]
      · simp only [Category.assoc, hu])
  let b := (MapOver.ofPullback F (v ≫ q)).lift m' (𝟙 V) (Category.id_comp _)
  have hb : b.hom ≫ F.pullbackFst (v ≫ q) = m'.hom := MapOver.lift_hom_fst ..
  have : IsIso b.hom := b.isIso_hom
  refine ⟨b.inverse.compOver (.ofPullback E v) (by simp), fun {T} x u r hx hr hr' => ?_,
    fun a ha => MapOver.ext ?_⟩
  · let w := (SchemeTorsor.isPullback_of_equivariant (P := E.prod L) (Q := EV.prod LV) y hy ha).lift
      x (r ≫ (F.pullback (v ≫ q)).proj) (hr'.symm.trans (Category.assoc _ _ _).symm)
    have hw : w ≫ y = x := IsPullback.lift_fst _ _ _ _
    have hw' : w ≫ (EV.prod LV).proj = r ≫ (F.pullback (v ≫ q)).proj := IsPullback.lift_snd _ _ _ _
    have hwu : w ≫ EV.prodSnd LV ≫ u₀ = u := eq_of_comp_lineUnitsInclusion (by
      simp only [← hx, ← hw, Category.assoc, hu])
    have hwb : w ≫ EV.prodFst LV ≫ b.hom = r := by
      apply (F.isPullback_pullbackFst (v ≫ q)).hom_ext
      · rw [Category.assoc, Category.assoc, hb, hm', hr, comp_lift_assoc, reassoc_of% hw,
          ← Category.assoc w, hwu]
      · rw [Category.assoc, Category.assoc, b.isPullback.w, Category.comp_id, ← hw']
        rfl
    have hbi : b.hom ≫ b.inverse.hom = 𝟙 _ := by
      rw [← cancel_mono b.hom, Category.assoc, b.inverse_hom_comp, Category.comp_id,
        Category.id_comp]
    change r ≫ b.inverse.hom ≫ E.pullbackFst v = _
    rw [← hwb, Category.assoc, Category.assoc, reassoc_of% hbi, ← hy₁, reassoc_of% hw]
  · have h₁ := ha y (EV.prodSnd LV ≫ u₀) (EV.prodFst LV ≫ b.hom) hu (by
      rw [Category.assoc, hb, hm']) (by
        rw [Category.assoc, reassoc_of% b.isPullback.w, hy]
        exact (Category.assoc _ _ _).symm)
    have h₂ : b.hom ≫ a.hom = E.pullbackFst v := congrArg MapOver.hom
      ((SchemeTorsor.existsUnique_mapOver_of_equivariant (E := EV.prod LV) (T := EV) (F := E)
        (q := v) (κ := snd _ _ ≫ fst P (lineUnits k)) (t := EV.prodFst LV)
        (h := EV.prodFst LV ≫ E.pullbackFst v) rfl (EV.act_prodFst LV) (by
          rw [Category.assoc, E.pullbackFst_proj]
          exact (Category.assoc _ _ _).symm) (by
          rw [← Category.assoc, EV.act_prodFst, Category.assoc, E.act_pullbackFst, comp_lift_assoc,
            lift_fst_assoc, lift_snd, Category.assoc])).unique
              (y₁ := b.compOver a (Category.id_comp _)) (y₂ := .ofPullback E v)
                ((Category.assoc _ _ _).symm.trans (h₁.trans hy₁)) rfl)
    change a.hom = b.inverse.hom ≫ E.pullbackFst v
    rw [← h₂, b.inverse_hom_comp_assoc]

end Off

/-- **A section is invertible off its zeros.** -/
theorem SectionOfLine.HasZeros.exists_units {X S : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {I : Type*}
    [Fintype I] {x : I → (S ⟶ X)} (h : s.HasZeros x) :
    ∃ u, L.pullbackFst (graphsComplementι x) ≫ s.toFun = u ≫ lineUnitsInclusion k := by
  let f := L.pullbackFst (graphsComplementι x) ≫ s.toFun
  have h₀ : (graphsIdeal x).comap (graphsComplementι x).left = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    exact TopologicalSpace.Closeds.ext (Set.eq_empty_of_forall_notMem fun y hy => y.2 hy)
  have hf : (lineZero k).comap f.left = ⊤ := by
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, ← h, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, L.pullbackFst_proj, Over.comp_left, Scheme.IdealSheafData.comap_comp, h₀,
      Scheme.IdealSheafData.comap_top]
  have hu : IsUnit (coordinateOfMap f) := by
    refine RingedSpace.isUnit_of_isUnit_germ _ _ _ fun y _ => ?_
    obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
    have hi := ideal_comap_lineZero f ⟨U, hU⟩
    rw [hf, Scheme.IdealSheafData.ideal_top, eq_comm, Pi.top_apply,
      Ideal.span_singleton_eq_top] at hi
    have h₁ := hi.map ((L.pullback (graphsComplementι x)).tot.left.presheaf.germ U y hy).hom
    rwa [TopCat.Presheaf.germ_res_apply] at h₁
  obtain ⟨u, hu⟩ := MultiplicativePoint.exists_coordinate_eq hu.unit
  exact ⟨u, coordinateOfMap_injective (by rw [coordinateOfMap_lineUnitsInclusion, hu]; rfl)⟩

end MainEquivalence

end
