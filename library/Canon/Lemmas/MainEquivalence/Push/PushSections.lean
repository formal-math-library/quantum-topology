import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.Lemmas.MainEquivalence.Push.PairAtlas

/-!
# Pushes of bundles with sections on two charts

A bundle has a push over the same algebra. If the bundle and the line have sections on two charts,
then so has the push, and its transition is that of the bundle times the value of the cocharacter.

## Main results

* `MainEquivalence.PushMap.comp_hom_eq`: the transition of a push.
* `MainEquivalence.TypePush.exists_push_self`: pushes over the same algebra.
* `MainEquivalence.TypePush.exists_push_sections`: pushes of bundles with sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y₀ Z : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}
  {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}

/-- The contraction by one. -/
theorem Contraction.lift_one_act (c : Contraction P) (g : Z ⟶ P) : lift 1 g ≫ c.act = g := by
  have := c.isMonHom
  have h : (1 : Z ⟶ lineUnits k) ≫ lineUnitsInclusion k = 1 :=
    eq_of_mul_lineUnitsInclusion 1 (by rw [← mul_comp_lineUnitsInclusion, one_mul, one_mul])
  have h' := c.units_act 1 g
  rwa [h, MonObj.one_comp, one_mul, inv_one, mul_one] at h'

/-- Pairs of points of a torsor and of an inverse image of a line. -/
theorem eq_lift_act_prod {f : Y ⟶ Y₀} {L : SchemeTorsor (lineUnits k) Y₀}
    {y y' : Z ⟶ (E.prod (L.pullback f)).tot} {g : Z ⟶ P} {u : Z ⟶ lineUnits k}
    (h : y' ≫ E.prodFst _ = lift (y ≫ E.prodFst _) g ≫ E.act)
    (h' : y' ≫ E.prodSnd _ ≫ L.pullbackFst f = lift (y ≫ E.prodSnd _ ≫ L.pullbackFst f) u ≫ L.act) :
    y' = lift y (lift g u) ≫ (E.prod (L.pullback f)).act := by
  have h₂ := E.isPullback_prodFst (L.pullback f)
  refine h₂.hom_ext ?_ ((L.isPullback_pullbackFst f).hom_ext ?_ ?_)
  · rw [h, Category.assoc, SchemeTorsor.act_prodFst, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, lift_fst]
  · rw [Category.assoc, h', Category.assoc, Category.assoc, SchemeTorsor.act_prodSnd_assoc,
      L.act_pullbackFst, comp_lift_assoc, comp_lift_assoc]
    simp
  · rw [Category.assoc, Category.assoc, Category.assoc, ← h₂.w, reassoc_of% h, E.act_proj,
      SchemeTorsor.act_prodFst_assoc, E.act_proj]
    simp

/-- A point of a torsor and a pair of its image and a point of a line. -/
theorem exists_pair_comp {M : Over (Spec (CommRingCat.of k))} [GrpObj M] {T : SchemeTorsor M Y₀}
    {L : SchemeTorsor (lineUnits k) Y₀} {f : Y ⟶ Y₀} {t : E.tot ⟶ T.tot}
    (ht : t ≫ T.proj = E.proj ≫ f) {r : (E.prod (L.pullback f)).tot ⟶ (T.prod L).tot}
    (hr₁ : r ≫ T.prodFst L = E.prodFst _ ≫ t)
    (hr₂ : r ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst f) {e : Z ⟶ E.tot}
    {z : Z ⟶ (T.prod L).tot} (h : e ≫ t = z ≫ T.prodFst L) :
    ∃ y : Z ⟶ (E.prod (L.pullback f)).tot, y ≫ E.prodFst _ = e ∧ y ≫ r = z := by
  have h₁ := L.isPullback_pullbackFst f
  have h₂ := E.isPullback_prodFst (L.pullback f)
  have hl : (z ≫ T.prodSnd L) ≫ L.proj = (e ≫ E.proj) ≫ f := by
    rw [Category.assoc, Category.assoc, ← (T.isPullback_prodFst L).w, ← reassoc_of% h, ht]
  have hy : e ≫ E.proj = h₁.lift _ _ hl ≫ (L.pullback f).proj := (h₁.lift_snd _ _ _).symm
  refine ⟨h₂.lift e _ hy, h₂.lift_fst _ _ _, (T.isPullback_prodFst L).hom_ext ?_ ?_⟩
  · rw [Category.assoc, hr₁, h₂.lift_fst_assoc, h]
  · rw [Category.assoc, hr₂, h₂.lift_snd_assoc, h₁.lift_fst]

/-- **The transition of a push** for frames of the line on the first of which the section is one. -/
theorem PushMap.comp_hom_eq {M : Over (Spec (CommRingCat.of k))} [GrpObj M] {T : SchemeTorsor M Y₀}
    {f : Y ⟶ Y₀} {L : SchemeTorsor (lineUnits k) Y₀} {s : SectionOfLine L}
    {r : (E.prod (L.pullback f)).tot ⟶ (T.prod L).tot}
    (hr : r ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst f) {Y₁ : Over (Spec (CommRingCat.of k))}
    {q : Y ⟶ Y₁} {F : SchemeTorsor P Y₁} (m : PushMap c (s.pullback f) E q F)
    {y y' : Z ⟶ (E.prod (L.pullback f)).tot} {g : Z ⟶ P} {u : Z ⟶ lineUnits k}
    (h : y' ≫ E.prodFst _ = lift (y ≫ E.prodFst _) g ≫ E.act)
    (h' : (y' ≫ r) ≫ T.prodSnd L = lift ((y ≫ r) ≫ T.prodSnd L) u ≫ L.act)
    (h₁ : (y ≫ r) ≫ T.prodSnd L ≫ s.toFun = 1) :
    y' ≫ m.hom = lift (y ≫ m.hom) (g * (u ≫ c.cocharacter)) ≫ F.act := by
  have h₂ : y ≫ E.prodSnd (L.pullback f) ≫ (s.pullback f).toFun = 1 := by
    rw [← h₁, Category.assoc, reassoc_of% hr]
    rfl
  rw [Category.assoc, hr, Category.assoc, hr] at h'
  rw [eq_lift_act_prod h h', Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc,
    lift_pushCocycle, h₂, c.lift_one_act]

end Points

namespace TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {Z : Over (Spec (CommRingCat.of k))}

/-- **A bundle has a push over the same algebra.** -/
theorem exists_push_self [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
    (hc : c.IsCompatible c' π) (t : TypePush c' V V₀) (E : BundlesOfType X π V) :
    ∃ (T : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op E.right.algebra)))
      (h : V₀ ⟶ (inducedFunctor X π).obj ⟨E.right.algebra, T⟩) (p : t.Push c E (.mk h)),
      p.base = 𝟙 _ := by
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c
    (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) E.right.torsor)
  obtain ⟨m, hm, -⟩ := (τ.induced π).existsUnique_mapOver (t.pairs E hc)
  exact ⟨T, ⟨t.base ≫ E.hom.map, m⟩, ⟨𝟙 _, Category.comp_id _, { τ with
    hom_proj := τ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) },
    (Category.assoc _ _ _).symm.trans hm⟩, rfl⟩

variable {t : TypePush c' V V₀} {E : BundlesOfType X π V}

/-- A point of a bundle and a pair of points of its type and the line. -/
theorem exists_pair {e : Z ⟶ E.right.torsor.tot} {z : Z ⟶ (V.torsor.prod t.line).tot}
    (h : e ≫ E.toType = z ≫ V.torsor.prodFst t.line) :
    ∃ y : Z ⟶ (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot,
      y ≫ E.right.torsor.prodFst _ = e ∧ y ≫ t.pairMap E = z :=
  exists_pair_comp E.toType_proj (pairMap_fst E) (pairMap_snd E) h

/-- **The transition of a push** at pairs of points. -/
theorem Push.comp_hom_eq {E₀ : BundlesOfType X π V₀} (p : t.Push c E E₀) {y y' : Z ⟶
      (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot}
    {z z' : Z ⟶ (V.torsor.prod t.line).tot} (hz : y ≫ t.pairMap E = z) (hz' : y' ≫ t.pairMap E = z')
    {g : Z ⟶ P} {u : Z ⟶ lineUnits k}
    (h : y' ≫ E.right.torsor.prodFst _ = lift (y ≫ E.right.torsor.prodFst _) g ≫ E.right.torsor.act)
    (h' : z' ≫ V.torsor.prodSnd t.line = lift (z ≫ V.torsor.prodSnd t.line) u ≫ t.line.act)
    (h₁ : z ≫ V.torsor.prodSnd t.line ≫ t.sec.toFun = 1) :
    y' ≫ p.map.hom = lift (y ≫ p.map.hom) (g * (u ≫ c.cocharacter)) ≫ E₀.right.torsor.act := by
  subst hz hz'
  exact PushMap.comp_hom_eq (pairMap_snd E) p.map h h' h₁

/-- **The transition of a push on two charts** with parameters. -/
theorem Push.comp_hom_eq_of_charts {E₀ : BundlesOfType X π V₀} (p : t.Push c E E₀)
    {Z' Z₀ Z₁ : Over (Spec (CommRingCat.of k))} {ρ₀ : Z ⟶ Z₀} {ρ₁ : Z ⟶ Z₁} {y₀ : Z₀ ⟶
      (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot}
    {y₁ : Z₁ ⟶
      (E.right.torsor.prod (t.line.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot}
    {e₀ : Z₀ ⟶ E.right.torsor.tot} {e₁ : Z₁ ⟶ E.right.torsor.tot}
    (h₀ : y₀ ≫ E.right.torsor.prodFst _ = e₀) (h₁ : y₁ ≫ E.right.torsor.prodFst _ = e₁)
    {j : Z ⟶ Z'} {z₀ z₁ : Z' ⟶ (V.torsor.prod t.line).tot} (k₀ : ρ₀ ≫ y₀ ≫ t.pairMap E = j ≫ z₀)
    (k₁ : ρ₁ ≫ y₁ ≫ t.pairMap E = j ≫ z₁) {g : Z ⟶ P} {u : Z' ⟶ lineUnits k}
    (he : ρ₁ ≫ e₁ = lift (ρ₀ ≫ e₀) g ≫ E.right.torsor.act)
    (hz : z₁ ≫ V.torsor.prodSnd t.line = lift (z₀ ≫ V.torsor.prodSnd t.line) u ≫ t.line.act)
    (hs : z₀ ≫ V.torsor.prodSnd t.line ≫ t.sec.toFun = 1) :
    ρ₁ ≫ y₁ ≫ p.map.hom = lift (ρ₀ ≫ y₀ ≫ p.map.hom) (g * ((j ≫ u) ≫ c.cocharacter)) ≫
      E₀.right.torsor.act := by
  subst h₀ h₁
  exact (Category.assoc _ _ _).symm.trans ((p.comp_hom_eq ((Category.assoc _ _ _).trans k₀)
    ((Category.assoc _ _ _).trans k₁) ((Category.assoc _ _ _).trans (he.trans (congrArg (fun e ↦
      lift e g ≫ E.right.torsor.act) (Category.assoc _ _ _).symm)))
        (by rw [Category.assoc, hz, comp_lift_assoc, Category.assoc])
        (by rw [Category.assoc, hs, MonObj.comp_one])).trans (congrArg (fun e ↦
          lift e (g * ((j ≫ u) ≫ c.cocharacter)) ≫ E₀.right.torsor.act) (Category.assoc _ _ _)))

/-- **Pushes of bundles with sections on two charts.** -/
theorem exists_push_sections [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
    (hc : c.IsCompatible c' π) (t : TypePush c' V V₀) (E : BundlesOfType X π V)
    {Z' Z₀' Z₁' Z₀ Z₁ : Over (Spec (CommRingCat.of k))} {ρ₀ : Z ⟶ Z₀} {ρ₁ : Z ⟶ Z₁} {j₀ : Z₀ ⟶ Z₀'}
    {j₁ : Z₁ ⟶ Z₁'} {j : Z ⟶ Z'} {i₀ : Z' ⟶ Z₀'} {i₁ : Z' ⟶ Z₁'} (h₀ : ρ₀ ≫ j₀ = j ≫ i₀)
    (h₁ : ρ₁ ≫ j₁ = j ≫ i₁) {e₀ : Z₀ ⟶ E.right.torsor.tot} {e₁ : Z₁ ⟶ E.right.torsor.tot}
    {z₀ : Z₀' ⟶ (V.torsor.prod t.line).tot} {z₁ : Z₁' ⟶ (V.torsor.prod t.line).tot}
    (ht₀ : e₀ ≫ E.toType = (j₀ ≫ z₀) ≫ V.torsor.prodFst t.line)
    (ht₁ : e₁ ≫ E.toType = (j₁ ≫ z₁) ≫ V.torsor.prodFst t.line) {g : Z ⟶ P} {u : Z' ⟶ lineUnits k}
    (he : ρ₁ ≫ e₁ = lift (ρ₀ ≫ e₀) g ≫ E.right.torsor.act)
    (hz : (i₁ ≫ z₁) ≫ V.torsor.prodSnd t.line =
      lift ((i₀ ≫ z₀) ≫ V.torsor.prodSnd t.line) u ≫ t.line.act)
    (hs : z₀ ≫ V.torsor.prodSnd t.line ≫ t.sec.toFun = 1) :
    ∃ (T : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op E.right.algebra)))
      (h : V₀ ⟶ (inducedFunctor X π).obj ⟨E.right.algebra, T⟩) (p : t.Push c E (.mk h))
      (x₀ : Z₀ ⟶ T.tot) (x₁ : Z₁ ⟶ T.tot), p.base = 𝟙 _ ∧
        x₀ ≫ T.proj = e₀ ≫ E.right.torsor.proj ∧ x₁ ≫ T.proj = e₁ ≫ E.right.torsor.proj ∧
        x₀ ≫ (show BundlesOfType X π V₀ from .mk h).toType = (j₀ ≫ z₀) ≫ t.map.hom ∧
        x₁ ≫ (show BundlesOfType X π V₀ from .mk h).toType = (j₁ ≫ z₁) ≫ t.map.hom ∧
        ρ₁ ≫ x₁ = lift (ρ₀ ≫ x₀) (g * ((j ≫ u) ≫ c.cocharacter)) ≫ T.act := by
  obtain ⟨T, h, p, hp⟩ := t.exists_push_self hc E
  obtain ⟨y₀, hy₀, hy₀'⟩ := exists_pair ht₀
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_pair ht₁
  have hproj {Z : Over (Spec (CommRingCat.of k))} (y : Z ⟶ (E.right.torsor.prod (t.line.pullback
      (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot) :
      (y ≫ p.map.hom) ≫ T.proj = (y ≫ E.right.torsor.prodFst _) ≫ E.right.torsor.proj := by
    have h₁ : X ◁ (algSpec (.of k)).map p.base.op = 𝟙 _ := by
      rw [hp]
      exact whiskerLeft_algSpec_id X _
    exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (p.map.hom_proj.trans
      ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)))).trans (Category.assoc _ _ _).symm)
  have htype {Z : Over (Spec (CommRingCat.of k))} {y : Z ⟶ (E.right.torsor.prod (t.line.pullback
      (X ◁ (algSpec (.of k)).map E.hom.map.op))).tot} {z : Z ⟶ (V.torsor.prod t.line).tot}
      (hy : y ≫ t.pairMap E = z) :
      (y ≫ p.map.hom) ≫ (show BundlesOfType X π V₀ from .mk h).toType = z ≫ t.map.hom :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) p.hom_toType).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.map.hom) hy)))
  have k₀ : ρ₀ ≫ y₀ ≫ t.pairMap E = j ≫ i₀ ≫ z₀ :=
    (congrArg (ρ₀ ≫ ·) hy₀').trans (by rw [reassoc_of% h₀])
  have k₁ : ρ₁ ≫ y₁ ≫ t.pairMap E = j ≫ i₁ ≫ z₁ :=
    (congrArg (ρ₁ ≫ ·) hy₁').trans (by rw [reassoc_of% h₁])
  refine ⟨T, h, p, y₀ ≫ p.map.hom, y₁ ≫ p.map.hom, hp, ?_, ?_, htype hy₀', htype hy₁', ?_⟩
  · exact (hproj y₀).trans (congrArg (· ≫ E.right.torsor.proj) hy₀)
  · exact (hproj y₁).trans (congrArg (· ≫ E.right.torsor.proj) hy₁)
  · exact p.comp_hom_eq_of_charts hy₀ hy₁ k₀ k₁ he hz (by rw [Category.assoc, hs, MonObj.comp_one])

end TypePush

end MainEquivalence

end
