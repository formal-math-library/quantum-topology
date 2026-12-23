import Canon.Lemmas.MainEquivalence.Push.InducedPoints
import Canon.Lemmas.MainEquivalence.Push.ModificationPush
import Canon.Lemmas.MainEquivalence.Push.PartPoints
import Canon.Lemmas.MainEquivalence.Torsors.ClosedInduced

/-!
# Maps of bundles from their restrictions

Let the zeros of a section of a line have regular equations. A map of the bundles induced along a
closed subgroup that comes from a map of the bundles where the section is invertible comes from one
everywhere, and a map of bundles that respects their pushes where the section is invertible respects
them everywhere.

## Main results

* `MainEquivalence.exists_inducedMapOver_restrict`: maps of induced bundles.
* `MainEquivalence.PushMap.IsOffMap.pairs_comp_hom`: maps and pushes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k]

/-- Equations of the zeros of a section at pairs of a point of a bundle and a frame. -/
theorem HasRegularEquations.comap_prodSnd {P Y : Over (Spec (CommRingCat.of k))} [GrpObj P]
    {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L}
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left)) (E : SchemeTorsor P Y) :
    HasRegularEquations ((lineZero k).comap (E.prodSnd L ≫ s.toFun).left) := by
  have : Flat (E.prodSnd L).left :=
    MorphismProperty.of_isPullback ((E.isPullback_prodFst L).map (Over.forget _)) E.flat
  have h := hs.comap (E.prodSnd L).left
  rwa [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left] at h

section Induced

variable {P G Y Y' : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsClosedImmersion j.left] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {E : SchemeTorsor P Y} {E' : SchemeTorsor P Y'} {q : Y' ⟶ Y}

/-- **A map of the induced torsors** that respects the torsors where a section is invertible comes
from a map of the torsors. -/
theorem exists_inducedMapOver_eq (φ : MapOver q (inducedAlong j E') (inducedAlong j E))
    {L : SchemeTorsor (lineUnits k) Y'} {s : SectionOfLine L}
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left))
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ E'.tot) (l : T ⟶ L.tot)
      (u : T ⟶ lineUnits k), x ≫ E'.proj = l ≫ L.proj → l ≫ s.toFun = u ≫ lineUnitsInclusion k →
        ∃ y : T ⟶ E.tot, y ≫ toInducedAlong j E = x ≫ toInducedAlong j E' ≫ φ.hom) :
    ∃ e : MapOver q E' E, inducedMapOver j e = φ := by
  have := isClosedImmersion_toInducedAlong j E
  have : Mono (toInducedAlong j E) := Over.mono_of_mono_left _
  obtain ⟨a, ha⟩ := (hs.comap_prodSnd E').exists_lift (i := toInducedAlong j E)
    (f := E'.prodFst L ≫ toInducedAlong j E' ≫ φ.hom) fun {T} y u hy => by
      obtain ⟨z, hz⟩ := h (y ≫ E'.prodFst L) (y ≫ E'.prodSnd L) u
        (by rw [Category.assoc, Category.assoc, (E'.isPullback_prodFst L).w])
        (by rw [Category.assoc, hy])
      exact ⟨z, hz.trans (Category.assoc _ _ _)⟩
  have ha' : a ≫ E.proj = (E'.prod L).proj ≫ q := by
    rw [← toInducedAlong_proj j E, reassoc_of% ha, φ.isPullback.w, toInducedAlong_proj_assoc]
    rfl
  obtain ⟨e, he, -⟩ := SchemeTorsor.existsUnique_mapOver_of_equivariant (E := E'.prod L) (T := E')
    (F := E) (q := q) (κ := snd _ _ ≫ fst P (lineUnits k)) (t := E'.prodFst L) (h := a) rfl
    (E'.act_prodFst L) ha' (by
      rw [← cancel_mono (toInducedAlong j E), Category.assoc, ha, Category.assoc,
        act_toInducedAlong, SchemeTorsor.act_prodFst_assoc, ← Category.assoc E'.act,
        act_toInducedAlong, Category.assoc, φ.act_hom, comp_lift_assoc, comp_lift_assoc,
        comp_lift_assoc]
      congr 1
      ext <;> simp [ha])
  have h₁ := ((E'.isPullback_prodFst L).map (Over.forget _)).flip
  have : Flat (E'.prodFst L).left := MorphismProperty.of_isPullback h₁ L.flat
  have : Surjective (E'.prodFst L).left := MorphismProperty.of_isPullback h₁ L.surjective
  have : LocallyOfFinitePresentation (E'.prodFst L).left :=
    MorphismProperty.of_isPullback h₁ L.locallyOfFinitePresentation
  have : Epi (E'.prodFst L) := Over.epi_of_epi_left _
  refine ⟨e, SatakeTheory.Tori.mapOver_ext_of_induced j ?_⟩
  rw [toInducedAlong_inducedMapOver, ← cancel_epi (E'.prodFst L), reassoc_of% he, ha]

section Restriction

variable {Y₀ V V' : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P Y₀} {v : V ⟶ Y}
  {v' : V' ⟶ Y'} {g : V' ⟶ V} {w : g ≫ v = v' ≫ q} {p : V ⟶ Y₀} {p' : V' ⟶ Y₀}
  {m : MapOver p (E.pullback v) F} {m' : MapOver p' (E'.pullback v') F}

/-- **A map of induced torsors** that respects a map to another torsor, on a part where a section is
invertible, comes from a map of the torsors. -/
theorem exists_inducedMapOver_restrict (φ : MapOver q (inducedAlong j E') (inducedAlong j E))
    (hp : g ≫ p = p')
    (h : (φ.restrict g w).hom ≫ (inducedRestriction j m).hom = (inducedRestriction j m').hom)
    {L : SchemeTorsor (lineUnits k) Y'} {s : SectionOfLine L}
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left))
    (hv : ∀ {T : Over (Spec (CommRingCat.of k))} (l : T ⟶ L.tot) (u : T ⟶ lineUnits k),
      l ≫ s.toFun = u ≫ lineUnitsInclusion k → ∃ a, a ≫ v' = l ≫ L.proj) :
    ∃ e : MapOver q E' E, inducedMapOver j e = φ ∧ (e.restrict g w).hom ≫ m.hom = m'.hom := by
  have hφ : (φ.restrict g w).hom ≫ (inducedAlong j E).pullbackFst v =
    (inducedAlong j E').pullbackFst v' ≫ φ.hom := MapOver.restrict_hom_fst _ _ w
  have hφ' : (φ.restrict g w).hom ≫ ((inducedAlong j E).pullback v).proj =
    ((inducedAlong j E').pullback v').proj ≫ g := (φ.restrict g w).isPullback.w
  obtain ⟨e, he⟩ := exists_inducedMapOver_eq j φ hs fun {T} x l u hx hl => by
    obtain ⟨a, ha⟩ := hv l u hl
    let x₁ := (E'.isPullback_pullbackFst v').lift x a (hx.trans ha.symm)
    have h₁ : x₁ ≫ E'.pullbackFst v' = x := IsPullback.lift_fst ..
    have h₂ : x₁ ≫ (E'.pullback v').proj = a := IsPullback.lift_snd ..
    let y₁ := m.isPullback.lift (x₁ ≫ m'.hom) (a ≫ g) (by
      rw [Category.assoc, m'.isPullback.w, reassoc_of% h₂, Category.assoc, hp])
    have h₃ : y₁ ≫ m.hom = x₁ ≫ m'.hom := IsPullback.lift_fst ..
    have h₄ : y₁ ≫ (E.pullback v).proj = a ≫ g := IsPullback.lift_snd ..
    let x₂ := ((inducedAlong j E').isPullback_pullbackFst v').lift (x ≫ toInducedAlong j E') a
      (by rw [Category.assoc, toInducedAlong_proj, hx, ha])
    have h₅ : x₂ ≫ (inducedAlong j E').pullbackFst v' = x ≫ toInducedAlong j E' :=
      IsPullback.lift_fst ..
    have h₆ : x₂ ≫ ((inducedAlong j E').pullback v').proj = a := IsPullback.lift_snd ..
    let y₂ := ((inducedAlong j E).isPullback_pullbackFst v).lift
      (y₁ ≫ E.pullbackFst v ≫ toInducedAlong j E) (a ≫ g) (by
        rw [Category.assoc, Category.assoc, toInducedAlong_proj, E.pullbackFst_proj,
          reassoc_of% h₄, Category.assoc])
    have h₇ : y₂ ≫ (inducedAlong j E).pullbackFst v = y₁ ≫ E.pullbackFst v ≫ toInducedAlong j E :=
      IsPullback.lift_fst ..
    have h₈ : y₂ ≫ ((inducedAlong j E).pullback v).proj = a ≫ g := IsPullback.lift_snd ..
    have key : y₂ = x₂ ≫ (φ.restrict g w).hom := by
      refine (inducedRestriction j m).isPullback.hom_ext ?_ ?_
      · rw [comp_inducedRestriction_hom j m h₇ (h₈.trans h₄.symm), reassoc_of% h₃, Category.assoc,
          h, comp_inducedRestriction_hom j m' (y := x₁) (by rw [h₅, reassoc_of% h₁])
            (h₆.trans h₂.symm)]
      · rw [h₈, Category.assoc, hφ', reassoc_of% h₆]
    refine ⟨y₁ ≫ E.pullbackFst v, ?_⟩
    rw [Category.assoc, ← h₇, key, Category.assoc, hφ, reassoc_of% h₅]
  refine ⟨e, he, ?_⟩
  have := isClosedImmersion_toInducedAlong j F
  have : Mono (toInducedAlong j F) := Over.mono_of_mono_left _
  let κ := ((inducedAlong j E').isPullback_pullbackFst v').lift
    (E'.pullbackFst v' ≫ toInducedAlong j E') (E'.pullback v').proj
      (by rw [Category.assoc, toInducedAlong_proj, E'.pullbackFst_proj])
  have h₁ : κ ≫ (inducedAlong j E').pullbackFst v' = E'.pullbackFst v' ≫ toInducedAlong j E' :=
    IsPullback.lift_fst ..
  have h₂ : κ ≫ ((inducedAlong j E').pullback v').proj = (E'.pullback v').proj :=
    IsPullback.lift_snd ..
  have he₁ : (e.restrict g w).hom ≫ E.pullbackFst v = E'.pullbackFst v' ≫ e.hom :=
    MapOver.restrict_hom_fst _ _ w
  have he₂ := toInducedAlong_inducedMapOver (π := j) e
  rw [he] at he₂
  have h₃ := comp_inducedRestriction_hom j m (y := (e.restrict g w).hom)
    (y' := κ ≫ (φ.restrict g w).hom)
    (by rw [Category.assoc, hφ, reassoc_of% h₁, he₂, reassoc_of% he₁])
    (by rw [Category.assoc, hφ', reassoc_of% h₂, (e.restrict g w).isPullback.w])
  have h₄ := comp_inducedRestriction_hom j m' (y := 𝟙 _) (y' := κ)
    (by rw [h₁, Category.id_comp]) (by rw [h₂, Category.id_comp])
  rw [← cancel_mono (toInducedAlong j F), Category.assoc, ← h₃, Category.assoc, h, h₄,
    Category.id_comp]

end Restriction

end Induced

section Pushes

variable {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [IsAffineHom P.hom] {c : Contraction P} {Y Y' Y₀ V V' : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor P Y}
  {L' : SchemeTorsor (lineUnits k) Y'} {s' : SectionOfLine L'} {E' : SchemeTorsor P Y'}
  {q : Y ⟶ Y₀} {q' : Y' ⟶ Y₀} {F : SchemeTorsor P Y₀} {m : PushMap c s E q F}
  {m' : PushMap c s' E' q' F} {f : Y' ⟶ Y} {e : MapOver f E' E} {l : MapOver f L' L}
  {v : V ⟶ Y} {v' : V' ⟶ Y'} {g : V' ⟶ V} {a : MapOver v (F.pullback (v ≫ q)) E}
  {a' : MapOver v' (F.pullback (v' ≫ q')) E'}

/-- **A map of bundles respects the pushes** if it does so where the section is invertible. -/
theorem PushMap.IsOffMap.pairs_comp_hom (ha : m.IsOffMap v a) (ha' : m'.IsOffMap v' a')
    (hl : l.hom ≫ s.toFun = s'.toFun) (hg : g ≫ v = v' ≫ f) (hq : f ≫ q = q')
    (hs : ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k)
    (h : (e.restrict g hg).hom ≫
        (a.lift (.ofPullback E v) (𝟙 V) (Category.id_comp _)).hom ≫ F.pullbackFst _ =
      (a'.lift (.ofPullback E' v') (𝟙 V') (Category.id_comp _)).hom ≫ F.pullbackFst _)
    (hs' : HasRegularEquations ((lineZero k).comap s'.toFun.left))
    (hv : ∀ {T : Over (Spec (CommRingCat.of k))} (l : T ⟶ L'.tot) (u : T ⟶ lineUnits k),
      l ≫ s'.toFun = u ≫ lineUnitsInclusion k → ∃ a, a ≫ v' = l ≫ L'.proj) :
    pairs e.isPullback.w l ≫ m.hom = m'.hom := by
  let b := a.lift (.ofPullback E v) (𝟙 V) (Category.id_comp _)
  let b' := a'.lift (.ofPullback E' v') (𝟙 V') (Category.id_comp _)
  have hb : b.hom ≫ a.hom = E.pullbackFst v := MapOver.lift_hom_fst ..
  have hb' : b'.hom ≫ a'.hom = E'.pullbackFst v' := MapOver.lift_hom_fst ..
  have hgq : g ≫ v ≫ q = v' ≫ q' := by rw [reassoc_of% hg, hq]
  let o := (MapOver.ofPullback F (v ≫ q)).lift (.ofPullback F (v' ≫ q')) g hgq
  have ho : o.hom ≫ F.pullbackFst _ = F.pullbackFst _ := MapOver.lift_hom_fst _ _ _ hgq
  have key : (e.restrict g hg).hom ≫ b.hom = b'.hom ≫ o.hom := by
    refine (F.isPullback_pullbackFst (v ≫ q)).hom_ext ?_ ?_
    · rw [Category.assoc, h, Category.assoc, ho]
    · rw [Category.assoc, b.isPullback.w, Category.comp_id, (e.restrict g hg).isPullback.w,
        Category.assoc, o.isPullback.w, reassoc_of% b'.isPullback.w]
  have : IsIso b'.hom := b'.isIso_hom
  have he : a'.hom ≫ e.hom = o.hom ≫ a.hom := by
    rw [← cancel_epi b'.hom, reassoc_of% hb', ← reassoc_of% key, hb]
    exact (MapOver.restrict_hom_fst _ _ hg).symm
  refine (hs'.comap_prodSnd E').torsor_hom_ext (Q := F) ?_ fun {T} y u hy => ?_
  · rw [Category.assoc, m.hom_proj, m'.hom_proj, ← hq, ← Category.assoc, pairs_proj, Category.assoc]
  · obtain ⟨r, hr⟩ := hv (y ≫ E'.prodSnd L') u (by rw [Category.assoc, hy])
    refine ha.comp_pairs hg hl hs ha' ho he (r := r) ?_
    rw [hr, Category.assoc, ← (E'.isPullback_prodFst L').w]
    rfl

end Pushes

end MainEquivalence

end
