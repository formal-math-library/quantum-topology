import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PartDirectImages

/-!
# Direct images that are seen on a part of an atlas

Let `P ⟶ D` be a map of prestacks with an atlas `A × D ⟶ P` on which sheaves are seen fully
faithfully.  An arrow to a sheaf on `P` is a direct image if this is so for its part over `T ⟶ D`,
and if over the atlas the part is cut out of a family of larger ones.

## Main results

* `SatakeTheory.MainEquivalence.isDirectImage_restrictImage_iff`: direct images are seen on an atlas.
* `SatakeTheory.MainEquivalence.isDirectImage_of_atlas`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Squares

variable {B C D P S T W AD AW AT : Type*} [Category* B] [Category* C] [Category* D] [Category* P]
  [Category* S] [Category* T] [Category* W] [Category* AD] [Category* AW] [Category* AT]

/-- Universal arrows for equal functors. -/
theorem isUniversalArrowTo_comp_eqToHom {F G : C ⥤ D} (e : F = G) {M : D} {N : C}
    {t : M ⟶ F.obj N} (ht : F.IsUniversalArrowTo t) (h : F.obj N = G.obj N) :
    G.IsUniversalArrowTo (t ≫ eqToHom h) := by
  subst e
  simpa using ht

/-- A square of arrows between values of functors that commutes for `c` and `a` commutes after `b'`,
in terms of functors with equal composites. -/
theorem map_comp_map_eq {r : D ⥤ P} {p : B ⥤ P} {l : B ⥤ C} {π : D ⥤ T} {a : P ⥤ S} {c : T ⥤ S}
    {κ : C ⥤ S} {b : P ⥤ AD} {b' : S ⥤ AT} {g : C ⥤ AW} {s : T ⥤ AT} {m : AD ⥤ AW} {n : AW ⥤ AT}
    {κ' g' : C ⥤ AT} {ρ : D ⥤ W} {j : W ⥤ T} {sW : W ⥤ AW} {sD : D ⥤ AD} {q : B ⥤ AD}
    (hs : s = c ⋙ b') (hκ : κ' = κ ⋙ b') (hg : g' = g ⋙ n) (hb : b ⋙ m ⋙ n = a ⋙ b') {F : B}
    {N : C} {Z : T} {Z' : D} {u : N ⟶ l.obj F} {t : Z ⟶ π.obj Z'} {ε : c.obj Z ⟶ κ.obj N}
    {ε' : r.obj Z' ⟶ p.obj F} {x₁ : c.obj (π.obj Z') = a.obj (r.obj Z')}
    {x₂ : κ.obj (l.obj F) = a.obj (p.obj F)}
    (h : c.map t ≫ eqToHom x₁ ≫ a.map ε' = ε ≫ κ.map u ≫ eqToHom x₂) (i : κ' ≅ g')
    {x₃ : κ'.obj (l.obj F) = g'.obj (l.obj F)} (hi : i.hom.app (l.obj F) = eqToHom x₃)
    {y₁ : π.obj Z' = j.obj (ρ.obj Z')} {y₂ : s.obj (j.obj (ρ.obj Z')) = n.obj (sW.obj (ρ.obj Z'))}
    {y₃ : sW.obj (ρ.obj Z') = m.obj (sD.obj Z')} {y₄ : sD.obj Z' = b.obj (r.obj Z')}
    {y₅ : b.obj (p.obj F) = q.obj F} {y₆ : s.obj Z = b'.obj (c.obj Z)}
    {y₇ : b'.obj (κ.obj N) = κ'.obj N} {y₈ : g'.obj N = n.obj (g.obj N)}
    {y₉ : g.obj (l.obj F) = m.obj (q.obj F)} :
    s.map (t ≫ eqToHom y₁) ≫ eqToHom y₂ ≫ n.map (eqToHom y₃ ≫ m.map
      ((eqToHom y₄ ≫ b.map ε') ≫ eqToHom y₅)) = (((eqToHom y₆ ≫ b'.map ε) ≫ eqToHom y₇) ≫
        i.hom.app N ≫ eqToHom y₈) ≫ n.map (g.map u ≫ eqToHom y₉) := by
  subst hs hκ hg
  have h₁ := congrArg b'.map h
  have h₂ := i.hom.naturality u
  have h₃ := Functor.congr_hom hb ε'
  rw [hi] at h₂
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₂ h₃ ⊢
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, h₃, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp] at h₁ h₂ ⊢
  have h₄ := congrArg (· ≫ eqToHom ((Functor.congr_obj hb (p.obj F)).symm.trans
    (congrArg (fun x => n.obj (m.obj x)) y₅))) h₁
  simp only [Category.assoc, eqToHom_trans] at h₄
  rw [← reassoc_of% h₂, eqToHom_trans]
  exact h₄

end Squares

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images of arrows along a composite. -/
theorem colourPullback_map_of_comp {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) {M N : sheafColours Z} (a : M ⟶ N) :
    (colourPullback h).map a = eqToHom (colourPullback_obj_of_comp w M) ≫
      (colourPullback f).map ((colourPullback g).map a) ≫
        eqToHom (colourPullback_obj_of_comp w N).symm := by
  subst w
  exact Functor.congr_hom (colourPullback_comp (rfl : f ≫ g = _)) a

/-- **Direct images are seen on an atlas**, if sheaves are. -/
theorem isDirectImage_restrictImage_iff {X' X Y : Prestack k} {b : X' ⟶ X} {r : X ⟶ Y} {q : X' ⟶ Y}
    (w : b ≫ r = q) [(colourPullback b).Full] [(colourPullback b).Faithful] {M : sheafColours Y}
    {R : sheafColours X} {a : (colourPullback r).obj M ⟶ R} :
    IsDirectImage q (restrictImage w a) ↔ IsDirectImage r a := by
  refine forall_congr' fun N => ?_
  let i : ((colourPullback r).obj N ⟶ R) ≃ ((colourPullback q).obj N ⟶ (colourPullback b).obj R) :=
    (Functor.FullyFaithful.ofFullyFaithful (colourPullback b)).homEquiv.trans
      ((eqToIso (colourPullback_obj_of_comp w N)).homFromEquiv.symm)
  refine Iff.trans (Eq.to_iff (congrArg Function.Bijective (funext fun φ => ?_)))
    (Function.Bijective.of_comp_iff' i.bijective _)
  simp [i, restrictImage, colourPullback_map_of_comp w]

section Restrictions

variable {B C D P S T W AD AW AT : Prestack k} {r : P ⟶ D} {p : P ⟶ B} {last : C ⟶ B} {ρ : W ⟶ D}
  {j : T ⟶ W} {a : S ⟶ P} {c : S ⟶ T} (w : a ≫ r = c ≫ j ≫ ρ) {κ : S ⟶ C} (wκ : κ ≫ last = a ≫ p)
  {F : sheafColours B} {N : sheafColours C} {u : N ⟶ (colourPullback last).obj F}
  {Z : sheafColours T} {Z' : sheafColours D} {t : Z ⟶ (colourPullback (j ≫ ρ)).obj Z'}
  {ε : (colourPullback c).obj Z ⟶ (colourPullback κ).obj N}
  {ε' : (colourPullback r).obj Z' ⟶ (colourPullback p).obj F}
  (h : (colourPullback c).map t ≫ pullImage w ε' =
    ε ≫ (colourPullback κ).map u ≫ eqToHom (colourPullback_obj_eq wκ F))

include h

/-- A square of arrows to pullbacks restricts to an atlas. -/
theorem map_comp_pullImage_pullImage {b : AD ⟶ P} {sD : AD ⟶ D} (wb : b ≫ r = sD) {b' : AT ⟶ S}
    {sT : AT ⟶ T} (wb' : b' ≫ c = sT) {g : AW ⟶ C} {sW : AW ⟶ W} {m : AW ⟶ AD} {n : AT ⟶ AW}
    (w₁ : n ≫ sW = sT ≫ j) (w₂ : m ≫ sD = sW ≫ ρ) (wb'' : b' ≫ a = n ≫ m ≫ b)
    (wg : g ≫ last = m ≫ b ≫ p) (i : colourPullback (b' ≫ κ) ≅ colourPullback (n ≫ g)) {e}
    (hi : i.hom.app ((colourPullback last).obj F) = eqToHom e) :
    (colourPullback sT).map (t ≫ eqToHom (colourPullback_obj_of_comp rfl Z')) ≫
      pullImage w₁ (pullImage w₂ (restrictImage wb ε' ≫
        eqToHom (colourPullback_obj_of_comp (rfl : b ≫ p = _) F).symm)) =
      ((restrictImage wb' ε ≫ eqToHom (colourPullback_obj_of_comp rfl N).symm) ≫ i.hom.app N ≫
        eqToHom (colourPullback_obj_of_comp rfl N)) ≫ (colourPullback n).map
          ((colourPullback g).map u ≫ eqToHom (colourPullback_obj_eq wg F)) := by
  have hb : colourPullback b ⋙ colourPullback m ⋙ colourPullback n =
      colourPullback a ⋙ colourPullback b' := by
    rw [← colourPullback_comp wb'', colourPullback_comp (rfl : n ≫ _ = _),
      colourPullback_comp (rfl : m ≫ _ = _)]
    rfl
  have x {X Y X' Y' : Prestack k} {p : X ⟶ Y} {u : X' ⟶ X} {p' : X' ⟶ Y'} {v : Y' ⟶ Y}
    (w : u ≫ p = p' ≫ v) (M : sheafColours Y) : (colourPullback p').obj ((colourPullback v).obj M) =
      (colourPullback u).obj ((colourPullback p).obj M) := (colourPullback_obj_eq w M).symm
  have key := map_comp_map_eq (r := colourPullback r) (p := colourPullback p)
    (l := colourPullback last) (π := colourPullback (j ≫ ρ)) (ρ := colourPullback ρ)
    (j := colourPullback j) (sW := colourPullback sW) (sD := colourPullback sD)
    (q := colourPullback (b ≫ p)) (colourPullback_comp wb')
    (colourPullback_comp (rfl : b' ≫ κ = _)) (colourPullback_comp (rfl : n ≫ g = _)) hb
    (x₁ := x w Z') h i hi
    (y₁ := colourPullback_obj_of_comp rfl Z') (y₂ := x w₁ _) (y₃ := x w₂ _)
    (y₄ := colourPullback_obj_of_comp wb _) (y₅ := (colourPullback_obj_of_comp rfl F).symm)
    (y₆ := colourPullback_obj_of_comp wb' _) (y₇ := (colourPullback_obj_of_comp rfl N).symm)
    (y₈ := colourPullback_obj_of_comp rfl N) (y₉ := colourPullback_obj_eq wg F)
  refine Eq.trans ?_ (key.trans ?_)
  · exact congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg _ (congrArg₂ _ rfl (congrArg _ rfl))))
  · rfl

end Restrictions

variable [SSet.Quasicategory (DGAlgebra k)]

/-- **Direct images that are seen on a part of an atlas.** -/
theorem isDirectImage_of_atlas {A B C D P S T W Y : Prestack k} {r : P ⟶ D} {p : P ⟶ B}
    {last : C ⟶ B} {π : T ⟶ D} (hπ : IsUniversallyLeftAdjointable π) {a : S ⟶ P} {c : S ⟶ T}
    (w : a ≫ r = c ≫ π) {κ : S ⟶ C} (wκ : κ ≫ last = a ≫ p) {F : sheafColours B}
    {N : sheafColours C} {u : N ⟶ (colourPullback last).obj F} {Z : sheafColours T}
    {Z' : sheafColours D} {t : Z ⟶ (colourPullback π).obj Z'}
    (ht : (colourPullback π).IsUniversalArrowTo t)
    {ε : (colourPullback c).obj Z ⟶ (colourPullback κ).obj N} (hε : IsDirectImage c ε)
    {ε' : (colourPullback r).obj Z' ⟶ (colourPullback p).obj F}
    (h : (colourPullback c).map t ≫ pullImage w ε' =
      ε ≫ (colourPullback κ).map u ≫ eqToHom (colourPullback_obj_eq wκ F))
    {y : Y ⟶ A} (hy : IsPerfectCover y)
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) {b : prod A D ⟶ P} (wb : b ≫ r = prod.snd A D)
    [(colourPullback b).Full] [(colourPullback b).Faithful] {b' : prod A T ⟶ S}
    (wb' : b' ≫ c = prod.snd A T) (wb'' : b' ≫ a = prod.map (𝟙 A) π ≫ b)
    [(colourPullback b').Full] [(colourPullback b').Faithful] {ρ : W ⟶ D}
    (hρ : IsUniversallyLeftAdjointable ρ) {j : T ⟶ W} (wj : j ≫ ρ = π) {g : prod A W ⟶ C}
    (wg : g ≫ last = prod.map (𝟙 A) ρ ≫ b ≫ p)
    (hu : (colourPullback (prod.map (𝟙 A) ρ)).IsUniversalArrowTo
      ((colourPullback g).map u ≫ eqToHom (colourPullback_obj_eq wg F)))
    (i : colourPullback (b' ≫ κ) ≅ colourPullback (prod.map (𝟙 A) j ≫ g))
    (hi : ∃ e, i.hom.app ((colourPullback last).obj F) = eqToHom e)
    (hN : ∀ {R : sheafColours W} {a : (colourPullback (prod.snd A W)).obj R ⟶
      (colourPullback g).obj N}, IsDirectImage _ a →
        (colourPullback j).IsUniversalArrowTo (𝟙 ((colourPullback j).obj R))) :
    IsDirectImage r ε' := by
  subst wj
  obtain ⟨e, hi⟩ := hi
  have w₁ : b' ≫ a = prod.map (𝟙 A) j ≫ prod.map (𝟙 A) ρ ≫ b := by
    rw [wb'', ← prod.map_id_comp, Category.assoc]
  have h₁ := isDirectImage_of_part hy hA hρ hπ hu hN
    (isUniversalArrowTo_comp_eqToHom (colourPullback_comp (rfl : j ≫ ρ = _)) ht
      (colourPullback_obj_of_comp rfl Z'))
    (by simpa using (((isDirectImage_restrictImage_iff wb').2 hε).comp_iso
        (eqToIso (colourPullback_obj_of_comp rfl N).symm)).comp_iso
          (i.app N ≪≫ eqToIso (colourPullback_obj_of_comp rfl N)))
    (map_comp_pullImage_pullImage w wκ h wb wb' (prod.map_snd _ _) (prod.map_snd _ _) w₁ wg i hi)
  refine (isDirectImage_restrictImage_iff wb).1 ?_
  simpa using h₁.comp_iso (eqToIso (colourPullback_obj_of_comp rfl F))

end SatakeTheory.MainEquivalence
