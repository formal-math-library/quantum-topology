import Canon.Lemmas.MainEquivalence.Doubled.ImageMaps

/-!
# Maps to direct images and equivalences

An inverse image functor `D` with the direct image `R` and functors `q` with `q ⋙ D ≅ 𝟭` carry over
along equivalences. So do the maps `q N ⟶ R N`.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_homEquiv`: direct images carry over.
* `SatakeTheory.MainEquivalence.exists_toImage_comp_iso`: the maps carry over.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {𝒞 𝒞₀ 𝒯 𝒯₀ : Type*} [Category* 𝒞] [Category* 𝒞₀] [Category* 𝒯] [Category* 𝒯₀]
  {Q : 𝒞 ⥤ 𝒯} {Q₀ : 𝒞₀ ⥤ 𝒯₀} {D : 𝒞 ⥤ 𝒞₀} {D' : 𝒯 ⥤ 𝒯₀} (s : Q ⋙ D' ≅ D ⋙ Q₀) {R : 𝒞₀ ⥤ 𝒞}
  (a : D ⊣ R) {R' : 𝒯₀ ⥤ 𝒯} (a' : D' ⊣ R') {q q₁ q₂ : 𝒞₀ ⥤ 𝒞} {p p₁ p₂ : 𝒯₀ ⥤ 𝒯}

/-- Direct images carry over along equivalences, with the maps that belong to maps of inverse
images. -/
theorem exists_iso_homEquiv [Q.IsEquivalence] [Q₀.IsEquivalence] {N₀ : 𝒞₀} {N : 𝒯₀}
    (n : Q₀.obj N₀ ≅ N) : ∃ r : Q.obj (R.obj N₀) ≅ R'.obj N, ∀ (M : 𝒞) (f : D.obj M ⟶ N₀),
      Q.map (a.homEquiv M N₀ f) ≫ r.hom = a'.homEquiv _ _ (s.hom.app M ≫ Q₀.map f ≫ n.hom) := by
  let r : Q.obj (R.obj N₀) ⟶ R'.obj N :=
    a'.homEquiv _ _ (s.hom.app (R.obj N₀) ≫ Q₀.map (a.counit.app N₀) ≫ n.hom)
  have h (M : 𝒞) (f : D.obj M ⟶ N₀) :
      Q.map (a.homEquiv M N₀ f) ≫ r = a'.homEquiv _ _ (s.hom.app M ≫ Q₀.map f ≫ n.hom) := by
    have hf : D.map (a.homEquiv M N₀ f) ≫ a.counit.app N₀ = f :=
      (a.homEquiv_counit _ _ _).symm.trans ((a.homEquiv M N₀).symm_apply_apply f)
    rw [← a'.homEquiv_naturality_left]
    refine congrArg _ ((s.hom.naturality_assoc _ _).trans (congrArg (s.hom.app M ≫ ·) ?_))
    exact (Q₀.map_comp_assoc _ _ _).symm.trans (congrArg (Q₀.map · ≫ n.hom) hf)
  have : IsIso r := by
    refine (isIso_iff_yoneda_map_bijective r).2 fun T => ?_
    let e := (Q.objObjPreimageIso T).symm
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨f, hf⟩ := Q.map_surjective (e.inv ≫ x)
      obtain ⟨g, hg⟩ := Q.map_surjective (e.inv ≫ y)
      obtain ⟨f, rfl⟩ := (a.homEquiv _ _).surjective f
      obtain ⟨g, rfl⟩ := (a.homEquiv _ _).surjective g
      have hfg : Q.map (a.homEquiv _ _ f) ≫ r = Q.map (a.homEquiv _ _ g) ≫ r := by
        simpa [hf, hg] using hxy
      simp only [h, EmbeddingLike.apply_eq_iff_eq, cancel_epi, cancel_mono] at hfg
      rw [← cancel_epi e.inv, ← hf, ← hg, Q₀.map_injective hfg]
    · obtain ⟨z, hz⟩ := (a'.homEquiv _ _).surjective (e.inv ≫ y)
      obtain ⟨f, hf⟩ := Q₀.map_surjective (s.inv.app _ ≫ z ≫ n.inv)
      refine ⟨e.hom ≫ Q.map (a.homEquiv _ _ f), ?_⟩
      simp [h, hf, hz]
  exact ⟨asIso r, h⟩

/-- Functors `q` with `q ⋙ D ≅ 𝟭` carry over along equivalences. -/
theorem exists_iso_id_app_eq [Q₀.IsEquivalence] (t : Q₀ ⋙ p ≅ q ⋙ Q) (i : q ⋙ D ≅ 𝟭 _) :
    ∃ j : p ⋙ D' ≅ 𝟭 _, ∀ N₀ : 𝒞₀, j.hom.app (Q₀.obj N₀) =
      D'.map (t.hom.app N₀) ≫ s.hom.app (q.obj N₀) ≫ Q₀.map (i.hom.app N₀) := by
  let w := (Functor.whiskeringLeft 𝒞₀ 𝒯₀ 𝒯₀).obj Q₀
  let b : w.obj (p ⋙ D') ≅ w.obj (𝟭 _) := Functor.isoWhiskerRight t D' ≪≫
    Functor.isoWhiskerLeft q s ≪≫ Functor.isoWhiskerRight i Q₀
  exact ⟨w.preimageIso b, fun N₀ => congrArg (fun f => f.app N₀) (w.map_preimage b.hom)⟩

theorem comp_toImage_eq (t : Q₀ ⋙ p ≅ q ⋙ Q) (i : q ⋙ D ≅ 𝟭 _) {j : p ⋙ D' ≅ 𝟭 _} {N₀ : 𝒞₀}
    {N : 𝒯₀} (n : Q₀.obj N₀ ≅ N) (hj : j.hom.app (Q₀.obj N₀) =
      D'.map (t.hom.app N₀) ≫ s.hom.app (q.obj N₀) ≫ Q₀.map (i.hom.app N₀))
    {r : Q.obj (R.obj N₀) ⟶ R'.obj N} (hr : ∀ f : D.obj (q.obj N₀) ⟶ N₀,
      Q.map (a.homEquiv _ N₀ f) ≫ r = a'.homEquiv _ _ (s.hom.app _ ≫ Q₀.map f ≫ n.hom)) :
    (t.inv.app N₀ ≫ p.map n.hom) ≫ toImage a' j (𝟙 N) = Q.map (toImage a i (𝟙 N₀)) ≫ r := by
  have ht : D'.map (t.inv.app N₀) ≫ D'.map (t.hom.app N₀) = 𝟙 _ :=
    (D'.map_comp _ _).symm.trans ((congrArg D'.map (t.inv_hom_id_app N₀)).trans (D'.map_id _))
  have hi : toImage a i (𝟙 N₀) = a.homEquiv _ N₀ (i.hom.app N₀) :=
    congrArg _ (Category.comp_id _)
  refine (Category.assoc _ _ _).trans (((congrArg (t.inv.app N₀ ≫ ·)
    (map_comp_toImage_id a' j n.hom)).trans ((a'.homEquiv_naturality_left _ _).symm.trans
      (congrArg _ ?_))).trans ((congrArg (Q.map · ≫ r) hi).trans (hr _)).symm)
  rw [hj]
  simpa using congrArg (· ≫ s.hom.app (q.obj N₀) ≫ Q₀.map (i.hom.app N₀) ≫ n.hom) ht

include s in
/-- **Maps to direct images** carry over along equivalences. -/
theorem exists_toImage_comp_iso [Q.IsEquivalence] [Q₀.IsEquivalence] (s₁ : Q₀ ⋙ p₁ ≅ q₁ ⋙ Q)
    (s₂ : Q₀ ⋙ p₂ ≅ q₂ ⋙ Q) (i₁ : q₁ ⋙ D ≅ 𝟭 _) (i₂ : q₂ ⋙ D ≅ 𝟭 _) :
    ∃ (j₁ : p₁ ⋙ D' ≅ 𝟭 _) (j₂ : p₂ ⋙ D' ≅ 𝟭 _), ∀ (N : 𝒯₀) (N₀ : 𝒞₀) (_ : Q₀.obj N₀ ≅ N),
      ∃ (b₁ : Q.obj (q₁.obj N₀) ≅ p₁.obj N) (b₂ : Q.obj (q₂.obj N₀) ≅ p₂.obj N)
        (r : Q.obj (R.obj N₀) ≅ R'.obj N),
        b₁.hom ≫ toImage a' j₁ (𝟙 N) = Q.map (toImage a i₁ (𝟙 N₀)) ≫ r.hom ∧
          b₂.hom ≫ toImage a' j₂ (𝟙 N) = Q.map (toImage a i₂ (𝟙 N₀)) ≫ r.hom := by
  obtain ⟨j₁, h₁⟩ := exists_iso_id_app_eq s s₁ i₁
  obtain ⟨j₂, h₂⟩ := exists_iso_id_app_eq s s₂ i₂
  refine ⟨j₁, j₂, fun N N₀ n => ?_⟩
  obtain ⟨r, hr⟩ := exists_iso_homEquiv s a a' n
  exact ⟨(s₁.symm.app N₀).trans (p₁.mapIso n), (s₂.symm.app N₀).trans (p₂.mapIso n), r,
    comp_toImage_eq s a a' s₁ i₁ n (h₁ N₀) (hr _), comp_toImage_eq s a a' s₂ i₂ n (h₂ N₀) (hr _)⟩

end SatakeTheory.MainEquivalence

end
