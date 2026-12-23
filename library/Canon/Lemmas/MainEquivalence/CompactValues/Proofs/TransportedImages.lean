import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.SheafVectors
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedUnits
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AtlasDirectImages

/-!
# Transport along paths

Maps of prestacks `a` and `b` that agree after an equivalence `c` have isomorphic inverse images, as
monoidal functors.  Let `D` be the paths of `Y`, with constant paths `c : Y ⟶ D`, ends
`e : D ⟶ T` and second end `s : D ⟶ Y`, where `d = c ≫ e : Y ⟶ T` is the diagonal.  Then functions
along `d` are functions along `e` and change base along it, and vectors are transported along paths.

## Main results

* `SatakeTheory.MainEquivalence.exists_colourPullback_iso_of_comp_eq`: isomorphic inverse images.
* `SatakeTheory.MainEquivalence.IsDirectImage.exists_transport`: functions along the ends.
* `SatakeTheory.MainEquivalence.exists_restrictSheafVector_comp_eq`: transport of vectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- **Monoidal isomorphisms descend along fully faithful monoidal functors.** -/
theorem exists_monoidalIso_of_comp {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] [Category* E] [MonoidalCategory E] {A B : C ⥤ D} [A.Monoidal] [B.Monoidal]
    (F : D ⥤ E) [F.Monoidal] [F.Full] [F.Faithful] (e : A ⋙ F ≅ B ⋙ F)
    [NatTrans.IsMonoidal e.hom] :
    ∃ i : A ≅ B, NatTrans.IsMonoidal i.hom ∧ ∀ N, F.map (i.hom.app N) = e.hom.app N := by
  have hi (N : C) : F.map (F.preimage (e.hom.app N)) = e.hom.app N := F.map_preimage _
  refine ⟨NatIso.ofComponents (fun N => F.preimageIso (e.app N)) fun {N N'} f =>
    F.map_injective ?_, ⟨F.map_injective ?_, fun N N' => F.map_injective ?_⟩, hi⟩
  · simpa [hi] using e.hom.naturality f
  · have h := NatTrans.IsMonoidal.unit (τ := e.hom)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc] at h
    rw [← cancel_epi (ε F), F.map_comp]
    exact (congrArg (fun t => ε F ≫ F.map (ε A) ≫ t) (hi _)).trans h
  · have h := NatTrans.IsMonoidal.tensor (τ := e.hom) N N'
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc] at h
    rw [← cancel_epi (μ F _ _), F.map_comp, F.map_comp]
    refine (congrArg (fun t => μ F _ _ ≫ F.map (μ A N N') ≫ t) (hi _)).trans (h.trans ?_)
    rw [← μ_natural_assoc]
    exact congrArg₂ (fun s t => (s ⊗ₘ t) ≫ μ F _ _ ≫ F.map (μ B N N')) (hi N).symm (hi N').symm

variable {k : Type u} [Field k] [CharZero k] {Y D T W R E B : Prestack k} {c : Y ⟶ D} {s : D ⟶ Y}
  {d : Y ⟶ T} {e : D ⟶ T} {P : R ⟶ D} {q : R ⟶ Y} {ρ : R ⟶ W} {w : W ⟶ T} {τ : T ⟶ Y} {κ : B ⟶ E}
  {ψ : E ⟶ B} {a : B ⟶ Y} {r : E ⟶ Y} {p : E ⟶ D} {F : R ⟶ E} {b : R ⟶ B}

/-- **Pullbacks along maps that agree after an equivalence** are isomorphic. -/
theorem exists_colourPullback_iso_of_comp_eq {Z : Prestack k} (hc : IsPointwiseEquivalence c)
    {a b : D ⟶ Z} (h : c ≫ a = c ≫ b) :
    ∃ i : colourPullback a ≅ colourPullback b, NatTrans.IsMonoidal i.hom ∧
      ∀ N, ∃ h, (colourPullback c).map (i.hom.app N) = eqToHom h := by
  have := Tori.isEquivalence_colourPullback hc
  obtain ⟨e, he, happ⟩ := exists_colourPullback_square h
  obtain ⟨i, hi, hi'⟩ := exists_monoidalIso_of_comp (colourPullback c) e
  exact ⟨i, hi, fun N => ⟨_, (hi' N).trans (happ N)⟩⟩

variable {i : colourPullback (s ≫ d) ≅ colourPullback e}

section

variable (hi : ∀ N, ∃ h, (colourPullback c).map (i.hom.app N) = eqToHom h)

include hi

/-- The isomorphism is the identity on sheaves that both maps pull back alike. -/
theorem exists_hom_app_eq_eqToHom (hc : IsPointwiseEquivalence c) {Z : Prestack k} {t : T ⟶ Z}
    (h : (s ≫ d) ≫ t = e ≫ t) (N : sheafColours Z) :
    ∃ h, i.hom.app ((colourPullback t).obj N) = eqToHom h := by
  have := Tori.isEquivalence_colourPullback hc
  obtain ⟨_, h'⟩ := hi ((colourPullback t).obj N)
  exact ⟨colourPullback_obj_eq h N,
    (colourPullback c).map_injective (h'.trans (eqToHom_map _ _).symm)⟩

/-- **Functions along the diagonal are functions along the ends.** -/
theorem IsDirectImage.of_isPointwiseEquivalence (hc : IsPointwiseEquivalence c) (hs : c ≫ s = 𝟙 Y)
    (he : c ≫ e = d) {A : sheafColours T} {β : (colourPullback d).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage d β) :
    IsDirectImage e (i.inv.app A ≫ eqToHom (colourPullback_obj_of_comp rfl A) ≫
      (colourPullback s).map β ≫ η (colourPullback s)) := by
  have := Tori.isEquivalence_colourPullback hc
  refine (isDirectImage_restrictImage_iff he).1 ?_
  obtain ⟨j, hj, hj'⟩ := exists_colourPullback_id hs
  obtain ⟨h₁, h₂⟩ := hi A
  have hi' : (colourPullback c).map (i.inv.app A) = eqToHom h₁.symm := by
    rw [← cancel_epi ((colourPullback c).map (i.hom.app A)), ← Functor.map_comp,
      Iso.hom_inv_id_app, h₂, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  have hη : (colourPullback c).map (η (colourPullback s)) ≫ η (colourPullback c) =
      j.hom.app (𝟙_ _) := by
    have h := NatTrans.IsMonoidal.unit (τ := j.hom)
    rw [Functor.LaxMonoidal.comp_ε] at h
    rw [← cancel_epi (ε (colourPullback c) ≫ (colourPullback c).map (ε (colourPullback s)))]
    refine Eq.trans ?_ h.symm
    simp
  refine Eq.mp (congrArg (IsDirectImage d) ?_)
    (hβ.comp_iso (Functor.Monoidal.εIso (colourPullback c)))
  rw [Functor.Monoidal.εIso_hom, ← cancel_mono (η (colourPullback c))]
  simp only [restrictImage, Functor.map_comp, eqToHom_map, hi', Category.assoc, eqToHom_trans_assoc,
    hη, Functor.Monoidal.ε_η, Category.comp_id]
  refine Eq.symm ((congrArg (eqToHom _ ≫ ·) (j.hom.naturality β)).trans ?_)
  rw [hj', eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end

/-- The counit of the inverse image along a composite. -/
theorem map_η_comp_η (h : P ≫ s = q) {A : sheafColours Y} (β : A ⟶ 𝟙_ _) :
    (colourPullback P).map ((colourPullback s).map β) ≫ (colourPullback P).map
      (η (colourPullback s)) ≫ η (colourPullback P) =
        eqToHom (colourPullback_obj_of_comp h A).symm ≫ (colourPullback q).map β ≫
          η (colourPullback q) := by
  obtain ⟨j, hj, hj'⟩ := areIdentified_colourPullback h
  have hη : (colourPullback P).map (η (colourPullback s)) ≫ η (colourPullback P) =
      j.hom.app (𝟙_ _) ≫ η (colourPullback q) := by
    have h := NatTrans.IsMonoidal.unit (τ := j.hom)
    rw [Functor.LaxMonoidal.comp_ε] at h
    rw [← cancel_epi (ε (colourPullback P) ≫ (colourPullback P).map (ε (colourPullback s))),
      ← Category.assoc _ (j.hom.app _)]
    refine Eq.trans ?_ (congrArg (· ≫ η (colourPullback q)) h).symm
    simp
  obtain ⟨_, hA⟩ := hj' A
  rw [hη, ← hA]
  exact j.hom.naturality_assoc β (η (colourPullback q))

/-- **Functions along the diagonal change base to paths between points of two families.** -/
theorem IsDirectImage.exists_transport (hq : P ≫ s = q) (hP : P ≫ e = ρ ≫ w)
    (hl : SSet.leftFibrations (Hom.points e)) (ha : IsAffineMorphism (Hom.points e))
    (hsq : IsPullback (Hom.points P) (Hom.points ρ) (Hom.points e) (Hom.points w))
    (i : colourPullback (s ≫ d) ≅ colourPullback e) [NatTrans.IsMonoidal i.hom]
    {A : sheafColours T} {β : (colourPullback d).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage e (i.inv.app A ≫ eqToHom (colourPullback_obj_of_comp rfl A) ≫
      (colourPullback s).map β ≫ η (colourPullback s))) :
    ∃ Θ : colourPullback d ⋙ colourPullback q ≅ colourPullback w ⋙ colourPullback ρ,
      NatTrans.IsMonoidal Θ.hom ∧
      IsDirectImage ρ (Θ.inv.app A ≫ (colourPullback q).map β ≫ η (colourPullback q)) ∧
      ∀ N, ∃ h h', Θ.hom.app N = eqToHom h ≫ (colourPullback P).map (i.hom.app N) ≫ eqToHom h' := by
  obtain ⟨a, _, ha'⟩ := exists_colourPullback_square (φ := q) (ψ := d) (φ' := P) (ψ' := s ≫ d)
    (by rw [← hq, Category.assoc])
  obtain ⟨b, _, hb⟩ := exists_colourPullback_square hP
  have inv {F G : sheafColours T ⥤ sheafColours R} (a : F ≅ G) {N h}
      (ha : a.hom.app N = eqToHom h) : a.inv.app N = eqToHom h.symm := by
    rw [← cancel_epi (a.hom.app N), Iso.hom_inv_id_app, ha, eqToHom_trans, eqToHom_refl]
  refine ⟨a ≪≫ Functor.isoWhiskerRight i (colourPullback P) ≪≫ b, ?_, ?_, fun N => ⟨_, _, Eq.trans
    (b := a.hom.app N ≫ (colourPullback P).map (i.hom.app N) ≫ b.hom.app N) rfl
      (by rw [ha', hb])⟩⟩
  · simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  · refine Eq.mp (congrArg (IsDirectImage ρ) ?_)
      ((IsDirectImage.pullImage_of_isAffineMorphism hP hl ha hsq hβ).comp_iso
        (Functor.Monoidal.εIso (colourPullback P)).symm)
    have hΘ : (a ≪≫ Functor.isoWhiskerRight i (colourPullback P) ≪≫ b).inv.app A =
      (b.inv.app A ≫ (colourPullback P).map (i.inv.app A)) ≫ a.inv.app A := rfl
    have h := map_η_comp_η hq β
    rw [Iso.symm_hom, Functor.Monoidal.εIso_inv, MainEquivalence.pullImage, hΘ, inv a (ha' A),
      inv b (hb A), Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map]
    simp only [Category.assoc]
    rw [h, eqToHom_trans_assoc]

/-- Inverse images of identifications. -/
theorem exists_map_map_eq_eqToHom (hp : κ ≫ p = a ≫ c) {M M' : sheafColours D} {f : M ⟶ M'}
    (hf : ∃ h, (colourPullback c).map f = eqToHom h) :
    ∃ h, (colourPullback κ).map ((colourPullback p).map f) = eqToHom h := by
  obtain ⟨h, hf⟩ := hf
  have h₁ := colourPullback_map_of_comp hp f
  have h₂ := colourPullback_map_of_comp rfl (f := a) (g := c) f
  rw [h₂, hf, eqToHom_map, eqToHom_trans, eqToHom_trans] at h₁
  refine ⟨?_, (cancel_epi (eqToHom (colourPullback_obj_of_comp hp M))).1 ((cancel_mono
    (eqToHom (colourPullback_obj_of_comp hp M').symm)).1 ?_)⟩
  · rw [← colourPullback_obj_of_comp hp M, ← colourPullback_obj_of_comp hp M',
      colourPullback_obj_of_comp rfl, h, ← colourPullback_obj_of_comp rfl]
  · rw [Category.assoc, ← h₁]
    simp

section

variable (hκ : IsPointwiseEquivalence κ) (hψ : κ ≫ ψ = 𝟙 B) (hr : κ ≫ r = a) (hp : κ ≫ p = a ≫ c)
  (hi : ∀ N, ∃ h, (colourPullback c).map (i.hom.app N) = eqToHom h)

include hκ hψ hp hi

/-- **Vectors are transported along paths.** -/
theorem comp_map_eq_restrictSheafVector {N : sheafColours Y}
    (x : 𝟙_ _ ⟶ (colourPullback r).obj N) (h₁ : (colourPullback r).obj N =
      (colourPullback p).obj ((colourPullback (s ≫ d)).obj ((colourPullback τ).obj N)))
    (h₂ : (colourPullback (ψ ≫ a)).obj N =
      (colourPullback p).obj ((colourPullback e).obj ((colourPullback τ).obj N))) :
    x ≫ eqToHom h₁ ≫ (colourPullback p).map (i.hom.app ((colourPullback τ).obj N)) =
      restrictSheafVector (Eq.refl (ψ ≫ a)) (restrictSheafVector hr x) ≫ eqToHom h₂ := by
  have hψa : κ ≫ ψ ≫ a = a := by rw [← Category.assoc, hψ, Category.id_comp]
  have h := (restrictSheafVector_comp hψ (Eq.refl (ψ ≫ a)) hψa (Category.id_comp a)
    (restrictSheafVector hr x)).trans (restrictSheafVector_id _ _)
  refine restrictSheafVector_injective hκ (Eq.refl (κ ≫ p)) ?_
  obtain ⟨_, h'⟩ := exists_map_map_eq_eqToHom hp (hi ((colourPullback τ).obj N))
  generalize restrictSheafVector (Eq.refl (ψ ≫ a)) (restrictSheafVector hr x) = z at h ⊢
  simp only [restrictSheafVector, Functor.map_comp, h', eqToHom_map, Category.assoc,
    eqToHom_trans] at h ⊢
  rw [← cancel_mono (eqToHom (((colourPullback_obj_of_comp rfl _).trans (congrArg
    (colourPullback κ).obj h₂).symm).trans (colourPullback_obj_of_comp hψa N).symm))]
  simpa only [Category.assoc, eqToHom_trans] using h.symm

/-- **Vectors are transported along paths**, in a family. -/
theorem exists_restrictSheafVector_comp_eq (hps : p ≫ s = r) (hτ : d ≫ τ = 𝟙 Y)
    (hpe : p ≫ e ≫ τ = ψ ≫ a) (hFr : F ≫ r = q) (hFp : F ≫ p = P) (hFψ : F ≫ ψ = b)
    {Θ : colourPullback d ⋙ colourPullback q ≅ colourPullback w ⋙ colourPullback ρ}
    (hΘ : ∀ N, ∃ h h', Θ.hom.app N =
      eqToHom h ≫ (colourPullback P).map (i.hom.app N) ≫ eqToHom h')
    (N : sheafColours Y) (x : 𝟙_ _ ⟶ (colourPullback r).obj N) :
    ∃ h₁ h₂, restrictSheafVector hFr x ≫ eqToHom h₁ ≫ Θ.hom.app ((colourPullback τ).obj N) =
      restrictSheafVector (Eq.refl (b ≫ a)) (restrictSheafVector hr x) ≫ eqToHom h₂ := by
  obtain ⟨h, h', hN⟩ := hΘ ((colourPullback τ).obj N)
  rw [hN]
  have h₁ : (colourPullback r).obj N =
      (colourPullback p).obj ((colourPullback (s ≫ d)).obj ((colourPullback τ).obj N)) := by
    rw [← colourPullback_obj_of_comp (rfl : (s ≫ d) ≫ τ = _), Category.assoc, hτ, Category.comp_id,
      ← colourPullback_obj_of_comp hps]
  have h₂ : (colourPullback (ψ ≫ a)).obj N =
      (colourPullback p).obj ((colourPullback e).obj ((colourPullback τ).obj N)) := by
    rw [← colourPullback_obj_of_comp (rfl : e ≫ τ = _), ← colourPullback_obj_of_comp hpe]
  have hFψa : F ≫ ψ ≫ a = b ≫ a := by rw [← Category.assoc, hFψ]
  have key := congrArg (fun t => ε (colourPullback F) ≫ (colourPullback F).map t)
    (comp_map_eq_restrictSheafVector hκ hψ hr hp hi x h₁ h₂)
  have hb := restrictSheafVector_comp hFψ (Eq.refl (ψ ≫ a)) hFψa (Eq.refl (b ≫ a))
    (restrictSheafVector hr x)
  have hP := colourPullback_map_of_comp hFp (i.hom.app ((colourPullback τ).obj N))
  rw [← hb, hP]
  generalize restrictSheafVector (Eq.refl (ψ ≫ a)) (restrictSheafVector hr x) = z at key ⊢
  simp only [restrictSheafVector, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc] at key ⊢
  refine ⟨((colourPullback_obj_of_comp hFr _).trans (congrArg (colourPullback F).obj h₁)).trans
    ((colourPullback_obj_of_comp hFp _).symm.trans h.symm), ((colourPullback_obj_of_comp hFψa
      _).trans (congrArg (colourPullback F).obj h₂)).trans ((colourPullback_obj_of_comp hFp
        _).symm.trans h'), ?_⟩
  rw [← cancel_mono (eqToHom (h'.symm.trans (colourPullback_obj_of_comp hFp _)))]
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using key

end

end SatakeTheory.MainEquivalence
