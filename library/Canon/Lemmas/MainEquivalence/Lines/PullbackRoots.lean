import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Square roots of an inverse image

Square roots of a line at the images of a family of points are square roots of its inverse image at
these points.

## Main results

* `CategoryTheory.exists_lift_of_square`: functors to a fibre product of categories.
* `MainEquivalence.exists_pullbackRoots`: families of square roots.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace CategoryTheory

/-- **Functors to a fibre product of categories.** -/
theorem exists_lift_of_square {A A' B B' C : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* C] {q : A ⥤ B} {q' : A' ⥤ B'} {Φ : A' ⥤ A} {J : B' ⥤ B}
    (w : Φ ⋙ q ≅ q' ⋙ J) (h₁ : ∀ (a : A) (b : B') (ν : q.obj a ≅ J.obj b),
      ∃ (c : A') (e : q'.obj c ≅ b) (m : a ≅ Φ.obj c),
        q.map m.hom ≫ w.hom.app c ≫ J.map e.hom = ν.hom)
    (h₂ : ∀ {c d : A'} (χ : q'.obj c ⟶ q'.obj d) (m : Φ.obj c ⟶ Φ.obj d),
      q.map m ≫ w.hom.app d = w.hom.app c ≫ J.map χ → ∃ n : c ⟶ d, q'.map n = χ ∧ Φ.map n = m)
    (h₃ : ∀ {c d : A'} {f g : c ⟶ d}, q'.map f = q'.map g → Φ.map f = Φ.map g → f = g)
    {r : C ⥤ A} {F : C ⥤ B'} (θ : r ⋙ q ≅ F ⋙ J) :
    ∃ (r' : C ⥤ A') (i : r' ⋙ q' ≅ F) (γ : r ≅ r' ⋙ Φ), ∀ W,
      q.map (γ.hom.app W) ≫ w.hom.app (r'.obj W) ≫ J.map (i.hom.app W) = θ.hom.app W := by
  choose Q e m hm using fun W => h₁ (r.obj W) (F.obj W) (θ.app W)
  have h {W W' : C} (f : W ⟶ W') : ∃ n : Q W ⟶ Q W', q'.map n = (e W).hom ≫ F.map f ≫ (e W').inv ∧
      Φ.map n = (m W).inv ≫ r.map f ≫ (m W').hom := by
    refine h₂ _ _ ?_
    have h₄ := θ.hom.naturality f
    have h₅ := hm W
    have h₆ := hm W'
    simp only [Iso.app_hom] at h₅ h₆
    rw [← h₅, ← h₆] at h₄
    rw [← cancel_epi (q.map (m W).hom), ← cancel_mono (J.map (e W').hom)]
    simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using h₄
  choose n hn hn' using @h
  exact ⟨{ obj := Q
           map f := n f
           map_id W := h₃ (by simp [hn]) (by simp [hn'])
           map_comp f g := h₃ (by simp [hn]) (by simp [hn']) },
    NatIso.ofComponents e fun f => by simp [hn], NatIso.ofComponents m fun f => by simp [hn'], hm⟩

end CategoryTheory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {L : StackLine X}

/-- **Square roots of an inverse image** at a family of points. -/
theorem exists_pullbackRoots {C : Type*} [Category* C]
    (J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) {r : C ⥤ (squareRootGerbe L).obj} {F : C ⥤ Y.obj}
    (θ : r ⋙ (squareRootGerbeProj L).toFunctor ≅ F ⋙ J.toFunctor) :
    ∃ (r' : C ⥤ (squareRootGerbe (L.pullback J)).obj)
      (i : r' ⋙ (squareRootGerbeProj (L.pullback J)).toFunctor ≅ F)
      (γ : r ≅ r' ⋙ (squareRootGerbeMap J (.refl (L.pullback J))).toFunctor),
      ∀ W, (squareRootGerbeProj L).map (γ.hom.app W) ≫ J.map (i.hom.app W) = θ.hom.app W := by
  have key := exists_lift_of_square (q := (squareRootGerbeProj L).toFunctor)
    (q' := (squareRootGerbeProj (L.pullback J)).toFunctor)
    (Φ := (squareRootGerbeMap J (.refl (L.pullback J))).toFunctor) (J := J.toFunctor) (.refl _)
    (fun a b ν => ?_) (fun χ m hm => ?_) (fun h₁ h₂ => ?_) θ
  · obtain ⟨r', i, γ, hγ⟩ := key
    refine ⟨r', i, γ, fun W => (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (hγ W)⟩
  · obtain ⟨c, h, m, hm⟩ := SatakeTheory.HeckeKernel.exists_hom_image J (.refl (L.pullback J)) a b
      ν.hom
    let e : (squareRootGerbeProj (L.pullback J)).toFunctor.obj c ≅ b := eqToIso h
    let m' : a ⟶ (squareRootGerbeMap J (.refl (L.pullback J))).toFunctor.obj c := m
    have hm' : (squareRootGerbeProj L).toFunctor.map m' ≫ (J.toFunctor.mapIso e).hom = ν.hom := hm
    have : IsIso ((squareRootGerbeProj L).toFunctor.map m') :=
      (congrArg IsIso ((Iso.eq_comp_inv (J.toFunctor.mapIso e)).2 hm')).mpr
        (ν ≪≫ (J.toFunctor.mapIso e).symm).isIso_hom
    have := (squareRootGerbe L).isStronglyCocartesian m'
    have : IsIso ((squareRootGerbe L).p.map m') :=
      inferInstanceAs (IsIso (X.p.map ((squareRootGerbeProj L).toFunctor.map m')))
    have : IsIso m' := Functor.IsStronglyCocartesian.isIso_of_base_isIso (squareRootGerbe L).p
      ((squareRootGerbe L).p.map m') m'
    exact ⟨c, e, asIso m', (congrArg (_ ≫ ·) (Category.id_comp _)).trans hm'⟩
  · exact SatakeTheory.HeckeKernel.exists_imageMap J (.refl (L.pullback J)) χ m
      ((Category.comp_id _).symm.trans (hm.trans (Category.id_comp _)))
  · have h₃ := congrArg SquareRootPoint.Hom.root h₂
    exact SquareRootPoint.Hom.ext h₁ h₃

end MainEquivalence
