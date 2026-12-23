import Canon.Lemmas.Port.Notions.Manifold.Isotopy

/-!
# Isotopy and ambient isotopy are equivalence relations

Isotopies compose slice by slice, and so isotopy of homeomorphisms, ambient isotopy of subsets
and equivalence of subsets by homeomorphisms are equivalence relations.
-/

noncomputable section

open scoped unitInterval

namespace Port

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace AreIsotopic

variable {f g h : X ≃ₜ Y}

protected lemma refl (f : X ≃ₜ Y) : AreIsotopic f f :=
  ⟨(Homeomorph.refl I).prodCongr f, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

protected lemma symm (hfg : AreIsotopic f g) : AreIsotopic g f := by
  obtain ⟨F, hF, h0, h1⟩ := hfg
  refine ⟨(((Homeomorph.refl I).prodCongr g).trans F.symm).trans
    ((Homeomorph.refl I).prodCongr f), fun p => ?_, fun x => ?_, fun x => ?_⟩
  · show (F.symm (p.1, g p.2)).1 = p.1
    conv_rhs => rw [show p.1 = (F (F.symm (p.1, g p.2))).1 by rw [F.apply_symm_apply]]
    exact (hF _).symm
  · obtain ⟨y, hy⟩ := f.surjective (g x)
    have : F.symm (0, g x) = (0, y) := F.symm_apply_eq.2 (by rw [h0, hy])
    show ((F.symm (0, g x)).1, f (F.symm (0, g x)).2) = (0, g x)
    rw [this, hy]
  · have : F.symm (1, g x) = (1, x) := F.symm_apply_eq.2 (h1 x).symm
    show ((F.symm (1, g x)).1, f (F.symm (1, g x)).2) = (1, f x)
    rw [this]

protected lemma trans (hfg : AreIsotopic f g) (hgh : AreIsotopic g h) : AreIsotopic f h := by
  obtain ⟨F, hF, hF0, hF1⟩ := hfg
  obtain ⟨G, hG, hG0, hG1⟩ := hgh
  refine ⟨(F.trans ((Homeomorph.refl I).prodCongr g.symm)).trans G, fun p => ?_, fun x => ?_,
    fun x => ?_⟩
  · show (G ((F p).1, g.symm (F p).2)).1 = p.1
    rw [hG, hF]
  · show G ((F (0, x)).1, g.symm (F (0, x)).2) = (0, f x)
    rw [hF0, hG0, g.apply_symm_apply]
  · show G ((F (1, x)).1, g.symm (F (1, x)).2) = (1, h x)
    rw [hF1, g.symm_apply_apply, hG1]

lemma trans_congr {f' g' : Y ≃ₜ Z} (hfg : AreIsotopic f g) (hfg' : AreIsotopic f' g') :
    AreIsotopic (f.trans f') (g.trans g') := by
  obtain ⟨F, hF, hF0, hF1⟩ := hfg
  obtain ⟨G, hG, hG0, hG1⟩ := hfg'
  refine ⟨F.trans G, fun p => ?_, fun x => ?_, fun x => ?_⟩
  · show (G (F p)).1 = p.1
    rw [hG, hF]
  · show G (F (0, x)) = (0, f' (f x))
    rw [hF0, hG0]
  · show G (F (1, x)) = (1, g' (g x))
    rw [hF1, hG1]

lemma symm_congr (hfg : AreIsotopic f g) : AreIsotopic f.symm g.symm := by
  obtain ⟨F, hF, hF0, hF1⟩ := hfg
  refine ⟨F.symm, fun p => ?_, fun y => ?_, fun y => ?_⟩
  · conv_rhs => rw [show p.1 = (F (F.symm p)).1 by rw [F.apply_symm_apply]]
    exact (hF _).symm
  · exact F.symm_apply_eq.2 (by rw [hF0, f.apply_symm_apply])
  · exact F.symm_apply_eq.2 (by rw [hF1, g.apply_symm_apply])

end AreIsotopic

namespace AreAmbientIsotopic

variable {A B C : Set X}

protected lemma refl (A : Set X) : AreAmbientIsotopic A A :=
  ⟨.refl X, .refl _, Set.image_id A⟩

protected lemma symm (hAB : AreAmbientIsotopic A B) : AreAmbientIsotopic B A := by
  obtain ⟨h, hh, rfl⟩ := hAB
  exact ⟨h.symm, hh.symm_congr, h.symm_image_image A⟩

protected lemma trans (hAB : AreAmbientIsotopic A B) (hBC : AreAmbientIsotopic B C) :
    AreAmbientIsotopic A C := by
  obtain ⟨h, hh, rfl⟩ := hAB
  obtain ⟨k, hk, rfl⟩ := hBC
  exact ⟨h.trans k, hh.trans_congr hk, Set.image_comp k h A⟩

end AreAmbientIsotopic

namespace AreHomeoEquivalent

variable {A B C : Set X}

protected lemma refl (A : Set X) : AreHomeoEquivalent A A :=
  ⟨.refl X, Set.image_id A⟩

protected lemma symm (hAB : AreHomeoEquivalent A B) : AreHomeoEquivalent B A := by
  obtain ⟨h, rfl⟩ := hAB
  exact ⟨h.symm, h.symm_image_image A⟩

protected lemma trans (hAB : AreHomeoEquivalent A B) (hBC : AreHomeoEquivalent B C) :
    AreHomeoEquivalent A C := by
  obtain ⟨h, rfl⟩ := hAB
  obtain ⟨k, rfl⟩ := hBC
  exact ⟨h.trans k, Set.image_comp k h A⟩

end AreHomeoEquivalent

lemma AreAmbientIsotopic.areHomeoEquivalent {A B : Set X} (hAB : AreAmbientIsotopic A B) :
    AreHomeoEquivalent A B :=
  let ⟨h, _, hh⟩ := hAB
  ⟨h, hh⟩

end Port

end
