import Canon.Lemmas.CategoryTheory.MonoidalOfComp
import Canon.Lemmas.Skein.Spider.A2.Equivalence
import Canon.Lemmas.WebCategory.CKM.Image
import Canon.Lemmas.WebCategory.CKM.ModelGamma
import Canon.Lemmas.WebCategory.CKM.RealizedWords

/-!
# The spider of `SL_3` webs is Kuperberg's A2 spider

Both spiders are equivalent to the category of the tensor products of the natural module of
`U_q(sl_3)` and of its dual, hence to each other.  A strand `1` is a strand of A2 webs in the same
direction, and a strand `2` is one in the opposite direction.

## Main results

* `CategoryTheory.Functor.exists_monoidal_isEquivalence`: fully faithful monoidal functors with one
  essential image.
* `Skein.CKM.exists_a2Spider_equivalence`: the two spiders.
-/

open CategoryTheory MonoidalCategory QuantumGroup
open QuantumGroup.exteriorPower QuantumGroup.ExteriorWebs

/-- Two fully faithful monoidal functors with one essential image differ by a monoidal equivalence
of their sources. -/
theorem CategoryTheory.Functor.exists_monoidal_isEquivalence {C D E : Type*} [Category* C]
    [MonoidalCategory C] [Category* D] [MonoidalCategory D] [Category* E] [MonoidalCategory E]
    (F : C ⥤ E) (G : D ⥤ E) [F.Monoidal] [F.Full] [F.Faithful] [G.Monoidal] [G.Full] [G.Faithful]
    (h : F.essImage = G.essImage) :
    ∃ (H : C ⥤ D) (_ : H.Monoidal), H.IsEquivalence ∧ Nonempty (H ⋙ G ≅ F) := by
  have hF : ∀ X, G.essImage (F.obj X) := fun X => h ▸ F.obj_mem_essImage X
  let H := essImage.liftFunctor F G hF
  let e : H ⋙ G ≅ F := essImage.liftFunctorCompIso F G hF
  let _ : (H ⋙ G).Monoidal := Monoidal.transport e.symm
  have : (H ⋙ G).Full := Full.of_iso e.symm
  have : (H ⋙ G).Faithful := Faithful.of_iso e.symm
  refine ⟨H, H.monoidalOfComp G, ?_, ⟨e⟩⟩
  exact
    { full := Full.of_comp_faithful H G
      faithful := Faithful.of_comp H G
      essSurj := ⟨fun Y => by
        obtain ⟨X, ⟨i⟩⟩ := h ▸ G.obj_mem_essImage Y
        exact ⟨X, ⟨G.preimageIso (e.app X ≪≫ i)⟩⟩⟩ }

namespace Skein.CKM

/-- The strand of an A2 web that stands for a strand of an `SL_3` web: a strand `1` in its own
direction, and a strand `2` in the opposite one. -/
def a2Strand (c : (signature 3).Colour) : A2.signature.Colour :=
  if c.1.1 = 1 then c.2 else -c.2

/-- A strand `2` is a strand `1` in the opposite direction. -/
theorem nonempty_ofColour_two_iso {K : Type*} [CommRing K] (v : Kˣ) (e : ℤˣ) :
    Nonempty (PlanarWebCategory.ofColour (relations 3 v) (⟨2, by decide⟩, e) ≅
      PlanarWebCategory.ofColour (relations 3 v) (⟨1, by decide⟩, -e)) := by
  have h (k : Label 3) : Nonempty (PlanarWebCategory.ofColour (relations 3 v) (upward k) ≅
      PlanarWebCategory.ofColour (relations 3 v) (downward k.compl)) := by
    have h₁ : cotagWebRight K k.compl ∈ PlanarWebSignature.webSpan K [downward k.compl]
        [upward k] := by
      simpa only [Label.compl_compl] using cotagWebRight_mem (K := K) k.compl
    have h₂ := cotag_tag v k.compl
    rw [Label.compl_compl] at h₂
    exact ⟨{ hom := PlanarWebCategory.homMk _ (tagWebRight_mem_webSpan k)
             inv := PlanarWebCategory.homMk _ h₁
             hom_inv_id := (tag_cotag v k).mk_eq
             inv_hom_id := h₂.mk_eq }⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact h ⟨2, by decide⟩
  · exact (h ⟨1, by decide⟩).map Iso.symm

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The functor `Γ_3` has on a strand the module of the strand of A2 webs. -/
theorem nonempty_modelGamma_iso (c : (signature 3).Colour) :
    Nonempty ((modelGamma q).functor.obj (PlanarWebCategory.ofColour _ c) ≅
      A2.strandRep q (a2Strand c)) := by
  have h (e : ℤˣ) : Nonempty ((modelGamma q).functor.obj
      (PlanarWebCategory.ofColour (relations 3 q) (⟨1, by decide⟩, e)) ≅ A2.strandRep q e) :=
    ⟨(modelGamma q).colourIso _⟩
  obtain ⟨⟨k, hk⟩, e⟩ := c
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · exact h e
  · obtain ⟨i⟩ := nonempty_ofColour_two_iso q e
    obtain ⟨j⟩ := h (-e)
    exact ⟨(modelGamma q).functor.mapIso i ≪≫ j⟩

/-- **The spider of `SL_3` webs is Kuperberg's A2 spider**: over a field, at a parameter that is not
a root of unity, the two are equivalent as linear monoidal categories. -/
theorem exists_a2Spider_equivalence :
    ∃ (F : Spider 3 q ⥤ A2.Spider q) (_ : F.Monoidal), F.IsEquivalence ∧ F.Additive ∧
      F.Linear K ∧ ∀ c, Nonempty (F.obj (PlanarWebCategory.ofColour _ c) ≅
        PlanarWebCategory.ofColour _ (a2Strand c)) := by
  let Γ := modelGamma (n := 3) q
  let Φ := A2Layers.interpretation q
  have h₃ : 1 < 3 := by decide
  have : Γ.functor.Full :=
    full_of_natural (realization q) h₃ (Iso.refl _) (fun _ => toWedge_single ..)
      (isRealizable_piece q) (modelRel q) (eq_zero_of_zpow_eq_one q)
  have : Γ.functor.Faithful :=
    faithful_of_realization (realization q) (eq_zero_of_zpow_eq_one q) (isRealizable_piece q)
      (modelRel q) h₃
  obtain ⟨_, _⟩ := A2Layers.full_and_faithful_interpretation q
  have hw (s : List (signature 3).Colour) : tensorWord (fun c => A2.strandRep q (a2Strand c)) s =
      tensorWord (A2.strandRep q) (s.map a2Strand) := by
    induction s with
    | nil => rfl
    | cons c s ih => exact congrArg (A2.strandRep q (a2Strand c) ⊗ ·) ih
  have h : Γ.functor.essImage = Φ.functor.essImage := by
    refine (PlanarWebCategory.essImage_eq_isTensorWord _ fun c =>
      (nonempty_modelGamma_iso q c).some).trans (Eq.trans ?_
        (A2Layers.essImage_interpretation q).symm)
    ext X
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s.map a2Strand, hw s ▸ hs⟩
    · rintro ⟨s, hs⟩
      have hs' : (s.map fun e => ((⟨1, by decide⟩, e) : (signature 3).Colour)).map a2Strand = s :=
        List.map_map.trans (List.map_id s)
      exact ⟨_, (hw _).symm ▸ hs'.symm ▸ hs⟩
  obtain ⟨F, _, _, ⟨e⟩⟩ := Functor.exists_monoidal_isEquivalence Γ.functor Φ.functor h
  have : (F ⋙ Φ.functor).Additive := Functor.additive_of_iso e.symm
  have : (F ⋙ Φ.functor).Linear K := Functor.linear_of_iso K e.symm
  refine ⟨F, ‹_›, ‹_›, Functor.additive_of_comp_faithful F Φ.functor,
    ⟨fun f r => Φ.functor.map_injective ?_⟩, fun c => ?_⟩
  · rw [Φ.functor.map_smul]
    exact Functor.map_smul (F := F ⋙ Φ.functor) r f
  · obtain ⟨i⟩ := nonempty_modelGamma_iso q c
    exact ⟨Φ.functor.preimageIso (e.app _ ≪≫ i ≪≫ (Φ.strandIso _).symm)⟩

end Skein.CKM
