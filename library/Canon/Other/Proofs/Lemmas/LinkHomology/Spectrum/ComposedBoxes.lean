import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.BoxExtension
import Canon.Other.Proofs.LinkHomology.Spectrum.CubeFunctor

/-!
# Composites of families of boxes

A family of boxes for each of two composable spans gives one for their composite, by reading
the boxes of the second family inside those of the first.
-/

namespace Canon

namespace LinkHomology

open Set

namespace Box

variable {k : ℕ}

theorem comp_assoc' (B C D : Box k) : (B.comp C).comp D = B.comp (C.comp D) := by
  refine Box.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [Box.comp] <;> ring

theorem continuous_comp : Continuous fun p : Box k × Box k => p.1.comp p.2 := by
  have h1 := (Box.continuous_lower (k := k)).comp
    (continuous_fst : Continuous (Prod.fst : Box k × Box k → _))
  have h2 := (Box.continuous_upper (k := k)).comp
    (continuous_fst : Continuous (Prod.fst : Box k × Box k → _))
  have h3 := (Box.continuous_lower (k := k)).comp
    (continuous_snd : Continuous (Prod.snd : Box k × Box k → _))
  have h4 := (Box.continuous_upper (k := k)).comp
    (continuous_snd : Continuous (Prod.snd : Box k × Box k → _))
  exact continuous_induced_rng.2
    ((h1.add ((h2.sub h1).mul h3)).prodMk (h1.add ((h2.sub h1).mul h4)))

theorem comp_toSet_subset {B C : Box k} (hC : C.toSet ⊆ (Box.unit k).toSet) :
    (B.comp C).toSet ⊆ B.toSet := by
  intro p hp i
  have h := (Box.toSet_subset_unit_iff C).1 hC i
  have hB := sub_pos.2 (B.lower_lt_upper i)
  have h1 := (hp i).1
  have h2 := (hp i).2
  simp only [Box.comp] at h1 h2
  constructor <;> nlinarith [h.1, h.2]

theorem comp_disjoint {B C C' : Box k} (h : Disjoint C.toSet C'.toSet) :
    Disjoint (B.comp C).toSet (B.comp C').toSet := by
  obtain ⟨i, hi⟩ := (Box.disjoint_iff _ _).1 h
  refine (Box.disjoint_iff _ _).2 ⟨i, hi.imp (fun hi => ?_) fun hi => ?_⟩ <;>
    simp only [Box.comp] <;> nlinarith [B.lower_lt_upper i]

end Box

variable {n k : ℕ} {F : BurnsideCubeFunctor n}

namespace BurnsideCubeFunctor

variable (F) {u v w : CubeVertex n}

/-- The labelled boxes of a composite: those of the second family inside those of the first. -/
noncomputable def compBoxes (huv : v < u) (hvw : w < v) (h : w < u)
    (e : BoxSpace k (F.src : F.hom _ _ huv → F.obj u))
    (e' : BoxSpace k (F.src : F.hom _ _ hvw → F.obj v)) :
    BoxSpace k (F.src : F.hom _ _ h → F.obj u) :=
  ⟨fun z => (e.box ((F.comp huv hvw).symm z).1.2).comp (e'.box ((F.comp huv hvw).symm z).1.1),
    fun _ => (Box.comp_toSet_subset (e'.subset_unit _)).trans (e.subset_unit _),
    fun z z' hne hz => by
    obtain ⟨⟨⟨b, a⟩, hba⟩, rfl⟩ := (F.comp huv hvw).surjective z
    obtain ⟨⟨⟨b', a'⟩, hba'⟩, rfl⟩ := (F.comp huv hvw).surjective z'
    simp only [Equiv.symm_apply_apply]
    rw [F.src_comp, F.src_comp] at hz
    rcases eq_or_ne a a' with rfl | ha
    · refine Box.comp_disjoint (e'.disjoint b b' (fun hb => hne ?_) (hba.trans hba'.symm))
      subst hb; rfl
    · exact (e.disjoint a a' ha hz).mono (Box.comp_toSet_subset (e'.subset_unit _))
        (Box.comp_toSet_subset (e'.subset_unit _))⟩

theorem compBoxes_box_comp (huv : v < u) (hvw : w < v)
    (e : BoxSpace k (F.src : F.hom _ _ huv → F.obj u))
    (e' : BoxSpace k (F.src : F.hom _ _ hvw → F.obj v)) (q) :
    (F.compBoxes huv hvw (hvw.trans huv) e e').box (F.comp huv hvw q) =
      (e.box q.1.2).comp (e'.box q.1.1) := by
  simp [compBoxes, BoxSpace.box]

theorem continuous_compBoxes (huv : v < u) (hvw : w < v) (h : w < u) {T : Type*}
    [TopologicalSpace T] {e : T → BoxSpace k (F.src : F.hom _ _ huv → F.obj u)}
    {e' : T → BoxSpace k (F.src : F.hom _ _ hvw → F.obj v)} (he : Continuous e)
    (he' : Continuous e') : Continuous fun t => F.compBoxes huv hvw h (e t) (e' t) :=
  BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun _ =>
    Box.continuous_comp.comp
      (((BoxSpace.continuous_box _).comp he).prodMk ((BoxSpace.continuous_box _).comp he'))

end BurnsideCubeFunctor

end LinkHomology

end Canon
