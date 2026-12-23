/-
The value of a ribbon functor on a closed framed tangle is the trace of a braid.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatWrithe
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.QuiverSeries.Bridge.ClosedBraidPlat
import Canon.Lemmas.QuiverSeries.Bridge.PlatValue
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.UniquenessIso
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Ribbon functors on closed framed tangles

Let a framed link in the 3-sphere be the closure of a braid word with its blackboard framing. The
plat of the word is a diagram of the link whose blackboard numbers are the framings, so every
closed framed tangle that forms the link is in the class of this diagram. A ribbon functor sends
that class to the trace of the braid on the powers of the value at the generating object.

## Main results

* `TangleB.RibbonCat.ε_comp_map`: ribbon functors on closed diagrams.
* `QuantumInvariant.isClassOf_wordClass_of_isFramedClosure`: the class of a closed framed tangle.
* `QuantumInvariant.ε_comp_map_of_isFramedClosure`: the value of a ribbon functor is the trace.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Autonomous.WordCat TangleB Kontsevich Kontsevich.Plat
open scoped Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

namespace TangleB.RibbonCat

/-- A braided functor on the presented ribbon category that preserves the twist acts on an
endomorphism of the empty word as the evaluation at its value on the generating object does. -/
theorem ε_comp_map (hθ : TensorCat.IsRibbon θ) (G : RibbonCat ⥤ C) [G.Braided]
    (rG : TensorCat.PreservesTwist G twist θ) {X₀ : C} (i : G.obj (pt true) ≅ X₀)
    (f : 𝟙_ RibbonCat ⟶ 𝟙_ RibbonCat) :
    ε G ≫ G.map f = ε (eval hθ X₀) ≫ (eval hθ X₀).map f ≫ η (eval hθ X₀) ≫ ε G := by
  have hX : ∀ s t : Bool, G.map (X s t).hom =
      δ G (pt s) (pt t) ≫ (β_ (G.obj (pt s)) (G.obj (pt t))).hom ≫ μ G (pt t) (pt s) :=
    fun s t => by rw [← braiding_pt_pt]; exact Functor.map_braiding G _ _
  let e : G.obj (pt true) ≅ (eval hθ X₀).obj (pt true) := i ≪≫ (ρ_ X₀).symm
  have hcurl : G.map (proj.map (Diag.curlR true true)) ≫ e.hom =
      e.hom ≫ (eval hθ X₀).map (proj.map (Diag.curlR true true)) := by
    have h : twist.hom.app (pt true) = proj.map (Diag.curlR true true) := by
      rw [twist_hom_app, twistApp_pt]
      rfl
    refine (congrArg (· ≫ e.hom) ((congrArg G.map h.symm).trans (rG _))).trans
      ((θ.hom.naturality e.hom).symm.trans (congrArg (e.hom ≫ ·) (eval_map_curlR hθ X₀ true).symm))
  have hn := (isoNatIso e hX (eval_map_X hθ X₀) hcurl).hom.naturality f
  have hu := (isoNatIso_isMonoidal e hX (eval_map_X hθ X₀) hcurl).unit
  rw [← cancel_mono ((isoNatIso e hX (eval_map_X hθ X₀) hcurl).hom.app (𝟙_ RibbonCat))]
  simp only [Category.assoc]
  rw [hn, reassoc_of% hu, hu, Functor.Monoidal.η_ε, Category.comp_id]

end TangleB.RibbonCat

namespace QuantumInvariant

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- **The class of a closed framed tangle.** If the link of the tangle, with its self-linking
numbers, is the closure of a braid word with its blackboard framing, then the tangle is in the
class of the plat of the word. -/
theorem isClassOf_wordClass_of_isFramedClosure (h : Braid.IsFramedClosure w L e)
    {T : FramedTangleB 0 m} (hT : L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere)
    (hfr : ∀ j, T.selfLinking j = L.framing j)
    (hp : IsPath (S := RibbonCat.sig) [] (platSlabs (platWord w.reverse)) []) :
    (FramedHom.stacking.wordClass (platSlabs (platWord w.reverse)) hp).IsClassOf T := by
  obtain ⟨f, L₀, hC, hL, he, hLfr⟩ := h
  obtain ⟨g, ε₀, hg, hε₀, hε⟩ := exists_hierDatum_of_isClosedBraidFrom hC
  have hmem : min (ε₀ / 2) (1 / 4) ∈ Set.Ioo 0 ε₀ :=
    ⟨lt_min (by linarith) (by norm_num), (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨L', hCL', hMorse, hP, -⟩ := hε _ hmem
  obtain ⟨T', A, B, c, hc, hcirc, hT'⟩ := exists_boxTangle L'
  have hW := isPlatWord_platWord w.reverse
  have hadm := isAdmissible_hier (n := 2 * n) hmem.1
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hB : ((hierDatum (platWord w.reverse) _).picture f g).IsBoxOf L' T' A B c :=
    ⟨hP, hMorse, hc, hcirc, continuous_wordDatum_pos hadm hW⟩
  refine QuiverSeries.isClassOf_wordClass_of_isotopicB (M := []) List.nodup_nil
    (picture_isMorseWord hadm hW hB) hp 1 ?_ fun j => ?_
  · have := QuiverSeries.isotopicB_circleLink_of_circleLink3 ((hT'.trans hCL'.symm).trans
      (Knot.Link.isotopic_of_isotopic_toSphere_both hL hT))
    convert this using 1
    exact Knot.Link.ext fun j t => rfl
  · rw [boardNumber_platWord hadm hg hB, Equiv.Perm.one_apply, hfr, hLfr, he]
    simp [markSum]

/-- **A ribbon functor on a closed framed tangle.** If the link of the tangle, with its
self-linking numbers, is the closure of a braid word with its blackboard framing, then a ribbon
functor acts on the tangle by the trace of the braid on the powers of its value at the generating
object. -/
theorem ε_comp_map_of_isFramedClosure (hθ : TensorCat.IsRibbon θ) (F : FT ⥤ C) [F.Braided]
    (rF : TensorCat.PreservesTwist F FT.twist θ) {X : C} (i : F.obj ([true] : List Bool) ≅ X)
    (h : Braid.IsFramedClosure w L e) {T : FramedTangleB 0 m}
    (hT : L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere)
    (hfr : ∀ j, T.selfLinking j = L.framing j) {f : 𝟙_ FT ⟶ 𝟙_ FT}
    (hf : FramedHom.IsClassOf (v := []) (w := []) f T) :
    ε F ≫ F.map f = TensorCat.ribbonTrace θ
      (BraidRep.rep X n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom ≫ ε F := by
  have hp := isPath_platSlabs (isPlatWord_platWord w.reverse)
  have hc : FT.classFunctor.map (RibbonCat.ofWord (v := []) (w := []) _ hp) = f :=
    (FramedHom.stacking.real_ofWord _ hp).trans
      ((isClassOf_wordClass_of_isFramedClosure h hT hfr hp).eq hf)
  have rG : TensorCat.PreservesTwist (FT.classFunctor ⋙ F) RibbonCat.twist θ := fun v =>
    (congrArg F.map (FT.preservesTwist_classFunctor v)).trans (rF _)
  have hε : ε (FT.classFunctor ⋙ F) = ε F := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have key := RibbonCat.ε_comp_map hθ (FT.classFunctor ⋙ F) rG i
    (RibbonCat.ofWord (v := []) (w := []) _ hp)
  have hη : ∀ {Y : C} (x : 𝟙_ C ⟶ 𝟙_ C) (y : 𝟙_ C ⟶ Y),
      ε (RibbonCat.eval hθ X) ≫ x ≫ η (RibbonCat.eval hθ X) ≫ y = x ≫ y := fun x y =>
    (Category.id_comp _).trans (congrArg (x ≫ ·) (Category.id_comp y))
  rw [hε] at key
  rw [← QuiverSeries.eval_platSlabs_platWord θ X hθ w hp, ← hc]
  exact key.trans (hη _ _)

end QuantumInvariant
