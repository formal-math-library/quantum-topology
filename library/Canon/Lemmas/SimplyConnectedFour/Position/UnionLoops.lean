/-
Loops of a union which come from one piece.
-/
import Canon.Lemmas.BranchedCover.AxisComplement
import Canon.Lemmas.FundamentalGroup.VanKampenCyclic
import Canon.Lemmas.SkeinStructure.StateSurface.PushedLoops

/-!
# Loops of a union which come from one piece

If two open path connected sets meet in a path connected set and every loop of the second comes
from the meet, the first carries the loops of the union; if the meet has exactly the loops of the
second, the first has exactly those of the union.  In a vector space the hypothesis on the second
set is checked by a retraction along segments.

## Main results

* `SimplyConnectedFour.surjective_inclusion_union`, `SimplyConnectedFour.bijective_inclusion_union`
* `SimplyConnectedFour.surjective_inclusion_of_segments`
-/

open Set Topology unitInterval FundamentalGroup

noncomputable section

namespace SimplyConnectedFour

variable {X : Type*} [TopologicalSpace X] {U V : Set X} {b : X}

/-- The first set carries the loops of the union when the meet carries those of the second. -/
theorem surjective_inclusion_union (hUo : IsOpen U) (hVo : IsOpen V) (hU : IsPathConnected U)
    (hV : IsPathConnected V) (hUV : IsPathConnected (U ∩ V)) (hbU : b ∈ U) (hbV : b ∈ V)
    (hs : Function.Surjective (map (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V)))
      ⟨b, hbU, hbV⟩)) :
    Function.Surjective
      (map (ContinuousMap.inclusion (subset_union_left (s := U) (t := V))) ⟨b, hbU⟩) := by
  set i := map (ContinuousMap.inclusion (subset_union_left (s := U) (t := V))) ⟨b, hbU⟩
  set j := map (ContinuousMap.inclusion (subset_union_right (s := U) (t := V))) ⟨b, hbV⟩
  have hj : ∀ x, j x ∈ i.range := fun x => by
    obtain ⟨c, rfl⟩ := hs x
    exact ⟨_, map_inclusion_union_left_eq_right hbU hbV c⟩
  obtain ⟨h, ⟨hf, hg⟩, -⟩ := existsUnique_monoidHom_of_union ⟨U, hUo, inter_eq_right.2 subset_union_left⟩
    ⟨V, hVo, inter_eq_right.2 subset_union_right⟩ hU hV hUV hbU hbV i.rangeRestrict
    (j.codRestrict i.range hj) fun c => Subtype.ext (map_inclusion_union_left_eq_right hbU hbV c)
  obtain ⟨h', -, huniq⟩ := existsUnique_monoidHom_of_union ⟨U, hUo, inter_eq_right.2 subset_union_left⟩
    ⟨V, hVo, inter_eq_right.2 subset_union_right⟩ hU hV hUV hbU hbV i j
    fun c => map_inclusion_union_left_eq_right hbU hbV c
  have h1 : i.range.subtype.comp h = h' := huniq _
    ⟨MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hf x),
      MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hg x)⟩
  have h2 : MonoidHom.id _ = h' := huniq _ ⟨rfl, rfl⟩
  intro z
  obtain ⟨x, hx⟩ := (h z).2
  exact ⟨x, hx.trans (DFunLike.congr_fun (h1.trans h2.symm) z)⟩

/-- The first set has exactly the loops of the union when the meet has exactly those of the
second. -/
theorem bijective_inclusion_union (hUo : IsOpen U) (hVo : IsOpen V) (hU : IsPathConnected U)
    (hV : IsPathConnected V) (hUV : IsPathConnected (U ∩ V)) (hbU : b ∈ U) (hbV : b ∈ V)
    (hb : Function.Bijective (map (ContinuousMap.inclusion (inter_subset_right (s := U) (t := V)))
      ⟨b, hbU, hbV⟩)) :
    Function.Bijective
      (map (ContinuousMap.inclusion (subset_union_left (s := U) (t := V))) ⟨b, hbU⟩) := by
  refine ⟨?_, surjective_inclusion_union hUo hVo hU hV hUV hbU hbV hb.2⟩
  set e := MulEquiv.ofBijective _ hb
  obtain ⟨h, ⟨hf, -⟩, -⟩ := existsUnique_monoidHom_of_union ⟨U, hUo, inter_eq_right.2 subset_union_left⟩
    ⟨V, hVo, inter_eq_right.2 subset_union_right⟩ hU hV hUV hbU hbV
    (MonoidHom.id (FundamentalGroup U ⟨b, hbU⟩))
    ((map (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))) _).comp
      e.symm.toMonoidHom) fun c => by
      exact (congrArg (map (ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))) _)
        (e.symm_apply_apply c)).symm
  intro x y hxy
  exact (DFunLike.congr_fun hf x).symm.trans ((congrArg h hxy).trans (DFunLike.congr_fun hf y))

/-- A path connected image of an interval joins the images of its end points. -/
theorem joinedIn_image_uIcc {f : ℝ → X} (hf : Continuous f) {a c : ℝ} {S : Set X}
    (h : ∀ s ∈ uIcc a c, f s ∈ S) : JoinedIn S (f a) (f c) :=
  (((convex_uIcc a c).isPathConnected nonempty_uIcc).image hf |>.joinedIn _
    (mem_image_of_mem f left_mem_uIcc) _ (mem_image_of_mem f right_mem_uIcc)).mono
      (image_subset_iff.2 h)

/-- In a vector space a set which moves along segments, inside itself, into a part of itself has
its loops carried by that part. -/
theorem surjective_inclusion_of_segments {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {A B : Set E} (hBA : B ⊆ A)
    {r : E → E} (hr : Continuous r) (hrB : ∀ q ∈ A, r q ∈ B)
    (hseg : ∀ q ∈ A, segment ℝ q (r q) ⊆ A) (x : B) (hrx : r x = x) :
    Function.Surjective (map (ContinuousMap.inclusion hBA) x) := by
  intro g
  induction g using Quotient.inductionOn with
  | _ l =>
    let l' : Path x x :=
      { toFun := fun t => ⟨r (l t), hrB _ (l t).2⟩
        continuous_toFun := (hr.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _
        source' := Subtype.ext ((congrArg (fun y : A => r y) l.source).trans hrx)
        target' := Subtype.ext ((congrArg (fun y : A => r y) l.target).trans hrx) }
    exact ⟨fromPath (Path.Homotopic.Quotient.mk l'), Quotient.sound
      (Path.homotopic_of_segment_subset (l'.map (ContinuousMap.inclusion hBA).continuous) l
        fun t => by rw [segment_symm]; exact hseg _ (l t).2)⟩

/-- Two maps into a set of a vector space which agree at the base point and are joined by segments
inside the set induce the same map of loops. -/
theorem map_eq_of_segments {Y : Type*} [TopologicalSpace Y] {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E}
    (f g : C(Y, S)) {y : Y} {x : S} (hf : f y = x) (hg : g y = x) (l : Path y y)
    (h : ∀ t, segment ℝ (f (l t) : E) (g (l t)) ⊆ S) :
    mapOfEq f hf (fromPath (Path.Homotopic.Quotient.mk l)) =
      mapOfEq g hg (fromPath (Path.Homotopic.Quotient.mk l)) := by
  rw [mapOfEq_apply, mapOfEq_apply]
  exact Quotient.sound (Path.homotopic_of_segment_subset
    ((l.map f.continuous).cast hf.symm hf.symm) ((l.map g.continuous).cast hg.symm hg.symm) h)

end SimplyConnectedFour
