import Canon.Lemmas.Published5.StringNet.Pieces
import Canon.Lemmas.Published5.StringNet.Squash
import Canon.Lemmas.Published5.StringNet.SurfaceEmbedding

/-!
# Surfaces with parametrised boundary circles in the cylinder

## Main definitions

* `Published5.StringNet.upperHalf`: the upper half of the cylinder, with one boundary circle.
* `Published5.StringNet.annulusCollars`: the annulus, with both boundary circles.
-/

open Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

namespace Published5.StringNet

/-- The upper half of the cylinder, a surface with one boundary circle. -/
def upperHalf : Collars orientation Unit where
  map _ := id
  isSurfaceEmbedding _ := isSurfaceEmbedding_id _
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim
  isClosed := by
    rw [iUnion_const, image_id]
    exact isClosed_le continuous_snd continuous_const

theorem interior_upperHalf : upperHalf.interior = {x | 0 < x.2} := by
  ext x
  simp [Collars.interior, upperHalf]

/-- The cylinder squashed into its part below the height `1 / 2`. -/
noncomputable def squashMap (x : Cylinder) : Cylinder :=
  (x.1, squash x.2)

/-- The half-turn of the annulus that exchanges the boundary circles. -/
def halfTurn (x : Cylinder) : Cylinder :=
  (-x.1, 1 - x.2)

theorem halfTurn_halfTurn (x : Cylinder) : halfTurn (halfTurn x) = x :=
  Prod.ext (neg_neg x.1) (sub_sub_cancel 1 x.2)

theorem isSurfaceEmbedding_squashMap : IsSurfaceEmbedding orientation orientation squashMap := by
  classical
  choose a hdet ha using exists_shear
  refine isSurfaceEmbedding_of_lift (F := fun z => ⟨z.re, squash z.im⟩)
    (continuous_fst.prodMk (continuous_squash.comp continuous_snd))
    (fun x y h => Prod.ext (congrArg Prod.fst h :)
      (strictMono_squash.injective (congrArg Prod.snd h :)))
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (continuous_squash.comp Complex.continuous_im))) (fun _ => rfl)
    fun z => ?_
  obtain ⟨u, hu, A, hA, hs⟩ := exists_pieces_squash z.im
  refine ⟨_, Complex.continuous_im.continuousAt hu, A.image fun p => a p.1 0 p.2, fun b hb => ?_,
    fun w hw => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    exact (hdet _ _ _).symm ▸ hA p hp
  · obtain ⟨p, hp, h⟩ := hs w.im hw
    refine ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩
    rw [ha, h]
    exact Complex.ext rfl (by simp)

theorem isSurfaceEmbedding_halfTurn : IsSurfaceEmbedding orientation orientation halfTurn := by
  refine isSurfaceEmbedding_of_lift (F := fun z => Complex.I - z)
    (continuous_fst.neg.prodMk (continuous_const.sub continuous_snd))
    (Function.Involutive.injective halfTurn_halfTurn) (continuous_const.sub continuous_id)
    (fun z => Prod.ext ?_ ?_) fun z => ⟨univ, univ_mem,
      {AffineMap.const ℝ ℂ Complex.I - AffineMap.id ℝ ℂ}, fun a ha => ?_, fun w _ =>
        ⟨_, Finset.mem_singleton_self _, rfl⟩⟩
  · change -((z.re : ℝ) : AddCircle (1 : ℝ)) = ((Complex.I - z).re : ℝ)
    simp
  · change 1 - z.im = (Complex.I - z).im
    simp
  · obtain rfl := Finset.mem_singleton.1 ha
    rw [det_eq_cross]
    simp [cross]

/-- Below the height zero nothing is squashed. -/
theorem image_squashMap : squashMap '' {x | x.2 ≤ 0} = {x | x.2 ≤ 0} := by
  refine (image_congr fun x hx => ?_).trans (image_id _)
  exact Prod.ext rfl (squash_of_nonpos hx)

theorem image_halfTurn : halfTurn '' {x | x.2 ≤ 0} = {x | 1 ≤ x.2} := by
  rw [image_eq_preimage_of_inverse halfTurn_halfTurn halfTurn_halfTurn]
  ext x
  exact sub_nonpos (a := (1 : ℝ)) (b := x.2)

theorem iUnion_annulus :
    ⋃ a, (cond a (halfTurn ∘ squashMap) squashMap) '' {x : Cylinder | x.2 ≤ 0} =
      {x | 1 ≤ x.2} ∪ {x | x.2 ≤ 0} := by
  rw [← iSup_eq_iUnion, iSup_bool_eq, cond_true, cond_false, image_comp, image_squashMap,
    image_halfTurn]
  rfl

/-- The annulus, a surface with two boundary circles, the upper one for `true`. -/
noncomputable def annulusCollars : Collars orientation Bool where
  map a := cond a (halfTurn ∘ squashMap) squashMap
  isSurfaceEmbedding := by
    rintro (_ | _)
    exacts [isSurfaceEmbedding_squashMap,
      isSurfaceEmbedding_halfTurn.comp isSurfaceEmbedding_squashMap]
  disjoint := by
    have h : Disjoint (range squashMap) (range (halfTurn ∘ squashMap)) := disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      have h : 1 - squash y.2 = squash x.2 := congrArg (fun z : Cylinder => z.2) h
      linarith [squash_lt_half x.2, squash_lt_half y.2])
    rintro (_ | _) (_ | _) hab
    exacts [(hab rfl).elim, h, h.symm, (hab rfl).elim]
  isClosed := by
    rw [iUnion_annulus]
    exact (isClosed_le continuous_const continuous_snd).union
      (isClosed_le continuous_snd continuous_const)

theorem interior_annulusCollars : annulusCollars.interior = {x | x.2 ∈ Ioo 0 1} := by
  refine (congrArg _ iUnion_annulus).trans ?_
  ext x
  simp [and_comm]

end Published5.StringNet
