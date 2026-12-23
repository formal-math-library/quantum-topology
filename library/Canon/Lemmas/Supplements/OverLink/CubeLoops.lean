/-
The morphisms of cubes over the link.
-/
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FurtherTheory.LinkManifold.Lengths
import Canon.Lemmas.FieldTheoryResults.DefectTriple.RectEmbeddings
import Mathlib.Topology.Homotopy.Contractible

/-!
# The morphisms of cubes over the link are the paths in the link

The framed self-embeddings of an open cube form a contractible space.  So the morphisms over the
link between cubes with constant maps to the link are, up to homotopy, the paths between the two
points, and their composition is the concatenation of paths.  In particular the endomorphisms of a
cube are the loops at its point.

See more: Ayala and Francis, *A factorization homology primer*, Observation 2.19.

## Main definitions and results

* `Supplements.OverLink.contractibleSpace_cubeEmb`: the framed self-embeddings of a cube.
* `Supplements.OverLink.cubeAt`: the cube with the constant map to a point of the link.
* `Supplements.OverLink.track`: the path of a morphism between two such cubes.
* `Supplements.OverLink.exists_homotopyEquiv_path`: it is a homotopy equivalence.
* `Supplements.OverLink.homotopic_track_comp`: the path of a composite.
-/

open CategoryTheory Topology FactorizationHomology FactorizationHomology.CubeDeformation
open FurtherTheory FurtherTheory.LinkManifold
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.OverLink

variable {d n : ℕ}

/-- The rectilinear self-embeddings of the cube form a contractible space, since their coefficients
form a convex set. -/
theorem contractibleSpace_rectMap (n : ℕ) : ContractibleSpace (RectMap n) := by
  have h : Continuous fun q : I × RectMap n => RectMap.lerp q.2 RectMap.one q.1 := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · have : Continuous fun q : I × RectMap n => q.2.scale :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      fun_prop
    · have : Continuous fun q : I × RectMap n => q.2.shift :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      fun_prop
  exact (contractible_iff_id_nullhomotopic _).2 ⟨RectMap.one, ⟨⟨⟨_, h⟩,
    fun ρ => RectMap.lerp_zero ρ _, fun ρ => RectMap.lerp_one ρ _⟩⟩⟩

/-- The framed self-embeddings of a cube form a contractible space. -/
theorem contractibleSpace_cubeEmb (n : ℕ) : ContractibleSpace (CubeEmb n 1 1) := by
  have := contractibleSpace_rectMap n
  obtain ⟨E, -⟩ := FieldTheoryResults.DefectTriple.exists_homotopyEquiv_rectEmb (n := n) (k := 1) (l := 1)
  let e : {e : CubeEmb n 1 1 // e.IsRect} ≃ₜ RectMap n :=
    { toFun := fun e => rectCoeff e 0
      invFun := fun ρ => ⟨Emb1.ofRect ρ, Emb1.isRect_ofRect ρ⟩
      left_inv := fun e => by
        obtain ⟨ρ, h, he⟩ := Emb1.exists_eq_ofRectFamily e.1 e.2
        refine Subtype.ext (Emb1.eq_of_isRect_of_map_eq (Emb1.isRect_ofRect _) e.2
          (ContinuousMap.ext fun p => ?_))
        refine (congrArg (fun ρ : RectMap n => (p.1, ρ.apply p.2)) (rectCoeff_eq he 0)).trans ?_
        rw [he]
        obtain ⟨c, y⟩ := p
        obtain rfl : c = 0 := Subsingleton.elim _ _
        rfl
      right_inv := fun ρ => Subtype.ext (Prod.ext
        (funext fun i => (RectMap.twist_apply_one ρ _ i).trans (mul_one _))
        (funext fun i => by
          change ρ.scale i * 0 + ρ.shift i = _
          rw [mul_zero, zero_add]
          rfl))
      continuous_toFun := continuous_rectCoeff 0
      continuous_invFun := Emb1.continuous_ofRect.subtype_mk _ }
  have := e.contractibleSpace
  exact E.symm.contractibleSpace

/-- In a contractible space the identity is homotopic to the constant map to any given point. -/
theorem id_homotopic_const {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y] (y : Y) :
    (ContinuousMap.id Y).Homotopic (.const Y y) := by
  obtain ⟨y', h⟩ := id_nullhomotopic Y
  exact h.trans ((ContinuousMap.homotopic_const_iff (X := Y) (Y := Y)).2
    (PathConnectedSpace.joined _ _))

/-- The open cube with the constant map to the point `v` of the link. -/
abbrev cubeAt (v : Link d n) : LinkManifold d n := .of (Sum.inl 1) (.const _ v)

variable {u v w : Link d n}

/-- The homotopy of a morphism between two cubes, with its length scaled to one, is at the centre of
the first cube a path from the point of the first cube to that of the second. -/
def track : C(cubeAt v ⟶ cubeAt w, Path v w) where
  toFun f := ⟨⟨fun t => (toUnit f).1.2 (t, (0, origin)), by fun_prop⟩, (toUnit f).2.1 _,
    (toUnit f).2.2 _⟩
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_toUnit.comp continuous_fst))).prodMk (continuous_snd.prodMk continuous_const))

/-- The identity of the cube with the same path at each of its points. -/
def constUnit : C(Path v w, UnitHom (cubeAt v) (cubeAt w)) where
  toFun p := ⟨(Emb1.id _, p.toContinuousMap.comp ⟨Prod.fst, continuous_fst⟩),
    fun _ => p.source, fun _ => p.target⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk
    ((ContinuousMap.continuous_precomp _).comp continuous_induced_dom)) _

/-- The same as a morphism with a homotopy of length one. -/
def ofPath : C(Path v w, cubeAt v ⟶ cubeAt w) :=
  (⟨ofUnit, continuous_ofUnit⟩ : C(UnitHom (cubeAt v) (cubeAt w), _)).comp constUnit

/-- The path of the identity with a path is this path. -/
theorem track_ofPath (p : Path v w) : track (ofPath p) = p := Path.ext (funext fun t =>
  congrArg (fun q : UnitHom (cubeAt v) (cubeAt w) => q.1.2 (t, (0, origin)))
    (toUnit_ofUnit (constUnit p)))

/-- Every morphism is homotopic to the identity with its path, by a homotopy that is continuous in
the morphism. -/
theorem homotopic_ofPath_track :
    (ofPath.comp track).Homotopic (.id (cubeAt v ⟶ cubeAt w)) := by
  have := contractibleSpace_cubeEmb n
  have : ContractibleSpace (Cube n) := (convex_cube n).contractibleSpace ⟨_, origin.2⟩
  obtain ⟨H⟩ := id_homotopic_const (Emb1.id _ : CubeEmb n 1 1)
  obtain ⟨G⟩ := id_homotopic_const (origin : Cube n)
  let K (q : I × (cubeAt v ⟶ cubeAt w)) : UnitHom (cubeAt v) (cubeAt w) :=
    ⟨(H (q.1, Hom.emb q.2), (toUnit q.2).1.2.comp ⟨fun p => (p.1, (0, G (q.1, p.2.2))),
      by fun_prop⟩), fun _ => (toUnit q.2).2.1 _, fun _ => (toUnit q.2).2.2 _⟩
  have hq : Continuous fun q : I × (cubeAt v ⟶ cubeAt w) => (toUnit q.2).1 :=
    continuous_subtype_val.comp (continuous_toUnit.comp continuous_snd)
  have hK : Continuous K := by
    refine Continuous.subtype_mk ((H.continuous.comp (continuous_fst.prodMk hq.fst)).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
    exact continuous_eval.comp ((hq.snd.comp continuous_fst).prodMk (continuous_snd.fst.prodMk
      (continuous_const.prodMk (G.continuous.comp
        (continuous_fst.fst.prodMk continuous_snd.snd.snd)))))
  obtain ⟨L⟩ := homotopicWith_ofUnit_toUnit (cubeAt v) (cubeAt w)
  refine ContinuousMap.Homotopic.symm (ContinuousMap.Homotopic.trans ⟨L.toHomotopy⟩
    ⟨⟨⟨fun q => ofUnit (K q), continuous_ofUnit.comp hK⟩, fun f => congrArg ofUnit ?_, fun f =>
      congrArg ofUnit ?_⟩⟩)
  · refine Subtype.ext (Prod.ext (H.apply_zero _) (ContinuousMap.ext fun ⟨t, c, y⟩ => ?_))
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact congrArg (fun y => (toUnit f).1.2 (t, (0, y))) (G.apply_zero y)
  · refine Subtype.ext (Prod.ext (H.apply_one _) (ContinuousMap.ext fun ⟨t, c, y⟩ => ?_))
    exact congrArg (fun y => (toUnit f).1.2 (t, (0, y))) (G.apply_one y)

/-- **The morphisms over the link between cubes with constant maps to `v` and `w` are the paths from
`v` to `w`,** up to homotopy. -/
theorem exists_homotopyEquiv_path (v w : Link d n) :
    ∃ E : ContinuousMap.HomotopyEquiv (cubeAt v ⟶ cubeAt w) (Path v w), E.toFun = track :=
  ⟨⟨track, ofPath, homotopic_ofPath_track, by
    rw [show track.comp ofPath = .id (Path v w) from ContinuousMap.ext track_ofPath]⟩, rfl⟩

/-- The identities with two paths have the composite with the concatenated path. -/
theorem track_ofPath_comp (p : Path u v) (q : Path v w) :
    track (ofPath p ≫ ofPath q) = p.trans q := by
  refine Path.ext (funext fun t => ?_)
  rw [Path.trans_apply]
  change (if unitInterval.toNNReal t * (1 + 1) ≤ 1 then
    p (clamp (unitInterval.toNNReal t * (1 + 1))) else
      q (clamp (unitInterval.toNNReal t * (1 + 1) - 1))) = _
  have hc {s : ℝ≥0} {r : ℝ} (hr : r ∈ I) (h : (s : ℝ) = r) : clamp s = ⟨r, hr⟩ :=
    (congrArg (Set.projIcc 0 1 zero_le_one) h).trans (Set.projIcc_of_mem zero_le_one hr)
  have h2 : ((unitInterval.toNNReal t * (1 + 1) : ℝ≥0) : ℝ) = 2 * t := by
    push_cast [unitInterval.coe_toNNReal]
    ring
  have h1 : unitInterval.toNNReal t * (1 + 1) ≤ 1 ↔ (t : ℝ) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]
    constructor <;> intro h <;> linarith
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [dif_pos h, if_pos (h1.2 h), hc _ h2]
  · rw [dif_neg h, if_neg (h1.not.2 h), hc]
    rw [NNReal.coe_sub (le_of_not_ge (h1.not.2 h)), h2, NNReal.coe_one]

/-- **The path of a composite is the concatenation of the paths,** up to a homotopy that is
continuous in the two morphisms. -/
theorem homotopic_track_comp (u v w : Link d n) :
    (track.comp ⟨fun q : (cubeAt u ⟶ cubeAt v) × (cubeAt v ⟶ cubeAt w) => q.1 ≫ q.2,
      LinkManifold.continuous_comp _ _ _⟩).Homotopic
        ⟨fun q => (track q.1).trans (track q.2), Path.continuous_trans.comp
          (track.continuous.prodMap track.continuous)⟩ := by
  let c : C((cubeAt u ⟶ cubeAt v) × (cubeAt v ⟶ cubeAt w), cubeAt u ⟶ cubeAt w) :=
    ⟨fun q => q.1 ≫ q.2, LinkManifold.continuous_comp _ _ _⟩
  have h := (ContinuousMap.Homotopic.refl (track.comp c)).comp
    ((homotopic_ofPath_track (v := u) (w := v)).symm.prodMap
      (homotopic_ofPath_track (v := v) (w := w)).symm)
  have hT : (track.comp c).comp ((ofPath.comp track).prodMap (ofPath.comp track)) =
      ⟨fun q => (track q.1).trans (track q.2), Path.continuous_trans.comp
        (track.continuous.prodMap track.continuous)⟩ :=
    ContinuousMap.ext fun q => track_ofPath_comp (track q.1) (track q.2)
  exact hT ▸ h

end Supplements.OverLink

end
