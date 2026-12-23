import Canon.Lemmas.Links3.Proofs.Skein.RibbonIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing

/-!
# Motions of closed ribbon graphs in the cube

`Canon.Skein.RibbonTangle.RelIsotopic` joins ribbon graphs in the cube by smooth families of ribbon
graphs there that do not move near the free ends. For graphs without free ends it is isotopy in
space: space is squeezed into the cube, and so is every isotopy, while a graph in the cube is moved
inside it to its squeezed image. So such graphs are joined exactly if their pictures are isotopic.
The motions of graphs with free ends are the subject of
`Canon.Lemmas.Links2.Proofs.RibbonGraph.TangleMotion` and
`Canon.Lemmas.Links2.Proofs.RibbonGraph.RestingIsotopy`.

## Main definition and results

* `Published3.Links.CubeMotion.squeeze`: the squeeze of space into the cube.
* `Published3.Links.CubeMotion.relIsotopic_iff_isIsotopic`: for closed graphs in the cube the
  relation is isotopy of closed graphs in space.
* `Published3.Links.CubeMotion.relIsotopic_iff_isotopic`: and isotopy of their pictures.
-/

universe u v

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CubeMotion

open Canon (ClosedEmbeddedRibbonGraph CouponColour TangleEnd EmbeddedRibbonGraph
  contMDiff_tangentMap_family)
open Canon.GraphSplitting Canon.Skein Canon.Skein.RibbonTangle RibbonSkein.OtherBridge

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- How a coordinate is squeezed: not at all at the time `0`, into `(-1, 1)` at the time `1`. -/
def squeezeCoord (s x : ℝ) : ℝ :=
  (1 - Real.smoothTransition s) * x + Real.smoothTransition s * squashTo 0 3⁻¹ x

/-- Space squeezed in each coordinate, by a smooth family of injective immersions that begins with
the identity. -/
def squeeze (s : ℝ) : Space → Space := coordMap fun _ => squeezeCoord s

theorem contDiff_squeezeCoord : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeezeCoord p.1 p.2 :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_squashTo.comp contDiff_snd))

theorem deriv_squeezeCoord_pos (s x : ℝ) : 0 < deriv (squeezeCoord s) x := by
  have h := (((hasDerivAt_id x).const_mul (1 - Real.smoothTransition s)).add
    (((contDiff_squashTo (a := 0) (δ := 3⁻¹)).differentiable (by simp) x).hasDerivAt.const_mul
      (Real.smoothTransition s))).deriv
  rw [show deriv (squeezeCoord s) x = _ from h]
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  have h2 := deriv_squashTo_pos (a := 0) (δ := 3⁻¹) (by norm_num) x
  rcases h1.eq_or_lt with h1 | h1
  · simp [h1, h2]
  · nlinarith [mul_nonneg h0 h2.le]

theorem contMDiff_squeeze :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => squeeze p.1 p.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((contDiff_piLp 2).2 fun l => contDiff_squeezeCoord.comp
    (contDiff_fst.prodMk (contDiff_piLp_apply (p := 2) (i := l) |>.comp contDiff_snd))).contMDiff

theorem contMDiff_squeeze_at (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (squeeze s) :=
  contMDiff_squeeze.comp (contMDiff_const.prodMk contMDiff_id)

theorem injective_squeeze (s : ℝ) : Injective (squeeze s) :=
  injective_coordMap fun _ => (strictMono_of_deriv_pos (deriv_squeezeCoord_pos s)).injective

theorem injective_mfderiv_squeeze (s : ℝ) (x : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (squeeze s) x) :=
  (preservesOrientationAt_coordMap (fun _ => contDiff_squeezeCoord.comp
    (contDiff_prodMk_right s)) fun _ => deriv_squeezeCoord_pos s _).bijective.1

theorem squeeze_zero (x : Space) : squeeze 0 x = x := by
  ext i
  simp [squeeze, squeezeCoord]

theorem squeeze_one_mem (x : Space) : squeeze 1 x ∈ modelBox := fun i => by
  simpa [squeeze, squeezeCoord] using
    abs_squashTo_lt (a := 0) (δ := 3⁻¹) le_rfl (by norm_num) (x i)

theorem squeeze_mem (s : ℝ) {x : Space} (hx : x ∈ modelBox) : squeeze s x ∈ modelBox := fun i => by
  have h : |squashTo 0 3⁻¹ (x i)| < 1 := by
    simpa using abs_squashTo_lt (a := 0) (δ := 3⁻¹) le_rfl (by norm_num) (x i)
  exact abs_lt.2 (convex_Ioo (-1 : ℝ) 1 (abs_lt.1 (hx i)) (abs_lt.1 h)
    (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s) (by ring))

/-- The image of a graph under the squeeze. -/
def squeezed (s : ℝ) (G : Tangle κ Coupon) : Tangle κ Coupon :=
  G.map (contMDiff_squeeze_at s) (injective_squeeze s) (injective_mfderiv_squeeze s)

/-- The pieces of the image of a graph are the images of its pieces. -/
theorem hasPieces_squeezed (s : ℝ) {S G : Tangle κ Coupon}
    {loop : Fin G.numLoops → ℝ → TangentBundle (𝓡 3) Space}
    {edge : Fin G.numEdges → ℝ → TangentBundle (𝓡 3) Space}
    {coupon : Fin G.numCoupons → ℝ × ℝ → Space} (h : S.HasPieces G loop edge coupon) :
    (squeezed s S).HasPieces G (fun i t => tangentMap (𝓡 3) (𝓡 3) (squeeze s) (loop i t))
      (fun i t => tangentMap (𝓡 3) (𝓡 3) (squeeze s) (edge i t))
      fun c p => squeeze s (coupon c p) := by
  obtain ⟨eL, eE, eC, h1, h2, h3, hl, he, hc⟩ := h
  exact ⟨eL, eE, eC, h1, h2, h3, fun i t => congrArg (tangentMap (𝓡 3) (𝓡 3) _) (hl i t),
    fun i t ht => congrArg (tangentMap (𝓡 3) (𝓡 3) _) (he i t ht),
    fun c p hp => congrArg (squeeze s) (hc c p hp)⟩

/-- A graph in the cube is moved to its image under the squeeze. -/
theorem relIsotopic_squeezed {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (hT : T.1.image ⊆ modelBox) : RelIsotopic T.1 (squeezed 1 T.1) := by
  have hF := contMDiff_tangentMap_family contMDiff_squeeze
  have hzero : ∀ b : TangentBundle (𝓡 3) Space, tangentMap (𝓡 3) (𝓡 3) (squeeze 0) b = b :=
    fun b => by
      rw [show squeeze 0 = id from funext squeeze_zero, tangentMap_id]
      rfl
  have hp : T.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon :=
    ⟨.refl _, .refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact Motion.relIsotopic
    { loop := fun i p => tangentMap (𝓡 3) (𝓡 3) (squeeze p.1) (T.1.loop i p.2)
      edge := fun i p => tangentMap (𝓡 3) (𝓡 3) (squeeze p.1) (T.1.edge i p.2)
      coupon := fun c p => squeeze p.1 (T.1.coupon c p.2)
      smooth_loop := fun i => hF.comp (contDiff_fst.contMDiff.prodMk
        ((T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
      smooth_edge := fun i => hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
      smooth_coupon := fun c => contMDiff_squeeze.comp (contDiff_fst.contMDiff.prodMk
        ((T.1.smooth_coupon c).comp contDiff_snd.contMDiff))
      exists_tangle := fun s => ⟨squeezed s T.1, rfl, hasPieces_squeezed s hp⟩
      loop_zero := fun i t => hzero _
      edge_zero := fun i t _ => hzero _
      coupon_zero := fun c p _ => squeeze_zero _
      numEnds_eq := rfl
      hasPieces_one := hasPieces_squeezed 1 hp
      loop_mem := fun i s t => squeeze_mem s
        (hT (.inl (mem_iUnion.2 ⟨.inl i, t, mem_univ _, rfl⟩)))
      edge_mem := fun i s t ht => squeeze_mem s
        (hT (.inl (mem_iUnion.2 ⟨.inr i, t, Ioo_subset_Icc_self ht, rfl⟩)))
      coupon_mem := fun c s p hp => squeeze_mem s (hT (.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)))
      fixed_ends := ⟨1, one_pos, fun i b ⟨k, _⟩ => (Fin.cast T.2 k).elim0⟩ }

/-- An isotopy of closed graphs in space is squeezed to one in the cube. -/
theorem relIsotopic_squeezed_squeezed {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (h : T.IsIsotopic T') : RelIsotopic (squeezed 1 T.1) (squeezed 1 T'.1) := by
  induction h with
  | rel T T' h =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, h1⟩ := h
    have hF : ContMDiff (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) (squeeze 1)) :=
      (contMDiff_squeeze_at 1).contMDiff_tangentMap (by simp)
    exact Motion.relIsotopic
      { loop := fun i p => tangentMap (𝓡 3) (𝓡 3) (squeeze 1) (loop i p)
        edge := fun i p => tangentMap (𝓡 3) (𝓡 3) (squeeze 1) (edge i p)
        coupon := fun c p => squeeze 1 (coupon c p)
        smooth_loop := fun i => hF.comp (hl i)
        smooth_edge := fun i => hF.comp_contMDiffOn (he i)
        smooth_coupon := fun c => (contMDiff_squeeze_at 1).comp (hc c)
        exists_tangle := fun s => by
          obtain ⟨S, hS⟩ := hS s
          exact ⟨squeezed 1 S.1, S.2.trans T.2.symm, hasPieces_squeezed 1 hS⟩
        loop_zero := fun i t => congrArg _ (hl0 i t)
        edge_zero := fun i t ht => congrArg _ (he0 i t ht)
        coupon_zero := fun c p hp => congrArg _ (hc0 c p hp)
        numEnds_eq := T'.2.trans T.2.symm
        hasPieces_one := hasPieces_squeezed 1 h1
        loop_mem := fun i s t => squeeze_one_mem _
        edge_mem := fun i s t _ => squeeze_one_mem _
        coupon_mem := fun c s p _ => squeeze_one_mem _
        fixed_ends := ⟨1, one_pos, fun i b ⟨k, _⟩ => (Fin.cast T.2 k).elim0⟩ }
  | refl T => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Closed graphs in the cube are joined by motions there exactly if they are isotopic in
space.** -/
theorem relIsotopic_iff_isIsotopic {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (hT : T.1.image ⊆ modelBox) (hT' : T'.1.image ⊆ modelBox) :
    RelIsotopic T.1 T'.1 ↔ T.IsIsotopic T' :=
  ⟨fun h => (isIsotopic_of_relIsotopic h).2 T.2 T'.2, fun h =>
    (relIsotopic_squeezed hT).trans
      ((relIsotopic_squeezed_squeezed h).trans (relIsotopic_squeezed hT').symm)⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Every closed graph in space is upright in some chart. -/
theorem exists_isUprightIn_space (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space) :
    ∃ φ : SpaceChart (Manifold.Orientation.euclidean 3), IsUprightIn φ T :=
  exists_upright_chart T isOpen_univ (subset_univ _) contMDiffOn_id (injOn_id _) fun x _ => by
    rw [Manifold.Orientation.toOther_euclidean]
    exact Canon.isOrientationPreserving_id _ x

/-- **Closed graphs in the cube are joined by motions there exactly if their pictures are
isotopic.** -/
theorem relIsotopic_iff_isotopic
    {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space}
    (hT : T.1.image ⊆ modelBox) (hT' : T'.1.image ⊆ modelBox)
    {A B : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)}
    (hA : IsPictureOf T A) (hB : IsPictureOf T' B) :
    RelIsotopic T.1 T'.1 ↔ RibbonSkein.EmbeddedRibbonGraph.Isotopic A B :=
  (relIsotopic_iff_isIsotopic hT hT').trans
    (RibbonIsotopy.isIsotopic_iff_isotopic_of_upright exists_isUprightIn_space hA hB)

end Published3.Links.CubeMotion
