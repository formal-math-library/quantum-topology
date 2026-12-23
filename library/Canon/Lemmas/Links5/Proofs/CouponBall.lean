/-
The two balls with a coupon agree.
-/
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.Functor.Empty
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.Links5.Proofs.CouponBall.BallClass
import Canon.Lemmas.Links5.Proofs.CouponBall.Coupon
import Canon.Lemmas.Published5.CouponBall.Cobordism

/-!
# The two balls with a coupon agree

`Published5.IsCouponBall` is the ball with one coupon in the standard decorated sphere of a sequence
`U` of modules with signs.  The proofs use the ball `Canon.SphereRow.IsRayShift.couponBall`, in the
sphere of a row of points, whose boundary is parametrised through a shift of rays.  Up to one
relabelling of the sphere, which is the same for all morphisms, the two are diffeomorphic.

The notions differ in what they fix.  In the proofs the places of the row are arbitrary, and so is
the shift, which may braid the points; the relabelling makes up for both.  A shift may also move the
base point; the comparison is for those that keep it.

## Main results

* `Links5.exists_relabelling_couponBall`: the ball of the source is the one of the proofs.
* `Links5.exists_sphereRow`: there is a row for every standard sphere.
* `Links5.exists_isCouponBall`: the ball of the proofs is one of the source.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric CGP CGP.DecoratedSurface QuantumGroup.UnrolledSl2
open RibbonGraphB (unitSquare)
open Canon (collarModel unitBallDomain)
open Canon.SphereCurves (southPole)
open Skein (ofCoords3)
open CategoryTheory MonoidalCategory

noncomputable section

namespace Links5

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

attribute [local instance] Bridge.weightRibbon

omit [r.AtLeastTwo] in
/-- The product of a sequence of modules with signs as the object of a line of ends. -/
theorem signedProduct_eq (U : List (WeightModuleB r × Bool)) :
    Published5.signedProduct U = RibbonGraphB.tensorList (U.map (Canon.endObject id)) :=
  congrArg RibbonGraphB.tensorList (List.map_congr_left fun u _ => by
    obtain ⟨V, ε⟩ := u
    cases ε <;> rfl)

variable {U : List (WeightModuleB r × Bool)}

/-- The label of the coupon `f`. -/
def couponLabel (f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U) :
    Canon.CouponLabel (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) :=
  (Bridge.transfer r).boxLabel [] U rfl (signedProduct_eq U) f

variable {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
  {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0}
  {R : Canon.SphereRow r} {L : Canon.UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Canon.UnitSphere 2}
  {f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U}
  {M : DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0)}
  {W : Canon.DecoratedCobordism (DecoratedSurface.empty r).toOther
    (standardSphere U d hd h0).toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}
  {g : Canon.CouponColour (Canon.UnrolledWeightModule r) [] R.ends}

omit [NeZero r] in
/-- The ends with the colours and signs of the sequence. -/
theorem get_ends {t : List (Canon.TangleEnd (Canon.UnrolledWeightModule r))}
    (ht : t = U.map (Prod.map (Bridge.toOtherModule r).obj id)) (hn : t.length = U.length)
    (k : Fin t.length) :
    t.get k = (Bridge.toOtherObj U[Fin.cast hn k].1, U[Fin.cast hn k].2) := by
  refine (List.get_of_eq ht k).trans ?_
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

/-- The ball with a coupon, read in the library of the proofs and relabelled along the straightening
of the coupon and a shift of rays, is the ball with the coupon of the proofs. -/
theorem isDiffeomorphic_relabel_couponBall (hM : Published5.IsCouponBall f M)
    (hW : M.IsReading W J) (hn : R.ends.length = U.length)
    (hg : (⟨[], R.ends, g⟩ : Canon.CouponLabel (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r))) = couponLabel f)
    (hL : R.IsRayShift L) (hP : ∃ e ∈ R.ends, Projective e.1)
    {Ψ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → ℝ}
    (h : IsStraightening R.ends.length (fun k => if (R.ends.get k).2 then 1 else -1) Ψ Φ ρ)
    {Λ : Canon.DecoratedSurface.Relabelling (standardSphere U d hd h0).toOther R.sphere}
    (hΛ : Λ.toDiffeomorph = (sphereRestrict h.norm_turn).trans L) :
    ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel Λ).IsDiffeomorphic
      (hL.couponBall g hP) := by
  obtain ⟨-, hS, ι, hι, hcol, hfig, hweight⟩ := hM
  have hend := get_ends (congrArg Canon.CouponLabel.top hg) hn
  obtain ⟨φ, hφ, hφo⟩ := exists_ballMap hW.toIsPlainReading hι h.preserves h.norm_le
  let D := (W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel Λ
  let K := hL.couponBall g hP
  let φ' : D.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ K.Carrier := φ
  -- the boundary
  have hJout : ∀ y, W.bordism.outFace y = J (M.toBordismB.outEnd y) := fun y ↦
    (hW.outFace y).symm.trans (congrArg J (toOtherDiffeomorph_symm_outFace _ y))
  have hin : ∀ x, φ' (D.bordism.inFace x) = K.bordism.inFace x := fun x =>
    isEmptyElim (α := (Canon.ClosedOrientedManifold.empty 2).carrier) x
  have hout : ∀ y, φ' (D.bordism.outFace y) = K.bordism.outFace y := fun y => by
    refine unitBallDomain.val_injective ?_
    set u := (sphereRestrict h.norm_turn).symm (L.symm y) with hu
    have h1 : D.bordism.outFace y = J (M.toBordismB.outEnd u) := by
      refine Eq.trans ?_ (hJout u)
      show W.bordism.outFace (Λ.toDiffeomorph.symm y) = _
      rw [hΛ]
      rfl
    have h2 : ofCoords3 (ι (M.toBordismB.outEnd u)) = u.1 :=
      (congrArg ofCoords3 (Published5.CouponModel.apply_outEnd hcol u)).trans
        ((ofCoords3_spherePoint 1 u).trans (one_smul _ _))
    have h3 : Ψ u.1 = (L.symm y).1 := congrArg Subtype.val
      ((sphereRestrict h.norm_turn).apply_symm_apply (L.symm y))
    refine (congrArg (fun x => unitBallDomain.val (φ x)) h1).trans ((hφ _).trans ?_)
    rw [h2, h.sphere _ (norm_eq_of_mem_sphere u), h3]
    exact (hL.val_outFace y).symm
  have himm : ∀ p, Injective (mfderiv (collarModel 2) (collarModel 2) φ' p) := fun p =>
    (φ'.mfderivToContinuousLinearEquiv (by simp) p).injective
  obtain ⟨hf, hf'⟩ := freeEndsLie_map D K φ' hin hout himm
  -- the strands
  have hfig' : M.graph.figure.image ι = Published5.CouponModel.spaceFigure U (Arrow.mk f) :=
    hfig.trans (Published5.CouponModel.eq_spaceFigure U (p := Published5.realPoint U.length)
      (fun _ => rfl) (Arrow.mk f))
  have hstr : M.graph.IsStrandFollowedBy K.graph (J.trans φ) :=
    isStrandFollowedBy_graph hι hfig' hn hend g h (φ := J.trans φ) hφ
  -- the coupon
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hcoupon : ∀ c : Fin W.graph.numCoupons, ∃ σ, IsBaseChange σ ∧
      (∀ q ∈ Icc (0 : ℝ × ℝ) 1, φ (W.graph.coupon c q) = Canon.CouponBall.couponSquare (σ q)) ∧
      ((couponLabel f).bottom = (W.graph.label c).bottom →
        (couponLabel f).top = (W.graph.label c).top → couponLabel f = W.graph.label c) := by
    intro c
    obtain ⟨w, hw, ⟨τ, hτ, hq⟩, s, t, hX, hY, hl⟩ := hW.coupon c
    obtain ⟨hwf, hwφ⟩ := apply_coupon hfig hn h (φ := fun x => φ (J x)) hφ hw
    refine ⟨(fun q => (q.1, ρ q.2)) ∘ τ,
      (isBaseChange_height h.contDiff h.strictMonoOn h.zero h.one).comp hτ.isBaseChange,
      fun q hqI => ?_, fun hb ht => ?_⟩
    · have hm := hsq.superset (hτ.bijOn.mapsTo hqI)
      exact (congrArg φ (hq q hqI hm)).trans (hwφ ⟨τ q, hm⟩)
    · rw [hl] at hb ht ⊢
      have hobj : Function.Injective (Prod.map (Bridge.toOtherModule r).obj (id : Bool → Bool)) :=
        Function.Injective.prodMap (Bridge.moduleEquiv r).injective injective_id
      exact (Bridge.transfer r).boxLabel_eq (List.map_injective_iff.2 hobj hb)
        (List.map_injective_iff.2 hobj ht) hwf.symm
  choose σ hσ hσe hlab using hcoupon
  have hone : Subsingleton (Fin W.graph.numCoupons) := ⟨fun c c' => by
    have h1 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    obtain ⟨q, hq, e⟩ := (hσ c').bijOn.surjOn ((hσ c).bijOn.mapsTo h1)
    have e' : W.graph.coupon c 0 = W.graph.coupon c' q :=
      φ.injective ((hσe c 0 h1).trans ((congrArg _ e.symm).trans (hσe c' q hq).symm))
    exact congrArg Prod.fst (W.graph.injOn_coupon (x₁ := (c, 0)) (x₂ := (c', q)) h1 hq e')⟩
  obtain ⟨c₀⟩ : Nonempty (Fin W.graph.numCoupons) := by
    have h1 : _ ∈ (Published5.couponFigure f).2 := mem_singleton _
    rw [← hfig] at h1
    obtain ⟨w, hw, -⟩ := h1
    exact ⟨(hW.coupon_surj w hw).choose⟩
  let eC : Fin W.graph.numCoupons ≃ Fin K.graph.numCoupons :=
    Equiv.ofBijective (fun _ => (0 : Fin 1)) ⟨fun c c' _ => Subsingleton.elim c c',
      fun k => ⟨c₀, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  -- the graphs
  have hstr' : M.graph.IsStrandFollowedBy (W.graph.map φ'.contMDiff φ'.injective himm)
      (J.trans φ) :=
    hW.toIsFollowedBy.toIsStrandFollowedBy.map (T := M.graph) (J := J.trans φ)
      (ψ := Diffeomorph.refl _ _ _) (fun x => M.toBordismB.orientation.preservesAt_id x)
      (congrArg Prod.fst (ManifoldFigure.map_id M.graph.figure)) φ (fun _ => rfl) himm
  refine isDiffeomorphic_couponBall hL g hP (D := D) (hW.weight.trans hweight) φ' hφo hout ?_
  exact Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) φ'.contMDiff contMDiff_id
    (fun y => by rw [Canon.differential, mfderiv_id]; exact injective_id)
    (.of_tangentMap_eq (T' := W.graph.map φ'.contMDiff φ'.injective himm)
      (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl)
    (hstr'.isCarriedBy_of_coupons hstr hf hf' eC σ hσ hσe fun c hb ht =>
      hg.trans (hlab c ((congrArg _ hg).symm.trans hb) ((congrArg _ hg).symm.trans ht)))

/-- **The balls with a coupon agree.**  For every row of points with the colours, the signs and the
degrees of the sequence `U`, and every shift of rays that keeps the base point, one relabelling of
the standard sphere to the sphere of the row carries the ball with the coupon `f` of the source to
the ball with the coupon `f` of the proofs, for all `f`. -/
theorem exists_relabelling_couponBall
    (hends : R.ends = U.map (Prod.map (Bridge.toOtherModule r).obj id))
    (hn : R.ends.length = U.length) (hdeg : ∀ k, R.degree k = d (Fin.cast hn k))
    (hL : R.IsRayShift L) (hs : L southPole = southPole) (hP : ∃ e ∈ R.ends, Projective e.1) :
    ∃ Λ : Canon.DecoratedSurface.Relabelling (standardSphere U d hd h0).toOther R.sphere,
      ∀ (f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U)
        (M : DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0))
        (g : Canon.CouponColour (Canon.UnrolledWeightModule r) [] R.ends),
        Published5.IsCouponBall f M →
        (⟨[], R.ends, g⟩ : Canon.CouponLabel (Canon.UnrolledWeightModule r)
          (Canon.CouponColour (Canon.UnrolledWeightModule r))) = couponLabel f →
        ((M.toOther.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel Λ).IsDiffeomorphic
          (hL.couponBall g hP) := by
  obtain ⟨Ψ, Φ, ρ, h⟩ := exists_isStraightening R.ends.length
    (fun k => if (R.ends.get k).2 then 1 else -1) fun k => by split_ifs <;> norm_num
  obtain ⟨Λ, hΛ⟩ := exists_relabelling_standardSphere (h0 := h0) (hd := hd) hn
    (get_ends hends hn) hdeg hL hs h
  exact ⟨Λ, fun f M g hM hg =>
    isDiffeomorphic_relabel_couponBall hM M.isReading_toOther hn hg hL hP h hΛ⟩

omit [NeZero r] in
/-- The points of a standard sphere form a row, which needs no shift of rays when the points have
the places of the radial coupon. -/
theorem exists_sphereRow (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
    (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0) :
    ∃ (R : Canon.SphereRow r) (hn : R.ends.length = U.length),
      R.ends = U.map (Prod.map (Bridge.toOtherModule r).obj id) ∧
        (∀ k, R.degree k = d (Fin.cast hn k)) ∧
          R.IsRayShift (Diffeomorph.refl (𝓡 2) (Canon.UnitSphere 2) ∞) := by
  have hn : (U.map (Prod.map (Bridge.toOtherModule r).obj id)).length = U.length :=
    List.length_map _
  have hend := get_ends rfl hn
  refine ⟨⟨_, Canon.CouponBall.legAxis _, Canon.CouponBall.strictMono_legAxis _,
    fun k => d (Fin.cast hn k), fun k => ?_, ?_⟩, hn, rfl, fun _ => rfl,
      fun x => ?_, fun _ => rfl, fun _ => ?_⟩
  · rw [hend]
    exact (Bridge.weightDegree_toOtherObj _ _).2 (hd _)
  · rw [← h0]
    exact Fintype.sum_equiv (finCongr hn) _ _ fun k => by
      rw [hend]
      rfl
  · exact Canon.isOrientationPreserving_id (Canon.ManifoldOrientation.sphere 2) x
  · exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _

/-- Every label of a coupon without incoming strands is the label of a morphism. -/
theorem couponLabel_surjective {t : List (Canon.TangleEnd (Canon.UnrolledWeightModule r))}
    (ht : t = U.map (Prod.map (Bridge.toOtherModule r).obj id))
    (g : Canon.CouponColour (Canon.UnrolledWeightModule r) [] t) :
    ∃ f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U,
      (⟨[], t, g⟩ : Canon.CouponLabel (Canon.UnrolledWeightModule r)
        (Canon.CouponColour (Canon.UnrolledWeightModule r))) = couponLabel f := by
  subst ht
  obtain ⟨k, rfl⟩ := (Bridge.transfer r).translateCoupon_surjective (s := []) (t := U) g
  refine ⟨(RibbonGraphB.endsTensorIso (C := WeightModuleB r) []).hom ≫ k ≫
    (RibbonGraphB.endsTensorIso U).inv ≫ eqToHom (signedProduct_eq U).symm, ?_⟩
  have key : ∀ {A A' B B' Y : WeightModuleB r} (a : A ≅ A') (b : B ≅ B') (h : Y = B) (k : A' ⟶ B'),
      k = a.inv ≫ eqToHom rfl ≫ (a.hom ≫ k ≫ b.inv ≫ eqToHom h.symm) ≫ eqToHom h ≫ b.hom := by
    rintro A A' B B' _ a b rfl k
    simp
  exact congrArg (fun k : Canon.CouponColour (WeightModuleB r) [] U =>
    (⟨_, _, (Bridge.transfer r).translateCoupon k⟩ : Canon.CouponLabel
      (Canon.UnrolledWeightModule r) (Canon.CouponColour (Canon.UnrolledWeightModule r))))
        (key (RibbonGraphB.endsTensorIso []) (RibbonGraphB.endsTensorIso U) (signedProduct_eq U) k)

/-- **Every ball with a coupon of the proofs comes from the source**, when the shift of rays keeps
the base point: it is the ball with the coupon of a morphism, relabelled. -/
theorem exists_isCouponBall (hL : R.IsRayShift L) (hs : L southPole = southPole)
    (g : Canon.CouponColour (Canon.UnrolledWeightModule r) [] R.ends)
    (hP : ∃ e ∈ R.ends, Projective e.1) :
    ∃ (U : List (WeightModuleB r × Bool)) (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
      (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0)
      (f : 𝟙_ (WeightModuleB r) ⟶ Published5.signedProduct U)
      (M : DecoratedCobordism (DecoratedSurface.empty r) (standardSphere U d hd h0))
      (Λ : Canon.DecoratedSurface.Relabelling (standardSphere U d hd h0).toOther R.sphere),
      Published5.IsCouponBall f M ∧
        ((M.toOther.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel Λ).IsDiffeomorphic
          (hL.couponBall g hP) := by
  obtain ⟨U, hU⟩ := (Bridge.RibbonTransfer.bijective_map_ends (Φ := Bridge.toOtherModule r)
    (Bridge.moduleEquiv r).bijective).2 R.ends
  have hn : R.ends.length = U.length := (congrArg List.length hU.symm).trans (List.length_map _)
  have hend := get_ends hU.symm hn
  have hd : ∀ k : Fin U.length,
      WeightModuleB.hasDegree r (R.degree (Fin.cast hn.symm k)) U[k].1 := fun k => by
    have h := R.weightDegree_degree (Fin.cast hn.symm k)
    rw [hend] at h
    exact (Bridge.weightDegree_toOtherObj _ _).1 h
  have h0 : ∑ k : Fin U.length, (if U[k].2 then R.degree (Fin.cast hn.symm k)
      else -R.degree (Fin.cast hn.symm k)) = 0 := by
    rw [← R.sum_signedDegree]
    exact Fintype.sum_equiv (finCongr hn.symm) _ _ fun k => by
      rw [hend]
      rfl
  obtain ⟨f, hf⟩ := couponLabel_surjective hU.symm g
  have hp : ∃ k : Fin U.length, Projective U[k].1 := by
    obtain ⟨e, he, h⟩ := hP
    obtain ⟨k, rfl⟩ := List.get_of_mem he
    rw [hend] at h
    exact ⟨_, (Bridge.projective_toOtherObj_iff _).1 h⟩
  obtain ⟨B⟩ : Nonempty CGP.UnitBall.Model := by
    obtain ⟨W, ι, σ, h1, h2, h3, h4, h5⟩ := CGP.UnitBall.exists_ballBordism
    exact ⟨⟨W, ι, σ, h1, h2, h3, h4, h5⟩⟩
  let M := Published5.CouponModel.cobordism B U _ hd h0 f hp
  have hM : Published5.IsCouponBall f M :=
    ⟨⟨_, hd, h0, rfl⟩, rfl, B.ι, B.isSpaceModel, ⟨1 / 8, by norm_num, fun u hu x =>
      (B.ι_outCollar u hu x).trans (by simp [spherePoint])⟩,
      (Published5.CouponModel.image_figure_graph B U _ hd h0 f).trans
        (Published5.CouponModel.eq_spaceFigure U (fun _ => rfl) _).symm, rfl⟩
  obtain ⟨Λ, hΛ⟩ := exists_relabelling_couponBall (hd := hd) (h0 := h0) hU.symm hn (fun _ => rfl)
    hL hs hP
  exact ⟨U, _, hd, h0, f, M, Λ, hM, hΛ f M g hM hf⟩

end Links5
