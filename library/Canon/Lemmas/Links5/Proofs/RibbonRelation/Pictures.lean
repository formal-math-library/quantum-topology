import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Lemmas.RibbonGraph.InManifoldFigure

/-!
# Shown figures and pictures in a coordinate cube

A closed graph given by curves and squares has as its picture a graph which is a figure of space in
a coordinate cube exactly when it shows this figure in the cube.  So the part of a picture in the
cube may be exchanged by exchanging what the graph shows there.

## Main results

* `Links5.RibbonRelation.showsFigure_of_isPictureOf`: a graph shows what its picture is in a cube.
* `Links5.RibbonRelation.isPictureOf_of_showsFigure`: exchanging the part in the cube.
-/

universe v u w

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture IsPositiveEmbedding columnBox)
open RibbonGraphB (det3 unitSquare Figure IsSameCoupon ManifoldFigure)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o.toOther φ)
  {S R : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A B : RibbonGraphB.InManifold V o} {F : Figure V}

/-- The points of a figure in the cube are points of the graph. -/
theorem image_mem_strands
    (h : ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1) =
      Figure.image (𝓡 3) (boxSpace hφ).chart F)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ F.1) :
    (⟨(boxSpace hφ).chart z.1, (boxSpace hφ).push z.1 z.2.1, (boxSpace hφ).push z.1 z.2.2.1,
        z.2.2.2⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ A.strands ∧
      z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have hm : (⟨(boxSpace hφ).chart z.1, (boxSpace hφ).push z.1 z.2.1,
      (boxSpace hφ).push z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
      (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)).1 := by
    rw [h]
    exact ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hpz⟩ := hm.2
  exact ⟨hm.1, (boxSpace hφ).injOn (mem_univ _) (mem_univ _) hpz ▸ hp⟩

/-- **A graph shows what its picture is in a cube.** -/
theorem showsFigure_of_isPictureOf (hS : IsPictureOf S A)
    (h : ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1) =
      Figure.image (𝓡 3) (boxSpace hφ).chart F) :
    ShowsFigure φ (-1) 1 S F ∧ CouponsShown φ S (columnBox (-1) 1) := by
  have hK := boxSpace_chart_Icc hφ
  have hinj := hφ.1.injective
  -- a coupon of the graph that meets the cube is a square of the figure
  have hcoup : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.1.coupon c p ∈ φ '' columnBox (-1) 1 →
      ∃ w ∈ F.2, w.2 = labelArrow (S.1.label c) ∧
        IsSameCoupon ((boxSpace hφ).chart ∘ w.1) fun q : unitSquare => S.1.coupon c q := by
    intro c p hp hpK
    obtain ⟨q, hq⟩ := squarePoint_surjective ⟨p, hp⟩
    have hm : ((fun q : unitSquare => S.1.coupon c q), labelArrow (S.1.label c)) ∈
        (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)).2 := by
      refine ⟨?_, S.1.coupon c p, ⟨q, ?_⟩, hK ▸ hpK⟩
      · show _ ∈ A.coupons
        rw [hS.coupons_eq]
        exact ⟨c, rfl, IsSameCoupon.refl _⟩
      · exact congrArg (fun q : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c q) hq
    rw [h] at hm
    obtain ⟨w, hw, hcol, hsame⟩ := hm
    exact ⟨w, hw, hcol.symm, hsame⟩
  -- two squares of space with the same image in the manifold
  have hpull : ∀ {w : unitSquare → ℝ × ℝ × ℝ} {c₀ : Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)}
      {c}, (∀ q, φ (c₀ q) = S.1.coupon c q) →
      IsSameCoupon ((boxSpace hφ).chart ∘ w) (fun q : unitSquare => S.1.coupon c q) →
      IsSameCoupon (fun q : unitSquare => slabChart (-1) 1 (w q)) (c₀ ∘ squarePoint) := by
    rintro w c₀ c hc₀ ⟨ρ, hρ, hb⟩
    exact ⟨ρ, fun q => hinj ((hc₀ (squarePoint q)).trans (hρ q)), hb⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨c₀, l⟩ ⟨⟨c, hc⟩, q, hq⟩
    have hc₀ : ∀ q, φ (c₀ q) = S.1.coupon c q := fun q => (congrFun (congrArg Prod.fst hc) q).symm
    obtain ⟨w, hw, hcol, hsame⟩ := hcoup c q q.2 (by
      rw [← hc₀ q]
      exact mem_image_of_mem _ hq)
    exact ⟨w, hw, hcol.trans (congrArg labelArrow (congrArg Prod.snd hc)), hpull hc₀ hsame⟩
  · intro w hw
    have hm : ((boxSpace hφ).chart ∘ w.1, w.2) ∈
        (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)).2 := by
      rw [h]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    obtain ⟨hwA, x, ⟨q, hq⟩, hxK⟩ := hm
    change _ ∈ A.coupons at hwA
    rw [hS.coupons_eq] at hwA
    obtain ⟨c, hcol, hsame⟩ := hwA
    have hrange : ∀ q : Icc (0 : ℝ × ℝ) 1, ∃ y, φ y = S.1.coupon c q := fun q => by
      obtain ⟨q', hq'⟩ := squarePoint_surjective q
      obtain ⟨q'', hq''⟩ := hsame.range_eq ▸ mem_range_self (f := fun q : unitSquare =>
        S.1.coupon c q) q'
      exact ⟨slabChart (-1) 1 (w.1 q''),
        hq''.trans (congrArg (fun q : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c q) hq')⟩
    choose c₀ hc₀ using hrange
    obtain ⟨q₁, hq₁⟩ : x ∈ range fun q : unitSquare => S.1.coupon c q :=
      hsame.range_eq ▸ ⟨q, hq⟩
    refine ⟨(c₀, S.1.label c), ⟨⟨c, Prod.ext (funext fun q => (hc₀ q).symm) rfl⟩,
      squarePoint q₁, ?_⟩, hcol, hpull hc₀ hsame.symm⟩
    obtain ⟨y, hy, hyx⟩ := hK ▸ hxK
    have : φ (c₀ (squarePoint q₁)) = φ y := (hc₀ _).trans (hq₁.trans hyx.symm)
    show c₀ (squarePoint q₁) ∈ columnBox (-1) 1
    rwa [hinj this]
  · ext x
    constructor
    · rintro ⟨d, ⟨hd, hx⟩, rfl⟩
      obtain ⟨e, t, ht, r, hr, h1, -, -, -⟩ := exists_param_of_mem_ribbons hd
      obtain ⟨n, hn⟩ := hS.strand_mem e t ht 1 one_pos
      have hm : (⟨S.1.curve e t, (1 : ℝ) • S.1.velocity e t, n, S.1.strandColour e⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
          (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)).1 :=
        ⟨hn, by rw [hK, h1]; exact mem_image_of_mem _ hx⟩
      rw [h] at hm
      obtain ⟨z, hz, hzn⟩ := hm
      exact ⟨z, hz, hinj ((congrArg Sigma.fst hzn).trans h1)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzA, hzI⟩ := image_mem_strands hφ h hz
      obtain ⟨e, t, ht, -, -, hx, -⟩ := hS.exists_strand _ hzA
      have hs : slabChart (-1) 1 z.1 ∈ (spacePicture φ S).ribbonSet := by
        rw [ribbonSet_spacePicture hφ]
        exact mem_iUnion.2 ⟨e, t, ht, hx.symm⟩
      obtain ⟨d, hd, hdz⟩ := hs
      refine ⟨d, ⟨hd, ?_⟩, hdz⟩
      rw [show d.framed.proj = slabChart (-1) 1 z.1 from hdz,
        ← image_slabChart_Icc neg_one_lt_one']
      exact mem_image_of_mem _ hzI
  · rintro d hd z hz hdz
    have hdp := direction_proj_of_mem_ribbons hinj hd
    obtain ⟨e, t, ht, r, hr, hde⟩ := hd
    obtain ⟨hzA, hzI⟩ := image_mem_strands hφ h hz
    obtain ⟨e', t', ht', r', hr', hx, hτ, hcol, hpos⟩ := hS.exists_strand _ hzA
    obtain ⟨⟨x, u⟩, ⟨x', u'⟩, col⟩ := d
    obtain rfl : x = slabChart (-1) 1 z.1 := hdz
    obtain rfl : x' = slabChart (-1) 1 z.1 := hdp
    have hcur : S.1.curve e t = S.1.curve e' t' :=
      (congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => d.1.proj) hde).symm.trans hx
    obtain ⟨rfl, -⟩ := S.1.exists_shift_of_curve_eq ht ht' hcur
    have hvel := S.1.velocity_eq_of_curve_eq ht ht' hcur
    have hband := S.1.band_eq_of_curve_eq ht ht' hcur
    have hu : (mfderiv (𝓡 3) (𝓡 3) φ (slabChart (-1) 1 z.1) u : EuclideanSpace ℝ (Fin 3)) =
        (S.1.band e t').2 :=
      (congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M =>
        (d.1.2 : EuclideanSpace ℝ (Fin 3))) hde).trans
        (congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : EuclideanSpace ℝ (Fin 3))) hband)
    have hu' : (mfderiv (𝓡 3) (𝓡 3) φ (slabChart (-1) 1 z.1) u' : EuclideanSpace ℝ (Fin 3)) =
        r • S.1.velocity e t' :=
      (congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M =>
        (d.2.1.2 : EuclideanSpace ℝ (Fin 3))) hde).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v) hvel)
    have hτ' : slabLinear (-1) 1 z.2.1 = (r' / r) • u' := by
      refine (hφ.bijective_mfderiv (slabChart (-1) 1 z.1)).1 ?_
      refine (slabSpace_push hφ neg_one_lt_one' z.1 z.2.1).symm.trans (hτ.trans ?_)
      refine Eq.trans ?_ (map_smul _ (r' / r) u').symm
      refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (r' / r) • v) hu').symm
      rw [smul_smul, div_mul_cancel₀ _ hr.ne']
    obtain ⟨v, rfl⟩ := slabLinear_surjective neg_one_lt_one'.ne u
    have hdet : 0 < det3 z.2.1 v z.2.2.1 := by
      refine ((boxSpace hφ).isPositiveFrame_push_iff (mem_univ z.1) _ _ _).1 ?_
      rw [show (boxSpace hφ).push z.1 v = (S.1.band e t').2 from
        (slabSpace_push hφ neg_one_lt_one' z.1 v).trans hu]
      exact hpos
    refine ⟨(congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => d.2.2) hde).trans hcol.symm,
      ⟨r' / r, div_pos hr' hr, (fderiv_slabChart _ _).trans hτ'⟩, ?_⟩
    have hinv : ∀ w w' : EuclideanSpace ℝ (Fin 3), w = (r' / r) • w' → w' = (r / r') • w := by
      rintro w w' rfl
      rw [smul_smul, div_mul_div_cancel₀ hr'.ne', div_self hr.ne', one_smul]
    obtain rfl : u' = slabLinear (-1) 1 ((r / r') • z.2.1) := by
      rw [map_smul]
      exact hinv _ _ hτ'
    rw [fderiv_slabChart]
    refine lt_of_lt_of_eq ?_ (det_slabLinear ((r / r') • z.2.1) v z.2.2.1).symm
    have hmul := mul_pos (div_pos hr hr') hdet
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmul ⊢
    linarith
  · intro c p hp hpK p' hp'
    obtain ⟨w, -, -, hsame⟩ := hcoup c p hp hpK
    obtain ⟨q, hq⟩ := squarePoint_surjective ⟨p', hp'⟩
    obtain ⟨q', hq'⟩ := hsame.range_eq ▸ mem_range_self (f := fun q : unitSquare =>
      S.1.coupon c q) q
    exact ⟨slabChart (-1) 1 (w.1 q'), hq'.trans
      (congrArg (fun q : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c q) hq)⟩

/-- A tangent vector carried into space by the inverse of a chart and back. -/
theorem push_pull_of_eq (Φ : SpaceChart o) {x : M} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Φ.nhd) (hx : x = Φ.chart p) (v : EuclideanSpace ℝ (Fin 3)) :
    Φ.push p (Φ.pull x v) = v := by
  have h := Φ.push_pull (x := x) ⟨p, hp, hx.symm⟩ v
  rwa [hx, Φ.inv_chart hp, ← hx] at h

/-- Two graphs that agree in a region have the same coupons there. -/
theorem exists_coupon_of_restrict_eq {U : Set M}
    (h : (RibbonPicture.ofGraph S.1).restrict U = (RibbonPicture.ofGraph R.1).restrict U)
    {c : Fin S.1.numCoupons} {w : (unitSquare → M) × Arrow V}
    (hcol : w.2 = labelArrow (S.1.label c))
    (hsame : IsSameCoupon (fun q : unitSquare => S.1.coupon c q) w.1)
    (hw : (range w.1 ∩ U).Nonempty) :
    ∃ c', w.2 = labelArrow (R.1.label c') ∧
      IsSameCoupon (fun q : unitSquare => R.1.coupon c' q) w.1 := by
  obtain ⟨x, hx, hxU⟩ := hw
  obtain ⟨q, hq⟩ : x ∈ range fun q : unitSquare => S.1.coupon c q := hsame.range_eq ▸ hx
  have hm : ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c p), S.1.label c) ∈
      ((RibbonPicture.ofGraph S.1).restrict U).coupons :=
    ⟨⟨c, rfl⟩, squarePoint q, show S.1.coupon c q ∈ U from
      (show S.1.coupon c q = x from hq) ▸ hxU⟩
  rw [h] at hm
  obtain ⟨⟨c', hc'⟩, -⟩ := hm
  have hfun : (fun q : unitSquare => R.1.coupon c' q) = fun q : unitSquare => S.1.coupon c q :=
    funext fun q => congrFun (congrArg Prod.fst hc') (squarePoint q)
  exact ⟨c', hcol.trans (congrArg labelArrow (congrArg Prod.snd hc').symm), hfun ▸ hsame⟩

/-- **Exchanging the part in the cube.** A graph that agrees with `S` outside a cube and shows a
figure in it has as its picture the graph that agrees outside with the picture of `S` and is this
figure inside. -/
theorem isPictureOf_of_showsFigure (hS : IsPictureOf S A)
    (hRS : (RibbonPicture.ofGraph R.1).restrict (φ '' columnBox (-1) 1)ᶜ =
      (RibbonPicture.ofGraph S.1).restrict (φ '' columnBox (-1) 1)ᶜ)
    (hBA : ManifoldFigure.part B.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ =
      ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ)
    (hB : ManifoldFigure.part B.figure ((boxSpace hφ).chart '' Icc 0 1) =
      Figure.image (𝓡 3) (boxSpace hφ).chart F)
    (hR : ShowsFigure φ (-1) 1 R F) (hc : CouponsShown φ R (columnBox (-1) 1)) :
    IsPictureOf R B := by
  have hK := boxSpace_chart_Icc hφ
  have hcoup : B.coupons = {w | ∃ c, w.2 = labelArrow (R.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => R.1.coupon c q) w.1} := by
    have hne : ∀ {w : (unitSquare → M) × Arrow V}, ¬(range w.1 ∩ φ '' columnBox (-1) 1).Nonempty →
        (range w.1 ∩ (φ '' columnBox (-1) 1)ᶜ).Nonempty := fun {w} hw =>
      let q₀ : unitSquare := ⟨0, ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩
      ⟨w.1 q₀, mem_range_self _, fun hq => hw ⟨w.1 q₀, mem_range_self _, hq⟩⟩
    ext w
    by_cases hw : (range w.1 ∩ φ '' columnBox (-1) 1).Nonempty
    · have h1 := mem_image_coupons_iff hφ hR hc (w := w)
      rw [← hB, hK] at h1
      exact ⟨fun h => (h1.1 ⟨h, hw⟩).1, fun h => (h1.2 ⟨h, hw⟩).1⟩
    · have hw' := hne hw
      constructor
      · intro h
        have hm : w ∈ (ManifoldFigure.part B.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ).2 :=
          ⟨h, by rwa [hK]⟩
        rw [hBA] at hm
        have hA : w ∈ A.coupons := hm.1
        rw [hS.coupons_eq] at hA
        obtain ⟨c, hcol, hsame⟩ := hA
        exact exists_coupon_of_restrict_eq hRS.symm hcol hsame hw'
      · rintro ⟨c, hcol, hsame⟩
        have hA : w ∈ A.coupons := by
          rw [hS.coupons_eq]
          exact exists_coupon_of_restrict_eq hRS hcol hsame hw'
        have hm : w ∈ (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ).2 :=
          ⟨hA, by rwa [hK]⟩
        rw [← hBA] at hm
        exact hm.1
  have hstr : ∀ z ∈ B.strands, ∃ e, ∃ t ∈ R.1.domain e, ∃ r : ℝ, 0 < r ∧
      z.1 = R.1.curve e t ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • R.1.velocity e t ∧
        z.2.2.2 = R.1.strandColour e ∧
        IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 (R.1.band e t).2 z.2.2.1) := by
    intro z hz
    by_cases hzK : z.1 ∈ (boxSpace hφ).chart '' Icc 0 1
    · have hm : z ∈ (ManifoldFigure.part B.figure ((boxSpace hφ).chart '' Icc 0 1)).1 := ⟨hz, hzK⟩
      rw [hB] at hm
      obtain ⟨z₀, hz₀, rfl⟩ := hm
      obtain ⟨hI, e, t, ht, hx⟩ := exists_strand_of_mem hφ hR hz₀
      obtain ⟨hcol, r, hr, hτ, hdet⟩ := (shows_data hφ hR e ht hI hx).2 z₀ hz₀ rfl
      have hback := push_pull_of_eq (boxSpace hφ) (mem_univ z₀.1) hx
      refine ⟨e, t, ht, r, hr, hx.symm, ?_, hcol, ?_⟩
      · show (boxSpace hφ).push z₀.1 z₀.2.1 = _
        rw [hτ, map_smul, hback]
      · have hpos : ∀ (v : ℝ × ℝ × ℝ) (b : EuclideanSpace ℝ (Fin 3)),
            (boxSpace hφ).push z₀.1 v = b → 0 < det3 z₀.2.1 v z₀.2.2.1 →
            IsPositiveFrame (o.toFun ((boxSpace hφ).chart z₀.1))
              (frame3 (x := (boxSpace hφ).chart z₀.1) ((boxSpace hφ).push z₀.1 z₀.2.1) b
                ((boxSpace hφ).push z₀.1 z₀.2.2.1)) := by
          rintro v _ rfl hv
          exact ((boxSpace hφ).isPositiveFrame_push_iff (mem_univ z₀.1) _ _ _).2 hv
        refine hpos _ _ (hback _) ?_
        rw [hτ]
        have hmul := mul_pos hr hdet
        simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmul ⊢
        linarith
    · have hm : z ∈ (ManifoldFigure.part B.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ).1 := ⟨hz, hzK⟩
      rw [hBA] at hm
      obtain ⟨e, t, ht, r, hr, hx, hτ, hcol, hpos⟩ := hS.exists_strand z hm.1
      obtain ⟨e', t', ht', r', hr', hx', hτ', hb', hcol'⟩ := exists_eq_of_restrict_eq hRS.symm e ht
        (by rw [← hK, ← hx]; exact hzK)
      refine ⟨e', t', ht', r * r', mul_pos hr hr', hx.trans hx', ?_, hcol.trans hcol', ?_⟩
      · refine hτ.trans ?_
        refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v) hτ').trans ?_
        exact smul_smul r r' _
      · rw [← hb']
        exact hpos
  have hmem : ∀ e, ∀ t ∈ R.1.domain e, ∀ r : ℝ, 0 < r → ∃ n : EuclideanSpace ℝ (Fin 3),
      (⟨R.1.curve e t, r • R.1.velocity e t, n, R.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ B.strands := by
    intro e t ht r hr
    by_cases hx : R.1.curve e t ∈ (boxSpace hφ).chart '' Icc 0 1
    · obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨⟨z, hz, hzp⟩, hdata⟩ := shows_data hφ hR e ht hp hpx.symm
      obtain ⟨hcol, r₀, hr₀, hτ, -⟩ := hdata z hz hzp
      subst hzp
      have hzB := RibbonGraphB.InManifold.smul_tangent_mem_strands B
        (image_mem_strands hφ hB hz).1 (div_pos hr hr₀)
      refine ⟨(boxSpace hφ).push z.1 z.2.2.1, ?_⟩
      have hback := push_pull_of_eq (boxSpace hφ) (mem_univ z.1) hpx.symm
      convert hzB using 1
      refine RibbonGraphB.sigma_tangent_ext hpx.symm (Prod.ext ?_ (Prod.ext rfl hcol.symm))
      show r • R.1.velocity e t = (r / r₀) • (boxSpace hφ).push z.1 z.2.1
      rw [hτ, map_smul, hback, smul_smul, div_mul_cancel₀ _ hr₀.ne']
    · obtain ⟨e', t', ht', r', hr', hx', hτ', -, hcol'⟩ := exists_eq_of_restrict_eq hRS e ht
        (by rw [← hK]; exact hx)
      obtain ⟨n, hn⟩ := hS.strand_mem e' t' ht' (r * r') (mul_pos hr hr')
      have hnA : (⟨R.1.curve e t, r • R.1.velocity e t, n, R.1.strandColour e⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ A.strands := by
        convert hn using 1
        refine RibbonGraphB.sigma_tangent_ext hx' (Prod.ext ?_ (Prod.ext rfl hcol'))
        exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v) hτ').trans (smul_smul r r' _)
      have hm : (⟨R.1.curve e t, r • R.1.velocity e t, n, R.1.strandColour e⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
          (ManifoldFigure.part A.figure ((boxSpace hφ).chart '' Icc 0 1)ᶜ).1 := ⟨hnA, hx⟩
      rw [← hBA] at hm
      exact ⟨n, hm.1⟩
  refine ⟨?_, hcoup, hstr, hmem⟩
  rw [← B.support_eq_carrier, B.support_eq_figure]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨e, t, ht, -, -, hx, -⟩ := hstr z hz
      exact mem_iUnion.2 ⟨e, t, ht, hx.symm⟩
    · intro hx
      obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := hmem e t ht 1 one_pos
      exact ⟨_, hn, rfl⟩
  · ext x
    rw [hcoup]
    constructor
    · intro hx
      obtain ⟨w, ⟨c, -, hsame⟩, hxw⟩ := mem_iUnion₂.1 hx
      rw [hsame.range_eq] at hxw
      obtain ⟨q, rfl⟩ := hxw
      exact mem_iUnion.2 ⟨c, q, (squarePoint q).2, rfl⟩
    · intro hx
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq⟩ := squarePoint_surjective ⟨p, hp⟩
      exact mem_iUnion₂.2 ⟨(fun q : unitSquare => R.1.coupon c q, labelArrow (R.1.label c)),
        ⟨c, rfl, IsSameCoupon.refl _⟩, q,
        congrArg (fun q : Icc (0 : ℝ × ℝ) 1 => R.1.coupon c q) hq⟩

end Links5.RibbonRelation
