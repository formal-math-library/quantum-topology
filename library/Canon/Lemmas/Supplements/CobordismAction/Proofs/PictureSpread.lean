import Canon.CobordismSingularities.Collar.Proofs.ProductAlgebra
import Canon.CobordismSingularities.Test.Proofs.LinearMove
import Canon.Lemmas.Supplements.CobordismAction.PictureImage
import Canon.Lemmas.Supplements.CobordismAction.PictureMotion

/-!
# Spreading the positions of bordisms with pictures

The straight path from the identity of `ℝ^∞` to the map that puts the coordinate `i` in the place
`ι i > i` consists of linear maps that are injective on finitely supported sequences.  It moves the
framed bordisms with pictures naturally to ones whose positions use the places `ι i` alone.

## Main definitions

* `Supplements.placePath ι`: the path to the map that puts the coordinate `i` in the place `ι i`.
* `Supplements.spreadMotion ι`: the motion.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory Bundle Function HigherBord HigherFusion CobordismSingularities
  CobordismSingularities.Collar

noncomputable section

namespace Supplements

variable {l l' m m' r : ℕ} {k k' : Fin 3 → ℕ} {J : Cell} {ι : ℕ → ℕ}

/-- The point at the time `t` of the straight path from a sequence to the one with its entries in
their new places. -/
def placePath (ι : ℕ → ℕ) (t : ℝ) (v : ℕ → ℝ) : ℕ → ℝ := (1 - t) • v + t • push ι v

/-- The path starts at the identity. -/
theorem placePath_zero (v : ℕ → ℝ) : placePath ι 0 v = v := by
  simp [placePath]

/-- The path ends with the entries in their new places. -/
theorem placePath_one (v : ℕ → ℝ) : placePath ι 1 v = push ι v := by
  simp [placePath]

/-- The path consists of additive maps. -/
theorem placePath_add (t : ℝ) (v v' : ℕ → ℝ) :
    placePath ι t (v + v') = placePath ι t v + placePath ι t v' := by
  have h : push ι (v + v') = push ι v + push ι v' := by
    rw [push, push, push, ← Function.extend_add, add_zero]
  simp only [placePath, h, smul_add]
  abel

/-- The path consists of linear maps. -/
theorem placePath_smul (t c : ℝ) (v : ℕ → ℝ) : placePath ι t (c • v) = c • placePath ι t v := by
  have h : push ι (c • v) = c • push ι v := by
    rw [push, push, ← Function.extend_smul, smul_zero]
  simp only [placePath, h, smul_add, smul_comm c]

/-- The path is injective on finitely supported sequences when the places go up. -/
theorem placePath_injective (hι : Injective ι) (hlt : ∀ i, i < ι i) {t : ℝ} {v v' : Fin r → ℝ}
    (h : placePath ι t (extendZero r v) = placePath ι t (extendZero r v')) : v = v' := by
  refine extendZero_injective r (sub_eq_zero.1 ?_)
  set w : ℕ → ℝ := extendZero r v - extendZero r v' with hw
  have hz : placePath ι t w = 0 := by
    rw [hw, sub_eq_add_neg, ← neg_one_smul ℝ, placePath_add, placePath_smul, h, neg_one_smul,
      add_neg_cancel]
  rcases eq_or_ne t 0 with rfl | ht
  · rwa [placePath_zero] at hz
  suffices key : ∀ n i, r ≤ i + n → w i = 0 from funext fun i => key r i (Nat.le_add_left r i)
  intro n
  induction n with
  | zero => exact fun i hi => by simp [hw, extendZero, Nat.not_lt.2 (show r ≤ i from hi)]
  | succ n ih =>
    intro i hi
    have h2 := congrFun hz (ι i)
    simp only [placePath, Pi.add_apply, Pi.smul_apply, smul_eq_mul, push_apply hι,
      Pi.zero_apply] at h2
    rw [ih (ι i) (by have := hlt i; omega), mul_zero, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left ht

/-- A bound for the places of the first coordinates. -/
def placeBound (ι : ℕ → ℕ) (r : ℕ) : ℕ := r + ∑ i ∈ Finset.range r, (ι i + 1)

/-- The first coordinates have places below the bound. -/
theorem lt_placeBound {i : ℕ} (hi : i < r) : ι i < placeBound ι r := by
  have h := Finset.single_le_sum (f := fun i => ι i + 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hi)
  simp only [placeBound]
  omega

/-- The path moves a vector of `ℝ^r` in a fixed `ℝ^R`. -/
theorem placePath_extendZero (hι : Injective ι) (r : ℕ) (t : ℝ) (v : Fin r → ℝ) :
    placePath ι t (extendZero r v) =
      extendZero (placeBound ι r) fun i => placePath ι t (extendZero r v) i := by
  funext j
  by_cases hj : j < placeBound ι r
  · simp [extendZero, hj]
  · have h1 : ¬ j < r := fun h => hj (h.trans_le (Nat.le_add_right _ _))
    have h2 : push ι (extendZero r v) j = 0 := by
      by_cases h : j ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := h
        rw [push_apply hι]
        exact dif_neg fun hi => hj (lt_placeBound hi)
      · exact push_apply_of_notMem h _
    simp [placePath, extendZero, hj, h1, h2]

/-- The linear maps of the path on `ℝ^r`. -/
def placeMap (ι : ℕ → ℕ) (r : ℕ) (t : ℝ) : (Fin r → ℝ) →L[ℝ] Fin (placeBound ι r) → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => placePath ι t (extendZero r v) i
      map_add' := fun v v' => by
        have h : extendZero r (v + v') = extendZero r v + extendZero r v' := by
          funext i
          by_cases h : i < r <;> simp [extendZero, h]
        rw [h, placePath_add]
        rfl
      map_smul' := fun c v => by
        have h : extendZero r (c • v) = c • extendZero r v := by
          funext i
          by_cases h : i < r <;> simp [extendZero, h]
        rw [h, placePath_smul]
        rfl }

/-- The linear maps depend smoothly on the time. -/
theorem contDiff_placeMap (ι : ℕ → ℕ) (r : ℕ) : ContDiff ℝ ∞ (placeMap ι r) :=
  contDiff_clm_apply_iff.2 fun _ => contDiff_pi.2 fun _ =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)

/-- The linear maps are injective. -/
theorem injective_placeMap (hι : Injective ι) (hlt : ∀ i, i < ι i) (r : ℕ) (t : ℝ) :
    Injective (placeMap ι r t) := fun v v' h => placePath_injective hι hlt (t := t) (by
  rw [placePath_extendZero hι, placePath_extendZero hι r t v']
  exact congrArg (extendZero _) h)

/-- The graphs of framed bordisms with the positions moved at the times of a simplex of the
interval. -/
def spreadFrames (ι : ℕ → ℕ) (θ : Fin (l + 1) →o Fin 2) : FramedGraph l → FramedGraph l :=
  Test.seqMove fun s => placePath ι (motionTime θ s)

/-- The points of bordisms with the positions moved at the times of a simplex of the interval. -/
def spreadPoint (ι : ℕ → ℕ) (θ : Fin (l + 1) →o Fin 2) (x : TotalInf 3 l) : TotalInf 3 l :=
  (placePath ι (motionTime θ x.2.2) x.1, x.2)

section Family

variable (hι : Injective ι) (hlt : ∀ i, i < ι i) (θ : Fin (l + 1) →o Fin 2)

include hι hlt

/-- A framed family with moved positions is one. -/
theorem exists_spread (σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) (placeBound ι r) 3 3 k l,
      τ.I = σ.I ∧ τ.graphInf = spreadFrames ι θ '' σ.graphInf := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_placeMap ι r).continuous.continuousOn
  exact Test.exists_strSimplex_linearMove
    ((contDiff_placeMap ι r).comp (contDiff_ambientTime θ))
    (fun _ => injective_placeMap hι hlt r _) (fun s => hB _ (ambientTime_mem_Icc θ s))
    (f := fun s => placePath ι (motionTime θ s)) (fun _ v => placePath_extendZero hι r _ v) σ

/-- The spread of the positions is a change of positions with a smooth inverse. -/
theorem exists_isRepositioning (σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l) :
    ∃ b, IsRepositioning σ.graphInf (spreadFrames ι θ) (spreadPoint ι θ) b := by
  obtain ⟨L, hL, hLA⟩ := exists_contDiff_leftInverse
    ((contDiff_placeMap ι r).comp (contDiff_ambientTime θ)) fun _ => injective_placeMap hι hlt r _
  have hback : ∀ (s : ExtSimplex l) (v : Fin r → ℝ),
      L s.1 (fun i : Fin (placeBound ι r) => placePath ι (motionTime θ s) (extendZero r v) i) = v :=
    fun s v => hLA s.1 v
  have hcoord : ∀ i, Continuous fun v : Fin r → ℝ => extendZero r v i := fun i => by
    unfold extendZero
    split
    · exact continuous_apply _
    · exact continuous_const
  let T : ∀ r' : ℕ, (Fin r → ℝ) →L[ℝ] Fin r' → ℝ := fun r' => ContinuousLinearMap.pi fun i =>
    if h : (i : ℕ) < r then ContinuousLinearMap.proj (⟨i, h⟩ : Fin r) else 0
  have hT : ∀ r' v, T r' v = fun i : Fin r' => extendZero r v i := fun r' v => funext fun i => by
    by_cases h : (i : ℕ) < r <;> simp [T, extendZero, h]
  refine ⟨fun y => (extendZero r (L y.2.2.1 fun i => y.1 i), y.2), ?_, ?_, ?_, fun _ => rfl, ?_, ?_,
    fun r' => ⟨placeBound ι r, fun e => (T r' (L e.2.2 e.1), e.2), ?_, fun y => ?_, ?_⟩⟩
  · exact fun w _ => rfl
  · exact fun w _ => rfl
  · exact fun w _ => rfl
  · refine Continuous.prodMk (continuous_pi fun i => (hcoord i).comp ?_) continuous_snd
    exact (hL.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp
      continuous_snd))).clm_apply (continuous_pi fun j => (continuous_apply _).comp continuous_fst)
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact Prod.ext (congrArg (extendZero r) (hback q.1.1.2.2 q.1.1.1)) rfl
  · exact ((T r').contDiff.comp ((hL.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      contDiff_fst)).prodMk contDiff_snd
  · exact Prod.ext (hT r' _).symm rfl
  · rintro _ ⟨q, rfl⟩
    set e : Ambient (placeBound ι r) 3 l :=
      headPoint (placeBound ι r) (spreadPoint ι θ q.1.1.toInf) with he
    let pr : Ambient (placeBound ι r) 3 l →L[ℝ] Fin (l + 1) → ℝ :=
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin (placeBound ι r) → ℝ) _)
    have hd : HasFDerivAt
        (fun e : Ambient (placeBound ι r) 3 l => (T r' (L (pr e) e.1), e.2)) _ e :=
      ((T r').hasFDerivAt.comp e (((hL.differentiable (by simp) (pr e)).hasFDerivAt.comp e
        pr.hasFDerivAt).clm_apply hasFDerivAt_fst)).prodMk hasFDerivAt_snd
    have hv : L (pr e) (headVector l (placeBound ι r)
        (spreadFrames ι θ ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q)).1.2).1 =
          q.1.2.1 := hback q.1.1.2.2 q.1.2.1
    change fderiv ℝ (fun e : Ambient (placeBound ι r) 3 l => (T r' (L (pr e) e.1), e.2)) e _ = _
    rw [hd.fderiv]
    refine Prod.ext ?_ rfl
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine (congrArg (T r') (Eq.trans ?_ hv)).trans (hT r' _)
    rw [add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply (fderiv ℝ L (pr e)) pr,
      show pr (headVector l (placeBound ι r) _) = 0 from rfl, map_zero, zero_apply, add_zero]
    rfl

/-- Different points of `ℝ^r` stay different. -/
theorem toInf_eq_of_spreadPoint_eq {x x' : Total r 3 l}
    (h : spreadPoint ι θ x.toInf = spreadPoint ι θ x'.toInf) : x = x' := by
  have h2 : x.2 = x'.2 := congrArg (fun y : TotalInf 3 l => y.2) h
  have h1 : placePath ι (motionTime θ x.2.2) (extendZero r x.1) =
      placePath ι (motionTime θ x'.2.2) (extendZero r x'.1) :=
    congrArg (fun y : TotalInf 3 l => y.1) h
  rw [h2] at h1
  exact Prod.ext (placePath_injective hι hlt h1) h2

/-- The spread of a tuple of disjoint framed bordisms is one. -/
theorem isTuple_spread (p : FramedTuple m k l) :
    (∃ r, ∀ β, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l,
        σ.I = p.1.1 ∧ σ.graphInf = spreadFrames ι θ '' p.1.2 β) ∧
    Pairwise (Function.onFun Disjoint fun β =>
      FramedGraph.support (spreadFrames ι θ '' p.1.2 β)) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
  choose σ hI hG using h
  have hsupp : ∀ β, FramedGraph.support (p.1.2 β) = Total.toInf '' (σ β).M := fun β => by
    rw [← hG]
    exact (σ β).image_graphInf
  have himage : ∀ β, FramedGraph.support (spreadFrames ι θ '' p.1.2 β) =
      spreadPoint ι θ '' FramedGraph.support (p.1.2 β) := fun β => by
    obtain ⟨b, hb⟩ := exists_isRepositioning hι hlt θ (σ β)
    rw [← hG]
    exact hb.support_image
  refine ⟨⟨placeBound ι r, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨τ, hτI, hτG⟩ := exists_spread hι hlt θ (σ β)
    exact ⟨τ, hτI.trans (hI β), hτG.trans (congrArg _ (hG β))⟩
  · change Disjoint (FramedGraph.support _) (FramedGraph.support _)
    rw [himage, himage, hsupp, hsupp]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨x', hx', rfl⟩, h⟩
    obtain rfl := toInf_eq_of_spreadPoint_eq hι hlt θ h
    exact Set.disjoint_left.1 (hdisj hne) ((hsupp β).ge ⟨_, hx, rfl⟩)
      ((hsupp β').ge ⟨_, hx', rfl⟩)

/-- The bordisms with pictures in their new positions. -/
def PictureTuple.spread (p : PictureTuple J m k l) : PictureTuple J m k l :=
  ⟨(p.1.1, ⟨(p.1.2.1.1.1, fun β => spreadFrames ι θ '' p.1.2.1.1.2 β),
      isTuple_spread hι hlt θ p.1.2.1⟩,
    fun β => (fun z => (spreadPoint ι θ z.1, z.2)) '' p.1.2.2 β), fun β => by
      obtain ⟨⟨r, h⟩, -⟩ := p.1.2.1.2
      obtain ⟨σ, -, hG⟩ := h β
      obtain ⟨b, hb⟩ := exists_isRepositioning hι hlt θ σ
      exact (p.2 β).image (hG ▸ hb)⟩

end Family

section Motion

/-- Spreading commutes with pulling back graphs along the maps of simplices. -/
theorem preimage_image_spreadFrames (f : Fin (l' + 1) →o Fin (l + 1)) (θ : Fin (l + 1) →o Fin 2)
    (G : Set (FramedGraph l)) :
    GraphInf.map f ⁻¹' (spreadFrames ι θ '' G) =
      spreadFrames ι (θ.comp f) '' (GraphInf.map f ⁻¹' G) := by
  ext w
  constructor
  · rintro ⟨w₀, hw₀, h⟩
    have h₁ : w₀.1.1.2 = (w.1.1.2.1, ExtSimplex.map f w.1.1.2.2) :=
      congrArg (fun w : FramedGraph l => w.1.1.2) h
    have h₂ : GraphInf.map f ((((w₀.1.1.1, w.1.1.2), w₀.1.2), w₀.2) : FramedGraph l') = w₀ :=
      Prod.ext (Prod.ext (Prod.ext rfl h₁.symm) rfl) rfl
    refine ⟨_, Set.mem_preimage.2 (h₂.symm ▸ hw₀), ?_⟩
    rw [← h₂] at h
    have h₃ := congrArg (fun w : FramedGraph l => w.1.1.1) h
    have h₄ := congrArg (fun w : FramedGraph l => w.1.2) h
    have h₅ := congrArg (fun w : FramedGraph l => w.2) h
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) h₅
    · exact (congrArg (placePath ι · w₀.1.1.1) (motionTime_comp θ f w.1.1.2.2)).trans h₃
    · exact (congrArg (fun t => (placePath ι t w₀.1.2.1, w₀.1.2.2))
        (motionTime_comp θ f w.1.1.2.2)).trans h₄
  · rintro ⟨w₀, hw₀, rfl⟩
    refine ⟨_, hw₀, ?_⟩
    simp only [spreadFrames, Test.seqMove, motionTime_comp]
    rfl

/-- Spreading commutes with pulling back pictures along the maps of simplices. -/
theorem preimage_image_spreadPoint (f : Fin (l' + 1) →o Fin (l + 1)) (θ : Fin (l + 1) →o Fin 2)
    (P : Set (PicturePoint l)) :
    {z : PicturePoint l' | (TotalInf.map f z.1, z.2) ∈
        (fun z : PicturePoint l => (spreadPoint ι θ z.1, z.2)) '' P} =
      (fun z : PicturePoint l' => (spreadPoint ι (θ.comp f) z.1, z.2)) ''
        {z | (TotalInf.map f z.1, z.2) ∈ P} := by
  ext z
  constructor
  · rintro ⟨z₀, hz₀, h⟩
    have h₁ : z₀.1.2 = (z.1.2.1, ExtSimplex.map f z.1.2.2) :=
      congrArg (fun z : PicturePoint l => z.1.2) h
    have h₂ : ((TotalInf.map f (z₀.1.1, z.1.2), z₀.2) : PicturePoint l) = z₀ :=
      Prod.ext (Prod.ext rfl h₁.symm) rfl
    refine ⟨((z₀.1.1, z.1.2), z₀.2), Set.mem_ofPred_eq.ge (h₂.symm ▸ hz₀), ?_⟩
    rw [← h₂] at h
    have h₃ := congrArg (fun z : PicturePoint l => z.1.1) h
    have h₄ := congrArg (fun z : PicturePoint l => z.2) h
    refine Prod.ext (Prod.ext ?_ rfl) h₄
    exact (congrArg (placePath ι · z₀.1.1) (motionTime_comp θ f z.1.2.2)).trans h₃
  · rintro ⟨z₀, hz₀, rfl⟩
    refine ⟨_, hz₀, ?_⟩
    simp only [spreadPoint, motionTime_comp]
    rfl

/-- **The motion that spreads the positions of bordisms with pictures.** -/
def spreadMotion (J : Cell) (hι : Injective ι) (hlt : ∀ i, i < ι i) : PictureMotion J where
  move θ p := p.spread hι hlt θ
  spatial f θ _ := PictureTuple.ext rfl
    (Subtype.ext (Prod.ext rfl (funext fun _ => preimage_image_spreadFrames f θ _)))
    (funext fun _ => preimage_image_spreadPoint f θ _)
  reindex _ _ _ := PictureTuple.ext rfl
    (Subtype.ext (Prod.ext rfl (funext fun _ => (Set.image_inter_preimage _ _ _).symm)))
    (funext fun _ => (Set.image_inter_preimage _ _ _).symm)
  gamma _ _ _ := PictureTuple.ext rfl
    (Subtype.ext (Prod.ext rfl (funext fun _ => (Set.image_iUnion₂ _ _).symm)))
    (funext fun _ => (Set.image_iUnion₂ _ _).symm)

end Motion

end Supplements
