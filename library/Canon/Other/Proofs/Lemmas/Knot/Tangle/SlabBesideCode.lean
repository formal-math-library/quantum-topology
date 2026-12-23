import Canon.Other.Proofs.Lemmas.Knot.Tangle.BesideCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureSum
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionPicture

/-!
# Codes of tangles side by side

A tangle in the slab that consists of the points of one tangle and of those of another, moved to
the right past the first by an amount that depends on the level, has their codes side by side as
its code.

## Main definitions

* `Canon.frontShear`: the motion to the right, in coordinates with the eye above.

## Main results

* `Canon.VirtualTangleDiagram.IsProjectionOf.exists_isBeside`
-/

noncomputable section

open Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Points moved to the right by `L` of the level, in coordinates with the eye above. -/
def frontShear (L : ℝ → ℝ) (q : E) : E := q + EuclideanSpace.single 0 (L (q 1))

/-- The differential of `frontShear` where `L` has the slope `c`. -/
def frontShearLinear (c : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 0 c)

/-- The differential adds `c` times the second coordinate to the first. -/
@[simp] lemma frontShearLinear_apply (c : ℝ) (v : E) :
    frontShearLinear c v = v + EuclideanSpace.single 0 (c * v 1) := by
  ext j
  fin_cases j <;> simp [frontShearLinear, mul_comm]

/-- The motion to the right is injective. -/
lemma frontShear_injective (L : ℝ → ℝ) : Injective (frontShear L) := fun v w h => by
  have h1 : v 1 = w 1 := by simpa [frontShear] using congrArg (fun q : E => q 1) h
  simpa [frontShear, h1] using h

/-- The motion by zero moves nothing. -/
lemma frontShear_const_zero (q : E) : frontShear (fun _ => 0) q = q := by simp [frontShear]

/-- The motion to the right is differentiable where `L` is. -/
lemma hasFDerivAt_frontShear {L : ℝ → ℝ} {q : E} (hL : DifferentiableAt ℝ L (q 1)) :
    HasFDerivAt (frontShear L) (frontShearLinear (deriv L (q 1))) q := by
  have h1 : HasFDerivAt (fun x : E => L (x 1))
      (deriv L (q 1) • EuclideanSpace.proj (1 : Fin 3)) q :=
    hL.hasDerivAt.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have e : frontShear L =
      fun x : E => x + L (x 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    funext x
    ext j
    fin_cases j <;> simp [frontShear]
  rw [e]
  refine ((hasFDerivAt_id q).add (h1.smul_const _)).congr_fderiv ?_
  ext v j
  fin_cases j <;> simp [mul_comm]

/-- The motion to the right is continuous. -/
lemma continuous_frontShear {L : ℝ → ℝ} (hL : Differentiable ℝ L) : Continuous (frontShear L) :=
  continuous_iff_continuousAt.2 fun _ => (hasFDerivAt_frontShear (hL _)).continuousAt

/-- The motion to the right is closed. -/
lemma isClosedMap_frontShear {L : ℝ → ℝ} (hL : Differentiable ℝ L) :
    IsClosedMap (frontShear L) :=
  (Homeomorph.isClosedMap
    ⟨⟨frontShear L, frontShear fun z => -L z,
        fun q => by ext j; fin_cases j <;> simp [frontShear],
        fun q => by ext j; fin_cases j <;> simp [frontShear]⟩,
      continuous_frontShear hL, continuous_frontShear hL.neg⟩ :)

/-- With the eye above, a shift by the level is `frontShear`. -/
lemma frontToVertical_levelShift (L : ℝ → ℝ) (x : E) :
    frontToVertical (x + EuclideanSpace.single 0 (L (x 2))) = frontShear L (frontToVertical x) := by
  ext j
  fin_cases j <;> simp [frontShear]

/-- The bottom and top ends of two strips are numbered with the first strip on the left. -/
lemma besideEnd_inl {n m n' m' : ℕ} (p : Fin n ⊕ Fin m) :
    UnorientedVirtualTangleDiagram.besideEnd n m n' m' (.inl (stripBoundaryEquiv n m p)) =
      stripBoundaryEquiv (n + n') (m + m') (p.map (Fin.castAdd n') (Fin.castAdd m')) := by
  rcases p with a | b <;> simp [UnorientedVirtualTangleDiagram.besideEnd,
      PlanarMatching.tensorEquiv]

/-- The bottom and top ends of two strips are numbered with the second strip on the right. -/
lemma besideEnd_inr {n m n' m' : ℕ} (p : Fin n' ⊕ Fin m') :
    UnorientedVirtualTangleDiagram.besideEnd n m n' m' (.inr (stripBoundaryEquiv n' m' p)) =
      stripBoundaryEquiv (n + n') (m + m') (p.map (Fin.natAdd n) (Fin.natAdd m)) := by
  rcases p with a | b <;> simp [UnorientedVirtualTangleDiagram.besideEnd,
      PlanarMatching.tensorEquiv]

namespace UnorientedVirtualTangleDiagram.Picture

variable {b : ℕ} {T : UnorientedVirtualTangleDiagram b} {A dbl dbl' : Set E}

/-- A picture moved to the right is a picture. -/
def shear (P : T.Picture A dbl) {L : ℝ → ℝ} (hL : Differentiable ℝ L)
    (hd : ∀ q ∈ A, frontShear L q ∈ dbl' ↔ q ∈ dbl) : T.Picture (frontShear L '' A) dbl' where
  pos x := frontShear L (P.pos x)
  vel y := frontShearLinear (deriv L (P.pos (.inl y) 1)) (P.vel y)
  arc x t := frontShear L (P.arc x t)
  pos_add_two c s := congrArg (frontShear L) (P.pos_add_two c s)
  shadow_eq c := by
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (P.shadow_eq c)
    simp only at e0 e1
    simp [frontShear, e0, e1]
  height_lt c := by simpa [frontShear] using P.height_lt c
  cross_pos c s := by
    have e : P.pos (.inl (c, s + 1)) 1 = P.pos (.inl (c, s)) 1 :=
      (congrArg Prod.snd (P.shadow_slot c (s + 1))).trans
        (congrArg Prod.snd (P.shadow_slot c s)).symm
    have := P.cross_pos c s
    simp [Link.planeCross, e] at this ⊢
    linarith
  pos_inj x y h := P.pos_inj x y (frontShear_injective L h)
  pos_mem x := (hd _ (P.pos_mem_carrier _)).2 (P.pos_mem x)
  end_notMem i := fun h => P.end_notMem i ((hd _ (P.pos_mem_carrier _)).1 h)
  arc_edge x t ht := congrArg (frontShear L) (P.arc_edge x t ht)
  arc_zero x := congrArg (frontShear L) (P.arc_zero x)
  continuousOn_arc x := (continuous_frontShear hL).comp_continuousOn (P.continuousOn_arc x)
  arc_notMem x t ht := fun h =>
    P.arc_notMem x t ht ((hd _ (P.arc_mem (Ioo_subset_Icc_self ht))).1 h)
  germ y := by
    obtain ⟨r, hr, h⟩ := P.germ y
    refine ⟨r, hr, ?_⟩
    have := (hasFDerivAt_frontShear (L := L) (q := P.arc (.inl y) 0)
      (hL _)).comp_hasDerivWithinAt 0 h
    rw [map_smul, P.arc_zero] at this
    exact this
  cover q := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, t, ht, rfl⟩ := (P.cover p).1 hp
      exact ⟨x, t, ht, rfl⟩
    · rintro ⟨x, t, ht, rfl⟩
      exact mem_image_of_mem _ (P.arc_mem ht)

end UnorientedVirtualTangleDiagram.Picture

namespace VirtualTangleDiagram

open Tangle UnorientedVirtualTangleDiagram

variable {n m n' m' : ℕ} {D : VirtualTangleDiagram (n + m)} {D' : VirtualTangleDiagram (n' + m')}
  {U : VirtualTangleDiagram ((n + n') + (m + m'))} {B : Tangle n m} {T : Tangle n' m'}
  {G : Tangle (n + n') (m + m')}

/-- **The code of tangles side by side.** If a tangle consists of the points of `B` and of those of
`T` moved to the right of `B`, its code is the code of `T` beside that of `B`. -/
theorem IsProjectionOf.exists_isBeside (hD : D.IsProjectionOf B) (hD' : D'.IsProjectionOf T)
    (hU : U.IsProjectionOf G) {L : ℝ → ℝ} (hL : Differentiable ℝ L) (hL₀ : L 0 = n) (hL₁ : L 1 = m)
    (hleft : ∀ p ∈ B.image, ∀ q ∈ T.image, p 2 = q 2 → p 0 < q 0 + L (q 2))
    (himage : G.image = B.image ∪ (fun x => x + EuclideanSpace.single 0 (L (x 2))) '' T.image) :
    ∃ X : UnorientedVirtualTangleDiagram ((n + n') + (m + m')),
      X.IsIso U.toUnorientedVirtualTangleDiagram ∧
        ∃ e, IsBeside D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram
          X e := by
  classical
  obtain ⟨A₀, P, f₀, hP, hf₀, hA₀, hP0⟩ := hD.exists_picture
  obtain ⟨A₁, Q, f₁, hQ, hf₁, hA₁, hQ0⟩ := hD'.exists_picture
  have hfront : G.frontImage = B.frontImage ∪ frontShear L '' T.frontImage := by
    simp only [frontImage, himage, image_union, image_image, frontToVertical_levelShift]
  have hsep : ∀ q ∈ B.frontImage, ∀ q' ∈ T.frontImage, q 1 = q' 1 → q 0 < q' 0 + L (q' 1) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
    simpa using hleft p hp p' hp' (by simpa using he)
  have hne : ∀ q ∈ B.frontImage, ∀ q' ∈ T.frontImage,
      (q 0, q 1) ≠ (frontShear L q' 0, frontShear L q' 1) := fun q hq q' hq' he => by
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
    simp only [frontShear] at e0 e1
    simp at e0 e1
    linarith [hsep q hq q' hq' e1]
  have hne' : ∀ q ∈ B.frontImage, ∀ q' ∈ T.frontImage, q ≠ frontShear L q' :=
    fun q hq q' hq' e => hne q hq q' hq' (by rw [← e])
  -- the branch points
  set dbl := branchPoints G.frontImage
  have hd₀ : ∀ q ∈ B.frontImage, q ∈ dbl ↔ q ∈ branchPoints B.frontImage := by
    intro q hq
    refine ⟨fun ⟨_, z, hz, hzne, e0, e1⟩ => ?_, fun ⟨_, z, hz, hzne, e0, e1⟩ =>
      ⟨hfront.superset (.inl hq), z, hfront.superset (.inl hz), hzne, e0, e1⟩⟩
    rw [hfront] at hz
    rcases hz with hz | ⟨z, hz, rfl⟩
    · exact ⟨hq, z, hz, hzne, e0, e1⟩
    · exact absurd (Prod.ext e0.symm e1.symm) (hne q hq z hz)
  have hd₁ : ∀ q ∈ T.frontImage, frontShear L q ∈ dbl ↔ q ∈ branchPoints T.frontImage := by
    intro q hq
    refine ⟨fun ⟨_, z, hz, hzne, e0, e1⟩ => ?_, fun ⟨_, z, hz, hzne, e0, e1⟩ =>
      ⟨hfront.superset (.inr ⟨q, hq, rfl⟩), frontShear L z,
        hfront.superset (.inr ⟨z, hz, rfl⟩), fun e => hzne (frontShear_injective L e), ?_, ?_⟩⟩
    · rw [hfront] at hz
      rcases hz with hz | ⟨z, hz, rfl⟩
      · exact absurd (Prod.ext e0 e1) (hne z hz q hq)
      · have h1 : z 1 = q 1 := by simpa [frontShear] using e1
        exact ⟨hq, z, hz, fun e => hzne (e ▸ rfl), by simpa [frontShear, h1] using e0, h1⟩
    · simp [frontShear, e0, e1]
    · simp [frontShear, e1]
  have hB₀ : A₀ ⊆ B.frontImage := hA₀ ▸ subset_union_left
  have hT₁ : A₁ ⊆ T.frontImage := hA₁ ▸ subset_union_left
  have hfB : ∀ i, f₀ i ⊆ B.frontImage := fun i =>
    hA₀ ▸ (subset_iUnion f₀ i).trans subset_union_right
  have hfT : ∀ i, f₁ i ⊆ T.frontImage := fun i =>
    hA₁ ▸ (subset_iUnion f₁ i).trans subset_union_right
  -- the pictures side by side
  let P' := (P.shear (L := fun _ => 0) (differentiable_const _) fun q hq => by
    rw [frontShear_const_zero, hd₀ q (hB₀ hq)]).congrSet
      (show frontShear (fun _ => 0) '' A₀ = A₀ by
        simp only [funext frontShear_const_zero, image_id'])
  let Q' := Q.shear hL fun q hq => hd₁ q (hT₁ hq)
  have hdisj : ∀ x y, P'.pos (.inl x) ≠ Q'.pos (.inl y) := fun x y e =>
    hne' _ (hB₀ (P.pos_mem_carrier _)) _ (hT₁ (Q.pos_mem_carrier _))
      ((frontShear_const_zero _).symm.trans e)
  let σ : Fin ((n + m) + (n' + m')) ≃ Fin ((n + n') + (m + m')) :=
    finSumFinEquiv.symm.trans (besideEnd n m n' m')
  let PQ := Picture.juxtapose (P := P') (Q := Q') hdisj
  let R := PQ.renumber σ
  let X := (D.toUnorientedVirtualTangleDiagram.juxtapose
    D'.toUnorientedVirtualTangleDiagram).renumberEnds σ
  have hposl : ∀ i, R.pos (.inr (besideEnd n m n' m' (.inl i))) = P.pos (.inr i) := fun i => by
    show (PQ.renumber σ).pos _ = _
    rw [Picture.renumber_pos_inr]
    simp only [σ, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
      finSumFinEquiv_apply_left]
    rw [Picture.juxtapose_pos_castAdd]
    exact frontShear_const_zero _
  have hposr : ∀ i, R.pos (.inr (besideEnd n m n' m' (.inr i))) = frontShear L (Q.pos (.inr i)) :=
    fun i => by
    show (PQ.renumber σ).pos _ = _
    rw [Picture.renumber_pos_inr]
    simp only [σ, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_symm,
      finSumFinEquiv_apply_right]
    rw [Picture.juxtapose_pos_natAdd]
    rfl
  have hend : ∀ i, R.pos (.inr i) =
      frontToVertical (tangleBoundaryPoint ((stripBoundaryEquiv (n + n') (m + m')).symm i)) := by
    intro i
    obtain ⟨j | j, rfl⟩ := (besideEnd n m n' m').surjective i
    · obtain ⟨p, rfl⟩ := (stripBoundaryEquiv n m).surjective j
      rw [hposl, hP0, Equiv.symm_apply_apply, besideEnd_inl, Equiv.symm_apply_apply]
      rcases p with p | p <;> simp [tangleBoundaryPoint]
    · obtain ⟨p, rfl⟩ := (stripBoundaryEquiv n' m').surjective j
      rw [hposr, hQ0, Equiv.symm_apply_apply, besideEnd_inr, Equiv.symm_apply_apply]
      rcases p with p | p <;> ext k <;> fin_cases k <;>
        simp [tangleBoundaryPoint, frontShear, hL₀, hL₁] <;> ring
  have hQend : ∀ x i, ∀ t ∈ Ioo (0 : ℝ) 1, R.arc x t ≠
      frontToVertical (tangleBoundaryPoint ((stripBoundaryEquiv (n + n') (m + m')).symm i)) := by
    intro x i t ht
    rw [← hend i]
    obtain ⟨z, rfl⟩ := ((Equiv.sumCongr (Equiv.refl _) σ)).surjective x
    obtain ⟨y | y, rfl⟩ := (juxtaposeEquiv _ _ (n + m) (n' + m')).surjective z <;>
      (show PQ.arc ((Equiv.sumCongr _ σ).symm _) t ≠ _
       erw [Equiv.symm_apply_apply]
       show Sum.elim P'.arc Q'.arc ((juxtaposeEquiv _ _ _ _).symm _) t ≠ _
       erw [Equiv.symm_apply_apply]
       obtain ⟨j | j, rfl⟩ := (besideEnd n m n' m').surjective i) <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [hposl]
      exact (frontShear_const_zero _).trans_ne (hP.notMem_end y j t ht)
    · rw [hposr]
      exact (frontShear_const_zero _).trans_ne (hne' _ (hB₀ (P.arc_mem (Ioo_subset_Icc_self ht)))
        _ (hT₁ (Q.pos_mem_carrier _)))
    · rw [hposl]
      exact (hne' _ (hB₀ (P.pos_mem_carrier _)) _
        (hT₁ (Q.arc_mem (Ioo_subset_Icc_self ht)))).symm
    · rw [hposr]
      exact fun e => hQ.notMem_end y j t ht (frontShear_injective L e)
  -- the circles
  let g : Fin X.numFreeCircles → Set E := fun i =>
    Sum.elim f₀ (fun j => frontShear L '' f₁ j) (finSumFinEquiv.symm i)
  have hdisj₀₁ : ∀ {S S' : Set E}, S ⊆ B.frontImage → S' ⊆ T.frontImage →
      Disjoint S (frontShear L '' S') := fun hS hS' => disjoint_left.2 fun q hq ⟨q', hq', e⟩ =>
    hne' q (hS hq) q' (hS' hq') e.symm
  have hg : IsLoopFamily (A₀ ∪ frontShear L '' A₁) dbl g := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
    · dsimp only [g]
      rcases finSumFinEquiv.symm i with j | j
      exacts [hf₀.isConnected j,
        (hf₁.isConnected j).image _ (continuous_frontShear hL).continuousOn]
    · dsimp only [g]
      rcases finSumFinEquiv.symm i with j | j
      exacts [hf₀.isClosed j, isClosedMap_frontShear hL _ (hf₁.isClosed j)]
    · have hne := finSumFinEquiv.symm.injective.ne hij
      show Disjoint (g i) (g j)
      dsimp only [g]
      revert hne
      rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
        intro hne
      exacts [hf₀.disjoint fun e => hne (congrArg _ e), hdisj₀₁ (hfB a) (hfT b),
        (hdisj₀₁ (hfB b) (hfT a)).symm,
        (disjoint_image_iff (frontShear_injective L)).2 (hf₁.disjoint fun e => hne (congrArg _ e))]
    · show Disjoint (g i) _
      dsimp only [g]
      rcases finSumFinEquiv.symm i with a | a <;> refine disjoint_union_right.2 ⟨?_, ?_⟩
      exacts [hf₀.disjoint_picture a, hdisj₀₁ (hfB a) hT₁, (hdisj₀₁ hB₀ (hfT a)).symm,
        (disjoint_image_iff (frontShear_injective L)).2 (hf₁.disjoint_picture a)]
    · dsimp only [g]
      rcases finSumFinEquiv.symm i with a | a <;> refine disjoint_left.2 ?_
      · exact fun q hq hd => disjoint_left.1 (hf₀.disjoint_dbl a) hq ((hd₀ q (hfB a hq)).1 hd)
      · rintro _ ⟨q, hq, rfl⟩ hd
        exact disjoint_left.1 (hf₁.disjoint_dbl a) hq ((hd₁ q (hfT a hq)).1 hd)
  have htotal : A₀ ∪ frontShear L '' A₁ ∪ ⋃ i, g i = G.frontImage := by
    have hge : (⋃ i, g i) = (⋃ j, f₀ j) ∪ frontShear L '' ⋃ j, f₁ j := by
      rw [image_iUnion]
      exact ((finSumFinEquiv.symm).iSup_congr fun _ => rfl).trans iSup_sum
    rw [hge, union_union_union_comm, ← image_union, hA₀, hA₁, hfront]
  refine ⟨X, hU.isIso_of_picture R hg htotal hend hQend, finSumFinEquiv, fun x => ?_, rfl⟩
  have hp : ∀ z, besidePlace (G := X) D.toUnorientedVirtualTangleDiagram
      D'.toUnorientedVirtualTangleDiagram finSumFinEquiv z =
      Equiv.sumCongr (Equiv.refl _) σ (juxtaposeEquiv _ _ (n + m) (n' + m') z) := by
    rintro ((⟨c, s⟩ | i) | (⟨c, s⟩ | i)) <;> simp [besidePlace, juxtaposeEquiv, σ] <;> rfl
  rw [hp, hp]
  show Equiv.permCongr _ (Equiv.permCongr _ _) _ = _
  erw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  rfl

end VirtualTangleDiagram

end Canon

end
