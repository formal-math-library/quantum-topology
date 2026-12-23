import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.Collar
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelCurves
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightLink
import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection

/-!
# Products of level curves in the collar as straight links

A product of the skeins of level loops goes in the collar to the straight link on the loops at any
times between `16/100` and `20/100` at which, of two crossing loops, the earlier factor is the
earlier one.

## Main results

* `Canon.PretzelTwoThree.straightClass_eq_of_scaledFrames`
* `Canon.PretzelTwoThree.collarClass_prod_curve`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {n : ℤ} {δ : ℝ}

/-- A curve of straight coordinates, framed along a multiple of the time, is a knot of space. -/
lemma IsStraightKnot.isSpaceKnot_scaled {c : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot c) (hδ : δ ≠ 0) :
    Skein.IsSpaceKnot (fun t => straightPoint n (c t))
      fun t => δ • straightField n (c t) where
  smooth := (h.isSpaceKnot (n := n)).smooth
  smooth_framing := (h.isSpaceKnot (n := n)).smooth_framing.const_smul δ
  periodic t := ⟨((h.isSpaceKnot (n := n)).periodic t).1,
    congrArg (δ • ·) ((h.isSpaceKnot (n := n)).periodic t).2⟩
  injective := (h.isSpaceKnot (n := n)).injective
  independent t := by
    have hp := LinearIndependent.pair_iff.1 ((h.isSpaceKnot (n := n)).independent t)
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    rw [smul_smul] at e
    exact ⟨(hp _ _ e).1, (mul_eq_zero.1 (hp _ _ e).2).resolve_right hδ⟩

/-- A link with some knots framed along a multiple of the time has the class of the straight
link. -/
theorem exists_scaledFrames_and_straightClass_eq (hδ : δ ≠ 0) {R : Type*} [CommRing R] (A : Rˣ) :
    ∀ (m : ℕ) (c : Fin m → ℝ → ℝ × ℝ × ℝ) (X : Set (ℝ × ℝ × ℝ)),
      (∀ i, IsStraightKnot (c i) ∧ AvoidsSides (c i)) → IsStraightSet n X →
      (∀ i t, c i t ∉ periodShifts X) →
      (∀ i j, i ≠ j → ∀ t, c i t ∉ periodShifts (range (c j))) →
      (∃ L : FramedLink (𝓡 3) (modelKnot n).sphereComplement,
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support =
          straightFrames n 1 X ∪ straightFrames n δ (⋃ i, range (c i))) ∧
        ∀ L : FramedLink (𝓡 3) (modelKnot n).sphereComplement,
          tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support =
            straightFrames n 1 X ∪ straightFrames n δ (⋃ i, range (c i)) →
          SkeinModule.mk (modelKnot n).complementOrientation R A L =
            straightClass n R A (X ∪ ⋃ i, range (c i)) := by
  intro m
  induction m with
  | zero =>
    intro c X _ hX _ _
    obtain ⟨L, hL⟩ := hX.2
    have e : (⋃ i, range (c i)) = ∅ := by simp
    rw [e, show straightFrames n δ (∅ : Set (ℝ × ℝ × ℝ)) = ∅ from image_empty _, union_empty,
      union_empty]
    exact ⟨⟨L, hL⟩, fun L' hL' => (straightClass_eq hL' A).symm⟩
  | succ m ih =>
    intro c X hc hX hcX hcc
    have hsplit : (⋃ i, range (c i)) = range (c 0) ∪ ⋃ i : Fin m, range (c i.succ) :=
      subset_antisymm (iUnion_subset fun i => Fin.cases subset_union_left
          (fun j => (subset_iUnion (fun k : Fin m => range (c k.succ)) j).trans
            subset_union_right) i)
        (union_subset (subset_iUnion (fun i => range (c i)) 0)
          (iUnion_subset fun j => subset_iUnion (fun i => range (c i)) j.succ))
    have hne : ∀ i j : Fin m, i ≠ j → i.succ ≠ j.succ := fun i j h e => h (Fin.succ_injective _ e)
    obtain ⟨⟨L', hL'⟩, -⟩ := ih (fun i => c i.succ) X (fun i => hc _) hX (fun i => hcX _)
      fun i j h => hcc _ _ (hne i j h)
    obtain ⟨hk, ha⟩ := hc 0
    obtain ⟨μ, hμ⟩ := (modelKnot n).exists_isSpaceBand (hk.isSpaceKnot_scaled (n := n) hδ)
      fun t => straightPoint_notMem ha (hk.time_mem t)
    obtain ⟨μ', hμ'⟩ := exists_isStraightBand (n := n) hk ha
    have himg : Subtype.val '' L'.image =
        (fun y => toSphereThree (straightPoint n y)) '' (X ∪ ⋃ i : Fin m, range (c i.succ)) := by
      have e := congrArg (Bundle.TotalSpace.proj '' ·) (id hL' : _ = _)
      simp only [straightFrames, image_image, image_union] at e ⊢
      simp only [FramedLink.image, image_image]
      exact e
    have miss : ∀ t, ∀ p ∈ L'.image, toSphereThree (straightPoint n (c 0 t)) ≠ p.1 :=
      fun t p hp e => by
        obtain ⟨x, hx, hxp⟩ := himg.le (mem_image_of_mem _ hp)
        have hxt : x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20) := hx.elim (hX.1 x) fun hx => by
          obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
          exact (hc _).1.time_mem s
        obtain ⟨ht, k, l, hk', hl'⟩ :=
          eq_of_straightPoint_eq hxt (hk.time_mem t) (toSphereThree_injective (hxp.trans e.symm))
        have hshift : c 0 t + ((k : ℝ), (l : ℝ), (0 : ℝ)) = x :=
          Prod.ext hk'.symm (Prod.ext hl'.symm (by simpa using ht.symm))
        rcases hx with hx | hx
        · exact hcX 0 t ⟨k, l, hshift ▸ hx⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          exact hcc 0 i.succ (Fin.succ_ne_zero i).symm t ⟨k, l, hshift ▸ hi⟩
    have hd : Disjoint L'.image μ.image := Knot.IsSpaceBand.disjoint hμ miss
    have hd' : Disjoint L'.image μ'.image := Knot.IsSpaceBand.disjoint hμ' miss
    have hframes : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (L'.union μ hd).support =
        straightFrames n 1 X ∪ straightFrames n δ (⋃ i, range (c i)) := by
      rw [FramedLink.support_union, image_union, hL', Knot.IsSpaceBand.image_support hμ, hsplit]
      simp only [straightFrames, image_union, ← range_comp]
      rw [union_assoc, union_comm (range _)]
      rfl
    refine ⟨⟨_, hframes⟩, fun L hL => ?_⟩
    have i₁ : L.IsIsotopic (L'.union μ hd) := FramedLink.isIsotopic_of_support_eq
      ((injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
        (f := (Subtype.val : (modelKnot n).sphereComplement → SphereThree)) Subtype.val_injective
        (Knot.injective_mfderiv_val _)).image_injective (hL.trans hframes.symm))
    rw [SkeinModule.mk_eq_mk_of_isIsotopic i₁, SkeinModule.mk_eq_mk_of_isIsotopic
      (isIsotopic_union_scaledField hk ha hδ hμ hμ' hd hd')]
    have hX' : IsStraightSet n (X ∪ range (c 0)) := hX.union (hk.isStraightSet ha)
      (disjoint_right.2 fun y ⟨t, e⟩ hy => hcX 0 t (e ▸ hy))
    have hcX' : ∀ (i : Fin m) t, c i.succ t ∉ periodShifts (X ∪ range (c 0)) :=
      fun i t ⟨k, l, h⟩ => h.elim (fun h => hcX i.succ t ⟨k, l, h⟩)
        fun h => hcc i.succ 0 (Fin.succ_ne_zero i) t ⟨k, l, h⟩
    rw [(ih (fun i => c i.succ) _ (fun i => hc _) hX' hcX' fun i j h => hcc _ _ (hne i j h)).2
      (L'.union μ' hd') ?_]
    · rw [hsplit, union_assoc]
    · rw [FramedLink.support_union, image_union, hL', hμ'.isStraightLink]
      simp only [straightFrames, image_union]
      exact union_right_comm _ _ _

/-- A link whose knots are framed along a multiple of the time has the class of the straight link
on them. -/
theorem straightClass_eq_of_scaledFrames (hδ : δ ≠ 0) {m : ℕ} {c : Fin m → ℝ → ℝ × ℝ × ℝ}
    (hc : ∀ i, IsStraightKnot (c i) ∧ AvoidsSides (c i))
    (hcc : ∀ i j, i ≠ j → ∀ t, c i t ∉ periodShifts (range (c j)))
    {L : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support =
      straightFrames n δ (⋃ i, range (c i))) {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (modelKnot n).complementOrientation R A L =
      straightClass n R A (⋃ i, range (c i)) := by
  have h := (exists_scaledFrames_and_straightClass_eq hδ A m c ∅ hc isStraightSet_empty
    (fun i t ⟨_, _, h⟩ => h) hcc).2 L (by
      rw [hL, show straightFrames n 1 (∅ : Set (ℝ × ℝ × ℝ)) = ∅ from image_empty _, empty_union])
  rwa [empty_union] at h

variable {m : ℕ} {b : Fin m → ℝ → ℝ × ℝ} {R : Type*} [CommRing R] {A : Rˣ}

/-- The vertical lift of a level loop in the collar, framed along a negative multiple of the
time. -/
lemma tangentMap_collar_verticalBand {b : ℝ → ℝ × ℝ} (hb : IsLevelLoop b) (h : openUnitInterval)
    {θ : ℝ} (hθ : collarTime h = θ) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val
        (tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (collarEmbedding n)
          (hb.curve.verticalBand h 25 t)) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (Skein.spaceFramedPoint
        (straightPoint n (levelCurve θ b t))
        ((-1 : ℝ) • straightField n (levelCurve θ b t))) := by
  subst hθ
  refine (tangentMap_collarEmbedding n (hb.coe_curve t) h 25).trans ?_
  norm_num [levelCurve]

/-- A link of vertical lifts in the collar has the class of the straight link on its loops. -/
lemma collarClass_mk_verticalBand (hb : ∀ i, IsLevelLoop (b i)) (θ : Fin m → ℝ)
    (hθ : ∀ i, θ i ∈ Icc (3 / 20 : ℝ) (9 / 20)) (h : Fin m → openUnitInterval)
    (hct : ∀ i, collarTime (h i) = θ i)
    (hcross : ∀ i j, i < j → Disjoint (hb i).curve.range (hb j).curve.range ∨ θ i < θ j)
    (hM : IsFramedLinkBand fun i => (hb i).curve.verticalBand (h i) 25) :
    collarClass n R A (SkeinAlgebra.mk levelOrientation R A
        ⟨m, fun i => (hb i).curve.verticalBand (h i) 25, hM⟩) =
      straightClass n R A (⋃ i, range (levelCurve (θ i) (b i))) := by
  rw [collarClass_mk]
  refine (straightClass_eq_of_scaledFrames (δ := -1) (by norm_num)
    (fun i => isStraightKnot_levelCurve (hb i) (hθ i)) (fun i j hij t hmem => ?_) ?_ _)
  · obtain ⟨k, l, s, e⟩ := hmem
    simp only [levelCurve, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hp : (hb i).curve t = (hb j).curve s := by
      refine Subtype.ext ?_
      simp only [IsLevelLoop.coe_curve]
      exact levelPoint_eq_iff.2 ⟨-k, -l, Prod.ext (by simp [e1]) (by simp [e2])⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rcases hcross i j hlt with hdj | ht
      · exact disjoint_left.1 hdj ⟨t, rfl⟩ ⟨s, hp.symm⟩
      · exact ht.ne e3.symm
    · rcases hcross j i hlt with hdj | ht
      · exact disjoint_left.1 hdj ⟨s, hp.symm⟩ ⟨t, rfl⟩
      · exact ht.ne e3
  · rw [FramedLink.support_map]
    simp only [straightFrames, FramedLink.support, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range
      (funext fun t => tangentMap_collar_verticalBand (hb i) (h i) (hct i) t)

/-- A product of curves is the link of their vertical lifts at any heights in the same order where
the curves cross. -/
lemma prod_skein_eq_mk_verticalBand {E H F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] (o : ManifoldOrientation I F) {R : Type*} [CommRing R]
    (A : Rˣ) (c : Fin m → SimpleClosedCurve I F) (h : Fin m → openUnitInterval) {k : ℝ} (hk : 0 < k)
    (hd : ∀ i j, i < j → Disjoint (c i).range (c j).range ∨ h j < h i)
    (hM : IsFramedLinkBand fun i => (c i).verticalBand (h i) k) :
    (List.ofFn fun i => (c i).skein o R A).prod =
      SkeinAlgebra.mk o R A ⟨m, fun i => (c i).verticalBand (h i) k, hM⟩ := by
  obtain ⟨L₀, σ, h₀, w, hanti, hw, hband, hprod⟩ :=
    exists_verticalBand_prod o R A (List.ofFn c)
  have hlen : m = (List.ofFn c).length := by simp
  have hlist : ((List.ofFn c).map fun γ => SkeinAlgebra.mk o R A γ.flatLift) =
      List.ofFn fun i => (c i).skein o R A := by
    rw [List.map_ofFn]; rfl
  rw [← hlist, hprod]
  refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A (FramedLink.isIsotopic_verticalBand
    (L := ⟨m, fun i => (c i).verticalBand (h i) k, hM⟩) ((finCongr hlen).trans σ.symm)
    (h' := fun i => h₀ (finCongr hlen i)) (w' := fun i => w (finCongr hlen i)) (fun _ => hk)
    (fun i => hw _) (fun i j hij => (hd i j hij).imp_right fun hh =>
      ⟨hh, hanti (show finCongr hlen i < finCongr hlen j from hij)⟩) (fun _ => rfl)
    fun i => ?_)).symm
  rw [Equiv.trans_apply, hband, Equiv.apply_symm_apply]
  simp

/-- A product of the curves of level loops goes to the straight link on the loops at times that
increase where two loops cross. -/
theorem collarClass_prod_curve (n : ℤ) (hb : ∀ i, IsLevelLoop (b i)) (θ : Fin m → ℝ)
    (hθ : ∀ i, θ i ∈ Ioo (16 / 100 : ℝ) (20 / 100))
    (hord : ∀ i j, i < j → Disjoint (hb i).curve.range (hb j).curve.range ∨ θ i < θ j) :
    collarClass n R A (List.ofFn fun i => (hb i).curve.skein levelOrientation R A).prod =
      straightClass n R A (⋃ i, range (levelCurve (θ i) (b i))) := by
  have hh : ∀ i, 1 / 2 + 25 * (18 / 100 - θ i) ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨by linarith [(hθ i).2], by linarith [(hθ i).1]⟩
  set h : Fin m → openUnitInterval := fun i => ⟨_, hh i⟩
  have hd : ∀ i j, i < j → Disjoint (hb i).curve.range (hb j).curve.range ∨ h j < h i :=
    fun i j hij => (hord i j hij).imp_right fun hh =>
      show 1 / 2 + 25 * (18 / 100 - θ j) < 1 / 2 + 25 * (18 / 100 - θ i) by linarith
  rw [prod_skein_eq_mk_verticalBand levelOrientation _ (fun i => (hb i).curve) h
    (show (0 : ℝ) < 25 by norm_num) hd (isFramedLinkBand_verticalBand (fun i => (hb i).curve) h
      (fun _ => 25) (fun _ => by norm_num) hd)]
  exact collarClass_mk_verticalBand hb θ
    (fun i => ⟨by linarith [(hθ i).1], by linarith [(hθ i).2]⟩) h
    (fun i => by simp only [h, collarTime]; ring) hord _

/-- A time before another is closer to the inner circle. -/
lemma knotRadius_sq_lt_of_lt {θ θ' : ℝ} (h₀ : 0 ≤ θ) (h : θ < θ') (h₁ : θ' ≤ 1 / 2) :
    knotRadius θ ^ 2 < knotRadius θ' ^ 2 := by
  refine pow_lt_pow_left₀ ?_ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le h₀) (mul_le_of_le_one_right pi_pos.le (by linarith)))) two_ne_zero
  exact mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos])
    (by nlinarith [pi_pos]) (mul_lt_mul_of_pos_left h pi_pos)) (by norm_num)

end Canon.PretzelTwoThree

end
