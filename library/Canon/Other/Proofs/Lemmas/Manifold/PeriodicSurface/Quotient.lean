import Canon.Other.Proofs.Lemmas.Manifold.Descent
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.Orbit
import Canon.Other.Proofs.Manifold.Oriented

/-!
# The quotient surface of a periodic map

The orbit space of a periodic, orientation-preserving diffeomorphism of a connected closed
oriented surface is a connected closed oriented surface. The projection is an orientation
preserving local diffeomorphism off the orbits of the centres of the rotation discs, and each
rotation disc goes onto a positive disc of the quotient by the radial winding. The smooth
structure is glued from the surface off those orbits and from the discs, both mapped to the orbit
space.

## Main results

* `Canon.RotationDiscs.exists_quotient`.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

/-- A map of a disjoint union is a local homeomorphism if it is one on both parts. -/
theorem isLocalHomeomorph_sumElim {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a : A → C} {b : B → C} (ha : IsLocalHomeomorph a)
    (hb : IsLocalHomeomorph b) : IsLocalHomeomorph (Sum.elim a b) := by
  refine .mk _ ?_
  rintro (x | x)
  · obtain ⟨e, hx, rfl⟩ := ha x
    have : Nonempty A := ⟨x⟩
    refine ⟨(IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl (β := B))).symm.trans e, ?_, ?_⟩
    · simp
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hx
    · rintro _ ⟨⟨z, -, rfl⟩, -⟩
      simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  · obtain ⟨e, hx, rfl⟩ := hb x
    have : Nonempty B := ⟨x⟩
    refine ⟨(IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr (α := A))).symm.trans e, ?_, ?_⟩
    · simp
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hx
    · rintro _ ⟨⟨z, -, rfl⟩, -⟩
      simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- In the standard coordinates the radial winding preserves orientations off the centre. -/
theorem preservesOrientationAt_powTurn {p : ℕ} (hp : 0 < p) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Complex.orthonormalBasisOneI.repr.symm v ≠ 0) :
    MDifferentiableAt (𝓡 2) (𝓡 2)
        (Complex.orthonormalBasisOneI.repr ∘ powTurn p ∘ Complex.orthonormalBasisOneI.repr.symm) v ∧
      PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
        (Complex.orthonormalBasisOneI.repr ∘ powTurn p ∘ Complex.orthonormalBasisOneI.repr.symm)
        v := by
  set e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hd : HasFDerivAt (e ∘ powTurn p ∘ e.symm)
      ((e : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((fderiv ℝ (powTurn p) (e.symm v)).comp (e.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) v :=
    e.hasFDerivAt.comp v
      (((contDiffAt_powTurn hv).differentiableAt (by simp)).hasFDerivAt.comp v e.symm.hasFDerivAt)
  refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
  show PreservesOrientationAt _ _ (e ∘ powTurn p ∘ e.symm) v
  unfold PreservesOrientationAt differential
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  refine lt_of_lt_of_eq (det_fderiv_powTurn_pos hp hv) (Eq.symm ?_)
  exact LinearMap.det_conj (fderiv ℝ (powTurn p) (e.symm v)).toLinearMap e.toLinearEquiv

variable {S : ClosedOrientedManifold 2} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}

namespace RotationDiscs

variable (R : RotationDiscs f)

/-- The union of the rotation discs. -/
def discDomain : TopologicalSpace.Opens S.carrier :=
  ⟨⋃ i, range (R.disc i),
    isOpen_iUnion fun i => (R.isRotationDisc i).isPositiveDiscChart.isOpenEmbedding.isOpen_range⟩

/-- A disc, as a map into the union of the discs. -/
def discLift (i : Fin R.count) (z : ℂ) : R.discDomain :=
  ⟨R.disc i z, mem_iUnion.2 ⟨i, z, rfl⟩⟩

theorem exists_discLift_eq (y : R.discDomain) : ∃ q : Fin R.count × ℂ, R.discLift q.1 q.2 = y := by
  obtain ⟨i, z, hz⟩ := mem_iUnion.1 y.2
  exact ⟨(i, z), Subtype.ext hz⟩

theorem eq_of_discLift_eq {i l : Fin R.count} {z w : ℂ} (h : R.discLift i z = R.discLift l w) :
    i = l ∧ z = w := by
  have h' : R.disc i z = R.disc l w := congrArg Subtype.val h
  obtain rfl : i = l := by
    by_contra hne
    exact (R.disjoint hne 0).ne_of_mem (mem_image_of_mem _ (mem_range_self _)) (mem_range_self _)
      (by simpa using h')
  exact ⟨rfl, (R.isRotationDisc i).isPositiveDiscChart.isOpenEmbedding.injective h'⟩

theorem isLocalDiffeomorph_discLift (i : Fin R.count) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (R.discLift i) := fun z =>
  (R.discDomain.isLocalDiffeomorph_val _).of_comp
    ((R.isRotationDisc i).isPositiveDiscChart.isOpenEmbedding.continuous.subtype_mk _).continuousAt
    ((R.isRotationDisc i).isPositiveDiscChart.isLocalDiffeomorph z)

theorem isOpenEmbedding_discLift (i : Fin R.count) : IsOpenEmbedding (R.discLift i) :=
  .of_continuous_injective_isOpenMap (R.isLocalDiffeomorph_discLift i).contMDiff.continuous
    (fun _ _ h => (R.eq_of_discLift_eq h).2) (R.isLocalDiffeomorph_discLift i).isOpenMap

/-- The discs mapped to their images in the orbit space. -/
def discMap (y : R.discDomain) : OrbitSpace f :=
  R.quotientDisc (R.exists_discLift_eq y).choose.1 (R.exists_discLift_eq y).choose.2

theorem discMap_discLift (i : Fin R.count) (z : ℂ) :
    R.discMap (R.discLift i z) = R.quotientDisc i z := by
  have h := R.eq_of_discLift_eq (R.exists_discLift_eq (R.discLift i z)).choose_spec
  rw [discMap, h.1, h.2]

theorem isOpenEmbedding_discMap (hF : IsOfFinOrder f.toEquiv) : IsOpenEmbedding R.discMap := by
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun y => ?_)
    (fun y y' h => ?_) fun V hV => ?_
  · obtain ⟨⟨i, z⟩, rfl⟩ := R.exists_discLift_eq y
    rw [← (R.isOpenEmbedding_discLift i).continuousAt_iff,
      show R.discMap ∘ R.discLift i = R.quotientDisc i from funext (R.discMap_discLift i)]
    exact (R.isOpenEmbedding_quotientDisc hF i).continuous.continuousAt
  · obtain ⟨⟨i, z⟩, rfl⟩ := R.exists_discLift_eq y
    obtain ⟨⟨l, w⟩, rfl⟩ := R.exists_discLift_eq y'
    rw [R.discMap_discLift, R.discMap_discLift] at h
    obtain rfl := R.eq_of_quotientDisc_eq hF h
    rw [(R.isOpenEmbedding_quotientDisc hF i).injective h]
  · have : R.discMap '' V = ⋃ i, R.quotientDisc i '' (R.discLift i ⁻¹' V) := by
      ext b
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨⟨i, z⟩, rfl⟩ := R.exists_discLift_eq y
        exact ⟨i, z, hy, (R.discMap_discLift i z).symm⟩
      · rintro ⟨i, z, hz, rfl⟩
        exact ⟨_, hz, R.discMap_discLift i z⟩
    rw [this]
    exact isOpen_iUnion fun i => (R.isOpenEmbedding_quotientDisc hF i).isOpenMap _
      (hV.preimage (R.isOpenEmbedding_discLift i).continuous)

/-- The surface off the orbits of the centres. -/
def freeDomain (hF : IsOfFinOrder f.toEquiv) : TopologicalSpace.Opens S.carrier :=
  ⟨R.centresᶜ, R.isOpen_compl_centres hF⟩

/-- The map to the orbit space from the free part of the surface and from the discs. -/
def glueMap (hF : IsOfFinOrder f.toEquiv) : R.freeDomain hF ⊕ R.discDomain → OrbitSpace f :=
  Sum.elim (fun x => orbitSpaceMap f x) R.discMap

theorem surjective_glueMap (hF : IsOfFinOrder f.toEquiv) : Surjective (R.glueMap hF) := by
  intro b
  induction b using Quotient.inductionOn with
  | h x =>
    obtain hx | ⟨i, hi⟩ := R.exists_orbitSpaceMap_eq hF x
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr (R.discLift i 0), (R.discMap_discLift i 0).trans hi.symm⟩

theorem isLocalHomeomorph_glueMap [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) (hF : IsOfFinOrder f.toEquiv) :
    IsLocalHomeomorph (R.glueMap hF) := by
  refine isLocalHomeomorph_sumElim ?_ (R.isOpenEmbedding_discMap hF).isLocalHomeomorph
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  obtain ⟨N, hN, hxN, hinj⟩ := R.exists_injOn_orbitSpaceMap hf hF x.2
  have hN' : IsOpen ((Subtype.val : R.freeDomain hF → S.carrier) ⁻¹' N) :=
    hN.preimage continuous_subtype_val
  refine ⟨_, hN'.mem_nhds hxN, .of_continuous_injective_isOpenMap
    (((isOpenQuotientMap_orbitSpaceMap hF).continuous.comp continuous_subtype_val).comp
      continuous_subtype_val) ?_ ?_⟩
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    exact Subtype.ext (Subtype.ext (hinj hy hy' h))
  · exact ((isOpenQuotientMap_orbitSpaceMap hF).isOpenMap.comp
      (R.freeDomain hF).isOpen.isOpenMap_subtype_val).comp hN'.isOpenMap_subtype_val

theorem hasSmoothLifts_glueMap (hF : IsOfFinOrder f.toEquiv) :
    HasSmoothLifts (𝓡 2) ∞ (R.glueMap hF) := by
  refine HasSmoothLifts.sumElim (fun u v h => ?_)
    (R.isOpenEmbedding_discMap hF).injective.hasSmoothLifts fun b a h => ?_
  · obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 h
    obtain ⟨g, hg, hgu, hgv⟩ := (R.freeDomain hF).exists_isLocalDiffeomorphAt_lift (u := v)
      (((R.freeDomain hF).isLocalDiffeomorph_val u).comp (K := 𝓡 2) (P := S.carrier)
        (isLocalDiffeomorph_toEquiv_pow j _)) hj
    refine ⟨g, hg.contMDiffAt, hgu, ?_⟩
    filter_upwards [hgv] with w hw
    exact (congrArg (orbitSpaceMap f) hw).trans (orbitSpaceMap_pow j _)
  · obtain ⟨⟨i, z⟩, rfl⟩ := R.exists_discLift_eq b
    rw [R.discMap_discLift] at h
    have hz : z ≠ 0 := fun hz => a.2 ((R.orbitSpaceMap_eq_quotientDisc hF h.symm).2 hz)
    obtain ⟨z₀, rfl⟩ := surjective_powTurn (R.isRotationDisc i).p_pos z
    rw [R.quotientDisc_powTurn hF] at h
    obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 h
    have hz₀ : z₀ ≠ 0 := fun h0 => hz ((powTurn_eq_zero_iff (R.isRotationDisc i).p_pos).2 h0)
    have hδ := R.isLocalDiffeomorph_discLift i (powTurn (R.p i) z₀)
    have hπ := isLocalDiffeomorphAt_powTurn (R.isRotationDisc i).p_pos hz₀
    set s := hδ.localInverse
    set t := hπ.localInverse
    have hs0 : s (R.discLift i (powTurn (R.p i) z₀)) = powTurn (R.p i) z₀ :=
      hδ.localInverse_left_inv hδ.localInverse_mem_target
    have ht0 : t (powTurn (R.p i) z₀) = z₀ :=
      hπ.localInverse_left_inv hπ.localInverse_mem_target
    have hts : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (t ∘ s) (R.discLift i (powTurn (R.p i) z₀)) :=
      hδ.localInverse_isLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
        (by rw [hs0]; exact hπ.localInverse_isLocalDiffeomorphAt)
    have hG : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ((⇑(f.toEquiv ^ j) ∘ R.disc i) ∘ (t ∘ s))
        (R.discLift i (powTurn (R.p i) z₀)) :=
      hts.comp (K := 𝓡 2) (P := S.carrier)
        (((R.isRotationDisc i).isPositiveDiscChart.isLocalDiffeomorph _).comp (K := 𝓡 2)
          (P := S.carrier) (isLocalDiffeomorph_toEquiv_pow j _))
    obtain ⟨g, hg, hga, hgv⟩ := (R.freeDomain hF).exists_isLocalDiffeomorphAt_lift (u := a) hG
      (by simpa only [comp_apply, hs0, ht0] using hj)
    refine ⟨g, hg, hga, ?_⟩
    have hsc : ContinuousAt s (R.discLift i (powTurn (R.p i) z₀)) :=
      hδ.localInverse_contMDiffAt.continuousAt
    filter_upwards [hgv, hδ.localInverse_eventuallyEq_right,
      hsc.tendsto.eventually (hs0.symm ▸ hπ.localInverse_eventuallyEq_right)] with y hy hys hyt
    calc orbitSpaceMap f (g y) = orbitSpaceMap f ((f.toEquiv ^ j) (R.disc i (t (s y)))) :=
          congrArg (orbitSpaceMap f) hy
      _ = R.quotientDisc i (powTurn (R.p i) (t (s y))) := by
          rw [orbitSpaceMap_pow, R.quotientDisc_powTurn hF]
      _ = R.quotientDisc i (s y) := congrArg _ hyt
      _ = R.discMap y := ((congrArg R.discMap hys).symm.trans (R.discMap_discLift i (s y))).symm

/-- The quotient of a connected closed oriented surface by a periodic orientation-preserving
diffeomorphism, with the projection and a positive disc about the image of each centre. -/
theorem exists_quotient [ConnectedSpace S.carrier]
    (hf : IsOrientationPreserving S.orientation S.orientation f) {m : ℕ} (hm : 1 ≤ m)
    (hfm : (f.toEquiv : Equiv.Perm S.carrier) ^ m = 1) :
    ∃ (B : ClosedOrientedManifold 2) (q : S.carrier → B.carrier),
      ConnectedSpace B.carrier ∧ Continuous q ∧ Surjective q ∧
      (∀ x y, q x = q y ↔ ∃ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x = y) ∧
      (∀ x, x ∉ R.centres → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q x ∧
        PreservesOrientationAt S.orientation B.orientation q x) ∧
      ∀ i, ∃ χ : ℂ → B.carrier, IsPositiveDiscChart B χ ∧
        ∀ z, q (R.disc i z) = χ (powTurn (R.p i) z) := by
  classical
  have hF : IsOfFinOrder f.toEquiv := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hfm⟩
  have hloc := R.isLocalHomeomorph_glueMap hf hF
  have hsurj := R.surjective_glueMap hF
  have hlifts := R.hasSmoothLifts_glueMap hF
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (OrbitSpace f) := hloc.chartedSpace hsurj
  have : IsManifold (𝓡 2) ∞ (OrbitSpace f) := hlifts.isManifold hloc hsurj
  have : IsManifold (𝓡 2) 1 (OrbitSpace f) := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space (OrbitSpace f) := t2Space_orbitSpace hF
  have hglue : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (R.glueMap hF) :=
    hlifts.isLocalDiffeomorph hloc hsurj
  have hq : ∀ x, x ∉ R.centres → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (orbitSpaceMap f) x :=
    fun x hx => IsLocalDiffeomorphAt.of_comp_right
      ((R.freeDomain hF).isLocalDiffeomorph_val ⟨x, hx⟩)
      (((isLocalDiffeomorph_inl (M' := R.discDomain) (⟨x, hx⟩ : R.freeDomain hF)).comp (K := 𝓡 2)
        (P := OrbitSpace f) (hglue _)).congr_of_eventuallyEq (.of_forall fun _ => rfl))
  set e := Complex.orthonormalBasisOneI.repr
  have hχ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (R.quotientDisc i) := fun i z => by
    refine (((R.isLocalDiffeomorph_discLift i z).comp (K := 𝓡 2)
      (P := R.freeDomain hF ⊕ R.discDomain) (isLocalDiffeomorph_inr _)).comp (K := 𝓡 2)
      (P := OrbitSpace f) (hglue _)).congr_of_eventuallyEq ?_
    exact .of_forall fun w => (R.discMap_discLift i w).symm
  have hχe : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (R.quotientDisc i ∘ e.symm) := fun i v =>
    (e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2)
      (P := OrbitSpace f) (hχ i _)
  -- the orientations of the tangent spaces
  have hrep : ∀ b : OrbitSpace f, (¬∃ i, b = R.quotientDisc i 0) → b.out ∉ R.centres := by
    intro b hb hc
    obtain h | ⟨i, hi⟩ := R.exists_orbitSpaceMap_eq hF b.out
    · exact h hc
    · exact hb ⟨i, (Quotient.out_eq b).symm.trans hi⟩
  let o : OrbitSpace f →
      Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    fun b => if h : ∃ i, b = R.quotientDisc i 0
      then pushOrientation (LinearEquiv.ofBijective
        (differential (𝓡 2) (𝓡 2) (R.quotientDisc h.choose ∘ e.symm) 0).toLinearMap
        (bijective_differential (hχe _ 0) (by simp))) ((standardOrientation 2).orient 0)
      else pushOrientation (LinearEquiv.ofBijective
        (differential (𝓡 2) (𝓡 2) (orbitSpaceMap f) b.out).toLinearMap
        (bijective_differential (hq _ (hrep b h)) (by simp))) (S.orientation.orient b.out)
  have hfree : ∀ x, x ∉ R.centres → PreservesOrientation
      (differential (𝓡 2) (𝓡 2) (orbitSpaceMap f) x).toLinearMap (S.orientation.orient x)
      (o (orbitSpaceMap f x)) := by
    intro x hx
    have hno : ¬∃ i, orbitSpaceMap f x = R.quotientDisc i 0 := fun ⟨i, hi⟩ =>
      hx ((R.orbitSpaceMap_eq_quotientDisc hF hi).2 rfl)
    have h0 : PreservesOrientation
        (differential (𝓡 2) (𝓡 2) (orbitSpaceMap f) (orbitSpaceMap f x).out).toLinearMap
        (S.orientation.orient (orbitSpaceMap f x).out) (o (orbitSpaceMap f x)) := by
      simp only [o, dif_neg hno]
      exact preservesOrientation_push _ _
    obtain ⟨j, hj⟩ := (orbitSpaceMap_eq_iff hF).1 (Quotient.out_eq (orbitSpaceMap f x)).symm
    rw [← hj] at h0
    have hc := differential_comp (g := orbitSpaceMap f) (f := ⇑(f.toEquiv ^ j)) (x := x)
      ((hq _ fun h => hx (R.mem_centres_of_pow_mem hF h)).mdifferentiableAt (by simp))
      ((contMDiff_toEquiv_pow j).mdifferentiable (by simp) x)
    rw [show orbitSpaceMap f ∘ ⇑(f.toEquiv ^ j) = orbitSpaceMap f from
      funext (orbitSpaceMap_pow j)] at hc
    rw [hc]
    exact PreservesOrientation.comp (isOrientationPreserving_toEquiv_pow hf j x) h0
  have hdisc : ∀ i v, PreservesOrientation
      (differential (𝓡 2) (𝓡 2) (R.quotientDisc i ∘ e.symm) v).toLinearMap
      ((standardOrientation 2).orient v) (o (R.quotientDisc i (e.symm v))) := by
    intro i v
    rcases eq_or_ne (e.symm v) 0 with hv | hv
    · obtain rfl : v = 0 := e.symm.map_eq_zero_iff.1 hv
      have hyes : ∃ l, R.quotientDisc i (e.symm 0) = R.quotientDisc l 0 := ⟨i, by rw [hv]⟩
      have hi : hyes.choose = i := (R.eq_of_quotientDisc_eq hF hyes.choose_spec).symm
      simp only [o, dif_pos hyes]
      have key : ∀ l, l = i → PreservesOrientation
          (differential (𝓡 2) (𝓡 2) (R.quotientDisc i ∘ e.symm) 0).toLinearMap
          ((standardOrientation 2).orient 0)
          (pushOrientation (LinearEquiv.ofBijective
            (differential (𝓡 2) (𝓡 2) (R.quotientDisc l ∘ e.symm) 0).toLinearMap
            (bijective_differential (hχe _ 0) (by simp))) ((standardOrientation 2).orient 0)) := by
        rintro _ rfl
        exact preservesOrientation_push (LinearEquiv.ofBijective
          (differential (𝓡 2) (𝓡 2) (R.quotientDisc _ ∘ e.symm) 0).toLinearMap
          (bijective_differential (hχe _ 0) (by simp))) _
      exact key _ hi
    · have hp := (R.isRotationDisc i).p_pos
      obtain ⟨z₀, hz₀⟩ := surjective_powTurn hp (e.symm v)
      have hz₀' : z₀ ≠ 0 := fun h => hv (hz₀ ▸ (powTurn_eq_zero_iff hp).2 h)
      have hv₀ : e.symm (e z₀) ≠ 0 := by simpa using hz₀'
      obtain ⟨hwd, hwo⟩ := preservesOrientationAt_powTurn hp hv₀
      have hx : R.disc i z₀ ∉ R.centres := fun h => hz₀' ((R.disc_mem_centres_iff hF).1 h)
      have hφ := (R.isRotationDisc i).isPositiveDiscChart
      have hφd : MDifferentiableAt (𝓡 2) (𝓡 2) (R.disc i ∘ e.symm) (e z₀) :=
        ((e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _).comp (K := 𝓡 2)
          (P := S.carrier) (hφ.isLocalDiffeomorph _)).mdifferentiableAt (by simp)
      have hval : (e ∘ powTurn (R.p i) ∘ e.symm) (e z₀) = v := by simp [hz₀]
      have h1 : PreservesOrientation
          (differential (𝓡 2) (𝓡 2) (orbitSpaceMap f ∘ (R.disc i ∘ e.symm)) (e z₀)).toLinearMap
          ((standardOrientation 2).orient (e z₀)) (o (R.quotientDisc i (e.symm v))) := by
        have hxe : (R.disc i ∘ e.symm) (e z₀) = R.disc i z₀ := by simp
        rw [differential_comp (by rw [hxe]; exact (hq _ hx).mdifferentiableAt (by simp)) hφd]
        refine PreservesOrientation.comp (hφ.isOrientationPreserving (e z₀)) ?_
        rw [← hz₀, R.quotientDisc_powTurn hF]
        show PreservesOrientation
          (differential (𝓡 2) (𝓡 2) (orbitSpaceMap f) ((R.disc i ∘ e.symm) (e z₀))).toLinearMap
          (S.orientation.orient ((R.disc i ∘ e.symm) (e z₀))) _
        rw [hxe]
        exact hfree _ hx
      rw [show orbitSpaceMap f ∘ (R.disc i ∘ e.symm) =
          (R.quotientDisc i ∘ e.symm) ∘ (e ∘ powTurn (R.p i) ∘ e.symm) from funext fun w => by
        simp [R.quotientDisc_powTurn hF],
        differential_comp ((hχe i _).mdifferentiableAt (by simp)) hwd] at h1
      have h2 := PreservesOrientation.of_comp_right hwo h1
      rwa [hval] at h2
  let oB : ManifoldOrientation (𝓡 2) (OrbitSpace f) := .ofMap o fun b => by
    induction b using Quotient.inductionOn with
    | h x =>
    obtain hx | ⟨i, hi⟩ := R.exists_orbitSpaceMap_eq hF x
    · obtain ⟨φ, p, k, r, hd, hφ0, hsub, -, -⟩ :=
        exists_isRotationDisc hf hF x ((R.isOpen_compl_centres hF).mem_nhds hx)
      have hφd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (φ ∘ e.symm) := fun v =>
        (e.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2)
          (P := S.carrier) (hd.isPositiveDiscChart.isLocalDiffeomorph _)
      have hcomp : ∀ v, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (orbitSpaceMap f ∘ φ ∘ e.symm) v :=
        fun v => (hφd v).comp (K := 𝓡 2) (P := OrbitSpace f) (hq _ (hsub (mem_range_self _)))
      refine ⟨standardOrientation 2, orbitSpaceMap f ∘ φ ∘ e.symm, 0, by simp [hφ0]; rfl,
        (hcomp 0).contMDiffAt.of_le (by simp),
        ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 fun v _ =>
          (IsLocalDiffeomorph.isLocalHomeomorph hcomp) v).map_nhds_eq 0).ge,
        .of_forall fun v => ?_⟩
      rw [differential_comp (g := orbitSpaceMap f) (f := φ ∘ e.symm)
        ((hq _ (hsub (mem_range_self _))).mdifferentiableAt (by simp))
        ((hφd v).mdifferentiableAt (by simp))]
      exact PreservesOrientation.comp (hd.isPositiveDiscChart.isOrientationPreserving v)
        (hfree _ (hsub (mem_range_self _)))
    · exact ⟨standardOrientation 2, R.quotientDisc i ∘ e.symm, 0, by simp; exact hi.symm,
        (hχe i 0).contMDiffAt.of_le (by simp),
        ((hχe i).isLocalHomeomorph.map_nhds_eq 0).ge, .of_forall (hdisc i)⟩
  refine ⟨{ carrier := OrbitSpace f, orientation := oB }, orbitSpaceMap f, ?_,
    (isOpenQuotientMap_orbitSpaceMap hF).continuous,
    (isOpenQuotientMap_orbitSpaceMap hF).surjective,
    fun x y => orbitSpaceMap_eq_iff hF, fun x hx => ⟨hq x hx, hfree x hx⟩, fun i =>
      ⟨R.quotientDisc i, ⟨R.isOpenEmbedding_quotientDisc hF i, hχ i, hdisc i⟩,
        fun z => (R.quotientDisc_powTurn hF i z).symm⟩⟩
  exact (isOpenQuotientMap_orbitSpaceMap hF).surjective.connectedSpace
    (isOpenQuotientMap_orbitSpaceMap hF).continuous

end RotationDiscs

end Canon

end
