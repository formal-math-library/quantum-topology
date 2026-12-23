/-
The framing of a straight row put into the plane of the drawing.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Lemmas.Links5.Proofs.RibbonRelation.PushFraming
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straight rows with framings in the plane

Where a graph is straight it may have framings that leave the plane of the drawing.  Its framings
can be projected to the plane over a part of the row, without any other change.

## Main results

* `Links5.RibbonRelation.exists_flatRow`
-/

universe u v w

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph ManifoldOrientation TangleEnd extendById extendById_apply
  extendById_of_notMem contMDiff_extendById tangentMap_extendById tangentMap_extendById_of_notMem)
open Canon.Skein (IsPositiveEmbedding IsStraightRow RibbonPicture RibbonPoint
  SpacePicture columnBox columnBox_subset coord isCompact_columnBox)
open RibbonSkein.OtherBridge

/-- The map of space that multiplies the last coordinate by `1 - χ`. -/
def flattenBy (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := !₂[z 0, z 1, (1 - χ z) * z 2]

variable {χ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The map is smooth. -/
theorem contDiff_flattenBy (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (flattenBy χ) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [flattenBy] <;> fun_prop

/-- The derivative of the map in the middle plane. -/
theorem fderiv_flattenBy (hχ : ContDiff ℝ ∞ χ) {z : EuclideanSpace ℝ (Fin 3)} (hz : z 2 = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (flattenBy χ) z v = !₂[v 0, v 1, (1 - χ z) * v 2] := by
  have hp : ∀ i (w : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) w :=
    fun i w => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h2 := ((hχ.differentiable (by simp) z).hasFDerivAt.const_sub 1).mul (hp 2 z)
  have h := (contDiff_flattenBy hχ).differentiable (by simp) z
  have key : ∀ i {g : EuclideanSpace ℝ (Fin 3) → ℝ} {g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ},
      HasFDerivAt g g' z → (∀ w, flattenBy χ w i = g w) → fderiv ℝ (flattenBy χ) z v i = g' v :=
    fun i g g' hg e => DFunLike.congr_fun ((((hp i _).comp z h.hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun w => (e w).symm)).unique hg) v
  ext i
  fin_cases i
  · exact key 0 (hp 0 z) fun w => rfl
  · exact key 1 (hp 1 z) fun w => rfl
  · refine (key 2 h2 fun w => rfl).trans ?_
    simp [hz]

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {s : List (TangleEnd κ)} {lo a b hi : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Flattening commutes with taking the part in a region. -/
theorem flatten_restrict (P : SpacePicture κ Coupon) (U : Set (EuclideanSpace ℝ (Fin 3))) :
    flatten (P.restrict U) = (flatten P).restrict U := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨d, ⟨hd, hm⟩, rfl⟩
    exact ⟨⟨d, hd, rfl⟩, hm⟩
  · rintro ⟨⟨d, hd, rfl⟩, hm⟩
    exact ⟨d, ⟨hd, hm⟩, rfl⟩

/-- In a straight row a strand is vertical and its framing leaves it to the side. -/
theorem exists_rowVectors (hφ : IsPositiveEmbedding o φ) (h : IsNestRow φ T s lo hi)
    {e : T.1.Strand} {t : ℝ} (ht : t ∈ T.1.domain e) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : φ q = T.1.curve e t) (hqC : q ∈ columnBox lo hi) :
    ∃ v n : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) I φ q v : E) = T.1.velocity e t ∧
      (mfderiv (𝓡 3) I φ q n : E) = (T.1.band e t).2 ∧ q 2 = 0 ∧ v 0 = 0 ∧ v 2 = 0 ∧
        v 1 * n 0 < 0 := by
  have hsurj : ∀ w : E, ∃ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) I φ q v : E) = w :=
    (hφ.bijective_mfderiv q).2
  obtain ⟨n, hn⟩ := hsurj (T.1.band e t).2
  obtain ⟨v, hv⟩ := hsurj (T.1.velocity e t)
  have hd : ((⟨q, n⟩, ⟨q, v⟩, T.1.strandColour e) :
      RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈
        (spacePicture φ T).ribbons := by
    refine ⟨e, t, ht, 1, one_pos, Prod.ext (Bundle.TotalSpace.ext hq (heq_of_eq hn))
      (Prod.ext (Bundle.TotalSpace.ext hq (heq_of_eq ?_)) rfl)⟩
    rw [one_smul]
    exact hv
  obtain ⟨j, -, h2, hleft, -, h0', h2'⟩ := h.straight _ ⟨_, ⟨hd, hqC⟩, rfl⟩ hqC
  have hdet := (isFramedLeft_flattenPoint.1 hleft)
  refine ⟨v, n, hv, hn, h2, h0', h2', ?_⟩
  have h3 : 0 < v 0 * n 1 - v 1 * n 0 := hdet
  have h0 : v 0 = 0 := h0'
  rw [h0] at h3
  linarith

section Fixes

variable [T2Space M] (hφ : IsPositiveEmbedding o φ) (hχ : ContDiff ℝ ∞ χ)
  (hχC : ∀ q ∉ columnBox lo hi, χ q = 0)

include hφ hχ hχC

/-- The map of the manifold given by the projection is smooth and changes nothing off the column;
in the middle plane it fixes the points and projects the vectors. -/
theorem extendById_flattenBy : ContMDiff I I ∞ (extendById φ (flattenBy χ)) ∧
    (∀ b : TangentBundle I M, b.proj ∉ φ '' columnBox lo hi →
      tangentMap I I (extendById φ (flattenBy χ)) b = b) ∧
    ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → extendById φ (flattenBy χ) (φ q) = φ q ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        (mfderiv I I (extendById φ (flattenBy χ)) (φ q) (mfderiv (𝓡 3) I φ q v) : E) =
          mfderiv (𝓡 3) I φ q !₂[v 0, v 1, (1 - χ q) * v 2] := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => flattenBy χ p.2 :=
    (contDiff_flattenBy hχ).comp contDiff_snd
  have hgC : ∀ (_ : ℝ) (q : EuclideanSpace ℝ (Fin 3)), q ∉ columnBox lo hi →
      flattenBy χ q = q := fun _ q hq => by
    ext i
    fin_cases i <;> simp [flattenBy, hχC q hq]
  have hK := isCompact_columnBox lo hi
  refine ⟨(contMDiff_extendById hφ.2.1 hφ.1 hφ.bijective_mfderiv hg hK hgC).comp
    (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id),
    fun b hb => tangentMap_extendById_of_notMem (s := 0) hφ.1 hK hgC hb, fun q hq => ?_⟩
  have e : flattenBy χ q = q := by
    ext i
    fin_cases i <;> simp [flattenBy, hq]
  refine ⟨(extendById_apply hφ.1.injective _ q).trans (congrArg φ e), fun v => ?_⟩
  refine (mfderiv_extendById hφ hK hg hgC 0 q v).trans ?_
  rw [fderiv_flattenBy hχ hq]
  exact congrArg (fun z => (mfderiv (𝓡 3) I φ z _ : E)) e

/-- **The map fixes the strands** of a graph that is straight in the column. -/
theorem fixesStrands_flattenBy (h : IsNestRow φ T s lo hi)
    (hc : CouponsShown φ T (columnBox lo hi)) :
    FixesStrands T.1 (extendById φ (flattenBy χ)) := by
  obtain ⟨hs, hout, hin⟩ := extendById_flattenBy hφ hχ hχC
  have hout2 : ∀ b : TangentBundle I M, b.proj ∉ φ '' columnBox lo hi →
      (mfderiv I I (extendById φ (flattenBy χ)) b.proj b.2 : E) = b.2 := fun b hb =>
    congrArg (fun x : TangentBundle I M => (x.2 : E)) (hout b hb)
  refine ⟨hs, fun e t ht => ?_, fun e t ht => ?_, fun i b k hk => ?_⟩
  · by_cases hm : T.1.curve e t ∈ φ '' columnBox lo hi
    · obtain ⟨q, hq, hqe⟩ := hm
      obtain ⟨-, -, -, -, h2, -⟩ := exists_rowVectors hφ h ht hqe hq
      rw [← hqe]
      exact (hin q h2).1
    · exact congrArg (fun x : TangentBundle I M => x.proj) (hout (T.1.band e t) hm)
  · by_cases hm : T.1.curve e t ∈ φ '' columnBox lo hi
    · obtain ⟨q, hq, hqe⟩ := hm
      obtain ⟨v, n, hv, hn, h2, h0, -, hvn⟩ := exists_rowVectors hφ h ht hqe hq
      have e : (mfderiv I I (extendById φ (flattenBy χ)) (T.1.curve e t) (T.1.band e t).2 : E) =
          mfderiv (𝓡 3) I φ q !₂[n 0, n 1, (1 - χ q) * n 2] := by
        rw [← hqe, ← hn]
        exact (hin q h2).2 n
      rw [e, ← hv]
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) I φ q
      have hz : x • v + y • !₂[n 0, n 1, (1 - χ q) * n 2] = (0 : EuclideanSpace ℝ (Fin 3)) :=
        (hφ.bijective_mfderiv q).1 (((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _)
          (L.map_smul _ _))).trans (hxy.trans L.map_zero.symm))
      have z0 : x * v 0 + y * n 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hz
      have z1 : x * v 1 + y * n 1 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hz
      have hy : y = 0 := by
        rw [h0, mul_zero, zero_add] at z0
        exact (mul_eq_zero.1 z0).resolve_right fun h => by simp [h] at hvn
      rw [hy, zero_mul, add_zero] at z1
      exact ⟨(mul_eq_zero.1 z1).resolve_right fun h => by simp [h] at hvn, hy⟩
    · rw [show (mfderiv I I (extendById φ (flattenBy χ)) (T.1.curve e t) (T.1.band e t).2 : E) = _
        from hout2 (T.1.band e t) hm]
      exact T.1.linearIndependent_band e ht
  · refine hout2 _ fun ⟨q, hq, hqe⟩ => ?_
    obtain ⟨c, p⟩ := k
    obtain ⟨c', ⟨hc', -⟩, p', hp'⟩ := hc.exists_coupon hφ.1.injective (mem_iUnion.2 ⟨c, _,
      Canon.Skein.RibbonLinking.portPoint_mem _ p,
      ((T.1.attached i b c p hk).2.2.1.symm.trans hqe.symm :)⟩) hq
    exact h.coupon_notMem hc' p' (hp' ▸ hq)

/-- The framings of the graph with projected framings. -/
theorem mem_spacePicture_pushFraming (h : IsNestRow φ T s lo hi)
    (hc : CouponsShown φ T (columnBox lo hi))
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    d ∈ (spacePicture φ ⟨pushFraming (fixesStrands_flattenBy hφ hχ hχC h hc), T.2⟩).ribbons ↔
      ∃ d₀ ∈ (spacePicture φ T).ribbons, d = (⟨d₀.framed.proj, (!₂[coord 0 d₀.framed,
        coord 1 d₀.framed, (1 - χ d₀.framed.proj) * coord 2 d₀.framed] :
          EuclideanSpace ℝ (Fin 3))⟩, d₀.direction, d₀.colour) := by
  obtain ⟨-, hout, hin⟩ := extendById_flattenBy hφ hχ hχC
  have hf := fixesStrands_flattenBy hφ hχ hχC h hc
  have key : ∀ d₀ ∈ (spacePicture φ T).ribbons,
      pushVector (extendById φ (flattenBy χ)) (tangentMap (𝓡 3) I φ d₀.framed) =
        tangentMap (𝓡 3) I φ ⟨d₀.framed.proj, (!₂[coord 0 d₀.framed,
        coord 1 d₀.framed, (1 - χ d₀.framed.proj) * coord 2 d₀.framed] :
          EuclideanSpace ℝ (Fin 3))⟩ := fun d₀ hd₀ => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    by_cases hm : d₀.framed.proj ∈ columnBox lo hi
    · obtain ⟨j, -, h2, -⟩ := h.straight _ ⟨_, ⟨hd₀, hm⟩, rfl⟩ hm
      exact (hin _ h2).2 d₀.framed.2
    · have e : (!₂[coord 0 d₀.framed, coord 1 d₀.framed,
          (1 - χ d₀.framed.proj) * coord 2 d₀.framed] : EuclideanSpace ℝ (Fin 3)) =
            d₀.framed.2 := by
        ext i
        fin_cases i <;> simp [hχC _ hm, coord]
      exact (congrArg (fun x : TangentBundle I M => (x.2 : E))
        (hout (tangentMap (𝓡 3) I φ d₀.framed) fun hm' => hm (hφ.1.injective.mem_set_image.1 hm')
          )).trans (congrArg (fun z => (mfderiv (𝓡 3) I φ d₀.framed.proj z : E)) e.symm)
  constructor
  · intro hd
    obtain ⟨e, he, hde⟩ := (mem_ribbons_pushFraming hf).1 hd
    have h1 := congrArg Prod.fst hde
    have hproj : φ d.framed.proj = e.framed.proj := congrArg Bundle.TotalSpace.proj h1
    have hsnd : (mapPoint φ d).2 = e.2 := (congrArg Prod.snd hde :)
    obtain ⟨n, hn⟩ := (hφ.bijective_mfderiv d.framed.proj).2 e.framed.2
    let d₀ : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
      (⟨d.framed.proj, n⟩, d.direction, d.colour)
    have hmap : mapPoint φ d₀ = e :=
      Prod.ext (Bundle.TotalSpace.ext hproj (heq_of_eq hn)) hsnd
    have hd₀ : d₀ ∈ (spacePicture φ T).ribbons := (show mapPoint φ d₀ ∈ _ from hmap ▸ he)
    have h2 := (h1.trans (congrArg (fun x => pushVector _ x.framed) hmap.symm)).trans (key d₀ hd₀)
    exact ⟨d₀, hd₀, Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq
      ((hφ.bijective_mfderiv d.framed.proj).1
        (congrArg (fun x : TangentBundle I M => (x.2 : E)) h2)))) rfl⟩
  · rintro ⟨d₀, hd₀, rfl⟩
    exact (mem_ribbons_pushFraming hf).2 ⟨_, hd₀, Prod.ext (key d₀ hd₀).symm rfl⟩

end Fixes

/-- **The framings of a straight row can be put into the plane of the drawing** over an inner part
of the row, without any other change. -/
theorem exists_flatRow [T2Space M] (hφ : IsPositiveEmbedding o φ) (h : IsNestRow φ T s lo hi)
    (hc : CouponsShown φ T (columnBox lo hi)) (ha : lo < a) (hb : b < hi) :
    ∃ T₁ : ClosedEmbeddedRibbonGraph κ Coupon I M,
      (RibbonPicture.ofGraph T₁.1).coupons = (RibbonPicture.ofGraph T.1).coupons ∧
      (RibbonPicture.ofGraph T₁.1).restrict (φ '' columnBox lo hi)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox lo hi)ᶜ ∧
      flatten (spacePicture φ T₁) = flatten (spacePicture φ T) ∧
      IsStraightRow (spacePicture φ T₁) s (fun k => nestPlace k) a b := by
  have hO : IsOpen {z : EuclideanSpace ℝ (Fin 3) | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo lo hi} := by
    simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage (by fun_prop)))
  have hK : IsClosed ((⋃ k : Fin s.length, {z : EuclideanSpace ℝ (Fin 3) | z 0 = nestPlace k}) ∩
      {z | z 2 = 0 ∧ z 1 ∈ Icc a b}) := by
    simp only [ofPred_and]
    exact (isClosed_iUnion_of_finite fun k => isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop)))
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    hO.isClosed_compl hK (disjoint_compl_left_iff_subset.2 fun z hz => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz.1
      exact ⟨(congrArg abs hk).trans_lt (h.abs_lt k), by simp [hz.2.1], ha.trans_le hz.2.2.1,
        hz.2.2.2.trans_lt hb⟩)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχC : ∀ q ∉ columnBox lo hi, χ q = 0 := fun q hq => hχ0 fun hq' =>
    hq ⟨hq'.1.le, hq'.2.1.le, hq'.2.2.1.le, hq'.2.2.2.le⟩
  have hf := fixesStrands_flattenBy hφ hχ hχC h hc
  have hmem := fun d => mem_spacePicture_pushFraming hφ hχ hχC h hc (d := d)
  have hflat : flatten (spacePicture φ ⟨pushFraming hf, T.2⟩) = flatten (spacePicture φ T) := by
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨d₀, hd₀, rfl⟩ := (hmem d).1 hd
      exact ⟨d₀, hd₀, rfl⟩
    · rintro ⟨d₀, hd₀, rfl⟩
      exact ⟨_, (hmem _).2 ⟨d₀, hd₀, rfl⟩, rfl⟩
  refine ⟨⟨pushFraming hf, T.2⟩, rfl, ?_, hflat, h.strictMono, h.abs_lt, ?_, ?_, ?_⟩
  · have hout : ∀ b : TangentBundle I M, b.proj ∉ φ '' columnBox lo hi →
        pushVector (extendById φ (flattenBy χ)) b = b := fun b hb =>
      Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg (fun x : TangentBundle I M => (x.2 : E))
        ((extendById_flattenBy hφ hχ hχC).2.1 b hb) :))
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
    · rintro ⟨hd, hn⟩
      obtain ⟨d₀, hd₀, rfl⟩ := (mem_ribbons_pushFraming hf).1 hd
      exact ⟨mem_of_eq_of_mem (Prod.ext (hout _ hn) rfl) hd₀, hn⟩
    · rintro ⟨hd, hn⟩
      exact ⟨(mem_ribbons_pushFraming hf).2 ⟨d, hd, Prod.ext (hout _ hn).symm rfl⟩, hn⟩
  · refine eq_empty_of_forall_notMem fun c ⟨hc', p, hp⟩ => ?_
    have hp' := columnBox_subset ha.le hb.le hp
    exact h.coupons.subset ⟨⟨hc', p, hp'⟩, p, hp'⟩
  · intro k y hy
    obtain ⟨_, ⟨d, ⟨hd, -⟩, rfl⟩, he⟩ := h.covered k y ⟨ha.le.trans hy.1, hy.2.trans hb.le⟩
    exact ⟨_, (hmem _).2 ⟨d, hd, rfl⟩, he⟩
  · intro d hd hp
    obtain ⟨d₀, hd₀, rfl⟩ := (hmem d).1 hd
    have hp' : d₀.framed.proj ∈ columnBox lo hi := columnBox_subset ha.le hb.le hp
    obtain ⟨j, h0, h2, hleft, hend, hdir⟩ := h.straight _ ⟨_, ⟨hd₀, hp'⟩, rfl⟩ hp'
    refine ⟨j, h0, h2, ⟨?_, ?_⟩, hend, hdir⟩
    · have e : χ d₀.framed.proj = 1 := hχ1 ⟨mem_iUnion.2 ⟨j, h0⟩, h2, hp.2.2⟩
      simp [coord, RibbonPoint.framed, e]
    · exact hleft.2

end Links5.RibbonRelation

end
