import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CrossingTriples
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.RunningCores
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.SquashedCore
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.StandingTriple
import Canon.Bridge.Proofs.Skein.Marked.CrossingColumn
import Canon.Bridge.Proofs.Skein.Marked.SurgeryPieces
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Skein triples have Kauffman triples as cores

Three stated tangles of bands which differ by a crossing and its two smoothings in a ball have cores
which form a Kauffman triple of stated tangles.

## Main results

* `Published3.Links.Tangles.exists_isStatedKauffmanTriple`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge Skein.KRel
open Skein.Bigon (stdRibbon)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

section Column

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c ρ : ℝ} {M M' : Set (EuclideanSpace ℝ (Fin 3))}
  {α β : Canon.Skein.StatedTangle F}

/-- A point of the closed box outside the open one is in all models which are axial outside the
middle, or in none. -/
private theorem mem_iff_of_notMem_modelBox (hM : IsAxialOutside M) (hM' : IsAxialOutside M')
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ M) (hb : q ∉ modelBox) : q ∈ M' := by
  have h2 := hM.1 q hq
  have h : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| := by
    by_contra! h
    refine hb fun i => ?_
    fin_cases i
    exacts [h.1.trans_lt (by norm_num), h.2.trans_lt (by norm_num), h2.trans_lt (by norm_num)]
  exact (hM'.2 q h).2 ((hM.2 q h).1 hq)

/-- **Tangles which agree outside the closed box of a column** and are two models in it, axial
outside the middle, agree with these models in the column. -/
theorem agreesInColumn_of_closedBox (hψ : IsPlaneChartMap ψ) (hρ : ρ ≠ 0) (hM : IsAxialOutside M)
    (hM' : IsAxialOutside M')
    (hα : ∀ z : FramedPoint F, z.proj ∈ column (ψ ∘ planePoint) c ρ '' closedBox →
      (z ∈ α.support ↔ z ∈ columnPiece (ψ ∘ planePoint) c ρ M))
    (hβ : ∀ z : FramedPoint F, z.proj ∈ column (ψ ∘ planePoint) c ρ '' closedBox →
      (z ∈ β.support ↔ z ∈ columnPiece (ψ ∘ planePoint) c ρ M'))
    (hout : ∀ z : FramedPoint F, z.proj ∉ column (ψ ∘ planePoint) c ρ '' closedBox →
      (z ∈ α.support ↔ z ∈ β.support)) :
    AgreesInColumn (ψ ∘ planePoint) modelBox c ρ
      {z ∈ α.support | z.proj ∉ column (ψ ∘ planePoint) c ρ '' modelBox} β.statedEnds M' ∅ β := by
  have hinj := column_injective (c := c) hψ hρ
  have hsub : modelBox ⊆ closedBox := fun q hq i => (hq i).le
  refine ⟨?_, by simp [columnEnds]⟩
  ext z
  by_cases hz : z.proj ∈ column (ψ ∘ planePoint) c ρ '' closedBox
  · constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := (hβ z hz).1 h
      by_cases hb : q ∈ modelBox
      · exact .inr ⟨q, ⟨hq, hb⟩, rfl⟩
      · refine .inl ⟨(hα _ hz).2 ⟨q, mem_iff_of_notMem_modelBox hM' hM hq hb, rfl⟩, ?_⟩
        rintro ⟨q', hq', e⟩
        exact hb (hinj e ▸ hq')
    · rintro (⟨h, hb⟩ | ⟨q, hq, rfl⟩)
      · obtain ⟨q, hq, rfl⟩ := (hα z hz).1 h
        exact (hβ _ hz).2 ⟨q, mem_iff_of_notMem_modelBox hM hM' hq fun h => hb ⟨q, h, rfl⟩, rfl⟩
      · exact (hβ _ hz).2 ⟨q, hq.1, rfl⟩
  · rw [← hout z hz]
    constructor
    · exact fun h => .inl ⟨h, fun hb => hz (image_mono hsub hb)⟩
    · rintro (h | ⟨q, hq, rfl⟩)
      exacts [h.1, (hz ⟨q, hsub hq.2, rfl⟩).elim]

end Column

section Move

variable {Ψ : ℝ → F × ℝ → F × ℝ} {X : Set F} {n m : ℕ} {cl : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An isotopy with support in the interior is an interior diffeotopy. -/
theorem isInteriorDiffeotopy_of_support
    (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun q : ℝ × F × ℝ => Ψ q.1 q.2)
    (hb : ∀ u, Bijective (Ψ u) ∧
      ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
    (h0 : ∀ x, Ψ 0 x = x) {C : Set (F × ℝ)} (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
    (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) : Skein.IsInteriorDiffeotopy thickeningModel Ψ where
  contMDiff := hs
  zero := funext h0
  injective u _ := (hb u).1.1
  injective_mfderiv u _ x := ((hb u).2 x).1
  isInteriorPoint u _ x hx := by
    have hC : x ∈ C := by_contra fun h => hx (hfix u x h)
    refine ⟨Skein.isInteriorPoint_prod_real_iff.2 (hCi x hC), Skein.isInteriorPoint_prod_real_iff.2
      (hCi _ (by_contra fun h => hx ((hb u).1.1 (hfix u _ h))))⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Moving a tangle of bands** by an interior diffeotopy and squashing its heights is an
isotopy. -/
theorem exists_isotopicB_squash (hΨ : Skein.IsInteriorDiffeotopy thickeningModel Ψ)
    (h : Skein.IsTangleParam (𝓡∂ 2) X cl a) :
    ∃ h' : Skein.IsTangleParam (𝓡∂ 2) X (fun i => (Prod.map id (squash 1) ∘ Ψ 1) ∘ cl i)
      (fun j => (Prod.map id (squash 1) ∘ Ψ 1) ∘ a j), ∀ σ : Fin m → Bool → ℤˣ,
        (Skein.StatedTangle.ofParam h σ).IsotopicB (Skein.StatedTangle.ofParam h' σ) := by
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 := h.comp_diffeotopy hΨ i1
  refine ⟨isTangleParam_squash h1 1, fun σ => ⟨n, m, fun u i => Prod.map id (squash u) ∘ Ψ u ∘ cl i,
    fun u j => Prod.map id (squash u) ∘ Ψ u ∘ a j, σ,
    Skein.TangleStack.isSmoothBandDeformation_push (hΨ.isSmoothBandDeformation_comp h.1)
      contDiff_squash, fun u hu => isTangleParam_squash (h.comp_diffeotopy hΨ hu) u, ?_, rfl⟩⟩
  have e : ∀ f : ℝ × ℝ → F × ℝ, Prod.map id (squash 0) ∘ Ψ 0 ∘ f = f := fun f => by
    rw [hΨ.zero]
    exact funext fun p => Prod.ext rfl (squash_zero _)
  simp only [e]
  rfl

end Move

variable [T2Space F]

/-- **A skein triple of stated tangles of bands has a Kauffman triple as cores.** -/
theorem exists_isStatedKauffmanTriple (o : Manifold.Orientation (𝓡∂ 2) F)
    {T TA TB : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (h : Skein.StatedTangle.IsSkeinTriple o T TA TB) :
    ∃ α αA αB : Canon.Skein.StatedTangle F, Represents α T ∧ Represents αA TA ∧ Represents αB TB ∧
      IsStatedKauffmanTriple o.toOther α αA αB := by
  obtain ⟨φ, n, m, cl, a, σ, hc, hφ, hT, hset, hout, hends, hrun, hst⟩ :=
    exists_standing_of_isSkeinTriple (T := ![T, TA, TB]) h
  obtain ⟨ψ', c, r, Ψ, hψ', hr, h0, h1, hχ, hΨs, hΨb, hΨ0, ⟨C, -, hCi, hfix⟩, hΨ⟩ :=
    exists_isotopy_ball_box o ⊤ (fun _ _ => trivial) hφ
  have hψ := hψ'.pushOpens
  set ψ : EuclideanSpace ℝ (Fin 2) → F := Subtype.val ∘ ψ'
  have hm := hψ.isPlaneChartMap
  have hΨi := isInteriorDiffeotopy_of_support hΨs hΨb hΨ0 hCi hfix
  set Φ : F × ℝ → F × ℝ := Prod.map id (squash 1) ∘ Ψ 1 with hΦ
  set χ := column (ψ ∘ planePoint) c r
  have hk : (1 : ℝ) / 8 ≤ 1 / 3 := by norm_num
  have i0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hbox : cubeMap (1 / 3) '' Skein.standardBall = closedBox := by
    rw [cubeMap_image_standardBall hk]
    norm_num [closedBox]
  have hΦφ : ∀ p ∈ Skein.standardBall, Φ (φ p) = χ (cubeMap (1 / 3) p) := by
    intro p hp
    have hq : ∀ i, |cubeMap (1 / 3) p i| ≤ 1 := hbox.subset ⟨p, hp, rfl⟩
    have hh : c + r * cubeMap (1 / 3) p 2 ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨a, b⟩ := abs_le.1 (hq 2)
      constructor <;> nlinarith
    show Prod.map id (squash 1) (Ψ 1 (φ p)) = _
    rw [hΨ p hp, boxChart_eq ψ' c r (hq 2)]
    refine Prod.ext rfl ?_
    show squash 1 _ = c + r * cubeMap (1 / 3) p 2
    rw [show ∀ t, squash 1 t = Real.sigmoid t by simp [squash], sigmoid_log_div hh]
  have hinj : Injective Φ := by
    refine Injective.comp (Injective.prodMap injective_id ?_) (hΨb 1).1.1
    exact (strictMono_of_deriv_pos (deriv_squash_pos 1)).injective
  have hKφ : Φ '' (φ '' Skein.standardBall) = χ '' closedBox := by
    rw [← hbox, image_image, image_image]
    exact image_congr hΦφ
  choose h' hiso using fun k => exists_isotopicB_squash hΨi (hc k)
  have hcomp : ∀ k x p, Sum.elim (fun i => Φ ∘ cl k i) (fun j => Φ ∘ a k j) x p =
      Φ (Sum.elim (cl k) (a k) x p) := by
    rintro k (i | j) p <;> rfl
  have hcore : ∀ k x t, core (fun i => Φ ∘ cl k i) (fun j => Φ ∘ a k j) x t =
      Φ (core (cl k) (a k) x t) := by
    rintro k (i | j) p <;> rfl
  have hKb : ∀ p ∈ χ '' closedBox, p.1 ∉ (𝓡∂ 2).boundary F := by
    rintro _ ⟨q, -, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_planeChart hm _)
  have hKc : IsClosed (χ '' closedBox) :=
    ((isCompact_closedBox 1).image (isVerticalChart_column o hψ c hr).1.2.1.continuous).isClosed
  obtain ⟨α, hrep, hin, hsame, hse⟩ := exists_cores (ι := Fin 3) 0 h' (fun k x t ht => by
      rw [hcore]
      exact squash_one_mem _) hKc (fun p hp _ => hKb p hp) (fun k => by
      rw [Skein.TangleStack.bandSystemSet_comp, Skein.TangleStack.bandSystemSet_comp, ← hKφ,
        ← image_sdiff hinj, ← hout k]
      exact image_mono sdiff_subset) (fun k l x s hs hK hb => by
      rw [hcore] at hK hb
      refine (hrun k l x s hs (fun h => hK (hKφ ▸ mem_image_of_mem Φ h)) fun h => hb ?_).comp_left Φ
      rw [hΦ, comp_apply, hΨi.apply_of_mem_boundary (by norm_num)
        (Skein.TangleStack.mem_boundary_prod_real_iff.2 h)]
      exact h) (fun k j b hK => (hKb _ hK (Skein.TangleStack.mem_boundary_prod_real_iff.1
        ((h' k).1.end_mem_boundary j (by cases b <;> simp [endTime]) (by norm_num)))).elim)
      (κ := 128) (by norm_num) σ
  have hstand : ∀ k x s q, (∀ t ∈ Icc (-1 : ℝ) 1, standAt q t ∈ stdRibbon k ∩ Skein.standardBall) →
      (∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (cl k) (a k) x (s, t) = φ (standAt q t)) →
      crossFrame 128 (fun t => Sum.elim (fun i => Φ ∘ cl k i) (fun j => Φ ∘ a k j) x (s, t)) =
        ⟨χ (cubeMap (1 / 3) q), ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ := by
    intro k x s q hq he
    have hlow : ∀ t ∈ Icc (-1 : ℝ) 1, χ (cubeMap (1 / 3) (standAt q t)) =
        (ψ (planePoint !₂[1 / 3 * q 0, 1 / 3 * q 1, 0]),
          c + r * ((q 2 + t / 4 - cubeShift (1 / 3) (q 0) (q 1)) / 32)) := fun t ht => by
      have h2 : |q 2 + t / 4| ≤ 5 / 4 := abs_le_of_mem_stdRibbon (hq t ht).1
      rw [standAt, cubeMap_low _ _ _ h2]
      rfl
    have e1 : ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (fun i => Φ ∘ cl k i) (fun j => Φ ∘ a k j) x (s, t) =
        (ψ (planePoint !₂[1 / 3 * q 0, 1 / 3 * q 1, 0]),
          c + r * ((q 2 + t / 4 - cubeShift (1 / 3) (q 0) (q 1)) / 32)) := fun t ht => by
      rw [hcomp, he t ht, hΦφ _ (hq t ht).2]
      exact hlow t ht
    rw [crossFrame_congr_Icc e1]
    refine Canon.Skein.framedPoint_ext ?_ ?_
    · have := hlow 0 i0
      rw [standAt_zero] at this
      exact this.symm
    · have hd : HasDerivAt (fun t => c + r * ((q 2 + t / 4 - cubeShift (1 / 3) (q 0) (q 1)) / 32))
          (r * (1 / 4 / 32)) 0 :=
        ((((((hasDerivAt_id (0 : ℝ)).div_const 4).const_add (q 2)).sub_const _).div_const
          32).const_mul r).const_add c
      refine (vector_crossFrame_of_vertical (Eventually.of_forall fun _ => rfl) hd 128).trans ?_
      exact Prod.ext rfl (show 128 * (r * (1 / 4 / 32)) = r by ring)
  have hmod : ∀ k (z : FramedPoint F), z.proj ∈ χ '' closedBox →
      (z ∈ (α k).support ↔ z ∈ columnPiece (ψ ∘ planePoint) c r (cubeModel k)) := by
    intro k z hz
    rw [hin k z hz]
    constructor
    · rintro ⟨x, s, hs, rfl⟩
      rw [proj_crossFrame, hcomp, ← hKφ, hinj.mem_set_image] at hz
      obtain ⟨q, hq, he⟩ := hst k x s hs 0 i0 hz
      rw [hstand k x s q hq he]
      exact ⟨_, (forall_mem_stdRibbon_iff k q).1 fun t ht => (hq t ht).1, rfl⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨p, hp, rfl⟩ : q' ∈ cubeMap (1 / 3) '' Skein.standardBall := by
        obtain ⟨q, hq, e⟩ := hz
        rw [hbox]
        exact column_injective hm hr.ne' e ▸ hq
      have hp' := (forall_mem_stdRibbon_iff k p).2 hq'
      have hb : φ p ∈ Skein.bandSystemSet (cl k) (a k) ∩ φ '' Skein.standardBall := by
        rw [hset k]
        exact ⟨p, ⟨by simpa only [standAt_zero] using hp' 0 i0, hp⟩, rfl⟩
      obtain ⟨x, s, hs, t, ht, e⟩ := Skein.KRel.mem_bandSystemSet_iff_elim.1 hb.1
      obtain ⟨q, hq, he⟩ := hst k x s hs t ht (e ▸ hb.2)
      have hpq : standAt q t = p := hφ.2.2 (hq t ht).2 hp ((he t ht).symm.trans e)
      have hq'' := (forall_mem_stdRibbon_iff k q).1 fun t ht => (hq t ht).1
      obtain rfl : p = q := hpq.symm.trans (eq_of_standing ht hq'' (hpq ▸ hq'))
      exact ⟨x, s, hs, hstand k x s p hq he⟩
  have hT' : ∀ k, Represents (α k) (![T, TA, TB] k) := fun k => by
    rw [hT k]
    exact (hrep k).congr (Quot.sound (hiso k (σ k))).symm
  have hE : ∀ k, (α k).statedEnds = (α 0).statedEnds := by
    intro k
    have hb : ∀ l, Skein.bandEnds (fun j => Φ ∘ a k j) (σ k) l =
        Skein.bandEnds (fun j => Φ ∘ a 0 j) (σ 0) l := fun l => by
      rw [Skein.TangleStack.bandEnds_comp, Skein.TangleStack.bandEnds_comp, hends k]
    have hy : ∀ y l, y ∈ Skein.bandEnds (fun j => Φ ∘ a 0 j) (σ 0) l → y ∉ χ '' closedBox := by
      rintro _ l ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ hK <;>
        exact hKb _ hK (Skein.TangleStack.mem_boundary_prod_real_iff.1
          ((h' 0).1.end_mem_boundary j (by simp) hs))
    rw [hse, hse]
    ext ⟨y, l⟩
    constructor
    · rintro ⟨⟨z, hz, e⟩, h⟩
      have h := (hb l).subset h
      exact ⟨⟨z, hsame k 0 z hz (e ▸ hy _ l h), e⟩, h⟩
    · rintro ⟨⟨z, hz, e⟩, h⟩
      exact ⟨⟨z, hsame 0 k z hz (e ▸ hy _ l h), e⟩, (hb l).symm.subset h⟩
  have hag : ∀ k, AgreesInColumn (ψ ∘ planePoint) modelBox c r
      {z ∈ (α 0).support | z.proj ∉ χ '' modelBox} (α 0).statedEnds (cubeModel k) ∅ (α k) := by
    intro k
    rw [← hE k]
    exact agreesInColumn_of_closedBox hm hr.ne' (isAxialOutside_cubeModel 0)
      (isAxialOutside_cubeModel k) (hmod 0) (hmod k) fun z hz =>
        ⟨fun h => hsame 0 k z h hz, fun h => hsame k 0 z h hz⟩
  have hK : IsColumn (ψ ∘ planePoint) modelBox c r
      {z ∈ (α 0).support | z.proj ∉ χ '' modelBox} := by
    refine ⟨hr, by linarith, by linarith, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hb
    exact hz.2 hb
  obtain ⟨αA, hA, iA⟩ := exists_profile hm hK (.inl rfl) (isProfile_cube hk le_rfl)
    isProfile_bendExcess (hag 1)
  obtain ⟨αB, hB, iB⟩ := exists_profile hm hK (.inr rfl) (isProfile_cube hk le_rfl)
    isProfile_bendExcess (hag 2)
  rw [← smoothingModel_eq_profileModel] at hA hB
  rw [← Skein.OtherBridge.smoothingModelA_eq] at hA
  rw [← Skein.OtherBridge.smoothingModelB_eq] at hB
  exact ⟨α 0, αA, αB, hT' 0, (hT' 1).of_isIsotopic (iA.symm _ _),
    (hT' 2).of_isIsotopic (iB.symm _ _), ψ, c, r, _, _, hψ, hK, hag 0, hA, hB⟩

end Published3.Links.Tangles
