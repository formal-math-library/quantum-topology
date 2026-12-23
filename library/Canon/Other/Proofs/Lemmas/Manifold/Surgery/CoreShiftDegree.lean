import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.RibbonSpanning
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Ribbon
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonDegree

/-!
# Degrees of the shifted fields on spanning chains of ribbons

Read in space, the singular field of a subdivision along flags, shifted to the collar of a link,
agrees with the turned shift of minus its hybrid with that of the triangulation in the thin collar
and at high weight. On spanning chains made of ribbons, a chain of high weight and a chain in the
thin collar the two fields have equal degrees when they are joined on the strips of the ribbons.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_notMem_le_add`
* `Canon.SmoothTriangulation.pullVector_backwardRibbonField`
* `Canon.SmoothTriangulation.IsShiftRegions.sphereDegree_turned_coreShift_eq_of_ribbons`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real unitInterval
open Set Filter Function

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

/-- A section continuous on the image is read continuously in space. -/
theorem continuousOn_pullVector_of_image {f : (EuclideanSpace ℝ (Fin 3)) → M}
    {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    {X : ∀ q : M, TangentSpace (𝓡 3) q}
    (hX : ContinuousOn (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) (f '' Z)) :
    ContinuousOn (pullVector f X) Z :=
  (continuousOn_pullVector_uncurry hf (F := fun _ => X) (J := univ)
    (hX.comp continuous_snd.continuousOn fun _ hz => hz.2)).comp (f := fun x => ((0 : ℝ), x))
    (continuous_const.prodMk continuous_id).continuousOn fun _ hx => ⟨trivial, hx⟩

namespace SmoothTriangulation

open FieldDegree Link RibbonCycle

variable [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

omit [Nonempty M] in
/-- Where the flags leaving `C` carry all but `θ` of the weight, some coordinate off `C` exceeds
all others less `θ`. -/
theorem IsFlagSubdivision.exists_notMem_le_add (h : T.IsFlagSubdivision T' F) {θ : ℝ} {q : M}
    (hpos : 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q)
    (hq : 1 - θ ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q) :
    ∃ j ∉ C, ∀ i, (T.homeo.symm q).1 i ≤ (T.homeo.symm q).1 j + θ := by
  classical
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  set w := (T'.homeo.symm q).1
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun v => ¬F v ⊆ C ∧ w v ≠ 0) (fun v => (F v).card) (by
      obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, (Finset.mem_filter.1 hv).2, hne⟩⟩)
  obtain ⟨hv₀C, hw₀⟩ := (Finset.mem_filter.1 hv₀).2
  obtain ⟨j, hj, hjC⟩ := Finset.not_subset.1 hv₀C
  refine ⟨j, hjC, fun i => ?_⟩
  have hsub : ∀ v, ¬F v ⊆ C → w v ≠ 0 → F v₀ ⊆ F v := fun v hv hw =>
    (h.chain t ht v₀ (by_contra fun h' => hw₀ (hy.2 v₀ h')) v
      (by_contra fun h' => hw (hy.2 v h'))).elim id fun h' => (Finset.eq_of_subset_of_card_le h'
        (hmin v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, hw⟩))).symm.subset
  have hb : ∀ v k, simplexBarycentre (F v) k ≤ 1 := fun v k =>
    (mem_Icc_of_mem_stdSimplex (simplexBarycentre_mem_closedSimplex (h.nonempty v)).1 k).2
  have hrest : ∑ v, (if F v ⊆ C then w v else 0) ≤ θ := by
    have hsum : ∑ v, (if F v ⊆ C then w v else 0) +
        T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = 1 := by
      rw [offWeight, ← Finset.sum_filter, Finset.sum_filter_add_sum_filter_not]
      exact hy.1.2
    linarith
  rw [h.homeo_symm_apply, h.homeo_symm_apply]
  calc ∑ v, w v * simplexBarycentre (F v) i
      ≤ ∑ v, (w v * simplexBarycentre (F v) j + if F v ⊆ C then w v else 0) :=
        Finset.sum_le_sum fun v _ => ?_
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl hrest
  have hjv : 0 ≤ simplexBarycentre (F v) j :=
    (simplexBarycentre_mem_closedSimplex (h.nonempty v)).1.1 j
  by_cases hvC : F v ⊆ C
  · rw [if_pos hvC]
    nlinarith [mul_le_mul_of_nonneg_left (hb v i) (hy.1.1 v), mul_nonneg (hy.1.1 v) hjv]
  · rw [if_neg hvC, add_zero]
    by_cases hw : w v = 0
    · simp [hw]
    refine mul_le_mul_of_nonneg_left ?_ (hy.1.1 v)
    have := (h.nonempty v).card_pos
    simp only [simplexBarycentre, if_pos (hsub v hvC hw hj)]
    split_ifs
    exacts [le_rfl, by positivity]

/-- The backward field of a ribbon is read in space as the turned field of the shift that it
turns. -/
theorem pullVector_backwardRibbonField (f : (EuclideanSpace ℝ (Fin 3)) → M) (e : ℝ) (χ ρ : M → ℝ)
    (b V : ∀ q : M, TangentSpace (𝓡 3) q) (x : (EuclideanSpace ℝ (Fin 3))) :
    pullVector f (backwardRibbonField T T' F C e χ ρ b V) x =
      FieldDegree.turnedField (pullVector f (T'.coreShift (Finset.univ.filter fun v => ¬F v ⊆ C)
        e b V
        fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (pullVector f V) (fun y => 1 - ρ (f y)) x := by
  simp only [pullVector, backwardRibbonField, FieldDegree.turnedField, mul_sub, mul_one,
    Real.cos_pi_sub,
    Real.sin_pi_sub]
  refine (map_add _ _ _).trans ?_
  refine congrArg₂ (· + ·) ?_ (map_smul _ _ _)
  rw [smul_neg, ← neg_smul]
  exact map_smul _ _ _

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    {f : (EuclideanSpace ℝ (Fin 3)) → M}
  {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
  {D : Finset (Fin T'.numVertices)}

/-- On spanning chains of ribbons, a chain of high weight off the zeros and one in the thin collar,
the shifted singular field of the subdivision and the turned shift of minus its hybrid have equal
degrees, if their ribbon fields are joined on the strips without zeros. -/
theorem IsShiftRegions.sphereDegree_turned_coreShift_eq_of_ribbons
    (hR : T.IsShiftRegions T' C F A B θ χ ε) (hτ : L.IsOpenTubeFamily τ)
    (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
    (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinj : InjOn f L.complement) (hoff : ∀ x ∈ L.complement, 0 < T'.offWeight D (f x))
    {e : ℝ} (he : 0 < e) {b V : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hV : ContinuousOn (fun q => (⟨q, V q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hbV : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • V q ≠ 0 ∧ (1 - s) • V q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hcollar : ∀ x ∈ thinCollar τ (3 / 4), T'.offWeight D (f x) ≤ e)
    (hcol : EqOn (pullVector f b) (collarField τ) (thinCollar τ (3 / 4)))
    (hrad : EqOn (pullVector f V) (collarRadial τ) (thinCollar τ (3 / 4)))
    {ρ : M → ℝ} (hρ : ∀ x ∈ L.complement, ρ (f x) = 1 - turnWeight τ x)
    {Q : Finset (EuclideanSpace ℝ (Fin 3))} (hQ : ∀ x ∈ L.complement, x ∉ Q →
      pullVector f (T'.coreShift D e b V T'.stiefelField) x ≠ 0)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z) (hZL : Z ⊆ L.complement) {g : C(↥Z, M)}
    (hgf : ∀ x, g x = f x)
    {κ : Type} [Fintype κ] {δ : ℝ} {Rb : κ → RibbonCycle F C δ} {P : κ → Prop}
    {l₀ lam a : ℝ} (hl : l₀ ∈ Icc (0 : ℝ) 1) (hlam : lam ∈ Icc (0 : ℝ) 1) (hle : l₀ ≤ lam)
    (ha : 4 * e ≤ a) (haθ : 1 - θ ≤ a) (halam : a ≤ lam)
    (hlow : ∀ x ∈ L.complement, T'.offWeight D (f x) ≤ l₀ → x ∈ thinCollar τ (1 / 4))
    (hrange : ∀ k, P k → image2 (Rb k).loop (uIcc l₀ lam) (Icc 0 1) ⊆ range g)
    (hQloop : ∀ k, P k → ∀ x : ↥Z, (x : (EuclideanSpace ℝ (Fin 3))) ∈ Q → ∀ t ∈ Icc (0 : ℝ) 1,
      g x ≠ (Rb k).loop lam t)
    (hstrip : ∀ k, P k → ∃ H : ∀ (_ : ℝ) (l t : ℝ), TangentSpace (𝓡 3) ((Rb k).loop l t),
      ContinuousOn (fun z : ℝ × ℝ × ℝ => (⟨(Rb k).loop z.2.1 z.2.2, H z.1 z.2.1 z.2.2⟩ :
        TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ (Icc l₀ lam ×ˢ univ)) ∧
      (∀ s l t, H s l (t + 1) = H s l t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc l₀ lam, ∀ t, H s l t ≠ 0) ∧
      (∀ l ∈ Icc l₀ lam, ∀ t,
        H 0 l t = forwardRibbonField T T' F C e b V ((Rb k).loop l t) ∧
        H 1 l t = backwardRibbonField T T' F C e χ ρ b V ((Rb k).loop l t)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s l₀ t = b ((Rb k).loop l₀ t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s lam t =
        (1 - s) • forwardRibbonField T T' F C e b V ((Rb k).loop lam t) +
          s • backwardRibbonField T T' F C e χ ρ b V ((Rb k).loop lam t))
    {n : κ → ℤ} (hn : ∀ k, ¬P k → n k = 0) {rib : κ → singularChains ↥Z 2}
    (hrib : ∀ k, P k → pushChain g 2 (rib k) = (Rb k).surface hl hlam)
    {Sout : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hSout : Sout ∈ chainsWithin ({x | x ∈ L.complement ∧ a < T'.offWeight D (f x)} \ ↑Q) 2)
    {Din : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hDin : Din ∈ chainsWithin (thinCollar τ (1 / 4)) 2)
    {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S = (∑ k, n k • pushChain (subtypeInclusion Z) 2 (rib k)) + Sout + Din)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hcbS : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    sphereDegree (fieldPush (pullVector f (T'.coreShift D e b V T'.stiefelField)) 2 S - cb) =
      sphereDegree (fieldPush (FieldDegree.turnedField (pullVector f (T'.coreShift D e b V fun q =>
        -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (collarRadial τ) (turnWeight τ)) 2 S - cb) := by
  subst hD
  classical
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  set p : Fin T'.numVertices → Fin T.numVertices → ℝ := fun v => simplexBarycentre (F v)
  set Y := T'.coreShift D e b V fun q => -T.mixField T' p (-1) (χ q) q
  set X₁ := forwardRibbonField T T' F C e b V
  set X₂ := backwardRibbonField T T' F C e χ ρ b V
  obtain ⟨hcm, -, h1m, -⟩ := T.mixField_spec T' p hR.linear.exists_linear (-1)
  -- the second field
  have hw : ∀ x ∈ L.complement, x ∉ thinCollar τ (3 / 4) → turnWeight τ x = 1 := fun x hx hx' =>
    (hτ.eventually_turnWeight_eq_one hx hx').self_of_nhds
  have hX₂ : EqOn (pullVector f X₂)
      (FieldDegree.turnedField (pullVector f Y) (collarRadial τ) (turnWeight τ)) L.complement :=
      fun x hx => by
    refine (pullVector_backwardRibbonField f e χ ρ b V x).trans ?_
    simp only [FieldDegree.turnedField, hρ x hx, sub_sub_cancel]
    by_cases hx' : x ∈ thinCollar τ (3 / 4)
    · rw [hrad hx']
    · simp [hw x hx hx', Y, D, p]
  -- the two fields at high weight and in the thin collar
  have hhigh : ∀ x ∈ L.complement, a ≤ T'.offWeight D (f x) →
      X₁ (f x) = T'.stiefelField (f x) ∧ X₂ (f x) = X₁ (f x) := fun x hx hxa => by
    have h4 := ha.trans hxa
    have h1 : X₁ (f x) = T'.stiefelField (f x) := coreShift_of_ge he h4
    have hχ : χ (f x) = 1 := hR.cutOff_eq_one _
      (hR.linear.exists_notMem_le_add (hoff x hx) (haθ.trans hxa))
    have hρ0 : ρ (f x) = 0 := by
      rw [hρ x hx, hw x hx fun h' => by linarith [hcollar x h'], sub_self]
    refine ⟨h1, ?_⟩
    rw [h1]
    simp only [X₂, backwardRibbonField, hρ0, mul_zero,
      Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [coreShift_of_ge he h4, neg_neg, hχ, h1m]
  have hthin : ∀ x ∈ thinCollar τ (1 / 4), X₁ (f x) = b (f x) ∧ X₂ (f x) = b (f x) :=
    fun x hx => by
      have hxe := hcollar x (thinCollar_mono (by norm_num) hx)
      have h1 : X₁ (f x) = b (f x) := coreShift_of_le he hxe
      refine ⟨h1, ?_⟩
      have hρ1 : ρ (f x) = 1 := by
        rw [hρ x (hτ.thinCollar_subset_complement hx), hτ.turnWeight_eq_zero hx, sub_zero]
      simp only [X₂, backwardRibbonField, hρ1, mul_one, Real.cos_pi, Real.sin_pi, neg_smul,
        one_smul, zero_smul, neg_neg, add_zero]
      exact coreShift_of_le he hxe
  -- continuity
  have hread : ∀ X : ∀ q : M, TangentSpace (𝓡 3) q,
      ContinuousOn (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) (f '' L.complement) →
        ContinuousOn (pullVector f X) L.complement := fun X hX =>
      continuousOn_pullVector_of_image hf hX
  have hpos : f '' L.complement ⊆ {q | 0 < T'.offWeight D q} := image_subset_iff.2 hoff
  have hshift : ∀ X : ∀ q : M, TangentSpace (𝓡 3) q,
      Continuous (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) →
        ContinuousOn (pullVector f (T'.coreShift D e b V X)) L.complement := fun X hX => by
    refine hread _ (continuousOn_iff_continuous_domRestrict.2 ?_)
    exact continuous_coreShift_family continuous_subtype_val (X := fun _ => X)
      ((hb.mono hpos).domRestrict) ((hV.mono hpos).domRestrict)
      (hX.comp continuous_subtype_val)
  have hx₁ : ContinuousOn (pullVector f X₁) L.complement := hshift _ T'.continuous_stiefelField
  have hY : ContinuousOn (pullVector f Y) L.complement :=
    hshift _ ((NonsingularVectorField.continuous_smul_family (c := fun _ => (-1 : ℝ))
      (hcm.comp (χ.continuous.prodMk continuous_id)) continuous_const).congr fun q => by simp)
  have hx₂ : ContinuousOn (pullVector f X₂) L.complement :=
    (((Real.continuous_cos.comp (continuous_const.mul hτ.continuous_turnWeight)).continuousOn.smul
      hY).add ((Real.continuous_sin.comp
        (continuous_const.mul hτ.continuous_turnWeight)).continuousOn.smul
          hτ.continuous_collarRadial.continuousOn)).congr hX₂
  -- the lifts of the strips
  have hLo : IsOpen L.complement := L.isCompact_image.isClosed.isOpen_compl
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_image_of_isLocalDiffeomorphAt (fun x hx => hf x (hZL hx)) hZ
    (hinj.mono hZL)
  have hgemb : Topology.IsEmbedding g := by
    rw [show (g : ↥Z → M) = Subtype.val ∘ ψ from funext fun x => (hgf x).trans (hψ x).symm]
    exact Topology.IsEmbedding.subtypeVal.comp ψ.isEmbedding
  have hmem : ∀ (k : {k // P k}) (z : I × ℝ), (Rb k).strip hl hlam z ∈ f '' Z := fun k z => by
    obtain ⟨x, hx⟩ := hrange k k.2
      (mem_image2_of_mem (f := (Rb k).loop) (stripDistance_mem_uIcc l₀ lam z.2) z.1.2)
    exact ⟨x, x.2, (hgf x).symm.trans hx⟩
  let lift : {k // P k} → C(I × ℝ, ↥Z) := fun k => (ψ.symm : C(↥(f '' Z), ↥Z)).comp
    ⟨fun z => ⟨(Rb k).strip hl hlam z, hmem k z⟩, ((Rb k).strip hl hlam).continuous.subtype_mk _⟩
  have hlift : ∀ k z, f (lift k z) = (Rb k).strip hl hlam z := fun k z =>
    (hψ _).symm.trans (congrArg Subtype.val (ψ.apply_symm_apply _))
  have hribeq : ∀ k : {k // P k}, pushChain (subtypeInclusion Z) 2 (rib k) =
      pushChain ((subtypeInclusion Z).comp (lift k)) 2
        (prismChain I 1 1 (pathSimplex (ContinuousMap.id I)).toChain) := fun k => by
    rw [pushChain_comp]
    refine congrArg _ (pushChain_injective_of_isEmbedding hgemb 2 ?_)
    rw [hrib k k.2, ← pushChain_comp, RibbonCycle.surface]
    exact congrArg (fun G => pushChain G 2 _)
      (ContinuousMap.ext fun z => ((hgf _).trans (hlift k z)).symm)
  -- where the segment of the two fields has no zero
  set O : Set (EuclideanSpace ℝ (Fin 3)) := thinCollar τ (1 / 4) ∪
    {x | x ∈ L.complement ∧ x ∉ Q ∧ a ≤ T'.offWeight D (f x)}
  have hOL : O ⊆ L.complement :=
    union_subset hτ.thinCollar_subset_complement fun x hx => hx.1
  have hends : ∀ (k : {k // P k}) (z : I × ℝ), z.2 = 0 ∨ z.2 = 1 →
      (lift k z : (EuclideanSpace ℝ (Fin 3))) ∈ O := fun k z hz => by
    have hzL : (lift k z : (EuclideanSpace ℝ (Fin 3))) ∈ L.complement := hZL (lift k z).2
    have hwt : T'.offWeight D (f (lift k z)) = stripDistance l₀ lam z.2 := by
      rw [hlift, RibbonCycle.strip_apply]
      exact (Rb k).offWeight_loop (uIcc_subset_Icc hl hlam (stripDistance_mem_uIcc _ _ _)) _
    rcases hz with hz | hz
    · exact Or.inl (hlow _ hzL (by rw [hwt, hz, stripDistance_zero]))
    · refine Or.inr ⟨hzL, fun hzQ => hQloop k k.2 (lift k z) hzQ z.1 z.1.2 ?_, ?_⟩
      · rw [hgf, hlift, RibbonCycle.strip_apply, hz, stripDistance_one]
      · rwa [hwt, hz, stripDistance_one]
  have hSout' : Sout + Din ∈ chainsWithin O 2 := by
    refine add_mem (chainsWithin_mono ?_ hSout) (chainsWithin_mono subset_union_left hDin)
    exact fun x ⟨⟨hxL, hx⟩, hxQ⟩ => Or.inr ⟨hxL, hxQ, le_of_lt hx⟩
  -- equal degrees
  have hSK' : fieldPush (collarField τ) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) =
      fieldPush (pullVector f X₁) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) :=
    fieldPush_congr (fun x hx => by
      rw [← hcol (thinCollar_mono (by norm_num) hx), pullVector, pullVector, (hthin x hx).1]) hSK
  have hsum : (∑ k, n k • pushChain (subtypeInclusion Z) 2 (rib k)) =
      ∑ k : {k // P k}, n k • pushChain ((subtypeInclusion Z).comp (lift k)) 2
        (prismChain I 1 1 (pathSimplex (ContinuousMap.id I)).toChain) := by
    rw [← Fintype.sum_subtype_add_sum_subtype P, Finset.sum_eq_zero (s := Finset.univ)
      (f := fun k : {k // ¬P k} => _) fun k _ => by rw [hn k k.2, zero_smul], add_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [hribeq]
  have key := sphereDegree_eq_of_strips (X₁ := X₁) (X₂ := X₂) hf hLo hinj (E := L.complement)
    hx₁ hx₂ hOL hOL (O := O) (K := thinCollar τ (1 / 4)) ?_ subset_union_left
    (fun x hx => (hthin x hx).1.trans (hthin x hx).2.symm) Finset.univ
    (fun k : {k // P k} => n k) (fun k => Rb k) (a := fun _ => l₀) (c := fun _ => lam)
    (fun _ => hl) (fun _ => hlam) (fun _ => hle)
    (ρ := fun k => (subtypeInclusion Z).comp (lift k))
    (fun k z => ⟨hZL (lift k z).2, hZL (lift k z).2⟩) hlift hends
    (fun k => ?_) hSout' (by rw [hS, hsum, add_assoc]) hSK hcb (hcbS.trans hSK')
  · have hSL : S ∈ chainsWithin L.complement 2 := by
      rw [hS, add_assoc]
      exact add_mem (sum_mem fun k _ => zsmul_mem (chainsWithin_mono hZL
        (pushChain_mem (subtypeInclusion Z) (fun z => z.2) _)) _) (chainsWithin_mono hOL hSout')
    rw [fieldPush_congr hX₂ hSL] at key
    exact key
  · intro x hx s hs
    have hb0 : ∀ x ∈ thinCollar τ (1 / 4), b (f x) ≠ 0 := fun x hx => by
      have hxe := hcollar x (thinCollar_mono (by norm_num) hx)
      simpa using (hbV _ (hoff x (hτ.thinCollar_subset_complement hx)) (by linarith) 0
        ⟨le_rfl, zero_le_one⟩).1
    rcases hx with hx | ⟨hxL, hxQ, hxa⟩
    · rw [(hthin x hx).1, (hthin x hx).2, ← add_smul, sub_add_cancel, one_smul]
      exact hb0 x hx
    · rw [(hhigh x hxL hxa).2, ← add_smul, sub_add_cancel, one_smul]
      intro h0
      refine hQ x hxL hxQ ?_
      simp only [pullVector]
      exact (congrArg _ h0).trans (map_zero _)
  · obtain ⟨H, hH, hper, hne, h01, hin, hout⟩ := hstrip k k.2
    refine ⟨H, hH, hper, hne, h01, fun s hs t => (hin s hs t).trans ?_, hout⟩
    exact (hin 0 ⟨le_rfl, zero_le_one⟩ t).symm.trans (h01 l₀ ⟨le_rfl, hle⟩ t).1

end SmoothTriangulation

end Canon

end
