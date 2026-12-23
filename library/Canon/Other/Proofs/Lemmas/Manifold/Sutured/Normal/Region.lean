import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Parts
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCollar

/-!
# Regions of the edge of a piece

A component of a part of the edge is a surface with its sutures as boundary, and keeps its Euler
characteristic when collars of the sutures are taken away. A region that rim circles bound from
both signs, and that holds no suture that is not filled, caps to no disc.

## Main results

* `Canon.Sutured.Piece.exists_genus_part`
* `Canon.Sutured.Piece.eulerCharacteristic_raised`
* `Canon.Sutured.Piece.IsSheet.eulerCharacteristic_leaf_le`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

section Components

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}

/-- A component of a locally connected set is a neighbourhood in it of each of its points. -/
theorem connectedComponentIn_mem_nhdsWithin [LocallyConnectedSpace A]
    (hy : y ∈ connectedComponentIn A x) : connectedComponentIn A x ∈ 𝓝[A] y := by
  have hyA := connectedComponentIn_subset _ _ hy
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq_image hyA,
    ← map_nhds_subtype_val ⟨y, hyA⟩]
  exact image_mem_map (isOpen_connectedComponent.mem_nhds mem_connectedComponent)

/-- The components of two disjoint closed sets together are those of each. -/
theorem image_connectedComponentIn_union (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    connectedComponentIn (A ∪ B) '' (A ∪ B) =
      connectedComponentIn A '' A ∪ connectedComponentIn B '' B := by
  have key : ∀ {S T : Set X}, IsClosed S → IsClosed T → Disjoint S T → ∀ z ∈ S,
      connectedComponentIn (S ∪ T) z = connectedComponentIn S z := fun {S T} hS hT hST z hz => by
    refine ((connectedComponentIn_mono z subset_union_left).antisymm' ?_)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hz)) ?_
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      S T hS hT (connectedComponentIn_subset _ _)
      (by rw [hST.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn (Or.inl hz))) (disjoint_left.1 hST hz)
  rw [image_union]
  refine congrArg₂ _ (image_congr fun z hz => key hA hB hd z hz) (image_congr fun z hz => ?_)
  rw [union_comm A B]
  exact key hB hA hd.symm z hz

/-- An open part of a space with arcs has arcs. -/
theorem HasArcs.of_isOpen (h : HasArcs X) {S : Set X} (hS : IsOpen S) : HasArcs S := fun x => by
  obtain ⟨g, hg, t, ht⟩ := h x.1
  obtain ⟨ε, hε, hb⟩ :=
    Metric.isOpen_iff.1 (hS.preimage hg.continuous) t (show g t ∈ S from ht.symm ▸ x.2)
  let φ := OpenPartialHomeomorph.univBall t ε
  have hφ : IsOpenEmbedding φ := φ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source t ε)
  have hmem : ∀ s, g (φ s) ∈ S := fun s => hb <| by
    have := φ.map_source (x := s) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hε] at this
  refine ⟨fun s => ⟨g (φ s), hmem s⟩,
    IsOpenEmbedding.of_comp _ hS.isOpenEmbedding_subtypeVal (hg.comp hφ), 0, Subtype.ext ?_⟩
  show g (φ 0) = x.1
  rw [OpenPartialHomeomorph.univBall_apply_zero, ht]

end Components

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The exchanged piece has the same sutures. -/
theorem sutures_neg : P.neg.sutures = P.sutures := by
  ext x
  simp [sutures, neg]

/-- A component of `R₊` is a compact part of the edge, cut out at its sutures by the suture
function. -/
private theorem bordered_plusPart (P : Piece N) {x : N} (hx : x ∈ P.rPlus) :
    let K := connectedComponentIn P.rPlus x
    IsCompact K ∧ (∀ y ∈ K, P.height y = 0) ∧
      (∀ y ∈ K \ (P.sutures ∩ K), K ∈ 𝓝[{z | P.height z = 0}] y) ∧
      ∀ y ∈ P.sutures ∩ K, y ∈ K ∧ ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ g y = 0 ∧
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, g z)) y) ∧
        ∀ᶠ z in 𝓝[{z | P.height z = 0}] y,
          (z ∈ K ↔ 0 ≤ g z) ∧ (z ∈ P.sutures ∩ K ↔ g z = 0) := by
  intro K
  have := (P.isTopologicalManifoldWithBoundary_rPlus).1.locallyPathConnectedSpace
  have hKA : K ⊆ P.rPlus := connectedComponentIn_subset _ _
  refine ⟨P.isCompact_rPlus.of_isClosed_subset
    (isClosed_of_closure_subset ((isPreconnected_connectedComponentIn.closure
      ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (P.isCompact_rPlus.isClosed.closure_subset_iff.2 hKA))) hKA,
    fun y hy => (hKA hy).1, fun y ⟨hy, hyB⟩ => ?_, fun y ⟨hyS, hy⟩ => ?_⟩
  · obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 (connectedComponentIn_mem_nhdsWithin hy)
    have hs : 0 < P.sign y := (hKA hy).2.lt_of_ne fun e => hyB ⟨⟨(hKA hy).1, e.symm⟩, hy⟩
    exact mem_nhdsWithin.2 ⟨O ∩ {z | 0 < P.sign z},
      hO.inter (isOpen_lt continuous_const P.continuous_sign), ⟨hyO, hs⟩,
      fun z ⟨⟨hzO, hz⟩, hzE⟩ => hsub ⟨hzO, hzE, hz.out.le⟩⟩
  · refine ⟨hy, P.sign, P.contMDiff_sign, hyS.2, P.transverse y hyS.1 (by simp [hyS.2]), ?_⟩
    obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 (connectedComponentIn_mem_nhdsWithin hy)
    exact mem_nhdsWithin.2 ⟨O, hO, hyO, fun z ⟨hzO, hzE⟩ => ⟨⟨fun h => (hKA h).2,
      fun h => hsub ⟨hzO, hzE, h⟩⟩, ⟨fun h => h.1.2, fun h => ⟨⟨hzE, h⟩,
        hsub ⟨hzO, hzE, h.ge⟩⟩⟩⟩⟩

/-- A component of `R₊` is a surface with its sutures as boundary, so has an Euler
characteristic. -/
private theorem exists_hasEulerChar_plusPart (hN : IsOrientableManifold 3 N) (P : Piece N) {x : N}
    (hx : x ∈ P.rPlus) :
    ∃ g : ℕ, HasEulerChar (connectedComponentIn P.rPlus x) (2 - 2 * (g : ℤ) -
      (connectedComponentIn P.sutures '' (P.sutures ∩ connectedComponentIn P.rPlus x)).ncard) := by
  obtain ⟨hK, hKE, hint, hbd⟩ := bordered_plusPart P hx
  set K := connectedComponentIn P.rPlus x
  obtain ⟨g, hg⟩ := exists_genus_borderedLevel hN P.isCompactSide hK
    (isConnected_connectedComponentIn_iff.2 hx) hKE hint hbd
  refine ⟨g, ?_⟩
  suffices heq : connectedComponentIn P.sutures '' (P.sutures ∩ K) =
      connectedComponentIn (P.sutures ∩ K) '' (P.sutures ∩ K) by rwa [heq]
  refine image_congr fun y hy => ?_
  refine ((connectedComponentIn_mono y inter_subset_left).antisymm ?_).symm
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy.1) (subset_inter (connectedComponentIn_subset _ _) ?_)
  have hsA : P.sutures ⊆ P.rPlus := fun z hz => ⟨hz.1, hz.2.ge⟩
  rw [show K = connectedComponentIn P.rPlus y from connectedComponentIn_eq hy.2]
  exact connectedComponentIn_mono y hsA

/-- A component of `R₊` (of `R₋`) is a surface with its sutures as boundary, so has an Euler
characteristic. -/
theorem exists_hasEulerChar_part (hN : IsOrientableManifold 3 N) {A : Set N}
    (hA : A = P.rPlus ∨ A = P.rMinus) {x : N} (hx : x ∈ A) :
    ∃ g : ℕ, HasEulerChar (connectedComponentIn A x) (2 - 2 * (g : ℤ) -
      (connectedComponentIn P.sutures '' (P.sutures ∩ connectedComponentIn A x)).ncard) := by
  rcases hA with rfl | rfl
  · exact exists_hasEulerChar_plusPart hN P hx
  · have h := exists_hasEulerChar_plusPart hN P.neg (x := x) (rPlus_neg (P := P) ▸ hx)
    rwa [rPlus_neg, sutures_neg] at h

/-- A component of `R₊` (of `R₋`) is a surface with its sutures as boundary. -/
theorem exists_genus_part (hN : IsOrientableManifold 3 N) {A : Set N}
    (hA : A = P.rPlus ∨ A = P.rMinus) {x : N} (hx : x ∈ A) :
    ∃ g : ℕ, eulerCharacteristic (connectedComponentIn A x) = 2 - 2 * g -
      (connectedComponentIn P.sutures '' (P.sutures ∩ connectedComponentIn A x)).ncard :=
  let ⟨g, hg⟩ := exists_hasEulerChar_part hN hA hx
  ⟨g, hg.eulerCharacteristic_eq⟩

/-- A component of a part stays connected without some of its sutures. -/
theorem isPreconnected_part_sdiff {A : Set N} (hA : A = P.rPlus ∨ A = P.rMinus) {x : N}
    (hx : x ∈ A) {F : Set N} (hF : F ⊆ P.sutures) :
    IsPreconnected (connectedComponentIn A x \ F) := by
  obtain ⟨Q, hQA, hQs, hQx⟩ :
      ∃ Q : Piece N, Q.rPlus = A ∧ Q.sutures = P.sutures ∧ x ∈ Q.rPlus := by
    rcases hA with rfl | rfl
    exacts [⟨P, rfl, rfl, hx⟩, ⟨P.neg, rPlus_neg, sutures_neg, rPlus_neg (P := P) ▸ hx⟩]
  subst hQA
  obtain ⟨hK, hKE, hint, hbd⟩ := bordered_plusPart Q hQx
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_borderedLevel Q.isCompactSide hKE hint hbd
  set K := connectedComponentIn Q.rPlus x
  have : PreconnectedSpace K := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hsub : manifoldInterior 2 K ⊆ Subtype.val ⁻¹' (K \ F) := fun y hy =>
    ⟨y.2, fun h => hB.superset (show y ∈ Subtype.val ⁻¹' (Q.sutures ∩ K) from
      ⟨hQs.symm ▸ hF h, y.2⟩) hy⟩
  have hp := hM.isPreconnected_manifoldInterior.subset_closure hsub
    (by rw [hM.dense_manifoldInterior.closure_eq]; exact subset_univ _)
  rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 sdiff_subset] at hp
  exact hp

omit [SigmaCompactSpace N] in
/-- The band `|sign| ≤ 1` lies in an open product neighbourhood of the sutures in the edge. -/
theorem exists_openBand (P : Piece N) :
    ∃ (m : ℝ) (e : P.sutures × Ioo (-1 : ℝ) 1 → P.edge), 1 < m ∧ IsOpenEmbedding e ∧
      (∀ p, P.sign (e p).1 = m * p.2.1) ∧ (∀ y : P.edge, |P.sign y.1| < m → y ∈ range e) ∧
      ∀ a, (e (a, ⟨0, by norm_num⟩)).1 = a.1 := by
  obtain ⟨Φ, V, h0, hadd, hsm, hV, hBV, hlin⟩ := P.exists_bandFlow
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 := hsm.continuous
  obtain ⟨m, hm, hmV⟩ : ∃ m, 1 < m ∧ ∀ y ∈ P.edge, |P.sign y| ≤ m → y ∈ V := by
    rcases (P.edge \ V).eq_empty_or_nonempty with hemp | hne
    · exact ⟨2, one_lt_two, fun y hy _ => by_contra fun h => hemp.le ⟨hy, h⟩⟩
    obtain ⟨z, hz, hzle⟩ := (P.isCompact_edge.diff hV).exists_isMinOn hne
      P.continuous_sign.abs.continuousOn
    have h1 : 1 < |P.sign z| := not_le.1 fun h => hz.2 (hBV ⟨hz.1, h⟩)
    refine ⟨(1 + |P.sign z|) / 2, by linarith, fun y hy hys => by_contra fun hyV => ?_⟩
    have : |P.sign z| ≤ |P.sign y| := hzle ⟨hy, hyV⟩
    linarith
  have key : ∀ y ∈ P.edge, |P.sign y| ≤ m → ∀ t ∈ Icc (-m - P.sign y) (m - P.sign y),
      P.height (Φ t y) = 0 ∧ P.sign (Φ t y) = P.sign y + t := fun y hy hys t ht => by
    obtain ⟨hs₁, hs₂⟩ := abs_le.1 hys
    obtain ⟨h1, h2⟩ := hlin y _ _ ⟨by linarith, by linarith⟩ (fun s hs he => hmV _
      (he.1.trans hy) (abs_le.2 ⟨by linarith [hs.1, he.2], by linarith [hs.2, he.2]⟩)) t ht
    exact ⟨h1.trans hy, h2⟩
  have hsut : ∀ (a : P.sutures) (s : Ioo (-1 : ℝ) 1),
      P.height (Φ (m * s.1) a) = 0 ∧ P.sign (Φ (m * s.1) a) = m * s.1 := fun a s => by
    have ha : P.sign a.1 = 0 := a.2.2
    obtain ⟨h1, h2⟩ := key a.1 a.2.1 (by rw [ha, abs_zero]; linarith) (m * s.1)
      (by rw [ha]; constructor <;> nlinarith [s.2.1, s.2.2])
    exact ⟨h1, by rw [h2, ha, zero_add]⟩
  have hback : ∀ y : {y : P.edge // |P.sign y.1| < m}, Φ (-P.sign y.1.1) y.1.1 ∈ P.sutures :=
    fun y => by
      obtain ⟨h1, h2⟩ := key _ y.1.2 y.2.le (-P.sign y.1.1) ⟨by linarith, by linarith⟩
      exact ⟨h1, by rw [h2, add_neg_cancel]⟩
  have hm0 : 0 < m := by linarith
  let E : P.sutures × Ioo (-1 : ℝ) 1 ≃ₜ {y : P.edge // |P.sign y.1| < m} :=
    { toFun := fun p => ⟨⟨Φ (m * p.2.1) p.1, (hsut p.1 p.2).1⟩, by
        show |P.sign (Φ (m * p.2.1) p.1)| < m
        rw [(hsut p.1 p.2).2, abs_lt]
        constructor <;> nlinarith [p.2.2.1, p.2.2.2]⟩
      invFun := fun y => (⟨Φ (-P.sign y.1.1) y.1.1, hback y⟩,
        ⟨P.sign y.1.1 / m, by rw [lt_div_iff₀ hm0]; linarith [(abs_lt.1 y.2).1],
          by rw [div_lt_one hm0]; exact (abs_lt.1 y.2).2⟩)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show Φ (-P.sign (Φ (m * p.2.1) p.1)) (Φ (m * p.2.1) p.1) = p.1
          rw [(hsut p.1 p.2).2, ← hadd, neg_add_cancel, h0]
        · show P.sign (Φ (m * p.2.1) p.1) / m = p.2.1
          rw [(hsut p.1 p.2).2, mul_div_cancel_left₀ _ hm0.ne']
      right_inv := fun y => Subtype.ext (Subtype.ext (by
        show Φ (m * (P.sign y.1.1 / m)) (Φ (-P.sign y.1.1) y.1.1) = y.1.1
        rw [mul_div_cancel₀ _ hm0.ne', ← hadd, add_neg_cancel, h0]))
      continuous_toFun := by
        have hc : Continuous fun p : P.sutures × Ioo (-1 : ℝ) 1 => Φ (m * p.2.1) p.1 :=
          hΦ.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp continuous_fst))
        exact (hc.subtype_mk _).subtype_mk _
      continuous_invFun := by
        have hy : Continuous fun y : {y : P.edge // |P.sign y.1| < m} => y.1.1 :=
          continuous_subtype_val.comp continuous_subtype_val
        have hs := P.continuous_sign.comp hy
        have hc : Continuous fun y : {y : P.edge // |P.sign y.1| < m} =>
            Φ (-P.sign y.1.1) y.1.1 := hΦ.comp (hs.neg.prodMk hy)
        exact (hc.subtype_mk _).prodMk ((hs.div_const m).subtype_mk _) }
  have ho : IsOpen {y : P.edge | |P.sign y.1| < m} :=
    isOpen_lt (P.continuous_sign.comp continuous_subtype_val).abs continuous_const
  refine ⟨m, fun p => (E p).1, hm, ho.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding,
    fun p => (hsut p.1 p.2).2, fun y hy => ⟨E.symm ⟨y, hy⟩, by
      show (E (E.symm _)).1 = y
      rw [E.apply_symm_apply]⟩, fun a => ?_⟩
  show Φ (m * 0) a.1 = a.1
  rw [mul_zero, h0]

/-- The case of `R₊`. -/
private theorem hasEulerChar_raised_plus (hN : IsOrientableManifold 3 N) (P : Piece N)
    {x : N} (hx : x ∈ P.rPlus) {τ : N → ℝ}
    (hI : ∀ y, τ y ∈ Icc (0 : ℝ) 1)
    (hloc : ∀ y ∈ P.edge, |P.sign y| ≤ 1 → ∀ᶠ z in 𝓝[P.edge] y, τ z = τ y) :
    HasEulerChar {y | y ∈ connectedComponentIn P.rPlus x ∧ τ y ≤ |P.sign y|}
      (eulerCharacteristic (connectedComponentIn P.rPlus x)) := by
  obtain ⟨g, hg⟩ := exists_hasEulerChar_part hN (P := P) (Or.inl rfl) hx
  set K := connectedComponentIn P.rPlus x
  have hKA : K ⊆ P.rPlus := connectedComponentIn_subset _ _
  obtain ⟨m, e, hm, he, hes, her, -⟩ := P.exists_openBand
  have hm0 : 0 < m := by linarith
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  let a : Ioo (-1 : ℝ) 1 := ⟨1 / m, by linarith [one_div_pos.2 hm0], by
    rw [div_lt_one hm0]; exact hm⟩
  let b : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  -- lines stay in the component and keep `τ`
  have hline : ∀ (l : P.sutures) (s s' : Ioo (-1 : ℝ) 1), 0 ≤ s.1 → s.1 ≤ s'.1 →
      (e (l, s)).1 ∈ K → (e (l, s')).1 ∈ K ∧ (s' ≤ a → τ (e (l, s')).1 = τ (e (l, s)).1) := by
    intro l s s' hs hss hK
    let c : Icc s.1 s'.1 → P.edge := fun t =>
      e (l, ⟨t.1, s.2.1.trans_le t.2.1, lt_of_le_of_lt t.2.2 s'.2.2⟩)
    have hc : Continuous c :=
      he.continuous.comp (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
    have hcv : Continuous fun t => (c t).1 := continuous_subtype_val.comp hc
    have : PreconnectedSpace (Icc s.1 s'.1) := Subtype.preconnectedSpace isPreconnected_Icc
    refine ⟨?_, fun hsa => ?_⟩
    · rw [show K = connectedComponentIn P.rPlus (e (l, s)).1 from connectedComponentIn_eq hK]
      refine (isPreconnected_range hcv).subset_connectedComponentIn
        ⟨⟨s.1, le_rfl, hss⟩, rfl⟩ ?_ ⟨⟨s'.1, hss, le_rfl⟩, rfl⟩
      rintro _ ⟨t, rfl⟩
      refine ⟨(c t).2, ?_⟩
      rw [hes]
      exact mul_nonneg hm0.le (hs.trans t.2.1)
    · have hlc : IsLocallyConstant fun t => τ (c t).1 :=
        (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
          have ht : |P.sign (c t).1| ≤ 1 := by
            rw [hes, abs_of_nonneg (mul_nonneg hm0.le (hs.trans t.2.1))]
            have h1 : t.1 ≤ 1 / m := t.2.2.trans hsa
            rw [le_div_iff₀ hm0] at h1
            linarith
          exact (tendsto_nhdsWithin_iff.2 ⟨hcv.tendsto t,
            Eventually.of_forall fun u => (c u).2⟩).eventually (hloc _ (c t).2 ht)
      exact hlc.apply_eq_of_preconnectedSpace ⟨s'.1, hss, le_rfl⟩ ⟨s.1, le_rfl, hss⟩
  -- both sets shrink onto the part with suture function at least one
  have key : ∀ σ : N → ℝ, (∀ y, σ y ∈ Icc (0 : ℝ) 1) →
      (∀ l s s', (0 : ℝ) ≤ s.1 → s ≤ s' → s' ≤ a → (e (l, s)).1 ∈ K →
        σ (e (l, s')).1 = σ (e (l, s)).1) → ∀ {χ : ℤ},
      HasEulerChar {y | y ∈ K ∧ σ y ≤ |P.sign y|} χ ↔
        HasEulerChar {y | y ∈ K ∧ 1 ≤ |P.sign y|} χ := by
    intro σ hσI hσ χ
    set Y : Set P.edge := {y | y.1 ∈ K ∧ σ y.1 ≤ |P.sign y.1|}
    have hpush := hasEulerChar_push_iff he (X := Y) a b (χ := χ)
      (fun p hp _ => show (0 : ℝ) ≤ p.2.1 by
        have h := (hKA hp.1).2
        rw [hes] at h
        exact nonneg_of_mul_nonneg_right h hm0)
      (fun l s s' hY hb hss hsa => by
        refine ⟨(hline l s s' hb hss hY.1).1, ?_⟩
        rw [hσ l s s' hb hss hsa hY.1]
        refine hY.2.trans ?_
        rw [hes, hes, abs_of_nonneg (mul_nonneg hm0.le hb),
          abs_of_nonneg (mul_nonneg hm0.le (le_trans hb hss))]
        exact mul_le_mul_of_nonneg_left hss hm0.le)
    let img : ∀ {Z : Set P.edge} {W : Set N}, Subtype.val '' Z = W → Z ≃ₜ W := fun h =>
      (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)
    have i1 : Subtype.val '' Y = {y | y ∈ K ∧ σ y ≤ |P.sign y|} :=
      Set.ext fun y => ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
        fun hy => ⟨⟨y, (hKA hy.1).1⟩, hy, rfl⟩⟩
    have i2 : Subtype.val '' (Y \ e '' {p | p.2 < a}) = {y | y ∈ K ∧ 1 ≤ |P.sign y|} := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
        refine ⟨hz.1, not_lt.1 fun hlt => hza ?_⟩
        obtain ⟨p, rfl⟩ := her z (hlt.trans hm)
        refine ⟨p, show p.2.1 < 1 / m from ?_, rfl⟩
        rw [hes] at hlt
        rw [lt_div_iff₀ hm0]
        linarith [(abs_lt.1 hlt).2]
      · intro hy
        refine ⟨⟨y, (hKA hy.1).1⟩, ⟨⟨hy.1, (hσI y).2.trans hy.2⟩, ?_⟩, rfl⟩
        rintro ⟨p, hp : p.2.1 < 1 / m, hpy⟩
        have h1 := hy.2
        have h2 := (hKA hy.1).2
        rw [show y = (e p).1 from (congrArg Subtype.val hpy).symm, hes] at h1 h2
        rw [abs_of_nonneg h2] at h1
        rw [lt_div_iff₀ hm0] at hp
        linarith
    exact ⟨fun h => (hpush.2 (h.of_homeomorph (img i1).symm)).of_homeomorph (img i2),
      fun h => (hpush.1 (h.of_homeomorph (img i2).symm)).of_homeomorph (img i1)⟩
  have h1 := (key 0 (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ _ _ _ _ => rfl)).1
    (hg.of_homeomorph (Homeomorph.setCongr (Set.ext fun y =>
      ⟨fun hy => ⟨hy, abs_nonneg _⟩, fun hy => hy.1⟩)))
  have h2 := (key τ hI fun l s s' hs hss hsa hK => (hline l s s' hs hss hK).2 hsa).2 h1
  rwa [hg.eulerCharacteristic_eq]

/-- Collars of the sutures taken away from a part do not change its Euler characteristic. -/
theorem hasEulerChar_raised (hN : IsOrientableManifold 3 N) {A : Set N}
    (hA : A = P.rPlus ∨ A = P.rMinus) {x : N} (hx : x ∈ A) {τ : N → ℝ}
    (hI : ∀ y, τ y ∈ Icc (0 : ℝ) 1)
    (hloc : ∀ y ∈ P.edge, |P.sign y| ≤ 1 → ∀ᶠ z in 𝓝[P.edge] y, τ z = τ y) :
    HasEulerChar {y | y ∈ connectedComponentIn A x ∧ τ y ≤ |P.sign y|}
      (eulerCharacteristic (connectedComponentIn A x)) := by
  rcases hA with rfl | rfl
  · exact hasEulerChar_raised_plus hN P hx hI hloc
  · have h := hasEulerChar_raised_plus hN P.neg (x := x) (rPlus_neg (P := P) ▸ hx) hI
      (fun y hy hs => hloc y hy (by simpa [neg] using hs))
    rw [rPlus_neg] at h
    rw [show {y | y ∈ connectedComponentIn P.rMinus x ∧ τ y ≤ |P.sign y|} =
      {y | y ∈ connectedComponentIn P.rMinus x ∧ τ y ≤ |P.neg.sign y|} from
        Set.ext fun y => by simp [neg]]
    exact h

/-- Collars of the sutures taken away from a part do not change its Euler characteristic. -/
theorem eulerCharacteristic_raised (hN : IsOrientableManifold 3 N) {A : Set N}
    (hA : A = P.rPlus ∨ A = P.rMinus) {x : N} (hx : x ∈ A) {τ : N → ℝ}
    (hI : ∀ y, τ y ∈ Icc (0 : ℝ) 1)
    (hloc : ∀ y ∈ P.edge, |P.sign y| ≤ 1 → ∀ᶠ z in 𝓝[P.edge] y, τ z = τ y) :
    eulerCharacteristic {y | y ∈ connectedComponentIn A x ∧ τ y ≤ |P.sign y|} =
      eulerCharacteristic (connectedComponentIn A x) :=
  (hasEulerChar_raised hN hA hx hI hloc).eulerCharacteristic_eq

/-- A closed set of the rim whose rest is closed is clopen in the rim. -/
private theorem isClopen_preimage_val {X : Type*} [TopologicalSpace X] {R C : Set X}
    (hC : IsClosed C) (hCo : IsClosed (R \ C)) : IsClopen (Subtype.val ⁻¹' C : Set R) :=
  ⟨hC.preimage continuous_subtype_val, by
    rw [← isClosed_compl_iff]
    convert hCo.preimage (continuous_subtype_val (p := (· ∈ R))) using 1
    ext l
    exact ⟨fun h => ⟨l.2, h⟩, fun h => h.2⟩⟩

section Leaf

variable {P : Piece N} {φ : N → ℂ} {C : Set N} {x : N}

/-- A leaf of `R₊` off the circles `C` is open in `R₊`, and its closure adds points of `C`. -/
private theorem leaf_facts (P : Piece N) (hC : IsClosed C) (hx : x ∈ P.rPlus \ C) :
    let L := connectedComponentIn (P.rPlus \ C) x
    closure L ⊆ P.rPlus ∧ (∀ z ∈ closure L, z ∉ C → z ∈ L) ∧
      ∀ z ∈ L, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ P.rPlus ⊆ L := by
  intro L
  set cL := closure L
  have hLA : L ⊆ P.rPlus \ C := connectedComponentIn_subset _ _
  have hcA : cL ⊆ P.rPlus :=
    P.isCompact_rPlus.isClosed.closure_subset_iff.2 (hLA.trans sdiff_subset)
  have hLout : ∀ z ∈ cL, z ∉ C → z ∈ L := fun z hz hzC =>
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert z L)
      (insert_subset hz subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem z (mem_connectedComponentIn hx))
        (insert_subset (show z ∈ P.rPlus \ C from ⟨hcA hz, hzC⟩) hLA) (mem_insert z L)
  -- the component is open in the part
  have := (P.isTopologicalManifoldWithBoundary_rPlus).1.locallyPathConnectedSpace
  have : LocallyConnectedSpace ↥(P.rPlus \ C) := by
    have hi : IsOpenEmbedding (Set.inclusion (sdiff_subset : P.rPlus \ C ⊆ P.rPlus)) :=
      ⟨IsEmbedding.inclusion _, by
        rw [range_inclusion]
        convert hC.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ P.rPlus))) using 1
        ext z
        exact ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩⟩
    exact hi.locallyConnectedSpace
  have hLn : ∀ z ∈ L, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ P.rPlus ⊆ L := fun z hz => by
    obtain ⟨O, hO, hzO, hsub⟩ := mem_nhdsWithin.1 (connectedComponentIn_mem_nhdsWithin hz)
    exact ⟨O ∩ Cᶜ, hO.inter hC.isOpen_compl, ⟨hzO, (hLA hz).2⟩,
      fun u hu => hsub ⟨hu.1.1, hu.2, hu.1.2⟩⟩
  exact ⟨hcA, hLout, hLn⟩

/-- The window over the circles in `C` of a collar: a leaf holds each half line that it touches,
its closure the circle point exactly when it touches the line, and there the suture function is
positive. -/
private theorem exists_leafWindow (hφ : P.IsSheet φ) (hCr : C ⊆ P.rim φ) (hC : IsClosed C)
    (hCo : IsClosed (P.rim φ \ C)) (hx : x ∈ P.rPlus \ C)
    (hd : Disjoint (closure (connectedComponentIn (P.rPlus \ C) x)) (P.sutures \ P.filled)) :
    let L := connectedComponentIn (P.rPlus \ C) x
    ∃ (e : ↥(Subtype.val ⁻¹' C : Set (P.rim φ)) × Ioo (-1 : ℝ) 1 → P.edge) (w r : ℝ),
      0 < w ∧ r ∈ Ioo (0 : ℝ) 1 ∧ IsOpenEmbedding e ∧
      (∀ l, (e (l, ⟨0, by norm_num⟩)).1 = l.1.1) ∧
      (∀ l s, (φ (e (l, s)).1).im = w * s.1) ∧
      (∀ l s, |s.1| = r → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y).im)) (e (l, s)).1)) ∧
      (∀ (l : ↥(Subtype.val ⁻¹' C : Set (P.rim φ))) (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 →
        (e (l, s)).1 ∈ closure L →
        (e (l, s')).1 ∈ L) ∧
      (∀ l, (e (l, ⟨0, by norm_num⟩)).1 ∈ closure L ↔ ∃ s, s.1 ≠ 0 ∧ (e (l, s)).1 ∈ closure L) ∧
      (∀ s : Ioo (-1 : ℝ) 1, s.1 ≠ 0 → IsClopen {l | (e (l, s)).1 ∈ closure L}) ∧
      ∀ l s, (e (l, s)).1 ∈ closure L → 0 < P.sign (e (l, s)).1 := by
  intro L
  obtain ⟨W⟩ := hφ.nonempty_cutCollar
  obtain ⟨δ, hδ0, -, hδ⟩ := hφ.exists_pos_independent
  have hw := W.width_pos
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  have hLA : L ⊆ P.rPlus \ C := connectedComponentIn_subset _ _
  obtain ⟨hcA, hLout, hLn⟩ := leaf_facts P hC hx
  set cL := closure L
  have hfil : ∀ z ∈ cL, P.sign z = 0 → z ∈ P.filled := fun z hz hs =>
    by_contra fun hf => disjoint_left.1 hd hz ⟨⟨(hcA hz).1, hs⟩, hf⟩
  set C' : Set (P.rim φ) := Subtype.val ⁻¹' C
  have hC' : IsClopen C' := isClopen_preimage_val hC hCo
  have : CompactSpace C' := isCompact_iff_compactSpace.1 hC'.isClosed.isCompact
  have harcs : HasArcs C' := hφ.hasArcs_rim.of_isOpen hC'.isOpen
  set e : C' × Ioo (-1 : ℝ) 1 → P.edge := fun p => W.window (p.1.1, p.2)
  have he : IsOpenEmbedding e := W.isOpenEmbedding_window.comp
    (hC'.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  set zero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have he0 : ∀ l : C', (e (l, zero)).1 = l.1.1 := fun l => W.window_zero l.1
  have hline : ∀ l : C', Continuous fun s => (e (l, s)).1 := fun l =>
    continuous_subtype_val.comp (he.continuous.comp (continuous_const.prodMk continuous_id))
  have hnotC : ∀ l s, s.1 ≠ 0 → (e (l, s)).1 ∉ C := fun l s hs h => by
    have h1 := W.im_window l.1 s
    rw [show φ (W.window (l.1, s)).1 = 1 from (hCr h).2, Complex.one_im] at h1
    exact mul_ne_zero hw.ne' hs h1.symm
  have hrPlus : ∀ l s, (e (l, s)).1 ∈ P.rPlus ↔ 0 ≤ P.sign l.1.1 := fun l s => by
    have hm : |(0 : ℝ)| < W.margin / 2 := by rw [abs_zero]; linarith [W.margin_pos]
    exact ⟨fun h => (W.le_sign_window_iff hm l.1 s).1 h.2,
      fun h => ⟨(e (l, s)).2, (W.le_sign_window_iff hm l.1 s).2 h⟩⟩
  set Y : Set P.edge := Subtype.val ⁻¹' cL
  have hYc : IsClosed Y := isClosed_closure.preimage continuous_subtype_val
  have hside : ∀ (l : C') (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 → e (l, s) ∈ Y →
      (e (l, s')).1 ∈ L := fun l s s' hss hY => by
    have hs : s.1 ≠ 0 := left_ne_zero_of_mul hss.ne'
    have hsL : (e (l, s)).1 ∈ L := hLout _ hY (hnotC l s hs)
    have hsub : (fun t => (e (l, t)).1) '' uIcc s s' ⊆ P.rPlus \ C := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(hrPlus l t).2 ((hrPlus l s).1 (hcA hY)), hnotC l t ?_⟩
      obtain ⟨h1, h2⟩ : min s.1 s'.1 ≤ t.1 ∧ t.1 ≤ max s.1 s'.1 := ht
      rcases lt_or_gt_of_ne hs with hneg | hpos
      · exact (h2.trans_lt (max_lt hneg ((neg_iff_neg_of_mul_pos hss).1 hneg))).ne
      · exact ((lt_min hpos ((pos_iff_pos_of_mul_pos hss).1 hpos)).trans_le h1).ne'
    have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    rw [show L = connectedComponentIn (P.rPlus \ C) (e (l, s)).1 from connectedComponentIn_eq hsL]
    have huIcc : IsPreconnected (uIcc s s') := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        show Subtype.val '' uIcc s s' = uIcc s.1 s'.1 from Set.ext fun t =>
          ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun ht =>
            ⟨⟨t, ordConnected_Ioo.uIcc_subset s.2 s'.2 ht⟩, ht, rfl⟩⟩]
      exact isPreconnected_uIcc
    exact (huIcc.image _ (hline l).continuousOn).subset_connectedComponentIn
      ⟨s, left_mem_uIcc, rfl⟩ hsub ⟨s', right_mem_uIcc, rfl⟩
  have hsideY : ∀ (l : C') (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 → e (l, s) ∈ Y →
      e (l, s') ∈ Y := fun l s s' h h' => subset_closure (hside l s s' h h')
  have hback : ∀ l s, s.1 ≠ 0 → e (l, s) ∈ Y → e (l, zero) ∈ Y := fun l s hs hY => by
    show (e (l, zero)).1 ∈ cL
    refine _root_.mem_closure_iff.2 fun O hO h0 => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage (hline l)) zero h0
    set q := min 1 (ε / 2)
    have hq : 0 < q := lt_min one_pos (half_pos hε)
    let t : Ioo (-1 : ℝ) 1 := ⟨q * s.1, by
      constructor <;> nlinarith [s.2.1, s.2.2, min_le_left (1 : ℝ) (ε / 2)]⟩
    refine ⟨_, hball (?_ : t ∈ ball zero ε), hside l s t ?_ hY⟩
    · rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |q * s.1 - 0| < ε
      rw [sub_zero, abs_mul, abs_of_pos hq]
      calc q * |s.1| ≤ q * 1 := mul_le_mul_of_nonneg_left (abs_lt.2 s.2).le hq.le
        _ < ε := by linarith [min_le_right (1 : ℝ) (ε / 2)]
    · show 0 < s.1 * (q * s.1)
      rw [mul_left_comm]
      exact mul_pos hq (mul_self_pos.2 hs)
  have hpos : ∀ l, e (l, zero) ∈ Y → 0 < P.sign l.1.1 := fun l hY => by
    have hY' : l.1.1 ∈ cL := he0 l ▸ hY
    refine (hcA hY').2.lt_of_ne fun h0 => ?_
    exact hφ.ne_one_of_filled _ (hfil _ hY' h0.symm) (hCr l.2).2
  have hsign : ∀ l s, e (l, s) ∈ Y → 0 < P.sign (e (l, s)).1 := fun l s hY => by
    have hl : 0 < P.sign l.1.1 := by
      by_cases hs : s.1 = 0
      · obtain rfl : s = zero := Subtype.ext hs
        exact hpos l hY
      · exact hpos l (hback l s hs hY)
    rcases lt_or_ge |P.sign l.1.1| W.margin with h | h
    · exact (W.sign_window_eq l.1 s h).symm ▸ hl
    · rw [abs_of_pos hl] at h
      linarith [W.margin_le_sign_window l.1 s h, W.margin_pos]
  have hclo : ∀ s : Ioo (-1 : ℝ) 1, s.1 ≠ 0 → IsClopen {l | e (l, s) ∈ Y} := fun s hs => by
    have hc : Continuous fun l : C' => (e (l, s)).1 :=
      continuous_subtype_val.comp (he.continuous.comp (continuous_id.prodMk continuous_const))
    refine ⟨isClosed_closure.preimage hc, isOpen_iff_mem_nhds.2 fun l hl => ?_⟩
    obtain ⟨O, hO, hlO, hsub⟩ := hLn _ (hLout _ hl (hnotC l s hs))
    refine mem_of_superset (((hO.inter (isOpen_lt continuous_const P.continuous_sign)).preimage
      hc).mem_nhds ⟨hlO, hsign l s hl⟩) fun l' hl' => ?_
    exact subset_closure (hsub ⟨hl'.1, (e (l', s)).2, hl'.2.out.le⟩)
  have hcore : ∀ l : C', e (l, zero) ∈ Y ↔ ∃ s, s.1 ≠ 0 ∧ e (l, s) ∈ Y := fun l => by
    refine ⟨fun hY => ?_, fun ⟨s, hs, hY⟩ => hback l s hs hY⟩
    set p : Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    set n : Ioo (-1 : ℝ) 1 := ⟨-(1 / 2), by norm_num⟩
    have hp : p.1 ≠ 0 := by norm_num [p]
    have hn : n.1 ≠ 0 := by norm_num [n]
    suffices hl : l ∈ {l | e (l, p) ∈ Y} ∪ {l | e (l, n) ∈ Y} from
      hl.elim (fun h => ⟨p, hp, h⟩) fun h => ⟨n, hn, h⟩
    rw [← ((hclo p hp).union (hclo n hn)).isClosed.closure_eq, _root_.mem_closure_iff]
    intro O hO hlO
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (he.isOpenMap _ (hO.prod isOpen_univ))
    have hV0 : (e (l, zero)).1 ∈ V := hVe.ge (mem_image_of_mem e ⟨hlO, mem_univ _⟩)
    obtain ⟨z, hzV, hzL⟩ := _root_.mem_closure_iff.1 hY V hV hV0
    obtain ⟨⟨l', s⟩, ⟨hl', -⟩, hls⟩ := hVe.le (show (⟨z, (hLA hzL).1.1⟩ : P.edge) ∈
      Subtype.val ⁻¹' V from hzV)
    refine ⟨l', hl', ?_⟩
    have hzY : e (l', s) ∈ Y := by rw [hls]; exact subset_closure hzL
    have hs : s.1 ≠ 0 := fun h0 => by
      obtain rfl : s = zero := Subtype.ext h0
      refine (hLA hzL).2 ?_
      rw [show z = (e (l', zero)).1 from (congrArg Subtype.val hls).symm, he0]
      exact l'.2
    rcases lt_or_gt_of_ne hs with h | h
    · exact Or.inr (hsideY l' s n (by simp only [n]; nlinarith) hzY)
    · exact Or.inl (hsideY l' s p (by simp only [p]; nlinarith) hzY)
  set r := min (1 / 2) (δ / W.width)
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hδ0 hw), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hrδ : W.width * r ≤ δ :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le)
      (mul_div_cancel₀ _ hw.ne')
  exact ⟨e, W.width, r, hw, hr, he, he0, fun l s => W.im_window l.1 s,
    fun l s hs => (hδ _ (e (l, s)).2 (by
      rw [W.im_window, abs_mul, abs_of_pos hw, hs]; exact hrδ) (W.re_window_pos l.1 s).le).1,
    hside, hcore, hclo, hsign⟩

variable {e : ↥(Subtype.val ⁻¹' C : Set (P.rim φ)) × Ioo (-1 : ℝ) 1 → P.edge} {w r : ℝ}

/-- The closure of a leaf has the Euler characteristic of its part off the open collars, a surface
with the collar ends and the sutures in it as border. -/
private theorem exists_genus_leafCore (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hCr : C ⊆ P.rim φ) (hC : IsClosed C) (hCo : IsClosed (P.rim φ \ C)) (hx : x ∈ P.rPlus \ C)
    (hd : Disjoint (closure (connectedComponentIn (P.rPlus \ C) x)) (P.sutures \ P.filled))
    (hw : 0 < w) (hr : r ∈ Ioo (0 : ℝ) 1) (he : IsOpenEmbedding e)
    (he0 : ∀ l, (e (l, ⟨0, by norm_num⟩)).1 = l.1.1)
    (hew : ∀ l s, (φ (e (l, s)).1).im = w * s.1)
    (her : ∀ l s, |s.1| = r → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (φ y).im)) (e (l, s)).1))
    (hside : ∀ (l : ↥(Subtype.val ⁻¹' C : Set (P.rim φ))) (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 →
      (e (l, s)).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x) →
        (e (l, s')).1 ∈ connectedComponentIn (P.rPlus \ C) x)
    (hclo : ∀ s : Ioo (-1 : ℝ) 1, s.1 ≠ 0 →
      IsClopen {l | (e (l, s)).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x)})
    (hsign : ∀ l s, (e (l, s)).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x) →
      0 < P.sign (e (l, s)).1)
    (hcore : ∀ l, (e (l, ⟨0, by norm_num⟩)).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x) ↔
      ∃ s, s.1 ≠ 0 ∧ (e (l, s)).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x))
    (hEp : ∃ p, (e p).1 ∈ closure (connectedComponentIn (P.rPlus \ C) x) ∧ |p.2.1| = r) :
    let cL := closure (connectedComponentIn (P.rPlus \ C) x)
    let E : ℝ → Set N := fun σ => (fun p => (e p).1) '' {p | (e p).1 ∈ cL ∧ p.2.1 = σ}
    let B := P.filled ∩ cL ∪ E r ∪ E (-r)
    ∃ g : ℕ, HasEulerChar cL (2 - 2 * (g : ℤ) - (connectedComponentIn B '' B).ncard) := by
  intro cL E B
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  set L := connectedComponentIn (P.rPlus \ C) x
  have hLA : L ⊆ P.rPlus \ C := connectedComponentIn_subset _ _
  obtain ⟨hcA, hLout, hLn⟩ := leaf_facts P hC hx
  have hfil : ∀ z ∈ cL, P.sign z = 0 → z ∈ P.filled := fun z hz hs =>
    by_contra fun hf => disjoint_left.1 hd hz ⟨⟨(hcA hz).1, hs⟩, hf⟩
  have : CompactSpace (Subtype.val ⁻¹' C : Set (P.rim φ)) :=
    isCompact_iff_compactSpace.1 (hC.preimage continuous_subtype_val).isCompact
  set zero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set Y : Set P.edge := Subtype.val ⁻¹' cL
  have hYc : IsClosed Y := isClosed_closure.preimage continuous_subtype_val
  have hsideY : ∀ (l : ↥(Subtype.val ⁻¹' C : Set (P.rim φ))) (s s' : Ioo (-1 : ℝ) 1),
    0 < s.1 * s'.1 → e (l, s) ∈ Y →
      e (l, s') ∈ Y := fun l s s' h h' => subset_closure (hside l s s' h h')
  set X : Set N := Subtype.val '' (Y \ e '' {p | |p.2.1| < r})
  set F := P.filled ∩ cL
  have hcLimg : ∀ {Z : Set P.edge}, Z ⊆ Y → Subtype.val '' Z ⊆ cL := fun hZ =>
    image_subset_iff.2 hZ
  have hXc : IsCompact X := by
    have : CompactSpace P.edge := isCompact_iff_compactSpace.1 P.isCompact_edge
    exact (hYc.sdiff (he.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs
      continuous_const))).isCompact.image continuous_subtype_val
  have hcore' : Y \ e '' {p | p.2.1 = 0} = Subtype.val ⁻¹' L := Set.ext fun y =>
    ⟨fun hy => hLout _ hy.1 fun hyC => hy.2 ⟨(⟨⟨y.1, hCr hyC⟩, hyC⟩, zero), rfl,
      Subtype.ext (he0 ⟨⟨y.1, hCr hyC⟩, hyC⟩)⟩,
    fun hy => ⟨subset_closure hy, fun ⟨⟨l, s⟩, hp, hpe⟩ => by
      obtain rfl : s = zero := Subtype.ext hp
      refine (hLA hy).2 ?_
      rw [← hpe, he0]
      exact l.2⟩⟩
  have hpre : IsPreconnected (Y \ e '' {p | p.2.1 = 0}) := by
    rw [hcore', ← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
      Subtype.image_preimage_coe]
    show IsPreconnected (P.edge ∩ L)
    rw [inter_eq_right.2 (show L ⊆ P.edge from fun z hz => (hLA hz).1.1)]
    exact isPreconnected_connectedComponentIn
  have hEX : ∀ σ, |σ| = r → E σ ⊆ X := by
    rintro σ hσ _ ⟨⟨l, s⟩, ⟨hY, hs⟩, rfl⟩
    refine ⟨_, ⟨hY, fun ⟨p, hp, hpe⟩ => ?_⟩, rfl⟩
    rw [he.injective hpe] at hp
    have h1 : |s.1| < r := hp
    rw [show s.1 = σ from hs, hσ] at h1
    exact lt_irrefl r h1
  have hXne : X.Nonempty :=
    let ⟨p, hp⟩ := hEp
    ⟨_, hEX p.2.1 hp.2 ⟨p, ⟨hp.1, rfl⟩, rfl⟩⟩
  have hXconn : IsConnected X := ⟨hXne, (isPreconnected_sdiff_band he hr hYc hsideY hpre).image _
    continuous_subtype_val.continuousOn⟩
  have hK : IsClosed ((fun p => (e p).1) '' {p | |p.2.1| ≤ r}) := by
    refine (IsCompact.image ?_ (continuous_subtype_val.comp he.continuous)).isClosed
    rw [show {p : ↥(Subtype.val ⁻¹' C : Set (P.rim φ)) × Ioo (-1 : ℝ) 1 | |p.2.1| ≤ r} =
      univ ×ˢ {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ r} from Set.ext fun p => by simp]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    rw [show Subtype.val '' {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ r} = Icc (-r) r from Set.ext fun t =>
      ⟨fun ⟨s, hs, hst⟩ => hst ▸ abs_le.1 hs, fun ht =>
        ⟨⟨t, by linarith [hr.2, ht.1], by linarith [hr.2, ht.2]⟩, abs_le.2 ht, rfl⟩⟩]
    exact isCompact_Icc
  set Kr : Set N := (fun p => (e p).1) '' {p | |p.2.1| ≤ r}
  have hEK : ∀ σ, |σ| = r → E σ ⊆ Kr := by
    rintro σ hσ _ ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(l, s), show |s.1| ≤ r by rw [show s.1 = σ from hs, hσ], rfl⟩
  have hCK : C ⊆ Kr := fun z hz => ⟨(⟨⟨z, hCr hz⟩, hz⟩, zero),
    show |(0 : ℝ)| ≤ r by simpa using hr.1.le, he0 _⟩
  have hXcL : X ⊆ cL := hcLimg sdiff_subset
  have hXoff : ∀ z ∈ L, z ∉ Kr → z ∈ X := fun z hz hzK =>
    ⟨⟨z, (hLA hz).1.1⟩, ⟨subset_closure hz, fun ⟨p, hp, hpe⟩ => hzK
      ⟨p, le_of_lt (show |p.2.1| < r from hp), congrArg Subtype.val hpe⟩⟩, rfl⟩
  have hFK : ∀ z ∈ cL, P.sign z = 0 → z ∉ Kr := by
    rintro _ hz hs ⟨⟨l, s⟩, -, rfl⟩
    exact (hsign l s hz).ne' hs
  obtain ⟨g, hg⟩ := exists_genus_borderedLevel hN P.isCompactSide hXc hXconn (B := B)
    (fun z hz => (hcA (hXcL hz)).1)
    (fun z ⟨hz, hzB⟩ => by
      have hzcL := hXcL hz
      have hzK : z ∉ Kr := by
        rintro ⟨⟨l, s⟩, hs : |s.1| ≤ r, rfl⟩
        obtain ⟨y, ⟨hyY, hyb⟩, hye⟩ := hz
        have hye' : y = e (l, s) := Subtype.ext hye
        subst hye'
        have hsr : |s.1| = r := hs.eq_of_not_lt fun hlt => hyb ⟨(l, s), hlt, rfl⟩
        rcases abs_eq hr.1.le |>.1 hsr with h | h
        · exact hzB (Or.inl (Or.inr ⟨(l, s), ⟨hyY, h⟩, rfl⟩))
        · exact hzB (Or.inr ⟨(l, s), ⟨hyY, h⟩, rfl⟩)
      have hzL : z ∈ L := hLout z hzcL fun hzC => hzK (hCK hzC)
      have hzs : 0 < P.sign z := (hcA hzcL).2.lt_of_ne fun h0 =>
        hzB (Or.inl (Or.inl ⟨hfil z hzcL h0.symm, hzcL⟩))
      obtain ⟨O, hO, hzO, hsub⟩ := hLn z hzL
      exact mem_nhdsWithin.2 ⟨O ∩ {u | 0 < P.sign u} ∩ Krᶜ,
        (hO.inter (isOpen_lt continuous_const P.continuous_sign)).inter hK.isOpen_compl,
        ⟨⟨hzO, hzs⟩, hzK⟩, fun u hu => hXoff u (hsub ⟨hu.1.1.1, hu.2, hu.1.1.2.out.le⟩) hu.1.2⟩)
    (fun z hz => by
      rcases hz with (hz | hz) | hz
      · have hs : P.sign z = 0 := (P.filled_subset hz.1).2
        have hzK := hFK z hz.2 hs
        have hzL : z ∈ L := hLout z hz.2 fun hzC => hzK (hCK hzC)
        refine ⟨hXoff z hzL hzK, P.sign, P.contMDiff_sign, hs,
          P.transverse z (hcA hz.2).1 (by simp [hs]), ?_⟩
        obtain ⟨O, hO, hzO, hsub⟩ := hLn z hzL
        refine mem_nhdsWithin.2 ⟨O ∩ Krᶜ, hO.inter hK.isOpen_compl, ⟨hzO, hzK⟩,
          fun u ⟨⟨huO, huK⟩, huE⟩ => ⟨⟨fun hu => (hcA (hXcL hu)).2,
            fun hu => hXoff u (hsub ⟨huO, huE, hu⟩) huK⟩, ⟨?_, fun hu => ?_⟩⟩⟩
        · rintro ((hu | hu) | hu)
          · exact (P.filled_subset hu.1).2
          · exact absurd (hEK r (abs_of_pos hr.1) hu) huK
          · exact absurd (hEK (-r) (by rw [abs_neg, abs_of_pos hr.1]) hu) huK
        · have := subset_closure (hsub ⟨huO, huE, hu.ge⟩)
          exact Or.inl (Or.inl ⟨hfil u this hu, this⟩)
      all_goals
        obtain ⟨σ, hσ, hzσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ z ∈ E (σ * r) :=
          by first
            | exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
            | exact ⟨-1, Or.inr rfl, by rwa [neg_one_mul]⟩
        have hσr : |σ * r| = r := by
          rcases hσ with rfl | rfl <;> simp [abs_of_pos hr.1]
        obtain ⟨⟨l, s⟩, ⟨hY, hs⟩, rfl⟩ := hzσ
        change s.1 = σ * r at hs
        have hs0 : s.1 ≠ 0 := fun h0 => by
          have h1 := hσr
          rw [← hs, h0, abs_zero] at h1
          exact hr.1.ne h1
        have him : ∀ (l : ↥(Subtype.val ⁻¹' C : Set (P.rim φ))) (u : Ioo (-1 : ℝ) 1),
            σ * (φ (e (l, u)).1).im - w * r = w * (σ * u.1 - r) := fun l u => by
          rw [hew]; ring
        refine ⟨hEX _ hσr ⟨(l, s), ⟨hY, hs⟩, rfl⟩,
          fun u => σ * (φ u).im - w * r, ?_, ?_, ?_, ?_⟩
        · exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
            hφ.contMDiff_im
        · have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
          show σ * (φ (e (l, s)).1).im - w * r = 0
          rw [him, hs, ← mul_assoc, hσσ, one_mul, sub_self, mul_zero]
        · have hd := her l s (by rw [hs, hσr])
          let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (σ • ContinuousLinearMap.snd ℝ ℝ ℝ)
          have hdf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im))
              (e (l, s)).1 :=
            ((P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im) _).mdifferentiableAt
              (by simp)
          have hA : HasFDerivAt (fun v : ℝ × ℝ => A v - (0, w * r)) A
              (P.height (e (l, s)).1, (φ (e (l, s)).1).im) := A.hasFDerivAt.sub_const _
          have hc := HasMFDerivAt.comp (e (l, s)).1 hA.hasMFDerivAt hdf.hasMFDerivAt
          rw [show (fun y => (P.height y, σ * (φ y).im - w * r)) =
            (fun v : ℝ × ℝ => A v - (0, w * r)) ∘ fun y => (P.height y, (φ y).im) from
              funext fun y => Prod.ext (by simp [A]) (by simp [A]), hc.mfderiv]
          refine Surjective.comp (g := A) (fun v => ⟨(v.1, σ * v.2), ?_⟩) hd
          rcases hσ with rfl | rfl <;> simp [A]
        · set D : Set ↥(Subtype.val ⁻¹' C : Set (P.rim φ)) := {l' | e (l', s) ∈ Y}
          have hOo : IsOpen (e '' D ×ˢ {u : Ioo (-1 : ℝ) 1 | 0 < σ * u.1}) :=
            he.isOpenMap _ ((hclo s hs0).isOpen.prod
              (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val)))
          obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hOo
          have hin : (e (l, s)).1 ∈ O := hOe.ge ⟨(l, s), ⟨hY, by
            show 0 < σ * s.1
            rw [hs]
            rcases hσ with rfl | rfl <;> nlinarith [hr.1]⟩, rfl⟩
          refine mem_nhdsWithin.2 ⟨O, hO, hin, fun z hzu => ?_⟩
          obtain ⟨hzO, hzE⟩ := hzu
          obtain ⟨⟨l', u⟩, ⟨hl', hu : 0 < σ * u.1⟩, hzu⟩ :=
            hOe.le (show (⟨z, hzE⟩ : P.edge) ∈ Subtype.val ⁻¹' O from hzO)
          obtain rfl : (e (l', u)).1 = z := congrArg Subtype.val hzu
          have hsu : 0 < s.1 * u.1 := by rw [hs]; nlinarith [hr.1]
          have huY : e (l', u) ∈ Y := hsideY l' s u hsu hl'
          have habs : |u.1| = σ * u.1 := by
            rcases hσ with rfl | rfl
            · rw [one_mul, abs_of_pos (by linarith)]
            · rw [neg_one_mul, abs_of_neg (by linarith)]
          have hX : (e (l', u)).1 ∈ X ↔ r ≤ σ * u.1 := by
            rw [← habs]
            refine ⟨fun ⟨y, hy, hye⟩ => not_lt.1 fun hlt => hy.2 ?_, fun h => ?_⟩
            · rw [Subtype.ext hye]; exact ⟨_, hlt, rfl⟩
            · refine ⟨_, ⟨huY, ?_⟩, rfl⟩
              rintro ⟨p, hp : |p.2.1| < r, hpe⟩
              rw [he.injective hpe] at hp
              exact absurd hp (not_lt.2 h)
          refine ⟨?_, ?_⟩
          · show _ ↔ 0 ≤ σ * (φ (e (l', u)).1).im - w * r
            rw [hX, him, mul_nonneg_iff_of_pos_left hw, sub_nonneg]
          · show _ ↔ σ * (φ (e (l', u)).1).im - w * r = 0
            rw [him, mul_eq_zero, or_iff_right hw.ne', sub_eq_zero, ← habs]
            constructor
            · rintro ((hu' | hu') | hu')
              · exact absurd (P.filled_subset hu'.1).2 (hsign l' u huY).ne'
              · obtain ⟨p, hp, hpe⟩ := hu'
                rw [he.injective (Subtype.ext hpe)] at hp
                rw [hp.2, abs_of_pos hr.1]
              · obtain ⟨p, hp, hpe⟩ := hu'
                rw [he.injective (Subtype.ext hpe)] at hp
                rw [hp.2, abs_neg, abs_of_pos hr.1]
            · intro h
              rcases (abs_eq hr.1.le).1 h with h | h
              · exact Or.inl (Or.inr ⟨(l', u), ⟨huY, h⟩, rfl⟩)
              · exact Or.inr ⟨(l', u), ⟨huY, h⟩, rfl⟩)
  have hC' := isClopen_preimage_val hC hCo
  have hL0 : ∀ S : Set ↥(Subtype.val ⁻¹' C : Set (P.rim φ)), IsClopen S → HasEulerChar S 0 :=
    fun S hS =>
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isClosed.isCompact
    ((hφ.hasArcs_rim.of_isOpen hC'.isOpen).of_isOpen hS.isOpen).hasEulerChar
  exact ⟨g, (hasEulerChar_of_sdiff_band he hr hsideY hcore hclo hL0
    (hg.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage _).symm)).of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage Y).trans (Homeomorph.setCongr
      (show Subtype.val '' Y = cL by
        rw [Subtype.image_preimage_coe]
        exact inter_eq_right.2 fun z hz => (hcA hz).1)))⟩

/-- The case of `R₊`. -/
private theorem eulerCharacteristic_leaf_le_plus (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hCr : C ⊆ P.rim φ) (hC : IsClosed C) (hCo : IsClosed (P.rim φ \ C))
    (hx : x ∈ P.rPlus \ C)
    (hd : Disjoint (closure (connectedComponentIn (P.rPlus \ C) x)) (P.sutures \ P.filled))
    {a b : N} (ha : a ∈ C ∩ closure (connectedComponentIn (P.rPlus \ C) x))
    (hb : b ∈ C ∩ closure (connectedComponentIn (P.rPlus \ C) x))
    (ha' : ∃ᶠ y in 𝓝[connectedComponentIn (P.rPlus \ C) x] a, 0 < (φ y).im)
    (hb' : ∃ᶠ y in 𝓝[connectedComponentIn (P.rPlus \ C) x] b, (φ y).im < 0) :
    eulerCharacteristic (closure (connectedComponentIn (P.rPlus \ C) x)) +
      (connectedComponentIn P.filled ''
        (P.filled ∩ closure (connectedComponentIn (P.rPlus \ C) x))).ncard ≤ 0 := by
  obtain ⟨hcA, hLout, -⟩ := leaf_facts P hC hx
  set C' : Set (P.rim φ) := Subtype.val ⁻¹' C
  obtain ⟨e, w, r, hw, hr, he, he0, hew, her, hside, hcore, hclo, hsign⟩ :=
    exists_leafWindow hφ hCr hC hCo hx hd
  set L := connectedComponentIn (P.rPlus \ C) x
  set cL := closure L
  have hC' : IsClopen C' := isClopen_preimage_val hC hCo
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  have : CompactSpace C' := isCompact_iff_compactSpace.1 hC'.isClosed.isCompact
  have harcs : HasArcs C' := hφ.hasArcs_rim.of_isOpen hC'.isOpen
  have hline : ∀ l : C', Continuous fun s => (e (l, s)).1 := fun l =>
    continuous_subtype_val.comp (he.continuous.comp (continuous_const.prodMk continuous_id))
  have hfil : ∀ z ∈ cL, P.sign z = 0 → z ∈ P.filled := fun z hz hs =>
    by_contra fun hf => disjoint_left.1 hd hz ⟨⟨(hcA hz).1, hs⟩, hf⟩
  set zero : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set Y : Set P.edge := Subtype.val ⁻¹' cL
  have hsideY : ∀ (l : C') (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 → e (l, s) ∈ Y →
      e (l, s') ∈ Y := fun l s s' h h' => subset_closure (hside l s s' h h')
  set E : ℝ → Set N := fun σ => (fun p => (e p).1) '' {p | e p ∈ Y ∧ p.2.1 = σ}
  set F := P.filled ∩ cL
  set B := F ∪ E r ∪ E (-r)
  -- the two signs
  set sp : Ioo (-1 : ℝ) 1 := ⟨r, by linarith [hr.1], hr.2⟩
  set sn : Ioo (-1 : ℝ) 1 := ⟨-r, by linarith [hr.2], by linarith [hr.1]⟩
  have htouch : ∀ c ∈ C ∩ cL, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∃ᶠ y in 𝓝[L] c, 0 < σ * (φ y).im) → (E (σ * r)).Nonempty := fun c hc σ hσ hev => by
    let l : C' := ⟨⟨c, hCr hc.1⟩, hc.1⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 he.isOpen_range
    have hcO : c ∈ O := by
      rw [← show (e (l, zero)).1 = c from he0 l]
      exact hOe.ge ⟨(l, zero), rfl⟩
    obtain ⟨y, him, hyO, hyL⟩ := (hev.and_eventually ((eventually_nhdsWithin_of_eventually_nhds
      (hO.mem_nhds hcO)).and eventually_mem_nhdsWithin)).exists
    obtain ⟨⟨l', s⟩, hls⟩ := hOe.le
      (show (⟨y, (hcA (subset_closure hyL)).1⟩ : P.edge) ∈ Subtype.val ⁻¹' O from hyO)
    obtain rfl : (e (l', s)).1 = y := congrArg Subtype.val hls
    rw [hew, mul_left_comm] at him
    have hσs : 0 < σ * s.1 := (mul_pos_iff_of_pos_left hw).1 him
    refine ⟨_, (l', ⟨σ * r, ?_⟩), ⟨hsideY l' s _ ?_ (subset_closure hyL), rfl⟩, rfl⟩
    · rcases hσ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]
    · show 0 < s.1 * (σ * r)
      nlinarith [hr.1]
  have hEp : (E r).Nonempty := by
    simpa using htouch a ha 1 (Or.inl rfl) (by simpa using ha')
  have hEn : (E (-r)).Nonempty := by
    simpa using htouch b hb (-1) (Or.inr rfl) (by simpa using hb')
  obtain ⟨g, hχ⟩ := exists_genus_leafCore hN hφ hCr hC hCo hx hd hw hr he he0 hew her hside hclo
    hsign hcore (hEp.elim fun z hz => hz.elim fun p hp =>
      ⟨p, hp.1.1, by rw [hp.1.2, abs_of_pos hr.1]⟩)
  rw [hχ.eulerCharacteristic_eq]
  -- the circles of the border
  have hEprop : ∀ σ, |σ| = r → IsClosed (E σ) ∧ (connectedComponentIn (E σ) '' E σ).Finite := by
    intro σ hσ
    set s : Ioo (-1 : ℝ) 1 := ⟨σ, by
      obtain h | h := abs_eq hr.1.le |>.1 hσ <;> subst h <;>
        constructor <;> linarith [hr.1, hr.2]⟩
    set D : Set C' := {l | e (l, s) ∈ Y}
    have hs0 : s.1 ≠ 0 := fun h0 : σ = 0 => by
      rw [h0, abs_zero] at hσ
      exact hr.1.ne hσ
    have : CompactSpace D := isCompact_iff_compactSpace.1 (hclo s hs0).isClosed.isCompact
    let f : C' → N := fun l => (e (l, s)).1
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp
      (he.isEmbedding.comp (isEmbedding_prodMkLeft s))
    have hEf : E σ = f '' D := by
      ext z
      constructor
      · rintro ⟨⟨l, u⟩, ⟨hY, hu⟩, rfl⟩
        obtain rfl : u = s := Subtype.ext hu
        exact ⟨l, hY, rfl⟩
      · rintro ⟨l, hl, rfl⟩
        exact ⟨(l, s), ⟨hl, rfl⟩, rfl⟩
    rw [hEf]
    have hc : IsCompact (f '' D) := (hclo s hs0).isClosed.isCompact.image hf.continuous
    exact ⟨hc.isClosed, finite_image_connectedComponentIn hc
      ((harcs.of_isOpen (hclo s hs0).isOpen).of_homeomorph (hf.homeomorphImage D))⟩
  obtain ⟨hpc, hpf⟩ := hEprop r (abs_of_pos hr.1)
  obtain ⟨hnc, hnf⟩ := hEprop (-r) (by rw [abs_neg, abs_of_pos hr.1])
  have hFeq : F = P.sutures ∩ cL := Set.ext fun z =>
    ⟨fun hz => ⟨P.filled_subset hz.1, hz.2⟩, fun hz => ⟨hfil z hz.2 hz.1.2, hz.2⟩⟩
  have hFc : IsClosed F := hFeq ▸ P.isCompact_sutures.isClosed.inter isClosed_closure
  have hpn : Disjoint (E r) (E (-r)) := disjoint_left.2 fun z hp hn => by
    obtain ⟨p, hp, hpe⟩ := hp
    obtain ⟨q, hq, hqe⟩ := hn
    rw [← he.injective (Subtype.ext (hqe.trans hpe.symm))] at hp
    linarith [hp.2.symm.trans hq.2, hr.1]
  have hFE : ∀ σ, Disjoint F (E σ) := fun σ => disjoint_left.2 fun z hz hze => by
    obtain ⟨p, hp, rfl⟩ := hze
    exact (hsign p.1 p.2 hp.1).ne' (P.filled_subset hz.1).2
  have hFim : connectedComponentIn F '' F = connectedComponentIn P.filled '' F := by
    refine image_congr fun z hz =>
      (connectedComponentIn_mono z (fun _ h => h.1 : F ⊆ P.filled)).antisymm ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz.1) (subset_inter (connectedComponentIn_subset _ _) ?_)
    intro u hu
    refine subset_closure ?_
    have hzL : z ∈ L := hLout z hz.2 fun hzC => hφ.ne_one_of_filled z hz.1 (hCr hzC).2
    rw [show L = connectedComponentIn (P.rPlus \ C) z from connectedComponentIn_eq hzL]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz.1) (fun v hv => ?_) hu
    have hv' := connectedComponentIn_subset _ _ hv
    exact ⟨⟨(P.filled_subset hv').1, (P.filled_subset hv').2.ge⟩,
      fun hvC => hφ.ne_one_of_filled v hv' (hCr hvC).2⟩
  have hFf : (connectedComponentIn P.filled '' F).Finite := by
    refine (P.finite_sutures_components.subset ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, P.filled_subset hz.1, (connectedComponentIn_mono z P.filled_subset).antisymm ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (P.filled_subset hz.1)) (P.filled_components z hz.1)
  have hne : ∀ {S T : Set N}, Disjoint S T →
      Disjoint (connectedComponentIn S '' S) (connectedComponentIn T '' T) := fun {S T} hST => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he'⟩
    exact disjoint_left.1 hST hu
      (connectedComponentIn_subset _ _ (he' ▸ mem_connectedComponentIn hu))
  have hB : (connectedComponentIn B '' B).ncard =
      (connectedComponentIn P.filled '' F).ncard + (connectedComponentIn (E r) '' E r).ncard +
        (connectedComponentIn (E (-r)) '' E (-r)).ncard := by
    rw [image_connectedComponentIn_union (hFc.union hpc) hnc
      (disjoint_union_left.2 ⟨hFE _, hpn⟩), image_connectedComponentIn_union hFc hpc (hFE r),
      ncard_union_eq (by
        rw [← image_connectedComponentIn_union hFc hpc (hFE r)]
        exact hne (disjoint_union_left.2 ⟨hFE _, hpn⟩)) ((hFim ▸ hFf).union hpf) hnf,
      ncard_union_eq (hne (hFE r)) (hFim ▸ hFf) hpf, hFim]
  have hp1 := (ncard_pos hpf).2 (hEp.image _)
  have hn1 := (ncard_pos hnf).2 (hEn.image _)
  beta_reduce
  change 2 - 2 * (g : ℤ) - ((connectedComponentIn B '' B).ncard : ℤ) + _ ≤ 0
  rw [hB]
  push_cast
  omega

/-- The closure of a leaf that touches its circles has an Euler characteristic. -/
private theorem exists_hasEulerChar_leaf_plus (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hCr : C ⊆ P.rim φ) (hC : IsClosed C) (hCo : IsClosed (P.rim φ \ C)) (hx : x ∈ P.rPlus \ C)
    (hd : Disjoint (closure (connectedComponentIn (P.rPlus \ C) x)) (P.sutures \ P.filled))
    (hm : (C ∩ closure (connectedComponentIn (P.rPlus \ C) x)).Nonempty) :
    ∃ χ : ℤ, HasEulerChar ↥(closure (connectedComponentIn (P.rPlus \ C) x)) χ := by
  obtain ⟨c, hcC, hcL⟩ := hm
  obtain ⟨e, w, r, hw, hr, he, he0, hew, her, hside, hcore, hclo, hsign⟩ :=
    exists_leafWindow hφ hCr hC hCo hx hd
  let l : ↥(Subtype.val ⁻¹' C : Set (P.rim φ)) := ⟨⟨c, hCr hcC⟩, hcC⟩
  obtain ⟨s, hs, hsY⟩ := (hcore l).1 ((he0 l).symm ▸ hcL)
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * s.1 :=
    hs.lt_or_gt.elim (fun h => ⟨-1, .inr rfl, by linarith⟩) fun h => ⟨1, .inl rfl, by linarith⟩
  let s' : Ioo (-1 : ℝ) 1 := ⟨σ * r, by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]⟩
  obtain ⟨g, hg⟩ := exists_genus_leafCore hN hφ hCr hC hCo hx hd hw hr he he0 hew her hside hclo
    hsign hcore ⟨(l, s'), subset_closure (hside l s s' (by
      show 0 < s.1 * (σ * r)
      nlinarith [hr.1]) hsY), by
      show |σ * r| = r
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hr.1]⟩
  exact ⟨_, hg⟩

end Leaf

/-- The closure of a leaf of either part that touches its circles has an Euler characteristic. -/
theorem IsSheet.exists_hasEulerChar_leaf (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    {C : Set N} (hCr : C ⊆ P.rim φ) (hC : IsClosed C)
    (hCo : IsClosed (P.rim φ \ C)) {A : Set N} (hA : A = P.rPlus ∨ A = P.rMinus) {x : N}
    (hx : x ∈ A \ C) (hd : Disjoint (closure (connectedComponentIn (A \ C) x))
      (P.sutures \ P.filled))
    (hm : (C ∩ closure (connectedComponentIn (A \ C) x)).Nonempty) :
    ∃ χ : ℤ, HasEulerChar ↥(closure (connectedComponentIn (A \ C) x)) χ := by
  rcases hA with rfl | rfl
  · exact exists_hasEulerChar_leaf_plus hN hφ hCr hC hCo hx hd hm
  · have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ := by
      ext z
      have : starRingEnd ℂ (φ z) = 1 ↔ φ z = 1 := by
        rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
      exact and_congr Iff.rfl this
    have h := exists_hasEulerChar_leaf_plus hN hφ.neg (hrim.symm ▸ hCr) hC
      (hrim.symm ▸ hCo) (rPlus_neg (P := P) ▸ hx)
    rw [rPlus_neg, sutures_neg] at h
    exact h hd hm

/-- A leaf that the rim circles in `C` bound from both signs caps to no disc. -/
theorem IsSheet.eulerCharacteristic_leaf_le (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    {C : Set N} (hCr : C ⊆ P.rim φ) (hC : IsClosed C)
    (hCo : IsClosed (P.rim φ \ C)) {A : Set N} (hA : A = P.rPlus ∨ A = P.rMinus) {x : N}
    (hx : x ∈ A \ C) (hd : Disjoint (closure (connectedComponentIn (A \ C) x))
      (P.sutures \ P.filled))
    {a b : N} (ha : a ∈ C ∩ closure (connectedComponentIn (A \ C) x))
    (hb : b ∈ C ∩ closure (connectedComponentIn (A \ C) x))
    (ha' : ∃ᶠ y in 𝓝[connectedComponentIn (A \ C) x] a, 0 < (φ y).im)
    (hb' : ∃ᶠ y in 𝓝[connectedComponentIn (A \ C) x] b, (φ y).im < 0) :
    eulerCharacteristic (closure (connectedComponentIn (A \ C) x)) +
      (connectedComponentIn P.filled ''
        (P.filled ∩ closure (connectedComponentIn (A \ C) x))).ncard ≤ 0 := by
  rcases hA with rfl | rfl
  · exact eulerCharacteristic_leaf_le_plus hN hφ hCr hC hCo hx hd ha hb ha' hb'
  · have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ := by
      ext z
      have : starRingEnd ℂ (φ z) = 1 ↔ φ z = 1 := by
        rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
      exact and_congr Iff.rfl this
    have h := eulerCharacteristic_leaf_le_plus hN hφ.neg (hrim.symm ▸ hCr) hC
      (hrim.symm ▸ hCo) (rPlus_neg (P := P) ▸ hx) (a := b) (b := a)
    rw [rPlus_neg, sutures_neg] at h
    exact h hd hb ha (hb'.mono fun y hy => by simpa using hy)
      (ha'.mono fun y hy => by simpa using hy)

end Sutured.Piece

end Canon

end
