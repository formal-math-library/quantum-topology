import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.BandParallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedCollapse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CollapsedCircles
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The leaves of a capped sheet

The rim of a capped sheet is the rim of the sheet off the band about the filled sutures. A leaf
along it is a leaf of the piece with the filled circles in its closure collapsed to the centres of
caps, so its Euler characteristic is the one that normality bounds.

## Main results

* `Canon.Sutured.IsCappedSheet.hasNoBadLeaf`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ}

/-- A leaf over a collapsed part has the bound of the one beneath it. -/
private theorem IsPartCollapse.leaf_bound (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hQ : IsFilling ι γ P Q) (hψ : ∀ y ∈ P.side, ψ (ι y) = φ y) {box : Set M} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {f j k} (hf : IsPartCollapse ι P Q box σ f j k) {C : Set N}
    (hCr : C ⊆ P.rim φ) (hC : IsClosed C) (hCo : IsClosed (P.rim φ \ C))
    (hCbox : ∀ c ∈ C, ι c ∉ box) (hrim : Q.rim ψ = ι '' C)
    {A : Set N} (hA : A = P.rPlus ∨ A = P.rMinus) (hAσ : {y ∈ P.edge | 0 ≤ σ * P.sign y} = A)
    (hnorm : ∀ x ∈ A \ C, let L := connectedComponentIn (A \ C) x
      Disjoint (closure L) (P.sutures \ P.filled) → (closure L ∩ C).Nonempty →
      let c := eulerCharacteristic (closure L) +
        (connectedComponentIn P.filled '' (P.filled ∩ closure L)).ncard
      c < 0 ∨ c = 0 ∧ (∃ a ∈ C ∩ closure L, ∃ᶠ y in 𝓝[L] a, 0 < (φ y).im) ∧
        ∃ b ∈ C ∩ closure L, ∃ᶠ y in 𝓝[L] b, (φ y).im < 0)
    {A' : Set M} (hA' : {z ∈ Q.edge | 0 ≤ σ * Q.sign z} = A') {z : M} (hz : z ∈ A' \ Q.rim ψ)
    (hd : Disjoint (closure (connectedComponentIn (A' \ Q.rim ψ) z)) Q.sutures)
    (hm : (closure (connectedComponentIn (A' \ Q.rim ψ) z) ∩ Q.rim ψ).Nonempty) :
    let L := connectedComponentIn (A' \ Q.rim ψ) z
    eulerCharacteristic (closure L) < 0 ∨
      eulerCharacteristic (closure L) = 0 ∧ Q.IsIncoherent ψ L := by
  classical
  intro L
  set B := A' \ Q.rim ψ
  have hAc : IsCompact A := hAσ ▸ P.isCompact_edge.inter_right
    (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))
  have hA'c : IsClosed A' := hA' ▸ Q.isCompactSide.isCompact_zeros.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul Q.contMDiff_sign.continuous))
  have hmem : ∀ {y}, y ∈ A → y ∈ P.edge ∧ 0 ≤ σ * P.sign y := fun hy => hAσ.ge hy
  have hfc : ContinuousOn f A := hAσ ▸ hf.continuousOn
  have himg : f '' A = A' := by rw [← hAσ, hf.image_eq, hA']
  have hfA : ∀ a ∈ A, f a ∈ A' := fun a ha => himg.le (mem_image_of_mem f ha)
  have hCF : ∀ c ∈ C, c ∉ P.filled := fun c hc h => hφ.ne_one_of_filled c h (hCr hc).2
  have hev : ∀ c ∈ C, c ∈ A → ∀ᶠ y in 𝓝[A] c, f y = ι y := fun c hc hcA =>
    hAσ ▸ hf.eventually_eq c (hmem hcA).1 (hmem hcA).2 (hCbox c hc)
  have hfib : ∀ a ∈ A, ∀ b ∈ A, f a = f b →
      a = b ∨ ∃ D : P.filledCircles, a ∈ (D : Set N) ∧ b ∈ (D : Set N) := fun a ha b hb =>
    hf.fibre a b (hmem ha).1 (hmem ha).2 (hmem hb).1 (hmem hb).2
  have hCimg : ∀ a ∈ A, ∀ c ∈ C, f a = ι c → a = c ∧ ι c ∈ Q.edge := by
    intro a ha c hc he
    have hcE : ι c ∈ Q.edge := (hrim.ge (mem_image_of_mem ι hc)).1
    have hcA : c ∈ A := by
      refine hAσ.le ⟨(hCr hc).1, ?_⟩
      have h3 := (hA'.ge (hfA a ha)).2
      rw [he] at h3
      obtain ⟨h1, h2⟩ := hQ.sign c (hCr hc).1 hcE
      rcases lt_trichotomy (P.sign c) 0 with hl | hl | hl
      · have : Q.sign (ι c) < 0 := (not_lt.1 fun h => hl.not_gt (h1.2 h)).lt_of_ne
          fun h => hl.ne (h2.2 h)
        rcases hσ with rfl | rfl <;> linarith
      · rw [hl, mul_zero]
      · have := h1.1 hl
        rcases hσ with rfl | rfl <;> linarith
    refine ⟨(hfib a ha c hcA (he.trans ((hev c hc hcA).self_of_nhdsWithin hcA).symm)).resolve_right
      fun ⟨D, _, hD⟩ => hCF c hc (Piece.filledCircle_subset D hD), hcE⟩
  have hfB : ∀ a ∈ A \ C, f a ∈ B := fun a ha => ⟨hfA a ha.1, fun h => by
    obtain ⟨c, hc, he⟩ := hrim.le h
    exact ha.2 ((hCimg a ha.1 c hc he.symm).1 ▸ hc)⟩
  have hBf : ∀ a ∈ A, f a ∈ B → a ∈ A \ C := fun a ha h => ⟨ha, fun hc => h.2 (by
    rw [(hev a hc ha).self_of_nhdsWithin ha]
    exact hrim.ge (mem_image_of_mem ι hc))⟩
  have hjA : ∀ D, range (j D) ⊆ A \ C := fun D y hy => ⟨hAσ.le (hf.collar_subset D hy), fun hc =>
    hCbox y hc (hf.collar_box D (mem_image_of_mem ι hy))⟩
  have hkj : ∀ D w, ∃ p, f (j D p) = k D w := fun D w => by
    have hw := mem_ball_zero_iff.1 w.2
    obtain ⟨v, hv, hve⟩ := hf.collar_apply D
      (Circle.exp (Complex.arg (w : ℂ)), ⟨‖(w : ℂ)‖, norm_nonneg _, hw⟩)
    exact ⟨_, hve.trans (congrArg (k D) (Subtype.ext (by
      rw [hv]
      simp [Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])))⟩
  have hkB : ∀ D, range (k D) ⊆ B := fun D => range_subset_iff.2 fun w => by
    obtain ⟨p, hp⟩ := hkj D w
    exact hp ▸ hfB _ (hjA D (mem_range_self p))
  have hcentre : ∀ (D : P.filledCircles), ∀ y ∈ (D : Set N),
      y ∈ range (j D) ∧ f y = k D ⟨0, mem_ball_self one_pos⟩ := fun D y hy => by
    obtain ⟨u, rfl⟩ := hf.collar_zero D y hy
    obtain ⟨v, hv, hve⟩ := hf.collar_apply D (u, ⟨0, by simp⟩)
    exact ⟨mem_range_self _, hve.trans (congrArg (k D) (Subtype.ext (hv.trans (zero_smul ℝ _))))⟩
  -- components correspond
  let g : ↥(A \ C) → B := fun a => ⟨f a, hfB a a.2⟩
  have hgc : Continuous g :=
    (hfc.comp_continuous continuous_subtype_val fun a => a.2.1).subtype_mk _
  have hgs : Surjective g := fun y => by
    obtain ⟨a, ha, hay⟩ := himg.ge y.2.1
    exact ⟨⟨a, hBf a ha (hay.symm ▸ y.2)⟩, Subtype.ext hay⟩
  have hgcl : IsClosedMap g := fun S hS => by
    obtain ⟨S', hS', rfl⟩ := isClosed_induced_iff.1 hS
    convert ((hAc.inter_right hS').image_of_continuousOn (hfc.mono inter_subset_left)).isClosed
      |>.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext ⟨y, hy⟩
    exact ⟨fun ⟨a, ha, hay⟩ => ⟨a, ⟨a.2.1, ha⟩, congrArg Subtype.val hay⟩,
      fun ⟨a, ⟨ha, haS⟩, hay⟩ => ⟨⟨a, hBf a ha (hay ▸ hy)⟩, haS, Subtype.ext hay⟩⟩
  have hfibres : ∀ y : B, IsConnected (g ⁻¹' {y}) := fun y => by
    obtain ⟨a, rfl⟩ := hgs y
    refine ⟨⟨a, rfl⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    by_cases hF : (a : N) ∈ P.filled
    · obtain ⟨D, hD⟩ := Piece.exists_mem_filledCircle hF
      have himage : Subtype.val '' (g ⁻¹' {g a}) = (D : Set N) := by
        refine Subset.antisymm ?_ fun b hb => ?_
        · rintro _ ⟨b, hb, rfl⟩
          rcases hfib b b.2.1 a a.2.1 (congrArg Subtype.val hb) with h | ⟨E, hbE, haE⟩
          · rwa [h]
          · obtain ⟨x, -, hx⟩ := E.2
            obtain ⟨x', -, hx'⟩ := D.2
            rwa [← hx', connectedComponentIn_eq (hx'.ge hD), ← connectedComponentIn_eq
              (hx.ge haE), hx]
        · obtain ⟨hbj, hbf⟩ := hcentre D b hb
          exact ⟨⟨b, hjA D hbj⟩, Subtype.ext (hbf.trans (hcentre D a hD).2.symm), rfl⟩
      rw [himage]
      obtain ⟨x, -, hx⟩ := D.2
      exact hx ▸ isPreconnected_connectedComponentIn
    · refine Set.Subsingleton.isPreconnected ?_
      have h1 : ∀ b ∈ Subtype.val '' (g ⁻¹' {g a}), b = a := by
        rintro _ ⟨b, hb, rfl⟩
        exact (hfib b b.2.1 a a.2.1 (congrArg Subtype.val hb)).resolve_right
          fun ⟨E, _, haE⟩ => hF (Piece.filledCircle_subset E haE)
      exact fun b hb b' hb' => (h1 b hb).trans (h1 b' hb').symm
  obtain ⟨x₀, hx₀⟩ := hgs ⟨z, hz⟩
  set K := connectedComponentIn (A \ C) (x₀ : N)
  have hK : ∀ a, a ∈ K ↔ a ∈ A ∧ f a ∈ L := fun a => by
    have hpre := (hgcl.isQuotientMap hgc hgs).isCoinducing.preimage_connectedComponent hfibres x₀
    rw [hx₀] at hpre
    rw [show K = _ from connectedComponentIn_eq_image x₀.2,
      show L = _ from connectedComponentIn_eq_image hz]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.2.1, g b, hpre.ge hb, rfl⟩
    · rintro ⟨ha, y, hy, hay⟩
      have haC := hBf a ha (hay ▸ y.2)
      exact ⟨⟨a, haC⟩, hpre.le (show g ⟨a, haC⟩ ∈ connectedComponent _ from
        (Subtype.ext hay.symm : g ⟨a, haC⟩ = y) ▸ hy), rfl⟩
  have hKA : K ⊆ A \ C := connectedComponentIn_subset _ _
  have hclA : closure K ⊆ A := hAc.isClosed.closure_subset_iff.2 (hKA.trans sdiff_subset)
  have hLB : L ⊆ B := connectedComponentIn_subset _ _
  have hclA' : closure L ⊆ A' := hA'c.closure_subset_iff.2 (hLB.trans sdiff_subset)
  have hLcl : ∀ y ∈ closure L, y ∈ B → y ∈ L := fun y hy hyB =>
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert y L)
      (insert_subset hy subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem y (mem_connectedComponentIn hz)) (insert_subset hyB hLB)
      (mem_insert y L)
  have himgcl : closure L ⊆ f '' closure K := by
    refine ((hAc.of_isClosed_subset isClosed_closure hclA).image_of_continuousOn
      (hfc.mono hclA)).isClosed.closure_subset_iff.2 fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := himg.ge (hLB hy).1
    exact ⟨a, subset_closure ((hK a).2 ⟨ha, hy⟩), rfl⟩
  have hcl : ∀ a, a ∈ closure K ↔ a ∈ A ∧ f a ∈ closure L := fun a => by
    refine ⟨fun ha => ⟨hclA ha, closure_mono ?_ (((hfc a (hclA ha)).mono
      (hKA.trans sdiff_subset)).mem_closure_image ha)⟩, fun ⟨ha, hfa⟩ => ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ((hK b).1 hb).2
    by_cases hB : f a ∈ B
    · exact subset_closure ((hK a).2 ⟨ha, hLcl _ hfa hB⟩)
    obtain ⟨c, hc, hca⟩ := hrim.le (by_contra fun h => hB ⟨hfA a ha, h⟩)
    obtain ⟨a', ha', he⟩ := himgcl hfa
    rw [(hCimg a ha c hc hca.symm).1, ← (hCimg a' (hclA ha') c hc (he.trans hca.symm)).1]
    exact ha'
  have hdK : Disjoint (closure K) (P.sutures \ P.filled) := disjoint_left.2 fun a ha hs =>
    disjoint_left.1 hd ((hcl a).1 ha).2 (hf.apply_suture a hs)
  have hmK : (closure K ∩ C).Nonempty := by
    obtain ⟨_, hy, hyR⟩ := hm
    obtain ⟨c, hc, rfl⟩ := hrim.le hyR
    obtain ⟨a, ha, he⟩ := himgcl hy
    exact ⟨c, (hCimg a (hclA ha) c hc he).1 ▸ ha, hc⟩
  -- the count
  set S : Set (Set N) := connectedComponentIn P.filled '' (P.filled ∩ closure K)
  have hS : S ⊆ P.filledCircles := image_mono inter_subset_left
  let D : S → P.filledCircles := fun i => ⟨i, hS i.2⟩
  have hDL : ∀ i, range (k (D i)) ⊆ L := fun ⟨_, x, hx, rfl⟩ => by
    set i : S := ⟨_, x, hx, rfl⟩
    have hc := (hcentre (D i) x (mem_connectedComponentIn hx.1)).2
    have h0 : k (D i) ⟨0, mem_ball_self one_pos⟩ ∈ L :=
      hLcl _ (hc ▸ ((hcl x).1 hx.2).2) (hkB _ (mem_range_self _))
    have : PreconnectedSpace (ball (0 : ℂ) 1) := Subtype.preconnectedSpace isPreconnected_ball
    refine subset_trans ((isPreconnected_range
      (hf.isEmbedding_disc (D i)).continuous).subset_connectedComponentIn
      (mem_range_self _) (hkB _)) (connectedComponentIn_eq (h0 : _ ∈ connectedComponentIn B z)).ge
  have hDK : ∀ i, range (j (D i)) ⊆ closure K := fun i => range_subset_iff.2 fun p => by
    obtain ⟨w, -, hw⟩ := hf.collar_apply (D i) p
    exact subset_closure ((hK _).2 ⟨(hjA _ (mem_range_self p)).1, hw ▸ hDL i (mem_range_self w)⟩)
  have : Finite S := (P.finite_filledCircles.subset hS).to_subtype
  have := Fintype.ofFinite S
  have : CompactSpace (closure K) :=
    isCompact_iff_compactSpace.1 (hAc.of_isClosed_subset isClosed_closure hclA)
  let fX : closure K → closure L := fun a => ⟨f a, ((hcl a).1 a.2).2⟩
  let jX : S → Circle × Ico (0 : ℝ) 1 → closure K := fun i p =>
    ⟨j (D i) p, hDK i (mem_range_self p)⟩
  let kY : S → ball (0 : ℂ) 1 → closure L := fun i w =>
    ⟨k (D i) w, subset_closure (hDL i (mem_range_self w))⟩
  have hjX : ∀ i, IsOpenEmbedding (jX i) := fun i => by
    refine ⟨(hf.isEmbedding_collar (D i)).codRestrict _ _, ?_⟩
    convert (hf.isOpen_collar (D i)).preimage ((continuous_subtype_val (p := (· ∈ closure K))
      ).subtype_mk fun a => hmem (hclA a.2)) using 1
    ext a
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hkY : ∀ i, IsOpenEmbedding (kY i) := fun i => by
    refine ⟨(hf.isEmbedding_disc (D i)).codRestrict _ _, ?_⟩
    convert (hf.isOpen_disc (D i)).preimage ((continuous_subtype_val (p := (· ∈ closure L))
      ).subtype_mk fun y => hA'.ge (hclA' y.2)) using 1
    ext y
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨χ, hχ⟩ := hφ.exists_hasEulerChar_leaf hN hCr hC hCo hA x₀.2 hdK
    (by rwa [inter_comm])
  have hY := hχ.of_collapse (f := fX) (j := jX) (k := kY)
    ((hfc.comp_continuous continuous_subtype_val fun a => hclA a.2).subtype_mk _)
    (fun y => by
      obtain ⟨a, ha, hay⟩ := himgcl y.2
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩)
    hjX hkY
    (fun i l hil => by
      refine disjoint_left.2 ?_
      rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
      exact disjoint_left.1 (hf.disjoint_disc fun he => hil (Subtype.ext
        (congrArg Subtype.val he :))) ⟨w, rfl⟩ ⟨w', congrArg Subtype.val hw'⟩)
    (fun i p => by
      obtain ⟨w, hw, hwe⟩ := hf.collar_apply (D i) p
      exact ⟨w, hw, Subtype.ext hwe⟩)
    (fun i a ⟨w, hw⟩ => by
      obtain ⟨p, hp⟩ := hf.preimage_disc (D i) a (hmem (hclA a.2)).1 (hmem (hclA a.2)).2
        ⟨w, congrArg Subtype.val hw⟩
      exact ⟨p, Subtype.ext hp⟩)
    (fun a b he => by
      rcases hfib a (hclA a.2) b (hclA b.2) (congrArg Subtype.val he) with h | ⟨E, haE, -⟩
      · exact .inl (Subtype.ext h)
      · obtain ⟨x, -, hxE⟩ := E.2
        refine .inr ⟨⟨E, a, ⟨Piece.filledCircle_subset E haE, a.2⟩,
          (connectedComponentIn_eq (hxE.ge haE)).symm.trans hxE⟩, ?_⟩
        obtain ⟨p, hp⟩ := (hcentre E a haE).1
        exact ⟨p, Subtype.ext hp⟩)
  have hsum : eulerCharacteristic (closure L) = eulerCharacteristic (closure K) + S.ncard := by
    rw [hY.eulerCharacteristic_eq, hχ.eulerCharacteristic_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  rw [hsum]
  -- the two signs
  have htr : ∀ {p : ℝ → Prop} {a : N}, a ∈ C ∩ closure K → (∃ᶠ y in 𝓝[K] a, p (φ y).im) →
      ι a ∈ Q.rim ψ ∩ closure L ∧ ∃ᶠ y in 𝓝[L] ι a, p (ψ y).im := by
    intro p a ha hfr
    have haA := hclA ha.2
    have hfa : f a = ι a := (hev a ha.1 haA).self_of_nhdsWithin haA
    refine ⟨⟨hrim.ge (mem_image_of_mem ι ha.1), hfa ▸ ((hcl a).1 ha.2).2⟩, ?_⟩
    have hlim : Tendsto f (𝓝[K] a) (𝓝[L] ι a) := tendsto_nhdsWithin_iff.2
      ⟨hfa ▸ (hfc a haA).mono (hKA.trans sdiff_subset),
        eventually_nhdsWithin_of_forall fun b hb => ((hK b).1 hb).2⟩
    refine hlim.frequently ((hfr.and_eventually (eventually_mem_nhdsWithin.and
      (nhdsWithin_mono _ (hKA.trans sdiff_subset) (hev a ha.1 haA)))).mono
        fun y ⟨hy, hyK, he⟩ => ?_)
    show p (ψ (f y)).im
    rw [he, hψ y (show 0 ≤ P.height y from ((hmem (hKA hyK).1).1 : P.height y = 0).ge)]
    exact hy
  rcases hnorm x₀ x₀.2 hdK hmK with h | ⟨h, ⟨a, ha, hpos⟩, b, hb, hneg⟩
  · exact .inl h
  · refine .inr ⟨h, ?_, ?_⟩
    exacts [⟨_, htr (p := fun t => 0 < t) ha hpos⟩, ⟨_, htr (p := fun t => t < 0) hb hneg⟩]

/-- Along a capped sheet of a normal sheet no leaf is bad. -/
theorem IsCappedSheet.hasNoBadLeaf (hN : IsOrientableManifold 3 N)
    (h : IsCappedSheet ι γ P φ Q ψ) (hφ : P.IsSheet φ) (hn : P.IsNormal φ) :
    Q.HasNoBadLeaf ψ := by
  obtain ⟨e, τ, θ, hd, hconst, hdisj, hcover, hpar⟩ := h.exists_charts
  obtain ⟨δ, hδ, hδ1, hband, hnorm⟩ := hn
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := h.isFilling.exists_nhds
  have hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x) := fun x hx => (hd x hx).1
  have hconst' : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x :=
    fun x hx y hy => ⟨(hconst x hx y hy).1, (hconst x hx y hy).2.1⟩
  -- the circles off the band are those outside of the boxes
  set C := P.rim φ \ P.filledBand δ
  set box := ⋃ x ∈ P.filled, e x '' handleBox
  have hiff : ∀ y ∈ P.rim φ, y ∈ P.filledBand δ ↔ ι y ∈ box := fun y hy => by
    refine Iff.trans ⟨fun ⟨x, hx, hyB⟩ => ?_, hband.2 y⟩ ((hpar y hy).trans (by simp [box]))
    obtain ⟨θ', hm, hc, hl, hr, heq⟩ := hband.1 x hx
    exact hφ.isParallelToFilled_of_mem_band hx hδ hδ1 hm hc hl hr heq hy hyB
  have hbox : IsOpen box :=
    isOpen_biUnion fun x hx => (hch x hx).isOpen_image (isOpen_ball.prod isOpen_Ioo) subset_rfl
  have hιc : ContinuousOn ι (P.rim φ) :=
    (continuousOn_iff_continuous_domRestrict.2 hιo.continuous).mono fun y hy =>
      hPU (show 0 ≤ P.height y from (hy.1 : P.height y = 0).ge)
  have hR : IsClosed (P.rim φ) := hφ.isCompact_rim.isClosed
  have hC : IsClosed C := by
    convert hιc.preimage_isClosed_of_isClosed hR hbox.isClosed_compl using 1
    exact Set.ext fun y => and_congr_right fun hy => not_congr (hiff y hy)
  have hCo : IsClosed (P.rim φ \ C) := by
    have hB : IsClosed {z ∈ P.edge | |P.sign z| ≤ δ} :=
      P.isCompact_edge.isClosed.inter (isClosed_le P.continuous_sign.abs continuous_const)
    have hF : P.filled ⊆ {z ∈ P.edge | |P.sign z| ≤ δ} := fun x hx =>
      ⟨(P.filled_subset hx).1, by
        rw [show P.sign x = 0 from (P.filled_subset hx).2, abs_zero]; exact hδ.le⟩
    have := P.finite_filledCircles.to_subtype
    choose r hr hrC using fun D : P.filledCircles => D.2
    rw [Set.sdiff_sdiff_right_self, show P.filledBand δ =
      ⋃ D, connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} (r D) from ?_]
    · exact hR.inter (isClosed_iUnion_of_finite fun D => by
        rw [connectedComponentIn_eq_image (hF (hr D))]
        exact hB.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent)
    refine Set.ext fun y => ⟨fun ⟨x, hx, hy⟩ => mem_iUnion.2 ⟨⟨_, mem_image_of_mem _ hx⟩, ?_⟩,
      fun hy => let ⟨D, hD⟩ := mem_iUnion.1 hy; ⟨r D, hr D, hD⟩⟩
    set D : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
    rwa [connectedComponentIn_eq (connectedComponentIn_mono _ hF
      ((hrC D).ge (mem_connectedComponentIn hx)))]
  have hCbox : ∀ c ∈ C, ι c ∉ box := fun c hc hin => hc.2 ((hiff c hc.1).2 hin)
  have hlevel : ∀ x ∈ P.filled, ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → ψ (e x p) = 1 →
      0 < Q.height (e x p) := fun x hx p hp hp1 h1 => by
    obtain ⟨hc, hθ, hψ⟩ := hd x hx
    have hlt := (hθ.level p.2 hp.2 (Subtype.ext (by rw [← hψ p hp hp1, h1, Circle.coe_one]))).1
    exact (hc.height_pos_iff hp).2 (hc.pos p ⟨mem_closedBall_zero_iff.2 hp1, abs_le.1 hlt.le⟩)
  have hrim : Q.rim ψ = ι '' C := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · by_cases hzP : z ∈ ι '' P.side
      · obtain ⟨y, hy, rfl⟩ := hzP
        have hyE : y ∈ P.edge := le_antisymm
          (not_lt.1 fun hp => (h.isFilling.height_pos_image hp).ne' hz.1) hy
        have hyR : y ∈ P.rim φ := ⟨hyE, (h.apply_image y hy).symm.trans hz.2⟩
        refine ⟨y, ⟨hyR, fun hB => ?_⟩, rfl⟩
        obtain ⟨x, hx, p, hp, hpe⟩ := mem_iUnion₂.1 ((hiff y hyR).1 hB)
        refine (hlevel x hx p hp ((hch x hx).norm_eq_one_of_mem_edge hU hPU hιo hp hyE hpe).le
          (hpe ▸ hz.2)).ne' (hpe ▸ hz.1)
      · obtain ⟨x, hx, p, hp, rfl⟩ := hcover z ⟨(hz.1 : Q.height z = 0).ge, hzP⟩
        exact absurd hz.1 (hlevel x hx p hp (le_of_lt (not_le.1 fun h' =>
          hzP (((hch x hx).mem_side p hp).2 h'))) hz.2).ne'
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, (h.apply_image y (hy.1.1 : P.height y = 0).ge).trans hy.1.2⟩
      refine (h.isFilling.mem_edge_or_mem_band hch hconst' hcover hy.1.1).resolve_right ?_
      rintro ⟨x, hx, p, hp, -, hpe, -⟩
      exact hCbox y hy (hpe ▸ mem_biUnion hx (mem_image_of_mem _ hp))
  intro L hL
  obtain ⟨z, hzL, hdL, hmL⟩ := hL
  have key : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {A : Set N} {A' : Set M},
      (A = P.rPlus ∨ A = P.rMinus) → {y ∈ P.edge | 0 ≤ σ * P.sign y} = A →
      {y ∈ Q.edge | 0 ≤ σ * Q.sign y} = A' →
      z ∈ A' \ Q.rim ψ → L = connectedComponentIn (A' \ Q.rim ψ) z →
      eulerCharacteristic (closure L) < 0 ∨
        eulerCharacteristic (closure L) = 0 ∧ Q.IsIncoherent ψ L := by
    intro σ hσ A A' hA hAσ hA' hz hLe
    subst hLe
    obtain ⟨f, j, k, hf⟩ := h.isFilling.exists_collapse hch hconst' hdisj hcover hσ
    refine hf.leaf_bound hN hφ h.isFilling h.apply_image hσ sdiff_subset hC hCo hCbox hrim hA
      hAσ (fun x hx => hnorm _ x ?_) hA' hz hdL hmL
    rcases hA with rfl | rfl
    exacts [.inl ⟨hx, rfl⟩, .inr ⟨hx, rfl⟩]
  rcases hzL with ⟨hz, hLe⟩ | ⟨hz, hLe⟩
  · exact key (.inl rfl) (.inl rfl) (by simp [Piece.rPlus, Piece.edge])
      (by simp [Piece.rPlus, Piece.edge]) hz hLe
  · exact key (.inr rfl) (.inr rfl) (by simp [Piece.rMinus, Piece.edge])
      (by simp [Piece.rMinus, Piece.edge]) hz hLe

end Canon.Sutured

end
