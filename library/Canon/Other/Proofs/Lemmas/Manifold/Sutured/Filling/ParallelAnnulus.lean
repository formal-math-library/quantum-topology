import Canon.Other.Proofs.Lemmas.Manifold.PiecewiseBicollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.CappedEnd
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusRim
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SphereBall

/-!
# Product annuli with both circles parallel to filled sutures

In a filling such an annulus is capped off to a sphere in the irreducible manifold. The open
piece less the annulus misses the sphere and is connected, yet it comes from both sides, so such
a piece has no filling.

## Main results

* `Canon.Sutured.not_isFilling_of_parallel_annulus`
* `Canon.Sutured.claim_of_parallel_annulus`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M} {P : Piece N} {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A function with differential not zero rises along some vector. -/
private theorem exists_pos_direction {F : N → ℝ} {y : N}
    (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ v, 0 < σ * mvfderiv (𝓡 3) F y v := by
  obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) F y v ≠ 0 := by
    by_contra! hall
    exact h (ContinuousLinearMap.ext hall)
  refine ⟨(σ * mvfderiv (𝓡 3) F y v) • v, ?_⟩
  rw [map_smul, smul_eq_mul,
    show σ * (σ * mvfderiv (𝓡 3) F y v * mvfderiv (𝓡 3) F y v) =
      (σ * mvfderiv (𝓡 3) F y v) * (σ * mvfderiv (𝓡 3) F y v) by ring]
  exact mul_self_pos.2 (mul_ne_zero hσ hv)

/-- A piece with a product annulus both circles of which are parallel to filled sutures has no
filling in an irreducible manifold. -/
theorem not_isFilling_of_parallel_annulus (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (hφ : IsProductAnnulus P φ)
    (hpar : ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x) (ι : N → M) (Q : Piece M) :
    ¬ IsFilling ι γ P Q := by
  classical
  intro hQ
  obtain ⟨hs, hconn, hnull, hA, hd, hp, hm, -⟩ := hφ
  obtain ⟨U, hU, hPU, hιe, hιs, hιd⟩ := hQ.exists_nhds
  obtain ⟨e, η, c₀, fp, fm, k, hloc, hconst, hdisj, -⟩ := hQ.exists_handles
  obtain ⟨a, ha, har, hrim, hsign, hcomp⟩ := hs.exists_annulus_ends hA hd hp hm
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  have hinj : InjOn ι U := injOn_iff_injective.2 hιe.injective
  have hιc : ContinuousOn ι U := continuousOn_iff_continuous_domRestrict.2 hιe.continuous
  obtain ⟨g, hg, hιU, hgs, hgd⟩ := exists_leftInverse_mvfderiv hU hιs hinj hιd
  have hEU : P.edge ⊆ U := fun y hy => hPU (Piece.edge_subset_side hy)
  have hSU : P.sheet φ ⊆ U := fun y hy => hPU hy.1
  -- the two ends
  let τ : Bool → ℝ := fun b => cond b 1 (-1)
  let i : Bool → unitInterval := fun b => cond b 0 1
  let C : Bool → Set N := fun b => {y | y ∈ P.rim φ ∧ 0 < τ b * P.sign y}
  have hmemR : ∀ b u, a (u, i b) ∈ C b := fun b u => by
    cases b
    · exact ⟨hrim.ge (.inr (mem_range_self u)), show 0 < (-1 : ℝ) * P.sign (a (u, 1)) by
        linarith [(hsign u).2]⟩
    · exact ⟨hrim.ge (.inl (mem_range_self u)), show 0 < (1 : ℝ) * P.sign (a (u, 0)) by
        linarith [(hsign u).1]⟩
  have hCr : ∀ b, C b = range fun u => a (u, i b) := fun b => by
    refine subset_antisymm (fun y hy => ?_) (range_subset_iff.2 (hmemR b))
    rcases hrim.le hy.1 with h | h
    · cases b
      · obtain ⟨u, rfl⟩ := h
        have := hy.2
        linarith [show 0 < (-1 : ℝ) * P.sign (a (u, 0)) from this, (hsign u).1]
      · exact h
    · cases b
      · exact h
      · obtain ⟨u, rfl⟩ := h
        have := hy.2
        linarith [show 0 < (1 : ℝ) * P.sign (a (u, 1)) from this, (hsign u).2]
  have hends : ∀ b, ∃ (x : N) (A D : Set M) (σ : ℝ) (gD : M → ℝ) (d : planeDisc → M),
      x ∈ P.filled ∧ (σ = 1 ∨ σ = -1) ∧ IsEmbedding d ∧ range d = A ∪ D ∧
      d '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = ι '' C b ∧
      IsCompact A ∧ IsCompact D ∧ A ⊆ ι '' {y | y ∈ P.edge ∧ 0 < τ b * P.sign y} ∧
      D ⊆ e x '' (handleSlab (η x) ∩ {p | 0 < τ b * p.2}) ∧
      D ∩ ι '' P.side ⊆ A ∧ Disjoint D (ι '' P.sheet φ) ∧
      (∀ y ∈ ι '' C b, ∀ᶠ w in 𝓝 y, w ∈ A → 0 ≤ σ * (φ (g w)).im) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ gD (e x '' handleSlab (η x)) ∧
      (∀ w ∈ D, gD w = 0 ∧ ∃ v, 0 < mvfderiv (𝓡 3) gD w v) ∧
      ∀ w ∈ A ∩ D, (∃ v, 0 < mvfderiv (𝓡 3) (fun y => σ * P.height (g y)) w v ∧
          0 < mvfderiv (𝓡 3) gD w v) ∧
        ∃ W ∈ 𝓝 w, (∀ y ∈ (A ∪ D) ∩ W, min (σ * P.height (g y)) (gD y) = 0) ∨
          ∀ y ∈ (A ∪ D) ∩ W, max (σ * P.height (g y)) (gD y) = 0 := by
    intro b
    obtain ⟨-, c, hc, hci, hcE, hc0, hc1, hcs⟩ := hpar _ (hmemR b 1).1
    refine exists_cappedEnd hs hU hPU hιe hg hgd hgs (fun x hx => (hloc x hx).1)
      (by cases b <;> simp [τ]) hc hci hcE (hc0.trans ?_) hc1 hcs
    rw [show {y | y ∈ P.rim φ ∧ 0 < τ b * P.sign y} = C b from rfl, hCr b]
    cases b
    exacts [(hcomp 1).2, (hcomp 1).1]
  choose x A D σ gD d hx hσ hde hdr hdC hAc hDc hAE hDh hDA hDS hAside hgD hDreg hAD using hends
  have hσ0 : ∀ b, σ b ≠ 0 := fun b => by rcases hσ b with h | h <;> rw [h] <;> norm_num
  have hAS : ∀ b, A b ∩ ι '' P.sheet φ ⊆ ι '' C b := by
    rintro b _ ⟨hw, y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hAE b hw
    obtain rfl := hinj (hEU hz.1) (hSU hy) hzy
    exact mem_image_of_mem ι ⟨⟨hz.1, hy.2⟩, hz.2⟩
  have hAA : ∀ b, Disjoint (A b) (A !b) := fun b => disjoint_left.2 fun w h h' => by
    obtain ⟨y, hy, hyw⟩ := hAE b h
    obtain ⟨z, hz, hzw⟩ := hAE (!b) h'
    obtain rfl := hinj (hEU hy.1) (hEU hz.1) (hyw.trans hzw.symm)
    have h1 := hy.2
    have h2 := hz.2
    cases b <;> simp [τ] at h1 h2 <;> linarith
  have hAside' : ∀ b, A b ⊆ ι '' P.side := fun b =>
    (hAE b).trans (image_mono fun y hy => Piece.edge_subset_side hy.1)
  have hADo : ∀ b, Disjoint (A b) (D !b) := fun b => disjoint_left.2 fun w h h' =>
    disjoint_left.1 (hAA b) h (hDA (!b) ⟨h', hAside' b h⟩)
  have hDD : ∀ b, Disjoint (D b) (D !b) := fun b => disjoint_left.2 fun w h h' => by
    obtain ⟨p, ⟨hp, hp'⟩, hpw⟩ := hDh b h
    obtain ⟨q, ⟨hq, hq'⟩, hqw⟩ := hDh (!b) h'
    by_cases hxx : x (!b) ∈ connectedComponentIn P.filled (x b)
    · obtain ⟨he, hη, -⟩ := hconst _ (hx b) _ hxx
      rw [he] at hqw
      rw [hη] at hq
      obtain rfl := (hloc _ (hx b)).1.injOn hp hq (hpw.trans hqw.symm)
      cases b <;> simp [τ] at hp' hq' <;> linarith
    · exact disjoint_left.1 (hdisj _ (hx b) _ (hx !b) hxx).1 ⟨p, hp, hpw⟩ ⟨q, hq, hqw⟩
  -- the sphere
  let R : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval → M :=
    fun q => ι (a (circleToPlaneSphere.symm q.1, q.2))
  have haS : ∀ q, a q ∈ P.sheet φ := fun q => har.le (mem_range_self q)
  have hRc : Continuous R := hιc.comp_continuous (ha.continuous.comp (by fun_prop))
    fun q => hSU (haS _)
  have hRi : Injective R := fun p q hpq => by
    have h := Prod.ext_iff.1 (ha.injective (hinj (hSU (haS _)) (hSU (haS _)) hpq))
    exact Prod.ext (circleToPlaneSphere.symm.injective h.1) h.2
  have hRr : range R = ι '' P.sheet φ := by
    refine subset_antisymm (range_subset_iff.2 fun q => mem_image_of_mem ι (haS _)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨u, t⟩, rfl⟩ := har.ge hy
    exact ⟨(circleToPlaneSphere u, t), by simp [R]⟩
  have hR1 : R '' {q | q.2 = 1} = ι '' C false := by
    rw [hCr false]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, rfl, rfl⟩
      exact mem_image_of_mem ι ⟨_, rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨(circleToPlaneSphere u, 1), rfl, by simp [R, i]⟩
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨d₂, hd₂c, hd₂i, hd₂r, hd₂0⟩ := exists_disc_union_annulus (hde false).continuous
    (hde false).injective hRc hRi ((hdC false).trans hR1.symm) (by
      rw [hdr false, hRr, hR1]
      rintro w ⟨h | h, hwS⟩
      exacts [hAS false ⟨h, hwS⟩, absurd hwS (disjoint_left.1 (hDS false) h)])
  rw [hdr false, hRr] at hd₂r
  have hd₂C : d₂ '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = ι '' C true := by
    rw [hCr true]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, ⟨circleToPlaneSphere.symm ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩,
        (hd₂0 ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩).symm⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨⟨circleToPlaneSphere u, sphere_subset_closedBall (circleToPlaneSphere u).2⟩,
        norm_eq_of_mem_sphere _, (hd₂0 _).trans (by simp [R, i])⟩
  obtain ⟨hom⟩ := nonempty_homeomorph_sphere_of_discs (hde true)
    (hd₂c.isClosedEmbedding hd₂i).isEmbedding ((hdC true).trans hd₂C.symm) (by
      rw [hdr true, hd₂r, hdC true]
      rintro w ⟨h | h, (h' | h') | h'⟩
      · exact absurd h' (disjoint_left.1 (hAA true) h)
      · exact absurd h' (disjoint_left.1 (hADo true) h)
      · exact hAS true ⟨h, h'⟩
      · exact absurd h (disjoint_left.1 (hADo false) h')
      · exact absurd h' (disjoint_left.1 (hDD true) h)
      · exact absurd h' (disjoint_left.1 (hDS true) h))
  set Sg := range (d true) ∪ range d₂
  have hSg : Sg = (A true ∪ D true) ∪ (A false ∪ D false ∪ ι '' P.sheet φ) := by
    simp only [Sg, hdr true, hd₂r]
  have hSgc : IsCompact Sg :=
    (isCompact_range (hde true).continuous).union (isCompact_range hd₂c)
  -- pieces and functions
  let K : Option (Bool × Bool) → Set M := fun k =>
    k.elim (ι '' P.sheet φ) fun q => cond q.2 (D q.1) (A q.1)
  let O : Option (Bool × Bool) → Set M := fun k =>
    k.elim (ι '' U) fun q => cond q.2 (e (x q.1) '' handleSlab (η (x q.1))) (ι '' U)
  let G : Option (Bool × Bool) → M → ℝ := fun k =>
    k.elim (fun y => (φ (g y)).im) fun q => cond q.2 (gD q.1) fun y => σ q.1 * P.height (g y)
  have hh := P.isCompactSide.contMDiff
  have hG : ∀ k, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (G k) (O k) := by
    rintro (_ | ⟨b, _ | _⟩)
    · exact hs.contMDiff_im.comp_contMDiffOn hgs
    · exact contMDiffOn_const.mul (hh.comp_contMDiffOn hgs)
    · exact hgD b
  have hK : ∀ k, IsClosed (K k) := by
    rintro (_ | ⟨b, _ | _⟩)
    · show IsClosed (ι '' P.sheet φ)
      exact hRr ▸ (isCompact_range hRc).isClosed
    · exact (hAc b).isClosed
    · exact (hDc b).isClosed
  have hKS : ∀ k, K k ⊆ Sg := by
    rw [hSg]
    rintro (_ | ⟨_ | _, _ | _⟩) w hw
    exacts [.inr (.inr hw), .inr (.inl (.inl hw)), .inr (.inl (.inr hw)), .inl (.inl hw),
      .inl (.inr hw)]
  have hcover : ∀ w ∈ Sg, ∃ k, w ∈ K k := by
    rw [hSg]
    rintro w ((h | h) | (h | h) | h)
    exacts [⟨some (true, false), h⟩, ⟨some (true, true), h⟩, ⟨some (false, false), h⟩,
      ⟨some (false, true), h⟩, ⟨none, h⟩]
  have hO : ∀ k, IsOpen (O k) := by
    rintro (_ | ⟨b, _ | _⟩)
    · exact hιU
    · exact hιU
    · exact isOpen_image_of_domRestrict (hloc _ (hx b)).1.isOpenEmbedding (isOpen_handleSlab _)
        subset_rfl
  have hKO : ∀ k, K k ⊆ O k := by
    rintro (_ | ⟨b, _ | _⟩)
    · exact image_mono hSU
    · exact (hAE b).trans (image_mono fun y hy => hEU hy.1)
    · exact (hDh b).trans (image_mono inter_subset_left)
  have hvan : ∀ k, ∀ w ∈ K k, G k w = 0 := by
    rintro (_ | ⟨b, _ | _⟩) w hw
    · obtain ⟨y, hy, rfl⟩ := hw
      show (φ (g (ι y))).im = 0
      simp [hg y (hSU hy), hy.2]
    · obtain ⟨y, hy, rfl⟩ := hAE b hw
      show σ b * P.height (g (ι y)) = 0
      simp [hg y (hEU hy.1), show P.height y = 0 from hy.1]
    · exact (hDreg b w hw).1
  -- transport of directions
  have hdh : ∀ b, ∀ y ∈ U, ∀ v, mvfderiv (𝓡 3) (fun y => σ b * P.height (g y)) (ι y)
      (mfderiv (𝓡 3) (𝓡 3) ι y v) = σ b * mvfderiv (𝓡 3) P.height y v := fun b y hy v => by
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height y := (hh y).mdifferentiableAt (by simp)
    rw [show (fun y => σ b * P.height (g y)) = (fun y => σ b * P.height y) ∘ g from rfl,
      hgd hy (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ b * P.height y) y from
        mdifferentiableAt_const.mul hd), mvfderiv_fun_mul mdifferentiableAt_const hd,
      mvfderiv_const]
    simp
  have hdi : ∀ y ∈ U, ∀ v, mvfderiv (𝓡 3) (fun y => (φ (g y)).im) (ι y)
      (mfderiv (𝓡 3) (𝓡 3) ι y v) = mvfderiv (𝓡 3) (fun y => (φ y).im) y v := fun y hy v =>
    hgd hy ((hs.contMDiff_im y).mdifferentiableAt (by simp)) v
  -- at each point
  have key : ∀ w ∈ Sg, ∃ j k, w ∈ K j ∧ w ∈ K k ∧ (∀ l, w ∈ K l → l = j ∨ l = k) ∧
      (∃ v, 0 < mvfderiv (𝓡 3) (G j) w v ∧ 0 < mvfderiv (𝓡 3) (G k) w v) ∧
      ∃ W ∈ 𝓝 w, (∀ y ∈ (K j ∪ K k) ∩ W, min (G j y) (G k y) = 0) ∨
        ∀ y ∈ (K j ∪ K k) ∩ W, max (G j y) (G k y) = 0 := by
    intro w hw
    have single : ∀ k, w ∈ K k → (∀ l, w ∈ K l → l = k) →
        (∃ v, 0 < mvfderiv (𝓡 3) (G k) w v) →
        ∃ j k, w ∈ K j ∧ w ∈ K k ∧ (∀ l, w ∈ K l → l = j ∨ l = k) ∧
          (∃ v, 0 < mvfderiv (𝓡 3) (G j) w v ∧ 0 < mvfderiv (𝓡 3) (G k) w v) ∧
          ∃ W ∈ 𝓝 w, (∀ y ∈ (K j ∪ K k) ∩ W, min (G j y) (G k y) = 0) ∨
            ∀ y ∈ (K j ∪ K k) ∩ W, max (G j y) (G k y) = 0 :=
      fun k hk hl ⟨v, hv⟩ => ⟨k, k, hk, hk, fun l h => .inl (hl l h), ⟨v, hv, hv⟩, univ, univ_mem,
        .inl fun y hy => by rw [min_self]; exact hvan k y (by simpa using hy.1)⟩
    by_cases hwS : w ∈ ι '' P.sheet φ
    · by_cases hwA : ∃ b, w ∈ A b
      · obtain ⟨b, hb⟩ := hwA
        have hwC := hAS b ⟨hb, hwS⟩
        refine ⟨none, some (b, false), hwS, hb, ?_, ?_, ?_⟩
        · rintro (_ | ⟨b', _ | _⟩) hl
          · exact .inl rfl
          · rcases Bool.eq_or_eq_not b' b with rfl | rfl
            exacts [.inr rfl, absurd hl (disjoint_left.1 (hAA b) hb)]
          · exact absurd hwS (disjoint_left.1 (hDS b') hl)
        · obtain ⟨y, hy, rfl⟩ := hwC
          obtain ⟨v, hv⟩ := hs.transverse y hy.1.1 hy.1.2 (σ b, 1)
          obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1
            ((mfderiv_pair_apply ((hh y).mdifferentiableAt (by simp))
              ((hs.contMDiff_im y).mdifferentiableAt (by simp)) v).symm.trans hv)
          have hyU := hEU hy.1.1
          refine ⟨mfderiv (𝓡 3) (𝓡 3) ι y v,
            lt_of_lt_of_eq one_pos ((hdi y hyU v).trans hv2).symm,
            lt_of_lt_of_eq (mul_self_pos.2 (hσ0 b)) ?_⟩
          exact ((hdh b y hyU v).trans (congrArg (σ b * ·) hv1)).symm
        · refine ⟨{y | y ∈ A b → 0 ≤ σ b * (φ (g y)).im}, hAside b w hwC, ?_⟩
          have hcase : ∀ y ∈ (K none ∪ K (some (b, false))) ∩
              {y | y ∈ A b → 0 ≤ σ b * (φ (g y)).im},
              (G none y = 0 ∧ 0 ≤ P.height (g y)) ∨
              (G (some (b, false)) y = 0 ∧ 0 ≤ σ b * G none y) := by
            rintro y ⟨hy | hy, hyW⟩
            · obtain ⟨z, hz, rfl⟩ := hy
              exact .inl ⟨hvan none _ ⟨z, hz, rfl⟩, by rw [hg z (hSU hz)]; exact hz.1⟩
            · exact .inr ⟨hvan (some (b, false)) y hy, hyW hy⟩
          have hdef : ∀ y, G (some (b, false)) y = σ b * P.height (g y) := fun _ => rfl
          rcases hσ b with hb1 | hb1
          · refine .inl fun y hy => ?_
            rcases hcase y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, min_eq_left]
              rw [hdef, hb1]
              linarith
            · rw [h1, min_eq_right]
              rw [hb1] at h2
              linarith
          · refine .inr fun y hy => ?_
            rcases hcase y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, max_eq_left]
              rw [hdef, hb1]
              linarith
            · rw [h1, max_eq_right]
              rw [hb1] at h2
              linarith
      · push Not at hwA
        refine single none hwS ?_ ?_
        · rintro (_ | ⟨b', _ | _⟩) hl
          exacts [rfl, absurd hl (hwA b'), absurd hwS (disjoint_left.1 (hDS b') hl)]
        · obtain ⟨y, hy, rfl⟩ := hwS
          obtain ⟨v, hv⟩ := exists_pos_direction (hs.regular y hy.1 hy.2) one_ne_zero
          exact ⟨mfderiv (𝓡 3) (𝓡 3) ι y v,
            lt_of_lt_of_eq (by linarith) (hdi y (hSU hy) v).symm⟩
    obtain ⟨_ | ⟨b, _ | _⟩, hwk⟩ := hcover w hw
    · exact absurd hwk hwS
    · by_cases hwD : w ∈ D b
      · refine ⟨some (b, false), some (b, true), hwk, hwD, ?_, (hAD b w ⟨hwk, hwD⟩).1,
          (hAD b w ⟨hwk, hwD⟩).2⟩
        rintro (_ | ⟨b', _ | _⟩) hl
        · exact absurd hl hwS
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [.inl rfl, absurd hl (disjoint_left.1 (hAA b) hwk)]
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [.inr rfl, absurd hl (disjoint_left.1 (hADo b) hwk)]
      · refine single _ hwk ?_ ?_
        · rintro (_ | ⟨b', _ | _⟩) hl
          · exact absurd hl hwS
          · rcases Bool.eq_or_eq_not b' b with rfl | rfl
            exacts [rfl, absurd hl (disjoint_left.1 (hAA b) hwk)]
          · rcases Bool.eq_or_eq_not b' b with rfl | rfl
            exacts [absurd hl hwD, absurd hl (disjoint_left.1 (hADo b) hwk)]
        · obtain ⟨y, hy, rfl⟩ := hAE b hwk
          obtain ⟨v, hv⟩ := exists_pos_direction (P.isCompactSide.regular y hy.1) (hσ0 b)
          exact ⟨mfderiv (𝓡 3) (𝓡 3) ι y v, lt_of_lt_of_eq hv (hdh b y (hEU hy.1) v).symm⟩
    · by_cases hwA : w ∈ A b
      · refine ⟨some (b, false), some (b, true), hwA, hwk, ?_, (hAD b w ⟨hwA, hwk⟩).1,
          (hAD b w ⟨hwA, hwk⟩).2⟩
        rintro (_ | ⟨b', _ | _⟩) hl
        · exact absurd hl hwS
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [.inl rfl, absurd hl (disjoint_left.1 (hAA b) hwA)]
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [.inr rfl, absurd hl (disjoint_left.1 (hADo b) hwA)]
      · refine single _ hwk ?_ (hDreg b w hwk).2
        rintro (_ | ⟨b', _ | _⟩) hl
        · exact absurd hl hwS
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [absurd hl hwA, absurd (show w ∈ D b from hwk)
            (by simpa using disjoint_left.1 (hADo (!b)) hl)]
        · rcases Bool.eq_or_eq_not b' b with rfl | rfl
          exacts [rfl, absurd hl (disjoint_left.1 (hDD b) hwk)]
  obtain ⟨ec, hec, hec0, hmono⟩ := exists_bicollar_of_directions hSgc hom.symm hK hKS hO hKO hG
    (fun w hw => by
      obtain ⟨j, k, -, -, hl, ⟨v, hj, hk⟩, -⟩ := key w hw
      exact ⟨v, fun l hwl => by rcases hl l hwl with rfl | rfl <;> assumption⟩)
    (fun w hw => by
      obtain ⟨j, k, hj, hk, hl, -, W, hW, hz⟩ := key w hw
      have hev : ∀ᶠ y in 𝓝 w, ∀ l, y ∈ K l → w ∈ K l := eventually_all.2 fun l => by
        by_cases h : w ∈ K l
        · exact .of_forall fun _ _ => h
        · filter_upwards [(hK l).isOpen_compl.mem_nhds h] with y hy hy'
          exact absurd hy' hy
      refine ⟨j, k, hj, hk, W ∩ {y | ∀ l, y ∈ K l → w ∈ K l}, inter_mem hW hev,
        hz.imp (fun hz y hy => hz y ⟨?_, hy.2.1⟩) fun hz y hy => hz y ⟨?_, hy.2.1⟩⟩ <;>
      · obtain ⟨l, hly⟩ := hcover y hy.1
        rcases hl l (hy.2.2 l hly) with rfl | rfl
        exacts [.inl hly, .inr hly])
  obtain ⟨f, hf, -, hfS⟩ := hM.exists_ball_of_bicollar o hec (subset_univ _)
  have hfSg : f '' {p | ‖(p : E3)‖ = 1} = Sg := by
    rw [hfS, show (fun u => ec (u, ⟨0, by simp⟩)) = Subtype.val ∘ hom.symm from funext hec0,
      range_comp, hom.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  -- the open piece less the sheet misses the sphere
  set T₀ := ι '' ({y | 0 < P.height y} \ P.sheet φ)
  have hT₀ : IsPreconnected T₀ := (hs.isPreconnected_interior_sdiff_sheet hconn.isPreconnected
    hnull).image ι (hιc.mono fun y hy => hPU (show 0 ≤ P.height y from le_of_lt hy.1))
  have hT₀S : ∀ w ∈ T₀, w ∉ Sg := by
    rintro _ ⟨y, ⟨hy0, hyS⟩, rfl⟩ hw
    have hyP : y ∈ P.side := show 0 ≤ P.height y from le_of_lt hy0
    have hnA : ∀ b, ι y ∉ A b := fun b h => by
      obtain ⟨z, hz, hzy⟩ := hAE b h
      obtain rfl := hinj (hEU hz.1) (hPU hyP) hzy
      exact (show 0 < P.height z from hy0).ne' hz.1
    obtain ⟨_ | ⟨b, _ | _⟩, hk⟩ := hcover _ hw
    · obtain ⟨z, hz, hzy⟩ := hk
      exact hyS (hinj (hSU hz) (hPU hyP) hzy ▸ hz)
    · exact hnA b hk
    · exact hnA b (hDA b ⟨hk, mem_image_of_mem ι hyP⟩)
  -- it comes from both sides
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let ec' : sphere (0 : E3) 1 × ℝ → M := fun p =>
    if h : p.2 ∈ Ioo (-1 : ℝ) 1 then ec (p.1, ⟨p.2, h⟩) else ec (p.1, ⟨0, by simp⟩)
  have hec' : ∀ u (t : Ioo (-1 : ℝ) 1), ec' (u, t) = ec (u, t) := fun u t => dif_pos t.2
  have himg : ec' '' (univ ×ˢ Ioo (-1) 1) = range ec := by
    refine subset_antisymm ?_ (range_subset_iff.2 fun p => ⟨(p.1, p.2), ⟨trivial, p.2.2⟩,
      hec' _ _⟩)
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(u, ⟨t, ht⟩), (hec' u ⟨t, ht⟩).symm⟩
  obtain ⟨σ₀, hσ₀, hout, hin⟩ := exists_sides_of_ball (c := ec') one_pos
    (continuousOn_iff_continuous_domRestrict.2
      ((hec.continuous.comp (f := fun p : (univ : Set (sphere (0 : E3) 1)) ×ˢ Ioo (-1 : ℝ) 1 =>
        ((p.1.1, ⟨p.1.2, p.2.2⟩) : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1)) (by fun_prop)).congr
        fun p => (hec' p.1.1 ⟨p.1.2, p.2.2⟩).symm))
    (fun p hp q hq hpq => by
      rw [show p = (p.1, ((⟨p.2, hp.2⟩ : Ioo (-1 : ℝ) 1) : ℝ)) from rfl,
        show q = (q.1, ((⟨q.2, hq.2⟩ : Ioo (-1 : ℝ) 1) : ℝ)) from rfl, hec', hec'] at hpq
      have := Prod.ext_iff.1 (hec.injective hpq)
      exact Prod.ext this.1 (congrArg Subtype.val this.2))
    (himg ▸ hec.isOpen_range) hf
    (hfS.trans (congrArg range (funext fun u => (hec' u ⟨0, by simp⟩).symm)))
  -- an inner point of the sheet
  set y₀ := a (1, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hy₀ : y₀ ∈ P.sheet φ := haS _
  have hy₀h : 0 < P.height y₀ := hy₀.1.lt_of_ne fun h => by
    rcases hrim.le (show y₀ ∈ P.rim φ from ⟨h.symm, hy₀.2⟩) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      simpa using congrArg (fun q : Circle × unitInterval => (q.2 : ℝ)) (ha.injective hu)
  obtain ⟨u₀, hu₀⟩ : ∃ u, (hom.symm u : M) = ι y₀ :=
    ⟨hom ⟨ι y₀, hKS none (mem_image_of_mem ι hy₀)⟩, by simp⟩
  have hmon := hmono none u₀ (hu₀ ▸ mem_image_of_mem ι hy₀)
  have hV : IsOpen (ι '' (U ∩ {y | 0 < P.height y})) := isOpen_image_of_domRestrict hιe
    (hU.inter (isOpen_lt continuous_const P.continuous_height)) inter_subset_left
  have hev : ∀ᶠ t : Ioo (-1 : ℝ) 1 in 𝓝 ⟨0, by simp⟩,
      ec (u₀, t) ∈ ι '' (U ∩ {y | 0 < P.height y}) :=
    (hec.continuous.comp (Continuous.prodMk_right u₀)).continuousAt.eventually_mem
      (hV.mem_nhds (by
        rw [comp_apply, hec0, hu₀]
        exact ⟨y₀, ⟨hSU hy₀, hy₀h⟩, rfl⟩))
  obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ t : Ioo (-1 : ℝ) 1, |(t : ℝ)| < δ → (t : ℝ) ≠ 0 → ec (u₀, t) ∈ T₀ := by
    intro t ht ht0
    obtain ⟨z, ⟨hzU, hz⟩, hzt⟩ := hδV (y := t) (by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero]; exact ht)
    refine ⟨z, ⟨hz, fun hzS => ?_⟩, hzt⟩
    have h0 : G none (ec (u₀, t)) = G none (ec (u₀, ⟨0, by simp⟩)) := by
      rw [hvan none _ (hzt ▸ mem_image_of_mem ι hzS), hec0, hu₀,
        hvan none _ (mem_image_of_mem ι hy₀)]
    exact ht0 (congrArg Subtype.val (hmon.injective h0))
  set t₀ := min δ 1 / 2
  have ht₀ : 0 < t₀ ∧ t₀ < 1 ∧ t₀ < δ :=
    ⟨by positivity, by simp only [t₀]; linarith [min_le_right δ 1],
      by simp only [t₀]; linarith [min_le_left δ 1]⟩
  have hσσ : σ₀ * σ₀ = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hσt : |σ₀ * t₀| = t₀ ∧ |-(σ₀ * t₀)| = t₀ := by
    rcases hσ₀ with rfl | rfl <;> simp [abs_of_pos ht₀.1]
  obtain ⟨t, ht⟩ : ∃ t : Ioo (-1 : ℝ) 1, (t : ℝ) = σ₀ * t₀ :=
    ⟨⟨σ₀ * t₀, abs_lt.1 (hσt.1.trans_lt ht₀.2.1)⟩, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t : Ioo (-1 : ℝ) 1, (t : ℝ) = -(σ₀ * t₀) :=
    ⟨⟨-(σ₀ * t₀), abs_lt.1 (hσt.2.trans_lt ht₀.2.1)⟩, rfl⟩
  have hne : ∀ t : Ioo (-1 : ℝ) 1, |(t : ℝ)| = t₀ → ec (u₀, t) ∈ T₀ := fun t h =>
    hmem t (h.trans_lt ht₀.2.2) (fun h0 => by rw [h0, abs_zero] at h; linarith [ht₀.1])
  have hoff : ec (u₀, t) ∉ range f := hec' u₀ t ▸ hout u₀ t (abs_lt.2 t.2) (by
    rw [ht, ← mul_assoc, hσσ]; linarith [ht₀.1])
  have hon : ec (u₀, t') ∈ range f := hec' u₀ t' ▸ hin u₀ t' (abs_lt.2 t'.2) (by
    rw [ht', mul_neg, ← mul_assoc, hσσ]; linarith [ht₀.1])
  have hsub : T₀ ⊆ (range f \ f '' {p | ‖(p : E3)‖ = 1}) ∪ (range f)ᶜ := fun w hw =>
    (em (w ∈ range f)).imp (fun h => ⟨h, hfSg ▸ hT₀S w hw⟩) id
  rcases hT₀.subset_or_subset (isOpen_range_sdiff_of_ball hf)
    (isCompact_range hf.continuous).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left sdiff_subset) hsub with h | h
  · exact hoff (h (hne t (ht ▸ hσt.1))).1
  · exact h (hne t' (ht' ▸ hσt.2)) hon

/-- The claim holds when both circles of a product annulus are parallel to filled sutures. -/
theorem claim_of_parallel_annulus (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (hφ : IsProductAnnulus P φ)
    (hpar : ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x) : Claim γ P :=
  fun ι Q hQ _ => absurd hQ (not_isFilling_of_parallel_annulus hM o hφ hpar ι Q)

end Canon.Sutured

end
