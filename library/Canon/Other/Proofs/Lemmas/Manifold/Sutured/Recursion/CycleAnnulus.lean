import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Cycle
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Lift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Step
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Topology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.FreeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition

/-!
# The annulus of a cycle of bands

The bands of a cycle, each with its sign, make one sheet off the filled sutures, with a class that
vanishes on them. Blended to minus one at the sutures its sheet is a cyclic chain of discs, the
trimmed bands and strips over the arcs between their crossings: so an annulus from `R₋` to `R₊`.

## Main results

* `Canon.Sutured.IsBandCycle.exists_annulus`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.IsBandCycle

variable {O : Set SphereThree} {P : Piece SphereThree} {F : Frame O P}
  {ψ : Set SphereThree → SphereThree → ℂ} {k : ℕ} {D : Fin (k + 1) → Set SphereThree}
  {a b : Fin (k + 1) → SphereThree} {n : Fin (k + 1) → ℤ}

/-- The part of the suture of the corner after a band where the angle is at least one half. -/
private def arc (P : Piece SphereThree) (a : Fin (k + 1) → SphereThree) (L : SphereThree → ℝ)
    (i : Fin (k + 1)) : Set SphereThree :=
  {z ∈ connectedComponentIn P.filled (a (i + 1)) | 1 / 2 ≤ L z}

/-- The sheet of the bands and its blend. -/
private theorem exists_blend (h : IsBandCycle F ψ D a b n) :
    ∃ (Q : Piece SphereThree) (φ₁ φ : SphereThree → ℂ) (π : SphereThree → SphereThree)
      (L ρ : SphereThree → ℝ) (U : SphereThree → Set SphereThree),
      Q.height = P.height ∧ Q.IsSheet φ₁ ∧ P.sheet φ₁ = ⋃ i, D i ∧
      P.IsCycleBlend φ₁ φ π L ρ (range a ∪ range b) U ∧
      range a ∪ range b = {p ∈ P.filled | L p = 1 / 2} ∧
      (∀ i, IsCompact (arc P a L i) ∧ ContractibleSpace (arc P a L i)) ∧
      ⋃ i, arc P a L i = {p ∈ P.filled | 1 / 2 ≤ L p} ∧
      (∀ p ∈ range a ∪ range b, IsOpen (U p) ∧ p ∈ U p) ∧
      (range a ∪ range b).PairwiseDisjoint U ∧
      (∀ p ∈ range a ∪ range b, ∀ j, ∀ x ∈ U p, x ∈ D j → p ∈ D j) ∧
      ¬ IsNullSheet P φ := by
  classical
  set X := range a ∪ range b with hXdef
  have hXfin : X.Finite := (finite_range a).union (finite_range b)
  have hsh : ∀ i, P.sheet (ψ (D i)) = D i := fun i => by
    obtain ⟨Q, hQ, -, -, hD⟩ := h.isSheet i
    refine Eq.trans ?_ hD
    simp only [Piece.sheet, hQ]
  obtain ⟨Q, φ₁, hQh, hQs, hφ₁, hsheet, hl₁, U₀, hU₀, hsU, hn⟩ :=
    P.exists_unionSheet (fun i => ψ (D i)) n h.unit
      (fun i => (h.isSheet i).imp fun _ hQ => ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩)
      fun i j hij => by rw [hsh, hsh]; exact h.disjoint hij
  simp only [hsh] at hsheet
  have hfs : P.filled ⊆ P.side := fun x hx => (P.filled_subset hx).1.ge
  have hXf : X ⊆ P.filled := union_subset (range_subset_iff.2 fun i => (h.left_mem i).2)
    (range_subset_iff.2 fun i => (h.right_mem i).2)
  have hsX : P.sutures ∩ P.sheet φ₁ = X := by
    ext x
    rw [h.mem_crossings_iff, hsheet, mem_inter_iff, mem_iUnion]
  have hfX : P.filled ∩ P.sheet φ₁ = X := by
    refine Subset.antisymm (fun x hx => hsX.le ⟨P.filled_subset hx.1, hx.2⟩) fun x hx => ?_
    exact ⟨hXf hx, (hsX.ge hx).2⟩
  have hcomp : ∀ x, connectedComponentIn P.filled x ∩ P.sheet φ₁ =
      connectedComponentIn P.filled x ∩ X := fun x => by
    rw [← hfX, ← inter_assoc, inter_eq_left.2 (connectedComponentIn_subset P.filled x)]
  -- each crossing's suture has the crossings of a corner
  have hcorner : ∀ x ∈ X, ∃ i, x ∈ connectedComponentIn P.filled (a (i + 1)) := fun x hx => by
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨i - 1, by rw [sub_add_cancel]; exact mem_connectedComponentIn (h.left_mem i).2⟩,
      ⟨i, h.corner i⟩]
  obtain ⟨L, W, hL, hW, -, hfW, hLe, hrange, hhalf, hge, htr, harc⟩ :=
    Piece.exists_centredAngle hQh hQs hφ₁ hU₀ hsU hn
      ((h.cancel.mul (hl₁.mono hfs)).congr fun x _ => by
        simp only [mul_left_comm, mul_inv_cancel, mul_one]) (by
      rw [hfX]
      intro x hx
      obtain ⟨i, hi⟩ := hcorner x hx
      rw [hcomp, ← connectedComponentIn_eq hi, h.component_inter_crossings]
      rcases (h.component_inter_crossings i).le ⟨hi, hx⟩ with rfl | rfl
      exacts [⟨_, h.left_ne_right _ _, rfl⟩, ⟨_, (h.left_ne_right _ _).symm, pair_comm _ _⟩])
  obtain ⟨U, hU, hUd⟩ := hXfin.t2_separation
  let U' : SphereThree → Set SphereThree := fun p => U p ∩ (⋃ j ∈ {j | p ∉ D j}, D j)ᶜ
  have hU' : ∀ p ∈ X, IsOpen (U' p) ∧ p ∈ U' p := fun p hp =>
    ⟨(hU p).2.inter ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (F.isCompact_of_mem_discs (h.mem_discs j)).isClosed).isOpen_compl,
      (hU p).1, fun hp' => by
        obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp'
        exact hj hpj⟩
  obtain ⟨π, e, ε, V, hT⟩ := P.exists_filledTube
  obtain ⟨w, ρ, μ, A, hR⟩ := Piece.exists_angleRadius hT hL hW hfW hrange
    (fun p hp h12 => hfX.le ⟨hp, (hhalf p hp).1 h12⟩) hXf
    (fun p hp => htr p (hfX.ge hp)) hU'
  obtain ⟨φ, hB⟩ := Piece.exists_cycleBlend hQh hφ₁ hsU hn (hsX.le.trans hXf) hT hL hLe hR
  refine ⟨Q, φ₁, φ, π, L, ρ, U', hQh, hφ₁, hsheet, hB, ?_, fun i => ?_, ?_, hU',
    hUd.mono_on fun p _ => inter_subset_left, fun p _ j x hx hxj => ?_, fun hnull => ?_⟩
  · ext p
    exact ⟨fun hp => ⟨hXf hp, (hhalf p (hXf hp)).2 (hfX.ge hp).2⟩,
      fun hp => hfX.le ⟨hp.1, (hhalf p hp.1).1 hp.2⟩⟩
  · obtain ⟨γ, hγ, hγi, -, -, him⟩ := harc (a (i + 1)) (h.left_mem _).2 (b i)
      (h.left_ne_right _ _).symm (by rw [hcomp, h.component_inter_crossings, pair_comm])
    rw [show arc P a L i = γ '' Icc 0 1 from him.symm]
    refine ⟨isCompact_Icc.image hγ, ?_⟩
    have : CompactSpace ↥(Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : ContractibleSpace ↥(Icc (0 : ℝ) 1) :=
      (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 zero_le_one)
    exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn γ _ hγi)
      ((hγ.comp continuous_subtype_val).subtype_mk _)).symm.contractibleSpace
  · refine Subset.antisymm
      (iUnion_subset fun i z hz => ⟨connectedComponentIn_subset _ _ hz.1, hz.2⟩) fun p hp => ?_
    obtain ⟨y, hy⟩ := hge p hp.1 hp.2
    obtain ⟨i, hi⟩ := hcorner y ((hcomp p).le hy).2
    refine mem_iUnion.2 ⟨i, ?_, hp.2⟩
    rw [connectedComponentIn_eq hi, ← connectedComponentIn_eq hy.1]
    exact mem_connectedComponentIn hp.1
  · by_contra hp
    exact hx.2 (mem_iUnion₂.2 ⟨j, hp, hxj⟩)
  · refine h.not_lift ((((hB.isSheet.isNullSheet_iff.1 hnull).mul (hB.lift.zpow (-1))).mul
      (hl₁.zpow (-1))).congr fun x _ => ?_)
    simp [mul_left_comm, mul_comm]

/-- A band beyond radius four is contractible. -/
private theorem contractibleSpace_outer (h : IsBandCycle F ψ D a b n) {Q : Piece SphereThree}
    {φ₁ φ : SphereThree → ℂ} {π : SphereThree → SphereThree} {L ρ : SphereThree → ℝ}
    {U : SphereThree → Set SphereThree} (hQh : Q.height = P.height) (hφ₁ : Q.IsSheet φ₁)
    (hsheet : P.sheet φ₁ = ⋃ i, D i)
    (hB : P.IsCycleBlend φ₁ φ π L ρ (range a ∪ range b) U) (i : Fin (k + 1)) :
    ContractibleSpace ↥(D i ∩ {x | 4 ≤ ρ x}) := by
  obtain ⟨g, hg, hgi, hgD, hge⟩ := F.exists_param_freeDisc (h.mem_freeDiscs i)
  have hDs : D i ⊆ P.sheet φ₁ := hsheet ▸ subset_iUnion D i
  have hW : IsOpen ({y | 0 < (φ₁ y).re} ∩ (⋃ j ∈ {j | j ≠ i}, D j)ᶜ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ₁.contMDiff.continuous)).inter
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (F.isCompact_of_mem_discs (h.mem_discs j)).isClosed).isOpen_compl
  refine contractibleSpace_inter_ge (G := fun y => (φ₁ y).im) (h := P.height) four_pos
    hB.contMDiff (Complex.imCLM.contDiff.contMDiff.comp hφ₁.contMDiff)
    P.isCompactSide.contMDiff hW hg hgi hgD (fun w hw => ?_) (fun x hx _ => ?_)
    (fun y hy _ => ⟨fun hyD => ⟨(hDs hyD).1, by simp [(hDs hyD).2]⟩, fun hy' => ?_⟩)
    fun x hx => hB.transverse_start x (hDs hx)
  · have hwD : g w ∈ D i := hgD ▸ mem_image_of_mem g (ball_subset_closedBall hw)
    refine hB.pos _ (hDs hwD).1 fun hf => ?_
    obtain ⟨v, hv, hvw⟩ := hge.le ⟨hwD, (P.filled_subset hf).1⟩
    rw [hgi (sphere_subset_closedBall hv) (ball_subset_closedBall hw) hvw] at hv
    exact (mem_ball.1 hw).ne (mem_sphere.1 hv)
  · refine ⟨show 0 < (φ₁ x).re by simp [(hDs hx).2], fun hx' => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
    exact hj (h.eq_of_mem hxj hx)
  · have hys : y ∈ P.sheet φ₁ :=
      ⟨hy'.1, hφ₁.eq_one_of_im_eq_zero (by rw [hQh]; exact hy'.1) hy'.2 (le_of_lt hy.1)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsheet.le hys)
    by_contra hyi
    exact hy.2 (mem_iUnion₂.2 ⟨j, fun e => hyi (e ▸ hj), hj⟩)

/-- The sheet of the blend is connected. -/
private theorem isConnected_sheet (h : IsBandCycle F ψ D a b n)
    {φ₁ φ : SphereThree → ℂ} {π : SphereThree → SphereThree} {L ρ : SphereThree → ℝ}
    {U : SphereThree → Set SphereThree} (hsheet : P.sheet φ₁ = ⋃ i, D i)
    (hB : P.IsCycleBlend φ₁ φ π L ρ (range a ∪ range b) U)
    (hX : range a ∪ range b = {p ∈ P.filled | L p = 1 / 2})
    (harc : ∀ i, IsCompact (arc P a L i) ∧ ContractibleSpace (arc P a L i))
    (hU : ∀ p ∈ range a ∪ range b, IsOpen (U p) ∧ p ∈ U p)
    (hUd : (range a ∪ range b).PairwiseDisjoint U)
    (hUD : ∀ p ∈ range a ∪ range b, ∀ j, ∀ x ∈ U p, x ∈ D j → p ∈ D j)
    (hAU : ⋃ i, arc P a L i = {p ∈ P.filled | 1 / 2 ≤ L p})
    (hC : ∀ i, ContractibleSpace ↥(D i ∩ {x | 4 ≤ ρ x})) : IsConnected (P.sheet φ) := by
  obtain ⟨Γ, hΓ, h0, hfix, hin, h1⟩ := hB.exists_retraction
  set S := P.sheet φ
  set X := range a ∪ range b
  have hCS : ∀ i, D i ∩ {x | 4 ≤ ρ x} ⊆ S := fun i x hx =>
    (hB.sheet_inter_outer.ge ⟨hsheet.ge (mem_iUnion.2 ⟨i, hx.1⟩), hx.2⟩).1
  have hne : ∀ i, (D i ∩ {x | 4 ≤ ρ x}).Nonempty := fun i =>
    have := hC i
    let x : ↥(D i ∩ {x | 4 ≤ ρ x}) := Classical.arbitrary _
    ⟨x, x.2⟩
  choose c hc using hne
  have hjoinC : ∀ i, ∀ x ∈ D i ∩ {x | 4 ≤ ρ x}, x ∈ connectedComponentIn S (c i) := fun i x hx =>
    have := hC i
    (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn (hc i)
      (hCS i) hx
  have hmove : ∀ x ∈ S, 2 ≤ ρ x → Γ (1, x) ∈ connectedComponentIn S x := fun x hx h2 =>
    (isPreconnected_Icc.image (fun t => Γ (t, x))
      (hΓ.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, h0 x⟩
      (show _ ⊆ S by rintro _ ⟨t, ht, rfl⟩; exact (hin x hx h2 t ht).1)
      ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have houter : ∀ x ∈ S, 2 ≤ ρ x → ∃ j, Γ (1, x) ∈ D j ∧
      x ∈ connectedComponentIn S (c j) := fun x hx h2 => by
    obtain ⟨h3, -, -⟩ := hin x hx h2 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsheet.le (hB.sheet_inter_outer.le ⟨h3, h1 x hx h2⟩).1)
    refine ⟨j, hj, ?_⟩
    rw [connectedComponentIn_eq (hjoinC j _ ⟨hj, h1 x hx h2⟩),
      ← connectedComponentIn_eq (hmove x hx h2)]
    exact mem_connectedComponentIn hx
  -- a seam point lies with the band of its crossing
  have hseam : ∀ i, ∀ p ∈ X, p ∈ D i → ∀ x ∈ S, ρ x = 2 → π x = p →
      x ∈ connectedComponentIn S (c i) := fun i p hp hpi x hx h2 hπ => by
    obtain ⟨j, hj, hxj⟩ := houter x hx h2.ge
    have hnear : (fun t => Γ (t, x)) '' Icc (0 : ℝ) 1 ⊆ U p ∪ ⋃ q ∈ X \ {p}, U q := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨h3, h4, h5⟩ := hin x hx h2.ge t ht
      obtain ⟨q, hq, hyq, -⟩ := hB.near _
        (.inl ⟨h3, h4, h5.trans (by rw [h2]; norm_num)⟩)
      by_cases hqp : q = p
      · exact .inl (hqp ▸ hyq)
      · exact .inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, hyq⟩)
    obtain ⟨q, hq, hxq, hπq⟩ := hB.near x (.inl ⟨hx, h2.ge, by rw [h2]; norm_num⟩)
    obtain rfl : q = p := by_contra fun hqp => (hUd hq hp hqp).le_bot
      ⟨hπq, hπ.symm ▸ (hU p hp).2⟩
    have hall := (isPreconnected_Icc.image (fun t => Γ (t, x))
      (hΓ.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_left_of_subset_union
      (hU q hq).1 (isOpen_biUnion fun r hr => (hU r hr.1).1)
      (disjoint_iUnion₂_right.2 fun r hr => hUd hq hr.1 (Ne.symm hr.2))
      hnear ⟨x, ⟨0, left_mem_Icc.2 zero_le_one, h0 x⟩, hxq⟩
    rwa [h.eq_of_mem (hUD q hq j _ (hall ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩) hj) hpi] at hxj
  -- the strip over an arc joins the bands at its ends
  let slab : Fin (k + 1) → Set SphereThree := fun i =>
    {x ∈ S | ρ x ≤ 2 ∧ π x ∈ arc P a L i}
  have hslab : ∀ i, IsPreconnected (slab i) := fun i => by
    obtain ⟨e⟩ := hB.slice (arc P a L i) (hAU ▸ subset_iUnion _ i) (harc i).1.isClosed
    have := (harc i).2
    have : ContractibleSpace ↥(Icc (-1 : ℝ) 1) :=
      (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
    have : ContractibleSpace ↥(slab i) := e.contractibleSpace
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hend : ∀ i, ∀ p ∈ X, p ∈ arc P a L i → ∃ x ∈ slab i, ρ x = 2 ∧ π x = p :=
    fun i p hp hpi => by
    obtain ⟨hpf, hL⟩ := hX.le hp
    obtain ⟨x, hx, hπ, -⟩ := hB.ends p hpf hL.ge 1 (abs_one)
    have hxS : x ∈ S := ⟨hx.1.ge, hx.2⟩
    rcases le_or_gt (ρ x) 2 with h2 | h2
    · exact ⟨x, ⟨hxS, h2, hπ.symm ▸ hpi⟩, (hB.inner x hxS h2).2.2.2 (by rw [hπ, hL]), hπ⟩
    · obtain ⟨e⟩ := hB.slice {p} (singleton_subset_iff.2 ⟨hpf, hL.ge⟩) isClosed_singleton
      obtain ⟨y, hy1, hy2, hy3⟩ := e.symm (⟨p, rfl⟩, ⟨0, by norm_num⟩)
      rw [mem_singleton_iff] at hy3
      exact ⟨y, ⟨hy1, hy2, hy3.symm ▸ hpi⟩, (hB.inner y hy1 hy2).2.2.2 (by rw [hy3, hL]), hy3⟩
  have hstrip : ∀ i, ∀ x ∈ slab i, x ∈ connectedComponentIn S (c i) ∧
      x ∈ connectedComponentIn S (c (i + 1)) := fun i x hx => by
    have harcmem : ∀ p ∈ X, p ∈ connectedComponentIn P.filled (a (i + 1)) → p ∈ arc P a L i :=
      fun p hp hpc => ⟨hpc, (hX.le hp).2.ge⟩
    have hboth : ∀ j, ∀ p ∈ X, p ∈ D j → p ∈ connectedComponentIn P.filled (a (i + 1)) →
        x ∈ connectedComponentIn S (c j) := fun j p hp hpj hpc => by
      obtain ⟨y, hy, hy2, hπ⟩ := hend i p hp (harcmem p hp hpc)
      rw [connectedComponentIn_eq (hseam j p hp hpj y hy.1 hy2 hπ)]
      exact (hslab i).subset_connectedComponentIn hy (sep_subset _ _) hx
    exact ⟨hboth i (b i) (.inr ⟨i, rfl⟩) (h.right_mem i).1 (h.corner i),
      hboth (i + 1) (a (i + 1)) (.inl ⟨_, rfl⟩) (h.left_mem _).1
        (mem_connectedComponentIn (h.left_mem _).2)⟩
  have hstep : ∀ i, connectedComponentIn S (c (i + 1)) = connectedComponentIn S (c i) := fun i => by
    obtain ⟨x, hx, -⟩ := hend i (b i) (.inr ⟨i, rfl⟩) ⟨h.corner i, (hX.le (.inr ⟨i, rfl⟩)).2.ge⟩
    obtain ⟨h3, h4⟩ := hstrip i x hx
    exact (connectedComponentIn_eq h4).trans (connectedComponentIn_eq h3).symm
  have hall : ∀ i, connectedComponentIn S (c i) = connectedComponentIn S (c 0) := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← Fin.coeSucc_eq_succ, hstep]; exact ih
  have hsub : S ⊆ connectedComponentIn S (c 0) := fun x hx => by
    rcases le_total (ρ x) 2 with h2 | h2
    · obtain ⟨hπf, hL, -⟩ := hB.inner x hx h2
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU.ge ⟨hπf, hL⟩)
      exact hall i ▸ (hstrip i x ⟨hx, h2, hi⟩).1
    · obtain ⟨j, -, hj⟩ := houter x hx h2
      exact hall j ▸ hj
  rw [← Subset.antisymm (connectedComponentIn_subset S (c 0)) hsub]
  exact isConnected_connectedComponentIn_iff.2 (hCS 0 (hc 0))

/-- A cycle of bands gives an annulus from `R₋` to `R₊`, off the sutures, with a map that is minus
one near the filled sutures and a class that is not zero. -/
theorem exists_annulus (h : IsBandCycle F ψ D a b n) :
    ∃ φ : SphereThree → ℂ, P.IsSheet φ ∧ IsConnected (P.sheet φ) ∧ ¬ IsNullSheet P φ ∧
      Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1) ∧ Disjoint (P.rim φ) P.sutures ∧
      (P.rim φ ∩ P.rPlus).Nonempty ∧ (P.rim φ ∩ P.rMinus).Nonempty ∧
      ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1 := by
  obtain ⟨Q, φ₁, φ, π, L, ρ, U, hQh, hφ₁, hsheet, hB, hX, harc, hAU, hU, hUd, hUD, hnull⟩ :=
    h.exists_blend
  have hC := h.contractibleSpace_outer hQh hφ₁ hsheet hB
  have hconn := h.isConnected_sheet hsheet hB hX harc hU hUd hUD hAU hC
  have hA : Pairwise (Disjoint on arc P a L) := fun i j hij => disjoint_left.2 fun z hi hj =>
    hij (add_right_cancel (b := 1) (h.distinct
      ((connectedComponentIn_eq hi.1).trans (connectedComponentIn_eq hj.1).symm)))
  have hχ : HasEulerChar (P.sheet φ) 0 := by
    have key := hB.hasEulerChar_sheet hX ((finite_range a).union (finite_range b))
      (C := fun i => D i ∩ {x | 4 ≤ ρ x})
      (fun i => (F.isCompact_of_mem_discs (h.mem_discs i)).inter_right
        (isClosed_le continuous_const hB.contMDiff.continuous))
      (fun i j hij => (h.disjoint hij).mono inter_subset_left inter_subset_left) hC
      (by rw [hsheet, iUnion_inter]) (fun i => (harc i).1) hA (fun i => (harc i).2) hAU
    rw [h.ncard_crossings, Fintype.card_fin] at key
    convert key using 2
    push_cast
    ring
  obtain ⟨xp, hxp, -, hsp⟩ := hB.ends (a 0) (h.left_mem 0).2 (hX.le (.inl ⟨0, rfl⟩)).2.ge 1 abs_one
  obtain ⟨xm, hxm, -, hsm⟩ := hB.ends (a 0) (h.left_mem 0).2 (hX.le (.inl ⟨0, rfl⟩)).2.ge (-1)
    (by simp)
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hB.isSheet.contMDiff
  have htr : ∀ x ∈ P.sheet φ, P.height x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, P.height y)) x) :=
    fun x hx h0 => surjective_mfderiv_swap_pair (him.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) (hB.isSheet.transverse x h0 hx.2)
  have hO : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hB.isSheet.contMDiff.continuous)
  have hreg : ∀ x ∈ P.sheet φ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 :=
    fun x hx => hB.isSheet.regular x hx.1 hx.2
  obtain ⟨-, hbd⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide him hO hB.sheet_eq
    hB.isSheet.isCompact_sheet hreg htr
  have hor := isOrientableManifold_levelPart (isOrientableManifold_sphere (n := 3)) P.isCompactSide
    him hO hB.sheet_eq hB.isSheet.isCompact_sheet hreg htr hconn.nonempty
  have := isCompact_iff_compactSpace.1 hB.isSheet.isCompact_sheet
  have := Subtype.connectedSpace hconn
  obtain ⟨g, m, hgm, -, -⟩ := hor.exists_isSurfaceOfType ⟨xp, hxp.1.ge, hxp.2⟩
  obtain ⟨σ⟩ := hgm.boundaryComponents
  have hzb : (⟨xp, hxp.1.ge, hxp.2⟩ : P.sheet φ) ∈ manifoldBoundary 2 (P.sheet φ) := by
    rw [hbd]; exact hxp.1
  have hm : 0 < m := Fin.pos (σ (ConnectedComponents.mk ⟨_, hzb⟩))
  have he := (hgm.hasEulerChar hm).unique hχ
  simp only [surfaceEulerChar] at he
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ m = 2 := by omega
  obtain ⟨e⟩ := hgm.nonempty_homeomorph_annulus
  exact ⟨φ, hB.isSheet, hconn, hnull, ⟨e.symm⟩, hB.disjoint,
    ⟨xp, hxp, hxp.1, (one_mul (P.sign xp) ▸ hsp).le⟩,
    ⟨xm, hxm, hxm.1, (neg_pos.1 (by simpa using hsm)).le⟩, hB.eventually_neg_one⟩

end Canon.Sutured.IsBandCycle

end
