/-
The intersection number with a pushoff does not change when a map is changed in a small ball.
-/
import Canon.Lemmas.Analysis.JacobianDegreeCount
import Canon.Lemmas.Manifold.TubeIntersection.Sheets
import Canon.Lemmas.Manifold.TubeIntersection.Sign

/-!
# Intersections with a pushoff in one ball

Let `G : B × EA → N` be a local diffeomorphism.  The pairs of `f` and a pushoff `G (·, v)` which
lie over a parametrised ball with image in a small open set are the preimages of `v` under the
fibre coordinates of finitely many sheets of `G`, so their signed count is a sum of signed counts
of preimages.  In particular changing `f` on a compact part of the ball does not change the
intersection number, as long as both maps stay transverse to the pushoff.

## Main results

* `Manifold.finsum_intersectionSign_pushoff_eq_sum`: the count over a ball.
* `Manifold.intersectionNumber_pushoff_eq_of_eqOn_compl`: a change inside a ball.
-/

open Set Filter Module Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f f' : A → N} {g : B → N} {G : B × EA → N} {a : A} {b : B} {v : EA}

omit [FiniteDimensional ℝ EN] in
/-- The sign of a pair depends on the first map only near the point. -/
theorem intersectionSign_congr_of_eventuallyEq (h : f =ᶠ[𝓝 a] f') :
    intersectionSign oA oB oN f g a b = intersectionSign oA oB oN f' g a b := by
  have h1 : sumDeriv IA IB IN f g a b = sumDeriv IA IB IN f' g a b := by
    unfold sumDeriv
    rw [h.mfderiv_eq]
  unfold intersectionSign
  by_cases hc : f a = g b ∧ Bijective (sumDeriv IA IB IN f g a b)
  · have hc' : f' a = g b ∧ Bijective (sumDeriv IA IB IN f' g a b) :=
      ⟨h.eq_of_nhds ▸ hc.1, h1 ▸ hc.2⟩
    have he : LinearEquiv.ofBijective _ hc.2 = LinearEquiv.ofBijective _ hc'.2 :=
      LinearEquiv.ext fun p => LinearMap.congr_fun h1 p
    rw [dif_pos hc, dif_pos hc']
    classical
    exact congrArg₂ (fun e z => if _root_.Orientation.congr e (_root_.Orientation.prod
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
      (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun z) then (1 : ℤ) else -1)
      he h.eq_of_nhds
  · rw [dif_neg hc, dif_neg fun hc' => hc ⟨h.eq_of_nhds ▸ hc'.1, h1 ▸ hc'.2⟩]

omit [FiniteDimensional ℝ EN] in
/-- The intersection number is the sum of the signs over the pairs with one image. -/
theorem intersectionNumber_eq_finsum_mem (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (f : A → N) (g : B → N) :
    intersectionNumber oA oB oN f g =
      ∑ᶠ p ∈ {p : A × B | f p.1 = g p.2}, intersectionSign oA oB oN f g p.1 p.2 :=
  by
    rw [finsum_mem_def]
    refine finsum_congr fun p => ?_
    by_cases h : f p.1 = g p.2
    · rw [Set.indicator_of_mem (show p ∈ {p : A × B | f p.1 = g p.2} from h)]
    · rw [Set.indicator_of_notMem (show p ∉ {p : A × B | f p.1 = g p.2} from h),
        intersectionSign_of_ne h]

omit [IsManifold IA ∞ A] [IsManifold IB ∞ B] [IsManifold IN ∞ N] in
/-- Transverse maps of class `C¹` meet in finitely many pairs of a compact set. -/
theorem Transverse.finite_inter_of_isCompact [IA.Boundaryless] [IB.Boundaryless] [T2Space N]
    (hf : ContMDiff IA IN 1 f) (hg : ContMDiff IB IN 1 g) (h : Transverse IA IB IN f g)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {C : Set (A × B)} (hC : IsCompact C) :
    (C ∩ {p | f p.1 = g p.2}).Finite := by
  have hclosed : IsClosed {p : A × B | f p.1 = g p.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  choose! W hW hWeq using fun (p : A × B) (hp : f p.1 = g p.2) =>
    h.exists_mem_nhds_forall_eq hf hg hdim hp
  obtain ⟨t, htC, ht⟩ := (hC.inter_right hclosed).elim_nhds_subcover W fun p hp => hW p hp.2
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  rw [hWeq p (htC p hp).2 q hqp hq.2]
  exact hp

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A pushoff of a tube is smooth. -/
theorem contMDiff_pushoff (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (v : EA) :
    ContMDiff IB IN ∞ fun b => G (b, v) :=
  hG.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A tube has the dimension of its target. -/
theorem finrank_add_finrank_of_tube (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (b : B) :
    finrank ℝ EA + finrank ℝ EB = finrank ℝ EN := by
  rw [add_comm, ← finrank_prod]
  exact (hG.mfderivToContinuousLinearEquiv (by simp) (b, (0 : EA))).toLinearEquiv.finrank_eq

section Ball

variable {ψ : EA → A} {P : Finset (B × EA)} {s : B × EA → N → B × EA}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The fibre coordinate of a sheet is smooth. -/
theorem contDiffOn_fibre {U : Set EA} {O : Set N} {t : N → B × EA}
    (ht : ContMDiffOn IN (IB.prod 𝓘(ℝ, EA)) ∞ t O) (hf : ContMDiff IA IN ∞ f)
    (hψ : ContMDiffOn 𝓘(ℝ, EA) IA ∞ ψ U) (hO : MapsTo (fun x => f (ψ x)) U O) :
    ContDiffOn ℝ ∞ (fun x => (t (f (ψ x))).2) U :=
  contMDiffOn_iff_contDiffOn.1
    (contMDiff_snd.comp_contMDiffOn (ht.comp (hf.comp_contMDiffOn hψ) hO))

/-- **The count over a ball**: the pairs over a connected parametrised open set with image in an
open set with sheets are the preimages of `v` under the fibre coordinates. -/
theorem finsum_intersectionSign_pushoff_eq_sum
    (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (hf : ContMDiff IA IN ∞ f)
    {U : Set EA} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hψ : ContMDiffOn 𝓘(ℝ, EA) IA ∞ ψ U) (hψi : InjOn ψ U)
    (hψb : ∀ x ∈ U, Bijective (mfderiv 𝓘(ℝ, EA) IA ψ x))
    {O : Set N} (hOo : IsOpen O) (hO : MapsTo (fun x => f (ψ x)) U O)
    (hs : ∀ q ∈ P, ContMDiffOn IN (IB.prod 𝓘(ℝ, EA)) ∞ (s q) O)
    (hGs : ∀ q ∈ P, ∀ z ∈ O, G (s q z) = z)
    (hinj : ∀ z ∈ O, ∀ q ∈ P, ∀ q' ∈ P, s q z = s q' z → q = q')
    (hcover : ∀ x ∈ U, ∀ b, f (ψ x) = G (b, v) → ∃ q ∈ P, s q (f (ψ x)) = (b, v))
    (hfin : {p : A × B | f p.1 = G (p.2, v) ∧ p.1 ∈ ψ '' U}.Finite) {x₁ : EA} (hx₁ : x₁ ∈ U) :
    ∑ᶠ p ∈ {p : A × B | f p.1 = G (p.2, v) ∧ p.1 ∈ ψ '' U},
        intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 =
      ∑ q ∈ P, pushoffSign oA oB oN G ψ (s q (f (ψ x₁))) x₁ *
        ∑ᶠ x ∈ U ∩ (fun x => (s q (f (ψ x))).2) ⁻¹' {v},
          (SignType.sign (fderiv ℝ (fun z => (s q (f (ψ z))).2) x).det : ℤ) := by
  classical
  let Z : B × EA → Set EA := fun q => U ∩ (fun x => (s q (f (ψ x))).2) ⁻¹' {v}
  let ι : B × EA → EA → A × B := fun q x => (ψ x, (s q (f (ψ x))).1)
  have hpair : ∀ q ∈ P, ∀ x ∈ Z q, f (ψ x) = G ((s q (f (ψ x))).1, v) := fun q hq x hx => by
    exact (hGs q hq _ (hO hx.1)).symm.trans (congrArg G (Prod.ext rfl hx.2))
  have hιi : ∀ q, InjOn (ι q) (Z q) := fun q x hx y hy h =>
    hψi hx.1 hy.1 (congrArg Prod.fst h)
  have hsub : ∀ q ∈ P, ι q '' Z q ⊆ {p : A × B | f p.1 = G (p.2, v) ∧ p.1 ∈ ψ '' U} := by
    rintro q hq _ ⟨x, hx, rfl⟩
    exact ⟨hpair q hq x hx, x, hx.1, rfl⟩
  have hZ : ∀ q ∈ P, (Z q).Finite := fun q hq =>
    (hfin.subset (hsub q hq)).of_finite_image (hιi q)
  have hdisj : (P : Set (B × EA)).PairwiseDisjoint fun q => ι q '' Z q := by
    intro q hq q' hq' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain rfl : y = x := hψi hy.1 hx.1 (congrArg Prod.fst he)
    refine hne (hinj _ (hO hx.1) q hq q' hq' (Prod.ext (congrArg Prod.snd he).symm ?_))
    exact (show (s q (f (ψ y))).2 = v from hx.2).trans (show (s q' (f (ψ y))).2 = v from hy.2).symm
  have hset : {p : A × B | f p.1 = G (p.2, v) ∧ p.1 ∈ ψ '' U} =
      ⋃ q ∈ (P : Set (B × EA)), ι q '' Z q := by
    refine Subset.antisymm ?_ (iUnion₂_subset hsub)
    rintro ⟨a, b⟩ ⟨hab, x, hx, rfl⟩
    obtain ⟨q, hq, hqb⟩ := hcover x hx b hab
    exact mem_biUnion (Finset.mem_coe.2 hq)
      ⟨x, ⟨hx, congrArg Prod.snd hqb⟩, Prod.ext rfl (congrArg Prod.fst hqb)⟩
  rw [hset, finsum_mem_biUnion hdisj P.finite_toSet fun q hq => (hZ q hq).image _,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [finsum_mem_image (hιi q), mul_finsum_mem]
  refine finsum_mem_congr rfl fun x hx => ?_
  have hfx : ∀ y, ContMDiffAt IA IN 1 f y := fun y => (hf y).of_le (by simp)
  have hsx : ∀ y ∈ U, ContMDiffAt IN (IB.prod 𝓘(ℝ, EA)) 1 (s q) (f (ψ y)) := fun y hy =>
    ((hs q hq).contMDiffAt (hOo.mem_nhds (hO hy))).of_le (by simp)
  have hψ1 : ContMDiffOn 𝓘(ℝ, EA) IA 1 ψ U := hψ.of_le (by simp)
  rw [← pushoffSign_eq_of_isPreconnected (p := fun y => s q (f (ψ y))) hU hUc hψ1 hψb
    ((hs q hq).continuousOn.comp (hf.continuous.comp_continuousOn hψ.continuousOn) hO)
    (fun y _ => (hG.contMDiff _).of_le (by simp)) (fun y _ => hG.bijective_mfderiv _) hx₁ hx.1]
  have hq' : s q (f (ψ x)) = ((s q (f (ψ x))).1, v) := Prod.ext rfl hx.2
  rw [intersectionSign_pushoff_eq (s := s q) hq'
    (Filter.eventuallyEq_of_mem (hOo.mem_nhds (hO hx.1)) fun z hz => hGs q hq z hz)
    (hG.mdifferentiable (by simp) _) (hG.bijective_mfderiv _)
    ((hsx x hx.1).mdifferentiableAt one_ne_zero) ((hfx _).mdifferentiableAt one_ne_zero)
    ((hψ1.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt one_ne_zero) (hψb x hx.1),
    ← hq']

/-- **A change inside a ball**: two maps transverse to a pushoff which agree off the image of a
compact part of a parametrised ball and send the closed ball into an open set with sheets have
the same intersection number with it. -/
theorem intersectionNumber_pushoff_eq_of_eqOn_compl [IA.Boundaryless] [IB.Boundaryless]
    [Nontrivial EA] [T2Space A] [T2Space N] (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G)
    (hf : ContMDiff IA IN ∞ f) (hf' : ContMDiff IA IN ∞ f')
    {LA : Set A} {LB : Set B} (hLA : IsCompact LA) (hLB : IsCompact LB)
    (hL : ∀ a b, f a = G (b, v) → a ∈ LA ∧ b ∈ LB)
    (hL' : ∀ a b, f' a = G (b, v) → a ∈ LA ∧ b ∈ LB)
    {V : Set EA} {c : EA} {ρ : ℝ} (hV : IsOpen V) (hρV : closedBall c ρ ⊆ V)
    (hψ : ContMDiffOn 𝓘(ℝ, EA) IA ∞ ψ V) (hψi : InjOn ψ V)
    (hψb : ∀ x ∈ V, Bijective (mfderiv 𝓘(ℝ, EA) IA ψ x))
    {K : Set EA} (hK : IsCompact K) (hKρ : K ⊆ ball c ρ) (heq : ∀ a ∉ ψ '' K, f' a = f a)
    {O : Set N} (hOo : IsOpen O) (hO : MapsTo (fun x => f (ψ x)) (closedBall c ρ) O)
    (hO' : MapsTo (fun x => f' (ψ x)) (closedBall c ρ) O)
    (hs : ∀ q ∈ P, ContMDiffOn IN (IB.prod 𝓘(ℝ, EA)) ∞ (s q) O)
    (hGs : ∀ q ∈ P, ∀ z ∈ O, G (s q z) = z)
    (hinj : ∀ z ∈ O, ∀ q ∈ P, ∀ q' ∈ P, s q z = s q' z → q = q')
    (hcover : ∀ b ∈ LB, G (b, v) ∈ O → ∃ q ∈ P, s q (G (b, v)) = (b, v))
    (hsphere : ∀ x ∈ sphere c ρ, ∀ b, f (ψ x) ≠ G (b, v))
    (htr : Transverse IA IB IN f fun b => G (b, v))
    (htr' : Transverse IA IB IN f' fun b => G (b, v)) :
    intersectionNumber oA oB oN f (fun b => G (b, v)) =
      intersectionNumber oA oB oN f' fun b => G (b, v) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact finsum_congr fun p => hB.elim p.2
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [show f' = f from funext fun a => heq a fun h => by
      obtain ⟨x, hx, -⟩ := h
      rw [ball_eq_empty.2 hρ] at hKρ
      exact hKρ hx]
  have hdim := finrank_add_finrank_of_tube hG b₀
  have hg : ContMDiff IB IN 1 fun b => G (b, v) := (contMDiff_pushoff hG v).of_le (by simp)
  set D : Set A := ψ '' ball c ρ
  set S : (A → N) → Set (A × B) := fun f => {p | f p.1 = G (p.2, v)}
  have hfin : ∀ f₁ : A → N, ContMDiff IA IN ∞ f₁ → (∀ a b, f₁ a = G (b, v) → a ∈ LA ∧ b ∈ LB) →
      Transverse IA IB IN f₁ (fun b => G (b, v)) → (S f₁).Finite := fun f₁ h1 h2 h3 =>
    (h3.finite_inter_of_isCompact (h1.of_le (by simp)) hg hdim (hLA.prod hLB)).subset
      fun p hp => ⟨⟨(h2 _ _ hp).1, (h2 _ _ hp).2⟩, hp⟩
  have hbK : ∀ a ∉ ψ '' K, f' =ᶠ[𝓝 a] f := fun a ha => Filter.eventuallyEq_of_mem
    ((hK.image_of_continuousOn (hψ.continuousOn.mono
      ((hKρ.trans ball_subset_closedBall).trans hρV))).isClosed.compl_mem_nhds ha) heq
  -- off the ball nothing changes
  have hout : ∑ᶠ p ∈ S f \ D ×ˢ univ, intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 =
      ∑ᶠ p ∈ S f' \ D ×ˢ univ, intersectionSign oA oB oN f' (fun b => G (b, v)) p.1 p.2 := by
    have hK' : ∀ p : A × B, p ∉ D ×ˢ (univ : Set B) → p.1 ∉ ψ '' K := fun p hp hpK =>
      hp ⟨image_mono hKρ hpK, trivial⟩
    refine finsum_mem_congr (ext fun p => and_congr_left fun hp => ?_) fun p hp => ?_
    · simp only [S, mem_ofPred_eq, heq _ (hK' p hp)]
    · exact (intersectionSign_congr_of_eventuallyEq (hbK _ (hK' p hp.2))).symm
  -- in the ball the counts are those of the fibre coordinates
  let V₁ := V ∩ (fun x => f (ψ x)) ⁻¹' O ∩ (fun x => f' (ψ x)) ⁻¹' O
  have hV₁ : IsOpen V₁ := by
    have h1 := (hf.continuous.comp_continuousOn hψ.continuousOn).isOpen_inter_preimage hV hOo
    exact ((hf'.continuous.comp_continuousOn hψ.continuousOn).mono inter_subset_left)
      |>.isOpen_inter_preimage h1 hOo
  have hρV₁ : closedBall c ρ ⊆ V₁ := fun x hx => ⟨⟨hρV hx, hO hx⟩, hO' hx⟩
  have hUV : ball c ρ ⊆ V := ball_subset_closedBall.trans hρV
  obtain ⟨x₁, hx₁, hx₁K⟩ : ∃ x ∈ ball c ρ, x ∉ K := by
    by_contra hall
    push Not at hall
    have hclosed : IsClosed (ball c ρ) := (Subset.antisymm hKρ hall) ▸ hK.isClosed
    have huniv : ball c ρ = univ :=
      (isClopen_iff.1 ⟨hclosed, isOpen_ball⟩).resolve_left (nonempty_ball.2 hρ).ne_empty
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := c)).2 hρ.le
    have h1 := mem_ball.1 (huniv ▸ mem_univ x : x ∈ ball c ρ)
    rw [mem_sphere.1 hx] at h1
    exact lt_irrefl _ h1
  have hin : ∀ f₁ : A → N, ContMDiff IA IN ∞ f₁ → (∀ a b, f₁ a = G (b, v) → a ∈ LA ∧ b ∈ LB) →
      Transverse IA IB IN f₁ (fun b => G (b, v)) → MapsTo (fun x => f₁ (ψ x)) (closedBall c ρ) O →
      ∑ᶠ p ∈ S f₁ ∩ D ×ˢ univ, intersectionSign oA oB oN f₁ (fun b => G (b, v)) p.1 p.2 =
        ∑ q ∈ P, pushoffSign oA oB oN G ψ (s q (f₁ (ψ x₁))) x₁ *
          ∑ᶠ x ∈ ball c ρ ∩ (fun x => (s q (f₁ (ψ x))).2) ⁻¹' {v},
            (SignType.sign (fderiv ℝ (fun z => (s q (f₁ (ψ z))).2) x).det : ℤ) := by
    intro f₁ h1 h2 h3 h4
    have hSD : S f₁ ∩ D ×ˢ univ = {p | f₁ p.1 = G (p.2, v) ∧ p.1 ∈ ψ '' ball c ρ} := by
      ext p
      simp [S, D]
    rw [hSD]
    exact finsum_intersectionSign_pushoff_eq_sum hG h1 isOpen_ball (convex_ball c ρ).isPreconnected
      (hψ.mono hUV) (hψi.mono hUV) (fun x hx => hψb x (hUV hx)) hOo
      (h4.mono_left ball_subset_closedBall) hs hGs hinj
      (fun x hx b hb => hb ▸ hcover b (h2 _ _ hb).2 (hb ▸ h4 (ball_subset_closedBall hx)))
      ((hfin f₁ h1 h2 h3).subset fun p hp => hp.1) hx₁
  have hreg : ∀ f₁ : A → N, ContMDiff IA IN ∞ f₁ → Transverse IA IB IN f₁ (fun b => G (b, v)) →
      MapsTo (fun x => f₁ (ψ x)) (closedBall c ρ) O →
      ∀ q ∈ P, ∀ x ∈ ball c ρ, (s q (f₁ (ψ x))).2 = v →
        (fderiv ℝ (fun z => (s q (f₁ (ψ z))).2) x).det ≠ 0 := by
    intro f₁ h1 h3 h4 q hq x hx hxv h0
    have hzO := h4 (ball_subset_closedBall hx)
    have hq' : s q (f₁ (ψ x)) = ((s q (f₁ (ψ x))).1, v) := Prod.ext rfl hxv
    have hab : f₁ (ψ x) = G ((s q (f₁ (ψ x))).1, v) := hq' ▸ (hGs q hq _ hzO).symm
    have h5 := (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN
      (g := fun b => G (b, v)) hdim hab).1 (h3 _ _ hab)
    rw [intersectionSign_pushoff_eq (s := s q) hq'
      (Filter.eventuallyEq_of_mem (hOo.mem_nhds hzO) fun z hz => hGs q hq z hz)
      (hG.mdifferentiable (by simp) _) (hG.bijective_mfderiv _)
      (((hs q hq).contMDiffAt (hOo.mem_nhds hzO)).mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
      ((hψ.contMDiffAt (hV.mem_nhds (hUV hx))).mdifferentiableAt (by simp)) (hψb x (hUV hx)),
      h0] at h5
    simp at h5
  have hinside : ∑ᶠ p ∈ S f ∩ D ×ˢ univ, intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 =
      ∑ᶠ p ∈ S f' ∩ D ×ˢ univ,
        intersectionSign oA oB oN f' (fun b => G (b, v)) p.1 p.2 := by
    rw [hin f hf hL htr hO, hin f' hf' hL' htr' hO']
    have hx₁' : f' (ψ x₁) = f (ψ x₁) := heq _ fun h => hx₁K <| by
      obtain ⟨y, hy, hye⟩ := h
      exact hψi (hUV (hKρ hy)) (hUV hx₁) hye ▸ hy
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hx₁']
    congr 1
    refine Degree.finsum_sign_det_eq_of_eqOn_closedBall (V := V₁) hρV₁
      (contDiffOn_fibre (hs q hq) hf (hψ.mono fun x hx => hx.1.1) fun x hx => hx.1.2)
      (contDiffOn_fibre (hs q hq) hf' (hψ.mono fun x hx => hx.1.1) fun x hx => hx.2)
      hK hKρ ?_ ?_ (hreg f hf htr hO q hq) (hreg f' hf' htr' hO' q hq)
    · intro x hx hxK
      rw [heq (ψ x) fun h => hxK (by
        obtain ⟨y, hy, hye⟩ := h
        exact hψi (hUV (hKρ hy)) (hρV hx) hye ▸ hy)]
    · intro x hx hxv
      refine hsphere x hx (s q (f (ψ x))).1 ?_
      rw [show ((s q (f (ψ x))).1, v) = s q (f (ψ x)) from Prod.ext rfl hxv.symm,
        hGs q hq _ (hO (sphere_subset_closedBall hx))]
  rw [intersectionNumber_eq_finsum_mem, intersectionNumber_eq_finsum_mem,
    ← finsum_mem_inter_add_sdiff (D ×ˢ univ) (hfin f hf hL htr),
    ← finsum_mem_inter_add_sdiff (D ×ˢ univ) (hfin f' hf' hL' htr'), hinside, hout]

end Ball

end Manifold
