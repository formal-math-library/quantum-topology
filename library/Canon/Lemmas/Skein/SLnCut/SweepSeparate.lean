import Canon.Lemmas.Skein.SLnCut.SweepLevelFinite
import Mathlib.LinearAlgebra.Lagrange

/-!
# The parameters of one level agree

A small vertical shift separates the parameters `ε` at which two crossings of a level have one
height.  So two good parameters on one level are joined by passing single exchanges, and give the
same sum if exchanges keep sums.

## Main results

* `Skein.SLnCut.eq_of_forall_crossing`: passing finitely many exceptional points.
* `Skein.SLnCut.exists_separating_slopes`: a vertical field which separates the exchanges.
* `Skein.SLnCut.IsSweepWindow.hasSweepSum_eq_of_level`: two parameters of one level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Relation

universe u

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

/-- A function of a real variable which does not change away from a finite set and is the same
just before and just after each of its points takes equal values at any two other points. -/
theorem eq_of_forall_crossing {M : Type*} {B : Set ℝ} (hB : B.Finite) {G : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∉ B)
    (hconst : ∀ x y, a ≤ x → x ≤ y → y ≤ b → Disjoint (Icc x y) B → G x = G y)
    (hcross : ∀ z ∈ B, a < z → z < b → ∀ η₀ > 0, (Icc (z - η₀) (z + η₀) ∩ B ⊆ {z}) →
      a ≤ z - η₀ → z + η₀ ≤ b → ∃ η ∈ Ioo (0 : ℝ) η₀, G (z - η) = G (z + η)) :
    G a = G b := by
  induction hk : (B ∩ Ioo a b).ncard using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    rcases (B ∩ Ioo a b).eq_empty_or_nonempty with h0 | ⟨z, hzB, hz⟩
    · refine hconst a b le_rfl hab le_rfl (disjoint_left.2 fun x hx hxB => ?_)
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact ha hxB
      rcases eq_or_lt_of_le hx.2 with rfl | h2
      · exact hb hxB
      exact (eq_empty_iff_forall_notMem.1 h0) x ⟨hxB, h1, h2⟩
    · obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1
        ((hB.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
          (show z ∈ (B \ {z})ᶜ from fun h => h.2 rfl))
      set η₀ := min (r / 2) (min (z - a) (b - z))
      have hη₀ : 0 < η₀ := lt_min (half_pos hr) (lt_min (sub_pos.2 hz.1) (sub_pos.2 hz.2))
      have hle : η₀ ≤ r / 2 ∧ η₀ ≤ z - a ∧ η₀ ≤ b - z :=
        ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _)⟩
      have honly : Icc (z - η₀) (z + η₀) ∩ B ⊆ {z} := fun x hx => by
        by_contra hne
        refine hrB ?_ ⟨hx.2, hne⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1.1, hx.1.2, hle.1]
      obtain ⟨η, hη, hG⟩ := hcross z hzB hz.1 hz.2 η₀ hη₀ honly (by linarith [hle.2.1])
        (by linarith [hle.2.2])
      have hnB : z - η ∉ B ∧ z + η ∉ B := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h1 := honly ⟨⟨by linarith [hη.2], by linarith [hη.1]⟩, h⟩
          rw [mem_singleton_iff] at h1
          linarith [hη.1]
        · have h1 := honly ⟨⟨by linarith [hη.1], by linarith [hη.2]⟩, h⟩
          rw [mem_singleton_iff] at h1
          linarith [hη.1]
      have hfin : (B ∩ Ioo a b).Finite := hB.inter_of_left _
      have h1 : G a = G (z - η) := by
        refine ih _ ?_ (by linarith [hη.2, hle.2.1]) ha hnB.1
          (fun x y h1 h2 h3 => hconst x y h1 h2 (by linarith [hη.1, hz.2]))
          (fun x hx h1 h2 e he hs h3 h4 => hcross x hx h1 (by linarith [hη.1, hz.2]) e he hs h3
            (by linarith [hη.1, hz.2])) rfl
        rw [← hk]
        exact ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2, hη.1, hz.2]⟩,
          fun h => absurd (h ⟨hzB, hz⟩).2.2 (by linarith [hη.1])⟩ hfin
      have h2 : G (z + η) = G b := by
        refine ih _ ?_ (by linarith [hη.2, hle.2.2]) hnB.2 hb
          (fun x y h1 h2 h3 => hconst x y (by linarith [hη.1, hz.1]) h2 h3)
          (fun x hx h1 h2 e he hs h3 h4 => hcross x hx (by linarith [hη.1, hz.1]) h2 e he hs
            (by linarith [hη.1, hz.1]) h4) rfl
        rw [← hk]
        exact ncard_lt_ncard ⟨fun x hx => ⟨hx.1, by linarith [hx.2.1, hη.1, hz.1], hx.2.2⟩,
          fun h => absurd (h ⟨hzB, hz⟩).2.1 (by linarith [hη.1])⟩ hfin
      exact h1.trans (hG.trans h2)

/-- For finitely many points there is a smooth function whose difference quotients with respect
to `y` along different pairs of the points are different. -/
theorem exists_separating_slopes {P : Set Coords} (hP : P.Finite) :
    ∃ g : Coords → ℝ, ContDiff ℝ ∞ g ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ p' ∈ P, ∀ q' ∈ P,
      p 1 ≠ q 1 → p' 1 ≠ q' 1 → ({p, q} : Set Coords) ≠ {p', q'} →
      (g p - g q) * (p' 1 - q' 1) ≠ (g p' - g q') * (p 1 - q 1) := by
  classical
  obtain ⟨g₀, hg₀, -, hinj⟩ := exists_locally_constant_injOn hP
  obtain ⟨idx, hidx⟩ : ∃ idx : Coords → ℕ, InjOn idx P := by
    refine ⟨fun x => if h : x ∈ hP.toFinset then (hP.toFinset.equivFin ⟨x, h⟩ : ℕ) else 0,
      fun x hx y hy hxy => ?_⟩
    beta_reduce at hxy
    rw [dif_pos (hP.mem_toFinset.2 hx), dif_pos (hP.mem_toFinset.2 hy)] at hxy
    exact congrArg Subtype.val (hP.toFinset.equivFin.injective (Fin.ext hxy))
  let poly : Coords × Coords × Coords × Coords → Polynomial ℝ := fun z =>
    (Polynomial.X ^ idx z.1 - Polynomial.X ^ idx z.2.1) * Polynomial.C (z.2.2.1 1 - z.2.2.2 1) -
      (Polynomial.X ^ idx z.2.2.1 - Polynomial.X ^ idx z.2.2.2) * Polynomial.C (z.1 1 - z.2.1 1)
  have hpoly : ∀ p ∈ P, ∀ q ∈ P, ∀ p' ∈ P, ∀ q' ∈ P, p 1 ≠ q 1 → p' 1 ≠ q' 1 →
      ({p, q} : Set Coords) ≠ {p', q'} → poly (p, q, p', q') ≠ 0 := by
    intro p hp q hq p' hp' q' hq' h1 h2 hne h0
    have hpq : idx p ≠ idx q := fun h => h1 (by rw [hidx hp hq h])
    have hpq' : idx p' ≠ idx q' := fun h => h2 (by rw [hidx hp' hq' h])
    have hcoe : ∀ m, ((if m = idx p then (1 : ℝ) else 0) - if m = idx q then 1 else 0) *
        (p' 1 - q' 1) = ((if m = idx p' then (1 : ℝ) else 0) - if m = idx q' then 1 else 0) *
        (p 1 - q 1) := fun m => by
      have h := congrArg (fun Q : Polynomial ℝ => Q.coeff m) h0
      simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at h
      linarith
    have key : ∀ i, (i = idx p ∨ i = idx q) → i = idx p' ∨ i = idx q' := by
      intro i hi
      by_contra hni
      push Not at hni
      have h := hcoe i
      rw [if_neg hni.1, if_neg hni.2, sub_self, zero_mul] at h
      rcases hi with rfl | rfl
      · rw [if_pos rfl, if_neg hpq, sub_zero, one_mul] at h
        exact h2 (sub_eq_zero.1 h)
      · rw [if_neg hpq.symm, if_pos rfl, zero_sub, neg_one_mul, neg_eq_zero] at h
        exact h2 (sub_eq_zero.1 h)
    refine hne ?_
    rcases key _ (.inl rfl) with hp1 | hp1 <;> rcases key _ (.inr rfl) with hq1 | hq1
    · exact absurd (hp1.trans hq1.symm) hpq
    · rw [hidx hp hp' hp1, hidx hq hq' hq1]
    · rw [hidx hp hq' hp1, hidx hq hp' hq1, pair_comm]
    · exact absurd (hp1.trans hq1.symm) hpq
  set Z : Set (Coords × Coords × Coords × Coords) :=
    {z ∈ P ×ˢ P ×ˢ P ×ˢ P | poly z ≠ 0}
  have hZ : Z.Finite := (hP.prod (hP.prod (hP.prod hP))).subset fun z hz => hz.1
  obtain ⟨t, -, ht⟩ := (infinite_univ (α := ℝ)).exists_notMem_finite
    (hZ.biUnion fun z hz => Polynomial.finite_setOfPred_isRoot hz.2)
  let L : Polynomial ℝ := Lagrange.interpolate hP.toFinset g₀ fun p => t ^ idx p
  have hL : ∀ p ∈ P, L.eval (g₀ p) = t ^ idx p := fun p hp =>
    Lagrange.eval_interpolate_at_node _ (hinj.mono fun x hx => hP.mem_toFinset.1 hx)
      (hP.mem_toFinset.2 hp)
  refine ⟨fun x => L.eval (g₀ x), (L.contDiff_aeval ∞).comp hg₀,
    fun p hp q hq p' hp' q' hq' h1 h2 hne heq => ht ?_⟩
  beta_reduce at heq
  rw [hL p hp, hL q hq, hL p' hp', hL q' hq'] at heq
  refine mem_biUnion (x := (p, q, p', q'))
    ⟨⟨hp, hq, hp', hq'⟩, hpoly p hp q hq p' hp' q' hq' h1 h2 hne⟩ ?_
  simp only [mem_ofPred_eq, poly, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linarith

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S] {n nC nE : ℕ} {M : Type*} [AddCommMonoid M]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {f : FramedWeb (𝓡∂ 2) S₀ n → M}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Two parameters of one level.**  If exchanges keep sums, two good parameters with one `w`
give equal sums. -/
theorem IsSweepWindow.hasSweepSum_eq_of_level (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) (hj : IsCutMap pr A)
    (hn : 2 ≤ n) (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    (htwist : IsTwistInvariant pr A ψ f) {r : ℝ}
    (hd : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r,
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r, ∀ p ∈ Kc,
      (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
    (hHX : IsExchangeInvariant pr A ψ χ U f Kc (Metric.ball 0 r)) {δ : ℝ}
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ Kc → |q 0| ≤ δ → q ∈ U) {w ε ε' : ℝ} (hwδ : |w| < δ)
    (hε : (w, ε) ∈ Metric.ball (0 : ℝ × ℝ) r) (hε' : (w, ε') ∈ Metric.ball (0 : ℝ × ℝ) r)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) (hs : W.states = webStates e s)
    (hgood : IsSweepGood n A ψ χ Kc {(w, ε), (w, ε')} c e)
    (hfin : (levelPoints ψ U W.frames w).Finite) {m m' : M}
    (hm : HasSweepSum pr A ψ χ f (w, ε) W m) (hm' : HasSweepSum pr A ψ χ f (w, ε') W m') :
    m = m' := by
  wlog hle : ε ≤ ε' generalizing ε ε' m m'
  · exact (this hε' hε (by rwa [pair_comm]) hm' hm (le_of_not_ge hle)).symm
  obtain ⟨g, hg, hsep⟩ := exists_separating_slopes hfin
  set G : Coords → Coords := fun q => g q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hG : ContDiff ℝ ∞ G := hg.smul contDiff_const
  set L := levelPoints ψ U W.frames w with hL
  set bad : Set ℝ := {v | ∃ p ∈ L, ∃ q ∈ L, ∃ p' ∈ L, ∃ q' ∈ L, p 1 ≠ q 1 ∧ p' 1 ≠ q' 1 ∧
    ({p, q} : Set Coords) ≠ {p', q'} ∧
    (p 2 - q 2 + v * (g p - g q)) * (p' 1 - q' 1) =
      (p' 2 - q' 2 + v * (g p' - g q')) * (p 1 - q 1)}
  have hbad : bad.Finite := by
    refine (hfin.prod (hfin.prod (hfin.prod hfin))).image
      (fun z : Coords × Coords × Coords × Coords =>
      ((z.2.2.1 2 - z.2.2.2 2) * (z.1 1 - z.2.1 1) - (z.1 2 - z.2.1 2) * (z.2.2.1 1 - z.2.2.2 1)) /
        ((g z.1 - g z.2.1) * (z.2.2.1 1 - z.2.2.2 1) -
          (g z.2.2.1 - g z.2.2.2) * (z.1 1 - z.2.1 1))) |>.subset ?_
    rintro v ⟨p, hp, q, hq, p', hp', q', hq', h1, h2, hne, heq⟩
    refine ⟨(p, q, p', q'), ⟨hp, hq, hp', hq'⟩, ?_⟩
    rw [div_eq_iff (sub_ne_zero.2 (hsep p hp q hq p' hp' q' hq' h1 h2 hne))]
    linarith
  -- the shift
  obtain ⟨v, ⟨hstep, hpre⟩, hvbad⟩ := ((infinite_of_mem_nhds (0 : ℝ)
    ((hw.eventually_sweepStep hchart ((finite_singleton _).insert _)
      (fun a ha => hd a (by rcases ha with rfl | rfl <;> assumption)) hgood hG).and
      (hw.eventually_exists_preimage hG (d := δ) (d' := |w|) hwδ hmargin))).sdiff hbad).nonempty
  set c' := moved (sweepShift ψ χ G v) c
  set e' := moved (sweepShift ψ χ G v) e
  have hgood' := hstep.isSweepGood
  obtain ⟨hp', hK', hT'⟩ := hgood'
  let W' : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, c', e', s, hp', rfl, rfl, rfl⟩
  have hlev : ∀ q' ∈ levelPoints ψ U W'.frames w,
      ∃ q ∈ L, q' = q + v • G q := by
    rintro q' ⟨hq'U, hq'W, hq'0⟩
    obtain ⟨p, hpW, hpq⟩ : ∃ p ∈ Sigma.fst '' webFrames c e, sweepShift ψ χ G v p = ψ q' := by
      rcases mem_fst_webFrames_iff.1 hq'W with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩), ht⟩
      · exact ⟨_, mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩), htq⟩
    obtain ⟨q, hqU, rfl, -, rfl⟩ := hpre p (interior_subset (hgood.2.1 hpW)) q' hq'U hpq
      (le_of_eq (by rw [show q' 0 = -w by linarith, abs_neg]))
    exact ⟨q, ⟨hqU, by rw [hf]; exact hpW, by simpa [G] using hq'0⟩, rfl⟩
  set B : Set ℝ := {z | ¬InjOn (levelHeight z) (levelPoints ψ U W'.frames w)}
  have hfin' : (levelPoints ψ U W'.frames w).Finite :=
    (hfin.image fun q => q + v • G q).subset fun q hq => by
      obtain ⟨z, hz, rfl⟩ := hlev q hq
      exact ⟨z, hz, rfl⟩
  have hB : B.Finite := by
    have h1 : ∀ᶠ z in (cofinite : Filter ℝ), ∀ p ∈ levelPoints ψ U W'.frames w,
        ∀ q ∈ levelPoints ψ U W'.frames w, p ≠ q → levelMap z p ≠ levelMap z q :=
      hfin'.eventually_all.2 fun p _ => hfin'.eventually_all.2 fun q _ =>
        eventually_imp_distrib_left.2 fun hne =>
          (eventually_levelMap_ne_zero (sub_ne_zero.2 hne)).mono
            fun z h heq => h (by rw [map_sub, heq, sub_self])
    refine (eventually_cofinite.1 h1).subset fun z hz hzall => hz fun p hp q hq hpq => ?_
    by_contra hne
    exact hzall p hp q hq hne (by
      rw [levelMap_apply, levelMap_apply, hpq, show p 0 = q 0 by linarith [hp.2.2, hq.2.2]])
  have hball : ∀ z ∈ Icc ε ε', (w, z) ∈ Metric.ball (0 : ℝ × ℝ) r := fun z hz => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      at hε hε' ⊢
    refine ⟨hε.1, abs_lt.2 ⟨?_, ?_⟩⟩
    · linarith [(abs_lt.1 hε.2).1, hz.1]
    · linarith [(abs_lt.1 hε'.2).2, hz.2]
  have hg' : ∀ z ∈ Icc ε ε', z ∉ B → IsSweepGood n A ψ χ Kc {(w, z)} c' e' := fun z hz hzB =>
    hw.isSweepGood_of_injOn (hiff (w, z) (hball z hz))
      (⟨hp', hK', fun a ha => hT' a (.inl ha)⟩ : IsSweepGood n A ψ χ Kc {(w, ε)} c' e')
      (not_not.1 hzB)
  have hex : ∀ z ∈ Icc ε ε', z ∉ B → ∃ k, HasSweepSum pr A ψ χ f (w, z) W' k := fun z hz hzB =>
    (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd _ (hball z hz)) hp' rfl rfl rfl
      (hK'.trans interior_subset) ((hg' z hz hzB).2.2 _ rfl)).exists
  set F : ℝ → M := fun z => Classical.epsilon fun k => HasSweepSum pr A ψ χ f (w, z) W' k
  have hF : ∀ z ∈ Icc ε ε', z ∉ B → HasSweepSum pr A ψ χ f (w, z) W' (F z) :=
    fun z hz hzB => Classical.epsilon_spec (hex z hz hzB)
  have hends : ε ∉ B ∧ ε' ∉ B := by
    constructor <;> refine not_not.2 (hw.injOn_levelHeight (hiff _ ‹_›)
      ⟨hp', hK', fun a ha => hT' a ?_⟩)
    exacts [.inl ha, .inr ha]
  have hm₁ : m = F ε := hw.hasSweepSum_sweepStep hj hn hfun htwist (hd _ hε)
    (.inl rfl : (w, ε) ∈ ({(w, ε), (w, ε')} : Set (ℝ × ℝ))) hstep hf hv hs
    (W' := W') rfl rfl rfl hm (hF ε (left_mem_Icc.2 hle) hends.1)
  have hm₂ : m' = F ε' := hw.hasSweepSum_sweepStep hj hn hfun htwist (hd _ hε')
    (.inr rfl : (w, ε') ∈ ({(w, ε), (w, ε')} : Set (ℝ × ℝ))) hstep hf hv hs
    (W' := W') rfl rfl rfl hm' (hF ε' (right_mem_Icc.2 hle) hends.2)
  rw [hm₁, hm₂]
  refine eq_of_forall_crossing hB hle hends.1 hends.2 (fun x y hx hxy hy hdis => ?_)
    fun z hzB hz hz' η₀ hη₀ honly hz₁ hz₂ => ?_
  · have hin : ∀ u ∈ Icc (0 : ℝ) 1, x + u * (y - x) ∈ Icc x y := fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2]
    have hnB : ∀ z ∈ Icc x y, z ∉ B := fun z hz => disjoint_left.1 hdis hz
    have hsub : ∀ z ∈ Icc x y, z ∈ Icc ε ε' := fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩
    refine hw.hasSweepSum_eq_of_family hj hn hfun htwist (C := fun _ => c') (D := fun _ => e')
      (fun i => ⟨(contMDiffOn_univ.1 (hp'.1 i).1.1).comp contDiff_snd.contMDiff,
        (continuousOn_univ.1 (hp'.1 i).1.2.1).comp continuous_snd⟩)
      (fun j => ⟨(hp'.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
        (hp'.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
      (b := fun u => (w, x + u * (y - x)))
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)))
      (fun u hu => hd _ (hball _ (hsub _ (hin u hu))))
      (fun u hu => hg' _ (hsub _ (hin u hu)) (hnB _ (hin u hu)))
      (W := W') (W' := W') (s := s) rfl rfl rfl rfl rfl rfl
      (by simpa using hF x (hsub x (left_mem_Icc.2 hxy)) (hnB x (left_mem_Icc.2 hxy)))
      (by simpa using hF y (hsub y (right_mem_Icc.2 hxy)) (hnB y (right_mem_Icc.2 hxy)))
  have hnear : ∀ η : ℝ, |η| < η₀ → z + η ∈ Icc ε ε' := fun η hη => by
    constructor <;> linarith [(abs_lt.1 hη).1, (abs_lt.1 hη).2]
  have hnB : ∀ η : ℝ, η ≠ 0 → |η| < η₀ → z + η ∉ B := fun η hη hη' h => hη (by
    have := honly ⟨⟨by linarith [(abs_lt.1 hη').1], by linarith [(abs_lt.1 hη').2]⟩, h⟩
    rw [mem_singleton_iff] at this
    linarith)
  obtain ⟨p, hp, q, hq, hpq, hne⟩ : ∃ p ∈ levelPoints ψ U W'.frames w,
      ∃ q ∈ levelPoints ψ U W'.frames w, levelHeight z p = levelHeight z q ∧ p ≠ q := by
    by_contra hcon
    push Not at hcon
    exact hzB fun p hp q hq h => hcon p hp q hq h
  have honepair : ∀ a ∈ levelPoints ψ U W'.frames w, ∀ b ∈ levelPoints ψ U W'.frames w, a ≠ b →
      levelHeight z a = levelHeight z b → (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
    intro a ha b hb hab hh
    obtain ⟨p₀, hp₀, rfl⟩ := hlev p hp
    obtain ⟨q₀, hq₀, rfl⟩ := hlev q hq
    obtain ⟨a₀, ha₀, rfl⟩ := hlev a ha
    obtain ⟨b₀, hb₀, rfl⟩ := hlev b hb
    have hy : ∀ {x x' : Coords}, x ∈ L → x' ∈ L → x + v • G x ≠ x' + v • G x' →
        levelHeight z (x + v • G x) = levelHeight z (x' + v • G x') →
        x 1 ≠ x' 1 ∧ x 2 - x' 2 + v * (g x - g x') = -z * (x 1 - x' 1) := by
      intro x x' hx hx' hxx hh
      simp only [levelHeight, G, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        smul_eq_mul] at hh
      simp at hh
      refine ⟨fun h => hxx ?_, by linarith⟩
      ext k
      fin_cases k
      · simp [G]; linarith [hx.2.2, hx'.2.2]
      · simp [G]; exact h
      · simp [G]; rw [h] at hh; linarith
    obtain ⟨h1, h2⟩ := hy hp₀ hq₀ hne hpq
    obtain ⟨h3, h4⟩ := hy ha₀ hb₀ hab hh
    have hset : ({p₀, q₀} : Set Coords) = {a₀, b₀} := by
      by_contra hset
      exact hvbad ⟨p₀, hp₀, q₀, hq₀, a₀, ha₀, b₀, hb₀, h1, h3, hset, by rw [h2, h4]; ring⟩
    rcases Set.pair_eq_pair_iff.1 hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  obtain ⟨η, hη, heq⟩ := hHX hp' rfl rfl hK' hη₀
    (fun η hη => hball _ (hnear η hη))
    (fun η hne' hη => hg' _ (hnear η hη) (hnB η hne' hη)) hp hq hne hpq honepair
  refine ⟨η, hη, heq ?_ ?_⟩
  · have h := hnear (-η) (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2)
    rw [← sub_eq_add_neg] at h
    exact hF _ h (by
      simpa [← sub_eq_add_neg] using hnB (-η) (neg_ne_zero.2 hη.1.ne')
        (by rw [abs_neg, abs_of_pos hη.1]; exact hη.2))
  · exact hF _ (hnear η (by rw [abs_of_pos hη.1]; exact hη.2))
      (hnB η hη.1.ne' (by rw [abs_of_pos hη.1]; exact hη.2))

end Skein.SLnCut
