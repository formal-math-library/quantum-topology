import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy

/-!
# Gauss diagrams under maps of the surface

An injective orientation-preserving map near the projection of a link carries a Gauss diagram of
the link to a Gauss diagram of the image, however its components are numbered and parametrised.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- Positive factors do not change whether a frame is positive. -/
theorem isPositiveFrame_smul_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (o : Orientation ℝ E ι) (v : ι → E) {c : ι → ℝ} (hc : ∀ k, 0 < c k) :
    IsPositiveFrame o (fun k => c k • v k) ↔ IsPositiveFrame o v := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_rayOfNeZero, f.map_smul_univ, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (Finset.prod_pos fun k _ => hc k)

theorem SurfaceLink.shadow_add_int {S : ClosedOrientedManifold 2} (L : SurfaceLink S)
    (i : Fin L.numComponents) (t : ℝ) (k : ℤ) : L.shadow i (t + k) = L.shadow i t := by
  simpa [SurfaceLink.shadow] using congrArg Prod.fst (((L.isFamily.periodic i).int_mul k) t)

theorem SurfaceLink.height_add_int {S : ClosedOrientedManifold 2} (L : SurfaceLink S)
    (i : Fin L.numComponents) (t : ℝ) (k : ℤ) : L.height i (t + k) = L.height i t := by
  simpa [SurfaceLink.height] using
    congrArg (fun p : ThickenedSurface S => (p.2 : ℝ)) (((L.isFamily.periodic i).int_mul k) t)

theorem SurfaceLink.shadowVelocity_add_int {S : ClosedOrientedManifold 2} (L : SurfaceLink S)
    (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.shadowVelocity i (t + k) = L.shadowVelocity i t := by
  have hd := ((contMDiff_fst.comp (L.isFamily.smooth i)) (t + k)).mdifferentiableAt
    (I := 𝓘(ℝ)) (I' := 𝓡 2) (by simp)
  have := curveVelocity_comp (I := 𝓡 2) (γ := L.shadow i) (h := fun u => u + (k : ℝ)) (t := t)
    hd (by fun_prop)
  rw [show L.shadow i ∘ (fun u => u + (k : ℝ)) = L.shadow i from
    funext fun u => L.shadow_add_int i u k, deriv_add_const, deriv_id'', one_smul] at this
  exact this.symm

/-- An injective orientation-preserving smooth map of an open set containing the projection
carries a Gauss diagram of a link to one of its image. -/
theorem GaussDiagram.IsGaussDiagramOf.map {S S' : ClosedOrientedManifold 2} {L : SurfaceLink S}
    {L' : SurfaceLink S'} {G : GaussDiagram} (hG : G.IsGaussDiagramOf L)
    {U : Set S.carrier} (hU : IsOpen U) (hLU : L.shadowImage ⊆ U)
    {f : S.carrier → S'.carrier} (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) (hinj : InjOn f U)
    (ho : ∀ x ∈ U, PreservesOrientation (differential (𝓡 2) (𝓡 2) f x).toLinearMap
      (S.orientation.orient x) (S'.orientation.orient (f x)))
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (h : Fin L.numComponents → CircleReparam)
    (hL' : ∀ i t, L'.curve (e i) ((h i).toFun t) = (f (L.curve i t).1, (L.curve i t).2)) :
    G.IsGaussDiagramOf L' := by
  obtain ⟨hgen, P, hinjP, hrange, harr, hnext, hempty⟩ := hG
  have hmem : ∀ i t, L.shadow i t ∈ U := fun i t => hLU (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hsh : ∀ i t, L'.shadow (e i) ((h i).toFun t) = f (L.shadow i t) := fun i t =>
    congrArg Prod.fst (hL' i t)
  have hht : ∀ i t, L'.height (e i) ((h i).toFun t) = L.height i t := fun i t =>
    congrArg (fun p : ThickenedSurface S' => (p.2 : ℝ)) (hL' i t)
  let D : ∀ x, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) f
  have hDinj : ∀ x ∈ U, Function.Injective (D x) := fun x hx => (ho x hx).bijective.1
  have hvel : ∀ i t, deriv (h i).toFun t • L'.shadowVelocity (e i) ((h i).toFun t) =
      D (L.shadow i t) (L.shadowVelocity i t) := fun i t => by
    have hd' := ((contMDiff_fst.comp (L'.isFamily.smooth (e i))) ((h i).toFun t)).mdifferentiableAt
      (I := 𝓘(ℝ)) (I' := 𝓡 2) (by simp)
    have hd := ((contMDiff_fst.comp (L.isFamily.smooth i)) t).mdifferentiableAt
      (I := 𝓘(ℝ)) (I' := 𝓡 2) (by simp)
    have h1 := curveVelocity_comp (I := 𝓡 2) (γ := L'.shadow (e i)) (h := (h i).toFun) (t := t)
      hd' ((h i).differentiable t)
    rw [show L'.shadow (e i) ∘ (h i).toFun = f ∘ L.shadow i from funext (hsh i)] at h1
    refine h1.symm.trans ?_
    rw [curveVelocity, mfderiv_comp t
      (((hf _ (hmem i t)).contMDiffAt (hU.mem_nhds (hmem i t))).mdifferentiableAt (by simp)) hd]
    rfl
  have hvel_fract : ∀ (j : Fin L'.numComponents) u, L'.shadow j (Int.fract u) = L'.shadow j u ∧
      L'.height j (Int.fract u) = L'.height j u ∧
      L'.shadowVelocity j (Int.fract u) = L'.shadowVelocity j u := fun j u => by
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    exact ⟨L'.shadow_add_int _ _ _, L'.height_add_int _ _ _, L'.shadowVelocity_add_int _ _ _⟩
  let ψ : Fin L.numComponents × ℝ → Fin L'.numComponents × ℝ :=
    fun p => (e p.1, Int.fract ((h p.1).toFun p.2))
  have hψs : ∀ p, L'.shadow (ψ p).1 (ψ p).2 = f (L.shadow p.1 p.2) := fun p =>
    ((hvel_fract _ _).1).trans (hsh _ _)
  have hψh : ∀ p, L'.height (ψ p).1 (ψ p).2 = L.height p.1 p.2 := fun p =>
    ((hvel_fract _ _).2.1).trans (hht _ _)
  have hψv : ∀ p, deriv (h p.1).toFun p.2 • L'.shadowVelocity (ψ p).1 (ψ p).2 =
      D (L.shadow p.1 p.2) (L.shadowVelocity p.1 p.2) := fun p => by
    rw [(hvel_fract _ _).2.2]; exact hvel _ _
  have hψI : ∀ p, (ψ p).2 ∈ Ico (0 : ℝ) 1 := fun p => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsame : ∀ p q, ((ψ p).1 = (ψ q).1 ∧ ∃ k : ℤ, (ψ q).2 = (ψ p).2 + k) ↔
      (p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k) := by
    rintro ⟨i, s⟩ ⟨j, t⟩
    constructor
    · rintro ⟨hij, k, hk⟩
      obtain rfl : i = j := e.injective hij
      refine ⟨rfl, k + ⌊(h i).toFun t⌋ - ⌊(h i).toFun s⌋, (h i).strictMono.injective ?_⟩
      rw [(h i).map_add_int]
      simp only [ψ, Int.fract] at hk
      push_cast
      linarith
    · rintro ⟨hij, k, hk⟩
      simp only at hij hk
      subst hij hk
      refine ⟨rfl, 0, ?_⟩
      simp [ψ, (h i).map_add_int]
  have hsurj : ∀ p' : Fin L'.numComponents × ℝ, p'.2 ∈ Ico (0 : ℝ) 1 →
      ∃ p : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ ψ p = p' := fun p' hp' => by
    obtain ⟨j, u⟩ := p'
    obtain ⟨s, hs⟩ := (h (e.symm j)).surjective u
    refine ⟨(e.symm j, Int.fract s), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      Prod.ext (e.apply_symm_apply j) ?_⟩
    show Int.fract ((h (e.symm j)).toFun (Int.fract s)) = u
    rw [show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by simp [Int.fract, sub_eq_add_neg],
      (h _).map_add_int, hs,
      Int.fract_add_intCast, Int.fract_eq_self.2 hp']
  have hψinj : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      ψ p = ψ q → p = q := fun p q hp hq hpq => by
    obtain ⟨h1, k, hk⟩ := (hsame p q).1 ⟨congrArg Prod.fst hpq, 0, by simp [hpq]⟩
    have : k = 0 := by
      have a1 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hp.1, hq.2]
      have a2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hp.2, hq.1]
      have := Int.cast_lt.1 a1
      have := Int.cast_lt.1 a2
      omega
    subst this
    exact Prod.ext h1 (by simpa using hk.symm)
  have hfeq : ∀ p q, L'.shadow (ψ p).1 (ψ p).2 = L'.shadow (ψ q).1 (ψ q).2 ↔
      L.shadow p.1 p.2 = L.shadow q.1 q.2 := fun p q => by
    rw [hψs, hψs]
    exact ⟨fun he => hinj (hmem _ _) (hmem _ _) he, congrArg f⟩
  have hdp : ∀ p, L'.IsDoublePoint (ψ p) ↔ L.IsDoublePoint p := fun p => by
    constructor
    · rintro ⟨q', hq', hne, he⟩
      obtain ⟨q, hq, rfl⟩ := hsurj q' hq'
      exact ⟨q, hq, fun hc => hne ((hsame q p).2 hc), (hfeq q p).1 he⟩
    · rintro ⟨q, -, hne, he⟩
      exact ⟨ψ q, hψI q, fun hc => hne ((hsame q p).1 hc), (hfeq q p).2 he⟩
  have hgen' : L'.IsGeneric := by
    refine ⟨fun j u hz => ?_, fun p' q' r' hp' hq' hr' h1 h2 => ?_,
      fun p' q' hp' hq' hne he => ?_⟩
    · obtain ⟨t, rfl⟩ := (h (e.symm j)).surjective u
      have := hvel (e.symm j) t
      rw [e.apply_symm_apply, hz, smul_zero] at this
      exact hgen.immersed _ t (hDinj _ (hmem _ _) (this.symm.trans (map_zero _).symm))
    · obtain ⟨p, hp, rfl⟩ := hsurj p' hp'
      obtain ⟨q, hq, rfl⟩ := hsurj q' hq'
      obtain ⟨r, hr, rfl⟩ := hsurj r' hr'
      rcases hgen.double p q r hp hq hr ((hfeq p q).1 h1) ((hfeq p r).1 h2) with h | h | h <;>
        simp [h]
    · obtain ⟨p, hp, rfl⟩ := hsurj p' hp'
      obtain ⟨q, hq, rfl⟩ := hsurj q' hq'
      have he' := (hfeq p q).1 he
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      set c := deriv (h p.1).toFun p.2
      set d := deriv (h q.1).toFun q.2
      have hc : c ≠ 0 := ((h p.1).deriv_pos p.2).ne'
      have hd : d ≠ 0 := ((h q.1).deriv_pos q.2).ne'
      have hz : D (L.shadow p.1 p.2)
          ((a / c) • L.shadowVelocity p.1 p.2 + (b / d) • L.shadowVelocity q.1 q.2) = 0 := by
        rw [map_add, map_smul, map_smul, ← hψv p, he', ← hψv q, smul_smul, smul_smul,
          div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hd]
        exact hab
      obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1
        (hgen.transverse p q hp hq (fun hc => hne (congrArg ψ hc)) he') _ _
        (hDinj _ (hmem _ _) (hz.trans (map_zero _).symm))
      exact ⟨(div_eq_zero_iff.1 ha).resolve_right hc, (div_eq_zero_iff.1 hb).resolve_right hd⟩
  have hP : ∀ x, (P x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  refine ⟨hgen', ψ ∘ P, fun x y hxy => hinjP (hψinj _ _ (hP x) (hP y) hxy), fun p' => ⟨?_, ?_⟩,
    fun a => ⟨(hfeq _ _).2 (harr a).1, ?_, ?_⟩, fun x => ⟨congrArg e (hnext x).1, ?_⟩, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨hψI _, (hdp _).2 ((hrange _).1 ⟨x, rfl⟩).2⟩
  · rintro ⟨hp', hd'⟩
    obtain ⟨p, hp, rfl⟩ := hsurj p' hp'
    obtain ⟨x, hx⟩ := (hrange p).2 ⟨hp, (hdp p).1 hd'⟩
    exact ⟨x, congrArg ψ hx⟩
  · simp only [Function.comp_apply, hψh]
    exact (harr a).2.1
  · set p := P (a, true)
    set q := P (a, false)
    have hpq : L.shadow p.1 p.2 = L.shadow q.1 q.2 := (harr a).1
    refine (harr a).2.2.trans ?_
    obtain ⟨hfin, hiff⟩ := ho _ (hmem p.1 p.2)
    refine (hiff _).trans ?_
    show _ ↔ IsPositiveFrame (S'.orientation.orient (L'.shadow (ψ p).1 (ψ p).2))
      (planeFrame (L'.shadowVelocity (ψ p).1 (ψ p).2) (L'.shadowVelocity (ψ q).1 (ψ q).2))
    rw [← isPositiveFrame_smul_iff
      (S'.orientation.orient (L'.shadow (ψ p).1 (ψ p).2))
      (planeFrame (L'.shadowVelocity (ψ p).1 (ψ p).2) (L'.shadowVelocity (ψ q).1 (ψ q).2))
      (c := fun k => ![deriv (h p.1).toFun p.2, deriv (h q.1).toFun q.2]
        (Fin.cast finrank_euclideanSpace_fin k))
      (fun k => by
        generalize Fin.cast finrank_euclideanSpace_fin k = m
        fin_cases m <;> exact CircleReparam.deriv_pos _ _)]
    rw [hψs p]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    simp only [frameMap, planeFrame, Fin.cast_cast]
    generalize Fin.cast finrank_euclideanSpace_fin k = m
    fin_cases m
    · exact (hψv p).symm
    · refine Eq.trans ?_ (hψv q).symm
      rw [← hpq]
      rfl
  · obtain ⟨h1, δ, hδ, hδ1, ⟨k, hk⟩, hnone⟩ := hnext x
    set i := (P x).1
    set t := (P x).2
    have hadd : (h i).toFun (t + δ) = (h i).toFun (P (G.next x)).2 + k := by
      rw [hk, (h i).map_add_int]
    refine ⟨(h i).toFun (t + δ) - (h i).toFun t, sub_pos.2 ((h i).strictMono (by linarith)),
      ?_, ⟨k + ⌊(h i).toFun (P (G.next x)).2⌋ - ⌊(h i).toFun t⌋, ?_⟩, fun u hu hd' => ?_⟩
    · have := (h i).strictMono.monotone (show t + δ ≤ t + 1 by linarith)
      rw [(h i).map_add_one] at this
      linarith
    · simp only [Function.comp_apply, ψ, Int.fract, h1]
      push_cast
      linarith
    · obtain ⟨s, hs⟩ := (h i).surjective (u + ⌊(h i).toFun t⌋)
      have hu1 : (h i).toFun t < u + ⌊(h i).toFun t⌋ ∧ u + ⌊(h i).toFun t⌋ < (h i).toFun (t + δ) := by
        obtain ⟨a, b⟩ := hu
        simp only [Function.comp_apply, ψ, Int.fract] at a b
        constructor <;> linarith
      rw [← hs, (h i).strictMono.lt_iff_lt, (h i).strictMono.lt_iff_lt] at hu1
      refine hnone s hu1 ((hdp (i, s)).1 ?_)
      obtain ⟨q', hq', hne, he⟩ := hd'
      have hu2 : ∃ m : ℤ, Int.fract ((h i).toFun s) = u + m :=
        ⟨⌊(h i).toFun t⌋ - ⌊(h i).toFun s⌋, by rw [Int.fract, hs]; push_cast; ring⟩
      obtain ⟨m, hm⟩ := hu2
      refine ⟨q', hq', fun ⟨a, l, hl⟩ => hne ⟨a, l - m, ?_⟩, ?_⟩
      · simp only [ψ] at hl
        show u = _
        push_cast
        linarith
      · refine he.trans ?_
        show L'.shadow (e i) u = L'.shadow (e i) (Int.fract ((h i).toFun s))
        rw [hm, SurfaceLink.shadow_add_int]
  · rw [hempty]
    refine Nat.card_congr (Equiv.subtypeEquiv e fun i => ?_)
    exact forall_congr' fun x => not_congr e.injective.eq_iff.symm

end Canon

end
