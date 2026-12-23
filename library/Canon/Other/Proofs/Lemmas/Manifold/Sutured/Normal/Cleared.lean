import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Clearing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic

/-!
# Fewest rim circles off a band

A straight sheet is turned by functions that are whole numbers near the middle of the band, so that
the level one off a narrower band has as few components as possible. An open part whose border lies
in the level, seen from one side and off the middle of the band, would be cleared with fewer, so
there is none.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_cleared`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Near a regular point of the common zeros of two functions each zero is a limit of the zeros of
the first that the second sees from one side. -/
private theorem eventually_mem_closure_of_side {G : N → ℝ × ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x)) {s : ℝ} (hs : s ≠ 0) {W : Set N}
    (hW : ∀ᶠ y in 𝓝 x, (G y).1 = 0 → 0 < s * (G y).2 → y ∈ W) :
    ∀ᶠ y in 𝓝 x, G y = 0 → y ∈ closure W := by
  obtain ⟨e, hxe, he⟩ := exists_submersionChart hG hx (k := 1) (by simp)
  filter_upwards [eventually_eventually_nhds.2 hW, e.open_source.mem_nhds hxe] with y hy hye hy0
  let c : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun r => ((0, s * r), (e y).2)
  have hc : Tendsto c (𝓝[>] 0) (𝓝 (e y)) := by
    have hcont : Continuous c :=
      (continuous_const.prodMk (continuous_const.mul continuous_id)).prodMk continuous_const
    have h0 : c 0 = e y := Prod.ext (by rw [he y hye, hy0]; simp [c]) rfl
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy' : Tendsto (fun r => e.symm (c r)) (𝓝[>] 0) (𝓝 y) :=
    (e.tendsto_symm hye).comp hc
  refine mem_closure_of_tendsto hy' ?_
  filter_upwards [hy'.eventually hy, hc.eventually (e.open_target.mem_nhds (e.map_source hye)),
    self_mem_nhdsWithin] with r hr hrt hr0
  have hv : G (e.symm (c r)) = (0, s * r) := by
    rw [← he _ (e.map_target hrt), e.right_inv hrt]
  refine hr (by rw [hv]) ?_
  rw [hv, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hs) hr0

namespace Piece

variable [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {δ : ℝ}

omit [SigmaCompactSpace N] in
/-- A level off a band, transversal and equal to that of the straight sheet in the middle of the
band, has finitely many components. -/
private theorem finite_components_level (hφ : P.IsSheet φ) (hs : P.IsStraight φ δ) {ψ : N → ℂ}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hn : ∀ x ∈ P.edge, ‖ψ x‖ = 1)
    (ht : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → ψ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ y).im)) x))
    (hb : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → |P.sign x| ≤ δ / 2 → ψ x = φ x) :
    (connectedComponentIn {x | (x ∈ P.edge ∧ δ / 4 ≤ |P.sign x|) ∧ ψ x = 1} ''
      {x | (x ∈ P.edge ∧ δ / 4 ≤ |P.sign x|) ∧ ψ x = 1}).Finite := by
  obtain ⟨hδ, -, U, e, -, hsU, he, hbij, hfib⟩ := hs
  set A := {x | (x ∈ P.edge ∧ δ / 4 ≤ |P.sign x|) ∧ ψ x = 1}
  have hA : IsCompact A := P.isCompact_edge.of_isClosed_subset
    (((P.isCompact_edge.isClosed).inter (isClosed_le continuous_const P.continuous_sign.abs)).inter
      (isClosed_eq hψ.continuous continuous_const)) fun x hx => hx.1.1
  -- in the band the level is on segments over the crossings with the sutures
  let I : Bool → Set ℝ := fun b => cond b (Icc (δ / 4) (δ / 2)) (Icc (-(δ / 2)) (-(δ / 4)))
  have hI : ∀ b, ∀ t ∈ I b, δ / 4 ≤ |t| ∧ |t| ≤ δ / 2 ∧ t ∈ Icc (-δ) δ := by
    rintro (_ | _) t ⟨h1, h2⟩
    · exact ⟨by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith,
        by linarith, by linarith⟩
    · exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith,
        by linarith, by linarith⟩
  have hseg : ∀ q ∈ P.rim φ ∩ P.sutures, ∀ b, MapsTo (fun t => e (q, t)) (I b) A ∧
      IsPreconnected ((fun t => e (q, t)) '' I b) := fun q hq b => by
    refine ⟨fun t ht => ?_, IsPreconnected.image ?_ _ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hI b t ht
      obtain ⟨hsg, hval⟩ := hfib q hq.2 t h3
      have hedge : e (q, t) ∈ P.edge := (hbij.mapsTo ⟨hq.2, h3⟩).1
      exact ⟨⟨hedge, hsg.symm ▸ h1⟩,
        (hb _ hedge (hsg.symm ▸ h1) (hsg.symm ▸ h2)).trans (hval.trans hq.1.2)⟩
    · cases b <;> exact isPreconnected_Icc
    · exact he.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun t _ => ⟨hsU hq.2, trivial⟩
  have hmid : ∀ x ∈ A, |P.sign x| ≤ δ / 2 → ∃ q ∈ P.rim φ ∩ P.sutures, ∃ b,
      x ∈ (fun t => e (q, t)) '' I b := fun x hx hx2 => by
    obtain ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩ := hbij.surjOn
      (show x ∈ {y | P.height y = 0 ∧ |P.sign y| ≤ δ} from ⟨hx.1.1, by linarith⟩)
    obtain ⟨hsg, hval⟩ := hfib q hq t ht
    have h4 := hx.1.2
    rw [hsg] at hx2 h4
    refine ⟨q, ⟨⟨hq.1, hval.symm.trans ((hb _ hx.1.1 hx.1.2 (hsg.symm ▸ hx2)).symm.trans hx.2)⟩,
      hq⟩, decide (0 ≤ t), t, ?_, rfl⟩
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at hx2 h4
      simp only [I, decide_eq_true h, cond_true]
      exact ⟨h4, hx2⟩
    · rw [abs_of_neg h] at hx2 h4
      simp only [I, decide_eq_false h.not_ge, cond_false]
      exact ⟨by linarith, by linarith⟩
  have key : (connectedComponentIn A '' (A ∩ A)).Finite := by
    refine hA.induction_on (p := fun S => (connectedComponentIn A '' (S ∩ A)).Finite) (by simp)
      (fun S T hST hT => hT.subset (image_mono (inter_subset_inter_left _ hST)))
      (fun S T hS hT => by rw [union_inter_distrib_right, image_union]; exact hS.union hT)
      fun x hx => ?_
    rcases lt_or_ge (δ / 4) |P.sign x| with h | h
    · set O := {y | δ / 4 < |P.sign y|} ∩ {y | 0 < (ψ y).re}
      have hO : IsOpen O := (isOpen_lt continuous_const P.continuous_sign.abs).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp hψ.continuous))
      have hC : A ∩ O = O ∩ (fun y => (P.height y, (ψ y).im)) ⁻¹' {0} := by
        ext y
        refine ⟨fun ⟨hy, hyO⟩ => ⟨hyO, Prod.ext hy.1.1 (by simp [hy.2])⟩,
          fun ⟨hyO, hy⟩ => ⟨⟨⟨congrArg Prod.fst hy, hyO.1.le⟩, ?_⟩, hyO⟩⟩
        have hye : y ∈ P.edge := congrArg Prod.fst hy
        have hi : (ψ y).im = 0 := congrArg Prod.snd hy
        have h1 := Complex.sq_norm (ψ y)
        rw [hn y hye, Complex.normSq_apply, hi] at h1
        exact Complex.ext (by rw [Complex.one_re]; nlinarith [hyO.2.out]) (by simpa using hi)
      have := (hasArcs_level_pair (P.isCompactSide.contMDiff.prodMk_space
        (Complex.imCLM.contMDiff.comp hψ)) hO hC
          fun y hy => ht y hy.1.1.1 hy.1.1.2 hy.1.2).locallyConnectedSpace
      have hxO : x ∈ O := ⟨h, by simp [hx.2]⟩
      refine ⟨connectedComponentIn (A ∩ O) x, ?_,
        (finite_singleton (connectedComponentIn A x)).subset ?_⟩
      · refine (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO))).ge ?_
        exact connectedComponentIn_mem_nhdsWithin (mem_connectedComponentIn ⟨hx, hxO⟩)
      · rintro _ ⟨y, hy, rfl⟩
        exact (connectedComponentIn_eq (connectedComponentIn_mono x inter_subset_left hy.1)).symm
    · refine ⟨{y | |P.sign y| < δ / 2}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds (show |P.sign x| < δ / 2 by
          linarith)), ((hφ.finite_rim_inter_sutures.prod (finite_univ (α := Bool))).image
            fun qb => connectedComponentIn A (e (qb.1, cond qb.2 (δ / 4) (-(δ / 4))))).subset ?_⟩
      rintro _ ⟨y, ⟨hy2, hy⟩, rfl⟩
      obtain ⟨q, hq, b, hyb⟩ := hmid y hy hy2.out.le
      refine ⟨(q, b), ⟨hq, mem_univ _⟩, (connectedComponentIn_eq ?_).symm⟩
      refine (hseg q hq b).2.subset_connectedComponentIn hyb (hseg q hq b).1.image_subset
        (mem_image_of_mem _ ?_)
      cases b <;> simp only [I, cond_true, cond_false] <;> constructor <;> linarith
  rwa [inter_self] at key

/-- Fewest rim circles off a band, under turns that are whole numbers in the band: no part has
its border outside the band, in the rim seen from one side. -/
theorem IsSheet.exists_cleared (hφ : P.IsSheet φ) (hs : P.IsStraight φ δ) :
    ∃ d : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d ∧
      let φ' := fun y => φ y * (Circle.exp (2 * π * d y) : ℂ)
      let X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
      (∀ x ∈ X, φ' x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ' y).im)) x)) ∧
      (∀ x ∈ X, |P.sign x| ≤ δ / 2 → ∃ n : ℤ, ∀ᶠ y in 𝓝 x, d y = n) ∧
      ∀ W ⊆ X, ∀ s : ℝ, (∀ x ∈ W, W ∈ 𝓝[X] x) → (closure W \ W).Nonempty →
        (∀ x ∈ closure W \ W, δ / 2 < |P.sign x|) →
        ¬ ∀ x ∈ closure W \ W, φ' x = 1 ∧ ∀ᶠ y in 𝓝[X] x, y ∈ W ↔ 0 < s * (φ' y).im := by
  dsimp only
  set X := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}
  let ψ : (N → ℝ) → N → ℂ := fun d y => φ y * (Circle.exp (2 * π * d y) : ℂ)
  let A : (N → ℝ) → Set N := fun d => {x | x ∈ X ∧ ψ d x = 1}
  let S : Set (N → ℝ) := {d | ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d ∧
    (∀ x ∈ X, ψ d x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ d y).im)) x)) ∧
    ∀ x ∈ X, |P.sign x| ≤ δ / 2 → ∃ n : ℤ, ∀ᶠ y in 𝓝 x, d y = n}
  let count : (N → ℝ) → ℕ := fun d => (connectedComponentIn (A d) '' A d).ncard
  have h0 : (fun _ => 0) ∈ S := by
    have hψ0 : ψ (fun _ => 0) = φ := funext fun y => by simp [ψ]
    refine ⟨contMDiff_const, ?_, fun x _ _ => ⟨0, .of_forall fun _ => by simp⟩⟩
    rw [hψ0]
    exact fun x hx => hφ.transverse x hx.1
  obtain ⟨d, ⟨hd, hdt, hdn⟩, hdm⟩ := Nat.sInf_mem (Set.Nonempty.image count ⟨_, h0⟩)
  refine ⟨d, hd, hdt, hdn, fun W hWX s hWo hne hfar hbd => ?_⟩
  have hexp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => (Circle.exp t : ℂ) :=
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    contMDiff_coe_sphere.comp contMDiff_circleExp
  have hψd : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (ψ d) :=
    contDiff_mul.contMDiff.comp (hφ.contMDiff.prodMk_space (hexp.comp (contMDiff_const.mul hd)))
  have hn : ∀ x ∈ P.edge, ‖ψ d x‖ = 1 := fun x hx => by
    simp only [ψ, norm_mul, hφ.norm_eq_one x (edge_subset_side hx), Circle.norm_coe, mul_one]
  have hXc : IsCompact X := P.isCompact_edge.of_isClosed_subset
    ((P.isCompact_edge.isClosed).inter (isClosed_le continuous_const P.continuous_sign.abs))
    fun x hx => hx.1
  have hWc : closure W ⊆ X := hXc.isClosed.closure_subset_iff.2 hWX
  set F := closure W \ W
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    obtain ⟨-, hev⟩ := hbd x hx
    obtain ⟨O, hO, hOW⟩ := (eventually_nhdsWithin_iff.1 hev).exists_mem
    obtain ⟨y, hyO, hyW⟩ := mem_closure_iff_nhds.1 hx.1 O hO
    simpa using (hOW y hyO (hWX hyW)).1 hyW
  -- near the border the level is in the closure of the part
  have hcl : ∀ x ∈ F, ∀ᶠ y in 𝓝[X] x, (y ∈ W ↔ 0 < s * (ψ d y).im) ∧
      (ψ d y = 1 → y ∈ closure W) := fun x hx => by
    obtain ⟨h1, hev⟩ := hbd x hx
    have hxX := hWc hx.1
    have hlim := eventually_mem_closure_of_side
      (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contMDiff.comp hψd))
      (hdt x hxX h1) hs0 (W := W) (by
        filter_upwards [eventually_nhdsWithin_iff.1 hev,
          (isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds
            (show δ / 4 < |P.sign x| by linarith [hfar x hx, hxX.2, abs_nonneg (P.sign x)])]
          with y hy hyσ hye hys
        exact (hy ⟨hye, hyσ.le⟩).2 hys)
    filter_upwards [hev, eventually_nhdsWithin_of_eventually_nhds hlim, self_mem_nhdsWithin]
      with y hy hy' hyX
    exact ⟨hy, fun h => hy' (Prod.ext hyX.1 (by simp [h]))⟩
  set B := {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y| ∧ |P.sign y| ≤ δ / 2}
  have hB : IsClosed B := P.isCompact_edge.isClosed.inter
    ((isClosed_le continuous_const P.continuous_sign.abs).inter
      (isClosed_le P.continuous_sign.abs continuous_const))
  -- the part seen from the positive side of the map turned by a sign
  obtain ⟨σ, f, hf, hfn, hf1, hfs, hfH⟩ : ∃ (σ : ℤ) (f : N → ℂ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧ (∀ x ∈ X, ‖f x‖ = 1) ∧ (∀ y, f y = 1 ↔ ψ d y = 1) ∧
      (∀ y, 0 < (f y).im ↔ 0 < s * (ψ d y).im) ∧ ∀ (H : N → ℝ) y,
        ψ (fun z => d z - σ * H z) y = 1 ↔ f y * (Circle.exp (-(2 * π * H y)) : ℂ) = 1 := by
    have hmul : ∀ (c : ℝ) y, φ y * (Circle.exp (2 * π * (d y - c)) : ℂ) =
        ψ d y * (Circle.exp (-(2 * π * c)) : ℂ) := fun c y => by
      simp only [ψ]
      rw [mul_assoc (φ y), ← Circle.coe_mul, ← Circle.exp_add, mul_sub, sub_eq_add_neg]
    rcases hs0.lt_or_gt with hsn | hsp
    · refine ⟨-1, fun y => conj (ψ d y), Complex.conjCLE.contDiff.contMDiff.comp hψd,
        fun x hx => by simp [hn x hx.1], fun y => map_eq_one_iff _ (starRingEnd ℂ).injective,
        fun y => ?_, fun H y => ?_⟩
      · simp only [Complex.conj_im]
        constructor <;> intro h <;> nlinarith
      · rw [← map_eq_one_iff _ (starRingEnd ℂ).injective]
        simp only [ψ] at hmul ⊢
        rw [hmul, map_mul, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
        simp
    · refine ⟨1, ψ d, hψd, fun x hx => hn x hx.1, fun y => Iff.rfl, fun y => ?_, fun H y => ?_⟩
      · exact (mul_pos_iff_of_pos_left hsp).symm
      · simp only [ψ, Int.cast_one, one_mul]
        rw [hmul]
  obtain ⟨H, hH, hHA, hHn⟩ := exists_clearing hf hXc hfn hWX hWo
    (fun x hx => ⟨(hf1 x).2 (hbd x hx).1, (hcl x hx).mono fun y hy =>
      ⟨hy.1.trans (hfs y).symm, fun h => hy.2 ((hf1 y).1 h)⟩⟩) hB
    (disjoint_left.2 fun y hy hyF => (hfar y hyF).not_ge hy.2.2)
  set d' : N → ℝ := fun z => d z - σ * H z
  have hA' : A d' = A d \ F := Set.ext fun x =>
    ⟨fun hx => ⟨⟨hx.1, (hf1 x).1 ((hHA x hx.1).1 ((hfH H x).1 hx.2)).1⟩,
        ((hHA x hx.1).1 ((hfH H x).1 hx.2)).2⟩,
      fun hx => ⟨hx.1.1, (hfH H x).2 ((hHA x hx.1.1).2 ⟨(hf1 x).2 hx.1.2, hx.2⟩)⟩⟩
  -- where it must, the turn changes by a whole number
  have hloc : ∀ x ∈ X, x ∈ B ∨ ψ d' x = 1 → ∃ m : ℤ, ∀ᶠ y in 𝓝 x, d' y = d y - m := by
    intro x hx hx'
    rcases hHn x hx (hx'.imp_right fun h => (hHA x hx).1 ((hfH H x).1 h)) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨σ, h.mono fun y hy => by simp [d', hy]⟩
    · exact ⟨0, h.mono fun y hy => by simp [d', hy]⟩
  have hd' : d' ∈ S := by
    refine ⟨hd.sub (contMDiff_const.mul hH), fun x hx h1 => ?_, fun x hx h2 => ?_⟩
    · obtain ⟨m, hm⟩ := hloc x hx (Or.inr h1)
      have he : ψ d' =ᶠ[𝓝 x] ψ d := hm.mono fun y hy => by
        simp only [ψ, hy]
        congr 2
        exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩
      have he' : (fun y => (P.height y, (ψ d' y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (ψ d y).im) :=
        he.mono fun y hy => by simp [hy]
      rw [he'.mfderiv_eq]
      exact hdt x hx (he.eq_of_nhds ▸ h1)
    · obtain ⟨m, hm⟩ := hloc x hx (Or.inl ⟨hx.1, hx.2, h2⟩)
      obtain ⟨n, hn⟩ := hdn x hx h2
      exact ⟨n - m, by filter_upwards [hm, hn] with y hy hy'; rw [hy, hy', Int.cast_sub]⟩
  -- the border is a clopen part of the level
  have hFA : F ⊆ A d := fun x hx => ⟨hWc hx.1, (hbd x hx).1⟩
  have hFc : IsClopen (Subtype.val ⁻¹' F : Set (A d)) := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_)
      rw [← preimage_compl, preimage_coe_mem_nhds_subtype]
      by_cases haW : (a : N) ∈ W
      · filter_upwards [nhdsWithin_mono _ (fun y (hy : y ∈ A d) => hy.1) (hWo _ haW)] with y hy
        exact fun h => h.2 hy
      · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds
          fun h => ha ⟨h, haW⟩) fun y hy h => hy h.1)
    · refine isOpen_iff_mem_nhds.2 fun a ha => ?_
      rw [preimage_coe_mem_nhds_subtype]
      filter_upwards [(hcl _ ha).filter_mono (nhdsWithin_mono _ fun y (hy : y ∈ A d) => hy.1),
        self_mem_nhdsWithin] with y hy hyA
      exact ⟨hy.2 hyA.2, fun hyW => by simpa [hyA.2] using hy.1.1 hyW⟩
  have hfin : (connectedComponentIn (A d) '' A d).Finite :=
    finite_components_level hφ hs hψd hn (fun x hx h4 => hdt x ⟨hx, h4⟩) fun x hx h4 h2 => by
      obtain ⟨m, hm⟩ := hdn x ⟨hx, h4⟩ h2
      simp only [ψ, hm.self_of_nhds]
      rw [show Circle.exp (2 * π * (m : ℝ)) = 1 from Circle.exp_eq_one.2 ⟨m, by ring⟩,
        Circle.coe_one, mul_one]
  have hlt : count d' < count d := by
    show (connectedComponentIn (A d') '' A d').ncard < _
    rw [hA']
    exact ncard_image_connectedComponentIn_lt hfin hFA hne hFc
  exact hlt.not_ge (hdm ▸ Nat.sInf_le (mem_image_of_mem count hd'))

end Piece

end Canon.Sutured

end
