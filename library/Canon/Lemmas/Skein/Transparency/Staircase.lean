/-
A moving link passes through transparently threaded bands.
-/
import Canon.Lemmas.Skein.Transparency.Assembly
import Canon.Lemmas.Skein.Transparency.GeneralPosition.Link
import Canon.Lemmas.Skein.Transparency.MoveOfTransverse
import Canon.Lemmas.Skein.Transparency.ThinClause

/-!
# A link moving through transparent bands

Suppose that a single transversal passage of one band through one of the fixed bands `b i`
leaves the threading unchanged.  Then so does every isotopy of a whole framed link `G u` whose
cores avoid the fixed cores at the two ends: after a perturbation to general position, the time is
cut at finitely many times without hits into pieces so short that the components can be moved one
after another.

## Main results

* `Skein.germThread_append_eq_of_family`: the invariance of the threading along the germs.
* `Skein.threadFamily_append_eq_of_family`: the invariance of the threading.
-/

open Set Function Filter Topology Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {R : Type*} [CommRing R] {n k : ℕ} {o : Manifold.Orientation I M} {A : Rˣ}
  {P : Fin (n + k) → R[X]}

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] in
/-- Changing one band of the second of two families put together. -/
theorem update_append_natAdd (b : Fin n → ℝ × ℝ → M) (c : Fin k → ℝ × ℝ → M) (j : Fin k)
    (f : ℝ × ℝ → M) :
    update (Fin.append b c) (Fin.natAdd n j) f = Fin.append b (update c j f) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have hne : Fin.castAdd k i ≠ Fin.natAdd n j := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    rw [update_of_ne hne, Fin.append_left, Fin.append_left]
  | right i =>
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, Fin.append_right, update_self]
    · rw [update_of_ne (fun h => hij (Fin.natAdd_inj n |>.1 h)), Fin.append_right,
        Fin.append_right, update_of_ne hij]

/-- **Invariance along the germs.**  If every move with one hit of one band of the second family
through a band of the first leaves the threading along the germs unchanged, then an isotopy
`G u` of the second family leaves it unchanged, provided that its cores avoid those of the first
family at both ends. -/
theorem germThread_append_eq_of_family (hE : Module.finrank ℝ E = 3)
    (hone : ∀ (c : Fin (n + k) → ℝ × ℝ → M) (j : Fin k) (F : ℝ → ℝ × ℝ → M)
      (S : Finset (ℝ × ℝ)),
      IsBandMove I c (Fin.natAdd n j) F (fun i => ∃ i', i = Fin.castAdd k i') S → S.card = 1 →
        germThread o A P (update c (Fin.natAdd n j) (F 0)) =
          germThread o A P (update c (Fin.natAdd n j) (F 1)))
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {G : ℝ → Fin k → ℝ × ℝ → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 j p.2)
    (hper : ∀ u j s t, G u j (s + 1, t) = G u j (s, t))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u))
    (h0 : ∀ j i s r, G 0 j (s, 0) ≠ b i (r, 0)) (h1 : ∀ j i s r, G 1 j (s, 0) ≠ b i (r, 0)) :
    germThread o A P (Fin.append b (G 0)) = germThread o A P (Fin.append b (G 1)) := by
  classical
  obtain ⟨G', e1, e2, e3, e4, e5, e6⟩ :=
    Transparency.exists_transverse_link_perturbation hE o hb.1 hb.2.1 hG hper hband h0 h1
  rw [← e4, ← e5]
  have hfr : ∀ u j s, G' u j (s, 0) = G' u j (Int.fract s, 0) := fun u j s => by
    have e := apply_add_int_of_periodic (e2 u j) ⌊s⌋ (Int.fract s) 0
    rwa [Int.fract_add_floor] at e
  have hbfr : ∀ i r, b i (r, 0) = b i (Int.fract r, 0) := fun i r => by
    have e := apply_add_int_of_periodic (hb.2.1 i) ⌊r⌋ (Int.fract r) 0
    rwa [Int.fract_add_floor] at e
  -- the times with a hit
  set bad : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ j i s r, G' u j (s, 0) = b i (r, 0)} with hbad
  have hbfin : bad.Finite := by
    have hji : ∀ p : Fin k × Fin n, ((fun z : (ℝ × ℝ) × ℝ => z.1.1) ''
        {z ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 |
          coreMap (fun v => G' v p.1) z.1 = b p.2 (z.2, 0)}).Finite := fun p =>
      (Transparency.finite_meetings (c := fun x => b p.2 (x, 0))
        (contMDiff_coreMap (F := fun v => G' v p.1) (e1 p.1))
        ((hb.1 p.2).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)))
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) fun z hz he =>
          (e6 p.1 z.1.1 hz.1.1 z.1.2 hz.1.2 p.2 z.2 he).injective_coprod hE).image _
    refine (Set.finite_iUnion hji).subset ?_
    rintro u ⟨hu, j, i, s, r, he⟩
    refine mem_iUnion.2 ⟨(j, i), ((u, Int.fract s), Int.fract r),
      ⟨⟨⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, Int.fract_nonneg r,
        (Int.fract_lt_one r).le⟩, ?_⟩, rfl⟩
    show G' u j (Int.fract s, 0) = b i (Int.fract r, 0)
    rw [← hfr, he, hbfr]
  -- short enough pieces of time
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w, |w| < δ →
      ∀ j l, j ≠ l → ∀ s s', G' u j (s, 0) ≠ G' (u + w) l (s', 0) := by
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ j l, j ≠ l → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), G' p.1 j (p.2.1, 0) ≠ G' (p.1 + w) l (p.2.2, 0) := by
      refine eventually_all.2 fun j => eventually_all.2 fun l => ?_
      by_cases hjl : j = l
      · exact Eventually.of_forall fun w h => absurd hjl h
      refine Eventually.mono ?_ fun w h _ => h
      refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
        |>.eventually_forall_of_forall_eventually fun p hp => ?_
      have hcl : IsClosed {z : ℝ × ℝ × ℝ × ℝ |
          coreMap (fun v => G' v j) (z.2.1, z.2.2.1) =
            coreMap (fun v => G' v l) (z.2.1 + z.1, z.2.2.2)} :=
        isClosed_eq
          ((contMDiff_coreMap (F := fun v => G' v j) (e1 j)).continuous.comp (by fun_prop))
          ((contMDiff_coreMap (F := fun v => G' v l) (e1 l)).continuous.comp (by fun_prop))
      refine hcl.isOpen_compl.mem_nhds (x := ((0 : ℝ), p)) fun he => ?_
      have he' : G' p.1 j (p.2.1, 0) = G' (p.1 + 0) l (p.2.2, 0) := he
      rw [add_zero] at he'
      exact hjl ((e3 p.1 hp.1).2.2.2.1 j l p.2.1 0 p.2.2 0 (by simp) (by simp) he').1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun u hu w hw j l hjl s s' he => ?_⟩
    refine hball (y := w) (by simpa using hw) j l hjl (u, Int.fract s, Int.fract s')
      ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩⟩ ?_
    show G' u j (Int.fract s, 0) = G' (u + w) l (Int.fract s', 0)
    rw [← hfr, he, hfr]
  -- one short piece: the components move one after another
  have hstep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → v - u < δ → u ∉ bad → v ∉ bad →
      germThread o A P (Fin.append b (G' u)) = germThread o A P (Fin.append b (G' v)) := by
    intro u hu v hv huv hlt hub hvb
    set L : ℝ → ℝ := fun x => u + (v - u) * x with hL
    have hLmem : ∀ x ∈ Icc (0 : ℝ) 1, L x ∈ Icc u v := fun x hx =>
      ⟨by simp only [hL]; nlinarith [hx.1], by simp only [hL]; nlinarith [hx.2]⟩
    have h01 : ∀ x ∈ Icc u v, x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩
    have hdis : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, ∀ j l, j ≠ l → ∀ s s',
        G' x j (s, 0) ≠ G' y l (s', 0) := by
      intro x hx y hy j l hjl s s'
      have := hδd x (h01 x hx) (y - x) 
        (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
        j l hjl s s'
      rwa [add_sub_cancel] at this
    let C : ℕ → Fin k → ℝ × ℝ → M := fun J i => if (i : ℕ) < J then G' v i else G' u i
    let τ : ℕ → Fin k → ℝ := fun J i => if (i : ℕ) < J then v else u
    have hC : ∀ J i, C J i = G' (τ J i) i := fun J i => by simp only [C, τ]; split <;> rfl
    have hτ : ∀ J i, τ J i ∈ Icc u v := fun J i => by
      simp only [τ]; split
      · exact ⟨huv.le, le_rfl⟩
      · exact ⟨le_rfl, huv.le⟩
    have hgerm : ∀ J, IsBandGerm I (Fin.append b (C J)) := by
      intro J
      refine hb.append ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i l s s' he => ?_, fun i => ?_⟩
        fun i l r s he => ?_
      · rw [hC]; exact (e3 _ (h01 _ (hτ J i))).isBandGerm.1 i
      · rw [hC]; exact (e3 _ (h01 _ (hτ J i))).isBandGerm.2.1 i
      · rw [hC]; exact (e3 _ (h01 _ (hτ J i))).isBandGerm.2.2.1 i
      · rw [hC, hC] at he
        rcases eq_or_ne i l with rfl | hil
        · exact ⟨rfl, ((e3 _ (h01 _ (hτ J i))).isBandGerm.2.2.2.1 i i s s' he).2⟩
        · exact absurd he (hdis _ (hτ J i) _ (hτ J l) i l hil s s')
      · rw [hC]; exact (e3 _ (h01 _ (hτ J i))).isBandGerm.2.2.2.2 i
      · rw [hC] at he
        by_cases hlt' : (l : ℕ) < J
        · exact hvb ⟨hv, l, i, s, r, by simpa [τ, hlt'] using he.symm⟩
        · exact hub ⟨hu, l, i, s, r, by simpa [τ, hlt'] using he.symm⟩
    have hmove : ∀ J, (hJ : J < k) →
        germThread o A P (Fin.append b (C J)) = germThread o A P (Fin.append b (C (J + 1))) := by
      intro J hJ
      set j : Fin k := ⟨J, hJ⟩ with hj
      have eJ : update (C J) j (G' u j) = C J := by
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp [C, j]
        · rw [update_of_ne hi]
      have eJ1 : update (C J) j (G' v j) = C (J + 1) := by
        funext i
        rcases eq_or_ne i j with rfl | hi
        · simp [C, j]
        · have hi' : (i : ℕ) ≠ J := fun h => hi (Fin.ext h)
          rw [update_of_ne hi]
          simp only [C]
          rcases Nat.lt_or_ge (i : ℕ) J with h | h
          · simp [h, Nat.lt_succ_of_lt h]
          · rw [if_neg (by omega), if_neg (by omega)]
      set F : ℝ → ℝ × ℝ → M := fun x => G' (L x) j with hFdef
      have hF0 : F 0 = G' u j := by simp [hFdef, hL]
      have hF1 : F 1 = G' v j := by simp [hFdef, hL]
      have hLd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (L p.1, p.2) := by fun_prop
      have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2 :=
        ContMDiff.comp (g := fun p : ℝ × ℝ × ℝ => G' p.1 j p.2)
          (f := fun p : ℝ × ℝ × ℝ => (L p.1, p.2)) (e1 j) (contMDiff_iff_contDiff.2 hLd)
      obtain ⟨S, hS⟩ := exists_isBandMove hE (b := Fin.append b (C J)) (i₀ := Fin.natAdd n j)
        (Q := fun i => ∃ i', i = Fin.castAdd k i') hFs (fun x => e2 (L x) j)
        (fun x hx => ((e3 _ (h01 _ (hLmem x hx))).comp_fin_one j).isBandGerm)
        (by rw [update_append_natAdd, hF0, eJ]; exact hgerm J)
        (by rw [update_append_natAdd, hF1, eJ1]; exact hgerm (J + 1))
        (fun x hx s i r hi he => by
          induction i using Fin.addCases with
          | left i => exact ⟨i, rfl⟩
          | right i =>
            rw [Fin.append_right, hC] at he
            exact absurd he (hdis _ (hLmem x hx) _ (hτ J i) j i
              (fun h => hi (h ▸ rfl)) s r))
        (fun x hx s hs i r hi he => by
          induction i using Fin.addCases with
          | left i =>
            rw [Fin.append_left] at he ⊢
            have hd : HasFDerivAt (fun q : ℝ × ℝ => (L q.1, q.2))
                (((v - u) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
                (x, s) :=
              (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, s))).const_mul (v - u)).const_add u).prodMk
                (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, s)))
            exact IsTransverseHit.comp (e1 j) hd
              (fun w => ⟨(w.1 / (v - u), w.2), by simp [(sub_pos.2 huv).ne', mul_div_cancel₀]⟩) rfl
              (e6 j (L x) (h01 _ (hLmem x hx)) s hs i r he)
          | right i =>
            rw [Fin.append_right, hC] at he
            exact absurd he (hdis _ (hLmem x hx) _ (hτ J i) j i (fun h => hi (h ▸ rfl)) s r))
      have key := IsBandMove.germThread_eq_pow_smul (σ := (1 : R)) (o := o) (A := A) (P := P)
        (fun F' S' h hc => by rw [one_smul]; exact hone _ j F' S' h hc) hS
      rw [update_append_natAdd, update_append_natAdd, hF0, hF1, eJ, eJ1, one_pow, one_smul] at key
      exact key
    have hall : ∀ J, J ≤ k →
        germThread o A P (Fin.append b (C 0)) = germThread o A P (Fin.append b (C J)) := by
      intro J
      induction J with
      | zero => exact fun _ => rfl
      | succ J ih => exact fun hJ => (ih (by omega)).trans (hmove J (by omega))
    have eu : C 0 = G' u := funext fun i => by simp [C]
    have ev : C k = G' v := funext fun i => by simp [C, i.isLt]
    rw [← eu, ← ev]
    exact hall k le_rfl
  -- chain the pieces
  have hchain : ∀ m : ℕ, ∀ v ∈ Icc (0 : ℝ) 1, v ∉ bad → v < (m + 1) * (δ / 2) →
      germThread o A P (Fin.append b (G' 0)) = germThread o A P (Fin.append b (G' v)) := by
    have h0bad : (0 : ℝ) ∉ bad := fun ⟨_, j, i, s, r, he⟩ => h0 j i s r (by rwa [e4] at he)
    intro m
    induction m with
    | zero =>
      intro v hv hvb hlt
      rcases eq_or_lt_of_le hv.1 with h | h
      · rw [← h]
      · exact hstep 0 ⟨le_rfl, zero_le_one⟩ v hv h (by push_cast at hlt; linarith) h0bad hvb
    | succ m ih =>
      intro v hv hvb hlt
      by_cases hsmall : v < δ
      · rcases eq_or_lt_of_le hv.1 with h | h
        · rw [← h]
        · exact hstep 0 ⟨le_rfl, zero_le_one⟩ v hv h (by linarith) h0bad hvb
      obtain ⟨w, hw, hwb⟩ :=
        ((Ioo_infinite (show v - δ < v - δ / 2 by linarith)).sdiff hbfin).nonempty
      have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2, hv.2]⟩
      refine (ih w hw01 hwb ?_).trans
        (hstep w hw01 v hv (by linarith [hw.2]) (by linarith [hw.1]) hwb hvb)
      push_cast at hlt ⊢
      linarith [hw.2]
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (δ / 2))
  refine hchain m 1 ⟨zero_le_one, le_rfl⟩
    (fun ⟨_, j, i, s, r, he⟩ => h1 j i s r (by rwa [e5] at he)) ?_
  have := (div_lt_iff₀ (half_pos hδ)).1 hm
  nlinarith

/-- **A link moves through transparent bands.**  The same for the threadings, when both ends are
families of bands. -/
theorem threadFamily_append_eq_of_family (hE : Module.finrank ℝ E = 3)
    (hone : ∀ (c : Fin (n + k) → ℝ × ℝ → M) (j : Fin k) (F : ℝ → ℝ × ℝ → M)
      (S : Finset (ℝ × ℝ)),
      IsBandMove I c (Fin.natAdd n j) F (fun i => ∃ i', i = Fin.castAdd k i') S → S.card = 1 →
        germThread o A P (update c (Fin.natAdd n j) (F 0)) =
          germThread o A P (update c (Fin.natAdd n j) (F 1)))
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {G : ℝ → Fin k → ℝ × ℝ → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 j p.2)
    (hper : ∀ u j s t, G u j (s + 1, t) = G u j (s, t))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u))
    (h0 : IsBandFamily I (Fin.append b (G 0))) (h1 : IsBandFamily I (Fin.append b (G 1))) :
    threadFamily o A P (Fin.append b (G 0)) = threadFamily o A P (Fin.append b (G 1)) := by
  have hoff : ∀ u, IsBandFamily I (Fin.append b (G u)) → ∀ j i s r,
      G u j (s, 0) ≠ b i (r, 0) := fun u h j i s r he => by
    have := (h.2.2.2.1 (Fin.natAdd n j) (Fin.castAdd k i) s 0 r 0 (by simp) (by simp)
      (by rw [Fin.append_right, Fin.append_left, he])).1
    have := congrArg Fin.val this
    simp at this
    omega
  rw [← h0.germThread_eq o A P, ← h1.germThread_eq o A P]
  exact germThread_append_eq_of_family hE hone hb.isBandGerm hG hper hband (hoff 0 h0) (hoff 1 h1)

end Skein
