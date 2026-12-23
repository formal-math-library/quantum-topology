import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# A banded link follows a deformation of its parents

An ambient isotopy carries a banded link along. If afterwards the pushed-off copy and the framings
are deformed without moving anything near the band, the banded link follows by pushing along
fields that have the displacements as their values on the parents, and so stays isotopic.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_follow`
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Filter Set Function

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Near a parameter at which a curve runs on a closed regular curve and not on the closed set `K`,
it runs along that curve by a differentiable change of parameter with non-zero derivative. -/
private lemma exists_local_follow (N : Link) (l : Fin N.numComponents) {K : Set E}
    (hK : IsClosed K) {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {t : ℝ} (hd : deriv c t ≠ 0)
    {S : Set E} (hS : IsClosed S) (ht : c t ∉ K) (htS : c t ∉ S)
    (hcov : ∀ u, c u ∉ K → c u ∈ range (N.curve l) ∨ c u ∈ S) :
    ∃ g : ℝ → ℝ, DifferentiableAt ℝ g t ∧ deriv g t ≠ 0 ∧
      ∀ᶠ u in 𝓝 t, c u ∉ K ∧ c u = N.curve l (g u) := by
  obtain ⟨s, hs⟩ := (hcov t ht).resolve_right htS
  obtain ⟨U, hU, τ, hτ, hτU⟩ := (N.componentKnot l).exists_local_parameter s
  rw [Link.componentKnot_curve] at hU hτU
  rw [hs] at hU
  have hev : ∀ᶠ u in 𝓝 t, c u ∉ K ∧ c u = N.curve l (τ (c u)) := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (inter_mem hU (inter_mem
      (hK.isOpen_compl.mem_nhds ht) (hS.isOpen_compl.mem_nhds htS)))] with u hu
    obtain ⟨hu, huK, huS⟩ := hu
    refine ⟨huK, ?_⟩
    obtain ⟨x, hx⟩ := (hcov u huK).resolve_right huS
    have hc' := hτU x (hx ▸ hu)
    rw [hx] at hc'
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hc')
    simp at hk
    rw [show τ (c u) = x + ((-k : ℤ) : ℝ) by push_cast; linarith, N.curve_add_int, hx]
  have hg : DifferentiableAt ℝ (fun u => τ (c u)) t :=
    ((hτ.contDiffAt hU).differentiableAt (by simp)).comp t (hc.differentiable (by simp) t)
  refine ⟨fun u => τ (c u), hg, fun h0 => hd ?_, hev⟩
  rw [Filter.EventuallyEq.deriv_eq (f := fun u => N.curve l (τ (c u))) (hev.mono fun u hu => hu.2)]
  exact (((N.smooth l).differentiable (by simp) _).hasDerivAt.scomp t hg.hasDerivAt).deriv.trans
    (by rw [h0, zero_smul])

/-- **A banded link follows a deformation of its parents.** -/
theorem IsBandedAlong.exists_follow {L M B' : SpatialFramedLink}
    {e : Fin L.numComponents ≃ Fin M.numComponents}
    {e' : Fin L.numComponents ≃ Fin B'.numComponents} {i j : Fin L.numComponents} {ε : ℝ}
    {φ φ' : E → E} (h : L.IsBandedAlong B' e' i j ε φ) (ψ : AmbientIsotopy)
    (hcurve : ∀ k t, ψ.toFun 1 (L.curve k t) = M.curve (e k) t)
    {O : Set E} (hO : IsOpen O) (hcube : φ' '' bandCube ⊆ O) (hφ' : IsBandChart φ')
    (hφ : ∀ q ∈ bandCube, ψ.toFun 1 (φ q) = φ' q)
    (hdφ : ∀ q ∈ bandCube, fderiv ℝ (ψ.toFun 1) (φ q)
      (fderiv ℝ φ q (EuclideanSpace.single 2 1)) = fderiv ℝ φ' q (EuclideanSpace.single 2 1))
    {W : Fin L.numComponents → ℝ → ℝ → E} (hW : ∀ k, ContDiff ℝ ∞ (uncurry (W k)))
    (hWf : ∀ k u, IsFraming (M.curve (e k)) (W k u))
    (hW0 : ∀ k t, W k 0 t = fderiv ℝ (ψ.toFun 1) (L.curve k t) (L.framing k t))
    (hW1 : ∀ k, W k 1 = M.framing (e k))
    (hWs : ∀ u t, M.curve (e i) t ∈ O → W i u t = W i 0 t)
    {C V : ℝ → ℝ → E} (hC : ContDiff ℝ ∞ (uncurry C)) (hV : ContDiff ℝ ∞ (uncurry V))
    (hCp : ∀ u, Periodic (C u) 1) (hCd : ∀ u t, deriv (C u) t ≠ 0)
    (hCinj : ∀ u s t, C u s = C u t → ∃ m : ℤ, t = s + m)
    (hCne : ∀ u k s t, C u s ≠ M.curve k t) (hVf : ∀ u, IsFraming (C u) (V u))
    (hC0 : ∀ t, C 0 t = ψ.toFun 1 (L.pushOff j ε t))
    (hV0 : ∀ t, V 0 t = fderiv ℝ (ψ.toFun 1) (L.pushOff j ε t) (L.framing j t))
    (hC1 : C 1 = M.pushOff (e j) ε) (hV1 : V 1 = M.framing (e j))
    (hstat : ∀ u t, C 0 t ∈ O → C u t = C 0 t ∧ V u t = V 0 t)
    (hback : ∀ u t, C u t ∈ O → C 0 t ∈ O) (hpar : M.IsParallelWidth (e j) ε)
    (hann : ∀ s ∈ Ico 0 ε, ∀ t, ∀ q ∈ bandCube, q 2 = 0 → φ' q ≠ M.pushOff (e j) s t) :
    ∃ (B'' : SpatialFramedLink) (e'' : Fin M.numComponents ≃ Fin B''.numComponents),
      M.IsBandedAlong B'' e'' (e i) (e j) ε φ' ∧
      B'.IsIsotopicVia B'' (e'.symm.trans (e.trans e'')) ∧
      (KeepsFraming (φ '' bandCube) (L.curve i) (deriv (L.curve i))
          (B'.curve (e' i)) (deriv (B'.curve (e' i))) →
        KeepsFraming (φ' '' bandCube) (M.curve (e i)) (deriv (M.curve (e i)))
          (B''.curve (e'' (e i))) (deriv (B''.curve (e'' (e i))))) := by
  classical
  obtain ⟨hij, hwid, hφs, hφi, hφd, hsame, hdis, hsideI, hsideC, hannL, hrange, hinside, hvI, hvC,
    hvB, hkI, hkC⟩ := h
  set Ψ := ψ.toFun 1 with hΨ
  have hinjΨ : Injective Ψ := ψ.injective_at 1
  set a := M.curve (e i) with ha
  set c : ℝ → E := fun t => Ψ (B'.curve (e' i) t) with hc
  set w : ℝ → E := fun t => fderiv ℝ Ψ (B'.curve (e' i) t) (B'.framing (e' i) t) with hw
  set K := φ' '' bandCube with hKdef
  have hKΨ : ∀ x, Ψ x ∈ K ↔ x ∈ φ '' bandCube := fun x =>
    ⟨fun ⟨q, hq, hx⟩ => ⟨q, hq, hinjΨ ((hφ q hq).trans hx)⟩,
      fun ⟨q, hq, hx⟩ => ⟨q, hq, by rw [← hx, hφ q hq]⟩⟩
  have hcubec : IsCompact bandCube := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : E)) (r := 4)).subset fun q hq => ?_)
    · simp only [bandCube, ofPred_forall]
      exact isClosed_iInter fun k =>
        isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs continuous_const
    · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
        Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [abs_le.1 (hq 0), abs_le.1 (hq 1), abs_le.1 (hq 2)]
  have hKc : IsCompact K := hcubec.image hφ'.smooth.continuous
  obtain ⟨F, hFc, hKF, hFO⟩ := exists_compact_between hKc hO hcube
  -- the parents of the moved banded component
  have hcov : ∀ t, c t ∉ K → (∃ s, c t = a s) ∨ ∃ s, c t = C 0 s := fun t ht => by
    have hx : B'.curve (e' i) t ∉ φ '' bandCube := fun hx => ht ((hKΨ _).2 hx)
    rcases (hrange.le ⟨mem_range_self t, hx⟩).1 with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact .inl ⟨s, by rw [ha, ← hcurve, hs]⟩
    · exact .inr ⟨s, by rw [hC0, hs]⟩
  have hkeepI : ∀ t s, c t ∉ K → c t = a s → ∃ q : ℝ, 0 < q ∧ w t = q • W i 0 s :=
      fun t s ht e => by
    have e' : B'.curve (e' i) t = L.curve i s := hinjΨ (e.trans (hcurve i s).symm)
    obtain ⟨q, hq, hqe⟩ := hkI t s (fun hx => ht ((hKΨ _).2 hx)) e'
    exact ⟨q, hq, by simp only [hw]; rw [e', hqe, map_smul, hW0]⟩
  have hkeepC : ∀ t s, c t ∉ K → c t = C 0 s → ∃ q : ℝ, 0 < q ∧ w t = q • V 0 s :=
      fun t s ht e => by
    have e' : B'.curve (e' i) t = L.pushOff j ε s := hinjΨ (e.trans (hC0 s))
    obtain ⟨q, hq, hqe⟩ := hkC t s (fun hx => ht ((hKΨ _).2 hx)) e'
    exact ⟨q, hq, by simp only [hw]; rw [e', hqe, map_smul, hV0]⟩
  have hrevI : ∀ s, a s ∉ K → ∃ t, c t = a s := fun s hs => by
    have hs' : L.curve i s ∉ φ '' bandCube := fun hx => hs (by
      rw [ha, ← hcurve]; exact (hKΨ _).2 hx)
    obtain ⟨t, ht⟩ := (hrange.ge ⟨.inl (mem_range_self s), hs'⟩).1
    exact ⟨t, by simp only [hc, ha]; rw [ht, ← hcurve]⟩
  have hrevC : ∀ s, C 0 s ∉ K → ∃ t, c t = C 0 s := fun s hs => by
    have hs' : L.pushOff j ε s ∉ φ '' bandCube := fun hx => hs (by
      rw [hC0]; exact (hKΨ _).2 hx)
    obtain ⟨t, ht⟩ := (hrange.ge ⟨.inr (mem_range_self s), hs'⟩).1
    exact ⟨t, by simp only [hc]; rw [ht, hC0]⟩
  have hcs : ContDiff ℝ ∞ c := (ψ.smooth_at 1).comp (B'.smooth _)
  have hcper : Periodic c 1 := fun t => by simp [hc, B'.periodic (e' i) t]
  set B₀ := B'.move ψ with hB₀
  have hws : ContDiff ℝ ∞ w := (B₀.isFraming (e' i)).smooth
  have hwp : Periodic w 1 := (B₀.isFraming (e' i)).periodic
  have hcd : ∀ t, deriv c t ≠ 0 := B₀.deriv_ne_zero (e' i)
  -- the link of all parents
  let N : Link :=
    { numComponents := M.numComponents + 1
      curve := Fin.lastCases (C 0) M.curve
      smooth := Fin.lastCases
        (by rw [Fin.lastCases_last]; exact hC.comp (contDiff_const.prodMk contDiff_id))
        (fun k => by simpa using M.smooth k)
      periodic := Fin.lastCases (by simpa using hCp 0) (fun k => by simpa using M.periodic k)
      deriv_ne_zero := Fin.lastCases (by simpa using hCd 0)
        (fun k => by simpa using M.deriv_ne_zero k)
      eq_imp := fun k l s t hst => by
        rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;>
          rcases l.eq_castSucc_or_eq_last with ⟨l, rfl⟩ | rfl <;> simp at hst
        · obtain ⟨rfl, hm⟩ := M.eq_imp k l s t hst
          exact ⟨rfl, hm⟩
        · exact absurd hst.symm (hCne 0 k t s)
        · exact absurd hst (hCne 0 l s t)
        · exact ⟨rfl, hCinj 0 s t hst⟩ }
  have hNk : ∀ k : Fin M.numComponents, N.curve k.castSucc = M.curve k := fun k =>
    Fin.lastCases_castSucc (motive := fun _ => ℝ → E) k
  have hNl : N.curve (Fin.last _) = C 0 := Fin.lastCases_last (motive := fun _ => ℝ → E)
  have hC0s : ContDiff ℝ ∞ fun q : ℝ × ℝ => C 0 q.2 :=
    hC.comp (contDiff_const.prodMk contDiff_snd)
  have hV0s : ContDiff ℝ ∞ fun q : ℝ × ℝ => V 0 q.2 :=
    hV.comp (contDiff_const.prodMk contDiff_snd)
  have hWs0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => W i 0 q.2 :=
    (hW i).comp (contDiff_const.prodMk contDiff_snd)
  obtain ⟨X, hX, hX0, hXF, hXv⟩ := N.exists_prescribed_field
    (f := Fin.lastCases (fun u t => C u t - C 0 t) fun _ _ _ => 0)
    (Fin.lastCases (by simpa [Function.uncurry_def] using hC.sub hC0s)
      fun k => by simpa [Function.uncurry_def] using contDiff_const) (u₀ := 0)
    (fun k t => by rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;> simp)
    hFc.isClosed hO hFO fun k u t hk => by
      rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
      · simp
      · rw [hNl] at hk; simp [(hstat u t hk).1]
  obtain ⟨Y, hY, hY0, hYF, hYv⟩ := N.exists_prescribed_field
    (f := Fin.lastCases (fun u t => V u t - V 0 t) fun k u t =>
      if k = e i then W i u t - W i 0 t else 0)
    (Fin.lastCases (by simpa [Function.uncurry_def] using hV.sub hV0s)
      fun k => by
        by_cases hk : k = e i
        · simpa [Function.uncurry_def, hk] using (hW i).sub hWs0
        · simpa [Function.uncurry_def, hk] using contDiff_const) (u₀ := 0)
    (fun k t => by rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;> simp)
    hFc.isClosed hO hFO fun k u t hk => by
      rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
      · by_cases hki : k = e i
        · subst hki; rw [hNk] at hk; simp [hWs u t hk]
        · simp [hki]
      · rw [hNl] at hk; simp [(hstat u t hk).2]
  obtain ⟨P, hP, -, -, hPv⟩ := N.exists_prescribed_field
    (f := Fin.lastCases (fun u t => (u / ⟪V 0 t, V 0 t⟫) • V 0 t) fun _ u t =>
      (u / ⟪W i 0 t, W i 0 t⟫) • W i 0 t)
    (Fin.lastCases (by
        rw [Fin.lastCases_last]; exact (contDiff_fst.div (hV0s.inner ℝ hV0s) fun q =>
          inner_self_ne_zero.2 fun h0 => (hVf 0).ne_smul_deriv q.2 0 (by simp [h0])).smul hV0s)
      fun k => by
        rw [Fin.lastCases_castSucc]; exact (contDiff_fst.div (hWs0.inner ℝ hWs0) fun q =>
          inner_self_ne_zero.2 fun h0 => (hWf i 0).ne_smul_deriv q.2 0 (by simp [h0])).smul hWs0)
    (u₀ := 0) (fun k t => by rcases k.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;> simp)
    (F := ∅) (U := ∅) isClosed_empty isOpen_empty subset_rfl fun _ _ _ h => h.elim
  -- the pushed component
  set cu : ℝ → ℝ → E := fun u t => c t + X (u, c t) with hcu
  set wu : ℝ → ℝ → E := fun u t => w t + ⟪w t, P (1, c t)⟫ • Y (u, c t) with hwu
  have hcus : ContDiff ℝ ∞ (uncurry cu) :=
    (hcs.comp contDiff_snd).add (hX.comp (contDiff_fst.prodMk (hcs.comp contDiff_snd)))
  have hwus : ContDiff ℝ ∞ (uncurry wu) :=
    (hws.comp contDiff_snd).add ((((hws.comp contDiff_snd).inner ℝ
      (hP.comp (contDiff_const.prodMk (hcs.comp contDiff_snd))))).smul
        (hY.comp (contDiff_fst.prodMk (hcs.comp contDiff_snd))))
  have ptI : ∀ t s, c t = a s → ∀ u, cu u t = a s ∧
      ∀ q : ℝ, w t = q • W i 0 s → wu u t = q • W i u s := by
    intro t s hts u
    have eX := hXv (e i).castSucc u s (fun x => by simp)
    have eY := hYv (e i).castSucc u s fun x => by
      simp [(hWf i u).periodic x, (hWf i 0).periodic x]
    have eP := hPv (e i).castSucc 1 s fun x => by simp [(hWf i 0).periodic x]
    simp only [Fin.lastCases_castSucc, hNk, ← ha, if_true] at eX eY eP
    refine ⟨by simp [hcu, hts, eX], fun q hq => ?_⟩
    have hne : ⟪W i 0 s, W i 0 s⟫ ≠ 0 :=
      inner_self_ne_zero.2 fun h0 => (hWf i 0).ne_smul_deriv s 0 (by simp [h0])
    simp only [hwu, hts, eY, eP, hq, real_inner_smul_left, real_inner_smul_right, one_div]
    match_scalars <;> field_simp; ring
  have ptC : ∀ t s, c t = C 0 s → ∀ u, cu u t = C u s ∧
      ∀ q : ℝ, w t = q • V 0 s → wu u t = q • V u s := by
    intro t s hts u
    have eX := hXv (Fin.last _) u s fun x => by simp [hCp u x, hCp 0 x]
    have eY := hYv (Fin.last _) u s fun x => by
      simp [(hVf u).periodic x, (hVf 0).periodic x]
    have eP := hPv (Fin.last _) 1 s fun x => by simp [(hVf 0).periodic x]
    simp only [Fin.lastCases_last, hNl] at eX eY eP
    refine ⟨by simp [hcu, hts, eX], fun q hq => ?_⟩
    have hne : ⟪V 0 s, V 0 s⟫ ≠ 0 :=
      inner_self_ne_zero.2 fun h0 => (hVf 0).ne_smul_deriv s 0 (by simp [h0])
    simp only [hwu, hts, eY, eP, hq, real_inner_smul_left, real_inner_smul_right, one_div]
    match_scalars <;> field_simp; ring
  have ptF : ∀ t, c t ∈ F → ∀ u, cu u t = c t ∧ wu u t = w t := fun t ht u => by
    simp [hcu, hwu, hXF u _ ht, hYF u _ ht]
  -- where the pushed component lies
  have cls : ∀ u t, (c t ∈ K ∧ cu u t = c t ∧ wu u t = w t) ∨
      (c t ∉ K ∧ cu u t ∉ K ∧ ((∃ s, c t = a s ∧ cu u t = a s) ∨
        ∃ s, c t = C 0 s ∧ cu u t = C u s)) := fun u t => by
    by_cases ht : c t ∈ K
    · exact .inl ⟨ht, ptF t (interior_subset (hKF ht)) u⟩
    refine .inr ⟨ht, ?_⟩
    rcases hcov t ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · have e1 := (ptI t s hs u).1
      exact ⟨by rwa [e1, ← hs], .inl ⟨s, hs, e1⟩⟩
    · have e1 := (ptC t s hs u).1
      refine ⟨fun hK => ?_, .inr ⟨s, hs, e1⟩⟩
      rw [e1, (hstat u s (hback u s (hcube (e1 ▸ hK)))).1, ← hs] at hK
      exact ht hK
  have hdisK : ∀ k, k ≠ i → ∀ x, M.curve (e k) x ∉ K := fun k hk x hx => by
    rw [← hcurve] at hx
    exact disjoint_left.1 (hdis k hk) (mem_range_self x) ((hKΨ _).1 hx)
  have hinj : ∀ u t t', cu u t = cu u t' → ∃ m : ℤ, t' = t + m := fun u t t' hE => by
    refine (B₀.eq_imp (e' i) (e' i) t t' (show c t = c t' from ?_)).2
    rcases cls u t with ⟨hK, e1, -⟩ | ⟨-, hn, h1⟩ <;>
      rcases cls u t' with ⟨hK', e1', -⟩ | ⟨-, hn', h1'⟩
    · exact e1.symm.trans (hE.trans e1')
    · exact absurd (by rw [← hE, e1]; exact hK) hn'
    · exact absurd (hE.trans e1' ▸ hK') hn
    · rcases h1 with ⟨s, hs, e1⟩ | ⟨s, hs, e1⟩ <;>
        rcases h1' with ⟨s', hs', e1'⟩ | ⟨s', hs', e1'⟩
      · rw [hs, hs', ← e1, ← e1', hE]
      · exact absurd ((e1'.symm.trans hE.symm).trans e1) (hCne u _ s' s)
      · exact absurd ((e1.symm.trans hE).trans e1') (hCne u _ s s')
      · obtain ⟨m, hm⟩ := hCinj u s s' (e1.symm.trans (hE.trans e1'))
        rw [hs, hs', hm]
        simpa using ((hCp 0).int_mul m s).symm
  have hne : ∀ u k, k ≠ i → ∀ t x, cu u t ≠ M.curve (e k) x := fun u k hk t x hE => by
    rcases cls u t with ⟨hK, e1, -⟩ | ⟨-, -, ⟨s, -, e1⟩ | ⟨s, -, e1⟩⟩
    · exact hdisK k hk x (hE ▸ e1.symm ▸ hK)
    · exact hk (e.injective (M.eq_imp _ _ x s (hE.symm.trans e1)).1)
    · exact hCne u _ s x (e1.symm.trans hE)
  have hlocI : ∀ t, c t ∉ K → c t ∈ range a → ∃ g : ℝ → ℝ, DifferentiableAt ℝ g t ∧
      deriv g t ≠ 0 ∧ ∀ᶠ x in 𝓝 t, c x ∉ K ∧ c x = a (g x) := fun t ht hta => by
    have hCn : c t ∉ range (C 0) := fun ⟨s, hs⟩ => by
      obtain ⟨x, hx⟩ := hta; exact hCne 0 _ s x (hs.trans hx.symm)
    simpa only [hNk, ← ha] using exists_local_follow N (e i).castSucc hKc.isClosed hcs (hcd t)
      (hCp 0 |>.compact_of_continuous one_ne_zero
        (hC.comp (contDiff_const.prodMk contDiff_id)).continuous).isClosed ht hCn
      fun x hx => by
        rcases hcov x hx with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact .inl ⟨s, by rw [hNk, hs]⟩
        · exact .inr ⟨s, hs.symm⟩
  have hreg : ∀ u t, deriv (cu u) t ≠ 0 ∧ ∀ r : ℝ, wu u t ≠ r • deriv (cu u) t := by
    intro u t
    by_cases ht : c t ∈ K
    · have hev : ∀ᶠ x in 𝓝 t, c x ∈ F :=
        hcs.continuous.continuousAt.preimage_mem_nhds
          (mem_of_superset (isOpen_interior.mem_nhds (hKF ht)) interior_subset)
      have e1 : cu u =ᶠ[𝓝 t] c := hev.mono fun x hx => (ptF x hx u).1
      rw [e1.deriv_eq, (ptF t (interior_subset (hKF ht)) u).2]
      exact ⟨hcd t, (B₀.isFraming (e' i)).ne_smul_deriv t⟩
    by_cases hta : c t ∈ range a
    · obtain ⟨g, hg, hg0, hev⟩ := hlocI t ht hta
      have e1 : cu u =ᶠ[𝓝 t] fun x => a (g x) := hev.mono fun x hx => (ptI x (g x) hx.2 u).1
      have hd : deriv (cu u) t = deriv g t • deriv a (g t) := by
        rw [e1.deriv_eq]
        exact (((M.smooth _).differentiable (by simp) _).hasDerivAt.scomp t hg.hasDerivAt).deriv
      obtain ⟨q, hq, hqe⟩ := hkeepI t (g t) ht hev.self_of_nhds.2
      rw [hd, (ptI t (g t) hev.self_of_nhds.2 u).2 q hqe]
      refine ⟨smul_ne_zero hg0 (M.deriv_ne_zero _ _), fun r hr => ?_⟩
      refine (hWf i u).ne_smul_deriv (g t) (q⁻¹ * r * deriv g t) ?_
      rw [← inv_smul_smul₀ hq.ne' (W i u (g t)), hr, smul_smul, smul_smul]
    · obtain ⟨g, hg, hg0, hev⟩ := exists_local_follow N (Fin.last _) hKc.isClosed hcs (hcd t)
        ((M.periodic (e i)).compact_of_continuous one_ne_zero
          (M.smooth (e i)).continuous).isClosed ht hta
        fun x hx => by
          rcases hcov x hx with ⟨s, hs⟩ | ⟨s, hs⟩
          · exact .inr ⟨s, hs.symm⟩
          · exact .inl ⟨s, by rw [hNl, hs]⟩
      simp only [hNl] at hev
      have e1 : cu u =ᶠ[𝓝 t] fun x => C u (g x) := hev.mono fun x hx => (ptC x (g x) hx.2 u).1
      have hd : deriv (cu u) t = deriv g t • deriv (C u) (g t) := by
        rw [e1.deriv_eq]
        exact (((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          _).hasDerivAt.scomp t hg.hasDerivAt).deriv
      obtain ⟨q, hq, hqe⟩ := hkeepC t (g t) ht hev.self_of_nhds.2
      rw [hd, (ptC t (g t) hev.self_of_nhds.2 u).2 q hqe]
      refine ⟨smul_ne_zero hg0 (hCd u _), fun r hr => ?_⟩
      refine (hVf u).ne_smul_deriv (g t) (q⁻¹ * r * deriv g t) ?_
      rw [← inv_smul_smul₀ hq.ne' (V u (g t)), hr, smul_smul, smul_smul]
  have hcup : ∀ u, Periodic (cu u) 1 := fun u t => by simp [hcu, hcper t]
  have hwup : ∀ u, Periodic (wu u) 1 := fun u t => by simp [hwu, hcper t, hwp t]
  have hwuf : ∀ u, IsFraming (cu u) (wu u) := fun u =>
    ⟨hwus.comp (contDiff_const.prodMk contDiff_id), hwup u, fun t => (hreg u t).2⟩
  -- the family of links
  set H : Fin B'.numComponents → ℝ → ℝ → E := fun l u =>
    if l = e' i then cu u else M.curve (e (e'.symm l)) with hH
  set Wf : Fin B'.numComponents → ℝ → ℝ → E := fun l u =>
    if l = e' i then wu u else W (e'.symm l) u with hWf'
  have hHi : ∀ u, H (e' i) u = cu u ∧ Wf (e' i) u = wu u := fun u => by simp [hH, hWf']
  have hHk : ∀ k, k ≠ i → ∀ u, H (e' k) u = M.curve (e k) ∧ Wf (e' k) u = W k u :=
      fun k hk u => by
    simp [hH, hWf', hk]
  have hl : ∀ l : Fin B'.numComponents, ∃ k, e' k = l := e'.surjective
  have heq : ∀ u l l' s t, H l u s = H l' u t → l = l' ∧ ∃ m : ℤ, t = s + m := by
    intro u l l' s t hst
    obtain ⟨k, rfl⟩ := hl l
    obtain ⟨k', rfl⟩ := hl l'
    by_cases hk : k = i <;> by_cases hk' : k' = i
    · subst hk hk'; rw [(hHi u).1] at hst; exact ⟨rfl, hinj u s t hst⟩
    · subst hk; rw [(hHi u).1, (hHk k' hk' u).1] at hst; exact absurd hst (hne u k' hk' s t)
    · subst hk'; rw [(hHi u).1, (hHk k hk u).1] at hst; exact absurd hst.symm (hne u k hk t s)
    · rw [(hHk k hk u).1, (hHk k' hk' u).1] at hst
      obtain ⟨he, hm⟩ := M.eq_imp _ _ s t hst
      exact ⟨by rw [e.injective he], hm⟩
  have hHs : ∀ l, ContDiff ℝ ∞ (uncurry (H l)) ∧ ContDiff ℝ ∞ (uncurry (Wf l)) ∧
      (∀ u, Periodic (H l u) 1) ∧ (∀ u t, deriv (H l u) t ≠ 0) ∧
      ∀ u, IsFraming (H l u) (Wf l u) := by
    intro l
    obtain ⟨k, rfl⟩ := hl l
    by_cases hk : k = i
    · subst hk
      rw [show H (e' k) = cu from funext fun u => (hHi u).1,
        show Wf (e' k) = wu from funext fun u => (hHi u).2]
      exact ⟨hcus, hwus, hcup, fun u t => (hreg u t).1, hwuf⟩
    · rw [show H (e' k) = fun _ => M.curve (e k) from funext fun u => (hHk k hk u).1,
        show Wf (e' k) = W k from funext fun u => (hHk k hk u).2]
      exact ⟨(M.smooth _).comp contDiff_snd, hW k, fun _ => M.periodic _,
        fun _ => M.deriv_ne_zero _, hWf k⟩
  let B₁ : SpatialFramedLink :=
    { numComponents := B'.numComponents
      curve := fun l => H l 1
      smooth := fun l => (hHs l).1.comp (contDiff_const.prodMk contDiff_id)
      periodic := fun l => (hHs l).2.2.1 1
      deriv_ne_zero := fun l => (hHs l).2.2.2.1 1
      eq_imp := heq 1
      framing := fun l => Wf l 1
      isFraming := fun l => (hHs l).2.2.2.2 1 }
  have hiso : B₀.IsIsotopicVia B₁ (Equiv.refl _) := by
    refine isIsotopicVia_of_family _ (H := H) (W := Wf) (fun l => (hHs l).1) (fun l => (hHs l).2.1)
      (fun l => (hHs l).2.2.1) (fun l => (hHs l).2.2.2.1) heq (fun l => (hHs l).2.2.2.2)
      (fun l => ?_) (fun l => ?_) (fun _ => rfl) fun _ => rfl
    · obtain ⟨k, rfl⟩ := hl l
      funext t
      by_cases hk : k = i
      · subst hk; rw [(hHi 0).1]
        show c t + X (0, c t) = _
        rw [hX0, add_zero]; rfl
      · rw [(hHk k hk 0).1, ← hcurve, ← (hsame k hk).1]; rfl
    · obtain ⟨k, rfl⟩ := hl l
      funext t
      by_cases hk : k = i
      · subst hk; rw [(hHi 0).2]
        show w t + _ • Y (0, c t) = _
        rw [hY0, smul_zero, add_zero]; rfl
      · rw [(hHk k hk 0).2, hW0, ← (hsame k hk).1, ← (hsame k hk).2]; rfl
  have e1i : ∀ k, (e.symm.trans e') (e k) = e' k := fun k => by simp
  have eC : ∀ k, B₁.curve ((e.symm.trans e') (e k)) = H (e' k) 1 ∧
      B₁.framing ((e.symm.trans e') (e k)) = Wf (e' k) 1 := fun k => by
    rw [e1i]; exact ⟨rfl, rfl⟩
  have eCi : B₁.curve ((e.symm.trans e') (e i)) = cu 1 := (eC i).1.trans (hHi 1).1
  have eFi : B₁.framing ((e.symm.trans e') (e i)) = wu 1 := (eC i).2.trans (hHi 1).2
  have hK1 : ∀ t, C 1 t ∈ K → C 0 t = C 1 t ∧ V 1 t = V 0 t := fun t ht =>
    have h0 := hstat 1 t (hback 1 t (hcube ht))
    ⟨h0.1.symm, h0.2⟩
  refine ⟨B₁, e.symm.trans e', ⟨e.injective.ne hij, hpar, hφ'.smooth, hφ'.injective,
    hφ'.deriv_injective, fun k hk => ?_, fun k hk => ?_, ?_, ?_, hann, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, fun hdir => ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective k
    have hk' : k ≠ i := fun h => hk (by rw [h])
    rw [(eC k).1, (eC k).2, (hHk k hk' 1).1, (hHk k hk' 1).2, hW1]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := e.surjective k
    exact disjoint_left.2 fun x ⟨t, ht⟩ hx =>
      hdisK k (fun h => hk (by rw [h])) t (ht ▸ hx)
  · ext q
    refine ⟨fun ⟨⟨t, ht⟩, hq⟩ => hsideI.le ⟨⟨t, hinjΨ ?_⟩, hq⟩, fun hq => ?_⟩
    · rw [hcurve, ht, hφ q hq]
    · obtain ⟨⟨t, ht⟩, hq'⟩ := hsideI.ge hq
      exact ⟨⟨t, by rw [← hcurve, ht, hφ q hq']⟩, hq'⟩
  · rw [← hC1]
    ext q
    refine ⟨fun ⟨⟨t, ht⟩, hq⟩ => hsideC.le ⟨⟨t, hinjΨ ?_⟩, hq⟩, fun hq => ?_⟩
    · rw [← hC0, (hK1 t (ht ▸ mem_image_of_mem _ hq)).1, ht, hφ q hq]
    · obtain ⟨⟨t, ht⟩, hq'⟩ := hsideC.ge hq
      have e0 : C 0 t = φ' q := by rw [hC0, ht, hφ q hq']
      exact ⟨⟨t, by rw [(hstat 1 t (e0 ▸ hcube (mem_image_of_mem _ hq'))).1, e0]⟩, hq'⟩
  · rw [eCi, ← hC1]
    ext x
    refine ⟨fun ⟨⟨t, ht⟩, hx⟩ => ⟨?_, hx⟩, fun ⟨hx', hx⟩ => ⟨?_, hx⟩⟩
    · rcases cls 1 t with ⟨hK, e1, -⟩ | ⟨-, -, ⟨s, -, e1⟩ | ⟨s, -, e1⟩⟩
      · exact absurd (ht ▸ e1 ▸ hK) hx
      · exact .inl ⟨s, e1.symm.trans ht⟩
      · exact .inr ⟨s, e1.symm.trans ht⟩
    · rcases hx' with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · obtain ⟨t, ht⟩ := hrevI s hx
        exact ⟨t, (ptI t s ht 1).1⟩
      · obtain ⟨t, ht⟩ := hrevC s fun h0 => hx (by rwa [(hstat 1 s (hcube h0)).1])
        exact ⟨t, (ptC t s ht 1).1⟩
  · rw [eCi]
    rintro q ⟨⟨t, ht⟩, hq⟩
    rcases cls 1 t with ⟨-, e1, -⟩ | ⟨-, hn, -⟩
    · refine hinside ⟨⟨t, hinjΨ ?_⟩, hq⟩
      rw [hφ q hq, ← ht, e1]
    · exact absurd (ht ▸ mem_image_of_mem _ hq) hn
  · intro t q hq hqe
    have e0 : φ q = L.curve i t := hinjΨ (by rw [hφ q hq, hqe, hcurve])
    obtain ⟨r, hr, hre⟩ := hvI t q hq e0
    refine ⟨r, hr, ?_⟩
    rw [← hW1, hWs 1 t (hcube ⟨q, hq, hqe⟩), hW0, hre, map_smul, ← e0, hdφ q hq]
  · intro t q hq hqe
    rw [← hC1] at hqe
    obtain ⟨eC0, eV0⟩ := hK1 t ⟨q, hq, hqe⟩
    have e0 : φ q = L.pushOff j ε t := hinjΨ (by rw [hφ q hq, hqe, ← eC0, hC0])
    obtain ⟨r, hr, hre⟩ := hvC t q hq e0
    refine ⟨r, hr, ?_⟩
    rw [← hV1, eV0, hV0, hre, map_smul, ← e0, hdφ q hq]
  · rw [eCi, eFi]
    intro t q hq hqe
    rcases cls 1 t with ⟨-, e1, e2⟩ | ⟨-, hn, -⟩
    · have e0 : φ q = B'.curve (e' i) t := hinjΨ (by rw [hφ q hq, hqe, e1])
      obtain ⟨r, hr, hre⟩ := hvB t q hq e0
      refine ⟨r, hr, ?_⟩
      rw [e2]
      simp only [hw]
      rw [hre, map_smul, ← e0, hdφ q hq]
    · exact absurd ⟨q, hq, hqe⟩ hn
  · rw [eCi, eFi]
    intro t s ht hts
    rcases cls 1 t with ⟨hK, e1, -⟩ | ⟨hn, -, ⟨x, hx, e1⟩ | ⟨x, hx, e1⟩⟩
    · exact absurd (e1 ▸ hK) ht
    · have hcs' : c t = a s := hx.trans (e1.symm.trans hts)
      obtain ⟨r, hr, hre⟩ := hkeepI t s hn hcs'
      exact ⟨r, hr, by rw [(ptI t s hcs' 1).2 r hre, hW1]⟩
    · exact absurd (e1.symm.trans hts) (hCne 1 _ x s)
  · rw [eCi, eFi, ← hC1]
    intro t s ht hts
    rcases cls 1 t with ⟨hK, e1, -⟩ | ⟨hn, -, ⟨x, hx, e1⟩ | ⟨x, hx, e1⟩⟩
    · exact absurd (e1 ▸ hK) ht
    · exact absurd (hts.symm.trans e1) (hCne 1 _ s x)
    · obtain ⟨m, hm⟩ := hCinj 1 x s (e1.symm.trans hts)
      have hcs' : c t = C 0 s := by
        rw [hx, hm]; simpa using ((hCp 0).int_mul m x).symm
      obtain ⟨r, hr, hre⟩ := hkeepC t s hn hcs'
      exact ⟨r, hr, by rw [(ptC t s hcs' 1).2 r hre, hV1]⟩
  · have hmove : B'.IsIsotopicVia B₀ (Equiv.refl _) :=
      ⟨ψ, fun _ => .id, fun _ _ => rfl, fun l => (B₀.isFraming l).homotopic_refl⟩
    rw [show e'.symm.trans (e.trans (e.symm.trans e')) =
      (Equiv.refl (Fin B'.numComponents)).trans (Equiv.refl _) from Equiv.ext fun l => by simp]
    exact hmove.trans hiso
  · rw [eCi]
    intro t s ht hts
    rcases cls 1 t with ⟨hK, e1, -⟩ | ⟨hn, -, ⟨x, hx, e1⟩ | ⟨x, hx, e1⟩⟩
    · exact absurd (e1 ▸ hK) ht
    · have hcs' : c t = a s := hx.trans (e1.symm.trans hts)
      have e₀ : B'.curve (e' i) t = L.curve i s := hinjΨ (hcs'.trans (hcurve i s).symm)
      obtain ⟨q, hq, hqe⟩ := hdir t s (fun hx => hn ((hKΨ _).2 hx)) e₀
      obtain ⟨g, -, -, hev⟩ := hlocI t hn ⟨s, hcs'.symm⟩
      have e2 : cu 1 =ᶠ[𝓝 t] c := hev.mono fun x hx =>
        (ptI x (g x) hx.2 1).1.trans hx.2.symm
      have hchain : ∀ (γ : ℝ → E) (u : ℝ), DifferentiableAt ℝ γ u →
          deriv (fun x => Ψ (γ x)) u = fderiv ℝ Ψ (γ u) (deriv γ u) := fun γ u hγ =>
        (((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          hγ.hasDerivAt).deriv
      refine ⟨q, hq, ?_⟩
      rw [e2.deriv_eq, hc, hchain _ t ((B'.smooth _).differentiable (by simp) _), hqe, map_smul,
        e₀, ha, ← funext (hcurve i), hchain _ s ((L.smooth _).differentiable (by simp) _)]
    · exact absurd (e1.symm.trans hts) (hCne 1 _ x s)

end Canon.SpatialFramedLink

end
