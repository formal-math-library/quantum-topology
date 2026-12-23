/-
A knot moved onto paths along a chain of arcs of one level, and into the level if they close up.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Basic
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Band
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SlabMove

/-!
# The knot along a chain of arcs

An isotopy puts the stretches of the knot cut off by a chain of arcs on paths along the arcs. The
sweep of the new knot by short orbits is then embedded, so the new knot may be pushed along the
flow; if the chain goes round the whole knot, this puts it into the level or into any near one.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsArcChain.exists_isotopic_paths`
* `Manifold3.SeifertIsotopy.Thin.IsPathKnot.linearIndependent_sweep`
* `Manifold3.SeifertIsotopy.Thin.IsArcChain.exists_isotopic_into_level`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : Type*} {h : M → ℝ} {γ γ₁ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {t u₀ η σ δ : ℝ}
  {A B e μ u₁ u₂ : ι → ℝ} {w : ι → ℝ → ℝ × ℝ} {S : ι → ℝ × ℝ → M} {c : ι → ℝ → ℝ × ℝ}
  {Θ : ℝ → M → M} {V : Set M}

/-- The knot `γ₁` is `γ` with the stretches cut off by the arcs put on the paths. -/
structure IsPathKnot (γ γ₁ : ℝ → M) (A B : ι → ℝ) (S : ι → ℝ × ℝ → M) (c : ι → ℝ → ℝ × ℝ)
    (u₁ u₂ : ι → ℝ) : Prop where
  period : Periodic γ₁ 1
  smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁
  injective : ∀ s r, γ₁ s = γ₁ r → ∃ k : ℤ, r = s + k
  immersed : ∀ s, curveVelocity γ₁ s ≠ 0
  on_stretch : ∀ i, ∀ u ∈ Icc (A i) (B i), γ₁ u = S i (c i u)
  off : ∀ u : ℝ, (∀ i, ∀ k : ℤ, u + k ∉ Icc (u₁ i) (u₂ i)) → γ₁ u = γ u

section

variable (SC : IsSheetChain h γ t Θ V δ u₀ A B S)
include SC

/-- An end of an arc is on the open stretch of no arc. -/
theorem IsSheetChain.add_int_notMem {i : ι} {x : ℝ} (hx : x = A i ∨ x = B i) (j : ι) (k : ℤ) :
    x + k ∉ Ioo (A j) (B j) := by
  intro hv
  have := (SC.sheet i).lt
  have := (SC.sheet j).lt
  have := SC.window i
  have := SC.window j
  have hk : x = x + k := by
    rcases hx with rfl | rfl <;>
      exact eq_of_eq_add_int (k := k) rfl (by linarith [hv.1, hv.2]) (by linarith [hv.1, hv.2])
  rw [← hk] at hv
  rcases eq_or_ne i j with rfl | hne
  · rcases hx with rfl | rfl
    · exact lt_irrefl _ hv.1
    · exact lt_irrefl _ hv.2
  · rcases SC.order i j hne with h | h <;> rcases hx with rfl | rfl <;> linarith [hv.1, hv.2]

/-- Beside the crossings a path is the knot. -/
theorem IsSheetChain.path_eq_knot {i : ι} {r : ℝ}
    (hc : IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i)) (hr : r ≤ u₁ i ∨ u₂ i ≤ r) :
    S i (c i r) = γ r := by
  rcases hr with h | h
  · rw [hc.apply_of_le r h, (SC.sheet i).left, add_sub_cancel]
  · rw [hc.apply_of_ge r h, (SC.sheet i).right, add_sub_cancel]

variable [Finite ι] (hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i))
  (P : IsPathKnot γ γ₁ A B S c u₁ u₂)
include hc P

/-- Off the crossing parts the new knot is the path beside it. -/
theorem IsPathKnot.eventuallyEq_of_off {i : ι} {u : ℝ}
    (hu : ∀ j, ∀ k : ℤ, u + k ∉ Icc (u₁ j) (u₂ j)) (hu' : u < u₁ i ∨ u₂ i < u) :
    γ₁ =ᶠ[𝓝 u] fun r => S i (c i r) := by
  set K := ⋃ j, Icc (u₁ j) (u₂ j)
  have hKw : K ⊆ Ico u₀ (u₀ + 1) := iUnion_subset fun j v hv =>
    ⟨by linarith [hv.1, (hc j).left, (SC.window j).1],
      by linarith [hv.2, (hc j).right, (SC.window j).2]⟩
  have hiff : ∀ v : ℝ, (∀ j, ∀ k : ℤ, v + k ∉ Icc (u₁ j) (u₂ j)) ↔ inWindow u₀ v ∉ K := by
    refine fun v => ⟨fun hv hm => ?_, fun hv j k hm => hv ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact hv j (-⌊v - u₀⌋) (by simpa [inWindow, sub_eq_add_neg] using hj)
    · rw [← inWindow_add_int u₀ v k, inWindow_of_mem (hKw (mem_iUnion.2 ⟨j, hm⟩))]
      exact mem_iUnion.2 ⟨j, hm⟩
  have h1 : ∀ᶠ v in 𝓝 u, inWindow u₀ v ∉ K :=
    (isClosed_setOf_inWindow_mem (isCompact_iUnion fun j => isCompact_Icc) hKw
      ).isOpen_compl.mem_nhds ((hiff u).1 hu)
  have h2 : ∀ᶠ v in 𝓝 u, v ≤ u₁ i ∨ u₂ i ≤ v := by
    rcases hu' with h | h
    · exact (eventually_of_mem (Iio_mem_nhds h) fun v hv => Or.inl (le_of_lt hv))
    · exact (eventually_of_mem (Ioi_mem_nhds h) fun v hv => Or.inr (le_of_lt hv))
  filter_upwards [h1, h2] with v hv hv'
  rw [P.off v ((hiff v).2 hv), SC.path_eq_knot (hc i) hv']

/-- On the stretch of an arc, ends included, the new knot is the path. -/
theorem IsPathKnot.eventuallyEq {i : ι} {u : ℝ} (hu : u ∈ Icc (A i) (B i)) :
    γ₁ =ᶠ[𝓝 u] fun r => S i (c i r) := by
  have hend : ∀ x, x = A i ∨ x = B i → ∀ j, ∀ k : ℤ, x + k ∉ Icc (u₁ j) (u₂ j) :=
    fun x hx j k hm => SC.add_int_notMem hx j k
      ⟨by linarith [hm.1, (hc j).left], by linarith [hm.2, (hc j).right]⟩
  rcases hu.1.eq_or_lt with rfl | h1
  · exact P.eventuallyEq_of_off SC hc (hend _ (Or.inl rfl)) (Or.inl (hc i).left)
  rcases hu.2.eq_or_lt with rfl | h2
  · exact P.eventuallyEq_of_off SC hc (hend _ (Or.inr rfl)) (Or.inr (hc i).right)
  exact eventually_of_mem (Ioo_mem_nhds h1 h2) fun r hr => P.on_stretch i r (Ioo_subset_Icc_self hr)

omit [Finite ι] in
/-- **The sweep of the new knot is immersed.** -/
theorem IsPathKnot.linearIndependent_sweep [IsManifold (𝓡 3) ∞ M]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (H : IsSeparation Θ V A B S η σ δ) {i : ι} {u : ℝ} {k : ℤ}
    (hu : IsBeside A B σ i (u + k)) (he : γ₁ =ᶠ[𝓝 (u + k)] fun r => S i (c i r)) :
    LinearIndependent ℝ ![curveVelocity γ₁ u, curveVelocity (fun s => Θ s (γ₁ u)) 0] := by
  have he' : γ₁ =ᶠ[𝓝 u] fun r => S i (c i (r + k)) :=
    ((continuous_id.add continuous_const).continuousAt.eventually he).mono fun r hr =>
      (by simpa using ((P.period.int_mul k) r).symm : γ₁ r = γ₁ (r + k)).trans hr
  have hvel : curveVelocity γ₁ u = curveVelocity (fun r => S i (c i r)) (u + k) := by
    rw [curveVelocity, he'.mfderiv_eq]
    exact curveVelocity_comp (k := fun r => r + (k : ℝ))
      (((SC.sheet i).smooth.comp (hc i).smooth.contMDiff).mdifferentiableAt (by simp))
      ((hasDerivAt_id u).add_const _)
  rw [hvel, he'.self_of_nhds]
  exact H.linearIndependent_path SC hh hc hu

end

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [Finite ι]

/-- **The knot is moved onto paths along a chain of arcs.** -/
theorem IsArcChain.exists_isotopic_paths (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (Bd : IsBandMap γ α a) (C : IsArcChain h γ α a t u₀ A B e μ w)
    (SC : IsSheetChain h γ t Θ V δ u₀ A B fun i => arcSheet a (α : ℝ)⁻¹ (w i))
    (H : IsSeparation Θ V A B (fun i => arcSheet a (α : ℝ)⁻¹ (w i)) η σ δ)
    (hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i)) :
    ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧
      IsPathKnot γ (T ∘ γ) A B (fun i => arcSheet a (α : ℝ)⁻¹ (w i)) c u₁ u₂ := by
  classical
  set lam := (α : ℝ)⁻¹
  set S : ι → ℝ × ℝ → M := fun i => arcSheet a lam (w i)
  set O := ⋃ i, Ioo (A i) (B i)
  set N := ⋃ i, Ioo (u₁ i) (u₂ i)
  have hsubI : ∀ i, Icc (u₁ i) (u₂ i) ⊆ Ioo (A i) (B i) := fun i =>
    Icc_subset_Ioo (hc i).left (hc i).right
  have hNc : closure N ⊆ ⋃ i, Icc (u₁ i) (u₂ i) := closure_minimal
    (iUnion_mono fun i => Ioo_subset_Icc_self)
    (isCompact_iUnion fun i => isCompact_Icc).isClosed
  have hOw : O ⊆ Ioo u₀ (u₀ + 1) :=
    iUnion_subset fun i => Ioo_subset_Ioo (C.window i).1 (C.window i).2
  have huniq : ∀ {i j v}, v ∈ Ioo (A i) (B i) → v ∈ Ioo (A j) (B j) → i = j := by
    intro i j v hi hj
    by_contra hne
    rcases C.order i j hne with h | h <;> linarith [hi.1, hi.2, hj.1, hj.2]
  set b : ι → ℝ → ℝ × ℝ := fun i u => w i (c i u).1 + (0, lam * (c i u).2)
  have hab : ∀ i u, a (b i u) = S i (c i u) := fun i u => rfl
  set L : ℝ → ℝ × ℝ := fun u =>
    if hu : ∃ i, u ∈ Ioo (A i) (B i) then (e hu.choose, lam * u + μ hu.choose) else 0
  set cb : ℝ → ℝ × ℝ := fun u => if hu : ∃ i, u ∈ Ioo (A i) (B i) then b hu.choose u else 0
  have heq : ∀ i, ∀ u ∈ Ioo (A i) (B i),
      L =ᶠ[𝓝 u] (fun r => (e i, lam * r + μ i)) ∧ cb =ᶠ[𝓝 u] b i := by
    intro i u hu
    have key : ∀ᶠ r in 𝓝 u, ∃ hr : ∃ i, r ∈ Ioo (A i) (B i), hr.choose = i :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr =>
        ⟨⟨i, hr⟩, huniq (Exists.choose_spec (⟨i, hr⟩ : ∃ i, r ∈ Ioo (A i) (B i))) hr⟩
    constructor <;> filter_upwards [key] with r ⟨hr, hri⟩ <;>
      simp only [L, cb, dif_pos hr, hri]
  have hbs : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    ((C.arc i).smooth.comp (contDiff_fst.comp (hc i).smooth)).add
      (contDiff_const.prodMk (contDiff_const.mul (contDiff_snd.comp (hc i).smooth)))
  have hfix : ∀ i u, u ≤ u₁ i ∨ u₂ i ≤ u → b i u = (e i, lam * u + μ i) := by
    intro i u hu
    rcases hu with hu | hu
    · simp only [b, (hc i).apply_of_le u hu, C.left]
      ext <;> simp [lam]
      ring
    · simp only [b, (hc i).apply_of_ge u hu, C.right]
      ext <;> simp [lam]
      ring
  have hbeside : ∀ {i u}, u ∈ Ioo (A i) (B i) → IsBeside A B σ i u := fun hu =>
    Or.inl (Ioo_subset_Icc_self hu)
  obtain ⟨T, hT, hTO, hTout⟩ := Bd.exists_isotopic_replace o
    (isOpen_iUnion fun i => isOpen_Ioo)
    ((isCompact_iUnion fun i => isCompact_Icc).of_isClosed_subset isClosed_closure hNc)
    (hNc.trans (iUnion_mono hsubI)) hOw (L := L) (c := cb) (N := N)
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact ((contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add
        contDiff_const)).contDiffAt.congr_of_eventuallyEq (heq i u hi).1).contDiffWithinAt)
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact ((hbs i).contDiffAt.congr_of_eventuallyEq (heq i u hi).2).contDiffWithinAt)
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [(heq i u hi).1.self_of_nhds]
      exact (abs_eq zero_le_one).1 (C.abs_edge i))
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [(heq i u hi).1.self_of_nhds]
      exact C.edge i u)
    (fun u hu huN => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [(heq i u hi).1.self_of_nhds, (heq i u hi).2.self_of_nhds]
      refine hfix i u (or_iff_not_imp_left.2 fun h1 => not_lt.1 fun h2 => huN ?_)
      exact mem_iUnion.2 ⟨i, not_le.1 h1, h2⟩)
    (fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [(heq i u (hsubI i (Ioo_subset_Icc_self hi))).2.self_of_nhds]
      simpa [b] using (C.arc i).inside _ (abs_lt.1 ((hc i).inside u hi)))
    (fun u hu r hr k he => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      obtain ⟨j, hj⟩ := mem_iUnion.1 hr
      have hi' := hsubI i (Ioo_subset_Icc_self hi)
      have hj' := hsubI j (Ioo_subset_Icc_self hj)
      have h' := congrArg a he
      rw [(heq i u hi').2.self_of_nhds, (heq j r hj').2.self_of_nhds,
        show a (b j r + (0, (k : ℝ))) = a (b j r) by simpa using Bd.period.zsmul k (b j r),
        hab, hab] at h'
      obtain ⟨-, n, hn⟩ := H.eq_of_sweep_eq hc (hbeside hi') (hbeside hj')
        (s := 0) (r := 0) (by simpa using H.pos.le) (by simpa using H.pos.le)
        (by rw [SC.flow.map_zero, SC.flow.map_zero]; exact h')
      exact eq_of_eq_add_int hn
        (by linarith [(hOw (mem_iUnion.2 ⟨i, hi'⟩)).1, (hOw (mem_iUnion.2 ⟨j, hj'⟩)).2])
        (by linarith [(hOw (mem_iUnion.2 ⟨i, hi'⟩)).2, (hOw (mem_iUnion.2 ⟨j, hj'⟩)).1]))
    (fun u hu h0 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      rw [(heq i u hi).2.deriv_eq] at h0
      have hz := curveVelocity_comp (Φ := a) (k := b i) (Bd.smooth.mdifferentiableAt (by simp))
        ((hbs i).differentiable (by simp) u).hasDerivAt
      rw [h0] at hz
      exact (H.linearIndependent_path SC hh hc (hbeside hi)).ne_zero 0
        (hz.trans (map_zero (sheetDifferential a (b i u)))))
  have hBd := Bd.comp_diffeomorph T
  have hfixed : ∀ u : ℝ, (∀ i, ∀ k : ℤ, u + k ∉ Icc (u₁ i) (u₂ i)) → T (γ u) = γ u := by
    intro u hu
    have h1 : T (γ (inWindow u₀ u)) = T (γ u) := apply_inWindow hBd.knot_period u₀ u
    rw [← h1, ← apply_inWindow Bd.knot_period u₀ u]
    set v := inWindow u₀ u
    by_cases hv : v ∈ O
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      rw [hTO v hv, (heq i v hi).2.self_of_nhds]
      refine (congrArg a (hfix i v ?_)).trans (C.edge i v)
      refine or_iff_not_imp_left.2 fun h1 => not_lt.1 fun h2 => hu i (-⌊u - u₀⌋) ?_
      have hv' : v = u + ((-⌊u - u₀⌋ : ℤ) : ℝ) := by simp [v, inWindow, sub_eq_add_neg]
      exact hv' ▸ ⟨(not_le.1 h1).le, h2.le⟩
    · exact hTout v (inWindow_mem _ _) hv
  refine ⟨T, hT, hBd.knot_period, hBd.knot_smooth, hBd.knot_injective, hBd.knot_immersed,
    fun i u hu => ?_, hfixed⟩
  by_cases hu' : u ∈ Ioo (A i) (B i)
  · show T (γ u) = _
    rw [hTO u (mem_iUnion.2 ⟨i, hu'⟩), (heq i u hu').2.self_of_nhds, hab]
  have hend : u = A i ∨ u = B i := by
    rcases hu.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hu.2.antisymm (not_lt.1 fun h' => hu' ⟨h, h'⟩))
  show T (γ u) = _
  rw [hfixed u fun j k hm => SC.add_int_notMem hend j k (hsubI j hm),
    SC.path_eq_knot (hc i) (by rcases hend with rfl | rfl
                               · exact Or.inl (hc i).left.le
                               · exact Or.inr (hc i).right.le)]

/-- **A chain of arcs round the whole knot puts it into its level and into every near one.** -/
theorem IsArcChain.exists_isotopic_into_level (o : Manifold.Orientation (𝓡 3) M)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Bd : IsBandMap γ α a)
    (C : IsArcChain h γ α a t u₀ A B e μ w)
    (hcover : ∀ u : ℝ, ∃ i, ∃ k : ℤ, u + k ∈ Icc (A i) (B i)) :
    ∃ ρ > 0, ∀ s, |s| < ρ → ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧ ∀ u, h (T (γ u)) = t + s := by
  obtain ⟨Θ, V, δ, SC⟩ := C.exists_isSheetChain Bd hh
  obtain ⟨η, σ, H⟩ := SC.exists_isSeparation
  set S : ι → ℝ × ℝ → M := fun i => arcSheet a (α : ℝ)⁻¹ (w i)
  have hσδ := H.le
  have hbox : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ σ ∧ ∀ i (p : ℝ × ℝ), |p.1| ≤ 1 → |p.2| ≤ ε →
      |h (S i p) - t| < σ / 2 := by
    refine Filter.Eventually.and ((Ioc_mem_nhdsGT H.pos : Ioc 0 σ ∈ 𝓝[>] (0 : ℝ)) |>
      fun hm => mem_of_superset hm fun ε hε => hε.2) (eventually_all.2 fun i => ?_)
    filter_upwards [self_mem_nhdsWithin, eventually_box_subset
      (W := {p : (ℝ × ℝ) × ℝ | |h (S i p.1) - t| < σ / 2})
      (isOpen_lt (((hh.continuous.comp ((SC.sheet i).smooth.continuous.comp continuous_fst)).sub
        continuous_const).abs) continuous_const) fun y hy => by
          show |h (S i (y, 0)) - t| < σ / 2
          rw [(SC.sheet i).level y hy]
          simpa using H.pos] with ε hε0 hε p a b
    exact hε (p, 0) a b (by rw [abs_zero]; exact le_of_lt hε0)
  obtain ⟨ε, ⟨hεσ, hε⟩, hε0⟩ := (hbox.and self_mem_nhdsWithin).exists
  choose c u₁ u₂ hc₀ using fun i => exists_sheetPath (C.lt i) H.width_mem (ε := ε) hε0
  have hc : ∀ i, IsSheetPath (A i) (B i) η σ (c i) (u₁ i) (u₂ i) := fun i =>
    { hc₀ i with small := fun u hu => ((hc₀ i).small u hu).trans hεσ }
  obtain ⟨T₁, hT₁, P⟩ := C.exists_isotopic_paths o hh Bd SC H hc
  set γ₁ := T₁ ∘ γ
  have hnear : ∀ u, |h (γ₁ u) - t| < σ / 2 := fun u => by
    obtain ⟨i, k, hk⟩ := hcover u
    rw [show γ₁ u = γ₁ (u + k) by simpa using ((P.period.int_mul k) u).symm,
      P.on_stretch i _ hk]
    exact hε i _ ((hc₀ i).abs_fst_le _) ((hc₀ i).small _ hk)
  have hV : ∀ u, γ₁ u ∈ V := fun u => by
    obtain ⟨i, k, hk⟩ := hcover u
    rw [show γ₁ u = γ₁ (u + k) by simpa using ((P.period.int_mul k) u).symm,
      P.on_stretch i _ hk]
    exact H.mem i _ ((hc i).abs_fst_le _) ((hc i).small _ hk)
  -- a point near which the new knot is in the level
  obtain ⟨i₀, k₀, hk₀⟩ := hcover 0
  obtain ⟨m, hm, hm0⟩ : (0 : ℝ) ∈ (fun u => (c i₀ u).1) '' Ioo (A i₀) (B i₀) :=
    intermediate_value_Ioo (C.lt i₀).le (hc i₀).smooth.continuous.fst.continuousOn
      ⟨by simp [(hc i₀).apply_of_le (A i₀) (hc i₀).left.le],
        by simp [(hc i₀).apply_of_ge (B i₀) (hc i₀).right.le]⟩
  obtain ⟨d, hd, hd1, hflat⟩ : ∃ d : ℝ, 0 < d ∧ 8 * d < 1 ∧
      ∀ u, |u - m| < 4 * d → h (γ₁ u) = t := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (Filter.Eventually.and (Ioo_mem_nhds hm.1 hm.2)
      (((hc i₀).smooth.continuous.fst.abs.continuousAt (x := m)).eventually
        (gt_mem_nhds (show |(c i₀ m).1| < 1 - η by
          rw [show (c i₀ m).1 = 0 from hm0, abs_zero]
          linarith [H.width_mem.2]))) : ∀ᶠ u in 𝓝 m, u ∈ Ioo (A i₀) (B i₀) ∧ |(c i₀ u).1| < 1 - η)
    refine ⟨min r 1 / 16, by positivity, by linarith [min_le_right r 1], fun u hu => ?_⟩
    obtain ⟨hu1, hu2⟩ := hball (show dist u m < r by
      rw [Real.dist_eq]; linarith [min_le_left r 1])
    have hτ : (c i₀ u).2 = 0 := by_contra fun hne =>
      absurd ((hc i₀).near_ends u hne) (not_le.2 hu2)
    rw [P.on_stretch i₀ u (Ioo_subset_Icc_self hu1),
      show c i₀ u = ((c i₀ u).1, 0) from Prod.ext rfl hτ]
    exact (SC.sheet i₀).level _ (abs_le.1 ((hc i₀).abs_fst_le u))
  set q : ℝ → ℝ := fun u => t - h (γ₁ u)
  set O := Ioo (m + d) (m + 1 - d)
  set N := {u | u ∈ O ∧ q u ≠ 0}
  have hNI : closure N ⊆ Icc (m + 2 * d) (m + 1 - 2 * d) := by
    refine closure_minimal (fun u hu => ?_) isClosed_Icc
    constructor <;> by_contra hcon <;> refine hu.2 ?_ <;> simp only [q, sub_eq_zero]
    · exact (hflat u (abs_lt.2 ⟨by linarith [hu.1.1], by linarith⟩)).symm
    · rw [show γ₁ u = γ₁ (u - 1) from (P.period.sub_eq u).symm]
      exact (hflat (u - 1) (abs_lt.2 ⟨by linarith, by linarith [hu.1.2]⟩)).symm
  have hweak : ∀ {u v s r : ℝ}, |s| ≤ σ → |r| ≤ σ → Θ s (γ₁ u) = Θ r (γ₁ v) →
      s = r ∧ ∃ n : ℤ, v = u + n := by
    intro u v s r hs hr he
    obtain ⟨i, k, hk⟩ := hcover u
    obtain ⟨j, l, hl⟩ := hcover v
    rw [show γ₁ u = γ₁ (u + k) by simpa using ((P.period.int_mul k) u).symm,
      show γ₁ v = γ₁ (v + l) by simpa using ((P.period.int_mul l) v).symm,
      P.on_stretch i _ hk, P.on_stretch j _ hl] at he
    obtain ⟨h1, n, hn⟩ := H.eq_of_sweep_eq hc (Or.inl hk) (Or.inl hl) hs hr he
    exact ⟨h1, k + n - l, by push_cast; linarith⟩
  have hγ₁ : ∀ u, LinearIndependent ℝ
      ![curveVelocity γ₁ u, curveVelocity (fun s => Θ s (γ₁ u)) 0] := fun u => by
    obtain ⟨i, k, hk⟩ := hcover u
    exact P.linearIndependent_sweep SC hc hh H (Or.inl hk) (P.eventuallyEq SC hc hk)
  have hqσ : ∀ u, |q u| < σ := fun u => by
    show |t - h (γ₁ u)| < σ
    rw [abs_sub_comm]
    linarith [hnear u, H.pos]
  obtain ⟨f, hf, hfO, hfout⟩ := exists_isotopic_shift o P.smooth P.period P.injective P.immersed
    SC.flow.smooth SC.flow.map_zero (σ := σ) (u₀ := m) (O := O) (N := N) isOpen_Ioo
    (isCompact_Icc.of_isClosed_subset isClosed_closure hNI)
    (hNI.trans (Icc_subset_Ioo (by linarith) (by linarith)))
    (Ioo_subset_Ioo (by linarith) (by linarith))
    ((contDiff_const.sub (hh.comp P.smooth).contDiff).contDiffOn) H.pos (fun u _ => hqσ u)
    (fun u hu hN => by_contra fun h0 => hN ⟨hu, h0⟩) (fun u hu => hu.2)
    (fun z hz z' hz' he => by
      obtain ⟨h1, n, hn⟩ := hweak (abs_lt.2 hz.2).le (abs_lt.2 hz'.2).le he
      exact Prod.ext (eq_of_eq_add_int hn (by linarith [hz.1.1, hz'.1.2])
        (by linarith [hz.1.2, hz'.1.1])) h1)
    (fun z hz => injective_mfderiv_sweep SC.flow.smooth SC.flow.map_zero SC.flow.map_add P.smooth
      (hγ₁ z.1) z.2)
    (fun s hs u hu r hr hrO he => by
      obtain ⟨h1, n, hn⟩ := hweak (u := u) (v := r) (s := s * q u) (r := 0) (by
        rw [abs_mul, abs_of_pos hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hqσ u).le)
        (by simpa using H.pos.le) (he.trans (SC.flow.map_zero _).symm)
      exact hu.2 ((mul_eq_zero.1 h1).resolve_left hs.1.ne'))
  have hlevel : ∀ u ∈ Ico m (m + 1), f (γ₁ u) = Θ (q u) (γ₁ u) := fun u hu => by
    by_cases huO : u ∈ O
    · exact hfO u huO
    · have hq0 : q u = 0 := by
        simp only [q, sub_eq_zero]
        rcases lt_or_ge u (m + 2 * d) with h' | h'
        · exact (hflat u (abs_lt.2 ⟨by linarith [hu.1], by linarith⟩)).symm
        · rw [show γ₁ u = γ₁ (u - 1) from (P.period.sub_eq u).symm]
          have hu' : m + 1 - d ≤ u := not_lt.1 fun h'' => huO ⟨by linarith, h''⟩
          exact (hflat (u - 1) (abs_lt.2 ⟨by linarith, by linarith [hu.2]⟩)).symm
      rw [hfout u hu huO, hq0, SC.flow.map_zero]
  refine ⟨σ / 2, half_pos H.pos, fun s hs => ?_⟩
  obtain ⟨T₂, hT₂, hT₂e⟩ :=
    exists_isotopic_flow SC.flow.smooth SC.flow.map_zero SC.flow.map_add s
  refine ⟨(T₁.trans f).trans T₂, ?_, fun u => ?_⟩
  · rw [show ((T₁.trans f).trans T₂).toHomeomorph =
        T₂.toHomeomorph * (f.toHomeomorph * T₁.toHomeomorph) from Homeomorph.ext fun x => rfl]
    exact hT₂.mul_one (hf.mul_one hT₁)
  have hv := inWindow_mem m u
  have hval : h (Θ (s + q (inWindow m u)) (γ₁ (inWindow m u))) = t + s := by
    rw [SC.flow.height _ (hV _) _ ((abs_add_le _ _).trans ?_)]
    · simp only [q]
      ring
    · have := hnear (inWindow m u)
      rw [abs_sub_comm] at this
      show |s| + |t - h (γ₁ (inWindow m u))| ≤ δ
      linarith
  show h (T₂ (f (γ₁ u))) = t + s
  rw [hT₂e, ← apply_inWindow P.period m u,
    hlevel _ hv, ← SC.flow.map_add]
  exact hval

end Manifold3.SeifertIsotopy.Thin
