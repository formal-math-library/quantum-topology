/-
Families of core systems built in a chart: gluing over a window, families read in a chart,
straight-line interpolation, open subsets, and the comparison of the classes of two framed links
along such a family.
-/
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.BandFamilyOpens

/-!
# Families of cores built in a chart

Explicit isotopies of the cores of a framed link are usually drawn in a chart: a piece of the
link lying in a chart domain is moved there, and the rest of the link stands still.  This file
turns such a picture into a family of core systems (`Skein.Fibred.IsCoreFamily`), hence into a
relation between the classes of framed links: two framed links whose cores are joined by a family
of core systems have classes differing by a power of `-A³`.

## Main statements

* `Skein.Fibred.isCoreSystem_normed_iff`: core systems of a normed space, by derivatives.
* `Skein.Fibred.IsCoreSystem.of_subtype_val`, `Skein.Fibred.IsCoreFamily.of_subtype_val`: core
  systems and families of an open subset are those of the ambient manifold with values in it.
* `Skein.Fibred.isCoreFamily_ite`: a family of curves defined over a window of parameters, which
  agrees with a core system near the ends of the window, glues with the core system.
* `Skein.Fibred.isCoreFamily_chart`: the same for a family read in a chart.
* `Skein.Fibred.exists_isCoreFamily_interp`: straight-line interpolation in a chart.
* `Skein.Fibred.exists_zpow_smul_mk_eq_of_iUnion_range_eq`,
  `Skein.Fibred.exists_zpow_smul_mk_eq_of_isCoreFamily`: two framed links with the same core
  points, or with cores joined by a family of core systems, have classes differing by a power
  of `-A³`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {U : TopologicalSpace.Opens N}

/-- A system of curves of an open subset which is a core system of the ambient manifold is a
core system of the open subset. -/
theorem IsCoreSystem.of_subtype_val {n : ℕ} {c : Fin n → ℝ → U}
    (hc : IsCoreSystem I (fun i s => (c i s : N))) : IsCoreSystem I c := by
  obtain ⟨hsm, hper, hder, hinj, hint⟩ := hc
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i) := fun i =>
    (ContMDiff.subtypeVal_comp_iff U (c i)).1 (hsm i)
  refine ⟨hsm', fun i s => Subtype.ext (hper i s), fun i s => ?_,
    fun i j s s' h => hinj i j s s' (congrArg Subtype.val h),
    fun i s => (isInteriorPoint_opens_iff _).2 (hint i s)⟩
  have h1 : MDifferentiableAt I I (Subtype.val : U → N) (c i s) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (c i) s := (hsm' i).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun s => (c i s : N)) s =
      (mfderiv I I (Subtype.val : U → N) (c i s)).comp (mfderiv 𝓘(ℝ, ℝ) I (c i) s) :=
    mfderiv_comp s h1 h2
  have h4 := hder i s
  rw [h3] at h4
  exact Function.Injective.of_comp h4

/-- A core system of an open subset is a core system of the ambient manifold. -/
theorem IsCoreSystem.subtype_val {n : ℕ} {c : Fin n → ℝ → U} (hc : IsCoreSystem I c) :
    IsCoreSystem I (fun i s => (c i s : N)) := by
  obtain ⟨hsm, hper, hder, hinj, hint⟩ := hc
  refine ⟨fun i => contMDiff_subtype_val.comp (hsm i), fun i s => congrArg Subtype.val (hper i s),
    fun i s => ?_, fun i j s s' h => hinj i j s s' (Subtype.ext h),
    fun i s => (isInteriorPoint_opens_iff _).1 (hint i s)⟩
  have h1 : MDifferentiableAt I I (Subtype.val : U → N) (c i s) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I (c i) s := (hsm i).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun s => (c i s : N)) s =
      (mfderiv I I (Subtype.val : U → N) (c i s)).comp (mfderiv 𝓘(ℝ, ℝ) I (c i) s) :=
    mfderiv_comp s h1 h2
  rw [h3, Manifold.mfderiv_opens_subtype_val]
  exact hder i s

/-- A family of systems of curves of an open subset which is a family of core systems of the
ambient manifold is a family of core systems of the open subset. -/
theorem IsCoreFamily.of_subtype_val {n : ℕ} {C : ℝ → Fin n → ℝ → U}
    (hC : IsCoreFamily I (fun u i s => (C u i s : N))) : IsCoreFamily I C :=
  ⟨fun i => (ContMDiff.subtypeVal_comp_iff U (fun q : ℝ × ℝ => C q.1 i q.2)).1 (hC.1 i),
    fun u hu => IsCoreSystem.of_subtype_val (hC.2 u hu)⟩

end Opens

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of a curve of a normed space is injective exactly when its velocity does
not vanish. -/
theorem injective_mfderiv_curve_iff {f : ℝ → V} {s : ℝ} :
    Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f s) ↔ deriv f s ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  change Injective (fderiv ℝ f s : ℝ → V) ↔ _
  constructor
  · intro h h0
    have h1 : (fderiv ℝ f s : ℝ → V) 1 = (fderiv ℝ f s : ℝ → V) 0 := by
      rw [fderiv_apply_one_eq_deriv, h0, map_zero]
    exact one_ne_zero (h h1)
  · intro h a b hab
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hab
    exact smul_left_injective ℝ h hab

/-- **Core systems of a normed space.**  Curves of a normed space form a core system exactly
when they are smooth of period `1` with nowhere vanishing velocity, and two of their points
coincide only on the same curve at parameters differing by an integer. -/
theorem isCoreSystem_normed_iff {n : ℕ} {c : Fin n → ℝ → V} :
    IsCoreSystem 𝓘(ℝ, V) c ↔ (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i s, c i (s + 1) = c i s) ∧
      (∀ i s, deriv (c i) s ≠ 0) ∧ ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨fun i => (h1 i).contDiff, h2, fun i s => injective_mfderiv_curve_iff.1 (h3 i s), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => (h1 i).contMDiff, h2, fun i s => injective_mfderiv_curve_iff.2 (h3 i s), h4,
      fun i s => BoundarylessManifold.isInteriorPoint⟩

/-- A closed set of parameters of period `1` is invariant under the integer translations. -/
theorem add_intCast_mem_iff {K : Set ℝ} (hK : ∀ s, s + 1 ∈ K ↔ s ∈ K) (s : ℝ) (k : ℤ) :
    s + k ∈ K ↔ s ∈ K := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    push_cast
    rw [← add_assoc]
    exact hK _
  | pred m ih =>
    rw [← ih, ← hK (s + ((-(m : ℤ) - 1 : ℤ) : ℝ))]
    push_cast
    rw [show s + (-(m : ℝ) - 1) + 1 = s + -(m : ℝ) by ring]

open Classical in
/-- **Gluing a family of curves over a window.**  Let `c` be a core system of a normed space,
`K i` closed sets of parameters of period `1` inside open sets `O i`, and `κ u i` curves defined
on `O i`, jointly smooth in `(u, s)`, which agree with `c i` on `O i` outside `K i`.  Suppose
that for `0 ≤ u ≤ 1` the pieces `κ u i` over `K i` are immersed, meet each other only at the
same parameter point, and do not meet the rest of the curves `c`.  Then the curves which are
`κ u i` over `K i` and `c i` elsewhere form a family of core systems. -/
theorem isCoreFamily_ite {n : ℕ} {c : Fin n → ℝ → V} (hc : IsCoreSystem 𝓘(ℝ, V) c)
    {κ : ℝ → Fin n → ℝ → V} {O K : Fin n → Set ℝ} (hO : ∀ i, IsOpen (O i))
    (hK : ∀ i, IsClosed (K i)) (hKO : ∀ i, K i ⊆ O i) (hKper : ∀ i s, s + 1 ∈ K i ↔ s ∈ K i)
    (hκ : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => κ q.1 i q.2) (univ ×ˢ O i))
    (hκc : ∀ u i, ∀ s ∈ O i, s ∉ K i → κ u i s = c i s)
    (hκper : ∀ u i, ∀ s ∈ K i, κ u i (s + 1) = κ u i s)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ K i, deriv (κ u i) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ K i, ∀ s' ∈ K j, κ u i s = κ u j s' →
      i = j ∧ ∃ k : ℤ, s' = s + k)
    (hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ K i, ∀ s', s' ∉ K j → κ u i s ≠ c j s') :
    IsCoreFamily 𝓘(ℝ, V) (fun u i s => if s ∈ K i then κ u i s else c i s) := by
  obtain ⟨hcs, hcper, hcder, hcinj⟩ := isCoreSystem_normed_iff.1 hc
  -- on the window the glued curves are the curves `κ`, off `K` they are the curves `c`
  have hOn : ∀ u i, ∀ s ∈ O i, (if s ∈ K i then κ u i s else c i s) = κ u i s := by
    intro u i s hs
    by_cases hsK : s ∈ K i
    · rw [if_pos hsK]
    · rw [if_neg hsK, hκc u i s hs hsK]
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => if q.2 ∈ K i then κ q.1 i q.2 else c i q.2 := by
    intro i
    rw [contDiff_iff_contDiffAt]
    rintro ⟨u, s⟩
    by_cases hs : s ∈ O i
    · have hopen : IsOpen ((univ : Set ℝ) ×ˢ O i) := isOpen_univ.prod (hO i)
      have hmem : ((u, s) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ O i := ⟨mem_univ _, hs⟩
      refine ((hκ i).contDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact hOn q.1 i q.2 hq.2
    · have hsK : s ∉ K i := fun h => hs (hKO i h)
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ (K i)ᶜ) := isOpen_univ.prod (hK i).isOpen_compl
      have hmem : ((u, s) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ (K i)ᶜ := ⟨mem_univ _, hsK⟩
      refine (((hcs i).comp contDiff_snd).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      simp only [Function.comp_apply]
      rw [if_neg hq.2]
  refine ⟨fun i => (hsm i).contMDiff, fun u hu => isCoreSystem_normed_iff.2 ⟨fun i => ?_,
    fun i s => ?_, fun i s => ?_, fun i j s s' h => ?_⟩⟩
  · exact (hsm i).comp (contDiff_const.prodMk contDiff_id)
  · dsimp only
    by_cases hs : s ∈ K i
    · rw [if_pos ((hKper i s).2 hs), if_pos hs, hκper u i s hs]
    · rw [if_neg (fun h => hs ((hKper i s).1 h)), if_neg hs, hcper]
  · by_cases hs : s ∈ K i
    · have hev : (fun r => if r ∈ K i then κ u i r else c i r) =ᶠ[𝓝 s] κ u i := by
        filter_upwards [(hO i).mem_nhds (hKO i hs)] with r hr
        exact hOn u i r hr
      rw [hev.deriv_eq]
      exact hderiv u hu i s hs
    · have hev : (fun r => if r ∈ K i then κ u i r else c i r) =ᶠ[𝓝 s] c i := by
        filter_upwards [(hK i).isOpen_compl.mem_nhds hs] with r hr
        rw [if_neg hr]
      rw [hev.deriv_eq]
      exact hcder i s
  · dsimp only at h
    by_cases hs : s ∈ K i <;> by_cases hs' : s' ∈ K j
    · rw [if_pos hs, if_pos hs'] at h
      exact hinj u hu i j s hs s' hs' h
    · rw [if_pos hs, if_neg hs'] at h
      exact absurd h (hmiss u hu i j s hs s' hs')
    · rw [if_neg hs, if_pos hs'] at h
      exact absurd h.symm (hmiss u hu j i s' hs' s hs)
    · rw [if_neg hs, if_neg hs'] at h
      exact hcinj i j s s' h

end Normed

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The derivative of the inverse of a chart does not kill a nonzero vector. -/
theorem fderiv_apply_ne_zero_of_rightInvOn {ξ : V → V'} {χ : V' → V} {D : Set V} {W : Set V'}
    (hD : IsOpen D) (hW : IsOpen W) (hχ : MapsTo χ W D) (hr : RightInvOn χ ξ W)
    (hξs : ContDiffOn ℝ ∞ ξ D) (hχs : ContDiffOn ℝ ∞ χ W) {p : V'} (hp : p ∈ W) {v : V'}
    (hv : v ≠ 0) : fderiv ℝ χ p v ≠ 0 := by
  have hχd : DifferentiableAt ℝ χ p :=
    ((hχs.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))
  have hξd : DifferentiableAt ℝ ξ (χ p) :=
    ((hξs.contDiffAt (hD.mem_nhds (hχ hp))).differentiableAt (by simp))
  have hev : (ξ ∘ χ) =ᶠ[𝓝 p] id := by
    filter_upwards [hW.mem_nhds hp] with q hq
    exact hr hq
  have h1 : fderiv ℝ (ξ ∘ χ) p = ContinuousLinearMap.id ℝ V' := by
    rw [hev.fderiv_eq, fderiv_id]
  rw [fderiv_comp p hξd hχd] at h1
  intro h0
  have h2 := congrArg (fun L : V' →L[ℝ] V' => L v) h1
  simp only [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at h2
  exact hv h2.symm

open Classical in
/-- **A family of cores read in a chart.**  Let `c` be a core system of a normed space and
`ξ : D → W` a chart of an open set `D`, with inverse `χ`.  Let `K i` be closed sets of parameters
of period `1` at which the curves lie in `D`, and `γ u i` curves in the chart, defined where
`c i` lies in `D` and jointly smooth in `(u, s)`, which are the curves `c i` read in the chart
outside `K i`.  If for `0 ≤ u ≤ 1` the curves `γ u i` are immersed along `K i` and a point of
`γ u i` over `K i` is a point of the curves `γ u` only at the same parameter point, then the
curves which are `χ ∘ γ u i` over `K i` and `c i` elsewhere form a family of core systems. -/
theorem isCoreFamily_chart {n : ℕ} {c : Fin n → ℝ → V} (hc : IsCoreSystem 𝓘(ℝ, V) c)
    {ξ : V → V'} {χ : V' → V} {D : Set V} {W : Set V'} (hD : IsOpen D) (hW : IsOpen W)
    (hχ : MapsTo χ W D) (hl : LeftInvOn χ ξ D) (hr : RightInvOn χ ξ W)
    (hξs : ContDiffOn ℝ ∞ ξ D) (hχs : ContDiffOn ℝ ∞ χ W)
    {K : Fin n → Set ℝ} (hK : ∀ i, IsClosed (K i)) (hKper : ∀ i s, s + 1 ∈ K i ↔ s ∈ K i)
    (hKD : ∀ i, ∀ s ∈ K i, c i s ∈ D) {γ : ℝ → Fin n → ℝ → V'}
    (hγ : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.1 i q.2) (univ ×ˢ {s | c i s ∈ D}))
    (hγW : ∀ u i s, c i s ∈ D → γ u i s ∈ W)
    (hγc : ∀ u i s, c i s ∈ D → s ∉ K i → γ u i s = ξ (c i s))
    (hγper : ∀ u i, ∀ s ∈ K i, γ u i (s + 1) = γ u i s)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ K i, deriv (γ u i) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ K i, ∀ s', c j s' ∈ D → γ u i s = γ u j s' →
      i = j ∧ ∃ k : ℤ, s' = s + k) :
    IsCoreFamily 𝓘(ℝ, V) (fun u i s => if s ∈ K i then χ (γ u i s) else c i s) := by
  have hcs := (isCoreSystem_normed_iff.1 hc).1
  have hO : ∀ i, IsOpen {s | c i s ∈ D} := fun i => (hcs i).continuous.isOpen_preimage D hD
  -- the chart is injective
  have hχinj : ∀ p ∈ W, ∀ q ∈ W, χ p = χ q → p = q := fun p hp q hq h => by
    rw [← hr hp, ← hr hq, h]
  refine isCoreFamily_ite hc (κ := fun u i s => χ (γ u i s)) hO hK hKD hKper (fun i => ?_)
    (fun u i s hs hsK => ?_) (fun u i s hs => ?_) (fun u hu i s hs => ?_)
    (fun u hu i j s hs s' hs' h => ?_) (fun u hu i j s hs s' hs' h => ?_)
  · exact hχs.comp (hγ i) fun q hq => hγW q.1 i q.2 hq.2
  · show χ (γ u i s) = c i s
    rw [hγc u i s hs hsK, hl hs]
  · show χ (γ u i (s + 1)) = χ (γ u i s)
    rw [hγper u i s hs]
  · have hopen : IsOpen ((univ : Set ℝ) ×ˢ {s | c i s ∈ D}) := isOpen_univ.prod (hO i)
    have hγd : DifferentiableAt ℝ (γ u i) s := by
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => γ q.1 i q.2) (u, s) :=
        (hγ i).contDiffAt (hopen.mem_nhds ⟨mem_univ _, hKD i s hs⟩)
      have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => ((u, r) : ℝ × ℝ)) s :=
        (contDiff_const.prodMk contDiff_id).contDiffAt
      exact (h1.comp s h2).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ χ (γ u i s) :=
      (hχs.contDiffAt (hW.mem_nhds (hγW u i s (hKD i s hs)))).differentiableAt (by simp)
    have h3 : deriv (fun s => χ (γ u i s)) s = fderiv ℝ χ (γ u i s) (deriv (γ u i) s) :=
      fderiv_comp_deriv s hχd hγd
    rw [h3]
    exact fderiv_apply_ne_zero_of_rightInvOn hD hW hχ hr hξs hχs (hγW u i s (hKD i s hs))
      (hderiv u hu i s hs)
  · exact hinj u hu i j s hs s' (hKD j s' hs')
      (hχinj _ (hγW u i s (hKD i s hs)) _ (hγW u j s' (hKD j s' hs')) h)
  · -- a point of the moved piece on the rest of the curves would lie in the chart
    have hD' : c j s' ∈ D := by
      rw [← h]
      exact hχ (hγW u i s (hKD i s hs))
    have h1 : χ (γ u j s') = c j s' := by rw [hγc u j s' hD' hs', hl hD']
    obtain ⟨rfl, k, rfl⟩ := hinj u hu i j s hs s' hD'
      (hχinj _ (hγW u i s (hKD i s hs)) _ (hγW u j s' hD') (h.trans h1.symm))
    exact hs' ((add_intCast_mem_iff (hKper i) s k).2 hs)

/-- The straight-line interpolation of two curves which have the same values of a linear
functional near a parameter, the functional having nonzero derivative along the first curve, has
nonzero velocity there: graphs over a coordinate interpolate to graphs. -/
theorem deriv_interp_ne_zero {g g' : ℝ → V'} (ℓ : V' →L[ℝ] ℝ) {s u : ℝ}
    (hg : DifferentiableAt ℝ g s) (hg' : DifferentiableAt ℝ g' s)
    (hℓ : ∀ᶠ r in 𝓝 s, ℓ (g' r) = ℓ (g r)) (hne : deriv (fun r => ℓ (g r)) s ≠ 0) :
    deriv (fun r => (1 - u) • g r + u • g' r) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (fun r => (1 - u) • g r + u • g' r) s :=
    (hg.const_smul _).add (hg'.const_smul _)
  have h1 : deriv (fun r => ℓ ((1 - u) • g r + u • g' r)) s = 0 := by
    have h2 := (ℓ.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
    rw [h0, map_zero] at h2
    exact h2
  have hev : (fun r => ℓ ((1 - u) • g r + u • g' r)) =ᶠ[𝓝 s] fun r => ℓ (g r) := by
    filter_upwards [hℓ] with r hr
    rw [map_add, map_smul, map_smul, hr, ← add_smul, sub_add_cancel, one_smul]
  rw [hev.deriv_eq] at h1
  exact hne h1

open Classical in
/-- **Straight-line interpolation in a chart.**  Let `c` be a core system of a normed space,
`ξ : D → W` a chart of an open set `D` onto an open set, with inverse `χ`, and `γ' i` curves in
the chart which are the curves `c i` read in the chart outside closed sets `K i` of parameters
of period `1`, such that the segments from the points of the curves read in the chart to the
corresponding points of the `γ' i` lie in `W`.  If for `0 ≤ u ≤ 1` the interpolations
`(1 - u) ξ ∘ c i + u γ' i` are immersed along `K i` and their points over `K i` are points of
the interpolated curves only at the same parameter point, then the core system `c` is joined by
a family of core systems, moving only inside `D`, to the system whose curves are `χ ∘ γ' i`
over `K i` and `c i` elsewhere. -/
theorem exists_isCoreFamily_interp {n : ℕ} {c : Fin n → ℝ → V} (hc : IsCoreSystem 𝓘(ℝ, V) c)
    {ξ : V → V'} {χ : V' → V} {D : Set V} {W : Set V'} (hD : IsOpen D) (hW : IsOpen W)
    (hχ : MapsTo χ W D) (hl : LeftInvOn χ ξ D)
    (hr : RightInvOn χ ξ W) (hξs : ContDiffOn ℝ ∞ ξ D) (hχs : ContDiffOn ℝ ∞ χ W)
    {K : Fin n → Set ℝ} (hK : ∀ i, IsClosed (K i)) (hKper : ∀ i s, s + 1 ∈ K i ↔ s ∈ K i)
    (hKD : ∀ i, ∀ s ∈ K i, c i s ∈ D) {γ' : Fin n → ℝ → V'}
    (hγ' : ∀ i, ContDiffOn ℝ ∞ (γ' i) {s | c i s ∈ D})
    (hseg : ∀ i s, c i s ∈ D → ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • ξ (c i s) + u • γ' i s ∈ W)
    (hγ'c : ∀ i s, c i s ∈ D → s ∉ K i → γ' i s = ξ (c i s))
    (hγ'per : ∀ i, ∀ s ∈ K i, γ' i (s + 1) = γ' i s)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ s ∈ K i,
      deriv (fun s => (1 - u) • ξ (c i s) + u • γ' i s) s ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ K i, ∀ s', c j s' ∈ D →
      (1 - u) • ξ (c i s) + u • γ' i s = (1 - u) • ξ (c j s') + u • γ' j s' →
      i = j ∧ ∃ k : ℤ, s' = s + k) :
    ∃ C : ℝ → Fin n → ℝ → V, IsCoreFamily 𝓘(ℝ, V) C ∧ C 0 = c ∧
      (C 1 = fun i s => if s ∈ K i then χ (γ' i s) else c i s) ∧
      ∀ u i s, C u i s ∈ D ∨ C u i s = c i s := by
  obtain ⟨hcs, hcper, -, -⟩ := isCoreSystem_normed_iff.1 hc
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set γ : ℝ → Fin n → ℝ → V' := fun u i s =>
    (1 - Real.smoothTransition u) • ξ (c i s) + Real.smoothTransition u • γ' i s with hγdef
  have hγW : ∀ u i s, c i s ∈ D → γ u i s ∈ W := fun u i s hs => hseg i s hs _ (hσ u)
  have hfam : IsCoreFamily 𝓘(ℝ, V) (fun u i s => if s ∈ K i then χ (γ u i s) else c i s) := by
    refine isCoreFamily_chart hc hD hW hχ hl hr hξs hχs hK hKper hKD (fun i => ?_) hγW
      (fun u i s hs hsK => ?_) (fun u i s hs => ?_) (fun u _ i s hs => hderiv _ (hσ u) i s hs)
      (fun u _ i j s hs s' hs' h => hinj _ (hσ u) i j s hs s' hs' h)
    · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.smoothTransition q.1)
          (univ ×ˢ {s | c i s ∈ D}) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ξ (c i q.2)) (univ ×ˢ {s | c i s ∈ D}) :=
        hξs.comp ((hcs i).comp contDiff_snd).contDiffOn fun q hq => hq.2
      have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ' i q.2) (univ ×ˢ {s | c i s ∈ D}) :=
        (hγ' i).comp contDiff_snd.contDiffOn fun q hq => hq.2
      exact ((contDiffOn_const.sub h1).smul h2).add (h1.smul h3)
    · show (1 - Real.smoothTransition u) • ξ (c i s) + Real.smoothTransition u • γ' i s = _
      rw [hγ'c i s hs hsK, ← add_smul, sub_add_cancel, one_smul]
    · show (1 - Real.smoothTransition u) • ξ (c i (s + 1)) +
        Real.smoothTransition u • γ' i (s + 1) = _
      rw [hcper, hγ'per i s hs]
  refine ⟨_, hfam, ?_, ?_, fun u i s => ?_⟩
  · funext i s
    by_cases hs : s ∈ K i
    · simp only [hγdef, if_pos hs, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul,
        add_zero]
      exact hl (hKD i s hs)
    · simp only [if_neg hs]
  · funext i s
    by_cases hs : s ∈ K i
    · simp only [hγdef, if_pos hs, Real.smoothTransition.one, sub_self, one_smul, zero_smul,
        zero_add]
    · simp only [if_neg hs]
  · by_cases hs : s ∈ K i
    · left
      simp only [if_pos hs]
      exact hχ (hγW u i s (hKD i s hs))
    · right
      simp only [if_neg hs]

end Chart

section Classes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A family of bands on the curves of one core system can be read in the parameters of any
core system with the same core points: it sweeps out the same set. -/
theorem exists_bands_of_iUnion_range_eq [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (h : (⋃ i, range (c i)) = ⋃ j, range (c' j)) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hcore : ∀ i s, b i (s, 0) = c i s) :
    ∃ b' : Fin n' → ℝ × ℝ → M, IsBandFamily I b' ∧ bandSet b' = bandSet b ∧
      ∀ j s, b' j (s, 0) = c' j s := by
  obtain ⟨τ, θ, hθ, hθ', hcomp, hsub⟩ := hc.exists_reparam hc' h
  have hcP : ∀ i (k : ℤ) s, c i (s + k) = c i s := fun i k s => by
    have hP : Function.Periodic (c i) 1 := hc.2.1 i
    simpa using (hP.int_mul k) s
  have hper : ∀ j s, ∃ k : ℤ, θ j (s + 1) = θ j s + k := fun j s =>
    (hc.2.2.2.1 (τ j) (τ j) (θ j s) (θ j (s + 1)) (by rw [← hcomp, ← hcomp, hc'.2.1])).2
  have hinj : ∀ j s s', (∃ k : ℤ, θ j s' = θ j s + k) → ∃ k : ℤ, s' = s + k := by
    rintro j s s' ⟨k, hk⟩
    refine (hc'.2.2.2.1 j j s s' ?_).2
    rw [hcomp, hcomp, hk, hcP]
  have hsurj : ∀ j u, ∃ s, ∃ k : ℤ, θ j s = u + k := fun j u => by
    obtain ⟨s, hs⟩ := hsub j (mem_range_self u)
    rw [hcomp] at hs
    exact ⟨s, (hc.2.2.2.1 (τ j) (τ j) u (θ j s) hs.symm).2⟩
  refine ⟨fun j (p : ℝ × ℝ) => b (τ j) (θ j p.1, p.2),
    isBandFamily_reparam hb τ hθ hθ' hper hinj, bandSet_reparam hb.2.1 τ hsurj, fun j s => ?_⟩
  change b (τ j) (θ j s, 0) = c' j s
  rw [hcore, hcomp]

/-- **Two framings of the same core points.**  Two framed links of an oriented three-manifold
whose cores cover the same set (they may be numbered, oriented and parametrised differently)
have classes differing by a power of `-A³`. -/
theorem exists_zpow_smul_mk_eq_of_iUnion_range_eq [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b')
    (h : (⋃ i, range fun s => b i (s, 0)) = ⋃ j, range fun s => b' j (s, 0))
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨b₁, hb₁, hset, hcore⟩ := exists_bands_of_iUnion_range_eq
    (isCoreSystem_of_isBandFamily hb) (isCoreSystem_of_isBandFamily hb') h hb fun _ _ => rfl
  exact exists_zpow_smul_mk_eq_of_core_eq o hE R A hb₁ hb' (fun i s => (hcore i s).symm)
    (hL.trans hset.symm) hL'

/-- **Framed links along a family of cores.**  Two framed links of an oriented three-manifold
such that the core points of the first are those of the system `C 0` and the core points of
the second those of the system `C 1` of a family of core systems have classes differing by a
power of `-A³`. -/
theorem exists_zpow_smul_mk_eq_of_isCoreFamily [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n m n' : ℕ}
    {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {C : ℝ → Fin m → ℝ → M} (hC : IsCoreFamily I C)
    (h0 : (⋃ i, range fun s => b i (s, 0)) = ⋃ j, range (C 0 j))
    (h1 : (⋃ i, range fun s => b' i (s, 0)) = ⋃ j, range (C 1 j))
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨b₀, hb₀, hset₀, hcore₀⟩ := exists_bands_of_iUnion_range_eq
    (isCoreSystem_of_isBandFamily hb) (hC.2 0 ⟨le_rfl, zero_le_one⟩) h0 hb fun _ _ => rfl
  obtain ⟨b₁, L₁, hb₁, hL₁, hcore₁, hiso, -⟩ :=
    (coresCarried_of_isCoreFamily hC).1 b₀ L hb₀ (hL.trans hset₀.symm) hcore₀
  have h1' : (⋃ i, range fun s => b₁ i (s, 0)) = ⋃ j, range fun s => b' j (s, 0) := by
    rw [h1]
    exact iUnion_congr fun i => congrArg range (funext fun s => hcore₁ i s)
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_iUnion_range_eq o hE R A hb₁ hb' h1' hL₁ hL'
  exact ⟨k, by rw [hk, SkeinModule.mk_eq_of_isotopic o R A hiso]⟩

end Classes

section OpensNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : TopologicalSpace.Opens V}

/-- **Framed links of an open subset of a normed space along a family of cores.**  Let `L`, `L'`
be framed links of an open subset `U` of a three-dimensional normed space, and `C` a family of
core systems of the space which stays in `U` for `0 ≤ u ≤ 1`, such that the core points of `L`
are those of `C 0` and the core points of `L'` those of `C 1`.  Then the classes of `L` and `L'`
in the skein module of `U` differ by a power of `-A³`. -/
theorem exists_zpow_smul_mk_eq_of_isCoreFamily_opens (o : Manifold.Orientation 𝓘(ℝ, V) U)
    (hV : Module.finrank ℝ V = 3) (R : Type*) [CommRing R] (A : Rˣ) {n m n' : ℕ}
    {b : Fin n → ℝ × ℝ → U} {b' : Fin n' → ℝ × ℝ → U} (hb : IsBandFamily 𝓘(ℝ, V) b)
    (hb' : IsBandFamily 𝓘(ℝ, V) b') {C : ℝ → Fin m → ℝ → V} (hC : IsCoreFamily 𝓘(ℝ, V) C)
    (hCU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, C u i s ∈ U)
    (h0 : (⋃ i, range fun s => (b i (s, 0) : V)) = ⋃ j, range (C 0 j))
    (h1 : (⋃ i, range fun s => (b' i (s, 0) : V)) = ⋃ j, range (C 1 j))
    {L L' : FramedLink 𝓘(ℝ, V) U} (hL : (L : Set U) = bandSet b)
    (hL' : (L' : Set U) = bandSet b') :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set C' : ℝ → Fin m → ℝ → U := fun u i s =>
    ⟨C (Real.smoothTransition u) i s, hCU _ (hσ u) i s⟩ with hC'
  have hfam : IsCoreFamily 𝓘(ℝ, V) C' := by
    refine IsCoreFamily.of_subtype_val ⟨fun i => ?_, fun u _ => hC.2 _ (hσ u)⟩
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((Real.smoothTransition q.1, q.2) : ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hC.1 i).comp h.contMDiff
  have key : ∀ {k : ℕ} (d : Fin k → ℝ → U) (u : ℝ),
      ((⋃ i, range fun s => (d i s : V)) = ⋃ j, range (C (Real.smoothTransition u) j)) →
      (⋃ i, range (d i)) = ⋃ j, range (C' u j) := by
    intro k d u h
    ext x
    have hx : (x : V) ∈ (⋃ i, range fun s => (d i s : V)) ↔
        (x : V) ∈ ⋃ j, range (C (Real.smoothTransition u) j) := by rw [h]
    simp only [mem_iUnion, mem_range] at hx ⊢
    constructor
    · rintro ⟨i, s, rfl⟩
      obtain ⟨j, s', hs'⟩ := hx.1 ⟨i, s, rfl⟩
      exact ⟨j, s', Subtype.ext hs'⟩
    · rintro ⟨j, s', rfl⟩
      obtain ⟨i, s, hs⟩ := hx.2 ⟨j, s', rfl⟩
      exact ⟨i, s, Subtype.ext hs⟩
  refine exists_zpow_smul_mk_eq_of_isCoreFamily o hV R A hb hb' hfam
    (key (fun i s => b i (s, 0)) 0 ?_) (key (fun i s => b' i (s, 0)) 1 ?_) hL hL'
  · rw [Real.smoothTransition.zero]
    exact h0
  · rw [Real.smoothTransition.one]
    exact h1

end OpensNormed

end Skein.Fibred
