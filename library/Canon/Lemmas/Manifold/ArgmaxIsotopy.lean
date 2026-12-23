/-
An isotopy that carries the regions where given functions are largest.
-/
import Canon.Lemmas.Analysis.LargestFunctions
import Canon.Lemmas.Manifold.InteriorTimeFlow
import Canon.Lemmas.Manifold.RegularLevelTube.Fields

/-!
# Isotopies that keep the largest functions

Finitely many smooth functions on a manifold divide it into the sets where given ones of them are
the largest. Let the functions depend on the time, but only inside a compact set of interior
points, and let the differentials of the largest ones be affinely independent at each point and
time. Then an isotopy carries the sets at the time zero to those at each time.

## Main results

* `Manifold.exists_diffeomorph_family_keeping_argmax`: the isotopy.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

/-- Finitely many independent functionals take any given values at some vector. -/
theorem LinearIndependent.exists_forall_apply_eq {κ V : Type*} [Finite κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : κ → V →L[ℝ] ℝ} (h : LinearIndependent ℝ D) (w : κ → ℝ) :
    ∃ v, ∀ l, D l v = w l := by
  have := Fintype.ofFinite κ
  have h1 : LinearIndependent ℝ fun l v => D l v :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 h g
      (ContinuousLinearMap.ext fun v => by simpa using congrFun hg v)
  have h2 := (Submodule.eq_top_iff'.1 (span_flip_eq_top_iff_linearIndependent.2 h1)) w
  have h3 : Submodule.span ℝ (Set.range (flip fun l v => D l v)) ≤
      LinearMap.range (LinearMap.pi fun l => (D l : V →ₗ[ℝ] ℝ)) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun v => ⟨v, rfl⟩)
  obtain ⟨v, hv⟩ := h3 h2
  exact ⟨v, congrFun hv⟩

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Near a point where the differentials of finitely many functions are independent, every field can
be changed to one along which the functions have given constant derivatives, and which is as before
wherever they had them. -/
theorem exists_local_field_mfderiv_eq_of_linearIndependent {κ : Type*} [Finite κ] {F : κ → M → ℝ}
    (hF : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F l)) {x₀ : M}
    (h0 : LinearIndependent ℝ (M := E →L[ℝ] ℝ) fun l => mfderiv I 𝓘(ℝ, ℝ) (F l) x₀)
    (a : κ → ℝ) {T : (x : M) → TangentSpace I x}
    (hT : ContMDiff I I.tangent ∞ fun x => (⟨x, T x⟩ : TangentBundle I M)) :
    ∃ U ∈ 𝓝 x₀, ∃ W : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, (∀ l, mfderiv I 𝓘(ℝ, ℝ) (F l) y (W y) = a l) ∧
        ((∀ l, mfderiv I 𝓘(ℝ, ℝ) (F l) y (T y) = a l) → W y = T y) := by
  let D : κ → M → E →L[ℝ] ℝ := fun l y => mfderiv I 𝓘(ℝ, ℝ) (F l) y
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hon : ∀ w : Fin n → ℝ, ∃ v : TangentSpace I x₀,
      ∀ l, mfderiv I 𝓘(ℝ, ℝ) (F (e.symm l)) x₀ v = w l := fun w => by
    obtain ⟨v, hv⟩ := LinearIndependent.exists_forall_apply_eq (D := fun l => D l x₀) h0 (w ∘ e)
    exact ⟨v, fun l => (hv (e.symm l)).trans (congrArg w (e.apply_symm_apply l))⟩
  obtain ⟨U, hU, hZ⟩ := exists_local_fields_mfderiv_eq_single (fun l => hF (e.symm l)) hon
  choose Z hZs hZ using hZ
  refine ⟨U, hU, fun y => T y + ∑ l, (a (e.symm l) - D (e.symm l) y (T y)) • Z l y, ?_,
    fun y hy => ⟨fun l => ?_, fun h => ?_⟩⟩
  · exact hT.contMDiffOn.add_section (ContMDiffOn.sum_section fun l _ => ContMDiffOn.smul_section
      (contMDiffOn_const.sub (contMDiffOn_mfderiv_apply_field (hF _) hT.contMDiffOn)) (hZs l))
  · obtain ⟨l, rfl⟩ := e.symm.surjective l
    have h1 : ∀ (L : E →L[ℝ] ℝ) (u : E) (c : Fin n → ℝ) (z : Fin n → E),
        (∀ i, L (z i) = (Pi.single i 1 : Fin n → ℝ) l) → L (u + ∑ i, c i • z i) = L u + c l :=
      fun L u c z h => by simp [h, Pi.single_apply]
    exact (h1 (D (e.symm l) y) _ _ _ fun i => hZ i y hy l).trans (add_sub_cancel _ _)
  · have h1 : ∀ l, D (e.symm l) y (T y) = a (e.symm l) := fun l => h _
    simp only [h1, sub_self, zero_smul, Finset.sum_const_zero, add_zero]

variable {ι : Type*} [Finite ι] {f : ι → ℝ × M → ℝ}

/-- Let the differentials of the largest functions be affinely independent at a point. Near it there
is a field of speed one along which the differences of nearly largest functions do not change. It
does not move the points where no function depends on the time. -/
theorem exists_local_timeField_argmax
    (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f i)) {p : ℝ × M}
    (hp : AffineIndependent ℝ (P := E →L[ℝ] ℝ) fun i : {i // ∀ j, f j p ≤ f i p} =>
      mfderiv I 𝓘(ℝ, ℝ) (fun y => f i (p.1, y)) p.2) :
    ∃ δ > 0, ∃ U ∈ 𝓝 p, ∃ Y : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun q => (⟨q, Y q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) U ∧
      ∀ q ∈ U, (Y q : ℝ × E).1 = 1 ∧
        ((∀ i, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f i) q ((1 : ℝ), (0 : E)) = 0) →
          (Y q : ℝ × E).2 = 0) ∧
        ∀ i j, (∀ k, f k q < f i q + δ) → (∀ k, f k q < f j q + δ) →
          mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f i) q (Y q) =
            mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f j) q (Y q) := by
  let J := 𝓘(ℝ, ℝ).prod I
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, univ, univ_mem, fun _ => ((1 : ℝ), (0 : E)), contMDiff_timeField.contMDiffOn,
      fun q _ => ⟨rfl, fun _ => rfl, fun i => isEmptyElim i⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => f i p
  have := Fintype.ofFinite ι
  classical
  let D : ι → ℝ × M → ℝ × E →L[ℝ] ℝ := fun i q => mfderiv J 𝓘(ℝ, ℝ) (f i) q
  have hfd : ∀ i q, MDifferentiableAt J 𝓘(ℝ, ℝ) (f i) q := fun i q =>
    (hf i).mdifferentiableAt (by simp)
  let A := {i // ∀ j, f j p ≤ f i p}
  let F : Option {i : A // i ≠ ⟨i₀, hi₀⟩} → ℝ × M → ℝ := fun l => l.elim Prod.fst fun i =>
    f i - f i₀
  have hF : ∀ l, ContMDiff J 𝓘(ℝ, ℝ) ∞ (F l) := by
    rintro (_ | i)
    · exact contMDiff_fst
    · exact (hf i).sub (hf i₀)
  let G : ℝ × M → Option {i : A // i ≠ ⟨i₀, hi₀⟩} → ℝ × E →L[ℝ] ℝ := fun q l =>
    l.elim (ContinuousLinearMap.fst ℝ ℝ E) fun i => D i q - D i₀ q
  have hG : ∀ q l, mfderiv J 𝓘(ℝ, ℝ) (F l) q = G q l := by
    rintro q (_ | i)
    · exact mfderiv_fst
    · exact mfderiv_sub (hfd i q) (hfd i₀ q)
  have hind : LinearIndependent ℝ (G p) := by
    have h1 : ∀ i, mfderiv I 𝓘(ℝ, ℝ) (fun y => f i (p.1, y)) p.2 =
        (D i p).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun i =>
      ((hfd i p).hasMFDerivAt.comp p.2 ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) p.1 p.2).prodMk
        (hasMFDerivAt_id p.2))).mfderiv
    have h2 := (affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨i₀, hi₀⟩).1 hp
    simp only [h1] at h2
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hg' : ∀ v : ℝ × E, g none * v.1 + ∑ i, g (some i) * (D i p v - D i₀ p v) = 0 := by
      intro v
      have h3 := congrArg (fun L : ℝ × E →L[ℝ] ℝ => L v) hg
      simpa [G, Fintype.sum_option] using h3
    have h3 : ∀ i, g (some i) = 0 := Fintype.linearIndependent_iff.1 h2 (fun i => g (some i))
      (ContinuousLinearMap.ext fun v => by simpa using hg' (0, v))
    rintro (_ | i)
    · simpa [h3] using hg' (1, 0)
    · exact h3 i
  obtain ⟨V, hV, Y, hY, hYV⟩ := exists_local_field_mfderiv_eq_of_linearIndependent hF (x₀ := p)
    (by simpa only [hG] using hind) (fun l => l.elim 1 fun _ => 0) (contMDiff_timeField (I := I))
  -- functions which are nearly largest near the point are largest at the point
  have hlt : ∀ᶠ r : ℝ × ℝ × M in 𝓝 (0, p), ∀ i, f i p < f i₀ p → f i r.2 + r.1 < f i₀ r.2 :=
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
      (((hf i).continuous.comp continuous_snd).add continuous_fst).continuousAt.eventually_lt
        ((hf i₀).continuous.comp continuous_snd).continuousAt (by simpa using h)
  rw [nhds_prod_eq] at hlt
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hlt
  obtain ⟨δ, hδP, hδ⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hmax : ∀ q, Q q → ∀ i, (∀ k, f k q < f i q + δ) → ∀ j, f j p ≤ f i p := fun q hq i hi j =>
    (hi₀ j).trans (not_lt.1 fun h => lt_asymm (hi i₀) (hPQ hδP hq i h))
  refine ⟨δ, hδ, V ∩ {q | Q q}, inter_mem hV hQ, Y, hY.mono inter_subset_left,
    fun q hq => ⟨?_, fun h => ?_, fun i j hi hj => ?_⟩⟩
  · exact (congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (Y q)) (hG q none)).symm.trans
      ((hYV q hq.1).1 none)
  · refine congrArg (Prod.snd : ℝ × E → E) ((hYV q hq.1).2 fun l => ?_)
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (1, 0)) (hG q l)).trans ?_
    rcases l with _ | l
    · rfl
    · exact (congrArg₂ (fun a b : ℝ => a - b) (h l) (h i₀)).trans (sub_zero 0)
  · have h1 : ∀ i, (∀ k, f k q < f i q + δ) → D i q (Y q) = D i₀ q (Y q) := fun i hi => by
      by_cases hne : (⟨i, hmax q hq.2 i hi⟩ : A) = ⟨i₀, hi₀⟩
      · rw [show i = i₀ from congrArg Subtype.val hne]
      · exact sub_eq_zero.1 ((congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (Y q))
          (hG q (some ⟨_, hne⟩))).symm.trans ((hYV q hq.1).1 (some ⟨_, hne⟩)))
    exact (h1 i hi).trans (h1 j hj).symm

variable [T2Space M] [SigmaCompactSpace M] {K : Set M}

/-- Let the differentials of the largest functions be affinely independent at each point of the
compact set `K` and time of the unit interval, and let no function depend on the time outside `K`.
There is a field of speed one along which the differences of nearly largest functions do not
change. -/
theorem exists_timeField_argmax (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f i))
    (hK : IsCompact K) (h0 : ∀ i t, ∀ x ∉ K, f i (t, x) = f i (0, x))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, AffineIndependent ℝ (P := E →L[ℝ] ℝ)
      fun i : {i // ∀ j, f j (t, x) ≤ f i (t, x)} => mfderiv I 𝓘(ℝ, ℝ) (fun y => f i (t, y)) x) :
    ∃ δ > 0, ∃ W : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q,
      ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun q => (⟨q, W q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) ∧
      ∀ q, (W q : ℝ × E).1 = 1 ∧ (q.2 ∉ K → (W q : ℝ × E).2 = 0) ∧
        (q.1 ∈ Icc (0 : ℝ) 1 → ∀ i j, (∀ k, f k q < f i q + δ) → (∀ k, f k q < f j q + δ) →
          mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f i) q (W q) =
            mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f j) q (W q)) := by
  let J := 𝓘(ℝ, ℝ).prod I
  have hT : ∀ q : ℝ × M, q.2 ∉ K → ∀ i, mfderiv J 𝓘(ℝ, ℝ) (f i) q ((1 : ℝ), (0 : E)) = 0 := by
    intro q hq i
    have h1 := ((hf i).mdifferentiableAt (x := q) (by simp)).hasMFDerivAt.comp q.1
      ((hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q.2 q.1))
    rw [show f i ∘ (fun t => (id t, q.2)) = fun _ => f i (0, q.2) from
      funext fun t => h0 i t _ hq] at h1
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h1.mfderiv.symm.trans mfderiv_const)
  obtain ⟨δ, hδ, hloc⟩ : ∃ δ > 0, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, ∃ U ∈ 𝓝 p,
      ∃ Y : (q : ℝ × M) → TangentSpace J q,
        ContMDiffOn J J.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle J (ℝ × M))) U ∧
        ∀ q ∈ U, (Y q : ℝ × E).1 = 1 ∧
          ((∀ i, mfderiv J 𝓘(ℝ, ℝ) (f i) q ((1 : ℝ), (0 : E)) = 0) → (Y q : ℝ × E).2 = 0) ∧
          ∀ i j, (∀ k, f k q < f i q + δ) → (∀ k, f k q < f j q + δ) →
            mfderiv J 𝓘(ℝ, ℝ) (f i) q (Y q) = mfderiv J 𝓘(ℝ, ℝ) (f j) q (Y q) := by
    refine IsCompact.induction_on (isCompact_Icc.prod hK) ⟨1, one_pos, by simp⟩
      (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun p hp => h p (hst hp)⟩)
      (fun s t ⟨δ, hδ, hs⟩ ⟨ε, hε, ht⟩ => ⟨min δ ε, lt_min hδ hε, ?_⟩) fun p hp => ?_
    · rintro p (hp | hp)
      · obtain ⟨U, hU, Y, hY, h⟩ := hs p hp
        exact ⟨U, hU, Y, hY, fun q hq => ⟨(h q hq).1, (h q hq).2.1, fun i j hi hj =>
          (h q hq).2.2 i j (fun k => (hi k).trans_le (by gcongr; exact min_le_left ..))
            fun k => (hj k).trans_le (by gcongr; exact min_le_left ..)⟩⟩
      · obtain ⟨U, hU, Y, hY, h⟩ := ht p hp
        exact ⟨U, hU, Y, hY, fun q hq => ⟨(h q hq).1, (h q hq).2.1, fun i j hi hj =>
          (h q hq).2.2 i j (fun k => (hi k).trans_le (by gcongr; exact min_le_right ..))
            fun k => (hj k).trans_le (by gcongr; exact min_le_right ..)⟩⟩
    · obtain ⟨δ, hδ, U, hU, h⟩ := exists_local_timeField_argmax hf (hind p.1 hp.1 p.2 hp.2)
      exact ⟨interior U, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), δ, hδ,
        fun q hq => ⟨U, mem_interior_iff_mem_nhds.1 hq, h⟩⟩
  let t : (q : ℝ × M) → Set (TangentSpace J q) := fun q => {v | (v : ℝ × E).1 = 1 ∧
    (q.2 ∉ K → (v : ℝ × E).2 = 0) ∧ (q.1 ∈ Icc (0 : ℝ) 1 → ∀ i j, (∀ k, f k q < f i q + δ) →
      (∀ k, f k q < f j q + δ) →
        mfderiv J 𝓘(ℝ, ℝ) (f i) q v = mfderiv J 𝓘(ℝ, ℝ) (f j) q v)}
  have ht : ∀ q, Convex ℝ (t q) := fun q v hv w hw a b _ _ hab => ⟨by
    change a * (v : ℝ × E).1 + b * (w : ℝ × E).1 = 1
    rw [hv.1, hw.1, mul_one, mul_one, hab], fun hq => by
    change a • (v : ℝ × E).2 + b • (w : ℝ × E).2 = 0
    rw [hv.2.1 hq, hw.2.1 hq, smul_zero, smul_zero, add_zero], fun hq i j hi hj => by
    rw [map_add, map_smul, map_smul]
    exact (congrArg₂ (fun c d : ℝ => a * c + b * d) (hv.2.2 hq i j hi hj)
      (hw.2.2 hq i j hi hj)).trans (by rw [map_add, map_smul, map_smul]; rfl)⟩
  have hT' : ∀ q : ℝ × M, q.1 ∉ Icc (0 : ℝ) 1 ∨ q.2 ∉ K → ((1 : ℝ), (0 : E)) ∈ t q := fun q hq =>
    ⟨rfl, fun _ => rfl, fun h1 i j _ _ => (hT q (hq.resolve_left (not_not_intro h1)) i).trans
      (hT q (hq.resolve_left (not_not_intro h1)) j).symm⟩
  have hloc' : ∀ p : ℝ × M, ∃ U ∈ 𝓝 p, ∃ Y : (q : ℝ × M) → TangentSpace J q,
      ContMDiffOn J J.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle J (ℝ × M))) U ∧
      ∀ q ∈ U, Y q ∈ t q := fun p => by
    by_cases hp : p ∈ Icc (0 : ℝ) 1 ×ˢ K
    · obtain ⟨U, hU, Y, hY, hYU⟩ := hloc p hp
      exact ⟨U, hU, Y, hY, fun q hq => ⟨(hYU q hq).1, fun h => (hYU q hq).2.1 (hT q h),
        fun _ => (hYU q hq).2.2⟩⟩
    · refine ⟨(Icc (0 : ℝ) 1 ×ˢ K)ᶜ, (isClosed_Icc.prod hK.isClosed).isOpen_compl.mem_nhds hp,
        fun _ => ((1 : ℝ), (0 : E)), contMDiff_timeField.contMDiffOn, fun q hq => hT' q ?_⟩
      rwa [mem_compl_iff, mem_prod, not_and_or] at hq
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local J (TangentSpace J)
    (n := ⊤) t ht hloc'
  exact ⟨δ, hδ, fun q => W q, W.contMDiff, hW⟩

/-- **An isotopy carries the sets where given functions are largest.** Let finitely many functions
depend on the time inside a compact set `K` of interior points only, and let the differentials of
the largest ones be affinely independent at each point of `K` and time of the unit interval. There
is a smooth family of diffeomorphisms, which fix the points outside `K`, such that the functions
which are largest at a point at the time zero are those which are largest at its image at each
time, and near the point the differences of these functions do not change. -/
theorem exists_diffeomorph_family_keeping_argmax
    (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f i)) (hK : IsCompact K)
    (hKI : K ⊆ I.interior M) (h0 : ∀ i t, ∀ x ∉ K, f i (t, x) = f i (0, x))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, AffineIndependent ℝ (P := E →L[ℝ] ℝ)
      fun i : {i // ∀ j, f j (t, x) ≤ f i (t, x)} => mfderiv I 𝓘(ℝ, ℝ) (fun y => f i (t, y)) x) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ t, ∀ x ∉ K, ψ t x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x i,
        (∀ j, f j (t, ψ t x) ≤ f i (t, ψ t x)) ↔ ∀ j, f j (0, x) ≤ f i (0, x)) ∧
      ∀ x i j, (∀ k, f k (0, x) ≤ f i (0, x)) → (∀ k, f k (0, x) ≤ f j (0, x)) →
        ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1,
          f i (t, ψ t y) - f j (t, ψ t y) = f i (0, y) - f j (0, y) := by
  obtain ⟨δ, hδ, W, hW, hW1⟩ := exists_timeField_argmax hf hK h0 hind
  obtain ⟨ψ, hψ, hψ0, hψK, hψW⟩ := exists_diffeomorph_family_of_timeField hW (fun q => (hW1 q).1)
    hK hKI fun q => (hW1 q).2.1
  have h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, _ := fun x t ht => sub_eq_sub_of_hasDerivWithinAt hδ
    (u := fun i s => f i (s, ψ s x)) (fun i t ht => hψW x t ht ((hf i).mdifferentiableAt (by simp)))
    (fun t ht => (hW1 (t, ψ t x)).2.2 ht) ht
  simp only [hψ0] at h
  refine ⟨ψ, hψ, hψ0, hψK, fun t ht x => (h x t ht).2, fun x i j hi hj => ?_⟩
  have hn : ∀ i, (∀ k, f k (0, x) ≤ f i (0, x)) → ∀ᶠ y in 𝓝 x, ∀ k, f k (0, y) < f i (0, y) + δ :=
    fun i hi => eventually_all.2 fun k => ContinuousAt.eventually_lt
      ((hf k).continuous.comp (Continuous.prodMk_right 0)).continuousAt
      (((hf i).continuous.comp (Continuous.prodMk_right 0)).add_const δ).continuousAt
      ((hi k).trans_lt (lt_add_of_pos_right _ hδ))
  filter_upwards [hn i hi, hn j hj] with y hyi hyj t ht using (h y t ht).1 i j hyi hyj

end Manifold
