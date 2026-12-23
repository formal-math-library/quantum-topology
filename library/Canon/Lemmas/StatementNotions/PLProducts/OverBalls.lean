import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.Lemmas.StatementNotions.PLProducts.FibreTransport

/-!
# Products over a ball

A map onto a ball that is near every fibre an iterated degeneracy map of simplices embeds the total
space in the product of the ball with a vector space: the ball is contracted to a point, and the
contraction can be lifted to a map that embeds all fibres in the one over this point.

## Main definitions

* `PLBlob.PLProducts.IsCovered π Ψ`: a map of the base is covered by embeddings of the fibres.

## Main results

* `PLBlob.PLProducts.exists_isPL_injOn_of_isBall`: the embedding.
-/

open Set Function PLTopology Topology
open scoped Manifold

noncomputable section

namespace PLBlob.PLProducts

variable {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y}

/-- **A ball can be contracted** to a point by a piecewise-linear flow, which moves the points away
from the boundary. -/
theorem exists_flow {Y : Manifold k} (hY : Y.IsBall) :
    ∃ (F : (Y.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) → Y) (ρ : Y → ℝ) (y₀ : Y), IsPL F ∧ Continuous ρ ∧
      (∀ p, p.1.2 = 0 → (F p).1 = p.1.1) ∧ (∀ p, F p ∈ Y.rim → p.1.2 = 0) ∧
      (∀ p, (F p).1 = p.1.1 ∨ ρ (F p) < ρ ⟨p.1.1, p.2.1⟩) ∧
      (∀ p, (F p).1 = p.1.1 → p.1.2 = 0 ∨ p.1.1 = y₀.1) ∧ ∀ y, y ≠ y₀ → ρ y₀ < ρ y := by
  obtain ⟨φ⟩ := hY
  let f (p : (Fin k → ℝ) × ℝ) (r : Fin k) : ℝ := max (p.1 r - p.2) (min (p.1 r + p.2) 2⁻¹)
  have hf : IsPLOn f univ := isPLOn_pi fun r => by
    let a : (Fin k → ℝ) × ℝ →ₗ[ℝ] ℝ := (LinearMap.proj r).comp (LinearMap.fst ℝ _ _)
    let b : (Fin k → ℝ) × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _
    exact (isPLOn_affine (a - b).toAffineMap univ).max
      ((isPLOn_affine (a + b).toAffineMap univ).min (isPLOn_const _ univ))
  have hfc (p : (cube k ×ˢ Icc (0 : ℝ) 1 : Set _)) : f p.1 ∈ cube k := by
    have h1 := p.2.1.1
    have h2 := p.2.1.2
    have h3 := p.2.2.1
    refine ⟨fun r => le_max_of_le_right (le_min (add_nonneg (h1 r) h3) (by norm_num)), fun r =>
      max_le ((sub_le_self _ h3).trans (h2 r)) (min_le_of_right_le (by norm_num))⟩
  let g (p : (cube k ×ˢ Icc (0 : ℝ) 1 : Set _)) : cube k := ⟨f p.1, hfc p⟩
  have hg : IsPL g := (isPL_iff_isPLOn (f' := f) fun _ => rfl).2 fun _ _ =>
    ⟨_, self_mem_nhdsWithin, hf.mono (subset_univ _)⟩
  let o : cube k := ⟨fun _ => 2⁻¹, fun _ => by norm_num, fun _ => by norm_num⟩
  let Φ (p : (Y.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)) : (cube k ×ˢ Icc (0 : ℝ) 1 : Set _) :=
    ⟨((φ ⟨p.1.1, p.2.1⟩).1, p.1.2), (φ _).2, p.2.2⟩
  have hΦ : IsPL Φ := (φ.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd
  have hφ (y : Y) (z : cube k) : (φ.symm z).1 = y.1 ↔ z = φ y := by
    rw [Subtype.val_inj]
    exact ⟨fun h => by rw [← h, PLHomeo.apply_symm_apply], fun h => by
      rw [h, PLHomeo.symm_apply_apply]⟩
  have hlt (p : (cube k ×ˢ Icc (0 : ℝ) 1 : Set _)) (hp : p.1.2 ≠ 0) (hpo : p.1.1 ≠ o.1) :
      dist (f p.1) o.1 < dist p.1.1 o.1 := by
    have h0 := dist_pos.2 hpo
    refine (dist_pi_lt_iff h0).2 fun r => ?_
    have h1 := dist_le_pi_dist p.1.1 o.1 r
    have h2 : 0 < p.1.2 := p.2.2.1.lt_of_ne' hp
    rw [Real.dist_eq, abs_le] at h1
    rw [Real.dist_eq, abs_lt]
    have h3 : o.1 r = 2⁻¹ := rfl
    rw [h3] at h1 ⊢
    show -dist p.1.1 o.1 < max (p.1.1 r - p.1.2) (min (p.1.1 r + p.1.2) 2⁻¹) - 2⁻¹ ∧
      max (p.1.1 r - p.1.2) (min (p.1.1 r + p.1.2) 2⁻¹) - 2⁻¹ < dist p.1.1 o.1
    constructor
    · rw [lt_sub_iff_add_lt]
      exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
    · rw [sub_lt_iff_lt_add]
      exact max_lt (by linarith) (min_lt_of_right_lt (by linarith))
  have h0 (p) (hp : p.1.2 = 0) : g p = ⟨p.1.1, p.2.1⟩ := Subtype.ext (funext fun r => by
    show max (p.1.1 r - p.1.2) (min (p.1.1 r + p.1.2) 2⁻¹) = p.1.1 r
    rw [hp, sub_zero, add_zero, max_eq_left (min_le_left _ _)])
  have ho (p) (hp : p.1.1 = o.1) : g p = ⟨p.1.1, p.2.1⟩ := Subtype.ext (funext fun r => by
    have h1 : p.1.1 r = 2⁻¹ := congrFun hp r
    show max (p.1.1 r - p.1.2) (min (p.1.1 r + p.1.2) 2⁻¹) = p.1.1 r
    rw [h1, min_eq_right (le_add_of_nonneg_right p.2.2.1), max_eq_right (sub_le_self _ p.2.2.1)])
  refine ⟨φ.symm ∘ g ∘ Φ, fun y => dist (φ y).1 o.1, φ.symm o, φ.symm.isPL.comp (hg.comp hΦ),
    (continuous_subtype_val.comp (map_continuous φ)).dist continuous_const,
    fun p hp => (hφ ⟨p.1.1, p.2.1⟩ _).2 (h0 (Φ p) hp), fun p hp => ?_, fun p => ?_,
    fun p hp => ?_, fun y hy => ?_⟩
  · obtain _ | k := k
    · exact hp.elim
    · obtain ⟨b, hb⟩ := hp
      have h1 := (Manifold.mem_boundary_iff (Y := cubeManifold (k + 1)) φ (Y.incl b)).1 b.2
      rw [hb, comp_apply, φ.apply_symm_apply] at h1
      obtain ⟨r, hr⟩ := (mem_boundarySet_Icc_iff (k := k + 1) (fun _ => zero_lt_one)
        (g (Φ p)).2).1 h1
      have h2 : 0 ≤ p.1.2 := p.2.2.1
      have h3 : 0 ≤ (Φ p).1.1 r := (Φ p).2.1.1 r
      have h4 : (Φ p).1.1 r ≤ 1 := (Φ p).2.1.2 r
      have h5 : max ((Φ p).1.1 r - p.1.2) (min ((Φ p).1.1 r + p.1.2) 2⁻¹) = 0 ∨
        max ((Φ p).1.1 r - p.1.2) (min ((Φ p).1.1 r + p.1.2) 2⁻¹) = 1 := hr
      obtain h5 | h5 := h5
      · have h6 := (min_le_iff.1 ((le_max_right _ _).trans_eq h5)).resolve_right (by norm_num)
        linarith
      · have h6 := (le_max_iff.1 h5.ge).resolve_right fun h =>
          absurd (h.trans (min_le_right _ _)) (by norm_num)
        linarith
  · by_cases hp : p.1.2 = 0
    · exact .inl ((hφ ⟨p.1.1, p.2.1⟩ _).2 (h0 (Φ p) hp))
    by_cases hpo : (Φ p).1.1 = o.1
    · exact .inl ((hφ ⟨p.1.1, p.2.1⟩ _).2 (ho (Φ p) hpo))
    · refine .inr (Eq.trans_lt ?_ (hlt (Φ p) hp hpo))
      exact congrArg (fun z : cube k => dist z.1 o.1) (φ.apply_symm_apply _)
  · by_contra! h
    have h1 := hlt (Φ p) h.1 fun h' => h.2 ((hφ ⟨p.1.1, p.2.1⟩ o).2 (Subtype.ext h').symm).symm
    have h2 := congrArg Subtype.val ((hφ ⟨p.1.1, p.2.1⟩ _).1 hp)
    exact (h1.trans_eq (congrArg (dist · o.1) h2.symm)).false
  · have h1 : (φ (φ.symm o)).1 = o.1 := congrArg Subtype.val (φ.apply_symm_apply o)
    dsimp only
    rw [h1, dist_self]
    refine dist_pos.2 fun h => hy ?_
    rw [← φ.symm_apply_apply y, Subtype.ext h]

/-- The map `Ψ` is covered by a piecewise-linear map that embeds the fibres of `π` in each other. -/
def IsCovered (π : E → Y) (Ψ : Y → Y) : Prop :=
  ∃ J : E → E, IsPL J ∧ (∀ x, π (J x) = Ψ (π x)) ∧ ∀ y, InjOn J (π ⁻¹' {y})

theorem IsCovered.comp {Ψ Ψ' : Y → Y} (h' : IsCovered π Ψ') (h : IsCovered π Ψ) :
    IsCovered π (Ψ' ∘ Ψ) := by
  obtain ⟨J, hJ, hJπ, hJi⟩ := h
  obtain ⟨J', hJ', hJπ', hJi'⟩ := h'
  refine ⟨J' ∘ J, hJ'.comp hJ, fun x => (hJπ' _).trans (congrArg Ψ' (hJπ x)),
    fun y x hx z hz h => ?_⟩
  have hy {x} (hx : π x = y) : π (J x) = Ψ y := (hJπ x).trans (congrArg Ψ hx)
  exact hJi y hx hz (hJi' _ (hy hx) (hy hz) h)

theorem isCovered_id (π : E → Y) : IsCovered π id :=
  ⟨id, isPL_id, fun _ => rfl, fun _ => injOn_id _⟩

theorem IsCovered.iterate {Ψ : Y → Y} (h : IsCovered π Ψ) (n : ℕ) : IsCovered π Ψ^[n] := by
  induction n with
  | zero => exact isCovered_id π
  | succ n ih => exact ih.comp h

/-- The contraction of a ball to a point is covered. -/
theorem exists_isCovered (hY : Y.IsBall)
    (hπ : ∀ y, ∃ (s : Fin (l + 1) → Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))), Surjective s ∧
      ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (l + 1)) → E),
        IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) :
    ∃ y₀ : Y, ∀ N ∈ 𝓝 y₀, ∃ Ψ, IsCovered π Ψ ∧ ∀ y, Ψ y ∈ N := by
  obtain ⟨F, ρ, y₀, hF, hρ, hF0, hF1, hF2, hF3, hρ0⟩ := exists_flow hY
  have : CompactSpace Y := isCompact_iff_compactSpace.1 Y.isCompact
  obtain ⟨Ψ, hΨc, hΨ, hΨ0, hΨ1⟩ : ∃ Ψ : Y → Y, Continuous Ψ ∧ IsCovered π Ψ ∧
      (∀ y, Ψ y = y ∨ ρ (Ψ y) < ρ y) ∧ ∀ y ∈ (univ : Set Y), y ≠ y₀ → ρ (Ψ y) < ρ y := by
    refine isCompact_univ.induction_on (p := fun S => ∃ Ψ : Y → Y, Continuous Ψ ∧ IsCovered π Ψ ∧
      (∀ y, Ψ y = y ∨ ρ (Ψ y) < ρ y) ∧ ∀ y ∈ S, y ≠ y₀ → ρ (Ψ y) < ρ y) ?_ ?_ ?_ fun y _ => ?_
    · exact ⟨id, continuous_id, isCovered_id π, fun _ => .inl rfl, fun _ h => h.elim⟩
    · rintro S T hST ⟨Ψ, h1, h2, h3, h4⟩
      exact ⟨Ψ, h1, h2, h3, fun y hy => h4 y (hST hy)⟩
    · rintro S T ⟨Ψ, h1, h2, h3, h4⟩ ⟨Ψ', h1', h2', h3', h4'⟩
      have h5 (y) : ρ (Ψ' y) ≤ ρ y := (h3' y).elim (fun h => (congrArg ρ h).le) le_of_lt
      refine ⟨Ψ' ∘ Ψ, h1'.comp h1, h2'.comp h2, fun y => ?_, fun y hy hy0 => ?_⟩
      · rcases h3 y with h | h
        · simpa only [comp_apply, h] using h3' y
        · exact .inr ((h5 _).trans_lt h)
      · rcases h3 y with h | h
        · rw [comp_apply, h]
          exact hy.elim (fun hy => ((h4 y hy hy0).ne (congrArg ρ h)).elim) fun hy => h4' y hy hy0
        · exact (h5 _).trans_lt h
    · obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hBb, hij⟩ := hπ y
      obtain ⟨T, hT, hTb, J, hJ, hJπ, hJi⟩ :=
        exists_lift (isPL_proj hπ).continuous hF hF0 hF1 hs hi hj hB hBc hiB hBb hij
      have hT' : Continuous fun y => (T y).1 := continuous_subtype_val.comp hT
      refine ⟨{y | (T y).1 ≠ 0}, ?_, fun y => F ⟨(y.1, (T y).1), y.2, (T y).2⟩, ?_,
        ⟨J, hJ, hJπ, hJi⟩, fun y => (hF2 _).imp_left Subtype.ext, fun y hy hy0 => ?_⟩
      · rw [nhdsWithin_univ]
        exact (isOpen_ne_fun hT' continuous_const).mem_nhds hTb
      · exact hF.continuous.comp ((continuous_subtype_val.prodMk hT').subtype_mk _)
      · refine (hF2 _).resolve_left fun h => ?_
        exact (hF3 _ h).elim hy fun h => hy0 (Subtype.ext h)
  refine ⟨y₀, fun N hN => ?_⟩
  obtain ⟨u, hu, huN⟩ := isOpen_interior.isClosed_compl.isCompact.exists_forall_le'
    hρ.continuousOn (a := ρ y₀) fun y (hy : y ∉ interior N) => hρ0 y fun h =>
      hy (h ▸ mem_interior_iff_mem_nhds.2 hN)
  obtain ⟨δ, hδ, hδu⟩ := (isClosed_le continuous_const hρ).isCompact.exists_forall_le'
    (hρ.sub (hρ.comp hΨc)).continuousOn (a := 0) fun y (hy : u ≤ ρ y) =>
      sub_pos.2 (hΨ1 y trivial fun h => (hu.trans_le hy).ne' (congrArg ρ h))
  obtain ⟨D, hD⟩ := (isCompact_range hρ).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt ((D - u) / δ)
  rw [div_lt_iff₀ hδ] at hn
  have h (n : ℕ) (y) : ρ (Ψ^[n] y) < u ∨ ρ (Ψ^[n] y) ≤ ρ y - n * δ := by
    induction n with
    | zero => exact .inr (by simp)
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases lt_or_ge (ρ (Ψ^[n] y)) u with h1 | h1
      · exact .inl (((hΨ0 _).elim (fun h => (congrArg ρ h).le) le_of_lt).trans_lt h1)
      · have h2 : δ ≤ ρ (Ψ^[n] y) - ρ (Ψ (Ψ^[n] y)) := hδu _ h1
        have h3 := ih.resolve_left h1.not_gt
        exact .inr (by push_cast; linarith)
  refine ⟨Ψ^[n], hΨ.iterate n, fun y => interior_subset ?_⟩
  by_contra h1
  have h2 := huN _ h1
  have h3 := (h n y).resolve_left h2.not_gt
  linarith [hD ⟨y, rfl⟩]

/-- **Over a ball the total space embeds in the product** of the ball with a vector space, if the
map is near every fibre an iterated degeneracy map. -/
theorem exists_isPL_injOn_of_isBall (hY : Y.IsBall)
    (hπ : ∀ y, ∃ (s : Fin (l + 1) → Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))), Surjective s ∧
      ∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (l + 1)) → E),
        IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) :
    ∃ h : E → Fin (l - k) → ℝ, PL.IsPLMap 𝓘(ℝ, Fin (l - k) → ℝ) h ∧ ∀ y, InjOn h (π ⁻¹' {y}) := by
  obtain ⟨y₀, hy₀⟩ := exists_isCovered hY hπ
  obtain ⟨s, b, hs, i, j, hi, hj, rfl, B, hB, hBc, hiB, hBb, hij⟩ := hπ y₀
  obtain ⟨h₀, hh₀, hh₀i⟩ := exists_isPL_injOn hs
  obtain ⟨K, -, hK, hKb, hKB⟩ := exists_polytope_nhds b hB
  obtain ⟨Ψ, ⟨J, hJ, hJπ, hJi⟩, hΨ⟩ :=
    hy₀ _ (image_mem_nhds_of_injOn hi.continuous hB hBc hiB hBb hKb)
  obtain ⟨_, M, m, hm, hmK, hq, hqr⟩ :=
    exists_part hs hiB hij hK (mem_of_mem_nhds (s := Subtype.val ⁻¹' K) hKb) hKB
  obtain ⟨e, he⟩ := exists_plHomeo_range (hj.comp hm) hq
  let g (x : E) : M := e.symm ⟨J x, J x, hqr _ (hJπ x ▸ hΨ (π x)), rfl⟩
  have hg : IsPL g := e.symm.isPL.comp ((isPL_iff_val fun _ => rfl).1 hJ)
  have hgJ (x) : j (m (g x)) = J x :=
    Subtype.ext ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _)))
  refine ⟨fun x => h₀ (m (g x)), hh₀.comp (hm.comp hg), fun y x hx z hz h => hJi y hx hz ?_⟩
  have hgs (x) (hx : π x = y) : i (stdSimplex.map s (m (g x))) = Ψ y := by
    rw [← (hij _ (hKB (hmK _))).mapsTo rfl, hgJ, hJπ, hx]
  rw [← hgJ, ← hgJ, hh₀i _ rfl (hiB (hKB (hmK _)) (hKB (hmK _))
    ((hgs z hz).trans (hgs x hx).symm)) h]

end PLBlob.PLProducts

end
