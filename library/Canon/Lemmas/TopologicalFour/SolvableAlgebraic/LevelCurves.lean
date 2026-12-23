/-
Loops and cuts in the levels of a surface.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelData
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen

/-!
# Loops and cuts in the levels of a surface

The values of a cochain of degree one on the loops of a given height are the coordinates in
which the level argument is carried out; for a cocycle of an interval of levels they do not
depend on the height.  The coboundary of the indicator of the levels above `s` is the cut at the
level `s`, a cochain of degree one supported at that level.

## Main definitions

* `TopologicalFour.SolvableAlgebraic.curveValues`: the values on the loops of one height.
* `TopologicalFour.SolvableAlgebraic.upperIndicator`: the indicator of the levels from `s` on.
* `TopologicalFour.SolvableAlgebraic.levelCut`: the cut at the level `s`.

## Main results

* `TopologicalFour.SolvableAlgebraic.curveValues_eq`.
* `TopologicalFour.SolvableAlgebraic.mem_compactSupportCoboundaries_of_forall_cupPairing`.
-/

open Set AlgebraicTopology Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X]

/-- The values of a cochain of degree one on the loops of height `t`. -/
def curveValues {r : ℕ} (γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)) (t : Ioo (-1 : ℝ) 1) :
    singularCochain M ℚ 1 →ₗ[ℚ] (Fin r → ℚ) where
  toFun α k := Finsupp.linearCombination ℤ α (loopChain (γ k) t)
  map_add' α β := funext fun _ => linearCombination_add_cochain α β _
  map_smul' c α := funext fun _ => linearCombination_smul_cochain c α _

/-- A loop chain is carried by every set containing the loop. -/
theorem loopChain_mem {γ : C(Ioo (-1 : ℝ) 1 × unitInterval, M)} {t : Ioo (-1 : ℝ) 1} {S : Set M}
    (h : ∀ s, γ (t, s) ∈ S) : loopChain γ t ∈ singularChainsIn M S 1 :=
  single_mem_singularChainsIn_of_forall_mem _ (fun z => by
    rw [SingularSimplex.toMap_ofPath]
    exact h _) 1

variable {level : M → ℝ} {r : ℕ} {γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)}

/-- A cochain which is a cocycle on an interval of levels takes the same values on the loops of
all heights in the interval. -/
theorem curveValues_eq (hlev : ∀ k t s, level (γ k (t, s)) = t)
    (hcl : ∀ k t, γ k (t, 0) = γ k (t, 1)) {a b : ℝ} {α : singularCochain M ℚ 1}
    (hα : α ∈ cocyclesOn (band level a b) 1) {t t' : Ioo (-1 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo a b)
    (ht' : (t' : ℝ) ∈ Ioo a b) : curveValues γ t α = curveValues γ t' α := by
  funext k
  have hlerp : ∀ {a b : ℝ}, (t : ℝ) ∈ Ioo a b → (t' : ℝ) ∈ Ioo a b →
      ∀ u : unitInterval, (1 - (u : ℝ)) * t + (u : ℝ) * t' ∈ Ioo a b := fun h h' u =>
    (convex_Ioo _ _) h h' (by linarith [u.2.2]) u.2.1 (by ring)
  let height : C(unitInterval, Ioo (-1 : ℝ) 1) :=
    ⟨fun u => ⟨(1 - (u : ℝ)) * t + (u : ℝ) * t', hlerp t.2 t'.2 u⟩, by fun_prop⟩
  let H : C(unitInterval × unitInterval, M) :=
    (γ k).comp ⟨fun p => (height p.1, p.2), by fun_prop⟩
  let p : Path (0 : unitInterval) 1 := { toFun := id, source' := rfl, target' := rfl }
  set c : singularChain unitInterval 1 := Finsupp.single (SingularSimplex.ofPath p) 1 with hc
  have hpush : ∀ u t₀, height u = t₀ →
      singularChainPush 1 (homotopySlice H u) c = loopChain (γ k) t₀ := by
    rintro u t₀ rfl
    rw [hc, singularChainPush_single, loopChain]
    refine congrArg (Finsupp.single · 1) (SingularSimplex.ext_toMap fun z => ?_)
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofPath,
      SingularSimplex.toMap_ofPath]
    rfl
  have hends : prismOperator H 0 (singularChainBoundary unitInterval 1 c) = 0 := by
    rw [hc, singularChainBoundary_single_succ, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath, map_add, map_smul, map_smul]
    simp only [prismOperator, Finsupp.linearCombination_single]
    have he : ∀ i : Fin 1, prismSimplex H (SingularSimplex.vertexAt (1 : unitInterval)) i =
        prismSimplex H (SingularSimplex.vertexAt (0 : unitInterval)) i := fun i => by
      refine SingularSimplex.ext_toMap fun z => ?_
      rw [toMap_prismSimplex, toMap_prismSimplex, SingularSimplex.vertexAt,
        SingularSimplex.toMap_ofMap, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
      exact (hcl k _).symm
    simp only [he]
    simp
  have hH : ∀ q, H q ∈ band level a b := fun q => by
    show level (γ k (_, _)) ∈ Ioo a b
    rw [hlev]
    exact hlerp ht ht' q.1
  have hid := singularChainBoundary_prismOperator_succ H 0 c
  rw [hends, sub_zero] at hid
  have h0 := (mem_cocyclesOn.1 hα).linearCombination_eq_zero
    (prismOperator_mem_singularChainsIn H 1 (S := univ) (fun x _ u => hH (u, x))
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _))
  rw [linearCombination_singularCoboundary_eq (R := ℚ), hid, map_sub, sub_eq_zero,
    hpush 1 t' (Subtype.ext (by simp [height])), hpush 0 t (Subtype.ext (by simp [height]))] at h0
  exact h0.symm

/-- A compact subset of an interval of levels lies in a smaller interval. -/
theorem exists_band_subset_of_isCompact
    (hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band level a b)) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a < b) (hb : b ≤ 1) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ band level a b) :
    ∃ a' b', a < a' ∧ b' < b ∧ K ⊆ band level a' b' := by
  set d : ℕ → ℝ := fun n => (b - a) / (n + 3) with hd
  have hd0 : ∀ n, 0 < d n := fun n => div_pos (sub_pos.2 hab) (by positivity)
  have hanti : ∀ {n m : ℕ}, n ≤ m → d m ≤ d n := fun {n m} h => by
    refine div_le_div_of_nonneg_left (sub_pos.2 hab).le (by positivity) ?_
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    linarith
  have hcover : K ⊆ ⋃ n, band level (a + d n) (b - d n) := fun x hx => by
    obtain ⟨hx₁, hx₂⟩ := hKU hx
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min (level x - a) (b - level x))
    have hm : 0 < min (level x - a) (b - level x) := lt_min (sub_pos.2 hx₁) (sub_pos.2 hx₂)
    have hlt : d n < min (level x - a) (b - level x) := by
      show (b - a) / ((n : ℝ) + 3) < _
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 3)]
      rw [div_lt_iff₀ hm] at hn
      nlinarith
    have h1 := hlt.trans_le (min_le_left _ _)
    have h2 := hlt.trans_le (min_le_right _ _)
    exact mem_iUnion.2 ⟨n, ⟨by linarith, by linarith⟩⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _
    (fun n => hopen _ _ (by linarith [hd0 n]) (by linarith [hd0 n])) hcover
    (Monotone.directed_le fun n m h =>
      band_mono (by linarith [hanti h]) (by linarith [hanti h]))
  exact ⟨a + d n, b - d n, by linarith [hd0 n], by linarith [hd0 n], hn⟩

/-- The indicator of the levels from `s` on, as a cochain of degree zero. -/
def upperIndicator (level : M → ℝ) (s : ℝ) : singularCochain M ℚ 0 := fun σ =>
  if s ≤ level (SingularSimplex.toMap σ (stdSimplex.vertex 0)) then 1 else 0

open Classical in
/-- The cut at the level `s` of the interval `(a, b)`: the coboundary of the indicator of the
higher levels on the simplices in the interval, zero on the others. -/
def levelCut (level : M → ℝ) (a b s : ℝ) : singularCochain M ℚ 1 := fun σ =>
  if ∀ z, SingularSimplex.toMap σ z ∈ band level a b then
    singularCoboundary ℚ M ℚ 0 (upperIndicator level s) σ else 0

/-- The cut is natural. -/
theorem singularCochainMap_levelCut {g : X → ℝ} (f : C(M, X)) (hf : ∀ v, g (f v) = level v)
    (a b s : ℝ) :
    singularCochainMap ℚ ℚ 1 f (levelCut g a b s) = levelCut level a b s := by
  have hmem : ∀ v, f v ∈ band g a b ↔ v ∈ band level a b := fun v => by
    show g (f v) ∈ Ioo a b ↔ _
    rw [hf]
    rfl
  have hnat : singularCochainMap ℚ ℚ 0 f (upperIndicator g s) = upperIndicator level s :=
    funext fun σ => by
      show (if s ≤ g (f _) then (1 : ℚ) else 0) = _
      rw [hf]
      rfl
  funext σ
  by_cases h : ∀ z, SingularSimplex.toMap σ z ∈ band level a b
  · show levelCut g a b s (singularSimplexMap 1 f σ) = levelCut level a b s σ
    rw [levelCut, levelCut, if_pos h, if_pos fun z => by
      rw [toMap_singularSimplexMap]
      exact (hmem _).2 (h z), ← hnat, ← singularCochainMap_singularCoboundary]
    rfl
  · show levelCut g a b s (singularSimplexMap 1 f σ) = levelCut level a b s σ
    rw [levelCut, levelCut, if_neg h, if_neg fun h' => h fun z => (hmem _).1 (by
      have := h' z
      rwa [toMap_singularSimplexMap] at this)]

variable {a b s : ℝ}

/-- The cut vanishes off its level. -/
theorem isVanishingOn_levelCut (hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band level a b))
    (ha : -1 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b) :
    IsVanishingOn (levelCut level a b s) (level ⁻¹' {s})ᶜ := fun σ hσ => by
  rw [levelCut]
  split_ifs with hU
  swap
  · rfl
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hside : (∀ z, level (SingularSimplex.toMap σ z) < s) ∨
      ∀ z, s < level (SingularSimplex.toMap σ z) := by
    have hsub := (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_or_subset
      (hopen a s ha (hs.2.le.trans hb)) (hopen s b (ha.trans hs.1.le) hb)
      (disjoint_left.2 fun x h₁ h₂ => lt_asymm h₁.2 h₂.1) (by
        rintro _ ⟨z, rfl⟩
        rcases lt_trichotomy (level (SingularSimplex.toMap σ z)) s with h | h | h
        · exact Or.inl ⟨(hU z).1, h⟩
        · exact absurd h (hσ z)
        · exact Or.inr ⟨h, (hU z).2⟩)
    rcases hsub with h | h
    · exact Or.inl fun z => (h ⟨z, rfl⟩).2
    · exact Or.inr fun z => (h ⟨z, rfl⟩).1
  rw [singularCoboundary_zero_apply, upperIndicator, upperIndicator,
    SingularSimplex.toMap_δ_apply, SingularSimplex.toMap_δ_apply]
  rcases hside with h | h
  · rw [if_neg (not_le.2 (h _)), if_neg (not_le.2 (h _)), sub_self]
  · rw [if_pos (h _).le, if_pos (h _).le, sub_self]

omit [TopologicalSpace X] in
/-- In its interval the cut is the coboundary of the indicator. -/
theorem isVanishingOn_levelCut_sub :
    IsVanishingOn (levelCut level a b s - singularCoboundary ℚ M ℚ 0 (upperIndicator level s))
      (band level a b) := fun σ hσ => by
  rw [Pi.sub_apply, levelCut, if_pos hσ, sub_self]

omit [TopologicalSpace X] in
/-- The cut is a cocycle on its interval. -/
theorem levelCut_mem_cocyclesOn : levelCut level a b s ∈ cocyclesOn (band level a b) 1 := by
  have h := (isVanishingOn_levelCut_sub (level := level) (a := a) (b := b) (s := s))
    |>.singularCoboundary ℚ
  rwa [map_sub, singularCoboundary_singularCoboundary, sub_zero] at h

/-- A cocycle with compact support which pairs to zero with all cocycles is the coboundary of a
cochain with compact support. -/
theorem mem_compactSupportCoboundaries_of_forall_cupPairing [T2Space X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) (hn : n ≠ 0) {W : Set X}
    (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {φ : singularCochain X ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q)
    (h : ∀ ψ ∈ cocyclesOn W j, Oriented.cupPairing O W ψ φ = 0) :
    φ ∈ compactSupportCoboundaries W q := by
  by_contra hnot
  obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  obtain ⟨ψ, hψ, hψl⟩ :=
    (Oriented.isPoincareDualityOn_of_isOpen hO hn hW).exists_cupPairing_eq hjq l fun χ hχ => by
      rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
      exact Submodule.mem_map_of_mem hχ
  exact hl ((hψl _ hφ).symm.trans (h ψ hψ))

end TopologicalFour.SolvableAlgebraic
