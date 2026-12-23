import Canon.Models.TangleStacking.CompactSupport
import Canon.Models.TangleStacking.IsotopyRelation

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Isotopy with compact support is reflexive: the constant isotopy, with empty support. -/
theorem isotopicCS_refl (T : RibbonTangle Lab) : IsotopicCS T T := by
  refine ⟨rfl, rfl, Prod.snd, Equiv.refl _, Equiv.refl _, fun _ => Homeomorph.refl _,
    fun _ => Homeomorph.refl _, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, fun c => ?_, fun b p => rfl, fun j p => rfl,
    fun j => ⟨fun z => rfl, ⟨ContinuousMap.fst, fun θ s => rfl, fun s => ?_⟩⟩,
    ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩⟩
  · cases c <;> rfl
  · exact (zero_add _).symm

/-- Isotopy with compact support is symmetric: the isotopy `t ↦ φ₁⁻¹ ∘ φ_{1-t}` is the identity
outside the support of `φ`. -/
theorem IsotopicCS.symm {T T' : RibbonTangle Lab} (h : IsotopicCS T T') : IsotopicCS T' T := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ,
    ⟨K, hK, hKfix⟩⟩ := h
  obtain ⟨ψ₁, hψ₁, hψ₁1, hψ₁2⟩ := hinv 1
  refine ⟨hs.symm, ht.symm, fun p => ψ₁ (φ (1 - p.1, p.2)), eb.symm, ea.symm,
    fun b => (ρb (eb.symm b)).symm, fun j => (ρa (ea.symm j)).symm,
    hψ₁.comp (hφ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)),
    fun t => ?_, fun p => ?_, ⟨ε, hε, fun t p hp => ?_⟩, fun c => ?_, fun b p => ?_,
    fun j p => ?_, fun j => ?_, ⟨K, hK, fun t p hp => ?_⟩⟩
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv (1 - t)
    refine ⟨fun q => ψ (φ (1, q)), hψ.comp (hφ.comp (contDiff_const.prodMk contDiff_id)),
      fun p => ?_, fun q => ?_⟩
    · simp only [hψ₁2, hψ1]
    · simp only [hψ2, hψ₁1]
  · show ψ₁ (φ (1 - 0, p)) = p
    rw [sub_zero, hψ₁1]
  · show ψ₁ (φ (1 - t, p)) = p
    rw [hfix (1 - t) p hp]
    have := hψ₁1 p
    rwa [hfix 1 p hp] at this
  · have := hl (Sum.map eb.symm ea.symm c)
    rw [Sum.map_map, Equiv.self_comp_symm, Equiv.self_comp_symm, Sum.map_id_id] at this
    exact this.symm
  · show ψ₁ (φ (1 - 1, T'.toFun (.inl (b, p)))) = _
    rw [sub_self, h0]
    have := hb (eb.symm b) ((ρb (eb.symm b)).symm p)
    rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    rw [← this, hψ₁1]
  · show ψ₁ (φ (1 - 1, T'.toFun (.inr (j, p)))) = _
    rw [sub_self, h0]
    have := ha (ea.symm j) ((ρa (ea.symm j)).symm p)
    rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    rw [← this, hψ₁1]
  · obtain ⟨hside, Θ, hΘ, hΘ2⟩ := hρ (ea.symm j)
    exact symm_side_and_lift (ρa (ea.symm j)) hside Θ hΘ hΘ2
  · show ψ₁ (φ (1 - t, p)) = p
    rw [hKfix (1 - t) p hp]
    have := hψ₁1 p
    rwa [hKfix 1 p hp] at this

/-- Isotopy with compact support is transitive: the composite isotopy `t ↦ φ'_t ∘ φ_t` is the
identity outside the union of the two supports. -/
theorem IsotopicCS.trans {T T' T'' : RibbonTangle Lab} (h : IsotopicCS T T')
    (h' : IsotopicCS T' T'') : IsotopicCS T T'' := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ,
    ⟨K, hK, hKfix⟩⟩ := h
  obtain ⟨hs', ht', φ', eb', ea', ρb', ρa', hφ', hinv', h0', ⟨ε', hε', hfix'⟩, hl', hb', ha',
    hρ', ⟨K', hK', hKfix'⟩⟩ := h'
  refine ⟨hs.trans hs', ht.trans ht', fun p => φ' (p.1, φ p), eb.trans eb', ea.trans ea',
    fun b => (ρb b).trans (ρb' (eb b)), fun j => (ρa j).trans (ρa' (ea j)),
    hφ'.comp (contDiff_fst.prodMk hφ), fun t => ?_, fun p => ?_, ⟨min ε ε', lt_min hε hε',
      fun t p hp => ?_⟩, fun c => ?_, fun b p => ?_, fun j p => ?_, fun j => ?_,
    ⟨K ∪ K', hK.union hK', fun t p hp => ?_⟩⟩
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv t
    obtain ⟨ψ', hψ', hψ1', hψ2'⟩ := hinv' t
    refine ⟨ψ ∘ ψ', hψ.comp hψ', fun p => ?_, fun p => ?_⟩
    · simp only [Function.comp_apply, hψ1', hψ1]
    · simp only [Function.comp_apply, hψ2, hψ2']
  · simp only [h0, h0']
  · have hp1 : p.2.2 < ε ∨ 1 - ε < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_left ε ε']) hp)
    have hp2 : p.2.2 < ε' ∨ 1 - ε' < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_right _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_right ε ε']) hp)
    simp only [hfix t p hp1, hfix' t p hp2]
  · rw [← hl c, ← hl' (Sum.map eb ea c), Sum.map_map]
    rfl
  · simp only [hb, hb']
    rfl
  · simp only [ha, ha']
    rfl
  · obtain ⟨hside, Θ, hΘ, hΘ2⟩ := hρ j
    obtain ⟨hside', Θ', hΘ', hΘ2'⟩ := hρ' (ea j)
    have hsplit : ∀ θ (s : I), ρa j (Circle.exp θ, s) =
        (Circle.exp (Θ (θ, s)), (ρa j (Circle.exp θ, s)).2) := fun θ s =>
      Prod.ext (hΘ θ s) rfl
    refine ⟨fun z => ?_, ⟨⟨fun p => Θ' (Θ p, (ρa j (Circle.exp p.1, p.2)).2), by
      fun_prop⟩, fun θ s => ?_, fun s => ?_⟩⟩
    · show (ρa' (ea j) (ρa j (z, 0))).2 = 0
      have : ρa j (z, 0) = ((ρa j (z, 0)).1, 0) := Prod.ext rfl (hside z)
      rw [this, hside']
    · show (ρa' (ea j) (ρa j (Circle.exp θ, s))).1 = _
      rw [hsplit θ s, hΘ']
      rfl
    · show Θ' (Θ (2 * Real.pi, s), (ρa j (Circle.exp (2 * Real.pi), s)).2) =
        Θ' (Θ (0, s), (ρa j (Circle.exp 0, s)).2) + 2 * Real.pi
      rw [hΘ2, Circle.exp_two_pi, ← Circle.exp_zero,
        lift_add_two_pi (ρa' (ea j)) Θ' hΘ' hΘ2']
  · have hpK : p ∉ K := fun hm => hp (Or.inl hm)
    have hpK' : p ∉ K' := fun hm => hp (Or.inr hm)
    show φ' (t, φ (t, p)) = p
    rw [hKfix t p hpK, hKfix' t p hpK']

/-- Isotopy with compact support is an equivalence relation. -/
theorem isotopicCS_equivalence : Equivalence (@IsotopicCS Lab) :=
  ⟨isotopicCS_refl, IsotopicCS.symm, IsotopicCS.trans⟩

end TangleStacking
