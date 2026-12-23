/-
Regions of a system inside the regions of a smaller one.
-/
import Canon.Lemmas.StableMappingClass.Chord.RegionSurface

/-!
# Refinement of regions

A larger system refines the regions at gaps.  A region of the smaller system that no new chord
cuts stays a region, and a region of the larger system properly inside one of the smaller lies on
one side of a new chord in it.

## Main results

* `StableMappingClass.Chord.gapRegion_subset`
* `StableMappingClass.Chord.IsRegion.exists_side`
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E E' : Set (Sym2 P)} {R R' T : Set P} {x y : P}
    {A A' : Set P}

/-- A gap region of a larger system lies in that of the gap containing it. -/
theorem gapRegion_subset (h : E ⊆ E') (hA : ∀ y, s(x, y) ∈ E → (y ∈ A' ↔ y ∈ A)) :
    gapRegion Q E' x A' ⊆ gapRegion Q E x A := fun _ hz =>
  ⟨hz.1, fun y hy => ⟨fun hyA => (hz.2.1 y (h hy)).1 ((hA y hy).2 hyA),
    fun hyA => (hz.2.1 y (h hy)).2 fun h' => hyA ((hA y hy).1 h')⟩,
    fun c hc => hz.2.2 c (h hc)⟩

/-- An unseparated point is in the region at the gap just below it. -/
theorem mem_gapRegion_below (hy : y ∈ Q) (h : Unseparated E x y) :
    y ∈ gapRegion Q E x {w | Between x w y} := by
  refine ⟨hy, fun w _ => ⟨fun hw hw' => ?_, fun hw hw' => hw hw'⟩, h⟩
  have : Between x w y := hw
  grind [Between]

/-- An unseparated point is in the region at the gap just above it. -/
theorem mem_gapRegion_above (hy : y ∈ Q) (h : Unseparated E x y) :
    y ∈ gapRegion Q E x {w | ¬Between x y w} := by
  refine ⟨hy, fun w _ => ⟨fun hw hw' => hw hw', fun hw hw' => ?_⟩, h⟩
  have : Between x y w := not_not.1 hw
  grind [Between]

/-- The region just below a chord lies on one side of it. -/
theorem not_between_of_mem_below {z : P} (hxy : s(x, y) ∈ E)
    (hz : z ∈ gapRegion Q E x {w | Between x w y}) : ¬Between x y z :=
  (hz.2.1 y hxy).2 fun h : Between x y y => h.ne_right rfl

/-- The region just above a chord lies on one side of it. -/
theorem not_between_of_mem_above {z : P} (hxy : s(x, y) ∈ E)
    (hz : z ∈ gapRegion Q E x {w | ¬Between x y w}) : ¬Between x z y :=
  (hz.2.1 y hxy).1 fun h : Between x y y => h.ne_right rfl

/-- A region that the larger system does not cut is one of its regions. -/
theorem IsRegion.of_unseparated (h : IsRegion Q E R) (hsub : E ⊆ E')
    (hR : ∀ a ∈ R, ∀ b ∈ R, Unseparated E' a b) : IsRegion Q E' R :=
  ⟨⟨h.subset, hR⟩, fun _ hS hle =>
    h.2 ⟨hS.1, fun a ha b hb c hc => hS.2 a ha b hb c (hsub hc)⟩ hle⟩

/-- A chord in another region cuts no region. -/
theorem IsRegion.not_linked_of_ne (h : IsRegion Q E R) (h' : IsRegion Q E R') (hne : R ≠ R')
    {u v a b : P} (hu : u ∈ R') (hv : v ∈ R') (ha : a ∈ R) (hb : b ∈ R) : ¬Linked u v a b :=
  fun hl => hne (h.eq_of_linked h' ha hb hu hv (linked_comm.mpr hl))

/-- The region at a gap has three points. -/
theorem exists_three_mem_gapRegion (hS : IsSurface H Q) (hE : IsSystem H Q E)
    (hes : IsEssentialSystem Q E) (hx : x ∈ Q)
    (hA : ∀ y ∈ A, ∀ y', s(x, y') ∈ E → Between x y' y → y' ∈ A)
    (hthree : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ x ∧ b ≠ x ∧ a ≠ b) :
    ∃ a ∈ gapRegion Q E x A, ∃ b ∈ gapRegion Q E x A, a ≠ x ∧ b ≠ x ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, hab, -, -⟩ := exists_bounds hS hE hes hx hA hthree
  exact ⟨a, ha, b, hb, hab.ne_left.symm, hab.ne_outer.symm, hab.ne_right⟩

/-- A region properly inside one of a smaller system lies beside a new chord in that region. -/
theorem IsRegion.exists_side (hS : IsSurface H Q) (hE' : IsSystem H Q E')
    (hR : IsRegion Q E R) (hT : IsRegion Q E' T) (hTR : T ⊆ R) (hne : T ≠ R)
    {t₁ t₂ t₃ : P} (h₁₂ : t₁ ≠ t₂) (h₂₃ : t₂ ≠ t₃) (h₁₃ : t₁ ≠ t₃) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (ht₃ : t₃ ∈ T) :
    ∃ u v, s(u, v) ∈ E' ∧ s(u, v) ∉ E ∧ u ∈ T ∧ v ∈ T ∧ ∀ z ∈ T, ¬Between u v z := by
  obtain ⟨p, hpR, hpT⟩ : ∃ p ∈ R, p ∉ T := by
    by_contra h
    push Not at h
    exact hne (Set.Subset.antisymm hTR h)
  let C : Set (P × P) :=
    {uv | s(uv.1, uv.2) ∈ E' ∧ Between uv.1 uv.2 p ∧ ∀ z ∈ T, ¬Between uv.1 uv.2 z}
  have hCne : C.Nonempty := by
    have : ∃ z ∈ T, ¬Unseparated E' p z := by
      by_contra h
      push Not at h
      exact hpT (hT.mem_of_unseparated (hR.subset hpR) h)
    obtain ⟨z, hz, hns⟩ := this
    rw [Unseparated] at hns
    push Not at hns
    obtain ⟨c, hc, hcr⟩ := hns
    induction c using Sym2.ind with
    | h u v =>
      rcases crosses_mk.mp hcr with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
      · refine ⟨(v, u), Sym2.eq_swap ▸ hc, ?_, fun w hw hb => ?_⟩
        · simp only; grind [Between]
        · exact hT.isUnseparated.not_linked hz hw hc (by simp only at hb; grind [Linked, Between])
      · refine ⟨(u, v), hc, ?_, fun w hw hb => ?_⟩
        · simp only; grind [Between]
        · exact hT.isUnseparated.not_linked hz hw hc (by simp only at hb; grind [Linked, Between])
  have hfin : ∀ t ∈ T, {uv : P × P | s(uv.1, uv.2) ∈ E' ∧ Linked uv.1 uv.2 p t}.Finite := by
    intro t ht
    classical
    refine ((hE'.finite_setOf_crosses hS (hR.subset hpR) (hT.subset ht)).biUnion fun c _ =>
      (c.toFinset ×ˢ c.toFinset).finite_toSet).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hl⟩
    exact Set.mem_biUnion (x := s(u, v)) ⟨huv, crosses_mk.mpr hl⟩ (by simp)
  have hstrict : ∀ uv ∈ C, ∃ t ∈ ({t₁, t₂, t₃} : Set P), t ∈ T ∧ Linked uv.1 uv.2 p t := by
    rintro ⟨u, v⟩ ⟨-, hp, hside⟩
    have h₁ := hside t₁ ht₁
    have h₂ := hside t₂ ht₂
    have h₃ := hside t₃ ht₃
    simp only at hp h₁ h₂ h₃ ⊢
    have : Linked u v p t₁ ∨ Linked u v p t₂ ∨ Linked u v p t₃ := by
      grind (splits := 40) [Linked, Between]
    rcases this with h | h | h
    exacts [⟨t₁, by simp, ht₁, h⟩, ⟨t₂, by simp, ht₂, h⟩, ⟨t₃, by simp, ht₃, h⟩]
  have hCfin : C.Finite := by
    refine (((hfin t₁ ht₁).union (hfin t₂ ht₂)).union (hfin t₃ ht₃)).subset fun uv huv => ?_
    obtain ⟨t, ht, -, hl⟩ := hstrict uv huv
    rcases ht with rfl | rfl | rfl
    exacts [Or.inl (Or.inl ⟨huv.1, hl⟩), Or.inl (Or.inr ⟨huv.1, hl⟩), Or.inr ⟨huv.1, hl⟩]
  obtain ⟨⟨u, v⟩, ⟨huv, hp, hside⟩, hmin⟩ := Set.Finite.exists_minimalFor
    (fun uv : P × P => {z ∈ Q | ¬Between uv.1 uv.2 z}) C hCfin hCne
  simp only at huv hp hside
  have key : ∀ w, (w = u ∨ w = v) → w ∈ T := by
    intro w hw
    refine hT.mem_of_unseparated (hw.elim (fun e => e ▸ hE'.mem u v huv)
      fun e => e ▸ hE'.mem_right huv) fun t ht c hc hcr => ?_
    induction c using Sym2.ind with
    | h r s =>
      have hwQ : w ∈ Q := hw.elim (fun e => e ▸ hE'.mem u v huv) fun e => e ▸ hE'.mem_right huv
      have hunl := hE'.not_linked huv hc
      have ht' := hside t ht
      obtain ⟨r', s', hc', hwr, hts⟩ : ∃ r' s', s(r', s') ∈ E' ∧ Between r' w s' ∧
          Between s' t r' := by
        rcases crosses_mk.mp hcr with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
        exacts [⟨r, s, hc, k₁, k₂⟩, ⟨s, r, Sym2.eq_swap ▸ hc, k₂, k₁⟩]
      have hunl' := hE'.not_linked huv hc'
      have hp' : Between s' r' p := by
        clear hmin hside hCne hCfin hfin hstrict hcr hunl
        rcases hw with rfl | rfl <;> grind (splits := 40) [Linked, Between]
      have hmem : (s', r') ∈ C := by
        refine ⟨Sym2.eq_swap ▸ hc', hp', fun z hz hb => hT.isUnseparated.not_linked ht hz hc' ?_⟩
        simp only at hb
        grind [Linked, Between]
      have hle : {z ∈ Q | ¬Between s' r' z} ⊆ {z ∈ Q | ¬Between u v z} := fun z hz =>
        ⟨hz.1, fun hb => hz.2 (by
          clear hmin hside hCne hCfin hfin hstrict hcr hunl hmem
          rcases hw with rfl | rfl <;> grind (splits := 40) [Linked, Between])⟩
      have := (hmin hmem hle ⟨hwQ, by rcases hw with rfl | rfl <;> grind [Between]⟩).2
      exact this (by grind [Between])
  refine ⟨u, v, huv, fun hE => ?_, key u (Or.inl rfl), key v (Or.inr rfl), hside⟩
  obtain ⟨t, -, ht, hl⟩ := hstrict (u, v) ⟨huv, hp, hside⟩
  exact hR.isUnseparated.not_linked hpR (hTR ht) hE hl

end StableMappingClass.Chord
