/-
A compact plane graph is cut into legs.
-/
import Canon.Lemmas.Skein.Spider.StarGraph.Basic
import Canon.Lemmas.Skein.Spider.StarGraph.Trimmed

/-!
# Compact plane graphs are cut into legs

## Main results

* `Skein.exists_isStarGraph`
-/

open Set Topology

namespace Skein

/-- A compact set in the closed lower half plane that near each of its points consists of finitely
many arcs which begin there is a plane graph and can be cut into legs. -/
theorem exists_isStarGraph {G V : Set ℂ} {n : ℕ} (hG : IsCompact G) (h₀ : ∀ z ∈ G, z.im ≤ 0)
    (hV : V ⊆ G) (hVf : V.Finite) (hV₀ : ∀ z ∈ V, z.im < 0)
    (hend : ∀ z : ℂ, z.im = 0 → (z ∈ G ↔ ∃ k < n, z = (k : ℕ)))
    (hloc : ∀ z ∈ G, ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (z ∉ V → z.im < 0 → m = 2) ∧
      (z.im = 0 → m = 1) ∧ (∀ i, ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = z ∧ MapsTo (γ i) (Icc 0 1) G) ∧
      (∀ i j, i ≠ j → γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 ⊆ {z}) ∧
      {z} ∪ ⋃ i, γ i '' Ico 0 1 ∈ 𝓝[G] z) :
    ∃ (Λ : Type) (_ : Finite Λ) (a : Λ → Set ℂ) (c f : Λ → ℂ),
      IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f ∧ V ∪ ⋃ l, a l = G := by
  classical
  have hst : HasStars G V := fun z hz W hW => by
    obtain ⟨m, γ, hm, hm', h, hi, hn⟩ := hloc z hz
    obtain ⟨δ, hδ, hδW⟩ := exists_isStar hz h hi hn hW
    exact ⟨m, δ, hm, hm', hδ, hδW⟩
  have hE : (G ∩ {z | z.im = 0}).Finite := ((finite_lt_nat n).image (Nat.cast : ℕ → ℂ)).subset
    fun z hz => by
      obtain ⟨k, hk, rfl⟩ := (hend z hz.2).1 hz.1
      exact ⟨k, hk, rfl⟩
  obtain ⟨T₀, hT₀G, hT₀, hT₀n, hC⟩ := hst.exists_finite hG h₀ hE
  have hTf : (V ∪ T₀).Finite := hVf.union hT₀
  have hTG : V ∪ T₀ ⊆ G := union_subset hV hT₀G
  have hTn : ∀ z ∈ V ∪ T₀, z.im < 0 := fun z hz => hz.elim (hV₀ z) (hT₀n z)
  obtain ⟨m, γ, hm, h⟩ := hst.exists_isStarFamily hTf hTG hTn
  obtain ⟨M, H, τ, h₁, h₂, h₃⟩ := h.exists_halves (fun z hz W hW => (hst z hz W hW).imp
    fun _ ⟨γ, h, h'⟩ => ⟨γ, fun hz => h fun hz' => hz (.inl hz'), h'⟩) hG h₀ hTf hTn hE
  have := hTf.to_subtype
  let b (l : Σ v, Fin (m v)) : tips G γ := ⟨γ l.1 l.2 (1 / 2), .inl ⟨l, rfl⟩⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hb (l) : (b l : ℂ).im < 0 := h.neg l.1 l.2 _ hhalf
  have hbi {l k} (e : b l = b k) : l = k := by
    rcases h.eq_or_eq hhalf hhalf (congrArg Subtype.val e) with e | e
    · exact e.1
    · norm_num at e
  have hbs (x : tips G γ) (hx : (x : ℂ).im < 0) : ∃ l, b l = x := by
    obtain ⟨x, ⟨l, e⟩ | hx'⟩ := x
    exacts [⟨l, Subtype.ext e⟩, absurd hx'.2 hx.ne]
  -- the halves at the leg `l`
  let R (l : Σ v, Fin (m v)) (x : tips G γ) : Prop := x = b l ∨ x = τ (b l) ∧ (x : ℂ).im = 0
  have hR {l k x} (hl : R l x) (hk : R k x) : l = k := by
    rcases hl with rfl | ⟨rfl, hl⟩ <;> rcases hk with e | ⟨e, hk⟩
    · exact hbi e
    · exact absurd hk (hb l).ne
    · exact absurd hl (e ▸ (hb k).ne)
    · exact hbi (by rw [← (h₁ (b l)).2.1, e, (h₁ (b k)).2.1])
  have hR' {l k x} (hlk : l ≠ k) (hl : R l x) (hk : R k (τ x)) : x = b l ∧ τ x = b k := by
    refine ⟨hl.resolve_right fun ⟨e, _⟩ => hlk (hR (.inl rfl) (k := k) ?_),
      hk.resolve_right fun ⟨e, _⟩ => hlk (hR hl (.inl ?_))⟩
    · rwa [e, (h₁ (b l)).2.1] at hk
    · rw [← (h₁ x).2.1, e, (h₁ (b k)).2.1]
  have hMn (x) : (M x).im < 0 := by
    have hx := (h₁ x).2.2.2.1
    have hMG := ((h₁ x).2.2.2.2.1 hx.left_mem).1
    exact (h₀ _ hMG).lt_of_ne fun e => hx.ne ((h₁ x).2.2.2.2.2 _ hx.left_mem (.inr ⟨hMG, e⟩))
  -- the inner halves of the arcs of the stars
  let L (l : Σ v, Fin (m v)) : Set ℂ := γ l.1 l.2 '' Icc 0 (1 / 2)
  have hL {l z} (hz : z ∈ L l) (hz' : z ∈ trimmed G γ) : z = b l := eq_of_mem_trimmed hz hz'
  have hLG {l} : L l ⊆ G := by
    rintro _ ⟨t, ht, rfl⟩
    exact (h.star l.1).mapsTo l.2 ⟨ht.1, by linarith [ht.2]⟩
  let a (l : Σ v, Fin (m v)) : Set ℂ := L l ∪ ⋃ x ∈ {x | R l x}, H x
  let f (l : Σ v, Fin (m v)) : ℂ := if (τ (b l) : ℂ).im = 0 then τ (b l) else M (b l)
  have hf {l} (hl : (τ (b l) : ℂ).im = 0) : f l = τ (b l) := if_pos hl
  have hf' {l} (hl : (τ (b l) : ℂ).im ≠ 0) : f l = M (b l) := if_neg hl
  have hfim {l} : (f l).im = 0 ↔ (τ (b l) : ℂ).im = 0 := by
    by_cases hl : (τ (b l) : ℂ).im = 0
    · rw [hf hl]
    · rw [hf' hl]
      exact iff_of_false (hMn _).ne hl
  have hLH {l k x z} (hlk : l ≠ k) (hz : z ∈ L l) (hx : R k x) : z ∉ H x := fun hzx => by
    obtain rfl := hL hz ((h₁ x).2.2.2.2.1 hzx)
    exact hlk (hR (.inl rfl) (Subtype.ext ((h₁ x).2.2.2.2.2 _ hzx (b l).2) ▸ hx))
  -- each component of the trimmed set has a tip of a star
  have hcomp {z} (hz : z ∈ trimmed G γ) : ∃ l, z ∈ H (b l) ∪ H (τ (b l)) := by
    obtain ⟨C, hCZ, hzC, hCc, hCc', hCx⟩ := h₃ z hz
    obtain ⟨v, i, hi⟩ := h.exists_mem hTf hTG (fun C h h' h'' hne => (hC C h h' h'' hne).mono
      (inter_subset_inter_right C subset_union_right)) hCZ hCc hCc' ⟨z, hzC⟩
    exact ⟨⟨v, i⟩, hCx (b ⟨v, i⟩) hi⟩
  refine ⟨Σ v, Fin (m v), inferInstance, a, fun l => l.1, f, ⟨hVf, hV₀, fun l => ?_,
    fun l z hz hzf => ?_, fun l k hlk z hz hz' => ?_, fun l k e => ?_, fun l z hz hzV => ?_,
    fun l => ?_, fun k hk => ?_, fun l => ?_⟩, ?_⟩
  · have hA := (h.isArc l.1 l.2).union (h₁ (b l)).2.2.2.1.symm (Subset.antisymm
      (fun z hz => hL hz.1 ((h₁ (b l)).2.2.2.2.1 hz.2))
      (singleton_subset_iff.2 ⟨(h.isArc l.1 l.2).right_mem, (h₁ (b l)).2.2.2.1.right_mem⟩))
    by_cases hl : (τ (b l) : ℂ).im = 0
    · have hRl : {x | R l x} = {b l, τ (b l)} :=
        Set.ext fun x => or_congr_right (and_iff_left_of_imp fun e => e ▸ hl)
      simp only [a, hRl, biUnion_pair, ← union_assoc, hf hl]
      have hB := (h₁ (τ (b l))).2.2.2.1
      rw [(h₁ (b l)).2.2.1] at hB
      refine hA.union hB (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hA.right_mem, hB.left_mem⟩))
      rintro z ⟨hz | hz, hz'⟩
      · obtain rfl := hL hz ((h₁ _).2.2.2.2.1 hz')
        exact absurd (Subtype.ext ((h₁ _).2.2.2.2.2 _ hz' (b l).2)) (h₁ (b l)).1.symm
      · exact (h₂ _ _ (h₁ (b l)).1.symm z hz hz').2
    · have hRl : {x | R l x} = {b l} := Set.ext fun x => or_iff_left fun e => hl (e.1 ▸ e.2)
      simpa only [a, hRl, biUnion_singleton, hf' hl] using hA
  · rcases hz with hz | hz
    · obtain ⟨t, ht, rfl⟩ := hz
      exact h.neg l.1 l.2 t ⟨ht.1, by linarith [ht.2]⟩
    · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      have hzG := ((h₁ x).2.2.2.2.1 hz).1
      refine (h₀ z hzG).lt_of_ne fun hz0 => ?_
      obtain rfl := (h₁ x).2.2.2.2.2 z hz (.inr ⟨hzG, hz0⟩)
      rcases hx with rfl | ⟨rfl, hx⟩
      exacts [(hb l).ne hz0, hzf (hf hx).symm]
  · rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · obtain ⟨s, hs, rfl⟩ := hz
      obtain ⟨t, ht, e⟩ := hz'
      rcases h.eq_or_eq ⟨ht.1, by linarith [ht.2]⟩ ⟨hs.1, by linarith [hs.2]⟩ e with e' | ⟨rfl, rfl⟩
      · exact absurd e'.1.symm hlk
      · exact .inl ⟨(h.star l.1).zero l.2, e.symm.trans ((h.star k.1).zero k.2)⟩
    · obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 hz'
      exact absurd hz' (hLH hlk hz hx)
    · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      exact absurd hz (hLH hlk.symm hz' hx)
    · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨y, hy, hz'⟩ := mem_iUnion₂.1 hz'
      obtain ⟨rfl, rfl⟩ := h₂ x y (fun e => hlk (hR hx (e ▸ hy))) z hz hz'
      obtain ⟨rfl, e⟩ := hR' hlk hx hy
      refine .inr ⟨(hf' (e ▸ (hb k).ne)).symm, ?_⟩
      rw [hf' (by rw [← e, (h₁ _).2.1]; exact (hb l).ne), ← e, (h₁ _).2.2.1]
  · refine notMem_of_mem_trimmed (G := G) (γ := γ) ?_ l.1.2
    rw [e]
    by_cases hk : (τ (b k) : ℂ).im = 0
    · exact hf hk ▸ h.tips_subset hTn (τ (b k)).2
    · exact hf' hk ▸ (h₁ (b k)).2.2.2.2.1 (h₁ (b k)).2.2.2.1.left_mem
  · rcases hz with hz | hz
    · obtain ⟨t, ht, rfl⟩ := hz
      exact h.eq_of_mem l.1 l.2 t ⟨ht.1, by linarith [ht.2]⟩ (.inl hzV)
    · obtain ⟨x, -, hz⟩ := mem_iUnion₂.1 hz
      exact absurd (.inl hzV) (notMem_of_mem_trimmed ((h₁ x).2.2.2.2.1 hz))
  · by_cases hl : (τ (b l) : ℂ).im = 0
    · obtain ⟨k, hk, e⟩ := (hend _ hl).1 (h.tips_subset hTn (τ (b l)).2).1
      refine .inr ⟨k, hk, (hf hl).trans e, fun j hj => hbi ?_⟩
      have hj0 := hfim.1 (hj ▸ hfim.2 hl)
      rw [hf hl, hf hj0] at hj
      rw [← (h₁ (b j)).2.1, Subtype.ext hj, (h₁ (b l)).2.1]
    · obtain ⟨k, hk⟩ := hbs (τ (b l))
        ((h₀ _ (h.tips_subset hTn (τ (b l)).2).1).lt_of_ne hl)
      have hkl : τ (b k) = b l := by rw [hk, (h₁ (b l)).2.1]
      refine .inl ⟨hf' hl ▸ hMn _, k, fun e => (h₁ (b l)).1 (e ▸ hk.symm), ?_, fun j hj => ?_⟩
      · rw [hf' hl, hf' (hkl ▸ (hb l).ne), hk, (h₁ (b l)).2.2.1]
      · by_contra! hne
        have hj0 : (τ (b j) : ℂ).im ≠ 0 := fun e => hl (hfim.1 (hj ▸ hfim.2 e))
        rw [hf' hl, hf' hj0] at hj
        have := h₂ (b l) (b j) (fun e => hne.1 (hbi e).symm) _ (h₁ (b l)).2.2.2.1.left_mem
          (hj ▸ (h₁ (b j)).2.2.2.1.left_mem)
        exact hne.2 (hbi (this.1.trans hk.symm))
  · have hkG : (k : ℂ) ∈ G := (hend k (by simp)).2 ⟨k, hk, rfl⟩
    have hkt : (k : ℂ) ∈ tips G γ := .inr ⟨hkG, by simp⟩
    obtain ⟨l, hl | hl⟩ := hcomp (h.tips_subset hTn hkt)
    · have := (h₁ _).2.2.2.2.2 _ hl hkt
      exact absurd (hb l) (by simp [← this])
    · have := (h₁ _).2.2.2.2.2 _ hl hkt
      exact ⟨l, (hf (by simp [← this])).trans this.symm⟩
  · obtain ⟨v, i⟩ := l
    refine or_iff_not_imp_left.2 fun hv => ⟨⟨v, i.rev⟩, ?_, rfl, ?_⟩
    · intro e
      have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj e).2)
      have := hm v hv
      have := i.2
      rw [Fin.val_rev] at *
      omega
    · rintro ⟨w, j⟩ e
      obtain rfl : w = v := Subtype.ext e
      have := hm w hv
      have hij : j = i ∨ j = i.rev := by
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev]
        omega
      exact hij.imp (congrArg _) (congrArg _)
  · refine Subset.antisymm (union_subset hV (iUnion_subset fun l => union_subset hLG
      (iUnion₂_subset fun x _ => (h₁ x).2.2.2.2.1.trans sdiff_subset))) fun z hz => ?_
    by_cases hzt : z ∈ trimmed G γ
    · obtain ⟨l, hl | hl⟩ := hcomp hzt
      · exact .inr (mem_iUnion.2 ⟨l, .inr (mem_iUnion₂.2 ⟨_, .inl rfl, hl⟩)⟩)
      · by_cases hl0 : (τ (b l) : ℂ).im = 0
        · exact .inr (mem_iUnion.2 ⟨l, .inr (mem_iUnion₂.2 ⟨_, .inr ⟨rfl, hl0⟩, hl⟩)⟩)
        · obtain ⟨k, hk⟩ := hbs (τ (b l))
            ((h₀ _ (h.tips_subset hTn (τ (b l)).2).1).lt_of_ne hl0)
          exact .inr (mem_iUnion.2 ⟨k, .inr (mem_iUnion₂.2 ⟨_, .inl hk.symm, hl⟩)⟩)
    · rcases mem_of_notMem_trimmed hz hzt with hz' | hz'
      · refine or_iff_not_imp_left.2 fun hzV => ?_
        have := hm ⟨z, hz'⟩ hzV
        let l : Σ v, Fin (m v) := ⟨⟨z, hz'⟩, ⟨0, by omega⟩⟩
        exact mem_iUnion.2 ⟨l, .inl ⟨0, by norm_num, (h.star l.1).zero l.2⟩⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
        exact .inr (mem_iUnion.2 ⟨l, .inl hl⟩)

end Skein
