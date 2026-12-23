/-
The branches at two loops of an irreducible piece.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Presented
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.AutCounts

/-!
# Exchanging the branches of one of two loops

Let a curve with four points be glued in the two orders to a curve with two nodes which meets it
only once.  If an automorphism of the glued curve exchanges the branches of one node, exchanging
those two points gives a point with the same two values, so the same point: one automorphism
exchanges them and fixes the branches of the other node.

## Main results

* `StableMappingClass.Recon.IsGluingHomeomorph.exists_agree_of_loop`.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g g' n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The marks and four more points. -/
private def fourMarks (m : Fin n → X) (x x' y y' : X) : Fin (n + 2 + 2) → X :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc m x : Fin (n + 1) → X) x' : Fin (n + 2) → X) y :
    Fin (n + 3) → X) y'

/-- The marks and two more points. -/
private def twoMarks (m : Fin n → X) (x x' : X) : Fin (n + 2) → X :=
  Fin.snoc (Fin.snoc m x : Fin (n + 1) → X) x'

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- The values of the marks with four more points. -/
private theorem fourMarks_apply (m : Fin n → X) (x x' y y' : X) :
    (∀ j : Fin n, fourMarks m x x' y y' j.castSucc.castSucc.castSucc.castSucc = m j) ∧
    fourMarks m x x' y y' (Fin.last n).castSucc.castSucc.castSucc = x ∧
    fourMarks m x x' y y' (Fin.last (n + 1)).castSucc.castSucc = x' ∧
    fourMarks m x x' y y' (Fin.last (n + 2)).castSucc = y ∧
    fourMarks m x x' y y' (Fin.last (n + 3)) = y' := by
  simp [fourMarks]

/-- A transposition leaves the other points. -/
private theorem swap_symm_of_ne {N : ℕ} {a b j : Fin N} (ha : (j : ℕ) ≠ a) (hb : (j : ℕ) ≠ b) :
    (Equiv.swap a b).symm j = j := by
  rw [Equiv.symm_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ rfl)) fun h => hb (h ▸ rfl)

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- Exchanging the branches of the first pair. -/
private theorem fourMarks_swap_fst (m : Fin n → X) (x x' y y' : X) (j : Fin (n + 2 + 2)) :
    fourMarks m x x' y y' ((Equiv.swap (Fin.last n).castSucc.castSucc.castSucc
        (Fin.last (n + 1)).castSucc.castSucc).symm j) = fourMarks m x' x y y' j := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := fourMarks_apply m x x' y y'
  obtain ⟨k₀, k₁, k₂, k₃, k₄⟩ := fourMarks_apply m x' x y y'
  induction j using Fin.lastCases with
  | last => rw [swap_symm_of_ne (by simp) (by simp), h₄, k₄]
  | cast j =>
    induction j using Fin.lastCases with
    | last => rw [swap_symm_of_ne (by simp) (by simp), h₃, k₃]
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [Equiv.symm_swap, Equiv.swap_apply_right, h₁, k₂]
      | cast j =>
        induction j using Fin.lastCases with
        | last => rw [Equiv.symm_swap, Equiv.swap_apply_left, h₂, k₁]
        | cast j => rw [swap_symm_of_ne (by simp [j.2.ne]) (by simp; omega), h₀, k₀]

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- Exchanging the branches of the second pair. -/
private theorem fourMarks_swap_snd (m : Fin n → X) (x x' y y' : X) (j : Fin (n + 2 + 2)) :
    fourMarks m x x' y y' ((Equiv.swap (Fin.last (n + 2)).castSucc
        (Fin.last (n + 3))).symm j) = fourMarks m x x' y' y j := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := fourMarks_apply m x x' y y'
  obtain ⟨k₀, k₁, k₂, k₃, k₄⟩ := fourMarks_apply m x x' y' y
  induction j using Fin.lastCases with
  | last => rw [Equiv.symm_swap, Equiv.swap_apply_right, h₃, k₄]
  | cast j =>
    induction j using Fin.lastCases with
    | last => rw [Equiv.symm_swap, Equiv.swap_apply_left, h₄, k₃]
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [swap_symm_of_ne (by simp) (by simp), h₂, k₂]
      | cast j =>
        induction j using Fin.lastCases with
        | last => rw [swap_symm_of_ne (by simp) (by simp), h₁, k₁]
        | cast j => rw [swap_symm_of_ne (by simp; omega) (by simp; omega), h₀, k₀]

/-- A biholomorphism carries a presentation to a presentation. -/
theorem IsPresentedIn.map_biholomorph [RiemannSurface X] {x : M.space g n} {P : Set (Sym2 X)}
    {m : Fin n → X} (hx : IsPresentedIn M e x P m univ) (E : RiemannSurface.Biholomorph X X) :
    IsPresentedIn M e x (Sym2.map E.toEquiv '' P) (fun j => E.toEquiv (m j)) univ := by
  obtain ⟨C, hC, i, hi, hio, hr, rfl, hm⟩ := hx
  exact ⟨C, hC, E.toEquiv ∘ i, E.mdifferentiable_toFun.comp hi,
    (biholHomeomorph E).isOpenEmbedding.comp hio,
    (range_comp _ _).trans (by rw [hr, image_univ, E.toEquiv.surjective.range_eq]),
    by rw [← image_comp]; simp [Sym2.map_map], fun j => congrArg _ (hm j)⟩

/-- **Two presentations of one point in a surface differ by a biholomorphism** of it. -/
theorem IsPresentedIn.exists_biholomorph [RiemannSurface X] {x : M.space g n}
    {P P' : Set (Sym2 X)} {m m' : Fin n → X} (hx : IsPresentedIn M e x P m univ)
    (hx' : IsPresentedIn M e x P' m' univ) :
    ∃ E : RiemannSurface.Biholomorph X X, Sym2.map E.toEquiv '' P = P' ∧
      ∀ j, E.toEquiv (m j) = m' j := by
  obtain ⟨C, hC, i, hi, hio, hr, rfl, hm⟩ := hx
  obtain ⟨D, hD, k, hk, hko, hkr, rfl, hkm⟩ := hx'
  obtain ⟨φ, hφ⟩ := mk_eq_mk_iff.1 (hC.symm.trans hD)
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective hi hio ⟨hio.injective, range_eq_univ.1 hr⟩
  obtain ⟨K, hK⟩ := exists_biholomorph_of_bijective (hk.comp φ.mdifferentiable_toFun)
    (hko.comp (biholHomeomorph φ).isOpenEmbedding)
    ⟨hko.injective.comp φ.toEquiv.injective,
      (range_eq_univ.1 hkr).comp φ.toEquiv.surjective⟩
  have key : ∀ t, (biholTrans (biholSymm E) K).toEquiv (i t) = k (φ.toEquiv t) := fun t =>
    (congrArg K.toEquiv (E.toEquiv.symm_apply_eq.2 (congrFun hE t).symm)).trans (congrFun hK t)
  refine ⟨biholTrans (biholSymm E) K, ?_, fun j => ?_⟩
  · rw [← hφ.1, ← image_comp, ← image_comp]
    simp only [comp_def, Sym2.map_map, key]
  · rw [← hm, key, ← hφ.2, hkm]

namespace IsGluingHomeomorph

variable (he : IsGluingHomeomorph M e)
include he

/-- The two values at a curve with four points. -/
private theorem presentedIn_values [RiemannSurface X] (h' : g' + 1 = g) {z : M.space g' (n + 2 + 2)}
    {m : Fin n → X} {x x' y y' : X}
    (hz : IsPresentedIn M e z ∅ (fourMarks m x x' y y') univ) :
    IsPresentedIn M e (M.glueNonsep (n := n + 2) h' z) {s(y, y')} (twoMarks m x x') univ ∧
      IsPresentedIn M e
        (M.glueNonsep (n := n + 2) h' (M.relabel (g := g') (pairExchange n) z))
        {s(x, x')} (twoMarks m y y') univ := by
  refine ⟨(he.presentedIn_glueNonsep hz h').congr (by simp [fourMarks]) (fun j => ?_) rfl,
    (he.presentedIn_glueNonsep (he.presentedIn_relabel hz (pairExchange n)) h').congr
      (by simp [fourMarks, pairExchange_symm_two, pairExchange_symm_three]) (fun j => ?_) rfl⟩
  · induction j using Fin.lastCases with
    | last => simp [fourMarks, twoMarks]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [fourMarks, twoMarks]
      | cast j => simp [fourMarks, twoMarks]
  · induction j using Fin.lastCases with
    | last => simp [fourMarks, twoMarks, pairExchange_symm_one]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [fourMarks, twoMarks, pairExchange_symm_zero]
      | cast j => simp [fourMarks, twoMarks, pairExchange_symm_apply]

/-- **At two loops met once** an automorphism of the glued curve moves the branches of either node
as one fixing those of the other does. -/
theorem exists_agree_of_loop {G : ℕ} (h : g + 1 = G) (h' : g' + 1 = g)
    {z : M.space g' (n + 2 + 2)}
    (heq : ∀ z', M.glueNonsep (n := n + 2) h' z' = M.glueNonsep (n := n + 2) h' z →
      M.glueNonsep (n := n + 2) h' (M.relabel (g := g') (pairExchange n) z') =
        M.glueNonsep (n := n + 2) h' (M.relabel (g := g') (pairExchange n) z) → z' = z)
    {C : StableNodalCurve G n}
    (hC : e G n (M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z)) =
      StableNodalCurve.Moduli.mk C)
    {za zb : Sym2 C.carrier} (hne : za ≠ zb) (hnodes : C.nodePairs = {za, zb})
    {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C) (hσa : Sym2.map σ za = za)
    (hσb : Sym2.map σ zb = zb) :
    ∃ τ ∈ automorphisms C, (∀ t ∈ zb, τ t = t) ∧ ∀ t ∈ za, τ t = σ t := by
  have hCp : IsPresentedIn M e (M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z))
      C.nodePairs C.mark univ :=
    ⟨C, hC, id, mdifferentiable_id, IsOpenEmbedding.id, range_id, by simp, fun _ => rfl⟩
  obtain ⟨x, x', hxP, hqz⟩ := he.exists_presentedIn_of_glueNonsep hCp
  obtain ⟨y, y', hyP, hz⟩ := he.exists_presentedIn_of_glueNonsep hqz
  have hnodes' : C.nodePairs = {s(x, x'), s(y, y')} := by
    have h₂ : C.nodePairs.ncard = 2 := by rw [hnodes, ncard_pair hne]
    refine (eq_of_subset_of_ncard_le (insert_subset hxP (singleton_subset_iff.2 hyP.1)) ?_
      (finite_range _)).symm
    rw [h₂, ncard_pair fun he' => hyP.2 he'.symm]
  have hz' : IsPresentedIn M e z ∅ (fourMarks C.mark x x' y y') univ := by
    refine hz.congr ?_ (fun _ => rfl) rfl
    rw [hnodes', sdiff_sdiff, union_singleton, pair_comm, sdiff_self]
  obtain ⟨hq, hη⟩ := he.presentedIn_values h' hz'
  have key : ∀ {π : Equiv.Perm (Fin (n + 2 + 2))} {u u' v v' : C.carrier},
      (∀ j, fourMarks C.mark x x' y y' (π.symm j) = fourMarks C.mark u u' v v' j) →
      s(u, u') = s(x, x') → s(v, v') = s(y, y') →
      (∃ δ ∈ automorphisms C, δ x = u ∧ δ x' = u' ∧ Sym2.map δ s(y, y') = s(y, y')) →
      (∃ δ ∈ automorphisms C, δ y = v ∧ δ y' = v' ∧ Sym2.map δ s(x, x') = s(x, x')) →
      ∃ τ ∈ automorphisms C, τ x = u ∧ τ x' = u' ∧ τ y = v ∧ τ y' = v' := by
    intro π u u' v v' hπ hu hv hδ hδ'
    have hπz := (he.presentedIn_relabel hz' π).congr rfl hπ rfl
    obtain ⟨hq', hη'⟩ := he.presentedIn_values h' hπz
    rw [hv] at hq'
    rw [hu] at hη'
    have move : ∀ {w w' : M.space g (n + 2)} {a a' b b' c c' : C.carrier},
        IsPresentedIn M e w {s(c, c')} (twoMarks C.mark a a') univ →
        IsPresentedIn M e w' {s(c, c')} (twoMarks C.mark b b') univ →
        (∃ δ ∈ automorphisms C, δ a = b ∧ δ a' = b' ∧ Sym2.map δ s(c, c') = s(c, c')) →
        w' = w := by
      rintro w w' a a' b b' c c' hw hw' ⟨δ, ⟨E, hE, rfl⟩, ha, ha', hc⟩
      refine hw'.eq ((hw.map_biholomorph E).congr (by rw [image_singleton, hc]) (fun j => ?_) rfl)
      induction j using Fin.lastCases with
      | last => simpa [twoMarks] using ha'
      | cast j =>
        induction j using Fin.lastCases with
        | last => simpa [twoMarks] using ha
        | cast j => simpa [twoMarks] using (hE.2 j).symm
    have hsame := heq _ (move hq hq' hδ) (move hη hη' hδ')
    rw [hsame] at hπz
    obtain ⟨E, -, hEm⟩ := hz'.exists_biholomorph hπz
    obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := fourMarks_apply C.mark x x' y y'
    obtain ⟨d₀, d₁, d₂, d₃, d₄⟩ := fourMarks_apply C.mark u u' v v'
    have hx := hEm (Fin.last n).castSucc.castSucc.castSucc
    have hx' := hEm (Fin.last (n + 1)).castSucc.castSucc
    have hy := hEm (Fin.last (n + 2)).castSucc
    have hy' := hEm (Fin.last (n + 3))
    rw [e₁, d₁] at hx
    rw [e₂, d₂] at hx'
    rw [e₃, d₃] at hy
    rw [e₄, d₄] at hy'
    refine ⟨E.toEquiv, ⟨E, ⟨?_, fun j => ?_⟩, rfl⟩, hx, hx', hy, hy'⟩
    · rw [hnodes', image_pair, Sym2.map_mk, Sym2.map_mk, hx, hx', hy, hy', hu, hv]
    · have := hEm j.castSucc.castSucc.castSucc.castSucc
      rw [e₀, d₀] at this
      exact this.symm
  obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ : za = s(x, x') ∧ zb = s(y, y') ∨ za = s(y, y') ∧ zb = s(x, x') := by
    have ha : za ∈ ({s(x, x'), s(y, y')} : Set _) := hnodes' ▸ hnodes ▸ mem_insert _ _
    have hb : zb ∈ ({s(x, x'), s(y, y')} : Set _) :=
      hnodes' ▸ hnodes ▸ mem_insert_of_mem _ rfl
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, hb.resolve_left hne.symm⟩
    · exact Or.inr ⟨rfl, hb.resolve_right hne.symm⟩
  all_goals subst za zb
  · rw [Sym2.map_mk] at hσa
    rcases Sym2.eq_iff.1 hσa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨1, one_mem _, fun _ _ => rfl, fun t ht => ?_⟩
      rcases Sym2.mem_iff.1 ht with rfl | rfl
      exacts [h₁.symm, h₂.symm]
    · obtain ⟨τ, hτ, t₁, t₂, t₃, t₄⟩ := key (fourMarks_swap_fst C.mark x x' y y')
        Sym2.eq_swap rfl ⟨σ, hσ, h₁, h₂, hσb⟩ ⟨1, one_mem _, rfl, rfl, by simp⟩
      refine ⟨τ, hτ, fun t ht => ?_, fun t ht => ?_⟩ <;> rcases Sym2.mem_iff.1 ht with rfl | rfl
      exacts [t₃, t₄, t₁.trans h₁.symm, t₂.trans h₂.symm]
  · rw [Sym2.map_mk] at hσa
    rcases Sym2.eq_iff.1 hσa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨1, one_mem _, fun _ _ => rfl, fun t ht => ?_⟩
      rcases Sym2.mem_iff.1 ht with rfl | rfl
      exacts [h₁.symm, h₂.symm]
    · obtain ⟨τ, hτ, t₁, t₂, t₃, t₄⟩ := key (fourMarks_swap_snd C.mark x x' y y')
        rfl Sym2.eq_swap ⟨1, one_mem _, rfl, rfl, by simp⟩ ⟨σ, hσ, h₁, h₂, hσb⟩
      refine ⟨τ, hτ, fun t ht => ?_, fun t ht => ?_⟩ <;> rcases Sym2.mem_iff.1 ht with rfl | rfl
      exacts [t₁, t₂, t₃.trans h₁.symm, t₄.trans h₂.symm]

end IsGluingHomeomorph

end StableMappingClass.Recon
