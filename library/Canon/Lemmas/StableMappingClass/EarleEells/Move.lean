/-
Smooth families of compactly supported diffeomorphisms.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Families of compactly supported diffeomorphisms

A *move* of a manifold `M` over a space of parameters `P` is a smooth family of diffeomorphisms of
`M` which are the identity outside one compact set. It is a *loop* when it is the identity for
parameters outside a ball. Two loops are homotopic when a move over `ℝ × P` that is a loop in `P`
uniformly in the time joins them; this is homotopy of the based spheres that they represent.

## Main definitions and results

* `StableMappingClass.EarleEells.Move`, `StableMappingClass.EarleEells.Move.IsLoop`,
  `StableMappingClass.EarleEells.Move.Homotopic`.
* `StableMappingClass.EarleEells.Move.Homotopic.trans`: concatenation of homotopies.
* `StableMappingClass.EarleEells.Move.exists_implant`,
  `StableMappingClass.EarleEells.Move.exists_restrict`: transport along open embeddings.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of compactly supported diffeomorphisms, with its inverse. -/
structure Move where
  /-- The family. -/
  toFun : P × M → M
  /-- The family of inverses. -/
  invFun : P × M → M
  /-- The family is smooth. -/
  contMDiff_toFun : ContMDiff (𝓘(ℝ, P).prod I) I ∞ toFun
  /-- The inverses are smooth. -/
  contMDiff_invFun : ContMDiff (𝓘(ℝ, P).prod I) I ∞ invFun
  /-- The inverses are left inverses. -/
  left_inv : ∀ p x, invFun (p, toFun (p, x)) = x
  /-- The inverses are right inverses. -/
  right_inv : ∀ p x, toFun (p, invFun (p, x)) = x
  /-- The supports lie in one compact set. -/
  exists_support : ∃ K, IsCompact K ∧ ∀ p x, x ∉ K → toFun (p, x) = x

variable {I P M}

namespace Move

/-- A loop is the identity for parameters outside a ball. -/
def IsLoop (f : Move I P M) : Prop := ∃ R : ℝ, ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x

/-- A homotopy of loops, relative to parameters outside a ball. -/
def Homotopic (f g : Move I P M) : Prop :=
  ∃ F : Move I (ℝ × P) M, (∀ p x, F.toFun ((0, p), x) = f.toFun (p, x)) ∧
    (∀ p x, F.toFun ((1, p), x) = g.toFun (p, x)) ∧
    ∃ R : ℝ, ∀ t p x, R ≤ ‖p‖ → F.toFun ((t, p), x) = x

variable (f g : Move I P M)

/-- The members are injective. -/
theorem injective (p : P) : Injective fun x => f.toFun (p, x) :=
  LeftInverse.injective (g := fun x => f.invFun (p, x)) (f.left_inv p)

/-- The inverse family moves only points of the support. -/
theorem invFun_eq_self {K : Set M} (hK : ∀ p x, x ∉ K → f.toFun (p, x) = x) {p : P} {x : M}
    (hx : x ∉ K) : f.invFun (p, x) = x := by
  conv_lhs => rw [← hK p x hx]
  exact f.left_inv p x

/-- The support is carried into itself. -/
theorem toFun_mem {K : Set M} (hK : ∀ p x, x ∉ K → f.toFun (p, x) = x) {p : P} {x : M}
    (hx : x ∈ K) : f.toFun (p, x) ∈ K := by
  by_contra h
  have e : f.toFun (p, x) = x := f.injective p (hK p _ h)
  exact h (e.symm ▸ hx)

variable (I P M) in
/-- The constant identity. -/
def refl : Move I P M where
  toFun q := q.2
  invFun q := q.2
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_snd
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  exists_support := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

/-- The composite, the second family acting first. -/
def mul : Move I P M where
  toFun q := f.toFun (q.1, g.toFun q)
  invFun q := g.invFun (q.1, f.invFun q)
  contMDiff_toFun := f.contMDiff_toFun.comp (contMDiff_fst.prodMk g.contMDiff_toFun)
  contMDiff_invFun := g.contMDiff_invFun.comp (contMDiff_fst.prodMk f.contMDiff_invFun)
  left_inv p x := by simp [f.left_inv, g.left_inv]
  right_inv p x := by simp [f.right_inv, g.right_inv]
  exists_support := by
    obtain ⟨K, hK, hf⟩ := f.exists_support
    obtain ⟨L, hL, hg⟩ := g.exists_support
    refine ⟨K ∪ L, hK.union hL, fun p x hx => ?_⟩
    rw [mem_union, not_or] at hx
    change f.toFun (p, g.toFun (p, x)) = x
    rw [hg p x hx.2, hf p x hx.1]

/-- The family of inverses. -/
def symm : Move I P M where
  toFun := f.invFun
  invFun := f.toFun
  contMDiff_toFun := f.contMDiff_invFun
  contMDiff_invFun := f.contMDiff_toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  exists_support := by
    obtain ⟨K, hK, hf⟩ := f.exists_support
    exact ⟨K, hK, fun p x hx => f.invFun_eq_self hf hx⟩

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Reparametrisation by a smooth map of parameters. -/
def comap (σ : Q → P) (hσ : ContDiff ℝ ∞ σ) : Move I Q M where
  toFun q := f.toFun (σ q.1, q.2)
  invFun q := f.invFun (σ q.1, q.2)
  contMDiff_toFun := f.contMDiff_toFun.comp
    ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun := f.contMDiff_invFun.comp
    ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  left_inv p x := f.left_inv (σ p) x
  right_inv p x := f.right_inv (σ p) x
  exists_support := by
    obtain ⟨K, hK, hf⟩ := f.exists_support
    exact ⟨K, hK, fun p x hx => hf (σ p) x hx⟩

variable {f g}

/-- Homotopy is symmetric. -/
theorem Homotopic.symm (h : Homotopic f g) : Homotopic g f := by
  obtain ⟨F, h0, h1, R, hR⟩ := h
  refine ⟨F.comap (fun q => (1 - q.1, q.2)) ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    fun p x => ?_, fun p x => ?_, R, fun t p x hp => hR _ p x hp⟩
  · simpa [comap] using h1 p x
  · simpa [comap] using h0 p x

/-- The first of two homotopic families is a loop. -/
theorem Homotopic.isLoop_left (h : Homotopic f g) : f.IsLoop := by
  obtain ⟨F, h0, -, R, hR⟩ := h
  exact ⟨R, fun p x hp => (h0 p x).symm.trans (hR 0 p x hp)⟩

/-- The second of two homotopic families is a loop. -/
theorem Homotopic.isLoop_right (h : Homotopic f g) : g.IsLoop := h.symm.isLoop_left

/-- Homotopies can be concatenated. -/
theorem Homotopic.trans {k : Move I P M} (h : Homotopic f g) (h' : Homotopic g k) :
    Homotopic f k := by
  obtain ⟨F, hF0, hF1, R, hR⟩ := h
  obtain ⟨G, hG0, hG1, R', hR'⟩ := h'
  set a : ℝ × P → ℝ × P := fun q => (Real.smoothTransition (2 * q.1), q.2)
  set b : ℝ × P → ℝ × P := fun q => (Real.smoothTransition (2 * q.1 - 1), q.2)
  have ha : ContDiff ℝ ∞ a :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hb : ContDiff ℝ ∞ b := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  refine ⟨((G.comap b hb).mul (g.comap Prod.snd contDiff_snd).symm).mul (F.comap a ha),
    fun p x => ?_, fun p x => ?_, max R R', fun t p x hp => ?_⟩
  · change G.toFun ((Real.smoothTransition (2 * 0 - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * 0), p), x))) = f.toFun (p, x)
    simp [Real.smoothTransition.zero_of_nonpos, hF0, hG0, g.right_inv]
  · change G.toFun ((Real.smoothTransition (2 * 1 - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * 1), p), x))) = k.toFun (p, x)
    norm_num [Real.smoothTransition.one_of_one_le, hF1, hG1, g.left_inv]
  · change G.toFun ((Real.smoothTransition (2 * t - 1), p), g.invFun (p,
      F.toFun ((Real.smoothTransition (2 * t), p), x))) = x
    have hg : g.toFun (p, x) = x := (hF1 p x).symm.trans (hR 1 p x (le_of_max_le_left hp))
    have hg' : g.invFun (p, x) = x := by
      conv_lhs => rw [← hg, g.left_inv]
    rw [hR _ _ _ (le_of_max_le_left hp), hg']
    exact hR' _ _ _ (le_of_max_le_right hp)

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι : N → M}

open Classical in
/-- A move of an open submanifold extends by the identity. -/
theorem exists_implant [T2Space M] (hinj : Injective ι) (hι : IsLocalDiffeomorph J I ∞ ι)
    (f : Move J P N) :
    ∃ g : Move I P M, (∀ p y, g.toFun (p, ι y) = ι (f.toFun (p, y))) ∧
      (∀ p, ∀ x ∉ range ι, g.toFun (p, x) = x) ∧
      ∀ C, (∀ p y, y ∉ C → f.toFun (p, y) = y) → ∀ p, ∀ x ∉ ι '' C, g.toFun (p, x) = x := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨refl I P M, fun p y => (IsEmpty.false y).elim, fun _ _ _ => _root_.rfl,
      fun _ _ _ _ _ => _root_.rfl⟩
  obtain ⟨C, hC, hfC⟩ := f.exists_support
  let K : (P × N → N) → P × M → M := fun k q =>
    if q.2 ∈ range ι then ι (k (q.1, invFunOn ι univ q.2)) else q.2
  have hleft : ∀ y, invFunOn ι univ (ι y) = y := fun y =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ y)
  have hKι : ∀ k p y, K k (p, ι y) = ι (k (p, y)) := fun k p y => by simp [K, hleft]
  have hKC : ∀ (k : P × N → N) (C : Set N), (∀ p y, y ∉ C → k (p, y) = y) →
      ∀ p, ∀ x ∉ ι '' C, K k (p, x) = x := by
    intro k C hk p x hx
    by_cases hr : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hr
      rw [hKι, hk p y fun h => hx (mem_image_of_mem _ h)]
    · exact if_neg hr
  have hsm : ∀ k : P × N → N, ContMDiff (𝓘(ℝ, P).prod J) J ∞ k →
      (∀ p y, y ∉ C → k (p, y) = y) → ContMDiff (𝓘(ℝ, P).prod I) I ∞ (K k) := by
    intro k hk hkC q
    by_cases hq : q.2 ∈ range ι
    · obtain ⟨z, hz⟩ := hq
      have h1 : ContMDiffAt I J ∞ (invFunOn ι univ) q.2 := by
        rw [← hz]
        exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z)
          (hι z)).contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, P).prod I) I ∞
          (fun q : P × M => ι (k (q.1, invFunOn ι univ q.2))) q :=
        ContMDiffAt.comp q (hι.contMDiff _)
          (hk.contMDiffAt.comp q (contMDiffAt_fst.prodMk (h1.comp q contMDiffAt_snd)))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hι.isOpen_range.mem_nhds ⟨z, hz⟩)] with q' hq'
      simp [K, hq']
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hq' : q.2 ∉ ι '' C := fun h => hq (image_subset_range _ _ h)
      filter_upwards [continuous_snd.continuousAt.eventually
        ((hC.image hι.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hq')] with q' hq'
      exact hKC k C hkC q'.1 q'.2 hq'
  have hinv : ∀ k l : P × N → N, (∀ p y, k (p, l (p, y)) = y) → ∀ p x, K k (p, K l (p, x)) = x := by
    intro k l hkl p x
    by_cases hr : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hr
      rw [hKι, hKι, hkl]
    · have h1 : K l (p, x) = x := if_neg hr
      rw [h1]
      exact if_neg hr
  refine ⟨⟨K f.toFun, K f.invFun, hsm _ f.contMDiff_toFun hfC,
      hsm _ f.contMDiff_invFun fun p y hy => f.invFun_eq_self hfC hy,
      hinv _ _ f.left_inv, hinv _ _ f.right_inv,
      ι '' C, hC.image hι.contMDiff.continuous, hKC _ C hfC⟩,
    hKι _, fun p x hx => if_neg hx, hKC _⟩

/-- A move supported in an open submanifold restricts to it. -/
theorem exists_restrict (hinj : Injective ι) (hι : IsLocalDiffeomorph J I ∞ ι)
    (f : Move I P M) {K : Set M} (hK : IsCompact K) (hKι : K ⊆ range ι)
    (hf : ∀ p x, x ∉ K → f.toFun (p, x) = x) :
    ∃ g : Move J P N, (∀ p y, ι (g.toFun (p, y)) = f.toFun (p, ι y)) ∧
      ∀ p, ∀ y ∉ ι ⁻¹' K, g.toFun (p, y) = y := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨refl J P N, fun p y => (IsEmpty.false y).elim, fun _ _ _ => _root_.rfl⟩
  have hleft : ∀ y, invFunOn ι univ (ι y) = y := fun y =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ y)
  have hright : ∀ x ∈ range ι, ι (invFunOn ι univ x) = x := by
    rintro _ ⟨y, rfl⟩
    rw [hleft]
  have hmem : ∀ k : Move I P M, (∀ p x, x ∉ K → k.toFun (p, x) = x) → ∀ p y,
      k.toFun (p, ι y) ∈ range ι := by
    intro k hk p y
    by_cases hy : ι y ∈ K
    · exact hKι (k.toFun_mem hk hy)
    · exact ⟨y, (hk p _ hy).symm⟩
  have hf' : ∀ p x, x ∉ K → f.symm.toFun (p, x) = x := fun p x hx => f.invFun_eq_self hf hx
  have hsm : ∀ k : Move I P M, (∀ p x, x ∉ K → k.toFun (p, x) = x) →
      ContMDiff (𝓘(ℝ, P).prod J) J ∞
        (fun q : P × N => invFunOn ι univ (k.toFun (q.1, ι q.2))) := by
    intro k hk q
    obtain ⟨z, hz⟩ := hmem k hk q.1 q.2
    have h1 : ContMDiffAt I J ∞ (invFunOn ι univ) (k.toFun (q.1, ι q.2)) := by
      rw [← hz]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z)
        (hι z)).contMDiffAt
    exact h1.comp q ((k.contMDiff_toFun.comp
      (contMDiff_fst.prodMk (hι.contMDiff.comp contMDiff_snd))).contMDiffAt)
  have hemb : IsEmbedding ι := (hι.isLocalHomeomorph.isOpenEmbedding_of_injective hinj).isEmbedding
  refine ⟨⟨fun q => invFunOn ι univ (f.toFun (q.1, ι q.2)),
      fun q => invFunOn ι univ (f.invFun (q.1, ι q.2)), hsm f hf, hsm f.symm hf',
      fun p y => ?_, fun p y => ?_, ι ⁻¹' K, hemb.isCompact_iff.2 ?_, ?_⟩, ?_, ?_⟩
  · change invFunOn ι univ (f.invFun (p, ι (invFunOn ι univ (f.toFun (p, ι y))))) = y
    rw [hright _ (hmem f hf p y), f.left_inv, hleft]
  · change invFunOn ι univ (f.toFun (p, ι (invFunOn ι univ (f.invFun (p, ι y))))) = y
    have h : f.invFun (p, ι y) ∈ range ι := hmem f.symm hf' p y
    rw [hright _ h, f.right_inv, hleft]
  · rwa [image_preimage_eq_of_subset hKι]
  · intro p y hy
    change invFunOn ι univ (f.toFun (p, ι y)) = y
    rw [hf p _ hy, hleft]
  · exact fun p y => hright _ (hmem f hf p y)
  · intro p y hy
    change invFunOn ι univ (f.toFun (p, ι y)) = y
    rw [hf p _ hy, hleft]

end Transport

variable (I M) in
/-- Every loop of families over a finite-dimensional space of positive dimension contracts: all
higher homotopy groups of the group of compactly supported diffeomorphisms, and the fundamental
group, vanish. -/
def LoopsContract : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Nontrivial P]
    (f : Move I P M), f.IsLoop → f.Homotopic (refl I P M)

/-- The property that loops contract is invariant under diffeomorphisms. -/
theorem LoopsContract.of_diffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [T2Space M]
    (h : LoopsContract I M) (e : N ≃ₘ⟮J, I⟯ M) : LoopsContract J N := by
  intro P _ _ _ _ f hf
  obtain ⟨g, hg', -, -⟩ := exists_implant (I := I) e.injective e.isLocalDiffeomorph f
  have hg : ∀ p y, g.toFun (p, e y) = e (f.toFun (p, y)) := hg'
  obtain ⟨R, hR⟩ := hf
  have hgR : g.IsLoop := ⟨R, fun p x hp => by
    rw [← e.apply_symm_apply x, hg, hR p _ hp]⟩
  obtain ⟨F, h0, h1, R', hR'⟩ := h P g hgR
  obtain ⟨K, hK, hFK⟩ := F.exists_support
  obtain ⟨G, hG', -⟩ := exists_restrict e.injective e.isLocalDiffeomorph F hK
    (fun x _ => e.surjective x) hFK
  have hG : ∀ q y, e (G.toFun (q, y)) = F.toFun (q, e y) := hG'
  refine ⟨G, fun p y => e.injective (?_ : e _ = e _), fun p y => e.injective (?_ : e _ = e _), R',
    fun t p y hp => e.injective (?_ : e _ = e _)⟩
  · rw [hG, h0, hg]
  · rw [hG, h1]
    rfl
  · rw [hG, hR' t p _ hp]

end Move

end StableMappingClass.EarleEells
