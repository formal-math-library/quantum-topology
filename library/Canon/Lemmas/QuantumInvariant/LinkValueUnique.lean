/-
A coloured framed link has at most one value of the quantum invariant, and the framing law.
-/
import Canon.Lemmas.QuantumInvariant.ColourTrace
import Canon.Lemmas.QuantumInvariant.DeframedBraiding
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.BraidingUnit
import Canon.Lemmas.QuantumInvariant.BraidingYangBaxter
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# A coloured framed link has one value of the quantum invariant

The quantum invariant `QuantumInvariant.IsLinkValue` of a coloured framed link is a relation: a
value is the state sum of some braid word whose closure is the link, of some sum of highest
weight modules that contains the colours and of some reduced word of the longest element.  All
these values agree (`QuantumInvariant.IsLinkValue.unique`): this is the invariance theorem of
Reshetikhin and Turaev, for the presentations of a framed link as a closed braid.

The state sum does not depend on the sum of modules nor on the reduced word
(`QuantumInvariant.braidValue_eq_of_isHighestWeightSum`), and it is the trace of the operator
of the braid word, followed by `K_{-2ρ}` on every factor, over the states whose colour in every
slot is the weight of the component through the slot
(`QuantumInvariant.braidValue_eq_trace_colourProj`).  Two braid words with the same closure
have braids that, with the numbers of the components on their slots, are related by labelled
Markov moves: this is Markov's theorem with numbered components.  The braiding divided by the
twist scalar `v ^ (μ, μ + 2ρ)` on the pairs of basis vectors of one colour `μ` has partial
traces the identity (`QuantumInvariant.partialTrace_braiding_of_isHighestWeightSum`), so its
trace over the states of given colours is not changed by the labelled Markov moves
(`QuantumInvariant.trace_colourProj_eq_of_lMarkovEquiv`).  The trace for the braiding itself
is this trace times the product, over the colours `μ`, of the twist scalar to the power of the
sum of the entries of the linking matrix at the components of colour `μ`; these entries are the
framings and the linking numbers of the link
(`QuantumInvariant.weightedExponent_eq_sum_linkingMatrix_of_isFramedClosure`).

So two framed links with isotopic underlying links have values that differ by the product over
the components of the twist scalar of the colour to the power of the difference of the framings
(`QuantumInvariant.IsLinkValue.eq_mul_of_isotopic`).  Every framing of a closed braid is the
blackboard framing of some braid word (`Braid.IsFramedClosure.exists_framing`), hence the
framing law: a change of the framing of a component by `1` multiplies the invariant by the
twist scalar `v ^ (μ, μ + 2ρ)` of its colour `μ` (`QuantumInvariant.IsLinkValue.of_framing`,
`QuantumInvariant.IsLinkValue.update_framing`).

## Main results

* `QuantumInvariant.partialTrace_braiding_of_isHighestWeightSum`: the kinks of a sum of highest
  weight modules.
* `QuantumInvariant.braidValue_eq_trace_colourProj`: the state sum as a trace over the states
  of given colours.
* `QuantumInvariant.IsLinkValue.eq_mul_of_isotopic`: the values of a link with two framings.
* `QuantumInvariant.IsLinkValue.unique`: a coloured framed link has at most one value.
* `QuantumInvariant.IsLinkValue.of_framing`, `QuantumInvariant.IsLinkValue.update_framing`: the
  framing law.
-/

open scoped Manifold Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue

section Block

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*}
  [DecidableEq W]

/-- The partial trace over the second factor of a matrix that exchanges the colours, twisted by
a matrix `G` that preserves them, is a scalar on the block of a colour if it is that scalar
for the restrictions of the two matrices to the block: the terms outside the block vanish. -/
theorem partialTrace_eq_of_block {col : ι → W} {μ : W} {G : Matrix ι ι K}
    (hG : ∀ a b, G a b ≠ 0 → col a = col b) {X : Matrix (ι × ι) (ι × ι) K}
    (hX : ∀ p q, X p q ≠ 0 → col p.1 = col q.2 ∧ col p.2 = col q.1) {t : K}
    (h : ∀ a b : {a : ι // col a = μ},
      ∑ u : {a : ι // col a = μ}, ∑ v : {a : ι // col a = μ},
        G v.1 u.1 * X (a.1, u.1) (b.1, v.1) =
      t * (1 : Matrix {a : ι // col a = μ} {a : ι // col a = μ} K) a b)
    (x y : ι) (hx : col x = μ) :
    ∑ u, ∑ v, G v u * X (x, u) (y, v) = t * (1 : Matrix ι ι K) x y := by
  by_cases hy : col y = μ
  · have h1 := h ⟨x, hx⟩ ⟨y, hy⟩
    have h2 : (1 : Matrix {a : ι // col a = μ} {a : ι // col a = μ} K) ⟨x, hx⟩ ⟨y, hy⟩ =
        (1 : Matrix ι ι K) x y := by
      rw [Matrix.one_apply, Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    rw [h2] at h1
    rw [← h1, ← Finset.sum_filter_of_ne (p := fun u => col u = μ),
      Finset.sum_subtype (p := fun u => col u = μ) _ (by simp)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter_of_ne (p := fun v => col v = μ),
        Finset.sum_subtype (p := fun v => col v = μ) _ (by simp)]
      intro v _ hv
      exact (hX _ _ (right_ne_zero_of_mul hv)).1.symm.trans hx
    · intro u _ hu
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      exact (hX _ _ (right_ne_zero_of_mul hv)).2.trans hy
  · have hxy : x ≠ y := fun h' => hy (h' ▸ hx)
    rw [Matrix.one_apply_ne hxy, mul_zero]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_contra hv
    have h1 := hG _ _ (left_ne_zero_of_mul hv)
    obtain ⟨h2, h3⟩ := hX _ _ (right_ne_zero_of_mul hv)
    exact hy (h3.symm.trans (h1.symm.trans (h2.symm.trans hx)))

variable {n : ℕ}

/-- The trace over the states of given colours of an operator followed by a diagonal matrix
whose entry at a state is a function of the colours of the state. -/
theorem trace_colourProj_mul_mul_diagonal (col : ι → W) (κ : Fin n → W)
    (M : Matrix (Fin n → ι) (Fin n → ι) K) (ψ : (Fin n → W) → K) :
    (colourProj col κ * (M * Matrix.diagonal fun g : Fin n → ι => ψ (col ∘ g))).trace =
      ψ κ * (colourProj col κ * M).trace := by
  unfold Matrix.trace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, colourProj, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases h : col ∘ f = κ
  · rw [if_pos h, h]
    ring
  · rw [if_neg h, zero_mul, zero_mul, mul_zero]

end Block

section Sum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- **The kinks of a sum of highest weight modules.** On a sum of highest weight modules the
partial traces of the braiding and of its inverse, twisted by `K_{-2ρ}`, are the scalars
`v ^ (μ, μ + 2ρ)` and `v ^ (-(μ, μ + 2ρ))` on the block of colour `μ`. -/
theorem partialTrace_braiding_of_isHighestWeightSum
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {col : ι → I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (w₀ : List I) (hw₀ : C.IsLongestWord w₀)
    (x y : ι) :
    (∑ u, ∑ v, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) v u *
        braiding C s ρ ρ w₀ (x, u) (y, v) =
      ((s ^ IsKnotValue.scaledCasimir C (col x) : Kˣ) : K) * (1 : Matrix ι ι K) x y) ∧
    ∑ u, ∑ v, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) v u *
        (braiding C s ρ ρ w₀)⁻¹ (x, u) (y, v) =
      ((s ^ (-IsKnotValue.scaledCasimir C (col x)) : Kˣ) : K) * (1 : Matrix ι ι K) x y := by
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  have hG : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b := fun a b h => by_contra fun hab => h (hρ.1 _ a b hab)
  obtain ⟨ρ', hρρ', hρ', -⟩ := exists_blockRep C s ρ hq col hρ (col x)
  have he : Function.Injective (Subtype.val : {a : ι // col a = col x} → ι) :=
    Subtype.val_injective
  have hrange : ∀ a, a ∈ Set.range (Subtype.val : {a : ι // col a = col x} → ι) ↔
      col a = col x := fun a => ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hsub : ∀ u, ρ' u = (ρ u).submatrix Subtype.val Subtype.val := fun u => by
    ext a b
    exact hρρ' u a b
  have hc' := braiding_restrict C s ρ ρ' hq he hrange hρ hsub w₀ hw₀
  have hinv : (braiding C s ρ' ρ' w₀)⁻¹ =
      (braiding C s ρ ρ w₀)⁻¹.submatrix (Prod.map Subtype.val Subtype.val)
        (Prod.map Subtype.val Subtype.val) := by
    rw [hc']
    exact inv_submatrix_of_exchange he hrange hexch hdet
  have hbr' := isBraiding_braiding C s hq ρ' _ hρ' w₀ hw₀
  have hdet' := isUnit_det_braiding C s ρ' hq _ hρ' w₀ hw₀
  constructor
  · refine partialTrace_eq_of_block hG hexch (fun a b => ?_) x y rfl
    have h1 := partialTrace_braiding C s ρ' hq (col x) hρ' w₀ hw₀ a b
    rw [hc'] at h1
    simpa only [hρρ', Matrix.submatrix_apply, Prod.map_apply] using h1
  · refine partialTrace_eq_of_block hG (col_eq_of_inv_ne_zero col hexch) (fun a b => ?_) x y rfl
    have h1 := hbr'.partialTrace_inv C s ρ' hq hw₀.isFiniteType (col x) hρ' hdet' a b
    rw [hinv] at h1
    simpa only [hρρ', Matrix.submatrix_apply, Prod.map_apply] using h1

end Sum

section Unique

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}

/-- **The coloured writhe of a framed closure.** When a framed link is the closure of a braid
word with its blackboard framing, and the strands of the word carry the colours of the
components, the signed number of the crossings between two strands of the colour `μ` is the sum
of the entries of the linking matrix of the framed link at the pairs of components of the
colour `μ`. -/
theorem weightedExponent_eq_sum_linkingMatrix_of_isFramedClosure {W : Type*} [DecidableEq W]
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hfc : Braid.IsFramedClosure w L e)
    (wt : Fin m → W) (μ : W) :
    Braid.weightedExponent (fun x y => if x = μ ∧ y = μ then 1 else 0) w (wt ∘ fun j =>
        (Equiv.ofBijective e hfc.bijective).symm (ReshetikhinTuraev.Component.mk w j)) =
      ∑ c, ∑ d, if wt c = μ ∧ wt d = μ then L.toLink.linkingMatrix L.framing c d else 0 := by
  refine (ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix μ w
    (wt ∘ (Equiv.ofBijective e hfc.bijective).symm)).trans ?_
  rw [← (Equiv.ofBijective e hfc.bijective).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← (Equiv.ofBijective e hfc.bijective).sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Function.comp_apply, Equiv.ofBijective_apply, Equiv.ofBijective_symm_apply_apply]
  rw [← hfc.linkingMatrix_apply c d]

/-- **The values of a link with two framings.** Let two framed links have isotopic underlying
links, and let their components carry the same colours.  Then a value of the quantum invariant
of the second is a value of the first times the product over the components of the twist
scalar `v ^ (μ, μ + 2ρ)` of the colour `μ` of the component to the power of the difference of
the framings: the value does not depend on the braid word whose closure is the link, on the sum
of highest weight modules, or on the reduced word of the longest element, and a change of the
framing of a component by `1` multiplies it by the twist scalar of its colour. -/
theorem IsLinkValue.eq_mul_of_isotopic {m : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {z z' : K} (hz : IsLinkValue C s L wt z)
    (hz' : IsLinkValue C s L' wt z') (hLL' : L.toLink.IsotopicB L'.toLink) :
    z' = ((∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ (L'.framing c - L.framing c) : Kˣ) :
      K) * z := by
  classical
  obtain ⟨hs, n, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := hz
  obtain ⟨-, n', w', e', hfc', N', ρ₁, col₁, hρ₁, hcol₁, w₁, hw₁, rfl⟩ := hz'
  obtain ⟨f, L₀, hcb, hL₀, he, -⟩ := id hfc
  obtain ⟨f', L₀', hcb', hL₀', he', -⟩ := id hfc'
  have hq := pow_index_pow_ne_one C s hw₀.isFiniteType hs
  -- the second value, in the module and along the reduced word of the first
  rw [braidValue_eq_of_isHighestWeightSum C s ρ₁ ρ hq hρ₁ hρ hw₁ hw₀ w' _ fun k μ h => by
    split_ifs at h with h1
    · obtain ⟨c, -, rfl⟩ := h1
      exact ⟨hcol₁ c, hcol c⟩
    · exact absurd rfl h]
  -- the state sums are traces over the states with the colours of the components
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit C s ρ hq hρ w₀ hw₀
  have hbr := isBraiding_braiding C s hq ρ col hρ w₀ hw₀
  have hG : ∀ a b, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a b ≠ 0 →
      col a = col b := fun a b h => by_contra fun hab => h (hρ.1 _ a b hab)
  have htr : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool))
      (e : Fin m → ReshetikhinTuraev.Component w) (hb : Function.Bijective e),
      braidValue C s ρ col (braiding C s ρ ρ w₀) w
          (fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0) =
        (colourProj col (wt ∘ fun j =>
            (Equiv.ofBijective e hb).symm (ReshetikhinTuraev.Component.mk w j)) *
          (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
            wordOp (braiding C s ρ ρ w₀) w)).trace := by
    intro n w e hb
    have hω : (fun (k : ReshetikhinTuraev.Component w) (μ : I → ℤ) =>
        if ∃ c, e c = k ∧ wt c = μ then (1 : K) else 0) =
        fun k μ => if wt ((Equiv.ofBijective e hb).symm k) = μ then 1 else 0 := by
      funext k μ
      by_cases h : wt ((Equiv.ofBijective e hb).symm k) = μ
      · rw [if_pos h, if_pos ⟨_, (Equiv.ofBijective e hb).apply_symm_apply k, h⟩]
      · rw [if_neg h, if_neg]
        rintro ⟨c, rfl, hc⟩
        exact h (((Equiv.ofBijective e hb).symm_apply_apply c).symm ▸ hc)
    rw [hω]
    exact braidValue_eq_trace_colourProj C s ρ hG hexch w
      fun k => wt ((Equiv.ofBijective e hb).symm k)
  rw [htr w e hfc.bijective, htr w' e' hfc'.bijective]
  -- the braids of the two words, with the colours of their slots, are Markov equivalent
  have hiso : L₀.IsotopicB L₀' :=
    Knot.Link.isotopic_of_isotopic_toSphere ((hL₀.symm.trans hLL').trans hL₀')
  have hM : Braid.LMarkovEquiv
      (⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w), wt ∘ fun j =>
          (Equiv.ofBijective e hfc.bijective).symm (ReshetikhinTuraev.Component.mk w j)⟩ :
        (n : ℕ) × Braid.BraidGroup n × (Fin n → I → ℤ))
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w'), wt ∘ fun j =>
        (Equiv.ofBijective e' hfc'.bijective).symm (ReshetikhinTuraev.Component.mk w' j)⟩ :=
    (Braid.lMarkovEquiv_of_isotopic_closedBraids hcb hcb' hiso
    (lab := fun j => (Equiv.ofBijective e hfc.bijective).symm
      (ReshetikhinTuraev.Component.mk w j))
    (lab' := fun j => (Equiv.ofBijective e' hfc'.bijective).symm
      (ReshetikhinTuraev.Component.mk w' j))
    (fun k => by rw [ReshetikhinTuraev.Component.mk_strandPerm])
    (fun c => by
      rw [← he c]
      exact (Equiv.ofBijective e hfc.bijective).symm_apply_apply c)
    (fun k => by rw [ReshetikhinTuraev.Component.mk_strandPerm])
    (fun c => by
      rw [← he' c]
      exact (Equiv.ofBijective e' hfc'.bijective).symm_apply_apply c)).map wt
  -- the Markov trace of the deframed braiding
  set a : (I → ℤ) → Kˣ := fun μ => s ^ IsKnotValue.scaledCasimir C μ with ha
  have hpt := partialTrace_braiding_of_isHighestWeightSum C s ρ hq hρ w₀ hw₀
  have key := trace_colourProj_eq_of_lMarkovEquiv col (deframe col a (braiding C s ρ ρ w₀))
    (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
    (isUnit_det_deframe col a hdet)
    (deframe_yangBaxter col a hdet hexch (hbr.yangBaxter C s ρ hq col hρ))
    (deframe_exchange col a hexch) hG
    (deframe_mul_kronecker_comm col a hG (hbr.2.2.1 (-C.twoRho)))
    (partialTrace_deframe col a hexch hG fun x y => (hpt x y).1)
    (partialTrace_inv_deframe col a hdet hexch hG fun x y => by
      rw [(hpt x y).2, zpow_neg])
    w w' _ _ hM
  rw [wordOp_deframe col a hdet hexch, wordOp_deframe col a hdet hexch,
    ← Matrix.mul_assoc (powOp _), ← Matrix.mul_assoc (powOp _),
    trace_colourProj_mul_mul_diagonal col _ _ fun P => (deframeFactor a w P : K),
    trace_colourProj_mul_mul_diagonal col _ _ fun P => (deframeFactor a w' P : K)] at key
  -- the two scalars are given by the linking matrices of the framed links, which differ by
  -- the framings
  have hLk : ∀ c d, L'.toLink.linkingMatrix L'.framing c d =
      L.toLink.linkingMatrix L.framing c d +
        if c = d then L'.framing c - L.framing c else 0 := by
    intro c d
    by_cases hcd : c = d
    · subst hcd
      rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self, if_pos rfl]
      ring
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hcd, Knot.Link.linkingMatrix_apply_of_ne _ _ hcd,
        if_neg hcd, add_zero, Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL₀ c d,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere (hLL'.symm.trans hL₀) c d]
  have hpz : ∀ (x : Kˣ) (t : Finset (Fin m)) (g : Fin m → ℤ),
      ∏ c ∈ t, x ^ g c = x ^ ∑ c ∈ t, g c := by
    intro x t g
    induction t using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
    | cons c t hc ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]
  have hfac : deframeFactor a w (wt ∘ fun j => (Equiv.ofBijective e hfc.bijective).symm
        (ReshetikhinTuraev.Component.mk w j)) =
      (∏ c, a (wt c) ^ (L'.framing c - L.framing c)) *
        deframeFactor a w' (wt ∘ fun j => (Equiv.ofBijective e' hfc'.bijective).symm
          (ReshetikhinTuraev.Component.mk w' j)) := by
    rw [deframeFactor_eq_prod a w (wt ∘ fun j => (Equiv.ofBijective e hfc.bijective).symm
          (ReshetikhinTuraev.Component.mk w j)) (Finset.univ.image wt) fun j =>
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
      deframeFactor_eq_prod a w' (wt ∘ fun j => (Equiv.ofBijective e' hfc'.bijective).symm
          (ReshetikhinTuraev.Component.mk w' j)) (Finset.univ.image wt) fun j =>
        Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ← Finset.prod_fiberwise_of_maps_to (g := wt) (t := Finset.univ.image wt)
        (fun c _ => Finset.mem_image_of_mem wt (Finset.mem_univ c))
        (fun c => a (wt c) ^ (L'.framing c - L.framing c)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    have h1 : ∏ c ∈ Finset.univ.filter (fun c => wt c = μ),
        a (wt c) ^ (L'.framing c - L.framing c) =
        a μ ^ ∑ c ∈ Finset.univ.filter (fun c => wt c = μ), (L'.framing c - L.framing c) := by
      rw [← hpz]
      exact Finset.prod_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
    rw [h1, ← zpow_add]
    congr 1
    have hsum : (∑ c, ∑ d, if wt c = μ ∧ wt d = μ then
          L'.toLink.linkingMatrix L'.framing c d else 0) =
        (∑ c, ∑ d, if wt c = μ ∧ wt d = μ then L.toLink.linkingMatrix L.framing c d else 0) +
          ∑ c, if wt c = μ then L'.framing c - L.framing c else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h2 : ∀ d, (if wt c = μ ∧ wt d = μ then
            L'.toLink.linkingMatrix L'.framing c d else 0) =
          (if wt c = μ ∧ wt d = μ then L.toLink.linkingMatrix L.framing c d else 0) +
            if d = c then (if wt c = μ then L'.framing c - L.framing c else 0) else 0 := by
        intro d
        rw [hLk c d]
        by_cases h3 : wt c = μ ∧ wt d = μ
        · rw [if_pos h3, if_pos h3]
          by_cases h4 : c = d
          · subst h4
            rw [if_pos rfl, if_pos rfl, if_pos h3.1]
          · rw [if_neg h4, if_neg (Ne.symm h4)]
        · rw [if_neg h3, if_neg h3, zero_add]
          by_cases h4 : d = c
          · subst h4
            rw [if_pos rfl, if_neg fun h => h3 ⟨h, h⟩]
          · rw [if_neg h4]
      rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ c)]
    rw [weightedExponent_eq_sum_linkingMatrix_of_isFramedClosure hfc wt μ,
      weightedExponent_eq_sum_linkingMatrix_of_isFramedClosure hfc' wt μ, Finset.sum_filter, hsum]
    ring
  rw [hfac, Units.val_mul] at key
  refine (mul_left_cancel₀ (Units.ne_zero (deframeFactor a w' (wt ∘ fun j =>
    (Equiv.ofBijective e' hfc'.bijective).symm (ReshetikhinTuraev.Component.mk w' j)))) ?_).symm
  rw [← key]
  ring

/-- **A coloured framed link has at most one value of the quantum invariant.**  Two values of
the quantum invariant of a framed link with given colours agree: the value does not depend on
the braid word whose closure is the link, on the sum of highest weight modules, or on the
reduced word of the longest element. -/
theorem IsLinkValue.unique {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {z z' : K} (hz : IsLinkValue C s L wt z)
    (hz' : IsLinkValue C s L wt z') : z = z' := by
  rw [hz.eq_mul_of_isotopic hz' (Knot.Link.IsotopicB.refl _)]
  simp

/-- **The quantum invariant and the framing.** If `x` is a value of the quantum invariant of
a framed link, then the same link with any other integer framings `fr` has the value `x` times
the product over the components of the twist scalar `v ^ (μ, μ + 2ρ)` of the colour `μ` of the
component to the power of the change of its framing. -/
theorem IsLinkValue.of_framing {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (h : IsLinkValue C s L wt x) (fr : Fin m → ℤ) :
    IsLinkValue C s ⟨L.toLink, fr⟩ wt
      (((∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ (fr c - L.framing c) : Kˣ) : K) *
        x) := by
  obtain ⟨hs, n, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩ := id h
  obtain ⟨n', w', e', hfc'⟩ := hfc.exists_framing fr
  have h' : IsLinkValue C s ⟨L.toLink, fr⟩ wt
      (braidValue C s ρ col (braiding C s ρ ρ w₀) w' fun k μ =>
        if ∃ c, e' c = k ∧ wt c = μ then 1 else 0) :=
    ⟨hs, n', w', e', hfc', N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩
  have h2 : (braidValue C s ρ col (braiding C s ρ ρ w₀) w' fun k μ =>
      if ∃ c, e' c = k ∧ wt c = μ then 1 else 0) =
      ((∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ (fr c - L.framing c) : Kˣ) : K) * x :=
    h.eq_mul_of_isotopic h' (Knot.Link.IsotopicB.refl _)
  rw [← h2]
  exact h'

/-- **A change of the framing of one component.** If `x` is a value of the quantum invariant
of a framed link, then the link with the framing of the component `c` changed by `k` has the
value `x` times the `k`-th power of the twist scalar `v ^ (μ, μ + 2ρ)` of the colour `μ` of
the component `c`. -/
theorem IsLinkValue.update_framing {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (h : IsLinkValue C s L wt x) (c : Fin m) (k : ℤ) :
    IsLinkValue C s ⟨L.toLink, Function.update L.framing c (L.framing c + k)⟩ wt
      ((((s ^ IsKnotValue.scaledCasimir C (wt c)) ^ k : Kˣ) : K) * x) := by
  have h1 := h.of_framing (Function.update L.framing c (L.framing c + k))
  have h2 : ∏ d, (s ^ IsKnotValue.scaledCasimir C (wt d)) ^
      (Function.update L.framing c (L.framing c + k) d - L.framing d) =
      (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ k := by
    rw [Finset.prod_eq_single c (fun d _ hd => by
      rw [Function.update_of_ne hd, sub_self, zpow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Function.update_self, add_sub_cancel_left]
  rwa [h2] at h1

end Unique

end QuantumInvariant
