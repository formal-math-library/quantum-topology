/-
Deformations of a compact manifold with boundary near its boundary.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Homotopy
import Canon.Lemmas.TopManifold.Basic

/-!
# Deformations near the boundary

A collar gives, off any compact subset of the interior, a neighbourhood of the boundary, a
deformation of the manifold into its interior and a deformation of the neighbourhood into the
boundary.

## Main results

* `Manifold3.GromovThurston.exists_extend_collar`: a map of heights fixing the top extends.
* `Manifold3.GromovThurston.exists_end_deformations`: the neighbourhood and the two deformations.
-/

noncomputable section

open AlgebraicTopology Set Topology TopManifold
open scoped unitInterval

universe u

namespace Manifold3.GromovThurston

variable {M : Type u} [TopologicalSpace M] {Y : Set M}

/-- The extension by the identity of a motion of the heights of a closed collar which fixes the
top is continuous. -/
theorem exists_extend_collar {k : C(Y × I, M)} (hk : IsClosedEmbedding k)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (φ : C(I × I, I)) (hφ : ∀ s, φ (1, s) = 1) :
    ∃ G : C(M × I, M), (∀ q t s, G (k (q, t), s) = k (q, φ (t, s))) ∧
      ∀ x ∉ range k, ∀ s, G (x, s) = x := by
  classical
  let e : Y × I ≃ₜ range k := hk.toIsEmbedding.toHomeomorph
  let G : M × I → M := fun z =>
    if h : z.1 ∈ range k then k ((e.symm ⟨z.1, h⟩).1, φ ((e.symm ⟨z.1, h⟩).2, z.2)) else z.1
  have he : ∀ q, (e q : M) = k q := fun q => rfl
  have hGk : ∀ q t s, G (k (q, t), s) = k (q, φ (t, s)) := fun q t s => by
    have hinv : e.symm ⟨k (q, t), mem_range_self _⟩ = (q, t) :=
      e.symm_apply_eq.2 (Subtype.ext (he _).symm)
    simp only [G, dif_pos (mem_range_self (f := k) (q, t))]
    rw [hinv]
  have hid : ∀ z : M × I, z.1 ∉ k '' {p | (p.2 : ℝ) < 1} → G z = z.1 := by
    rintro ⟨x, s⟩ hx
    by_cases h : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := h
      have ht : t = 1 := le_antisymm t.2.2 (not_lt.1 fun ht => hx ⟨(q, t), ht, rfl⟩)
      rw [hGk, ht, hφ]
    · exact dif_neg h
  have h₁ : ContinuousOn G (range k ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : ↥(range k ×ˢ (univ : Set I)) → range k := fun z => ⟨z.1.1, z.2.1⟩
    have ha : Continuous a := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    refine (k.continuous.comp ((continuous_fst.comp (e.symm.continuous.comp ha)).prodMk
      (φ.continuous.comp ((continuous_snd.comp (e.symm.continuous.comp ha)).prodMk
        (continuous_snd.comp continuous_subtype_val))))).congr fun z => ?_
    show _ = G z.1
    simp only [G, dif_pos (show z.1.1 ∈ range k from z.2.1)]
    rfl
  have h₂ : ContinuousOn G ((k '' {p | (p.2 : ℝ) < 1})ᶜ ×ˢ univ) :=
    continuous_fst.continuousOn.congr fun z hz => hid z hz.1
  have hcov : range k ×ˢ (univ : Set I) ∪ (k '' {p | (p.2 : ℝ) < 1})ᶜ ×ˢ univ = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases h : z.1 ∈ range k
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr ⟨fun h' => h (image_subset_range _ _ h'), mem_univ _⟩
  have hG : Continuous G := by
    rw [← continuousOn_univ, ← hcov]
    exact h₁.union_of_isClosed h₂ (hk.isClosed_range.prod isClosed_univ)
      (hop.isClosed_compl.prod isClosed_univ)
  exact ⟨⟨G, hG⟩, hGk, fun x hx s => hid (x, s) fun h => hx (image_subset_range _ _ h)⟩

/-- The deformations near the boundary of a compact manifold off a compact subset of the
interior. -/
structure EndDeformations (n : ℕ) (K : Set M) where
  /-- The neighbourhood of the boundary. -/
  V : Set M
  isOpen : IsOpen V
  boundary_subset : manifoldBoundary (n + 1) M ⊆ V
  disjoint : Disjoint V K
  /-- The map into the interior. -/
  push : C(M, M)
  push_notMem : ∀ x, push x ∉ manifoldBoundary (n + 1) M
  push_mapsTo : MapsTo push (manifoldBoundary (n + 1) M) V
  /-- The deformation of the identity into `push`. -/
  pushHomotopy : C(M × I, M)
  pushHomotopy_zero : ∀ x, pushHomotopy (x, 0) = x
  pushHomotopy_one : ∀ x, pushHomotopy (x, 1) = push x
  pushHomotopy_mem : ∀ x ∈ manifoldBoundary (n + 1) M, ∀ t, pushHomotopy (x, t) ∈ V
  /-- The map of the neighbourhood into the boundary. -/
  collapse : C(M, M)
  collapse_mapsTo : MapsTo collapse V (manifoldBoundary (n + 1) M)
  /-- The deformation of the identity into `collapse`. -/
  collapseHomotopy : C(M × I, M)
  collapseHomotopy_zero : ∀ x, collapseHomotopy (x, 0) = x
  collapseHomotopy_one : ∀ x, collapseHomotopy (x, 1) = collapse x
  collapseHomotopy_mem : ∀ x ∈ V, ∀ t, collapseHomotopy (x, t) ∈ V
  collapseHomotopy_boundary : ∀ x ∈ manifoldBoundary (n + 1) M, ∀ t,
    collapseHomotopy (x, t) ∈ manifoldBoundary (n + 1) M

/-- The motion of heights that pushes the bottom up to `a`. -/
def liftHeight (a : I) : C(I × I, I) where
  toFun p := max p.1 (p.2 * a)
  continuous_toFun := by fun_prop

/-- The motion of heights that moves the part below `a` down to the bottom. -/
def lowerHeight (a : I) (ha : (a : ℝ) < 1) : C(I × I, I) where
  toFun p := ⟨(1 - (p.2 : ℝ)) * p.1 + p.2 * max 0 (((p.1 : ℝ) - a) / (1 - a)), by
    have h1 : ((p.1 : ℝ) - a) / (1 - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [p.1.2.2])
    refine ⟨add_nonneg (mul_nonneg (by linarith [p.2.2.2]) p.1.2.1)
      (mul_nonneg p.2.2.1 (le_max_left _ _)), ?_⟩
    nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2, max_le (zero_le_one' ℝ) h1]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The lifting motion starts at the identity. -/
theorem liftHeight_zero (a t : I) : liftHeight a (t, 0) = t :=
  show max t (0 * a) = t by rw [zero_mul]; exact max_eq_left t.2.1

/-- The lifting motion fixes the top. -/
theorem liftHeight_top (a s : I) : liftHeight a (1, s) = 1 :=
  max_eq_left (s * a).2.2

/-- The lifting motion ends above `a`. -/
theorem le_liftHeight_one (a t : I) : a ≤ liftHeight a (t, 1) :=
  show a ≤ max t (1 * a) by rw [one_mul]; exact le_max_right _ _

/-- The lifting motion keeps the bottom at most at `a`. -/
theorem liftHeight_bottom_le (a s : I) : (liftHeight a (0, s) : ℝ) ≤ a := by
  show ((max 0 (s * a) : I) : ℝ) ≤ a
  rw [max_eq_right (show (0 : I) ≤ s * a from (s * a).2.1)]
  show (s : ℝ) * a ≤ a
  nlinarith [s.2.2, a.2.1]

variable (a : I) (ha : (a : ℝ) < 1)

/-- The lowering motion starts at the identity. -/
theorem lowerHeight_zero (t : I) : lowerHeight a ha (t, 0) = t := by
  refine Subtype.ext ?_
  show (1 - (0 : ℝ)) * t + 0 * max 0 (((t : ℝ) - a) / (1 - a)) = t
  ring

/-- The lowering motion fixes the top. -/
theorem lowerHeight_top (s : I) : lowerHeight a ha (1, s) = 1 := by
  refine Subtype.ext ?_
  show (1 - (s : ℝ)) * 1 + s * max 0 ((1 - (a : ℝ)) / (1 - a)) = 1
  rw [div_self (by linarith : (1 : ℝ) - a ≠ 0), max_eq_right zero_le_one]
  ring

/-- Below `a` the lowering motion is the multiplication by `1 - s`. -/
theorem coe_lowerHeight_of_le {t : I} (ht : (t : ℝ) ≤ a) (s : I) :
    (lowerHeight a ha (t, s) : ℝ) = (1 - (s : ℝ)) * t := by
  show (1 - (s : ℝ)) * t + s * max 0 (((t : ℝ) - a) / (1 - a)) = _
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-- The points of a compact subset off the bottom of a closed collar have heights bounded
below. -/
theorem exists_height_le [T2Space M] {k : C(Y × I, M)} (hk : IsClosedEmbedding k)
    (hk0 : ∀ q, k (q, 0) = q) {K : Set M} (hK : IsCompact K) (hKY : Disjoint K Y) :
    ∃ a : I, 0 < (a : ℝ) ∧ (a : ℝ) < 1 ∧ ∀ p, k p ∈ K → (a : ℝ) ≤ p.2 := by
  let h₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  rcases (k ⁻¹' K).eq_empty_or_nonempty with he | hne
  · refine ⟨h₀, by norm_num [h₀], by norm_num [h₀], fun p hp => ?_⟩
    exact absurd hp (eq_empty_iff_forall_notMem.1 he p)
  · obtain ⟨p₀, hp₀, hmin⟩ := (hk.isCompact_preimage hK).exists_isMinOn hne
      (f := fun p : Y × I => (p.2 : ℝ)) (by fun_prop)
    have hpos : p₀.2 ≠ 0 := fun h => Set.disjoint_left.1 hKY hp₀ (by
      rw [show p₀ = (p₀.1, 0) from Prod.ext rfl h, hk0]
      exact p₀.1.2)
    have hp0 : 0 < (p₀.2 : ℝ) := lt_of_le_of_ne p₀.2.2.1 fun h => hpos (Subtype.ext h.symm)
    refine ⟨⟨p₀.2 / 2, by linarith [p₀.2.2.1], by linarith [p₀.2.2.2]⟩, by show 0 < _ / 2; linarith,
      by show _ / 2 < _; linarith [p₀.2.2.2], fun p hp => ?_⟩
    show (p₀.2 : ℝ) / 2 ≤ p.2
    linarith [isMinOn_iff.1 hmin p hp]

/-- **Deformations near the boundary.**  A compact subset of the interior of a compact manifold
misses a neighbourhood of the boundary which deforms into the boundary, inside itself, and the
manifold deforms into its interior, moving the boundary inside that neighbourhood. -/
theorem exists_end_deformations [CompactSpace M] {n : ℕ} (hM : IsTopologicalManifold (n + 1) M)
    {K : Set M} (hK : IsCompact K) (hKY : Disjoint K (manifoldBoundary (n + 1) M)) :
    Nonempty (EndDeformations n K) := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ : ∃ k : C(manifoldBoundary (n + 1) M × I, M),
      IsClosedEmbedding k ∧ (∀ q, k (q, 0) = q) ∧
      (∀ q t, k (q, t) ∈ manifoldBoundary (n + 1) M → t = 0) ∧
        IsOpen (k '' {p | (p.2 : ℝ) < 1}) := exists_boundaryCollar hM
  -- a height below that of the points of `K`
  obtain ⟨a, ha0, ha1, haK⟩ := exists_height_le hk hk0 hK hKY
  let V : Set M := k '' {p | (p.2 : ℝ) < a}
  have hV : IsOpen V := by
    have e : V = k '' {p | (p.2 : ℝ) < 1} \ k '' {p | (a : ℝ) ≤ p.2} := by
      show k '' _ = _
      rw [← image_sdiff hk.injective]
      congr 1
      ext p
      simp only [mem_ofPred_eq, mem_sdiff, not_le]
      exact ⟨fun h => ⟨h.trans ha1, h⟩, fun h => h.2⟩
    rw [e]
    exact hop.sdiff (hk.isClosedMap _ (isClosed_le continuous_const (by fun_prop)))
  have hYV : manifoldBoundary (n + 1) M ⊆ V := fun y hy => ⟨(⟨y, hy⟩, 0), ha0, hk0 _⟩
  -- the two motions
  let b : I := ⟨a / 2, by linarith, by linarith⟩
  have hb0 : 0 < (b : ℝ) := half_pos ha0
  have hba : (b : ℝ) < a := half_lt_self ha0
  obtain ⟨P, hP, hPid⟩ := exists_extend_collar hk hop (liftHeight b) (liftHeight_top b)
  obtain ⟨Q, hQ, hQid⟩ := exists_extend_collar hk hop (lowerHeight a ha1) (lowerHeight_top a ha1)
  have hkYmem : ∀ x, x ∈ manifoldBoundary (n + 1) M → ∃ q, x = k (q, 0) := fun x hx =>
    ⟨⟨x, hx⟩, (hk0 ⟨x, hx⟩).symm⟩
  refine ⟨{
    V := V
    isOpen := hV
    boundary_subset := hYV
    disjoint := Set.disjoint_left.2 ?_
    push := P.comp ⟨fun x => (x, 1), by fun_prop⟩
    push_notMem := ?_
    push_mapsTo := ?_
    pushHomotopy := P
    pushHomotopy_zero := ?_
    pushHomotopy_one := fun _ => rfl
    pushHomotopy_mem := ?_
    collapse := Q.comp ⟨fun x => (x, 1), by fun_prop⟩
    collapse_mapsTo := ?_
    collapseHomotopy := Q
    collapseHomotopy_zero := ?_
    collapseHomotopy_one := fun _ => rfl
    collapseHomotopy_mem := ?_
    collapseHomotopy_boundary := ?_ }⟩
  · rintro _ ⟨p, hp, rfl⟩ hpK
    exact absurd hp (not_lt.2 (haK p hpK))
  · intro x
    show P (x, 1) ∉ _
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hP]
      intro h
      have hle : (b : ℝ) ≤ (0 : I) := hkY _ _ h ▸ le_liftHeight_one b t
      exact not_lt.2 hle hb0
    · rw [hPid x hx]
      exact fun h => by obtain ⟨q, rfl⟩ := hkYmem x h; exact hx (mem_range_self _)
  · intro x hx
    obtain ⟨q, rfl⟩ := hkYmem x hx
    exact ⟨_, (liftHeight_bottom_le b 1).trans_lt hba, (hP q 0 1).symm⟩
  · intro x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hP, liftHeight_zero]
    · exact hPid x hx 0
  · intro x hx s
    obtain ⟨q, rfl⟩ := hkYmem x hx
    exact ⟨_, (liftHeight_bottom_le b s).trans_lt hba, (hP q 0 s).symm⟩
  · rintro _ ⟨⟨q, t⟩, ht, rfl⟩
    show Q (k (q, t), 1) ∈ _
    have h0 : lowerHeight a ha1 (t, 1) = 0 :=
      Subtype.ext (by simp [coe_lowerHeight_of_le a ha1 (le_of_lt ht) 1])
    rw [hQ, h0, hk0]
    exact q.2
  · intro x
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hQ, lowerHeight_zero]
    · exact hQid x hx 0
  · rintro _ ⟨⟨q, t⟩, ht, rfl⟩ s
    rw [hQ]
    refine ⟨_, ?_, rfl⟩
    show (lowerHeight a ha1 (t, s) : ℝ) < a
    have ht' : (t : ℝ) < a := ht
    rw [coe_lowerHeight_of_le a ha1 ht'.le]
    nlinarith [t.2.1, s.2.1, s.2.2]
  · intro x hx s
    obtain ⟨q, rfl⟩ := hkYmem x hx
    rw [hQ, show lowerHeight a ha1 (0, s) = 0 from
      Subtype.ext (by simp [coe_lowerHeight_of_le a ha1 (t := 0) a.2.1 s])]
    exact hx

end Manifold3.GromovThurston
