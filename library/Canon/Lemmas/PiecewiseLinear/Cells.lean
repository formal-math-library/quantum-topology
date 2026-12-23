/-
Continuous selections among finitely many affine maps are affine on the cells of a finite
partition into convex sets; the inverse of an injective one is again a selection.
-/
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cells of a selection among affine maps

Let `f` be a continuous map that takes at every point of a set the value of one of finitely many
affine maps into a space of real tuples.  The signs of the coordinates of the differences of these
affine maps cut the source into finitely many convex cells, and on each cell any two of the maps
agree everywhere or nowhere.  A connectedness argument then shows that `f` is one affine map on
each convex piece of each cell.  If `f` is injective, each of these affine maps has an affine left
inverse on its piece, so the inverse of `f` is a selection among finitely many affine maps.

* `PiecewiseLinear.exists_eq_of_selection`: the connectedness argument.
* `PiecewiseLinear.signCell`: the cells of a finite family of affine functionals.
* `PiecewiseLinear.exists_affine_leftInverse`: an affine map that is injective on a convex set has
  an affine left inverse there.
* `PiecewiseLinear.exists_inverse_selection`: the inverse of an injective continuous selection
  among affine maps, on a finite union of convex sets, is a selection among affine maps.
-/

namespace PiecewiseLinear

/-- In a preconnected space, a continuous map that takes at each point the value of one of
finitely many continuous maps, any two of which agree everywhere or nowhere, is one of them. -/
theorem exists_eq_of_selection {X Y ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Nonempty X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (s : Finset ι)
    {g : ι → X → Y} (hg : ∀ i ∈ s, Continuous (g i)) (hsel : ∀ x, ∃ i ∈ s, f x = g i x)
    (hdich : ∀ i ∈ s, ∀ j ∈ s, (∀ x, g i x = g j x) ∨ ∀ x, g i x ≠ g j x) :
    ∃ i ∈ s, ∀ x, f x = g i x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i₀, hi₀, h₀⟩ := hsel x₀
  refine ⟨i₀, hi₀, ?_⟩
  have hclosed : IsClosed {x | f x = g i₀ x} := isClosed_eq hf (hg i₀ hi₀)
  have hcompl : {x | f x = g i₀ x}ᶜ =
      ⋃ j ∈ {j | j ∈ s ∧ ∀ x, g j x ≠ g i₀ x}, {x | f x = g j x} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨j, hj, hfj⟩ := hsel x
      refine ⟨j, ⟨hj, ?_⟩, hfj⟩
      rcases hdich j hj i₀ hi₀ with h | h
      · exact absurd (hfj.trans (h x)) hx
      · exact h
    · rintro ⟨j, ⟨-, hne⟩, hfj⟩ heq
      exact hne x (hfj.symm.trans heq)
  have hopen : IsOpen {x | f x = g i₀ x} := by
    rw [← isClosed_compl_iff, hcompl]
    exact Set.Finite.isClosed_biUnion (s.finite_toSet.subset fun j hj => hj.1)
      fun j hj => isClosed_eq hf (hg j hj.1)
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, h₀⟩
  intro x
  have hx : x ∈ {x | f x = g i₀ x} := by
    rw [huniv]
    trivial
  exact hx

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The cell of a finite family `Λ` of affine functionals with the sign vector `σ`: the set of
points at which every functional `ℓ` of the family has the sign `σ ℓ`. -/
def signCell (Λ : Finset (E →ᵃ[ℝ] ℝ)) (σ : Λ → SignType) : Set E :=
  {y | ∀ ℓ : Λ, SignType.sign (ℓ.1 y) = σ ℓ}

/-- Every point lies in the cell of its own sign vector. -/
theorem mem_signCell_self (Λ : Finset (E →ᵃ[ℝ] ℝ)) (x : E) :
    x ∈ signCell Λ fun ℓ => SignType.sign (ℓ.1 x) :=
  fun _ => rfl

/-- The real numbers of a given sign form a convex set. -/
theorem convex_setOf_sign_eq (σ : SignType) : Convex ℝ {r : ℝ | SignType.sign r = σ} := by
  cases σ with
  | zero =>
    have h : {r : ℝ | SignType.sign r = SignType.zero} = {0} := by
      ext r
      exact sign_eq_zero_iff
    rw [h]
    exact convex_singleton 0
  | neg =>
    have h : {r : ℝ | SignType.sign r = SignType.neg} = Set.Iio 0 := by
      ext r
      exact sign_eq_neg_one_iff
    rw [h]
    exact convex_Iio 0
  | pos =>
    have h : {r : ℝ | SignType.sign r = SignType.pos} = Set.Ioi 0 := by
      ext r
      exact sign_eq_one_iff
    rw [h]
    exact convex_Ioi 0

/-- The cells of a finite family of affine functionals are convex. -/
theorem convex_signCell (Λ : Finset (E →ᵃ[ℝ] ℝ)) (σ : Λ → SignType) :
    Convex ℝ (signCell Λ σ) := by
  have h : signCell Λ σ = ⋂ ℓ : Λ, (ℓ.1 : E →ᵃ[ℝ] ℝ) ⁻¹' {r : ℝ | SignType.sign r = σ ℓ} := by
    ext y
    simp [signCell]
  rw [h]
  exact convex_iInter fun ℓ => (convex_setOf_sign_eq (σ ℓ)).affine_preimage ℓ.1

/-- The affine functional `x ↦ (a x - a' x) k`, for two affine maps `a`, `a'` into real tuples and
an index `k`. -/
def coordDiff {ι : Type*} (a a' : E →ᵃ[ℝ] (ι → ℝ)) (k : ι) : E →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj k : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap).comp (a - a')

/-- The value of the coordinate difference of two affine maps. -/
theorem coordDiff_apply {ι : Type*} (a a' : E →ᵃ[ℝ] (ι → ℝ)) (k : ι) (x : E) :
    coordDiff a a' k x = a x k - a' x k := by
  simp [coordDiff]

/-- On a cell of a family of functionals that contains all coordinate differences of two affine
maps, the two maps agree everywhere or nowhere. -/
theorem eq_or_ne_on_signCell {ι : Type*} {Λ : Finset (E →ᵃ[ℝ] ℝ)} {a a' : E →ᵃ[ℝ] (ι → ℝ)}
    (h : ∀ k, coordDiff a a' k ∈ Λ) (σ : Λ → SignType) :
    (∀ x ∈ signCell Λ σ, a x = a' x) ∨ ∀ x ∈ signCell Λ σ, a x ≠ a' x := by
  by_cases hσ : ∀ k, σ ⟨coordDiff a a' k, h k⟩ = 0
  · left
    intro x hx
    funext k
    have h1 := hx ⟨coordDiff a a' k, h k⟩
    rw [hσ k, sign_eq_zero_iff, coordDiff_apply] at h1
    linarith
  · right
    obtain ⟨k, hk⟩ := not_forall.mp hσ
    intro x hx heq
    have h1 := hx ⟨coordDiff a a' k, h k⟩
    apply hk
    rw [← h1, sign_eq_zero_iff, coordDiff_apply, heq, sub_self]

/-- An affine map that is injective on a convex set has an affine left inverse on that set. -/
theorem exists_affine_leftInverse {F : Type*} [AddCommGroup F] [Module ℝ F] {Q : Set E}
    (hQ : Convex ℝ Q) (a : E →ᵃ[ℝ] F) (ha : Set.InjOn a Q) :
    ∃ b : F →ᵃ[ℝ] E, ∀ x ∈ Q, b (a x) = x := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact ⟨AffineMap.const ℝ F 0, fun x hx => absurd hx (Set.notMem_empty x)⟩
  -- every vector of the span of the differences is a nonnegative multiple of one difference
  have key : ∀ w ∈ Submodule.span ℝ ((fun q => q - q₀) '' Q),
      ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ Q, ∃ q' ∈ Q, w = c • (q - q') := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨q, hq, rfl⟩ := hw
      exact ⟨1, zero_le_one, q, hq, q₀, hq₀, (one_smul _ _).symm⟩
    | zero => exact ⟨0, le_rfl, q₀, hq₀, q₀, hq₀, (zero_smul _ _).symm⟩
    | add w w' _ _ ih ih' =>
      obtain ⟨c, hc, q, hq, q', hq', rfl⟩ := ih
      obtain ⟨d, hd, p, hp, p', hp', rfl⟩ := ih'
      rcases eq_or_lt_of_le (add_nonneg hc hd) with h0 | hpos
      · have hc0 : c = 0 := by linarith
        have hd0 : d = 0 := by linarith
        exact ⟨0, le_rfl, q₀, hq₀, q₀, hq₀, by simp [hc0, hd0]⟩
      · have hs : c + d ≠ 0 := hpos.ne'
        have e1 : (c + d) * (c / (c + d)) = c := mul_div_cancel₀ c hs
        have e2 : (c + d) * (d / (c + d)) = d := mul_div_cancel₀ d hs
        have e3 : c / (c + d) + d / (c + d) = 1 := by
          rw [← add_div, div_self hs]
        refine ⟨c + d, hpos.le, (c / (c + d)) • q + (d / (c + d)) • p,
          hQ hq hp (div_nonneg hc hpos.le) (div_nonneg hd hpos.le) e3,
          (c / (c + d)) • q' + (d / (c + d)) • p',
          hQ hq' hp' (div_nonneg hc hpos.le) (div_nonneg hd hpos.le) e3, ?_⟩
        have e4 : (c + d) • ((c / (c + d)) • q + (d / (c + d)) • p -
            ((c / (c + d)) • q' + (d / (c + d)) • p')) = c • (q - q') + d • (p - p') := by
          rw [smul_sub (c + d), smul_add (c + d), smul_add (c + d), smul_smul, smul_smul,
            smul_smul, smul_smul, e1, e2, smul_sub, smul_sub]
          abel
        exact e4.symm
    | smul r w _ ih =>
      obtain ⟨c, hc, q, hq, q', hq', rfl⟩ := ih
      rcases le_or_gt 0 r with hr | hr
      · exact ⟨r * c, mul_nonneg hr hc, q, hq, q', hq', by rw [smul_smul]⟩
      · refine ⟨-r * c, mul_nonneg (by linarith) hc, q', hq', q, hq, ?_⟩
        rw [smul_smul, ← neg_sub q q', smul_neg, neg_mul, neg_smul, neg_neg]
  have hker : LinearMap.ker (a.linear.comp
      (Submodule.span ℝ ((fun q => q - q₀) '' Q)).subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨c, hc, q, hq, q', hq', hwq⟩ := key w.1 w.2
    have h1 : a.linear (c • (q - q')) = 0 := by
      rw [← hwq]
      exact hw
    rw [map_smul, smul_eq_zero] at h1
    apply Subtype.ext
    rcases h1 with h1 | h1
    · rw [hwq, h1, zero_smul]
      rfl
    · have h2 : a q - a q' = 0 := by
        have h3 := a.linearMap_vsub q q'
        rw [vsub_eq_sub, vsub_eq_sub, h1] at h3
        exact h3.symm
      have hqq : q = q' := ha hq hq' (sub_eq_zero.mp h2)
      rw [hwq, hqq, sub_self, smul_zero]
      rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨⟨fun y => (g (y - a q₀) : E) + q₀,
    (Submodule.span ℝ ((fun q => q - q₀) '' Q)).subtype.comp g, fun p v => ?_⟩, fun x hx => ?_⟩
  · simp only [vadd_eq_add, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [add_sub_assoc, map_add, Submodule.coe_add, add_assoc]
  · show (g (a x - a q₀) : E) + q₀ = x
    have hx' : x - q₀ ∈ Submodule.span ℝ ((fun q => q - q₀) '' Q) :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    have h2 : a x - a q₀ = (a.linear.comp
        (Submodule.span ℝ ((fun q => q - q₀) '' Q)).subtype) ⟨x - q₀, hx'⟩ := by
      have h3 := a.linearMap_vsub x q₀
      rw [vsub_eq_sub, vsub_eq_sub] at h3
      rw [← h3]
      rfl
    have h4 := congrArg (fun φ => φ ⟨x - q₀, hx'⟩) hg
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h4
    rw [h2, LinearMap.comp_apply, h4]
    exact sub_add_cancel x q₀

/-- Let `S` be a finite union of convex sets and `f` a continuous injective map on `S` that is a
selection among finitely many affine maps into real tuples.  Then the inverse of `f` is a
selection among finitely many affine maps: there is a finite set `B` of affine maps such that
every point `x` of `S` is the value at `f x` of a member of `B`. -/
theorem exists_inverse_selection {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [Finite κ]
    {S : Set V} {C : κ → Set V} (hC : ∀ k, Convex ℝ (C k)) (hS : S = ⋃ k, C k)
    {f : V → ι → ℝ} (hf : ContinuousOn f S) (hinj : Set.InjOn f S)
    (hsel : IsAffineSelectionOn f S) :
    ∃ B : Finset ((ι → ℝ) →ᵃ[ℝ] V), ∀ x ∈ S, ∃ b ∈ B, b (f x) = x := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨A, hA⟩ := hsel
  let Λ : Finset (V →ᵃ[ℝ] ℝ) :=
    (A ×ˢ A ×ˢ (Finset.univ : Finset ι)).image fun t => coordDiff t.1 t.2.1 t.2.2
  have hΛ : ∀ a ∈ A, ∀ a' ∈ A, ∀ k, coordDiff a a' k ∈ Λ := fun a ha a' ha' k =>
    Finset.mem_image.mpr ⟨(a, a', k), by simp [ha, ha'], rfl⟩
  have hpiece : ∀ (k : κ) (σ : Λ → SignType),
      ∃ b : (ι → ℝ) →ᵃ[ℝ] V, ∀ x ∈ C k ∩ signCell Λ σ, b (f x) = x := by
    intro k σ
    have hQconv : Convex ℝ (C k ∩ signCell Λ σ) := (hC k).inter (convex_signCell Λ σ)
    have hQS : C k ∩ signCell Λ σ ⊆ S := fun x hx => hS ▸ Set.mem_iUnion.mpr ⟨k, hx.1⟩
    rcases (C k ∩ signCell Λ σ).eq_empty_or_nonempty with hQ | hQne
    · exact ⟨AffineMap.const ℝ _ 0, fun x hx => by
        rw [hQ] at hx
        exact absurd hx (Set.notMem_empty x)⟩
    have hone : ∃ a ∈ A, ∀ x ∈ C k ∩ signCell Λ σ, f x = a x := by
      have : PreconnectedSpace ↥(C k ∩ signCell Λ σ) :=
        isPreconnected_iff_preconnectedSpace.mp hQconv.isPreconnected
      have : Nonempty ↥(C k ∩ signCell Λ σ) := hQne.to_subtype
      obtain ⟨a, ha, h⟩ := exists_eq_of_selection (X := ↥(C k ∩ signCell Λ σ))
        (f := fun x => f x.1)
        (hf.comp_continuous continuous_subtype_val fun x => hQS x.2) A
        (g := fun a x => a x.1)
        (fun a _ => a.continuous_of_finiteDimensional.comp continuous_subtype_val)
        (fun x => hA x.1 (hQS x.2)) (fun a ha a' ha' => by
          rcases eq_or_ne_on_signCell (hΛ a ha a' ha') σ with h | h
          · exact Or.inl fun x => h x.1 x.2.2
          · exact Or.inr fun x => h x.1 x.2.2)
      exact ⟨a, ha, fun x hx => h ⟨x, hx⟩⟩
    obtain ⟨a, -, hfa⟩ := hone
    have hinjQ : Set.InjOn a (C k ∩ signCell Λ σ) := by
      intro x hx y hy hxy
      exact hinj (hQS hx) (hQS hy) ((hfa x hx).trans (hxy.trans (hfa y hy).symm))
    obtain ⟨b, hb⟩ := exists_affine_leftInverse hQconv a hinjQ
    exact ⟨b, fun x hx => by
      rw [hfa x hx]
      exact hb x hx⟩
  choose b hb using hpiece
  refine ⟨(Finset.univ : Finset (κ × (Λ → SignType))).image fun t => b t.1 t.2, fun x hx => ?_⟩
  rw [hS] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  exact ⟨b k fun ℓ => SignType.sign (ℓ.1 x),
    Finset.mem_image.mpr ⟨(k, fun ℓ => SignType.sign (ℓ.1 x)), Finset.mem_univ _, rfl⟩,
    hb k _ x ⟨hk, mem_signCell_self Λ x⟩⟩

end PiecewiseLinear
