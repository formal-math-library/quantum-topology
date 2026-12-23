import Canon.Other.Proofs.HigherCategory.Bordism.Realisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.FamilyImage
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProductFamily
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionExtension

/-!
# Thickenings of families of embeddings of a closed manifold

A family of embeddings of a closed manifold in `ℝ^∞`, smooth in finitely many parameters which
depend continuously on a point of a simplex, times the interval of a grid is an element of the
bordisms in one direction; over a point it is a thickening.

## Main definitions

* `Canon.Bordism.IsEmbeddingFamily`, `Canon.Bordism.thickeningFamily`.

## Main results

* `Canon.Bordism.thickeningFamily_reindex`, `Canon.Bordism.isThickening_thickeningFamily`.
-/

open CategoryTheory Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d l : ℕ} {k : Fin 1 → ℕ} {M : ClosedManifold d}

/-- A family over a simplex of embeddings of a closed manifold into `ℝ^∞`: a family of embeddings
into one `ℝ^R`, smooth in a point of some `ℝ^q` which depends continuously on the simplex. -/
def IsEmbeddingFamily (e : TopologicalSimplex l → M.carrier → ℕ → ℝ) : Prop :=
  ∃ (q R : ℕ) (G : (Fin q → ℝ) × M.carrier → Fin R → ℝ) (φ : TopologicalSimplex l → Fin q → ℝ),
    ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ G ∧ Continuous φ ∧
      (∀ s x, e s x = extendByZero (G (φ s, x))) ∧
      ∀ s, Injective (fun x ↦ G (φ s, x)) ∧
        ∀ x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x ↦ G (φ s, x)) x)

/-- The images of a family of embeddings of a closed manifold times a line form a fibrewise
submanifold. -/
theorem isFibrewiseSubmanifold_thickening {q R : ℕ} {G : (Fin q → ℝ) × M.carrier → Fin R → ℝ}
    (hG : ContMDiff (𝓘(ℝ, Fin q → ℝ).prod (𝓡 d)) 𝓘(ℝ, Fin R → ℝ) ∞ G)
    {φ : TopologicalSimplex l → Fin q → ℝ} (hφ : Continuous φ)
    (hinj : ∀ s, Injective fun x ↦ G (φ s, x))
    (hd : ∀ s x, Injective (mfderiv (𝓡 d) 𝓘(ℝ, Fin R → ℝ) (fun x ↦ G (φ s, x)) x)) :
    IsFibrewiseSubmanifold (d + 1)
      {p : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l |
        ∃ x, G (φ p.2, x) = p.1.1} := by
  have h := (isFibrewiseSubmanifold_image hG hφ hinj hd).prod_univ (F := Fin 1 → ℝ)
  rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at h
  convert h using 1
  ext p
  exact exists_congr fun x ↦ ⟨fun h ↦ ⟨BoundarylessManifold.isInteriorPoint, h⟩, fun h ↦ h.2⟩

/-- A smooth curve in a member of a family along which the time moves shows that the member is
submersive onto the time at its starting point. -/
theorem surjectsOntoTimesFrom_of_curve {R : ℕ} {S : Set (Point 1 l)} {p : Point 1 l}
    {γ : ℝ → (Fin R → ℝ) × (Fin 1 → ℝ)} {v : (Fin R → ℝ) × (Fin 1 → ℝ)}
    (hγ : HasDerivAt γ v 0) (hγ0 : inclLinear 1 R (γ 0) = p.1)
    (hS : ∀ᶠ t in 𝓝 0, (inclLinear 1 R (γ t), p.2) ∈ S) (hv : v.2 0 ≠ 0) (i : Fin 1) :
    SurjectsOntoTimesFrom (verticalTangent S p) i := by
  intro w
  refine ⟨(w 0 / v.2 0) • inclLinear 1 R v, Submodule.smul_mem _ _ (Submodule.subset_span ?_),
    fun j _ ↦ ?_⟩
  · refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t ↦ t⁻¹)
      (fun t ↦ inclLinear 1 R (γ t - γ 0)) ?_ ?_ ?_
    · have hc : ContinuousAt (fun t ↦ inclLinear 1 R (γ t - γ 0)) 0 :=
        (inclLinear 1 R).continuous.continuousAt.comp
          (hγ.continuousAt.sub continuousAt_const)
      simpa [ContinuousAt] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [hS.filter_mono nhdsWithin_le_nhds] with t ht
      show p.1 + inclLinear 1 R (γ t - γ 0) ∈ fibre S p.2
      rw [map_sub, hγ0, add_sub_cancel]
      exact ht
    · refine (((inclLinear 1 R).continuous.tendsto v).comp
        (hasDerivAt_iff_tendsto_slope.1 hγ)).congr' (Eventually.of_forall fun t ↦ ?_)
      rw [Function.comp_apply, slope_def_module, sub_zero, map_smul]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    show w 0 / v.2 0 * v.2 0 = w 0
    exact div_mul_cancel₀ _ hv

/-- Where a member contains, near a point, the line of times through it, it is submersive onto the
time. -/
theorem surjectsOntoTimesFrom_of_line {R : ℕ} {S : Set (Point 1 l)} {p : Point 1 l}
    (hR : ∀ j, R ≤ j → p.1.1 j = 0)
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ), ((p.1.1, p.1.2 + fun _ ↦ t), p.2) ∈ S) (i : Fin 1) :
    SurjectsOntoTimesFrom (verticalTangent S p) i := by
  have hp := inclPoint_projLinear (N := R) hR
  rw [inclPoint_eq] at hp
  have hp1 : inclLinear 1 R (projLinear 1 R p.1) = p.1 := congrArg Prod.fst hp
  refine surjectsOntoTimesFrom_of_curve (R := R) (v := ((0 : Fin R → ℝ), fun _ ↦ (1 : ℝ)))
    (γ := fun t : ℝ ↦ projLinear 1 R p.1 + t • ((0 : Fin R → ℝ), fun _ ↦ (1 : ℝ)))
    ?_ (by simp [hp1]) ?_ one_ne_zero i
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0 : Fin R → ℝ), fun _ : Fin 1 ↦ (1 : ℝ))).const_add (projLinear 1 R p.1)
  · filter_upwards [hS] with t ht
    have h0 : inclLinear 1 R ((0 : Fin R → ℝ), fun _ : Fin 1 ↦ (1 : ℝ)) = (0, fun _ ↦ 1) :=
      Prod.ext (funext fun j ↦ by by_cases hj : j < R <;> simp [inclLinear, hj]) rfl
    rw [map_add, map_smul, hp1, h0]
    convert ht using 2
    exact Prod.ext (by simp) (by ext; simp)

variable {e : TopologicalSimplex l → M.carrier → ℕ → ℝ}

/-- A family of embeddings lies in finitely many coordinates. -/
theorem IsEmbeddingFamily.exists_bound (he : IsEmbeddingFamily e) :
    ∃ R, ∀ s x j, R ≤ j → e s x j = 0 := by
  obtain ⟨q, R, G, φ, -, -, hval, -⟩ := he
  exact ⟨R, fun s x j hj ↦ by rw [hval]; exact dif_neg (by omega)⟩

/-- Each member of a family of embeddings is a smooth embedding in finitely many coordinates. -/
theorem IsEmbeddingFamily.exists_isSmoothEmbedding (he : IsEmbeddingFamily e)
    (s : TopologicalSimplex l) :
    ∃ R : ℕ, (∀ x j, R ≤ j → e s x j = 0) ∧ _root_.Manifold.IsSmoothEmbedding (𝓡 d)
      𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ e s x j := by
  obtain ⟨q, R, G, φ, hG, -, hval, hemb⟩ := he
  refine ⟨R, fun x j hj ↦ by rw [hval]; exact dif_neg (by omega), ?_⟩
  rw [show (fun x (j : Fin R) ↦ e s x j) = fun x ↦ G (φ s, x) from
    funext fun x ↦ funext fun j ↦ by simp [hval, extendByZero]]
  have hs : ContMDiff (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x ↦ G (φ s, x) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨_root_.Manifold.IsImmersionOfComplement.isImmersion fun x ↦
    Manifold.isImmersionAtOfComplement_of_isInteriorPoint hs ((hemb s).2 x)
      BoundarylessManifold.isInteriorPoint,
    (hs.continuous.isClosedEmbedding (hemb s).1).isEmbedding⟩

/-- A family of embeddings is continuous. -/
theorem IsEmbeddingFamily.continuous (he : IsEmbeddingFamily e) :
    Continuous fun p : TopologicalSimplex l × M.carrier ↦ e p.1 p.2 := by
  obtain ⟨q, R, G, φ, hG, hφ, hval, -⟩ := he
  simp only [hval]
  exact continuous_extendByZero.comp (hG.continuous.comp
    ((hφ.comp continuous_fst).prodMk continuous_snd))

/-- The points which the embeddings of a family reach, with any time, form a closed set. -/
theorem IsEmbeddingFamily.isClosed (he : IsEmbeddingFamily e) :
    IsClosed {p : Point 1 l | p.1.1 ∈ range (e p.2)} := by
  have hK : IsClosed (range fun p : TopologicalSimplex l × M.carrier ↦ (e p.1 p.2, p.1)) :=
    (isCompact_range (he.continuous.prodMk continuous_fst)).isClosed
  convert hK.preimage (by fun_prop : Continuous fun p : Point 1 l ↦ (p.1.1, p.2)) using 1
  ext p
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨(p.2, x), Prod.ext hx rfl⟩, fun ⟨⟨s, x⟩, hx⟩ ↦
    ⟨x, (congrArg Prod.snd hx) ▸ congrArg Prod.fst hx⟩⟩

/-- The positions which a family of embeddings reaches form a bounded set. -/
theorem IsEmbeddingFamily.isBounded (he : IsEmbeddingFamily e) :
    Bornology.IsBounded (⋃ s, range (e s)) := by
  refine (Bornology.forall_isBounded_image_eval_iff.1 fun j ↦
    (((isCompact_range he.continuous).image (continuous_apply j)).isBounded)).subset ?_
  exact iUnion_subset fun s ↦ range_subset_iff.2 fun x ↦ ⟨(s, x), rfl⟩

/-- A family of embeddings of a closed manifold times the box of a grid is a family of bordisms. -/
theorem isBordismFamilyOfDim_thickening (I : IntervalGrid k l) (he : IsEmbeddingFamily e) :
    IsBordismFamilyOfDim (d + 1) I {p | timeParam p ∈ I.box ∧ p.1.1 ∈ range (e p.2)} := by
  set S : Set (Point 1 l) := {p | timeParam p ∈ I.box ∧ p.1.1 ∈ range (e p.2)}
  have hclosed : ∀ p ∈ closure S, timeParam p ∈ I.box → p ∈ S := fun p hp hb ↦
    ⟨hb, closure_minimal (fun q (hq : q ∈ S) ↦ hq.2) he.isClosed hp⟩
  have hbdd : Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' S) :=
    he.isBounded.subset (by rintro _ ⟨p, hp, rfl⟩; exact mem_iUnion.2 ⟨p.2, hp.2⟩)
  obtain ⟨q, R, G, φ, hG, hφ, hval, hemb⟩ := he
  have hzero : ∀ p ∈ S, ∀ j, R ≤ j → p.1.1 j = 0 := fun p hp j hj ↦ by
    obtain ⟨x, hx⟩ := hp.2
    rw [← hx, hval]
    exact dif_neg (by omega)
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ⟨R, hzero, IsFibrewiseSubmanifold.of_local fun x hx ↦ ?_⟩)
      (isClosed := hclosed)
      (proper := fun L hL hLb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hL hLb)
      (bounded := hbdd)
      (submersive := fun p hp i j _ ↦ ?_)
  · have hiff : ∀ y : ((Fin R → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l,
        (inclPoint R y).1.1 ∈ range (e y.2) ↔ ∃ z, G (φ y.2, z) = y.1.1 := fun y ↦
      exists_congr fun z ↦ by rw [hval]; exact extendByZero_injective.eq_iff
    refine ⟨_, _, isFibrewiseSubmanifold_thickening hG hφ (fun s ↦ (hemb s).1)
      fun s ↦ (hemb s).2, (hiff x).1 hx.2,
      I.isOpen_box.preimage (continuous_timeParam.comp (continuous_inclPoint R)), hx.1,
      fun y hy ↦ ⟨fun h ↦ (hiff y).1 h.2, fun h ↦ ⟨hy, (hiff y).2 h⟩⟩⟩
  · refine surjectsOntoTimesFrom_of_line (hzero p hp) ?_ i
    have hc : Continuous fun t : ℝ ↦ timeParam (((p.1.1, p.1.2 + fun _ ↦ t), p.2) : Point 1 l) :=
      continuous_timeParam.comp (by fun_prop)
    filter_upwards [hc.continuousAt.eventually (I.isOpen_box.mem_nhds
      (show timeParam (((p.1.1, p.1.2 + fun _ ↦ (0 : ℝ)), p.2) : Point 1 l) ∈ I.box by
        simpa [← Pi.zero_def, timeParam] using hp.1))] with t ht
    exact ⟨ht, hp.2⟩

/-- The family of embeddings times the box of the grid. -/
def thickeningFamily (I : IntervalGrid k l) (he : IsEmbeddingFamily e) :
    BordismFamilyOfDim (d + 1) 1 1 k l where
  intervals := I
  part _ := {p | timeParam p ∈ I.box ∧ p.1.1 ∈ range (e p.2)}
  isBordismFamily _ := isBordismFamilyOfDim_thickening I he
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The grid of a thickening is the given grid. -/
@[simp]
theorem thickeningFamily_intervals (I : IntervalGrid k l) (he : IsEmbeddingFamily e) :
    (thickeningFamily I he).intervals = I := rfl

/-- The part of a thickening is the product of the embedded manifolds with the grid. -/
@[simp]
theorem thickeningFamily_part (I : IntervalGrid k l) (he : IsEmbeddingFamily e) (β : Fin 1) :
    (thickeningFamily I he).part β = {p | timeParam p ∈ I.box ∧ p.1.1 ∈ range (e p.2)} := rfl

/-- A family pulled back along a continuous map of parameters. -/
theorem IsEmbeddingFamily.comp {l' : ℕ} (he : IsEmbeddingFamily e)
    {c : TopologicalSimplex l' → TopologicalSimplex l} (hc : Continuous c) :
    IsEmbeddingFamily fun s ↦ e (c s) :=
  let ⟨q, R, F, φ, hF, hφ, hval, hemb⟩ := he
  ⟨q, R, F, φ ∘ c, hF, hφ.comp hc, fun s ↦ hval (c s), fun s ↦ hemb (c s)⟩

/-- Pulled back along an affine map of simplices a family of embeddings is one. -/
theorem IsEmbeddingFamily.comp_map {a b : SimplexCategory}
    {e : TopologicalSimplex b.len → M.carrier → ℕ → ℝ} (he : IsEmbeddingFamily e) (f : a ⟶ b) :
    IsEmbeddingFamily (e ∘ TopologicalSimplex.map f) :=
  he.comp (TopologicalSimplex.map f).continuous

/-- Reindexing a thickened family reindexes the grid and pulls the family back. -/
theorem thickeningFamily_reindex {a b : SimplexCategory} {k' : Fin 1 → ℕ}
    {e : TopologicalSimplex b.len → M.carrier → ℕ → ℝ} (I : IntervalGrid k b.len)
    (he : IsEmbeddingFamily e) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (thickeningFamily I he).reindex some g f =
      thickeningFamily (I.reindex g f) (he.comp_map f) := by
  refine BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  exact ⟨fun ⟨hb, _, _, hp⟩ ↦ ⟨hb, hp.2⟩,
    fun hp ↦ ⟨hp.1, β, rfl, I.mapsTo_box_reindex g f (x := timeParam p) hp.1, hp.2⟩⟩

/-- Over a point the family is a thickening of the manifold. -/
theorem isThickening_thickeningFamily {e : TopologicalSimplex 0 → M.carrier → ℕ → ℝ}
    (I : IntervalGrid k 0) (he : IsEmbeddingFamily e) (s : TopologicalSimplex 0)
    (hR : ∃ R : ℕ, (∀ x j, R ≤ j → e s x j = 0) ∧ _root_.Manifold.IsSmoothEmbedding (𝓡 d)
      𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ e s x j) :
    IsThickening (thickeningFamily I he) M (e s) := by
  have hs : ∀ t, t = s := fun t ↦ Subtype.ext (funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    exact (Fin.sum_univ_one _).symm.trans (t.2.2.trans (s.2.2.symm.trans (Fin.sum_univ_one _))))
  refine ⟨hR, Set.ext fun p ↦ ?_⟩
  show _ ∧ p.1.1 ∈ range (e p.2) ↔ _ ∧ p.1.1 ∈ range (e s)
  rw [hs p.2]
  rfl

end Canon.Bordism
