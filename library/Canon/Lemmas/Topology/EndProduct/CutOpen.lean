/-
Products above embeddings of half-open cylinders, from the spaces cut open.
-/
import Canon.Lemmas.Topology.CutOpen
import Canon.Lemmas.Topology.EndProduct.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Half-open cylinders and cut-open spaces

An embedding of half-open cylinders that keeps a part of the spaces lifts to the spaces cut open
along the rest, and a product structure on what is left there can be glued.

## Main results

* `EndProduct.exists_lift`: the embedding lifts.
* `EndProduct.exists_isProductAbove_of_lift`: the product structures can be glued.
-/

open Set Topology
open scoped unitInterval

namespace EndProduct

variable {X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] {π : P → X} {ρ : Q → Y} {R : Set X} {R' : Set Y}
  {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1}

/-- **Embeddings of half-open cylinders lift to the spaces cut open**, if they keep the part that is
not cut. -/
theorem exists_lift [T3Space P] [T3Space Q] (hπ : IsCutOpen R π) (hρ : IsCutOpen R' ρ)
    (hk : IsOpenEmbedding k) (hj : IsEndEmbedding (k ∘ inclusion))
    (hR : ∀ q, (k q).1 ∈ R ↔ q.1 ∈ R') :
    ∃ k' : Q × Ioo (0 : ℝ) 2 → P × Ioc (0 : ℝ) 1, IsOpenEmbedding k' ∧
      IsEndEmbedding (k' ∘ inclusion) ∧ (∀ q, Prod.map π id (k' q) = k (Prod.map ρ id q)) ∧
      ∀ T : Set ℝ, k' '' {q | (q.2 : ℝ) ∈ T} = Prod.map π id ⁻¹' (k '' {q | (q.2 : ℝ) ∈ T}) := by
  have := (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  have := (convex_Ioo (0 : ℝ) 2).locallyPathConnectedSpace
  obtain ⟨k', hk', hr, he⟩ := hρ.prodMap_id.exists_isOpenEmbedding hπ.prodMap_id hk
    (by simpa using hR)
  have he' (q) : Prod.map π id (k' q) = k (Prod.map ρ id q) := congrFun he q
  have hT (T : Set ℝ) :
      k' '' {q | (q.2 : ℝ) ∈ T} = Prod.map π id ⁻¹' (k '' {q | (q.2 : ℝ) ∈ T}) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨Prod.map ρ id q, hq, (he' q).symm⟩
    · rintro p ⟨q, hq, e⟩
      obtain ⟨q', rfl⟩ := hr.ge (show p ∈ Prod.map π id ⁻¹' range k from ⟨q, e⟩)
      obtain rfl := hk.injective (e.trans (he' q'))
      exact ⟨q', hq, rfl⟩
  refine ⟨k', hk', ⟨?_, ?_, fun q => ?_, ?_⟩, he', hT⟩
  · have hp : IsProperMap (Prod.map π (id : Ioc (0 : ℝ) 1 → _) ∘ (k' ∘ inclusion)) := by
      convert hj.isClosedEmbedding.isProperMap.comp (hρ.isProperMap.prodMap isProperMap_id) using 1
      exact funext fun q => he' (inclusion q)
    have hc : Continuous (k' ∘ inclusion) := hk'.continuous.comp continuous_inclusion
    have hπc := (hπ.isProperMap.prodMap (isProperMap_id (X := Ioc (0 : ℝ) 1))).continuous
    exact .of_continuous_injective_isClosedMap hc (hk'.injective.comp inclusion_injective)
      (isProperMap_of_comp_of_t2 hc hπc hp).isClosedMap
  · have h := hk'.isOpenMap _ (isOpen_lt (f := fun q : Q × Ioo (0 : ℝ) 2 => (q.2 : ℝ)) (by fun_prop)
      (continuous_const (y := (1 : ℝ))))
    rw [image_comp]
    exact (inclusion_image (Y := Q) (Iio_subset_Iic_self (a := (1 : ℝ)))) ▸ h
  · have h := hj.lt_one (ρ q.1, q.2)
    rwa [Function.comp_apply, show inclusion (ρ q.1, q.2) = Prod.map ρ id (inclusion q) from rfl,
      ← he'] at h
  · obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨q, hq⟩ := h (π p.1, p.2) hp
    obtain ⟨q', hq', rfl⟩ := (hT (Iic 1)).ge ⟨inclusion q, q.2.2.2, hq⟩
    exact ⟨(q'.1, ⟨q'.2, q'.2.2.1, hq'⟩), rfl⟩

omit [TopologicalSpace Y] [TopologicalSpace Q] in
/-- **Product structures on the spaces cut open can be glued** to one given along the cut. -/
theorem exists_isProductAbove_of_lift (hπ : IsCutOpen R π) {A : Set X} (hA : IsClosed A)
    (hRA : Disjoint R A) (hπA : ∀ p, π p ∈ R ∪ A)
    {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} {j' : Q × Ioc (0 : ℝ) 1 → P × Ioc (0 : ℝ) 1}
    (hlt : j' '' {q | (q.2 : ℝ) < 1} = Prod.map π id ⁻¹' (j '' {q | (q.2 : ℝ) < 1}))
    (heq : j' '' {q | (q.2 : ℝ) = 1} = Prod.map π id ⁻¹' (j '' {q | (q.2 : ℝ) = 1}))
    {Φ₀ : X × I → X × Ioc (0 : ℝ) 1} (h₀ : IsProductAbove j A Φ₀)
    {Φ' : P × I → P × Ioc (0 : ℝ) 1} (h' : IsProductAbove j' univ Φ')
    (h'₀ : IsProductAbove j' (π ⁻¹' A) Φ')
    (hc : ∀ p t, π p ∈ A → Prod.map π id (Φ' (p, t)) = Φ₀ (π p, t)) :
    ∃ Φ, IsProductAbove j (R ∪ A) Φ ∧ EqOn Φ Φ₀ (A ×ˢ univ) ∧
      (∀ q ∈ (R ∪ A) ×ˢ univ, ((Φ q).1 ∈ R ↔ q.1 ∈ R)) ∧
      ∀ p t, Φ (π p, t) = Prod.map π id (Φ' (p, t)) := by
  classical
  have hRA' {x : X} (h : x ∈ A) : x ∉ R := fun h' => disjoint_left.1 hRA h' h
  have hex (x : X) (hx : x ∈ R) : ∃ p, π p = x := (hπ.bijOn.surjOn hx).imp fun _ => And.right
  choose s hs using hex
  let Φ (q : X × I) : X × Ioc (0 : ℝ) 1 :=
    if h : q.1 ∈ R then Prod.map π id (Φ' (s q.1 h, q.2)) else Φ₀ q
  have hΦ₀ {q : X × I} (h : q.1 ∈ A) : Φ q = Φ₀ q := dif_neg (hRA' h)
  have hΦ (p t) : Φ (π p, t) = Prod.map π id (Φ' (p, t)) := by
    by_cases h : π p ∈ R
    · have : s (π p) h = p := hπ.bijOn.injOn (show π (s (π p) h) ∈ R by rwa [hs]) h (hs _ h)
      simp only [Φ, dif_pos h, this]
    · rw [hΦ₀ ((hπA p).resolve_left h), hc p t ((hπA p).resolve_left h)]
  have hΦ₀A {q : X × I} (h : q.1 ∈ A) : (Φ₀ q).1 ∈ A := (h₀.image_eq.le ⟨q, ⟨h, trivial⟩, rfl⟩).1.1
  have hΦ'R (p t) (h : π p ∈ R) : π (Φ' (p, t)).1 ∈ R := by
    by_contra hn
    obtain ⟨q, hq, e⟩ := h'₀.image_eq.ge ⟨⟨(hπA _).resolve_left hn, trivial⟩,
      (h'.image_eq.le ⟨(p, t), ⟨trivial, trivial⟩, rfl⟩).2⟩
    obtain rfl := h'.injOn ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ e
    exact hRA' hq.1 h
  have hΦR : ∀ q ∈ (R ∪ A) ×ˢ univ, ((Φ q).1 ∈ R ↔ q.1 ∈ R) := by
    rintro ⟨x, t⟩ ⟨h | h, -⟩
    · obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
      rw [hΦ]
      exact iff_of_true (hΦ'R p t h) h
    · rw [hΦ₀ h]
      exact iff_of_false (hRA' (hΦ₀A h)) (hRA' h)
  refine ⟨Φ, ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩, fun q hq => hΦ₀ hq.1, hΦR, hΦ⟩
  · have hq : IsClosedMap (Prod.map π (id : I → I)) :=
      (hπ.isProperMap.prodMap isProperMap_id).isClosedMap
    have h1 : ContinuousOn Φ (range (Prod.map π (id : I → I))) := by
      refine continuousOn_iff_isClosed.2 fun C hC => ⟨_, hq _ (hC.preimage
        ((hπ.isProperMap.continuous.prodMap continuous_id).comp
          (continuousOn_univ.1 (univ_prod_univ ▸ h'.continuousOn)))), ?_⟩
      ext q
      constructor
      · rintro ⟨hqC, ⟨p, t⟩, rfl⟩
        refine ⟨⟨(p, t), ?_, rfl⟩, (p, t), rfl⟩
        show Prod.map π id (Φ' (p, t)) ∈ C
        rw [← hΦ]
        exact hqC
      · rintro ⟨⟨⟨p, t⟩, hp, rfl⟩, h⟩
        refine ⟨?_, h⟩
        show Φ (π p, t) ∈ C
        rw [hΦ]
        exact hp
    have h2 : ContinuousOn Φ (A ×ˢ univ) := h₀.continuousOn.congr fun q hq => hΦ₀ hq.1
    refine (h1.union_of_isClosed h2 hq.isClosed_range (hA.prod isClosed_univ)).mono fun q hq => ?_
    rcases hq.1 with h | h
    · exact Or.inl ⟨(s q.1 h, q.2), Prod.ext (hs _ h) rfl⟩
    · exact Or.inr ⟨h, trivial⟩
  · rintro ⟨x, t⟩ hx ⟨x', t'⟩ hx' e
    have hRR : x ∈ R ↔ x' ∈ R := by rw [← hΦR (x, t) hx, e, hΦR (x', t') hx']
    rcases hx.1 with h | h
    · obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
      obtain ⟨p', rfl⟩ : ∃ p, π p = x' := ⟨_, hs x' (hRR.1 h)⟩
      rw [hΦ, hΦ] at e
      have h1 := hπ.bijOn.injOn (hΦ'R p t h) (hΦ'R p' t' (hRR.1 h)) (congrArg Prod.fst e)
      have h2 := h'.injOn ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
        (Prod.ext h1 (congrArg (fun q : X × Ioc (0 : ℝ) 1 => q.2) e) : Φ' (p, t) = Φ' (p', t'))
      exact congrArg (Prod.map π id) h2
    · have h' := hx'.1.resolve_left fun h' => hRA' h (hRR.2 h')
      rw [hΦ₀ h, hΦ₀ h'] at e
      exact h₀.injOn (x₁ := (x, t)) (x₂ := (x', t')) ⟨h, trivial⟩ ⟨h', trivial⟩ e
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
      rcases hx.1 with h | h
      · refine ⟨⟨Or.inl ((hΦR (x, t) hx).2 h), trivial⟩, ?_⟩
        obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
        rw [hΦ]
        exact fun hn => (h'.image_eq.le ⟨(p, t), ⟨trivial, trivial⟩, rfl⟩).2 (hlt.ge hn)
      · rw [hΦ₀ h]
        exact ⟨⟨Or.inr (hΦ₀A h), trivial⟩, (h₀.image_eq.le ⟨(x, t), ⟨h, trivial⟩, rfl⟩).2⟩
    · rintro ⟨x, u⟩ ⟨⟨h | h, -⟩, hx⟩
      · obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
        obtain ⟨⟨p', t⟩, -, e⟩ := h'.image_eq.ge
          (show (p, u) ∈ _ from ⟨⟨trivial, trivial⟩, fun hn => hx (hlt.le hn)⟩)
        exact ⟨(π p', t), ⟨hπA p', trivial⟩, by rw [hΦ, e]; rfl⟩
      · obtain ⟨q, hq, e⟩ := h₀.image_eq.ge (show (x, u) ∈ _ from ⟨⟨h, trivial⟩, hx⟩)
        exact ⟨q, ⟨Or.inr hq.1, trivial⟩, (hΦ₀ hq.1).trans e⟩
  · rcases hx with h | h
    · obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
      rw [hΦ, h'.apply_one p trivial]
      rfl
    · rw [hΦ₀ h, h₀.apply_one x h]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      rcases hx with h | h
      · refine ⟨⟨Or.inl ((hΦR (x, 0) ⟨Or.inl h, trivial⟩).2 h), trivial⟩, ?_⟩
        obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
        rw [hΦ]
        exact heq.le (h'.image_zero.le ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩).2
      · rw [hΦ₀ h]
        exact ⟨⟨Or.inr (hΦ₀A h), trivial⟩, (h₀.image_zero.le ⟨(x, 0), ⟨h, rfl⟩, rfl⟩).2⟩
    · rintro ⟨x, u⟩ ⟨⟨h | h, -⟩, hx⟩
      · obtain ⟨p, rfl⟩ : ∃ p, π p = x := ⟨_, hs x h⟩
        obtain ⟨⟨p', t⟩, ⟨-, ht⟩, e⟩ := h'.image_zero.ge
          (show (p, u) ∈ _ from ⟨⟨trivial, trivial⟩, heq.ge hx⟩)
        exact ⟨(π p', t), ⟨hπA p', ht⟩, by rw [hΦ, e]; rfl⟩
      · obtain ⟨q, hq, e⟩ := h₀.image_zero.ge (show (x, u) ∈ _ from ⟨⟨h, trivial⟩, hx⟩)
        exact ⟨q, ⟨Or.inr hq.1, hq.2⟩, (hΦ₀ hq.1).trans e⟩

end EndProduct
