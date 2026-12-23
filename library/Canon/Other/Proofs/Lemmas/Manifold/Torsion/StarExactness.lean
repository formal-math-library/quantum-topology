import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBlocks
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

/-!
# Exactness above the simplices of a closed pseudomanifold

In a simplicial complex of dimension three let every triangle lie in two tetrahedra, let the
tetrahedra round every simplex be joined through triangles on it, and let every cocycle on the
link of a vertex have a potential. With a cycle of units on the tetrahedra the incidences are then
exact above each simplex: this is the local homology of a closed oriented three-manifold.

## Main results

* `Canon.isExactAbove_cofaces`: the exactness above the simplices.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type*} [DecidableEq V] {σ : Type*} [Fintype σ]

/-- Two tetrahedra meet in a triangle on the face `s`. -/
def AdjAbove (face : σ → Finset V) (deg : σ → ℕ) (s t t' : σ) : Prop :=
  ∃ r, deg r = 2 ∧ face s ⊆ face r ∧ face r ⊆ face t ∧ face r ⊆ face t' ∧ deg t = 3 ∧ deg t' = 3

/-- The simplices form a closed pseudomanifold of dimension three whose vertex links have trivial
cohomology in degree one. -/
structure IsSphereLinked (face : σ → Finset V) (deg : σ → ℕ) : Prop where
  /-- A simplex is known by its vertices. -/
  injective : Function.Injective face
  /-- A simplex has one more vertex than its dimension. -/
  card_face : ∀ s, (face s).card = deg s + 1
  /-- The nonempty parts of a simplex are simplices. -/
  exists_face : ∀ s A, A ⊆ face s → A.Nonempty → ∃ q, face q = A
  /-- Every simplex lies in a tetrahedron. -/
  exists_top : ∀ s, ∃ t, face s ⊆ face t ∧ deg t = 3
  /-- The dimension is three. -/
  deg_le : ∀ s, deg s ≤ 3
  /-- Every triangle lies in two tetrahedra. -/
  card_top : ∀ r, deg r = 2 → (univ.filter fun t => face r ⊆ face t ∧ deg t = 3).card = 2
  /-- The tetrahedra round a simplex are joined through triangles on it. -/
  adjAbove : ∀ s t t', deg t = 3 → deg t' = 3 → face s ⊆ face t → face s ⊆ face t' →
    Relation.ReflTransGen (AdjAbove face deg s) t t'
  /-- The cocycles on the link of a vertex have potentials. -/
  exists_potential : ∀ (v : V) (φ : V → V → ℤ), (∀ t, deg t = 3 → v ∈ face t →
      ∀ a ∈ (face t).erase v, ∀ b ∈ (face t).erase v, ∀ x ∈ (face t).erase v,
        φ a b + φ b x = φ a x) →
    ∃ ψ : V → ℤ, ∀ t, deg t = 3 → v ∈ face t →
      ∀ a ∈ (face t).erase v, ∀ b ∈ (face t).erase v, φ a b = ψ b - ψ a

namespace IsSphereLinked

variable {face : σ → Finset V} {deg : σ → ℕ} (hS : IsSphereLinked face deg)
include hS

/-- A simplex inside another of no smaller dimension is that one. -/
theorem eq_of_subset {r s : σ} (h : face r ⊆ face s) (hd : deg s ≤ deg r) : r = s :=
  hS.injective (Finset.eq_of_subset_of_card_le h (by rw [hS.card_face, hS.card_face]; omega))

/-- A simplex properly inside another has lower dimension. -/
theorem deg_lt {r s : σ} (h : face r ⊂ face s) : deg r < deg s := by
  have := Finset.card_lt_card h
  rw [hS.card_face, hS.card_face] at this
  omega

/-- Inside another of higher dimension a simplex is proper. -/
theorem ssubset {r s : σ} (h : face r ⊆ face s) (hd : deg r < deg s) : face r ⊂ face s :=
  h.ssubset_of_ne fun e => by
    have := hS.injective e
    subst this
    omega

/-- A facet on a vertex set adds one vertex. -/
theorem exists_insert {r s : σ} (h : face r ⊆ face s) (hd : deg s = deg r + 1) :
    ∃ x, x ∉ face r ∧ insert x (face r) = face s := by
  obtain ⟨x, hx, hxr⟩ := Finset.exists_of_ssubset (hS.ssubset h (by omega))
  exact ⟨x, hxr, Finset.eq_of_subset_of_card_le (Finset.insert_subset hx h)
    (by rw [Finset.card_insert_of_notMem hxr, hS.card_face, hS.card_face]; omega)⟩

/-- A face between two that differ by two dimensions is one of any two such. -/
theorem eq_or_eq_of_between {s a b q t : σ} (ha : face s ⊆ face a) (hb : face s ⊆ face b)
    (hda : deg a = deg s + 1) (hdb : deg b = deg s + 1) (hab : a ≠ b) (haq : face a ⊆ face q)
    (hbq : face b ⊆ face q) (hdq : deg q = deg s + 2) (ht : face s ⊆ face t)
    (hdt : deg t = deg s + 1) (htq : face t ⊆ face q) : t = a ∨ t = b := by
  obtain ⟨x, hx, hxa⟩ := hS.exists_insert ha hda
  obtain ⟨y, hy, hyb⟩ := hS.exists_insert hb hdb
  obtain ⟨z, hz, hzt⟩ := hS.exists_insert ht hdt
  have hxy : x ≠ y := fun e => hab (hS.injective (by rw [← hxa, ← hyb, e]))
  have hq : insert x (insert y (face s)) = face q :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (haq (hxa ▸ Finset.mem_insert_self x _)) (hyb.le.trans hbq))
      (by rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy,
        hS.card_face, hS.card_face]; omega)
  have hzq : z ∈ insert x (insert y (face s)) := hq ▸ htq (hzt ▸ Finset.mem_insert_self z _)
  simp only [Finset.mem_insert, hz, or_false] at hzq
  rcases hzq with rfl | rfl
  · exact Or.inl (hS.injective (hzt.symm.trans hxa))
  · exact Or.inr (hS.injective (hzt.symm.trans hyb))

end IsSphereLinked

variable {face : σ → Finset V} {deg : σ → ℕ} {d : σ → σ → ℤ} {o : σ → ℤ}
  (hS : IsSphereLinked face deg)
  (hfacet : ∀ r s, d r s ≠ 0 → face r ⊆ face s ∧ deg s = deg r + 1)
  (hunit : ∀ r s, face r ⊆ face s → deg s = deg r + 1 → d r s * d r s = 1)
  (hmul : ∀ r s, ∑ t, d r t * d t s = 0)
include hS hfacet

/-- The two facets between two faces cancel, in any sum over the faces with these as support. -/
theorem IsSphereLinked.add_eq_zero {s a b q : σ} (ha : face s ⊆ face a) (hb : face s ⊆ face b)
    (hda : deg a = deg s + 1) (hdb : deg b = deg s + 1) (hab : a ≠ b) (haq : face a ⊆ face q)
    (hbq : face b ⊆ face q) (hdq : deg q = deg s + 2) {g : σ → ℤ}
    (hg : ∀ t, g t ≠ 0 → face s ⊆ face t ∧ deg t = deg s + 1) (h0 : ∑ t, g t * d t q = 0) :
    g a * d a q + g b * d b q = 0 := by
  classical
  rw [← h0, ← Finset.sum_pair (f := fun t => g t * d t q) hab]
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => of_not_not fun h => ht ?_
  obtain ⟨h1, h2⟩ := hg t (left_ne_zero_of_mul h)
  simpa using hS.eq_or_eq_of_between ha hb hda hdb hab haq hbq hdq h1 h2
    (hfacet t q (right_ne_zero_of_mul h)).1

include hunit hmul

/-- A cocycle in the degree after a face is a multiple of the incidences of the face. -/
theorem IsSphereLinked.exists_eq_mul_incidence {s : σ} (hs : deg s < 2) (c : σ → ℤ)
    (hc : ∀ r, c r ≠ 0 → face s ⊂ face r ∧ deg r = deg s + 1)
    (hcd : ∀ t, ∑ r, c r * d r t = 0) : ∃ a : ℤ, ∀ r, c r = a * d s r := by
  classical
  have hpair : ∀ r r' t, deg t = 3 → face s ⊆ face r → face s ⊆ face r' → deg r = deg s + 1 →
      deg r' = deg s + 1 → face r ⊆ face t → face r' ⊆ face t →
        c r * d s r = c r' * d s r' := by
    intro r r' t _ hr hr' hdr hdr' hrt hrt'
    rcases eq_or_ne r r' with rfl | hne
    · rfl
    obtain ⟨x, hx, hxr⟩ := hS.exists_insert hr hdr
    obtain ⟨y, hy, hyr⟩ := hS.exists_insert hr' hdr'
    have hxy : x ≠ y := fun e => hne (hS.injective (by rw [← hxr, ← hyr, e]))
    obtain ⟨q, hq⟩ := hS.exists_face t (face r ∪ face r') (Finset.union_subset hrt hrt')
      ((Finset.card_pos.1 (by rw [hS.card_face]; omega)).mono Finset.subset_union_left)
    have hdq : deg q = deg s + 2 := by
      have h := hS.card_face q
      rw [hq, ← hxr, ← hyr, Finset.insert_union, Finset.union_insert, Finset.union_self,
        Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy,
        hS.card_face] at h
      omega
    have hrq : face r ⊆ face q := hq ▸ Finset.subset_union_left
    have hrq' : face r' ⊆ face q := hq ▸ Finset.subset_union_right
    have e1 := hS.add_eq_zero hfacet hr hr' hdr hdr' hne hrq hrq' hdq
      (fun t h => ⟨(hfacet s t h).1, (hfacet s t h).2⟩) (hmul s q)
    have e2 := hS.add_eq_zero hfacet hr hr' hdr hdr' hne hrq hrq' hdq
      (fun t h => ⟨(hc t h).1.1, (hc t h).2⟩) (hcd q)
    linear_combination d s r * d r q * e2 - c r' * d r' q * e1 -
      c r * d s r * hunit r q hrq (by omega) + c r' * d s r' * hunit r' q hrq' (by omega)
  have hfirst : ∀ t, deg t = 3 → face s ⊆ face t →
      ∃ r, face s ⊆ face r ∧ deg r = deg s + 1 ∧ face r ⊆ face t := fun t ht hst => by
    obtain ⟨x, hx, hxs⟩ := Finset.exists_of_ssubset (hS.ssubset hst (by omega))
    obtain ⟨r, hr⟩ := hS.exists_face t (insert x (face s)) (Finset.insert_subset hx hst)
      (Finset.insert_nonempty _ _)
    refine ⟨r, hr ▸ Finset.subset_insert _ _, ?_, hr ▸ Finset.insert_subset hx hst⟩
    have h := hS.card_face r
    rw [hr, Finset.card_insert_of_notMem hxs, hS.card_face] at h
    omega
  obtain ⟨t₀, hst₀, ht₀⟩ := hS.exists_top s
  obtain ⟨r₀, hr₀, hdr₀, hrt₀⟩ := hfirst t₀ ht₀ hst₀
  have hall : ∀ t, Relation.ReflTransGen (AdjAbove face deg s) t₀ t → ∀ r, face s ⊆ face r →
      deg r = deg s + 1 → face r ⊆ face t → c r * d s r = c r₀ * d s r₀ := by
    intro t ht
    induction ht with
    | refl => exact fun r h1 h2 h3 => hpair r r₀ t₀ ht₀ h1 hr₀ h2 hdr₀ h3 hrt₀
    | @tail t t' _ hadj ih =>
      obtain ⟨F, hF, hsF, hFt, hFt', ht, ht'⟩ := hadj
      intro r h1 h2 h3
      obtain ⟨x, hx, hxs⟩ := Finset.exists_of_ssubset (hS.ssubset hsF (by omega))
      obtain ⟨r', hr'⟩ := hS.exists_face F (insert x (face s)) (Finset.insert_subset hx hsF)
        (Finset.insert_nonempty _ _)
      have hr'F : face r' ⊆ face F := hr' ▸ Finset.insert_subset hx hsF
      have hdr' : deg r' = deg s + 1 := by
        have h := hS.card_face r'
        rw [hr', Finset.card_insert_of_notMem hxs, hS.card_face] at h
        omega
      have hsr' : face s ⊆ face r' := hr' ▸ Finset.subset_insert _ _
      rw [hpair r r' t' ht' h1 hsr' h2 hdr' h3 (hr'F.trans hFt'),
        ih r' hsr' hdr' (hr'F.trans hFt)]
  refine ⟨c r₀ * d s r₀, fun r => ?_⟩
  by_cases hr : face s ⊆ face r ∧ deg r = deg s + 1
  · obtain ⟨t, hrt, ht⟩ := hS.exists_top r
    rw [← hall t (hS.adjAbove s t₀ t ht₀ ht hst₀ (hr.1.trans hrt)) r hr.1 hr.2 hrt, mul_assoc,
      hunit s r hr.1 hr.2, mul_one]
  · rw [of_not_not fun h => hr ⟨(hc r h).1.1, (hc r h).2⟩,
      of_not_not fun h => hr (hfacet s r h), mul_zero]

/-- A cocycle on the triangles at a vertex is a combination of the incidences of its edges. -/
theorem IsSphereLinked.exists_eq_sum_edges {s : σ} (hs : deg s = 0) (c : σ → ℤ)
    (hc : ∀ r, c r ≠ 0 → face s ⊂ face r ∧ deg r = 2) (hcd : ∀ t, ∑ r, c r * d r t = 0) :
    ∃ e : σ → ℤ, (∀ q, e q ≠ 0 → face s ⊂ face q ∧ deg q = 1) ∧
      ∀ r, c r = ∑ q, e q * d q r := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (face s).card = 1 by rw [hS.card_face, hs])
  let C : Finset V → ℤ := fun A => ∑ r with face r = A, c r
  let D : Finset V → Finset V → ℤ := fun A B => ∑ r with face r = A, ∑ q with face q = B, d r q
  have hsingle : ∀ (f : σ → ℤ) q, ∑ r with face r = face q, f r = f q := fun f q =>
    Finset.sum_eq_single_of_mem q (by simp) fun r hr hne =>
      absurd (hS.injective (Finset.mem_filter.1 hr).2) hne
  let φ : V → V → ℤ := fun u w => C {v, u, w} * D {v} {v, w} * D {v, w} {v, u, w}
  have hφ : ∀ {r r' F : σ} {u w}, face r = {v, w} → face F = {v, u, w} →
      face r' = {v} → φ u w = c F * d r' r * d r F := fun {r r' F u w} h h' h'' => by
    simp only [φ, C, D, ← h, ← h', ← h'', hsingle]
  have hedge : ∀ t u, v ∈ face t → u ∈ (face t).erase v →
      ∃ r, face r = {v, u} ∧ deg r = 1 ∧ face s ⊆ face r ∧ face r ⊆ face t := by
    intro t u hvt hu
    obtain ⟨huv, hut⟩ := Finset.mem_erase.1 hu
    have hsub : ({v, u} : Finset V) ⊆ face t :=
      Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hut)
    obtain ⟨r, hr⟩ := hS.exists_face t {v, u} hsub (Finset.insert_nonempty _ _)
    refine ⟨r, hr, ?_, by rw [hr, hv]; simp, hr ▸ hsub⟩
    have h := hS.card_face r
    rw [hr, Finset.card_pair huv.symm] at h
    omega
  have htri : ∀ t u w, v ∈ face t → u ∈ (face t).erase v → w ∈ (face t).erase v → u ≠ w →
      ∃ F, face F = {v, u, w} ∧ deg F = 2 ∧ face s ⊆ face F ∧ face F ⊆ face t := by
    intro t u w hvt hu hw huw
    obtain ⟨huv, hut⟩ := Finset.mem_erase.1 hu
    obtain ⟨hwv, hwt⟩ := Finset.mem_erase.1 hw
    have hsub : ({v, u, w} : Finset V) ⊆ face t :=
      Finset.insert_subset hvt (Finset.insert_subset hut (Finset.singleton_subset_iff.2 hwt))
    obtain ⟨r, hr⟩ := hS.exists_face t {v, u, w} hsub (Finset.insert_nonempty _ _)
    refine ⟨r, hr, ?_, by rw [hr, hv]; simp, hr ▸ hsub⟩
    have h := hS.card_face r
    rw [hr, Finset.card_insert_of_notMem (by simp [huv.symm, hwv.symm]),
      Finset.card_pair huw] at h
    omega
  have hself : ∀ u, φ u u = 0 := fun u => by
    have h : C {v, u, u} = 0 := by
      refine Finset.sum_eq_zero fun r hr => of_not_not fun h => ?_
      have h1 := hS.card_face r
      rw [(Finset.mem_filter.1 hr).2, (hc r h).2] at h1
      have h2 := Finset.card_le_two (a := v) (b := u)
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self u)] at h1
      omega
    simp only [φ]
    rw [h, zero_mul, zero_mul]
  -- the signs of the two ways from the vertex to a triangle
  have hopp : ∀ {t u w}, v ∈ face t → u ∈ (face t).erase v → w ∈ (face t).erase v → u ≠ w →
      ∀ {ru rw' F}, face ru = {v, u} → face rw' = {v, w} → face F = {v, u, w} →
        d s ru * d ru F + d s rw' * d rw' F = 0 := by
    intro t u w hvt hu hw huw ru rw' F h1 h2 h3
    obtain ⟨r, hr, hr1, hr2, -⟩ := hedge t u hvt hu
    obtain rfl := hS.injective (h1.trans hr.symm)
    obtain ⟨r', hr', hr1', hr2', -⟩ := hedge t w hvt hw
    obtain rfl := hS.injective (h2.trans hr'.symm)
    obtain ⟨G, hG, hG2, -, -⟩ := htri t u w hvt hu hw huw
    obtain rfl := hS.injective (h3.trans hG.symm)
    refine hS.add_eq_zero hfacet hr2 hr2' (by omega) (by omega) (fun e => huw ?_)
      (by rw [h1, h3]; simp [Finset.insert_subset_iff])
      (by rw [h2, h3]; simp [Finset.insert_subset_iff]) (by omega)
      (fun t h => ⟨(hfacet s t h).1, (hfacet s t h).2⟩) (hmul s F)
    have hu' : u ∈ face rw' := e ▸ h1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    simp only [h2, Finset.mem_insert, Finset.mem_singleton, (Finset.mem_erase.1 hu).1,
      false_or] at hu'
    exact hu'
  have hskew : ∀ {t a b}, v ∈ face t → a ∈ (face t).erase v → b ∈ (face t).erase v →
      φ b a = -φ a b := by
    intro t a b hvt ha hb
    rcases eq_or_ne a b with rfl | hab
    · simp [hself]
    obtain ⟨ra, hra, -⟩ := hedge t a hvt ha
    obtain ⟨rb, hrb, -⟩ := hedge t b hvt hb
    obtain ⟨F, hF, -⟩ := htri t a b hvt ha hb hab
    rw [hφ hra (hF.trans (by rw [Finset.pair_comm a b])) hv, hφ hrb hF hv]
    linear_combination c F * hopp hvt ha hb hab hra hrb hF
  obtain ⟨ψ, hψ⟩ := hS.exists_potential v φ fun t ht hvt a ha b hb x hx => by
    rcases eq_or_ne a b with rfl | hab
    · rw [hself, zero_add]
    rcases eq_or_ne b x with rfl | hbx
    · rw [hself, add_zero]
    rcases eq_or_ne a x with rfl | hax
    · rw [hself, hskew hvt ha hb, add_neg_cancel]
    obtain ⟨ra, hra, hra1, hras, hrat⟩ := hedge t a hvt ha
    obtain ⟨rb, hrb, hrb1, hrbs, hrbt⟩ := hedge t b hvt hb
    obtain ⟨rx, hrx, hrx1, hrxs, hrxt⟩ := hedge t x hvt hx
    obtain ⟨A, hA, hA2, hAs, hAt⟩ := htri t b x hvt hb hx hbx
    obtain ⟨B, hB, hB2, hBs, hBt⟩ := htri t a x hvt ha hx hax
    obtain ⟨X, hX, hX2, hXs, hXt⟩ := htri t a b hvt ha hb hab
    obtain ⟨hav, hat⟩ := Finset.mem_erase.1 ha
    obtain ⟨hbv, hbt⟩ := Finset.mem_erase.1 hb
    obtain ⟨hxv, hxt⟩ := Finset.mem_erase.1 hx
    have hne : ∀ {P Q : σ} {y}, y ∈ face P → y ∉ face Q → P ≠ Q := fun h h' e => h' (e ▸ h)
    have hAB : A ≠ B := hne (y := b) (by simp [hA]) (by simp [hB, hbv, hab.symm, hbx])
    have hAX : A ≠ X := hne (y := x) (by simp [hA]) (by simp [hX, hxv, hax.symm, hbx.symm])
    have hBX : B ≠ X := hne (y := x) (by simp [hB]) (by simp [hX, hxv, hax.symm, hbx.symm])
    -- the cocycle condition at the tetrahedron
    have hsum : c A * d A t + c B * d B t + c X * d X t = 0 := by
      rw [← hcd t, add_assoc, ← Finset.sum_pair (f := fun r => c r * d r t) hBX,
        ← Finset.sum_insert (f := fun r => c r * d r t) (by simp [hAB, hAX])]
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => of_not_not fun h => hr ?_
      have h1 := hc r (left_ne_zero_of_mul h)
      have h2 := (hfacet r t (right_ne_zero_of_mul h)).1
      obtain ⟨y, hy, hyr⟩ := Finset.exists_of_ssubset (hS.ssubset h2 (by omega))
      have hvr : v ∈ face r := h1.1.1 (hv ▸ Finset.mem_singleton_self v)
      have hfour : ({v, a, b, x} : Finset V) = face t :=
        Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hvt, hat, hbt, hxt])
          (by rw [hS.card_face, ht,
            Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm, hxv.symm]),
            Finset.card_insert_of_notMem (by simp [hab, hax]), Finset.card_pair hbx])
      have hrt : face r = (face t).erase y := Finset.eq_of_subset_of_card_le
        (fun z hz => Finset.mem_erase.2 ⟨fun e => hyr (e ▸ hz), h2 hz⟩)
        (by rw [Finset.card_erase_of_mem hy, hS.card_face, hS.card_face, ht, h1.2])
      simp only [← hfour, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hy with hy' | hy' | hy' | hy'
      · exact absurd (hy'.symm ▸ hvr) hyr
      · exact Or.inl (hS.eq_of_subset (by
          rw [hrt, hy', hA]
          simp [Finset.insert_subset_iff, hvt, hbt, hxt, hav.symm, hab.symm, hax.symm])
          (by omega)).symm
      · exact Or.inr (Or.inl (hS.eq_of_subset (by
          rw [hrt, hy', hB]
          simp [Finset.insert_subset_iff, hvt, hat, hxt, hbv.symm, hab, hbx.symm])
          (by omega)).symm)
      · exact Or.inr (Or.inr (hS.eq_of_subset (by
          rw [hrt, hy', hX]
          simp [Finset.insert_subset_iff, hvt, hat, hbt, hxv.symm, hax, hbx])
          (by omega)).symm)
    -- the signs at the two triangles on an edge
    have ea := hS.add_eq_zero hfacet (s := ra) (a := B) (b := X) (q := t) (g := fun F => d ra F)
      (by simp [hra, hB, Finset.insert_subset_iff]) (by simp [hra, hX, Finset.insert_subset_iff])
      (by omega) (by omega) hBX hBt hXt (by omega) (fun F h => hfacet ra F h) (hmul ra t)
    have eb := hS.add_eq_zero hfacet (s := rb) (a := A) (b := X) (q := t) (g := fun F => d rb F)
      (by simp [hrb, hA, Finset.insert_subset_iff]) (by simp [hrb, hX, Finset.insert_subset_iff])
      (by omega) (by omega) hAX hAt hXt (by omega) (fun F h => hfacet rb F h) (hmul rb t)
    have ex := hS.add_eq_zero hfacet (s := rx) (a := A) (b := B) (q := t) (g := fun F => d rx F)
      (by simp [hrx, hA, Finset.insert_subset_iff]) (by simp [hrx, hB, Finset.insert_subset_iff])
      (by omega) (by omega) hAB hAt hBt (by omega) (fun F h => hfacet rx F h) (hmul rx t)
    have sbx := hopp hvt hb hx hbx hrb hrx hA
    have hu := hunit X t hXt (by omega)
    have hu' := hunit A t hAt (by omega)
    have hu'' := hunit B t hBt (by omega)
    -- all three agree with one sign
    set K := d s rb * d rb X * d X t
    have kA : d s rx * d rx A * d A t = K := by
      linear_combination d A t * sbx - d s rb * eb
    have kB : d s rx * d rx B * d B t = -K := by linear_combination d s rx * ex - kA
    rw [hφ hrb hX hv, hφ hrx hA hv, hφ hrx hB hv]
    linear_combination K * hsum - c X * d s rb * d rb X * hu - c A * d s rx * d rx A * hu' +
      c B * d s rx * d rx B * hu'' + c A * d A t * kA - c B * d B t * kB
  let e : σ → ℤ := fun q => if deg q = 1 ∧ face s ⊆ face q then
    (∑ u ∈ (face q).erase v, ψ u) * d s q else 0
  refine ⟨e, fun q hq => ?_, fun r => ?_⟩
  · obtain ⟨h1, h2⟩ := (ite_ne_right_iff.1 hq).1
    exact ⟨hS.ssubset h2 (by omega), h1⟩
  have he : ∀ {q}, e q ≠ 0 → deg q = 1 ∧ face s ⊆ face q := fun hq => (ite_ne_right_iff.1 hq).1
  by_cases hr : face s ⊆ face r ∧ deg r = 2
  swap
  · rw [of_not_not fun h => hr ⟨(hc r h).1.1, (hc r h).2⟩]
    refine (Finset.sum_eq_zero fun q _ => of_not_not fun h => hr ?_).symm
    obtain ⟨h1, h2⟩ := he (left_ne_zero_of_mul h)
    obtain ⟨h3, h4⟩ := hfacet q r (right_ne_zero_of_mul h)
    exact ⟨h2.trans h3, by omega⟩
  obtain ⟨t, hrt, ht⟩ := hS.exists_top r
  have hvr : v ∈ face r := hr.1 (hv ▸ Finset.mem_singleton_self v)
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.1
    (show ((face r).erase v).card = 2 by rw [Finset.card_erase_of_mem hvr, hS.card_face, hr.2])
  have hF : face r = {v, u, w} := by rw [← Finset.insert_erase hvr, heq]
  have hu : u ∈ (face t).erase v := Finset.erase_subset_erase v hrt (heq ▸ by simp)
  have hw : w ∈ (face t).erase v := Finset.erase_subset_erase v hrt (heq ▸ by simp)
  obtain ⟨ru, hru, hru1, hrus, -⟩ := hedge t u (hrt hvr) hu
  obtain ⟨rw', hrw, hrw1, hrws, -⟩ := hedge t w (hrt hvr) hw
  have hnur : ru ≠ rw' := fun e => by
    have hu' : u ∈ face rw' := e ▸ hru.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    simp only [hrw, Finset.mem_insert, Finset.mem_singleton, (Finset.mem_erase.1 hu).1,
      false_or] at hu'
    exact huw hu'
  have hsum : ∑ q, e q * d q r = e ru * d ru r + e rw' * d rw' r := by
    rw [← Finset.sum_pair (f := fun q => e q * d q r) hnur]
    refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => of_not_not fun h => hq ?_).symm
    obtain ⟨h1, h2⟩ := he (left_ne_zero_of_mul h)
    simpa using hS.eq_or_eq_of_between hrus hrws (by omega) (by omega) hnur
      (by simp [hru, hF, Finset.insert_subset_iff]) (by simp [hrw, hF, Finset.insert_subset_iff])
      (by omega) h2 (by omega) (hfacet q r (right_ne_zero_of_mul h)).1
  have hval : ∀ {q x}, face q = {v, x} → deg q = 1 → face s ⊆ face q → x ≠ v →
      e q = ψ x * d s q := fun {q x} h h1 h2 hx => by
    simp only [e, if_pos (And.intro h1 h2), h]
    rw [Finset.erase_insert (by simp [hx.symm]), Finset.sum_singleton]
  rw [hsum, hval hru hru1 hrus (Finset.mem_erase.1 hu).1,
    hval hrw hrw1 hrws (Finset.mem_erase.1 hw).1]
  have h1 := hψ t ht (hrt hvr) u hu w hw
  rw [hφ hrw hF hv] at h1
  linear_combination d s rw' * d rw' r * h1 - ψ u * hopp (hrt hvr) hu hw huw hru hrw hF -
    c r * d rw' r * d rw' r * hunit s rw' hrws (by omega) -
    c r * hunit rw' r (by simp [hrw, hF, Finset.insert_subset_iff]) (by omega)

/-- **Exactness above the simplices.** With a cycle of units on the tetrahedra, the incidences of
a closed pseudomanifold with trivially linked vertices are exact above each simplex. -/
theorem isExactAbove_cofaces (htop : ∀ {s}, o s ≠ 0 → deg s = 3)
    (hounit : ∀ {s}, deg s = 3 → IsUnit (o s)) (hocycle : ∀ r, ∑ t, d r t * o t = 0) :
    IsExactAbove (fun r s => face r ⊂ face s) deg 3 d o := by
  classical
  refine
    { trans := fun h h' => h.trans h'
      deg_lt := hS.deg_lt
      deg_le := hS.deg_le
      lt_of_incidence := fun {r s} h =>
        hS.ssubset (hfacet r s h).1 (by have := (hfacet r s h).2; omega)
      deg_of_incidence := fun {r s} h => (hfacet r s h).2
      incidence_mul := hmul
      incidence_cycle := hocycle
      deg_of_top := htop
      isUnit_top := hounit
      exists_incidence := fun {s} hs => ?_
      exact := fun s j c hc hcd hco => ?_ }
  · obtain ⟨t, hst, ht⟩ := hS.exists_top s
    obtain ⟨x, hx, hxs⟩ := Finset.exists_of_ssubset (hS.ssubset hst (by omega))
    obtain ⟨r, hr⟩ := hS.exists_face t (insert x (face s)) (Finset.insert_subset hx hst)
      (Finset.insert_nonempty _ _)
    refine ⟨r, fun h => ?_⟩
    have hdr := hS.card_face r
    rw [hr, Finset.card_insert_of_notMem hxs, hS.card_face] at hdr
    have := hunit s r (hr ▸ Finset.subset_insert _ _) (by omega)
    rw [h] at this
    exact absurd this (by norm_num)
  by_cases hex : ∃ r, c r ≠ 0
  swap
  · push Not at hex
    exact ⟨0, fun q hq => absurd rfl hq, fun r => by simp [hex r]⟩
  obtain ⟨r₀, hr₀⟩ := hex
  have hsj : deg s < j := (hc r₀ hr₀).2 ▸ hS.deg_lt (hc r₀ hr₀).1
  have hj3 : j ≤ 3 := (hc r₀ hr₀).2 ▸ hS.deg_le r₀
  by_cases hj : j = 3
  · subst hj
    let g : σ → σ → ℤ := fun t r => if r = t then o t else 0
    have hsq : ∀ t, deg t = 3 → o t * o t = 1 := fun t ht => by
      rcases Int.isUnit_iff.1 (hounit ht) with h | h <;> simp [h]
    -- two neighbours differ by the incidences of a triangle
    have hadj : ∀ a b, AdjAbove face deg s a b → ∃ e : σ → ℤ,
        (∀ q, e q ≠ 0 → (q = s ∨ face s ⊂ face q) ∧ deg q + 1 = 3) ∧
          ∀ r, g a r - g b r = ∑ q, e q * d q r := by
      rintro a b ⟨F, hF, hsF, hFa, hFb, ha, hb⟩
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨0, fun q hq => absurd rfl hq, fun r => by simp⟩
      have hset : univ.filter (fun t => face F ⊆ face t ∧ deg t = 3) = {a, b} :=
        (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hFa, hFb, ha, hb])
          (by rw [hS.card_top F hF, Finset.card_pair hab])).symm
      have honly : ∀ t, d F t ≠ 0 → t = a ∨ t = b := fun t ht => by
        have hmem : t ∈ univ.filter (fun t => face F ⊆ face t ∧ deg t = 3) := by
          simpa using ⟨(hfacet F t ht).1, by have := (hfacet F t ht).2; omega⟩
        simpa [hset] using hmem
      have he := hocycle F
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun t _ ht =>
        of_not_not fun h => ht (by simpa using honly t (left_ne_zero_of_mul h))),
        Finset.sum_pair hab] at he
      have hua := hunit F a hFa (by omega)
      refine ⟨fun q => if q = F then d F a * o a else 0, fun q hq => ?_, fun r => ?_⟩
      · obtain rfl : q = F := (ite_ne_right_iff.1 hq).1
        refine ⟨?_, by omega⟩
        rcases eq_or_ne q s with h | h
        · exact Or.inl h
        · exact Or.inr (hsF.ssubset_of_ne fun e => h (hS.injective e).symm)
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        by_cases hra : r = a
        · subst hra
          simp only [g, if_true, if_neg hab]
          linear_combination -o r * hua
        by_cases hrb : r = b
        · subst hrb
          simp only [g, if_true, if_neg hra]
          linear_combination -(d F r) * he + o r * hunit F r hFb (by omega)
        rw [show d F r = 0 from of_not_not fun h => (honly r h).elim hra hrb]
        simp [g, hra, hrb]
    have hwalk : ∀ a b, Relation.ReflTransGen (AdjAbove face deg s) a b → ∃ e : σ → ℤ,
        (∀ q, e q ≠ 0 → (q = s ∨ face s ⊂ face q) ∧ deg q + 1 = 3) ∧
          ∀ r, g b r - g a r = ∑ q, e q * d q r := by
      intro a b hab
      induction hab with
      | refl => exact ⟨0, fun q hq => absurd rfl hq, fun r => by simp⟩
      | @tail b b' _ hbb ih =>
        obtain ⟨e, he, he'⟩ := ih
        obtain ⟨e₁, he₁, he₁'⟩ := hadj b b' hbb
        refine ⟨e - e₁, fun q hq => ?_, fun r => ?_⟩
        · rcases (by rw [Pi.sub_apply] at hq; omega : e q ≠ 0 ∨ e₁ q ≠ 0) with h | h
          exacts [he q h, he₁ q h]
        · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ← he', ← he₁']
          ring
    obtain ⟨hs₀, hd₀⟩ := hc r₀ hr₀
    choose! e he he' using fun t (ht : c t ≠ 0) => hwalk r₀ t
      (hS.adjAbove s r₀ t hd₀ (hc t ht).2 hs₀.1 (hc t ht).1.1)
    refine ⟨fun q => ∑ t, c t * o t * e t q, fun q hq => ?_, fun r => ?_⟩
    · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      exact he t (left_ne_zero_of_mul (left_ne_zero_of_mul ht)) q (right_ne_zero_of_mul ht)
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl (g := fun t => c t * o t * g t r - c t * o t * g r₀ r)
        fun t _ => ?_]
      · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hco, zero_mul, sub_zero]
        rw [Finset.sum_eq_single r (fun t _ ht => by simp [g, Ne.symm ht]) (by simp)]
        simp only [g, if_true, mul_assoc]
        by_cases hr : c r = 0
        · simp [hr]
        · rw [hsq r (hc r hr).2, mul_one]
      · by_cases ht : c t = 0
        · simp [ht]
        · rw [← he' t ht r]
          ring
  by_cases hj' : j = deg s + 1
  · obtain ⟨a, ha⟩ := hS.exists_eq_mul_incidence hfacet hunit hmul (by omega) c
      (fun r h => ⟨(hc r h).1, hj' ▸ (hc r h).2⟩) hcd
    exact ⟨fun q => if q = s then a else 0, fun q hq => by
      obtain rfl : q = s := (ite_ne_right_iff.1 hq).1
      exact ⟨Or.inl rfl, hj'.symm⟩, fun r => by simp [ha r, ite_mul]⟩
  · obtain rfl : j = 2 := by omega
    obtain ⟨e, he, he'⟩ := hS.exists_eq_sum_edges hfacet hunit hmul (by omega) c hc hcd
    exact ⟨e, fun q hq => ⟨Or.inr (he q hq).1, by rw [(he q hq).2]⟩, he'⟩

end Canon
