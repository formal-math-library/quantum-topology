/-
Complexes given by lists of triangles on numbered vertices, with region orientations and frames.
-/
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion

/-!
# Triangle models of polyhedra

A finite set `Δ` of triples of numbers spans a complex on the standard basis vectors.  Its
singular edges, orientations of regions and germ frames are given by tables on the numbers.

* `Geometry.SimplicialComplex.TriangleModel.complex`: the complex.
* `Geometry.SimplicialComplex.TriangleModel.orientation`,
  `Geometry.SimplicialComplex.TriangleModel.frame`: orientations and frames from tables.
-/

noncomputable section

namespace Geometry.SimplicialComplex.TriangleModel

variable {n : ℕ}

/-- The vertex with number `i`. -/
def pt (i : Fin n) : Fin n →₀ ℝ :=
  Finsupp.single i 1

theorem pt_injective : Function.Injective (pt : Fin n → Fin n →₀ ℝ) :=
  Finsupp.single_left_injective one_ne_zero

/-- The complex of the triangles in `Δ` and their faces. -/
def complex (Δ : Finset (Finset (Fin n))) : SimplicialComplex ℝ (Fin n →₀ ℝ) :=
  onFinsupp
    { faces := {s | s.Nonempty ∧ ∃ t ∈ Δ, s ⊆ t}
      isRelLowerSet_faces := by
        rintro s ⟨hs, t, ht, hst⟩
        exact ⟨hs, fun u hu hu' => ⟨hu', t, ht, hu.trans hst⟩⟩ }

theorem mem_faces_iff (Δ : Finset (Finset (Fin n))) (s : Finset (Fin n →₀ ℝ)) :
    s ∈ (complex Δ).faces ↔
      ∃ u : Finset (Fin n), (u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t) ∧ u.image pt = s := by
  classical
  simp only [complex, onFinsupp, ofAffineIndependent]
  change s ∈ Finset.image (fun i => Finsupp.single i (1 : ℝ)) '' _ ↔ _
  simp [Set.mem_image]
  congr!

theorem finite_faces (Δ : Finset (Finset (Fin n))) : (complex Δ).faces.Finite := by
  refine ((Finset.univ : Finset (Finset (Fin n))).finite_toSet.image
    fun u => u.image pt).subset fun s hs => ?_
  obtain ⟨u, -, rfl⟩ := (mem_faces_iff Δ s).1 hs
  exact ⟨u, Finset.mem_univ _, rfl⟩

theorem eq_image_of_mem_faces {Δ : Finset (Finset (Fin n))} {s : Finset (Fin n →₀ ℝ)}
    (hs : s ∈ (complex Δ).faces) {x : Fin n →₀ ℝ} (hx : x ∈ s) : ∃ i, pt i = x := by
  obtain ⟨u, -, rfl⟩ := (mem_faces_iff Δ s).1 hs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨i, rfl⟩

theorem image_mem_faces (Δ : Finset (Finset (Fin n))) (u : Finset (Fin n)) :
    u.image pt ∈ (complex Δ).faces ↔ u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t := by
  rw [mem_faces_iff]
  exact ⟨fun ⟨u', h, e⟩ => Finset.image_injective pt_injective e ▸ h, fun h => ⟨u, h, rfl⟩⟩

/-- Listings of faces are listings of their numbers. -/
theorem isOrderedFace_iff (Δ : Finset (Finset (Fin n))) {m : ℕ} (v : Fin (m + 1) → Fin n →₀ ℝ) :
    (complex Δ).IsOrderedFace v ↔ ∃ a : Fin (m + 1) → Fin n, v = pt ∘ a ∧
      Function.Injective a ∧ ∃ t ∈ Δ, Finset.univ.image a ⊆ t := by
  constructor
  · rintro ⟨hi, hv⟩
    choose a ha using fun i => eq_image_of_mem_faces hv
      (Finset.mem_image_of_mem v (Finset.mem_univ i))
    refine ⟨a, funext fun i => (ha i).symm, fun i j h => hi (by rw [← ha i, ← ha j, h]), ?_⟩
    rw [show v = pt ∘ a from funext fun i => (ha i).symm, ← Finset.image_image] at hv
    exact ((image_mem_faces Δ _).1 hv).2
  · rintro ⟨a, rfl, hi, ht⟩
    refine ⟨pt_injective.comp hi, ?_⟩
    rw [← Finset.image_image, image_mem_faces]
    exact ⟨Finset.univ_nonempty.image a, ht⟩

/-- A singular edge joins two numbered vertices in three of the triangles. -/
theorem isSingularEdge_iff {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3)
    (w x : Fin n →₀ ℝ) :
    (complex Δ).IsSingularEdge w x ↔ ∃ i j : Fin n, w = pt i ∧ x = pt j ∧ i ≠ j ∧
      3 ≤ (Δ.filter fun t => i ∈ t ∧ j ∈ t).card := by
  have key : ∀ i j : Fin n, {t | t ∈ (complex Δ).faces ∧ t.card = 3 ∧ pt i ∈ t ∧ pt j ∈ t} =
      ((Δ.filter fun t => i ∈ t ∧ j ∈ t).image fun u => u.image pt :
        Finset (Finset (Fin n →₀ ℝ))) := by
    intro i j
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨hs, hc, hi, hj⟩
      obtain ⟨u, ⟨-, t, ht, hut⟩, rfl⟩ := (mem_faces_iff Δ s).1 hs
      rw [Finset.card_image_of_injective _ pt_injective] at hc
      obtain rfl : u = t := Finset.eq_of_subset_of_card_le hut (by rw [hc, hΔ t ht])
      exact ⟨u, ⟨ht, pt_injective.mem_finset_image.1 hi, pt_injective.mem_finset_image.1 hj⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hi, hj⟩, rfl⟩
      exact ⟨(image_mem_faces Δ u).2 ⟨⟨i, hi⟩, u, hu, subset_rfl⟩,
        by rw [Finset.card_image_of_injective _ pt_injective, hΔ u hu],
        Finset.mem_image_of_mem pt hi, Finset.mem_image_of_mem pt hj⟩
  constructor
  · rintro ⟨hne, h⟩
    obtain ⟨t, ht, -, hw, hx⟩ := Set.encard_ne_zero.1 (fun h0 : Set.encard
      {t | t ∈ (complex Δ).faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} = 0 => by
        rw [h0] at h; exact absurd h (by simp))
    obtain ⟨i, rfl⟩ := eq_image_of_mem_faces ht hw
    obtain ⟨j, rfl⟩ := eq_image_of_mem_faces ht hx
    rw [key, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (Finset.image_injective pt_injective), Nat.ofNat_le_cast] at h
    exact ⟨i, j, rfl, rfl, fun e => hne (congrArg pt e), h⟩
  · rintro ⟨i, j, rfl, rfl, hij, h⟩
    refine ⟨fun e => hij (pt_injective e), ?_⟩
    rw [key, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ (Finset.image_injective pt_injective), Nat.ofNat_le_cast]
    exact h

/-- The numbers of the singular neighbours of vertex `i`. -/
def nbrs (Δ : Finset (Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => i ≠ j ∧ 3 ≤ (Δ.filter fun t => i ∈ t ∧ j ∈ t).card

theorem branches_pt {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3) (i : Fin n) :
    (complex Δ).branches (pt i) = pt '' (nbrs Δ i : Set (Fin n)) := by
  ext x
  simp only [branches, Set.mem_ofPred_eq, isSingularEdge_iff hΔ, Set.mem_image, nbrs,
    Finset.coe_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i', j, e, rfl, h⟩
    exact ⟨j, pt_injective e ▸ h, rfl⟩
  · rintro ⟨j, h, rfl⟩
    exact ⟨i, j, rfl, rfl, h⟩

theorem ncard_branches_pt {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3) (i : Fin n) :
    ((complex Δ).branches (pt i)).ncard = (nbrs Δ i).card := by
  rw [branches_pt hΔ, Set.ncard_image_of_injective _ pt_injective, Set.ncard_coe_finset]

/-- A vertex with singular edges has a number. -/
theorem exists_pt_of_branches {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3)
    {w : Fin n →₀ ℝ} (h : ((complex Δ).branches w).ncard ≠ 0) : ∃ i, pt i = w := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero h
  obtain ⟨i, j, e, -⟩ := (isSingularEdge_iff hΔ w x).1 hx
  exact ⟨i, e.symm⟩

/-- The number of a vertex. -/
def idx [NeZero n] (w : Fin n →₀ ℝ) : Fin n :=
  Function.invFun pt w

@[simp] theorem idx_pt [NeZero n] (i : Fin n) : idx (pt i) = i :=
  Function.leftInverse_invFun pt_injective i

/-- Two triangles of numbers in one step of a corner at `i`, or equal. -/
def Near (Δ : Finset (Finset (Fin n))) (i : Fin n) (s t : Finset (Fin n)) : Prop :=
  s = t ∨ (s ∈ Δ ∧ t ∈ Δ ∧ ∃ z, s ∩ t = {i, z} ∧ i ≠ z ∧
    (Δ.filter fun u => i ∈ u ∧ z ∈ u).card < 3)

instance (Δ : Finset (Finset (Fin n))) (i : Fin n) (s t : Finset (Fin n)) :
    Decidable (Near Δ i s t) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem sameCorner_of_near {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3) {i : Fin n}
    {s t : Finset (Fin n)} (h : Near Δ i s t) :
    (complex Δ).SameCorner (pt i) (s.image pt) (t.image pt) := by
  rcases h with rfl | ⟨hs, ht, z, hz, hiz, hc⟩
  · exact Relation.ReflTransGen.refl
  · refine Relation.ReflTransGen.single ⟨(image_mem_faces Δ s).2 ⟨?_, s, hs, subset_rfl⟩,
      (image_mem_faces Δ t).2 ⟨?_, t, ht, subset_rfl⟩, ?_, ?_, pt z, ?_, ?_, ?_⟩
    · exact Finset.card_pos.1 (by rw [hΔ s hs]; norm_num)
    · exact Finset.card_pos.1 (by rw [hΔ t ht]; norm_num)
    · rw [Finset.card_image_of_injective _ pt_injective, hΔ s hs]
    · rw [Finset.card_image_of_injective _ pt_injective, hΔ t ht]
    · rw [← Finset.image_inter _ _ pt_injective, hz, Finset.image_insert, Finset.image_singleton]
    · exact fun e => hiz (pt_injective e)
    · rw [isSingularEdge_iff hΔ]
      rintro ⟨i', z', e, e', -, h⟩
      rw [← pt_injective e, ← pt_injective e'] at h
      omega

theorem image_triple (i j l : Fin n) :
    ({i, j, l} : Finset (Fin n)).image pt = {pt i, pt j, pt l} := by
  simp [Finset.image_insert]

open Classical in
/-- The orientation of regions with the table `f` of signs. -/
def orientation {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3) [NeZero n]
    (f : (Fin 3 → Fin n) → ℤ)
    (hf : ∀ a, Function.Injective a → (∃ t ∈ Δ, Finset.univ.image a ⊆ t) → f a = 1 ∨ f a = -1)
    (hp : ∀ a (π : Equiv.Perm (Fin 3)), Function.Injective a →
      (∃ t ∈ Δ, Finset.univ.image a ⊆ t) → f (a ∘ π) = (Equiv.Perm.sign π : ℤ) * f a)
    (ho : ∀ a b x y : Fin n, a ≠ b → (∀ c ∈ [a, b], Function.Injective ![c, x, y] ∧
      ∃ t ∈ Δ, Finset.univ.image ![c, x, y] ⊆ t) →
        (Δ.filter fun u => x ∈ u ∧ y ∈ u).card < 3 → f ![a, x, y] = -f ![b, x, y]) :
    (complex Δ).RegionOrientation where
  toFun v := if (complex Δ).IsOrderedFace v then f (idx ∘ v) else 0
  toFun_eq_zero v h := if_neg h
  toFun_eq_one_or v h := by
    rw [if_pos h]
    obtain ⟨a, rfl, hi, ht⟩ := (isOrderedFace_iff Δ v).1 h
    rw [show idx ∘ pt ∘ a = a from funext fun l => idx_pt (a l)]
    exact hf a hi ht
  toFun_comp_perm v π := by
    by_cases h : (complex Δ).IsOrderedFace v
    · obtain ⟨a, rfl, hi, ht⟩ := (isOrderedFace_iff Δ v).1 h
      have h' : (complex Δ).IsOrderedFace ((pt ∘ a) ∘ π) := by
        refine (isOrderedFace_iff Δ _).2 ⟨a ∘ π, rfl, hi.comp π.injective, ?_⟩
        obtain ⟨t, ht, hs⟩ := ht
        exact ⟨t, ht, fun x hx => by
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
          exact hs (Finset.mem_image_of_mem a (Finset.mem_univ _))⟩
      rw [if_pos h, if_pos h']
      have e₁ : idx ∘ pt ∘ a = a := by ext; simp
      have e₂ : idx ∘ (pt ∘ a) ∘ π = a ∘ π := by ext; simp
      rw [e₁, e₂, hp a π hi ht]
    · have h' : ¬(complex Δ).IsOrderedFace (v ∘ π) := fun hv => h
        ⟨by simpa [Function.comp_assoc] using hv.1.comp π.symm.injective, by
          have e : Finset.univ.image (v ∘ π) = Finset.univ.image v := by
            rw [← Finset.image_image, Finset.image_univ_equiv]
          exact e ▸ hv.2⟩
      rw [if_neg h, if_neg h', mul_zero]
  opposite a b x y hab hs ha hb := by
    obtain ⟨u, hu, hui, hut⟩ := (isOrderedFace_iff Δ _).1 ha
    obtain ⟨u', hu', hui', hut'⟩ := (isOrderedFace_iff Δ _).1 hb
    rw [if_pos ha, if_pos hb]
    obtain rfl : a = pt (u 0) := congrFun hu 0
    obtain rfl : x = pt (u 1) := congrFun hu 1
    obtain rfl : y = pt (u 2) := congrFun hu 2
    obtain rfl : b = pt (u' 0) := congrFun hu' 0
    have e₁ : u' 1 = u 1 := pt_injective (congrFun hu' 1).symm
    have e₂ : u' 2 = u 2 := pt_injective (congrFun hu' 2).symm
    have eu : ![u 0, u 1, u 2] = u := by ext l; fin_cases l <;> rfl
    have eu' : ![u' 0, u 1, u 2] = u' := by ext l; fin_cases l <;> simp [e₁, e₂]
    have := ho (u 0) (u' 0) (u 1) (u 2) (fun e => hab (congrArg pt e))
      (by simp [eu, eu', hui, hui', hut, hut']) (by
        by_contra h
        exact hs ((isSingularEdge_iff hΔ _ _).2
          ⟨u 1, u 2, rfl, rfl, fun e => absurd (hui e) (by decide), by omega⟩))
    have f₁ : idx ∘ ![pt (u 0), pt (u 1), pt (u 2)] = ![u 0, u 1, u 2] := by
      ext l; fin_cases l <;> simp
    have f₂ : idx ∘ ![pt (u' 0), pt (u 1), pt (u 2)] = ![u' 0, u 1, u 2] := by
      ext l; fin_cases l <;> simp
    rw [f₁, f₂, this]

/-- The frame with the tables `side`, `first`, `pr` and `quad`. -/
def frame {Δ : Finset (Finset (Fin n))} (hΔ : ∀ t ∈ Δ, t.card = 3) [NeZero n]
    (side : Fin n → Fin n → Fin 3 → Fin n) (first : Fin n → Fin n → Bool)
    (pr : Fin n → Fin 2 → Fin n) (quad : Fin n → Fin 4 → Fin n)
    (hs : ∀ i, ∀ j ∈ nbrs Δ i, Function.Injective (side i j) ∧ ∀ y,
      (Function.Injective ![i, j, y] ∧ ∃ t ∈ Δ, Finset.univ.image ![i, j, y] ⊆ t) ↔
        y ∈ Finset.univ.image (side i j))
    (hf : ∀ i, ∀ j ∈ nbrs Δ i, first i j = !first j i)
    (hp : ∀ i, (nbrs Δ i).card = 2 → Finset.univ.image (pr i) = nbrs Δ i ∧ ∀ l : Fin 3,
      Near Δ i {i, pr i 0, side i (pr i 0) l} {i, pr i 1, side i (pr i 1) l.rev})
    (hq : ∀ i, (nbrs Δ i).card = 4 → Finset.univ.image (quad i) = nbrs Δ i ∧
      ∀ p q a c, planarTarget p a = q → planarTarget q c = p →
        Near Δ i {i, quad i p, side i (quad i p) a} {i, quad i q, side i (quad i q) c}) :
    (complex Δ).GermFrame where
  side w x l := pt (side (idx w) (idx x) l)
  isFirst w x := first (idx w) (idx x) = true
  pairNumbering w l := pt (pr (idx w) l)
  quadNumbering w l := pt (quad (idx w) l)
  side_spec w x h := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (isSingularEdge_iff hΔ w x).1 h
    obtain ⟨hinj, hrange⟩ := hs i j (by simp [nbrs, hij, hc])
    simp only [idx_pt]
    refine ⟨pt_injective.comp hinj, fun y => ?_⟩
    rw [isOrderedFace_iff]
    constructor
    · rintro ⟨a, ha, hai, hat⟩
      have h0 : a 0 = i := pt_injective (congrFun ha 0).symm
      have h1 : a 1 = j := pt_injective (congrFun ha 1).symm
      have ea : ![i, j, a 2] = a := by ext l; fin_cases l <;> simp [h0, h1]
      obtain ⟨l, -, hl⟩ := Finset.mem_image.1 ((hrange (a 2)).1 ⟨by rwa [ea], by rwa [ea]⟩)
      exact ⟨l, (congrArg pt hl).trans (congrFun ha 2).symm⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨hi', ht'⟩ := (hrange (side i j l)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      exact ⟨![i, j, side i j l], by ext m; fin_cases m <;> rfl, hi', ht'⟩
  isFirst_spec w x h := by
    obtain ⟨i, j, rfl, rfl, hij, hc⟩ := (isSingularEdge_iff hΔ w x).1 h
    have := hf i j (by simp [nbrs, hij, hc])
    simp [this]
  pair_spec w h := by
    obtain ⟨i, rfl⟩ := exists_pt_of_branches hΔ (w := w) (by omega)
    rw [ncard_branches_pt hΔ] at h
    obtain ⟨hr, hc⟩ := hp i h
    simp only [idx_pt]
    refine ⟨?_, fun l => ?_⟩
    · rw [branches_pt hΔ, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp']
    · simpa [image_triple] using sameCorner_of_near hΔ (hc l)
  quad_spec w h := by
    obtain ⟨i, rfl⟩ := exists_pt_of_branches hΔ (w := w) (by omega)
    rw [ncard_branches_pt hΔ] at h
    obtain ⟨hr, hc⟩ := hq i h
    simp only [idx_pt]
    refine ⟨?_, fun p q a c hpq hqp => ?_⟩
    · rw [branches_pt hΔ, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp']
    · simpa [image_triple] using sameCorner_of_near hΔ (hc p q a c hpq hqp)

end Geometry.SimplicialComplex.TriangleModel
