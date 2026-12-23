/-
Layouts moved by face maps and relabellings, and the equally spaced points of the edges.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily

/-!
# Moved layouts and standard points

A layout of arcs moved by a face map which increases along the sides, or by a relabelling of the
corners, is a layout.  For given numbers of points on the edges the standard points are equally
spaced.

## Main definitions

* `NormalSurface.spacedPoints`: the equally spaced points.

## Main results

* `NormalSurface.IsArcLayout.image_relabel`: the moved layout.
* `NormalSurface.encard_spacedPoints_inter_edgeOf`: the standard points on an edge.
-/

open Set

namespace NormalSurface

variable {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}

/-- A corner arc moved by a face map and a relabelling. -/
theorem IsCornerArc.image_relabel (h : IsCornerArc a b A)
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hψ : IsFaceMap a ψ)
    (σ : Equiv.Perm (Fin 4)) : IsCornerArc (σ a) (σ b) (permPoint σ '' (ψ '' A)) := by
  obtain ⟨hba, χ, c, hχ, hcb, hci, rfl⟩ := h
  have hmem : ∀ y ∈ faceSet (σ a), (permPoint σ).symm y ∈ faceSet a := fun y hy => by
    rwa [← permPoint_mem_faceSet_iff σ _ a, Homeomorph.apply_symm_apply]
  refine ⟨σ.injective.ne hba, fun y => permPoint σ (ψ (χ ((permPoint σ).symm y))), c ∘ σ.symm,
    ⟨?_, ⟨fun y hy => ?_, fun y hy z hz hyz => ?_, fun y hy => ?_⟩, fun y hy i => ?_⟩,
    by simpa using hcb, fun i hia hib => ?_, ?_⟩
  · exact (permPoint σ).continuous.comp_continuousOn ((hψ.continuousOn.comp hχ.continuousOn
      hχ.bijOn.mapsTo).comp (permPoint σ).symm.continuous.continuousOn hmem)
  · exact (permPoint_mem_faceSet_iff σ _ a).2
      (hψ.bijOn.mapsTo (hχ.bijOn.mapsTo (hmem y hy)))
  · exact (permPoint σ).symm.injective (hχ.bijOn.injOn (hmem y hy) (hmem z hz)
      (hψ.bijOn.injOn (hχ.bijOn.mapsTo (hmem y hy)) (hχ.bijOn.mapsTo (hmem z hz))
        ((permPoint σ).injective hyz)))
  · obtain ⟨x, hx, hxy⟩ := (hψ.bijOn.comp hχ.bijOn).surjOn (hmem y hy)
    refine ⟨permPoint σ x, (permPoint_mem_faceSet_iff σ x a).2 hx, ?_⟩
    show permPoint σ (ψ (χ ((permPoint σ).symm (permPoint σ x)))) = y
    rw [Homeomorph.symm_apply_apply, show ψ (χ x) = _ from hxy, Homeomorph.apply_symm_apply]
  · obtain ⟨j, rfl⟩ := σ.surjective i
    show (permPoint σ _ : Fin 4 → ℝ) (σ j) = 0 ↔ _
    rw [permPoint_apply, hψ.apply_eq_zero_iff _ (hχ.bijOn.mapsTo (hmem y hy)),
      hχ.apply_eq_zero_iff _ (hmem y hy)]
    conv_rhs => rw [← (permPoint σ).apply_symm_apply y, permPoint_apply]
  · obtain ⟨j, rfl⟩ := σ.surjective i
    simpa using hci j (fun e => hia (by rw [e])) fun e => hib (by rw [e])
  · have hval : ∀ x, affineValue (c ∘ σ.symm) (permPoint σ x) = affineValue c x := fun x =>
      (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [permPoint_apply, Function.comp_apply, σ.symm_apply_apply])
    have hpre : faceSet (σ a) ∩ {y | affineValue (c ∘ σ.symm) y = 0} =
        permPoint σ '' (faceSet a ∩ {x | affineValue c x = 0}) := by
      ext y
      obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
      rw [(permPoint σ).injective.mem_set_image, mem_inter_iff, mem_inter_iff,
        permPoint_mem_faceSet_iff, mem_ofPred_eq, mem_ofPred_eq, hval]
    rw [hpre, image_image, image_image, image_image]
    simp only [Homeomorph.symm_apply_apply]

variable {n : Fin 4 → ℕ} {L : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}

/-- **A layout moved by a face map and a relabelling.** -/
theorem IsArcLayout.image_relabel (h : IsArcLayout a n L)
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hψ : IsFaceMap a ψ)
    (hmono : ∀ b c, b ≠ a → c ≠ a → c ≠ b → ∀ x ∈ edgeOf b c, ∀ y ∈ edgeOf b c,
      (x : Fin 4 → ℝ) c < (y : Fin 4 → ℝ) c → (ψ x : Fin 4 → ℝ) c < (ψ y : Fin 4 → ℝ) c)
    (σ : Equiv.Perm (Fin 4)) :
    IsArcLayout (σ a) (fun b => n (σ.symm b))
        (fun b i => permPoint σ '' (ψ '' L (σ.symm b) i)) ∧
      layoutUnion (fun b => n (σ.symm b)) (fun b i => permPoint σ '' (ψ '' L (σ.symm b) i)) =
        permPoint σ '' (ψ '' layoutUnion n L) := by
  refine ⟨⟨fun b i hi => ?_, fun b i hi b' i' hi' hne => ?_,
    fun b c hca hcb i j hij hj u hu v hv => ?_⟩, ?_⟩
  · have := (h.isCornerArc (σ.symm b) i hi).image_relabel hψ σ
    rwa [σ.apply_symm_apply] at this
  · refine disjoint_image_of_injective (permPoint σ).injective ?_
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rw [hψ.bijOn.injOn ((h.isCornerArc _ i' hi').subset_faceSet hq)
      ((h.isCornerArc _ i hi).subset_faceSet hp) hqp] at hq
    exact Set.disjoint_left.1 (h.disjoint _ i hi _ i' hi' fun e => hne (by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rw [σ.symm.injective e₁, e₂])) hp hq
  · obtain ⟨b, rfl⟩ := σ.surjective b
    obtain ⟨c, rfl⟩ := σ.surjective c
    simp only [σ.symm_apply_apply] at hj hu hv
    obtain ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hue⟩ := hu
    obtain ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hve⟩ := hv
    have hca' : c ≠ a := fun e => hca (by rw [e])
    have hcb' : c ≠ b := fun e => hcb (by rw [e])
    rw [permPoint_mem_edgeOf_iff,
      hψ.mem_edgeOf_iff ((h.isCornerArc b i (hij.trans hj)).subset_faceSet hp)] at hue
    rw [permPoint_mem_edgeOf_iff,
      hψ.mem_edgeOf_iff ((h.isCornerArc b j hj).subset_faceSet hq)] at hve
    rw [permPoint_apply, permPoint_apply]
    exact hmono b c (h.isCornerArc b j hj).1 hca' hcb' p hue q hve
      (h.ordered b c hca' hcb' i j hij hj p ⟨hp, hue⟩ q ⟨hq, hve⟩)
  · simp only [layoutUnion, image_iUnion]
    exact σ.symm.surjective.iUnion_comp fun b => ⋃ i, ⋃ (_ : i < n b), permPoint σ '' (ψ '' L b i)

/-- For each ordered pair `b c`, the points of the edge with the positions `(i + 1) / (N b c + 1)`
from `b`, `i < N b c`. -/
def spacedPoints (N : Fin 4 → Fin 4 → ℕ) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∃ b c, b ≠ c ∧ y ∈ edgeOf b c ∧
    ∃ i < N b c, (y : Fin 4 → ℝ) c = ((i : ℝ) + 1) / ((N b c : ℝ) + 1)}

variable {N : Fin 4 → Fin 4 → ℕ}

/-- The positions of the standard points are inside the interval. -/
theorem spaced_mem_Ioo {m i : ℕ} (hi : i < m) :
    ((i : ℝ) + 1) / ((m : ℝ) + 1) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ hi

/-- The standard points are not vertices. -/
theorem cornerPoint_notMem_spacedPoints (v : Fin 4) : cornerPoint v ∉ spacedPoints N := by
  rintro ⟨b, c, -, -, i, hi, h⟩
  have hm := spaced_mem_Ioo hi
  rw [← h, cornerPoint_apply] at hm
  rcases eq_or_ne c v with rfl | hcv
  · rw [Pi.single_eq_same] at hm
    exact hm.2.false
  · rw [Pi.single_eq_of_ne hcv] at hm
    exact hm.1.false

/-- **The standard points on an edge.** -/
theorem encard_spacedPoints_inter_edgeOf (hN : ∀ b c, b ≠ c → N b c = N c b) {b c : Fin 4}
    (hbc : b ≠ c) : (spacedPoints N ∩ edgeOf b c).encard = (N b c : ℕ∞) := by
  have hset : edgePositions (spacedPoints N) b c =
      range fun i : Fin (N b c) => ((i : ℝ) + 1) / ((N b c : ℝ) + 1) := by
    ext u
    constructor
    · rintro ⟨y, ⟨⟨p, q, hpq, hy, i, hi, hyq⟩, hye⟩, rfl⟩
      have hm := spaced_mem_Ioo hi
      rw [← hyq] at hm
      have hsum := add_eq_one_of_mem_edgeOf hpq hy
      have hp : p = b ∨ p = c := or_iff_not_and_not.2 fun e => by linarith [hye p e.1 e.2, hm.2]
      have hq : q = b ∨ q = c := or_iff_not_and_not.2 fun e => hm.1.ne' (hye q e.1 e.2)
      rcases hp with rfl | rfl
      · rcases hq with rfl | rfl
        · exact absurd rfl hpq
        · exact ⟨⟨i, hi⟩, hyq.symm⟩
      · rcases hq with rfl | rfl
        · rw [hN p q hpq] at hi hyq
          refine ⟨⟨N q p - 1 - i, by omega⟩, ?_⟩
          have hsub : ((N q p - 1 - i : ℕ) : ℝ) = (N q p : ℝ) - 1 - i := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            norm_num
          show (((N q p - 1 - i : ℕ) : ℝ) + 1) / ((N q p : ℝ) + 1) = (y : Fin 4 → ℝ) p
          rw [hsub, eq_sub_of_add_eq hsum, hyq]
          field_simp
          ring
        · exact absurd rfl hpq
    · rintro ⟨i, rfl⟩
      have hm := spaced_mem_Ioo i.2
      refine ⟨edgePoint c b _ hm.1.le hm.2.le, ?_, edgePoint_apply_left hbc.symm _ _ _⟩
      have hmem : edgePoint c b _ hm.1.le hm.2.le ∈ edgeOf b c :=
        edgeOf_comm c b ▸ edgePoint_mem _ _ _ _ _
      exact ⟨⟨b, c, hbc, hmem, i, i.2, edgePoint_apply_left hbc.symm _ _ _⟩, hmem⟩
  have hinj : Function.Injective fun i : Fin (N b c) => ((i : ℝ) + 1) / ((N b c : ℝ) + 1) :=
    fun i j e => by
      have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 :=
        (div_left_inj' (by positivity : ((N b c : ℝ) + 1) ≠ 0)).1 e
      exact Fin.ext (by exact_mod_cast (add_right_cancel h1 : (i : ℝ) = (j : ℝ)))
  rw [← encard_edgePositions _ hbc, hset, ← image_univ, hinj.injOn.encard_image, encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- The standard points on a relabelled edge. -/
theorem permPoint_mem_spacedPoints_iff {N' : Fin 4 → Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    {b c : Fin 4} (hN' : N' (σ b) (σ c) = N b c)
    (hs : ∀ p q, p ≠ q → N p q = N q p) (hs' : ∀ p q, p ≠ q → N' p q = N' q p)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ edgeOf b c) :
    permPoint σ x ∈ spacedPoints N' ↔ x ∈ spacedPoints N := by
  have hkey : ∀ (M M' : Fin 4 → Fin 4 → ℕ) (ρ : Equiv.Perm (Fin 4)) (z : stdSimplex ℝ (Fin 4))
      (p q : Fin 4), z ∈ edgeOf p q → M' (ρ p) (ρ q) = M p q → M' (ρ q) (ρ p) = M q p →
      z ∈ spacedPoints M → permPoint ρ z ∈ spacedPoints M' := by
    rintro M M' ρ z p q hz he he' ⟨p₀, q₀, hpq₀, hz₀, i, hi, hzq⟩
    have hm := spaced_mem_Ioo hi
    rw [← hzq] at hm
    have hsum := add_eq_one_of_mem_edgeOf hpq₀ hz₀
    have hp : p₀ = p ∨ p₀ = q := or_iff_not_and_not.2 fun e => by linarith [hz p₀ e.1 e.2, hm.2]
    have hq : q₀ = p ∨ q₀ = q := or_iff_not_and_not.2 fun e => hm.1.ne' (hz q₀ e.1 e.2)
    have hMe : M' (ρ p₀) (ρ q₀) = M p₀ q₀ := by
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      exacts [absurd rfl hpq₀, he, he', absurd rfl hpq₀]
    refine ⟨ρ p₀, ρ q₀, ρ.injective.ne hpq₀, (permPoint_mem_edgeOf_iff ρ z p₀ q₀).2 hz₀, i,
      ?_, ?_⟩
    · rw [hMe]
      exact hi
    · rw [permPoint_apply, hMe]
      exact hzq
  have hN'' : N' (σ c) (σ b) = N c b := by
    by_cases hbc : b = c
    · subst hbc
      exact hN'
    · rw [hs' _ _ (σ.injective.ne (Ne.symm hbc)), hs _ _ (Ne.symm hbc), hN']
  refine ⟨fun h => ?_, hkey N N' σ x b c hx hN' hN''⟩
  have h1 := hkey N' N σ⁻¹ (permPoint σ x) (σ b) (σ c) ((permPoint_mem_edgeOf_iff σ x b c).2 hx)
    (by simpa using hN'.symm) (by simpa using hN''.symm) h
  rwa [permPoint_inv, Homeomorph.symm_apply_apply] at h1

end NormalSurface
