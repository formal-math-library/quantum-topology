/-
The intersection form of an oriented complex on cochain classes and its naturality.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.IntersectionForm
import Mathlib.Data.Fintype.Perm

/-!
# Naturality of the intersection form

The products are averaged over the listings, so that simplices on which a vertex map has a
repetition do not count and a map which covers each simplex once carries one form to the other.

## Main results

* `SimplicialCochain.intersectionForm_eq_cupSum`: the form as a finite sum.
* `SimplicialCochain.cupSum_coboundary`: coboundaries pair to zero with cocycles.
* `SimplicialCochain.cupSum_pullback`: naturality.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {n : ℕ}

/-- The listings of the `n`-simplices of a finite complex are finitely many. -/
theorem finite_listings (hK : K.faces.Finite) (n : ℕ) :
    {v : Fin (n + 1) → E | K.IsOrderedFace v}.Finite :=
  (Set.Finite.pi fun _ => hK.biUnion fun s _ => s.finite_toSet).subset fun v hv i _ =>
    Set.mem_biUnion hv.2 (by simp)

variable (n) in
/-- The listings of the `n`-simplices. -/
def listings (hK : K.faces.Finite) : Finset (Fin (n + 1) → E) :=
  (finite_listings hK n).toFinset

@[simp]
theorem mem_listings {hK : K.faces.Finite} {v : Fin (n + 1) → E} :
    v ∈ listings n hK ↔ K.IsOrderedFace v :=
  Set.Finite.mem_toFinset _

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The mean over the reorderings, with their signs. -/
def alternation (P : (Fin (n + 1) → E) → ℝ) (v : Fin (n + 1) → E) : ℝ :=
  ((n + 1).factorial : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) * P (v ∘ π)

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
theorem isAlternating_alternation (P : (Fin (n + 1) → E) → ℝ) :
    IsAlternating (alternation P) := fun v σ => by
  rw [alternation, alternation, mul_left_comm, mul_sum (a := ((Equiv.Perm.sign σ : ℤ) : ℝ))]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- A sum weighted by the signs of an orientation sees the mean over reorderings only. -/
theorem sum_alternation (hK : K.faces.Finite) (ω : K.Orientation n)
    (P : (Fin (n + 1) → E) → ℝ) :
    ∑ v ∈ listings n hK, (ω.toFun v : ℝ) * alternation P v =
      ∑ v ∈ listings n hK, (ω.toFun v : ℝ) * P v := by
  have h : ∀ π : Equiv.Perm (Fin (n + 1)),
      ∑ v ∈ listings n hK, (ω.toFun v : ℝ) * (((Equiv.Perm.sign π : ℤ) : ℝ) * P (v ∘ π)) =
        ∑ v ∈ listings n hK, (ω.toFun v : ℝ) * P v := fun π => by
    refine sum_nbij' (· ∘ π) (· ∘ π.symm) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => ?_)
      (fun v _ => ?_) fun v _ => ?_
    · simpa using (isOrderedFace_comp_perm v π).2 (mem_listings.1 hv)
    · simpa using (isOrderedFace_comp_perm v π.symm).2 (mem_listings.1 hv)
    · ext i; simp
    · ext i; simp
    · rw [ω.toFun_comp_perm]
      push_cast
      ring
  simp only [alternation, mul_sum, mul_left_comm _ (((n + 1).factorial : ℝ)⁻¹)]
  rw [sum_comm]
  simp only [← mul_sum, h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    one_mul]

/-- A map that covers each simplex of `K'` once carries weighted sums of alternating functions
over. -/
theorem sum_comp_eq (hK : K.faces.Finite) (hK' : K'.faces.Finite) (c : (Fin (n + 1) → E) → ℤ)
    (c' : (Fin (n + 1) → F) → ℤ) {f : E → F} (hf : ∀ a ∈ K.faces, a.image f ∈ K'.faces)
    (hdeg : ∀ w, K'.IsOrderedFace w →
      ∑ v ∈ (listings n hK).filter (fun v => f ∘ v = w), c v = c' w)
    {A : (Fin (n + 1) → F) → ℝ} (hA : IsAlternating A) :
    ∑ v ∈ listings n hK, (c v : ℝ) * A (f ∘ v) = ∑ w ∈ listings n hK', (c' w : ℝ) * A w := by
  classical
  rw [← sum_filter_of_ne (s := listings n hK) (p := fun v => Function.Injective (f ∘ v))
    fun v _ hne => by_contra fun h => hne (by rw [hA.eq_zero h, mul_zero]),
    ← sum_fiberwise_of_maps_to (g := fun v : Fin (n + 1) → E => f ∘ v) (t := listings n hK')
      fun v hv => mem_listings.2 (isOrderedFace_map hf (mem_listings.1 (mem_filter.1 hv).1)
        (mem_filter.1 hv).2)]
  refine sum_congr rfl fun w hw => ?_
  rw [← hdeg w (mem_listings.1 hw), Int.cast_sum, sum_mul, filter_filter]
  refine sum_congr (filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩) fun v hv => ?_
  · rw [h]
    exact (mem_listings.1 hw).1
  · rw [(mem_filter.1 hv).2]

/-- The sum of the products on the front and back triangles of the 4-simplices. -/
def cupSum (hK : K.faces.Finite) (c : (Fin 5 → E) → ℤ) (φ ψ : (Fin 3 → E) → ℝ) : ℝ :=
  ∑ v ∈ listings 4 hK, (c v : ℝ) * (φ ![v 0, v 1, v 2] * ψ ![v 2, v 3, v 4])

theorem cupSum_add_left (hK : K.faces.Finite) (c : (Fin 5 → E) → ℤ) (φ φ' ψ : (Fin 3 → E) → ℝ) :
    cupSum hK c (φ + φ') ψ = cupSum hK c φ ψ + cupSum hK c φ' ψ := by
  simp [cupSum, add_mul, mul_add, sum_add_distrib]

theorem cupSum_add_right (hK : K.faces.Finite) (c : (Fin 5 → E) → ℤ)
    (φ ψ ψ' : (Fin 3 → E) → ℝ) :
    cupSum hK c φ (ψ + ψ') = cupSum hK c φ ψ + cupSum hK c φ ψ' := by
  simp [cupSum, mul_add, sum_add_distrib]

/-- The intersection form is the sum of the products, over 120. -/
theorem intersectionForm_eq_cupSum (hK : K.faces.Finite) (ω : K.Orientation 4)
    (φ : K.relativeTwoCocycles) :
    ω.intersectionForm φ = (120 : ℝ)⁻¹ * cupSum hK ω.toFun φ.1 φ.1 := by
  have : Fintype {v : Fin 5 → E // K.IsOrderedFace v} := (finite_listings hK 4).fintype
  simp only [Orientation.intersectionForm, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.compl₁₂_apply, LinearMap.smul_apply, Submodule.coe_subtype, smul_eq_mul,
    finsum_eq_sum_of_fintype, LinearMap.coe_sum, Finset.sum_apply, cupAt, LinearMap.coe_proj,
    Function.eval, LinearMap.mul_apply', cupSum]
  rw [sum_subtype (listings 4 hK) (fun v => mem_listings)]

/-- The relative cocycles are those of the pair of the complex and its boundary. -/
theorem relativeTwoCocycles_eq (K : SimplicialComplex ℝ E) :
    K.relativeTwoCocycles = cocycles K (K.boundary 4) 2 := by
  ext φ
  exact ⟨fun ⟨h, h', h'', h'''⟩ => ⟨⟨h'', h, h'⟩, h'''⟩,
    fun ⟨⟨h'', h, h'⟩, h'''⟩ => ⟨h, h', h'', h'''⟩⟩

/-- A sum of signs over a free or inner facet: functions of the facet that vanish on the boundary
add up to zero. -/
theorem sum_tail (hK : K.faces.Finite) (ω : K.Orientation (n + 1))
    (f : (Fin (n + 1) → E) → ℝ) (hf : ∀ g, (K.boundary (n + 1)).IsOrderedFace g → f g = 0) :
    ∑ v ∈ listings (n + 1) hK, (ω.toFun v : ℝ) * f (Fin.tail v) = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun v : Fin (n + 2) → E => Fin.tail v)
    (fun v hv => mem_image_of_mem Fin.tail hv)]
  refine sum_eq_zero fun g hg => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
  set g := Fin.tail v
  rw [mem_listings] at hv
  rw [sum_congr rfl fun x hx => show (ω.toFun x : ℝ) * f (Fin.tail x) = (ω.toFun x : ℝ) * f g by
    rw [(mem_filter.1 hx).2], ← sum_mul]
  have hgi : Function.Injective g := hv.1.comp (Fin.succ_injective _)
  have hgK : K.IsOrderedFace g := isOrderedFace_comp hv (Fin.succ_injective _)
  have hopp : ∀ x y, K.IsOrderedFace x → K.IsOrderedFace y → x ≠ y → Fin.tail x = g →
      Fin.tail y = g → ω.toFun x = -ω.toFun y := fun x y hx hy hxy ex ey => by
    obtain ⟨a, rfl⟩ : ∃ a, x = Fin.cons a g := ⟨x 0, by rw [← ex, Fin.cons_self_tail]⟩
    obtain ⟨a', rfl⟩ : ∃ a, y = Fin.cons a g := ⟨y 0, by rw [← ey, Fin.cons_self_tail]⟩
    exact ω.opposite _ _ g (fun e => hxy (by rw [e])) hgK.2 hx hy
  by_cases hother : ∃ w, K.IsOrderedFace w ∧ w ≠ v ∧ Fin.tail w = g
  · obtain ⟨w, hw, hwv, hwg⟩ := hother
    have hfib : (listings (n + 1) hK).filter (fun x => Fin.tail x = g) = {v, w} := by
      ext x
      simp only [mem_filter, mem_listings, mem_insert, mem_singleton]
      refine ⟨fun ⟨hx, hxg⟩ => ?_, fun h => by
        rcases h with rfl | rfl <;> [exact ⟨hv, rfl⟩; exact ⟨hw, hwg⟩]⟩
      by_contra hne
      push Not at hne
      have e1 := hopp v w hv hw hwv.symm rfl hwg
      have e2 := hopp x v hx hv hne.1 hxg rfl
      have e3 := hopp x w hx hw hne.2 hxg hwg
      rcases ω.toFun_eq_one_or v hv with h | h <;> omega
    rw [hfib, sum_pair hwv.symm, hopp v w hv hw hwv.symm rfl hwg]
    simp
  · rw [hf g, mul_zero]
    refine ⟨hgi, hgK.2, univ.image g, hgK.2, Subset.rfl,
      by rw [card_image_of_injective _ hgi]; simp, univ.image v,
      ⟨hv.2, fun z hz => ?_, by rw [card_image_of_injective _ hv.1]; simp⟩, ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      exact mem_image_of_mem v (mem_univ i.succ)
    · rintro y ⟨hy, hgy, hyc⟩
      obtain ⟨a, ha⟩ := card_eq_one.1 (show (y \ univ.image g).card = 1 by
        rw [card_sdiff_of_subset hgy, hyc, card_image_of_injective _ hgi]; simp)
      have hy' : y = insert a (univ.image g) := by
        rw [← sdiff_union_of_subset hgy, ha, insert_eq]
      have ha' : a ∉ univ.image g := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2
      have himg : univ.image (Fin.cons a g : Fin (n + 2) → E) = y := by
        rw [hy']; ext z; simp [Fin.exists_fin_succ, eq_comm]
      have hface : K.IsOrderedFace (Fin.cons a g : Fin (n + 2) → E) :=
        ⟨Fin.cons_injective_iff.2 ⟨by simpa using ha', hgi⟩, himg.symm ▸ hy⟩
      rw [← himg, not_not.1 fun h => hother ⟨_, hface, h, Fin.tail_cons _ _⟩]

/-- Functions of a face with one vertex omitted that vanish on the boundary add up to zero. -/
theorem sum_omit (hK : K.faces.Finite) (ω : K.Orientation (n + 1)) (j : Fin (n + 2))
    (f : (Fin (n + 1) → E) → ℝ) (hf : ∀ g, (K.boundary (n + 1)).IsOrderedFace g → f g = 0) :
    ∑ v ∈ listings (n + 1) hK, (ω.toFun v : ℝ) * f (v ∘ j.succAbove) = 0 := by
  have h0 := sum_tail hK ω (fun g => ((-1 : ℝ) ^ (j : ℕ)) * f g) fun g hg => by
    rw [hf g hg, mul_zero]
  refine Eq.trans ?_ h0
  refine sum_nbij' (· ∘ j.cycleRange.symm) (· ∘ j.cycleRange) (fun v hv => ?_) (fun v hv => ?_)
    (fun v _ => ?_) (fun v _ => ?_) fun v _ => ?_
  · simpa using (isOrderedFace_comp_perm v j.cycleRange.symm).2 (mem_listings.1 hv)
  · simpa using (isOrderedFace_comp_perm v j.cycleRange).2 (mem_listings.1 hv)
  · ext i; simp
  · ext i; simp
  · have e : Fin.tail (v ∘ ⇑j.cycleRange.symm) = v ∘ j.succAbove :=
      funext fun i => by simp [Fin.tail, Fin.cycleRange_symm_succ]
    rw [e, ω.toFun_comp_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
    rcases Nat.even_or_odd (j : ℕ) with hj | hj <;> simp [hj.neg_one_pow]

/-- The products commute up to reversing the listings, which has sign one. -/
theorem cupSum_comm (hK : K.faces.Finite) (ω : K.Orientation 4) {φ ψ : (Fin 3 → E) → ℝ}
    (hφ : IsAlternating φ) (hψ : IsAlternating ψ) :
    cupSum hK ω.toFun φ ψ = cupSum hK ω.toFun ψ φ := by
  refine sum_nbij' (· ∘ Fin.revPerm) (· ∘ Fin.revPerm) (fun v hv => ?_) (fun v hv => ?_)
    (fun v _ => ?_) (fun v _ => ?_) fun v _ => ?_
  · simpa using (isOrderedFace_comp_perm v Fin.revPerm).2 (mem_listings.1 hv)
  · simpa using (isOrderedFace_comp_perm v Fin.revPerm).2 (mem_listings.1 hv)
  · ext i; simp
  · ext i; simp
  · have h : ∀ {χ : (Fin 3 → E) → ℝ}, IsAlternating χ → ∀ x y z : E, χ ![z, y, x] = -χ ![x, y, z] :=
      fun {χ} hχ x y z => by
        rw [show (![z, y, x] : Fin 3 → E) = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 2 by
          funext i; fin_cases i <;> rfl, hχ]
        simp
    rw [ω.toFun_comp_perm, show Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 5)) = 1 by
      decide +kernel]
    simp only [Function.comp_apply, Fin.revPerm_apply, Units.val_one, one_mul]
    show _ * (φ ![v 0, v 1, v 2] * ψ ![v 2, v 3, v 4]) =
      _ * (ψ ![v 4, v 3, v 2] * φ ![v 2, v 1, v 0])
    rw [h hψ, h hφ]
    ring

/-- Coboundaries pair to zero with cocycles of the pair. -/
theorem cupSum_coboundary (hK : K.faces.Finite) (ω : K.Orientation 4) {d b : (Fin 3 → E) → ℝ}
    {L : SimplicialComplex ℝ E} (hd : d ∈ coboundaries K L 1)
    (hb : b ∈ cocycles K (K.boundary 4) 2) :
    cupSum hK ω.toFun d b = 0 := by
  obtain ⟨ψ, -, hψ⟩ := hd
  have hom : ∀ (j : Fin 5) (p q : Fin 4), ∑ v ∈ listings 4 hK, (ω.toFun v : ℝ) *
      (ψ ![v (j.succAbove p), v (j.succAbove q)] *
        b ![v (j.succAbove 1), v (j.succAbove 2), v (j.succAbove 3)]) = 0 := fun j p q =>
    sum_omit hK ω j (fun g => ψ ![g p, g q] * b ![g 1, g 2, g 3]) fun g hg => by
      refine mul_eq_zero_of_right _ (hb.1.2.2 _ ?_)
      convert isOrderedFace_comp hg (Fin.succ_injective 3) using 1
      funext i; fin_cases i <;> rfl
  have h0 := hom 0 0 1
  have h1 := hom 1 0 1
  have h2 := hom 2 0 1
  have h3 := hom 3 0 1
  have h4 := hom 4 0 1
  simp only [show (0 : Fin 5).succAbove = ![1, 2, 3, 4] by decide,
    show (1 : Fin 5).succAbove = ![0, 2, 3, 4] by decide,
    show (2 : Fin 5).succAbove = ![0, 1, 3, 4] by decide,
    show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide,
    show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide, Matrix.cons_val] at h0 h1 h2 h3 h4
  have hexp : ∀ v ∈ listings 4 hK,
      (ω.toFun v : ℝ) * (d ![v 0, v 1, v 2] * b ![v 2, v 3, v 4]) =
        (ω.toFun v : ℝ) * (ψ ![v 1, v 2] * b ![v 2, v 3, v 4]) -
        (ω.toFun v : ℝ) * (ψ ![v 0, v 2] * b ![v 2, v 3, v 4]) +
        ((ω.toFun v : ℝ) * (ψ ![v 0, v 1] * b ![v 1, v 3, v 4]) -
         (ω.toFun v : ℝ) * (ψ ![v 0, v 1] * b ![v 1, v 2, v 4]) +
         (ω.toFun v : ℝ) * (ψ ![v 0, v 1] * b ![v 1, v 2, v 3])) := by
    intro v hv
    rw [mem_listings] at hv
    have hv3 : K.IsOrderedFace ![v 0, v 1, v 2] := by
      convert isOrderedFace_comp hv (e := (![0, 1, 2] : Fin 3 → Fin 5)) (by decide) using 1
      funext i; fin_cases i <;> rfl
    have hc := hb.2 _ (isOrderedFace_comp hv (Fin.succ_injective 4))
    rw [coboundary_apply, Fin.sum_univ_four,
      show (v ∘ Fin.succ) ∘ (0 : Fin 4).succAbove = ![v 2, v 3, v 4] by
        funext i; fin_cases i <;> rfl,
      show (v ∘ Fin.succ) ∘ (1 : Fin 4).succAbove = ![v 1, v 3, v 4] by
        funext i; fin_cases i <;> rfl,
      show (v ∘ Fin.succ) ∘ (2 : Fin 4).succAbove = ![v 1, v 2, v 4] by
        funext i; fin_cases i <;> rfl,
      show (v ∘ Fin.succ) ∘ (3 : Fin 4).succAbove = ![v 1, v 2, v 3] by
        funext i; fin_cases i <;> rfl] at hc
    norm_num at hc
    rw [hψ _ hv3, coboundary_apply, Fin.sum_univ_three,
      show ![v 0, v 1, v 2] ∘ (0 : Fin 3).succAbove = ![v 1, v 2] by
        funext i; fin_cases i <;> rfl,
      show ![v 0, v 1, v 2] ∘ (1 : Fin 3).succAbove = ![v 0, v 2] by
        funext i; fin_cases i <;> rfl,
      show ![v 0, v 1, v 2] ∘ (2 : Fin 3).succAbove = ![v 0, v 1] by
        funext i; fin_cases i <;> rfl,
      show b ![v 2, v 3, v 4] = b ![v 1, v 3, v 4] - b ![v 1, v 2, v 4] + b ![v 1, v 2, v 3] by
        linarith]
    norm_num
    ring
  rw [cupSum, sum_congr rfl hexp]
  simp only [sum_add_distrib, sum_sub_distrib]
  linarith

/-- Naturality: a map of pairs that covers each 4-simplex once keeps the products. -/
theorem cupSum_pullback (hK : K.faces.Finite) (hK' : K'.faces.Finite) (ω : K.Orientation 4)
    (ω' : K'.Orientation 4) {f : E → F} (hf : ∀ a ∈ K.faces, a.image f ∈ K'.faces)
    (hdeg : ∀ w, K'.IsOrderedFace w →
      ∑ v ∈ (listings 4 hK).filter (fun v => f ∘ v = w), ω.toFun v = ω'.toFun w)
    (φ ψ : (Fin 3 → F) → ℝ) :
    cupSum hK ω.toFun (pullback K f 2 φ) (pullback K f 2 ψ) = cupSum hK' ω'.toFun φ ψ := by
  let P : (Fin 5 → F) → ℝ := fun w => φ ![w 0, w 1, w 2] * ψ ![w 2, w 3, w 4]
  have e : ∀ v ∈ listings 4 hK,
      pullback K f 2 φ ![v 0, v 1, v 2] * pullback K f 2 ψ ![v 2, v 3, v 4] = P (f ∘ v) := by
    intro v hv
    rw [mem_listings] at hv
    have e1 : (![v 0, v 1, v 2] : Fin 3 → E) = v ∘ ![0, 1, 2] := by
      funext i; fin_cases i <;> rfl
    have e2 : (![v 2, v 3, v 4] : Fin 3 → E) = v ∘ ![2, 3, 4] := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2, pullback_apply (isOrderedFace_comp hv (by decide)),
      pullback_apply (isOrderedFace_comp hv (by decide))]
    congr 2 <;> funext i <;> fin_cases i <;> rfl
  rw [cupSum, sum_congr rfl fun v hv => by rw [e v hv], ← sum_alternation hK ω fun v => P (f ∘ v)]
  have ha : ∀ v : Fin 5 → E, alternation (fun v => P (f ∘ v)) v = alternation P (f ∘ v) :=
    fun _ => rfl
  simp only [ha]
  rw [sum_comp_eq hK hK' ω.toFun ω'.toFun hf hdeg (isAlternating_alternation P), sum_alternation]
  rfl

end SimplicialCochain
