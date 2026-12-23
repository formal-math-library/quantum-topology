/-
The translations of the squares of a two-coloured graph of faces.
-/
import Canon.Lemmas.Manifold3.ColourCover.Algebra

/-!
# The torus of a square

In the extension of the reflection group of a two-coloured graph of faces the two translations
along the pairs of opposite faces of a square span a free abelian subgroup of rank two, the group
of the torus over the square. It is normal in the group of the square and contains all squares of
its elements. Multiplying by one of the four reflections moves any conjugator into the colour
kernel, so a free abelian subgroup of rank two is conjugate into the acting group, or within the
colour kernel to one whose squares lie in the group of such a torus.

## Main results

* `Manifold3.IsMedialGraph.nonempty_translations_mulEquiv`
* `Manifold3.IsMedialGraph.sq_mem_translations`
* `Manifold3.IsMedialGraph.exists_ker_mul_eq`
* `Manifold3.IsMedialGraph.exists_conj_le_range_or_torus`
-/

open CoxeterExtension SemidirectProduct SimpleGraph

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3

/-- Two commuting elements without a relation span a free abelian group of rank two. -/
private theorem nonempty_mulEquiv_closure_pair {Y : Type*} [Group Y] {T U : Y} (hc : Commute T U)
    (hind : ∀ i j : ℤ, T ^ i * U ^ j = 1 → i = 0 ∧ j = 0) :
    Nonempty (Subgroup.closure ({T, U} : Set Y) ≃* Multiplicative (ℤ × ℤ)) := by
  let f : Multiplicative (ℤ × ℤ) →* Y :=
    { toFun := fun p => T ^ p.toAdd.1 * U ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p q => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add T, zpow_add U]
        simp only [mul_assoc, (hc.zpow_zpow q.toAdd.1 p.toAdd.2).left_comm] }
  have hinj : Function.Injective f := (injective_iff_map_eq_one f).2 fun p hp => by
    obtain ⟨h1, h2⟩ := hind _ _ hp
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  have hrange : f.range = Subgroup.closure {T, U} := by
    refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨p, rfl⟩
      have hT : T ∈ Subgroup.closure {T, U} := Subgroup.subset_closure (Set.mem_insert _ _)
      have hU : U ∈ Subgroup.closure {T, U} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem T (Set.mem_singleton U))
      exact mul_mem (zpow_mem hT p.toAdd.1) (zpow_mem hU p.toAdd.2)
    · rintro _ (rfl | rfl)
      · exact ⟨.ofAdd (1, 0), by simp [f]⟩
      · exact ⟨.ofAdd (0, 1), by simp [f]⟩
  exact ⟨((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

namespace IsMedialGraph

variable {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {κ : F → Bool}
  (hM : IsMedialGraph G D κ) {a c v v' : F} (hs : IsMedialSquare D κ a c v v')
include hs

/-- The two translations of a square commute. -/
theorem commute_translations :
    Commute (gen hM.invariant a * gen hM.invariant c)
      (gen hM.invariant v * gen hM.invariant v') :=
  ((commute_gen _ hs.adj_left_left).mul_right (commute_gen _ hs.adj_left_right)).mul_left
    ((commute_gen _ hs.adj_right_left).mul_right (commute_gen _ hs.adj_right_right))

/-- Powers of the two translations of a square have no relation. -/
theorem translations_independent {i j : ℤ}
    (h : (gen hM.invariant a * gen hM.invariant c) ^ i *
      (gen hM.invariant v * gen hM.invariant v') ^ j = 1) : i = 0 ∧ j = 0 := by
  have key : ∀ {p q r t : F}, p ≠ q → ¬ D.Adj p q → κ r ≠ κ p → κ t ≠ κ p → κ q = κ p →
      ∀ {m n : ℤ}, (gen hM.invariant p * gen hM.invariant q) ^ m *
        (gen hM.invariant r * gen hM.invariant t) ^ n = 1 → m = 0 := by
    intro p q r t hpq hadj hr ht hq m n hmn
    rw [gen, gen, gen, gen, ← map_mul, ← map_mul, ← map_zpow, ← map_zpow, ← map_mul,
      ← map_one (SemidirectProduct.inl (φ := autHom hM.invariant)), inl_inj] at hmn
    have e := congrArg (D.coxeterRetraction {p, q}) hmn
    have hr' : r ∉ ({p, q} : Set F) := by
      rintro (rfl | rfl)
      exacts [hr rfl, hr hq]
    have ht' : t ∉ ({p, q} : Set F) := by
      rintro (rfl | rfl)
      exacts [ht rfl, ht hq]
    rw [map_mul, map_zpow, map_zpow, map_mul, map_mul,
      D.coxeterRetraction_simple_of_mem (Set.mem_insert p _),
      D.coxeterRetraction_simple_of_mem (Set.mem_insert_of_mem p (Set.mem_singleton q)),
      D.coxeterRetraction_simple_of_notMem hr', D.coxeterRetraction_simple_of_notMem ht',
      mul_one, one_zpow, mul_one, map_one] at e
    by_contra hm
    refine not_isOfFinOrder_gen_mul_gen hM.invariant hpq hadj
      (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, ?_⟩)
    rw [gen, gen, ← map_mul, ← map_zpow, e, map_one]
  refine ⟨key hs.plain_ne (hM.not_adj_of_colour_eq (hs.plain_left.trans hs.plain_right.symm))
    (by simp [hs.plain_left, hs.shaded_left]) (by simp [hs.plain_left, hs.shaded_right])
    (hs.plain_right.trans hs.plain_left.symm) h, ?_⟩
  refine key hs.shaded_ne (hM.not_adj_of_colour_eq (hs.shaded_left.trans hs.shaded_right.symm))
    (by simp [hs.plain_left, hs.shaded_left]) (by simp [hs.plain_right, hs.shaded_left])
    (hs.shaded_right.trans hs.shaded_left.symm)
    (((hM.commute_translations hs).symm.zpow_zpow j i).eq.trans h)

/-- The two translations of a square span a free abelian group of rank two. -/
theorem nonempty_translations_mulEquiv :
    Nonempty (Subgroup.closure ({gen hM.invariant a * gen hM.invariant c,
      gen hM.invariant v * gen hM.invariant v'} : Set (Ext hM.invariant)) ≃*
        Multiplicative (ℤ × ℤ)) := by
  exact nonempty_mulEquiv_closure_pair (hM.commute_translations hs)
    fun i j h => hM.translations_independent hs h

/-- A reflection of a square normalises the group of the two translations. -/
theorem gen_mem_normalizer_translations {p : F} (hp : p ∈ ({a, c, v, v'} : Set F)) :
    gen hM.invariant p ∈ Subgroup.normalizer ((Subgroup.closure
      ({gen hM.invariant a * gen hM.invariant c, gen hM.invariant v * gen hM.invariant v'} :
        Set (Ext hM.invariant))) : Set (Ext hM.invariant)) := by
  set g := gen hM.invariant with hg
  set K := Subgroup.closure ({g a * g c, g v * g v'} : Set (Ext hM.invariant))
  have hT : g a * g c ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hU : g v * g v' ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hinv : ∀ {x y : F}, g x * g y ∈ K → g y * g x ∈ K := fun h => by
    simpa [hg] using inv_mem h
  have hfix : ∀ {x y : F}, g x * g y ∈ K → Commute (g p) (g x) → Commute (g p) (g y) →
      g p * (g x * g y) * g p ∈ K := fun {x y} h hx hy => by
    rw [(hx.mul_right hy).eq, mul_assoc, gen_mul_self, mul_one]
    exact h
  have hflip : ∀ {x y : F}, g x * g y ∈ K → p = x ∨ p = y → g p * (g x * g y) * g p ∈ K := by
    rintro x y h (rfl | rfl)
    · rw [← mul_assoc, gen_mul_self, one_mul]
      exact hinv h
    · rw [← mul_assoc, mul_assoc _ (g p) (g p), gen_mul_self, mul_one]
      exact hinv h
  have hgen : g p * (g a * g c) * g p ∈ K ∧ g p * (g v * g v') * g p ∈ K := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨hflip hT (Or.inl rfl),
        hfix hU (commute_gen _ hs.adj_left_left) (commute_gen _ hs.adj_left_right)⟩
    · exact ⟨hflip hT (Or.inr rfl),
        hfix hU (commute_gen _ hs.adj_right_left) (commute_gen _ hs.adj_right_right)⟩
    · exact ⟨hfix hT (commute_gen _ hs.adj_left_left).symm (commute_gen _ hs.adj_right_left).symm,
        hflip hU (Or.inl rfl)⟩
    · exact ⟨hfix hT (commute_gen _ hs.adj_left_right).symm
        (commute_gen _ hs.adj_right_right).symm, hflip hU (Or.inr rfl)⟩
  have hle : K ≤ K.comap (MulAut.conj (g p)).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · simpa [hg] using hgen.1
    · simpa [hg] using hgen.2
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨fun hx => by simpa using hle hx, fun hx => ?_⟩
  have h := hle hx
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hg, inv_gen] at h
  rwa [show gen hM.invariant p * (gen hM.invariant p * x * gen hM.invariant p) *
    gen hM.invariant p = (gen hM.invariant p * gen hM.invariant p) * x *
      (gen hM.invariant p * gen hM.invariant p) by simp only [mul_assoc], gen_mul_self, one_mul,
    mul_one] at h

/-- The square of every element of the group of a square is a product of translations. -/
theorem sq_mem_translations {z : Ext hM.invariant}
    (hz : z ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'})) :
    z ^ 2 ∈ Subgroup.closure ({gen hM.invariant a * gen hM.invariant c,
      gen hM.invariant v * gen hM.invariant v'} : Set (Ext hM.invariant)) := by
  set g := gen hM.invariant with hg
  set K := Subgroup.closure ({g a * g c, g v * g v'} : Set (Ext hM.invariant)) with hK
  set R := Subgroup.closure ({g a, g v} : Set (Ext hM.invariant))
  have hRN : R ≤ Subgroup.normalizer (K : Set (Ext hM.invariant)) := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl) <;> exact hM.gen_mem_normalizer_translations hs (by simp)
  have hle : Subgroup.closure (g '' {a, c, v, v'}) ≤ R ⊔ K := by
    have hT : g a * g c ∈ R ⊔ K :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert _ _))
    have hU : g v * g v' ∈ R ⊔ K :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    have ha : g a ∈ R ⊔ K := Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert _ _))
    have hv : g v ∈ R ⊔ K :=
      Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · exact ha
    · simpa [hg, ← mul_assoc] using mul_mem ha hT
    · exact hv
    · simpa [hg, ← mul_assoc] using mul_mem hv hU
  have hz' := hle hz
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right R K hRN] at hz'
  obtain ⟨r, hr, k, hk, rfl⟩ := hz'
  have hr2 : r * r = 1 ∧ Commute r (g a) ∧ Commute r (g v) := by
    clear hk hz
    induction hr using Subgroup.closure_induction_right with
    | one => simp
    | mul_right x y _ hy ih =>
      obtain rfl | rfl := hy
      · exact ⟨by rw [ih.2.1.symm.mul_mul_mul_comm, ih.1, gen_mul_self, one_mul],
          ih.2.1.mul_left (Commute.refl _),
          ih.2.2.mul_left (commute_gen _ hs.adj_left_left)⟩
      · exact ⟨by rw [ih.2.2.symm.mul_mul_mul_comm, ih.1, gen_mul_self, one_mul],
          ih.2.1.mul_left (commute_gen _ hs.adj_left_left).symm,
          ih.2.2.mul_left (Commute.refl _)⟩
    | mul_inv_cancel x y _ hy ih =>
      obtain rfl | rfl := hy
      · rw [hg, inv_gen]
        exact ⟨by rw [ih.2.1.symm.mul_mul_mul_comm, ih.1, gen_mul_self, one_mul],
          ih.2.1.mul_left (Commute.refl _),
          ih.2.2.mul_left (commute_gen _ hs.adj_left_left)⟩
      · rw [hg, inv_gen]
        exact ⟨by rw [ih.2.2.symm.mul_mul_mul_comm, ih.1, gen_mul_self, one_mul],
          ih.2.1.mul_left (commute_gen _ hs.adj_left_left).symm,
          ih.2.2.mul_left (Commute.refl _)⟩
  have := mul_mem ((Subgroup.mem_normalizer_iff.1 (hRN hr) k).1 hk) hk
  rw [inv_eq_of_mul_eq_one_right hr2.1] at this
  simpa [pow_two, mul_assoc] using this

omit hs in
/-- Multiplied by one of four reflections, every element is in the colour kernel. -/
theorem exists_ker_mul_eq {p q : F} (hp : κ p = false) (hq : κ q = true) (w : Ext hM.invariant) :
    ∃ z ∈ (colourHom hM.invariant κ hM.colour_smul).ker,
      ∃ r ∈ ({1, gen hM.invariant p, gen hM.invariant q,
        gen hM.invariant p * gen hM.invariant q} : Set (Ext hM.invariant)), w = z * r := by
  classical
  set χ := colourHom hM.invariant κ hM.colour_smul
  suffices ∃ r ∈ ({1, gen hM.invariant p, gen hM.invariant q,
      gen hM.invariant p * gen hM.invariant q} : Set (Ext hM.invariant)), χ r = χ w by
    obtain ⟨r, hr, e⟩ := this
    exact ⟨w * r⁻¹, by simp [MonoidHom.mem_ker, χ, e], r, hr, (inv_mul_cancel_right w r).symm⟩
  have hχ : ∀ x k, χ (gen hM.invariant x) k = if κ x = k then -1 else 1 := fun x k => by
    simp [χ, colourHom]
  rcases Int.units_eq_one_or (χ w false) with h0 | h0 <;>
    rcases Int.units_eq_one_or (χ w true) with h1 | h1
  · exact ⟨1, by simp, funext fun k => by cases k <;> simp [h0, h1]⟩
  · exact ⟨gen hM.invariant q, by simp, funext fun k => by cases k <;> simp [hχ, hq, h0, h1]⟩
  · exact ⟨gen hM.invariant p, by simp, funext fun k => by cases k <;> simp [hχ, hp, h0, h1]⟩
  · exact ⟨gen hM.invariant p * gen hM.invariant q, by simp,
      funext fun k => by cases k <;> simp [hχ, hp, hq, h0, h1]⟩

omit hs

/-- **The tori.** A free abelian subgroup of rank two is conjugate into the acting group, or,
within the colour kernel, into the group of a square, where its squares are translations. -/
theorem exists_conj_le_range_or_torus
    (h2 : ∀ u v, u ≠ v → κ u = true → κ v = true → {a | D.Adj u a ∧ D.Adj v a}.encard ≤ 2)
    (htf : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) (A : Subgroup (Ext hM.invariant))
    (hA : Nonempty (A ≃* Multiplicative (ℤ × ℤ))) :
    (∃ w, ∀ x ∈ A, w⁻¹ * x * w ∈ (incl hM.invariant).range) ∨
      ∃ a c v v', IsMedialSquare D κ a c v v' ∧
        ∃ z ∈ (colourHom hM.invariant κ hM.colour_smul).ker, ∀ x ∈ A,
          z⁻¹ * x * z ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) ∧
          (z⁻¹ * x * z) ^ 2 ∈ Subgroup.closure ({gen hM.invariant a * gen hM.invariant c,
            gen hM.invariant v * gen hM.invariant v'} : Set (Ext hM.invariant)) := by
  rcases hM.exists_conj_le_range_or_square h2 htf A hA with h | ⟨a, c, v, v', hs, w, hw⟩
  · exact Or.inl h
  obtain ⟨z, hz, r, hr, rfl⟩ := hM.exists_ker_mul_eq hs.plain_left hs.shaded_left w
  have hrS : r ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) := by
    have hg : ∀ p ∈ ({a, c, v, v'} : Set F),
        gen hM.invariant p ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) :=
      fun p hp => Subgroup.subset_closure (Set.mem_image_of_mem _ hp)
    obtain rfl | rfl | rfl | rfl := hr
    exacts [one_mem _, hg a (by simp), hg v (by simp),
      mul_mem (hg a (by simp)) (hg v (by simp))]
  refine Or.inr ⟨a, c, v, v', hs, z, hz, fun x hx => ?_⟩
  have hmem : z⁻¹ * x * z ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) := by
    have := mul_mem (mul_mem hrS (hw x hx)) (inv_mem hrS)
    simpa [mul_assoc] using this
  exact ⟨hmem, hM.sq_mem_translations hs hmem⟩

end IsMedialGraph

end Manifold3

end
