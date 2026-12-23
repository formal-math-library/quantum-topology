import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Tower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CyclotomicCorner

/-!
# The tower over the cyclotomic quotient

The contents with a given number of strands together are the image of a cyclotomic quotient over
the colours `I ⊕ Fin ℓ`, and the strand, dot, crossing and blocks of the tower are the images of
those of the quotient.

## Main definitions

* `Canon.Stendhal.Components.levelMap`: the map of a cyclotomic quotient to all the contents.

## Main statements

* `Canon.Stendhal.Components.levelMap_eq_zero_iff`: its kernel, seen in the corner.
* `Canon.Stendhal.Components.levelMap_addStrandQuot_mul_colour`: adding a strand.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v

open scoped Classical
open KLR (SizeAlgebra SizeWeight)
open KLR.SizeAlgebra
open TensorProductAlgebra (ofStendhal addStrand)

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (n : ℕ)

/-- The cyclotomic quotient on `n` strands over the colours `I ⊕ Fin ℓ`. -/
abbrev LevelAlgebra : Type (max u v) := CyclotomicAlgebra (finP P lam) n (finPoly k)

/-- The contents with `n` strands. -/
def levelIdem : Components P lam := fun ν => if KLR.size ν + ℓ = n then 1 else 0

/-- The map to all contents, on diagrams. -/
def sizeLevelMap : SizeAlgebra (finP P lam) n →ₗ[k] Components P lam :=
  LinearMap.pi fun ν => sizeCornerMap P lam ν n

/-- The map of the cyclotomic quotient to all contents. -/
def levelMap : LevelAlgebra P lam n →ₗ[k] Components P lam :=
  (LinearMap.ker (cyclotomicMk (finP P lam) n (finPoly k)).toLinearMap).liftQ
      (sizeLevelMap P lam n) (fun _ hx => LinearMap.mem_ker.2 <| funext fun _ =>
        sizeCornerMap_eq_zero_of_mem (cyclotomicMk_eq_zero.1 hx)) ∘ₗ
    ((cyclotomicMk (finP P lam) n (finPoly k)).toLinearMap.quotKerEquivOfSurjective
      cyclotomicMk_surjective).symm.toLinearMap

/-- The idempotent of the ordered lists in the quotient. -/
def levelCorner : LevelAlgebra P lam n :=
  cyclotomicMk (finP P lam) n (finPoly k) (cornerIdem (finP P lam) n (orderedLists I ℓ))

variable {P lam n}

/-- The value on the class of a diagram. -/
lemma levelMap_mk (r : SizeAlgebra (finP P lam) n) (ν : I →₀ ℕ) :
    levelMap P lam n (cyclotomicMk (finP P lam) n (finPoly k) r) ν = sizeCornerMap P lam ν n r := by
  have hq : ((cyclotomicMk (finP P lam) n (finPoly k)).toLinearMap.quotKerEquivOfSurjective
      cyclotomicMk_surjective).symm (cyclotomicMk (finP P lam) n (finPoly k) r) =
        Submodule.Quotient.mk r :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [levelMap, LinearMap.comp_apply, LinearEquiv.coe_coe, hq]
  exact congrFun (Submodule.liftQ_apply _ _ r) ν

/-- The map is multiplicative through the corner. -/
theorem levelMap_mul (u v : LevelAlgebra P lam n) :
    levelMap P lam n (u * levelCorner P lam n * v) = levelMap P lam n u * levelMap P lam n v := by
  obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
  obtain ⟨v, rfl⟩ := cyclotomicMk_surjective v
  funext ν
  rw [levelCorner, ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)),
    ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)), Pi.mul_apply, levelMap_mk, levelMap_mk,
    levelMap_mk, sizeCornerMap_mul]

/-- The map forgets the corner on either side. -/
theorem levelMap_levelCorner_mul_mul (u : LevelAlgebra P lam n) :
    levelMap P lam n (levelCorner P lam n * u * levelCorner P lam n) = levelMap P lam n u := by
  obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
  funext ν
  rw [levelCorner, ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)),
    ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)), levelMap_mk, levelMap_mk,
    sizeCornerMap_cornerIdem_mul_mul]

/-- The value at `1`. -/
lemma levelMap_one : levelMap P lam n 1 = levelIdem P lam n := by
  funext ν
  rw [← map_one (cyclotomicMk (finP P lam) n (finPoly k)), levelMap_mk, levelIdem]
  split_ifs with h
  · exact sizeCornerMap_one h
  · rw [sizeCornerMap_of_ne h, LinearMap.zero_apply]

omit [Fintype I] in
lemma commute_levelIdem (b : Components P lam) : Commute (levelIdem P lam n) b := funext fun ν => by
  rw [Pi.mul_apply, Pi.mul_apply, levelIdem]
  split_ifs <;> simp

omit [Fintype I] in
/-- The image of a content with one red strand of each kind determines it. -/
lemma finContent_injective {ν μ : I →₀ ℕ} {h : KLR.size ν + ℓ = n} {h' : KLR.size μ + ℓ = n}
    (e : finContent (ℓ := ℓ) ν h = finContent μ h') : ν = μ :=
  Finsupp.ext fun i => by
    have := congrArg (fun w : SizeWeight (I ⊕ Fin ℓ) n => w.1 (Sum.inl i)) e
    simpa [finContent, Finsupp.mapDomain_apply Sum.inl_injective] using this

/-- Every element of the level is a value. -/
theorem exists_levelMap_eq (b : Components P lam) :
    ∃ r, levelMap P lam n r = levelIdem P lam n * b := by
  have : Finite {ν : I →₀ ℕ // KLR.size ν + ℓ = n} :=
    Finite.of_injective (fun ν => finContent ν.1 ν.2) fun ν μ e =>
      Subtype.ext (finContent_injective e)
  have : Fintype {ν : I →₀ ℕ // KLR.size ν + ℓ = n} := Fintype.ofFinite _
  choose r hr using fun ν : {ν : I →₀ ℕ // KLR.size ν + ℓ = n} =>
    sizeCornerMap_surjective (P := P) (lam := lam) ν.2 (b ν.1)
  refine ⟨cyclotomicMk (finP P lam) n (finPoly k)
    (∑ ν, weightIdem (finP P lam) n (finContent ν.1 ν.2) * r ν), funext fun μ => ?_⟩
  rw [levelMap_mk, map_sum, Pi.mul_apply, levelIdem]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨μ, h⟩, one_mul, sizeCornerMap_apply h]
    · rw [Pi.mul_apply, weightIdem_apply, if_pos rfl, one_mul, ← sizeCornerMap_apply h]
      exact hr ⟨μ, h⟩
    · intro ν _ hν
      rw [sizeCornerMap_apply h, Pi.mul_apply, weightIdem_apply, if_neg, zero_mul, map_zero,
        map_zero]
      exact fun e => hν (Subtype.ext (finContent_injective e).symm)
    · simp
  · rw [zero_mul]
    exact Finset.sum_eq_zero fun ν _ => by rw [sizeCornerMap_of_ne h, LinearMap.zero_apply]

omit [Fintype I] in
/-- Only contents with each red colour once meet the ordered lists. -/
lemma cornerIdem_apply_eq_zero {μ : SizeWeight (I ⊕ Fin ℓ) n}
    (hμ : ∀ ν h, finContent ν h ≠ μ) :
    cornerIdem (finP P lam) n (orderedLists I ℓ) μ = 0 := by
  refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
  let ν : I →₀ ℕ := Multiset.toFinsupp ((s.1 : Multiset (I ⊕ Fin ℓ)).filterMap Sum.getLeft?)
  have hm : ((s.1.filterMap Sum.getLeft? : List I) : Multiset I).map Sum.inl +
      (List.finRange ℓ : Multiset (Fin ℓ)).map Sum.inr = (s.1 : Multiset (I ⊕ Fin ℓ)) := by
    rw [← show s.1.filterMap Sum.getRight? = List.finRange ℓ from hs]
    generalize s.1 = l
    induction l with
    | nil => simp
    | cons c l ih =>
      rcases c with i | m <;>
        simp [List.filterMap_cons, ← Multiset.cons_coe, ← ih]
  have hν : Finsupp.toMultiset ν = ((s.1.filterMap Sum.getLeft? : List I) : Multiset I) := by
    simp [ν]
  have hsize : KLR.size ν + ℓ = n := by
    have := congrArg Multiset.card hm
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, Multiset.coe_card,
      Multiset.coe_card, Multiset.coe_card, List.length_finRange, s.length_eq, μ.2] at this
    rw [KLR.size, hν, Multiset.coe_card, this]
  refine hμ ν hsize (Subtype.ext
    (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp ?_))
  rw [toMultiset_finContent, hν, ← s.2, ← hm]
  rfl

/-- The map kills the multiples of the red dots. -/
lemma levelMap_eq_zero_of_mem {y : LevelAlgebra P lam n} (hy : y ∈ redDotMultiples P lam n) :
    levelMap P lam n y = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨W, m, rfl⟩ := hy
    obtain ⟨W, rfl⟩ := cyclotomicMk_surjective W
    funext ν
    rw [← map_mul, levelMap_mk, sizeCornerMap_mul_redDots]
    rfl
  | zero => exact map_zero _
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- In the corner the kernel is made of the multiples of the red dots. -/
theorem levelMap_eq_zero_iff {x : LevelAlgebra P lam n} : levelMap P lam n x = 0 ↔
    levelCorner P lam n * x * levelCorner P lam n ∈ redDotMultiples P lam n := by
  refine ⟨fun hx => ?_, fun h => (levelMap_levelCorner_mul_mul x).symm.trans
    (levelMap_eq_zero_of_mem h)⟩
  obtain ⟨r, rfl⟩ := cyclotomicMk_surjective x
  have : Fintype (SizeWeight (I ⊕ Fin ℓ) n) := Fintype.ofFinite _
  rw [← mul_one (levelCorner P lam n * _ * _), ← map_one (cyclotomicMk (finP P lam) n (finPoly k)),
    ← sum_weightIdem, map_sum, Finset.mul_sum]
  refine sum_mem fun μ _ => ?_
  rw [levelCorner, ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)),
    ← map_mul (cyclotomicMk (finP P lam) n (finPoly k)),
    ← map_mul (cyclotomicMk (finP P lam) n (finPoly k))]
  by_cases hμ : ∃ ν h, finContent ν h = μ
  · obtain ⟨ν, h, rfl⟩ := hμ
    refine mk_mem_span_of_sizeCornerMap_eq_zero h ?_
    rw [← levelMap_mk, hx]
    rfl
  · have hz : cornerIdem (finP P lam) n (orderedLists I ℓ) μ = 0 :=
      cornerIdem_apply_eq_zero fun ν h e => hμ ⟨ν, h, e⟩
    rw [show cornerIdem (finP P lam) n (orderedLists I ℓ) * r *
      cornerIdem (finP P lam) n (orderedLists I ℓ) * weightIdem (finP P lam) n μ = 0 from
        funext fun μ' => by
          rcases eq_or_ne μ' μ with rfl | hne <;> simp [weightIdem_apply, *], map_zero]
    exact zero_mem _

omit [Fintype I] in
/-- A strand added within the level. -/
lemma levelIdem_mul_shift (i : I) (b : Components P lam) :
    levelIdem P lam (n + 1) * shift P lam i b = shift P lam i (levelIdem P lam n * b) := by
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · simp [shift_apply_eq_zero hμ]
  · rw [Pi.mul_apply, shift_apply_add, shift_apply_add, levelIdem, size_add_single,
      Pi.mul_apply, levelIdem]
    by_cases h : KLR.size ν + ℓ = n
    · rw [if_pos h, if_pos (by omega), one_mul, one_mul]
    · rw [if_neg h, if_neg (by omega), zero_mul, zero_mul, map_zero]

/-- Adding a strand of a black colour. -/
theorem levelMap_addStrandQuot_mul_colour (i : I) (r : LevelAlgebra P lam n) :
    levelMap P lam (n + 1) (addStrandQuot (finP P lam) n (finPoly k) r *
        cyclotomicMk (finP P lam) (n + 1) (finPoly k) (colour (finP P lam) n (Sum.inl i))) =
      shift P lam i (levelMap P lam n r) := by
  obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
  rw [addStrandQuot_mk, ← map_mul (cyclotomicMk (finP P lam) (n + 1) (finPoly k))]
  refine ext_shift (i := i) (fun μ hμ => ?_) fun ν => ?_
  · rw [shift_apply_eq_zero hμ, levelMap_mk, sizeCornerMap_mul_colour_eq_zero hμ]
  · rw [shift_apply_add, levelMap_mk, levelMap_mk, sizeCornerMap_addStrand_mul_colour]

/-- The colour of a last black strand. -/
lemma levelMap_colour (i : I) : levelMap P lam (n + 1)
      (cyclotomicMk (finP P lam) (n + 1) (finPoly k) (colour (finP P lam) n (Sum.inl i))) =
    shift P lam i (levelIdem P lam n) := by
  rw [← levelMap_one, ← levelMap_addStrandQuot_mul_colour, map_one, one_mul]

/-- The dot on a last black strand. -/
theorem levelMap_dot (i : I) : levelMap P lam (n + 1) (cyclotomicMk (finP P lam) (n + 1) (finPoly k)
      (KLR.SizeAlgebra.X (finP P lam) n * colour (finP P lam) n (Sum.inl i))) =
    levelIdem P lam (n + 1) * dot P lam i := by
  have h1 : shift P lam i (levelIdem P lam n) = levelIdem P lam (n + 1) * shift P lam i 1 := by
    rw [levelIdem_mul_shift, mul_one]
  funext μ
  rw [levelMap_mk, sizeCornerMap_mul_of_commute (commute_colour_cornerIdem i), ← levelMap_mk,
    ← levelMap_mk, levelMap_colour, h1, dot, ← shift_one_eq_tail, Pi.mul_apply, Pi.mul_apply,
    Pi.mul_apply, levelMap_mk]
  by_cases h : KLR.size μ + ℓ = n + 1
  · rw [levelIdem, if_pos h, one_mul, one_mul, sizeCornerMap_apply h, lastDot, if_pos (by omega),
      show KLR.SizeAlgebra.X (finP P lam) n (finContent μ h) =
        KLR.x (finP P lam) (finContent μ h).1 n from rfl, finRelabel, KLR.relabel_x, cornerMap_x,
      show KLR.size μ + ℓ - 1 = n by omega]
  · rw [levelIdem, if_neg h, zero_mul, zero_mul, mul_zero]

/-- The crossing of two last black strands. -/
theorem levelMap_cross (i j : I) :
    levelMap P lam (n + 2) (cyclotomicMk (finP P lam) (n + 2) (finPoly k) (T (finP P lam) n *
      (colour (finP P lam) n (Sum.inl i) * colour (finP P lam) (n + 1) (Sum.inl j)))) =
    levelIdem P lam (n + 2) * cross P lam i j := by
  have hc : Commute (colour (finP P lam) n (Sum.inl i) * colour (finP P lam) (n + 1) (Sum.inl j))
      (cornerIdem (finP P lam) (n + 2) (orderedLists I ℓ)) :=
    (commute_cornerIdem_colour n _).symm.mul_left (commute_cornerIdem_colour (n + 1) _).symm
  have h1 : levelMap P lam (n + 2) (cyclotomicMk (finP P lam) (n + 2) (finPoly k)
      (colour (finP P lam) n (Sum.inl i) * colour (finP P lam) (n + 1) (Sum.inl j))) =
      levelIdem P lam (n + 2) * tail P lam [i, j] := by
    rw [← addStrand_colour (Nat.lt_succ_self n), map_mul, ← addStrandQuot_mk,
      levelMap_addStrandQuot_mul_colour, levelMap_colour,
      show tail P lam [i, j] = _ from (shift_tail j [i]).symm,
      ← shift_one_eq_tail,
      levelIdem_mul_shift, levelIdem_mul_shift, mul_one]
  funext μ
  rw [levelMap_mk, sizeCornerMap_mul_of_commute hc, ← levelMap_mk, ← levelMap_mk, h1, cross,
    Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, levelMap_mk]
  by_cases h : KLR.size μ + ℓ = n + 2
  · rw [levelIdem, if_pos h, one_mul, one_mul, sizeCornerMap_apply h, lastCross, if_pos (by omega),
      show T (finP P lam) n (finContent μ h) = KLR.tau (finP P lam) (finContent μ h).1 n from rfl,
      finRelabel, KLR.relabel_tau, cornerMap_tau, show KLR.size μ + ℓ - 2 = n by omega]
  · rw [levelIdem, if_neg h, zero_mul, zero_mul, mul_zero]

/-- The idempotent of a weight of triples is the block of the content. -/
theorem levelMap_weightIdem {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (R : RootDatum D X) (Λ : X) {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) :
    levelMap P lam n (cyclotomicMk (finP P lam) n (finPoly k)
        (weightIdem (finP P lam) n (finContent ν h))) =
      (tower P lam R Λ).block (contentBlock ν) := by
  funext μ
  rw [levelMap_mk]
  show _ = if contentBlock μ = contentBlock ν then (1 : TensorProductAlgebra P lam μ) else 0
  simp only [contentBlock_injective.eq_iff]
  split_ifs with e
  · subst e
    rw [sizeCornerMap_apply h, weightIdem_apply, if_pos rfl, ← sizeCornerMap_one h,
      sizeCornerMap_apply h, Pi.one_apply]
  · by_cases h' : KLR.size μ + ℓ = n
    · rw [sizeCornerMap_apply h', weightIdem_apply, if_neg fun e' => e
        (finContent_injective e'), map_zero, map_zero]
    · rw [sizeCornerMap_of_ne h', LinearMap.zero_apply]

end Canon.Stendhal.Components

end
