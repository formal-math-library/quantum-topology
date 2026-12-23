/-
The orbifold group as an orbifold system.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldTorsion
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Canon.Lemmas.NormalSurfaces.SeifertClass.SideBlocks
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange

/-!
# The presentation of the orbifold group

The relator of the orbifold group is a row of blocks: one for each cone, one commutator or square
for each handle or crosscap. So the generators, numbered, with this relator form an orbifold
system, and the complex and the torsion of infinite orbifold groups apply.

## Main definitions

* `genIndex`, `blockList`, `baseList`: the numbering and the relator.

## Main results

* `isOrbifoldSystem`: the orbifold group is an orbifold system.
* `isConeTorsion_orbifoldGroup`: its torsion.
-/

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- The kinds of generators of one handle or crosscap, numbered. -/
def condEquiv : (ε : Bool) → cond ε Bool Unit ≃ Fin (cond ε 2 1)
  | true => finTwoEquiv.symm
  | false => finOneEquiv.symm

/-- The number of generators. -/
abbrev genCount (ε : Bool) (g r : ℕ) : ℕ := r + g * cond ε 2 1

/-- The generators, numbered. -/
def genIndex (ε : Bool) (g r : ℕ) : Gen ε g r ≃ Fin (genCount ε g r) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (condEquiv ε)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- The letters of the block of a cone, a handle or a crosscap. -/
def blockLetters : (ε : Bool) → (g r : ℕ) → Fin r ⊕ Fin g → List (Gen ε g r × Bool)
  | _, _, _, Sum.inl i => [(cone i, true)]
  | true, _, _, Sum.inr j => [(Sum.inr (j, false), true), (Sum.inr (j, true), true),
      (Sum.inr (j, false), false), (Sum.inr (j, true), false)]
  | false, _, _, Sum.inr j => [(Sum.inr (j, ()), true), (Sum.inr (j, ()), true)]

/-- The block in the numbered generators. -/
def blockList (ε : Bool) (g r : ℕ) (t : Fin r ⊕ Fin g) : List (Fin (genCount ε g r) × Bool) :=
  (blockLetters ε g r t).map fun l => (genIndex ε g r l.1, l.2)

/-- The blocks in their order. -/
def blockOrder (g r : ℕ) : List (Fin r ⊕ Fin g) :=
  (List.finRange r).map Sum.inl ++ (List.finRange g).map Sum.inr

/-- The relator in the numbered generators. -/
def baseList (ε : Bool) (g r : ℕ) : List (Fin (genCount ε g r) × Bool) :=
  (blockOrder g r).flatMap (blockList ε g r)

/-- The generators of the orbifold group, numbered. -/
def orbifoldGen (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (m : Fin (genCount ε g r)) :
    OrbifoldGroup ε g α :=
  PresentedGroup.of ((genIndex ε g r).symm m)

/-- The cones among the numbered generators. -/
def coneIndex (ε : Bool) (g r : ℕ) (i : Fin r) : Fin (genCount ε g r) :=
  genIndex ε g r (cone i)

/-- The generator numbered by a cone. -/
theorem orbifoldGen_coneIndex (i : Fin r) :
    orbifoldGen ε g α (coneIndex ε g r i) = PresentedGroup.of (cone i) := by
  simp [orbifoldGen, coneIndex]

/-- The relator in the numbered generators is the relator of the base. -/
theorem wordValue_baseList {H : Type*} [Group H] (f : Fin (genCount ε g r) → H) :
    wordValue f (baseList ε g r) =
      FreeGroup.lift (fun a => f (genIndex ε g r a)) (baseWord ε g r) := by
  have hblocks : ∀ l : List (Fin r ⊕ Fin g), wordValue f (l.flatMap (blockList ε g r)) =
      (l.map fun t => wordValue f (blockList ε g r t)).prod := fun l => by
    induction l with
    | nil => simp [wordValue]
    | cons t l ih => rw [List.flatMap_cons, wordValue_append, ih, List.map_cons, List.prod_cons]
  rw [baseList, hblocks, blockOrder, List.map_append, List.prod_append, baseWord, map_mul,
    map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  cases ε <;> simp only [surfaceWord, map_list_prod, List.map_map] <;>
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  · simp [blockList, blockLetters, wordValue, letterValue, pow_two]
  · simp [blockList, blockLetters, wordValue, letterValue, mul_assoc]

/-- The generators of the orbifold group on a word of the free group. -/
theorem lift_orbifoldGen (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift (fun a => orbifoldGen ε g α (genIndex ε g r a)) W =
      PresentedGroup.mk (orbifoldRels ε g α) W := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ (PresentedGroup.mk _) fun a => ?_) W
  simp [orbifoldGen, PresentedGroup.of]

/-- The block of a generator. -/
def blockOwner (ε : Bool) (g r : ℕ) (m : Fin (genCount ε g r)) : Fin r ⊕ Fin g :=
  Sum.map id Prod.fst ((genIndex ε g r).symm m)

/-- The generators of a block own it. -/
theorem blockOwner_of_mem {t : Fin r ⊕ Fin g} {l : Fin (genCount ε g r) × Bool}
    (hl : l ∈ blockList ε g r t) : blockOwner ε g r l.1 = t := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
  rcases t with i | j
  · simp only [blockLetters, List.mem_singleton] at ha
    simp [ha, blockOwner]
  · cases ε <;> simp only [blockLetters, List.mem_cons, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | rfl <;> simp [blockOwner]
    · rcases ha with rfl | rfl | rfl | rfl <;> simp [blockOwner]

/-- Each generator is a cone, or one of a handle or crosscap. -/
theorem exists_genIndex_eq (m : Fin (genCount ε g r)) :
    (∃ i, m = coneIndex ε g r i) ∨ ∃ j x, m = genIndex ε g r (Sum.inr (j, x)) := by
  obtain ⟨a, rfl⟩ := (genIndex ε g r).surjective m
  rcases a with i | ⟨j, x⟩
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨j, x, rfl⟩

/-- The sides of a cone in its block. -/
theorem sides_cone {Q : Type*} [Group Q] (G : Fin (genCount ε g r) → Q) (i : Fin r) :
    (sides G (blockList ε g r (Sum.inl i))).filter
      (fun s => s.2.1 = coneIndex ε g r i) = [(1, coneIndex ε g r i, true)] := by
  simp [blockList, blockLetters, sides, coneIndex]

/-- **The orbifold group is an orbifold system.** -/
theorem isOrbifoldSystem (hα : ∀ i, α i ≠ 0) :
    IsOrbifoldSystem (orbifoldGen ε g α) (coneIndex ε g r) (baseList ε g r) := by
  have hclosure : Subgroup.closure (Set.range (orbifoldGen ε g α)) = ⊤ := by
    rw [show orbifoldGen ε g α = PresentedGroup.of ∘ (genIndex ε g r).symm from rfl,
      Set.range_comp, Equiv.range_eq_univ, Set.image_univ, PresentedGroup.closure_range_of]
  have hpow : ∀ i, orbifoldGen ε g α (coneIndex ε g r i) ^ α i = 1 := fun i => by
    rw [orbifoldGen_coneIndex]
    exact PresentedGroup.one_of_mem
      (Set.mem_insert_of_mem _ (⟨i, rfl⟩ : coneWord ε g α i ∈ Set.range (coneWord ε g α)))
  have hnodup : (blockOrder g r).Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_finRange r).map Sum.inl_injective,
      (List.nodup_finRange g).map Sum.inr_injective, ?_⟩
    simp
  have hall : ∀ m, blockOwner ε g r m ∈ blockOrder g r := fun m => by
    rcases blockOwner ε g r m with i | j <;> simp [blockOrder]
  obtain ⟨hfree, hcone, hpairing⟩ := sides_of_blocks (cone := coneIndex ε g r) hnodup hall
    (fun t l hl => blockOwner_of_mem hl) hclosure
    (fun m hm => by
      rcases exists_genIndex_eq m with ⟨i, rfl⟩ | ⟨j, x, rfl⟩
      · exact absurd ⟨i, rfl⟩ hm
      cases ε
      · cases x
        simp [blockOwner, blockList, blockLetters, sides]
      · cases x <;> simp [blockOwner, blockList, blockLetters, sides])
    (fun i => ⟨_, by
      rw [show blockOwner ε g r (coneIndex ε g r i) = Sum.inl i by simp [blockOwner, coneIndex]]
      exact sides_cone _ i⟩)
    (by
      intro K t hKfree hKcone m hm
      rcases exists_genIndex_eq m with ⟨i, rfl⟩ | ⟨j, x, rfl⟩
      · obtain rfl : Sum.inl i = t := by rw [← hm]; simp [blockOwner, coneIndex]
        simpa using hKcone i _ hm (sides_cone _ i)
      obtain rfl : Sum.inr j = t := by rw [← hm]; simp [blockOwner]
      have hnot : ∀ x, genIndex ε g r (Sum.inr (j, x)) ∉ Set.range (coneIndex ε g r) :=
        fun x ⟨i, e⟩ => Sum.inl_ne_inr ((genIndex ε g r).injective e)
      have hown : ∀ x, blockOwner ε g r (genIndex ε g r (Sum.inr (j, x))) = Sum.inr j :=
        fun x => by simp [blockOwner]
      cases ε
      · cases x
        have := hKfree _ (1, genIndex false g r (Sum.inr (j, ())), true)
          (orbifoldGen false g α (genIndex false g r (Sum.inr (j, ()))),
            genIndex false g r (Sum.inr (j, ())), true) (hown ()) (hnot ())
          (by simp [blockList, blockLetters, sides, letterValue])
        simpa using this
      set G := orbifoldGen true g α with hG
      set a := G (genIndex true g r (Sum.inr (j, false))) with ha
      set b := G (genIndex true g r (Sum.inr (j, true))) with hb
      have hu : a * b⁻¹ * a⁻¹ ∈ K := by
        have := hKfree _ (1, genIndex true g r (Sum.inr (j, false)), true)
          (a * (b * a⁻¹), genIndex true g r (Sum.inr (j, false)), false) (hown false) (hnot false)
          (by simp [blockList, blockLetters, sides, letterValue, ha, hb])
        simpa [mul_assoc] using this
      have hv : a * b * a * b⁻¹ * a⁻¹ ∈ K := by
        have := hKfree _ (a, genIndex true g r (Sum.inr (j, true)), true)
          (a * (b * (a⁻¹ * b⁻¹)), genIndex true g r (Sum.inr (j, true)), false) (hown true)
          (hnot true) (by simp [blockList, blockLetters, sides, letterValue, ha, hb])
        simpa [mul_assoc] using this
      have haK : a ∈ K := by
        have := mul_mem (mul_mem hu hv) (inv_mem hu)
        simpa [mul_assoc] using this
      cases x
      · exact haK
      · have := mul_mem (mul_mem (inv_mem haK) (inv_mem hu)) haK
        simpa [mul_assoc] using this)
  exact
    { cone_injective := fun i i' e => Sum.inl_injective ((genIndex ε g r).injective e)
      closure_eq := hclosure
      word_eq := by
        rw [wordValue_baseList, lift_orbifoldGen]
        exact PresentedGroup.one_of_mem (Set.mem_insert _ _)
      isOfFinOrder := fun i => isOfFinOrder_iff_pow_eq_one.2 ⟨α i, (hα i).bot_lt, hpow i⟩
      universal := fun {H} _ f hword hf => by
        refine ⟨PresentedGroup.toGroup (f := fun a => f (genIndex ε g r a)) ?_, fun m => ?_⟩
        · rintro W (rfl | ⟨i, rfl⟩)
          · rw [← wordValue_baseList, hword]
          · rw [coneWord, map_pow, FreeGroup.lift_apply_of]
            obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one (hpow i)
            rw [hc, pow_mul]
            exact (congrArg (· ^ c) (hf i)).trans (one_pow c)
        · rw [orbifoldGen, PresentedGroup.toGroup.of]
          exact congrArg f ((genIndex ε g r).apply_symm_apply m)
      free_sides := hfree
      cone_side := hcone
      pairing := hpairing }

/-- **The torsion of an infinite orbifold group of given multiplicities.** -/
theorem isConeTorsion_orbifoldGroup [Infinite (OrbifoldGroup ε g α)] (htwo : ∀ i, 2 ≤ α i)
    (hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i) :
    IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) α := by
  have h := (isOrbifoldSystem (ε := ε) (g := g) (α := α) fun i => by
    have := htwo i; omega).isConeTorsion
    (α := α) (fun i => by rw [orbifoldGen_coneIndex, hord]) htwo
  rwa [show orbifoldGen ε g α ∘ coneIndex ε g r = fun i => PresentedGroup.of (cone i) from
    funext fun i => orbifoldGen_coneIndex i] at h

end NormalSurfaces.SeifertClass
