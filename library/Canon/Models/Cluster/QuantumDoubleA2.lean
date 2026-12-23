import Canon.Lemmas.Cluster.PentagonRecurrence
import Canon.Models.Cluster.QuantumDoubleKronecker

/-!
# The quantum double of the feed of type `A₂`

The feed of type `A₂` has two indices, the matrix `ε` with rows `0, 1` and `-1, 0`, and
multipliers `1`. The saturated coordinate groupoid of this feed has a pentagon relation: the
composite of a mutation and of the transposition of the two indices has order `5`. The
relabellings and the quantum mutations of the doubles satisfy it, so the feed has a quantum
double.

## Main results

* `Cluster.IsQuantumDouble.iterate_five_eq_self`: the pentagon relation of the quantum
  mutation of the double, on the generators.
* `Cluster.IsQuantumDouble.comp_five_eq_id`: the pentagon relation for the morphisms of `QTor*`.
* `Cluster.IsQuantumDouble.isDoubleCompatible_a2Feed`: the relations of the groupoid hold for
  the doubles of the feeds equivalent to the feed of type `A₂`.
* `Cluster.IsQuantumDouble.exists_isQuantumDouble_a2Feed`: the feed of type `A₂` has a quantum
  double.
-/

noncomputable section

namespace Cluster

namespace IsQuantumDouble

open CategoryTheory Opposite SaturatedCoordinateGroupoid Feed Feed.SkewField
open QuantumXVarietySanity (unitFeed unitFeed_ε isMutation_unique lcmD_div_d_of_d_eq_one
  eq_of_isMutation_of_isIsomorphism_swap iterate_op_comp_eq_id a2Feed
  isTypeA2_of_isEquivalent)

attribute [local instance] FintypeCat.fintype

section Pentagon

variable {I : Type} [Finite I]

/-- The pentagon relation of the quantum mutation of the double, on the generators. Let `f` be
a feed on two indices `i` and `j` with multipliers `1` and `ε i j = -1`, and let `Φ` be an
endomorphism of the skew field of its double that fixes `q` and sends `B i` to `B j`, `X j` to
`(X i)⁻¹`, and `B j` and `X i` to the right-hand sides of the quantum mutation formulas in the
direction `i` for `B' i` and `X' j`: the quantum mutation in the direction `i` after the
transposition of the indices. Then the fifth power of `Φ` fixes the generators. -/
theorem iterate_five_eq_self [DecidableEq I] (f : Feed I) (hd : ∀ a, f.d a = 1) {i j : I}
    (hij : i ≠ j) (hI : ∀ a, a = i ∨ a = j) (hε : f.ε i j = -1)
    (Φ : (doubleFeed f).SkewField →+* (doubleFeed f).SkewField)
    (hq : Φ (qRoot (doubleFeed f)) = qRoot (doubleFeed f)) (hBi : Φ (B f i) = B f j)
    (hBj : Φ (B f j) =
      mutationImageB f (qRoot (doubleFeed f)) (monomialB f) (IsQuantumDouble.X f) i i)
    (hXj : Φ (IsQuantumDouble.X f j) = (IsQuantumDouble.X f i)⁻¹)
    (hXi : Φ (IsQuantumDouble.X f i) =
      IsQuantumXVariety.mutationImage f (qRoot (doubleFeed f)) (IsQuantumDouble.X f) i j)
    (a : I) :
    Φ^[5] (B f a) = B f a ∧ Φ^[5] (IsQuantumDouble.X f a) = IsQuantumDouble.X f a := by
  let : Fintype I := Fintype.ofFinite I
  have hN : ∀ k, QuantumTorus.lcmD f / f.d k = 1 := lcmD_div_d_of_d_eq_one f hd
  have hεji : f.ε j i = 1 := by
    have h := f.skew j i
    rw [hd i, hd j, hε] at h
    have h' : ((f.ε j i : ℤ) : ℚ) = 1 := by simpa using h
    exact_mod_cast h'
  have hεii : f.ε i i = 0 := ε_self f i
  have ht := QuantumTorusCatSanity.qRoot_ne_zero (doubleFeed f)
  have h2 : ∀ z : (doubleFeed f).SkewField,
      qRoot (doubleFeed f) ^ (2 * (((1 : ℕ) : ℤ))) * z = qRoot (doubleFeed f) ^ 2 * z :=
    fun z => by
      rw [show (2 * ((1 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
  -- the relations of the generators
  have hba : IsQuantumDouble.X f j * IsQuantumDouble.X f i =
      qRoot (doubleFeed f) ^ 2 * (IsQuantumDouble.X f i * IsQuantumDouble.X f j) := by
    have h : IsQuantumDouble.X f j * IsQuantumDouble.X f i = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr j) (Sum.inr i)
    rw [scaledSkew_inr_inr, QuantumTorus.scaledSkew, hεji, hN, one_mul, h2] at h
    exact h
  have hau : IsQuantumDouble.X f i * B f i =
      qRoot (doubleFeed f) ^ 2 * (B f i * IsQuantumDouble.X f i) := by
    have h : IsQuantumDouble.X f i * B f i = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr i) (Sum.inl i)
    rw [scaledSkew_inr_inl, if_pos rfl, hN, h2] at h
    exact h
  have hbv : IsQuantumDouble.X f j * B f j =
      qRoot (doubleFeed f) ^ 2 * (B f j * IsQuantumDouble.X f j) := by
    have h : IsQuantumDouble.X f j * B f j = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr j) (Sum.inl j)
    rw [scaledSkew_inr_inl, if_pos rfl, hN, h2] at h
    exact h
  have hav : Commute (IsQuantumDouble.X f i) (B f j) := by
    have h : IsQuantumDouble.X f i * B f j = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr i) (Sum.inl j)
    rw [scaledSkew_inr_inl, if_neg hij, mul_zero, zpow_zero, one_mul] at h
    exact h
  have hbu : Commute (IsQuantumDouble.X f j) (B f i) := by
    have h : IsQuantumDouble.X f j * B f i = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inr j) (Sum.inl i)
    rw [scaledSkew_inr_inl, if_neg hij.symm, mul_zero, zpow_zero, one_mul] at h
    exact h
  have huv : Commute (B f i) (B f j) := by
    have h : B f i * B f j = _ :=
      QuantumTorusCatSanity.X_mul_X (doubleFeed f) (Sum.inl i) (Sum.inl j)
    rw [scaledSkew_inl_inl, mul_zero, zpow_zero, one_mul] at h
    exact h
  -- the images of `X i` and `B j`
  have hΦa : Φ (IsQuantumDouble.X f i) = IsQuantumDouble.X f j *
      (1 + qRoot (doubleFeed f) * (IsQuantumDouble.X f i)⁻¹)⁻¹ := by
    rw [hXi]
    unfold IsQuantumXVariety.mutationImage
    rw [if_neg hij.symm, hεji, hN, pow_one]
    simp [IsQuantumXVariety.mutationFactor]
  have hrow : f.ε i = -(Pi.single j 1 : I → ℤ) := by
    funext l
    rcases hI l with rfl | rfl
    · simp [hεii, hij]
    · simp [hε]
  have hexp : (fun l => max (-f.ε i l) 0 - (Pi.single i 1 : I → ℤ) l) =
      Pi.single j 1 + -(Pi.single i 1 : I → ℤ) := by
    funext l
    rcases hI l with rfl | rfl
    · simp [hεii, hij]
    · simp [hε, hij.symm]
  have hΦv : Φ (B f j) =
      (1 + qRoot (doubleFeed f) * (IsQuantumDouble.X f i * (B f j)⁻¹)) *
        (1 + qRoot (doubleFeed f) * IsQuantumDouble.X f i)⁻¹ * (B f j * (B f i)⁻¹) := by
    rw [hBj, mutationImageB_self, hexp, hrow, monomialB_neg, monomialB_add, monomialB_neg,
      monomialB_single, monomialB_single, hN, pow_one]
    rfl
  obtain ⟨ha5, hb5, hu5, hv5⟩ := pentagon_iterate Φ ht (commute_qRoot f _) (commute_qRoot f _)
    (commute_qRoot f _) (commute_qRoot f _) (QuantumTorusCatSanity.X_ne_zero _ (Sum.inr i))
    (QuantumTorusCatSanity.X_ne_zero _ (Sum.inr j)) (QuantumTorusCatSanity.X_ne_zero _ (Sum.inl i))
    (QuantumTorusCatSanity.X_ne_zero _ (Sum.inl j)) hba hau hbv hav hbu huv hq hΦa hXj hBi hΦv
  rcases hI a with rfl | rfl
  · exact ⟨hu5, ha5⟩
  · exact ⟨hv5, hb5⟩

end Pentagon

section Walk

variable {I : FintypeCat.{0}}

open Classical in
/-- The pentagon relation of the quantum mutation of the double. In a feed with two indices `i`
and `j`, multipliers `1` and `ε i j = -1`, let `E` be the relabelling of the doubles along a
feed isomorphism that exchanges `i` and `j`, followed by the quantum mutation of the doubles in
the direction `i`. Then the fifth power of `E` is the identity. -/
theorem comp_five_eq_id {f f' : RationalFeed I} {i j : I} (hd : ∀ a, f.d a = 1) (hij : i ≠ j)
    (hI : ∀ a, a = i ∨ a = j) (hε : f.ε i j = -1) {σ : I ≃ I} (hσi : σ i = j) (hσj : σ j = i)
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f σ)
    (E : QuantumTorusCat.of (doubleFeed (unitFeed ⟨I, f⟩)) ⟶
      QuantumTorusCat.of (doubleFeed (unitFeed ⟨I, f⟩)))
    (hE : E = doubleRelabelHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) σ hσ ≫
      doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ) :
    E ≫ E ≫ E ≫ E ≫ E = 𝟙 _ := by
  have hq : TorusHom.toRingHom E (qRoot (doubleFeed (unitFeed ⟨I, f⟩))) =
      qRoot (doubleFeed (unitFeed ⟨I, f⟩)) := by
    rw [hE]
    change TorusHom.toRingHom (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ)
      (TorusHom.toRingHom (doubleRelabelHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) σ hσ) _) = _
    rw [doubleRelabelHom_qRoot, doubleMutationHom_qRoot]
  have hB : ∀ a : I, TorusHom.toRingHom E (B (unitFeed ⟨I, f⟩) (σ a)) =
      mutationImageB (unitFeed ⟨I, f⟩) (qRoot (doubleFeed (unitFeed ⟨I, f⟩)))
        (monomialB (unitFeed ⟨I, f⟩)) (IsQuantumDouble.X (unitFeed ⟨I, f⟩)) i a := fun a => by
    rw [hE]
    change TorusHom.toRingHom (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ)
      (TorusHom.toRingHom (doubleRelabelHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) σ hσ) _) = _
    rw [doubleRelabelHom_B]
    exact doubleMutationHom_B (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ a
  have hX : ∀ a : I, TorusHom.toRingHom E (IsQuantumDouble.X (unitFeed ⟨I, f⟩) (σ a)) =
      IsQuantumXVariety.mutationImage (unitFeed ⟨I, f⟩) (qRoot (doubleFeed (unitFeed ⟨I, f⟩)))
        (IsQuantumDouble.X (unitFeed ⟨I, f⟩)) i a := fun a => by
    rw [hE]
    change TorusHom.toRingHom (doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ)
      (TorusHom.toRingHom (doubleRelabelHom (x := ⟨I, f'⟩) (g := ⟨I, f⟩) σ hσ) _) = _
    rw [doubleRelabelHom_X]
    exact doubleMutationHom_X (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ a
  have hε' : (unitFeed ⟨I, f⟩).ε i j = -1 := by
    rw [unitFeed_ε (g := ⟨I, f⟩) hd]
    exact hε
  have h5 := iterate_five_eq_self (unitFeed ⟨I, f⟩) (fun _ => rfl) hij hI hε'
    (TorusHom.toRingHom E) hq
    ((hσj ▸ hB j).trans ((mutationImageB_of_ne _ _ _ _ hij.symm).trans (monomialB_single _ j)))
    (hσi ▸ hB i)
    ((hσi ▸ hX i).trans (by simp [IsQuantumXVariety.mutationImage]))
    (hσj ▸ hX j)
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · rcases k with a | a
    · exact (h5 a).1
    · exact (h5 a).2
  · change TorusHom.toRingHom E (TorusHom.toRingHom E (TorusHom.toRingHom E
      (TorusHom.toRingHom E (TorusHom.toRingHom E _)))) = _
    rw [hq, hq, hq, hq, hq]
    rfl

/-- The functor `doublePathFunctor` sends the composite of a mutation in the direction `i`,
the transposition of `i` and `j` and a formal composite `r` to the relabelling of the doubles
followed by their quantum mutation, and then the image of `r`. -/
theorem doublePathFunctor_map_step [DecidableEq I] {f f' f'' g : RationalFeed I} {i j : I}
    (hμ : f.IsMutation f' i (Equiv.refl I)) (hσ : f'.IsIsomorphism f'' (Equiv.swap i j))
    (r : (Paths.of IndexedFeed.{0}).obj ⟨I, f''⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, g⟩) :
    doublePathFunctor.map (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ ≫
      isoPath (f := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ ≫ r) =
      (doubleRelabelHom (x := ⟨I, f'⟩) (g := ⟨I, f''⟩) (Equiv.swap i j) hσ ≫
        doubleMutationHom (x := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ).op ≫
        doublePathFunctor.map r := by
  rw [Functor.map_comp, Functor.map_comp, doublePathFunctor_mutationPath,
    doublePathFunctor_isoPath]
  exact (Category.assoc _ _ _).symm

/-- The functor `doublePathFunctor` sends a composite `(σ ∘ μ) ^ 5` at a feed with two indices
`i` and `j`, multipliers `1` and `ε i j = -1` to an identity: the pentagon relation. -/
theorem doublePathFunctor_of_isPolygonWalk_five [DecidableEq I] {f : RationalFeed I} {i j : I}
    (hd : ∀ a, f.d a = 1) (hij : i ≠ j) (hI : ∀ a, a = i ∨ a = j) (hε : f.ε i j = -1)
    (w : (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{0}).obj ⟨I, f⟩)
    (hw : IsPolygonWalk i j 5 f f w) : doublePathFunctor.map w = 𝟙 _ := by
  have hε' : f.ε j i = 1 := by
    have h := f.skew j i
    rw [hd i, hd j, hε] at h
    have h' : ((f.ε j i : ℤ) : ℚ) = 1 := by simpa using h
    exact_mod_cast h'
  obtain ⟨f₁, g₁, hμ₁, hσ₁, r₁, hr₁, rfl⟩ := hw
  obtain rfl : g₁ = f := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₁ hσ₁
  obtain ⟨f₂, g₂, hμ₂, hσ₂, r₂, hr₂, rfl⟩ := hr₁
  obtain rfl : f₁ = f₂ := isMutation_unique hμ₁ hμ₂
  obtain rfl : g₂ = g₁ := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₂ hσ₂
  obtain ⟨f₃, g₃, hμ₃, hσ₃, r₃, hr₃, rfl⟩ := hr₂
  obtain rfl : f₁ = f₃ := isMutation_unique hμ₁ hμ₃
  obtain rfl : g₃ = g₂ := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₃ hσ₃
  obtain ⟨f₄, g₄, hμ₄, hσ₄, r₄, hr₄, rfl⟩ := hr₃
  obtain rfl : f₁ = f₄ := isMutation_unique hμ₁ hμ₄
  obtain rfl : g₄ = g₃ := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₄ hσ₄
  obtain ⟨f₅, g₅, hμ₅, hσ₅, r₅, hr₅, rfl⟩ := hr₄
  obtain rfl : f₁ = f₅ := isMutation_unique hμ₁ hμ₅
  obtain rfl : g₅ = g₄ := eq_of_isMutation_of_isIsomorphism_swap hI hd hε hε' hμ₅ hσ₅
  obtain ⟨-, rfl⟩ := hr₅
  have h5 := comp_five_eq_id hd hij hI hε (Equiv.swap_apply_left i j)
    (Equiv.swap_apply_right i j) hμ₁ hσ₁ _ rfl
  refine (doublePathFunctor_map_step hμ₁ hσ₁ _).trans ?_
  refine (congrArg (fun t => _ ≫ t) (doublePathFunctor_map_step hμ₂ hσ₂ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (doublePathFunctor_map_step hμ₃ hσ₃ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ t) (doublePathFunctor_map_step hμ₄ hσ₄ _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) (doublePathFunctor_map_step hμ₅ hσ₅ _)).trans ?_
  rw [eqToHom_refl]
  exact (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ t) (doublePathFunctor.map_id _)).trans
    (iterate_op_comp_eq_id _ h5)

end Walk

section Existence

/-- The relations of the groupoid hold for the doubles at the feeds equivalent to the feed of
type `A₂`: the only polygon relations with `i ≠ j` at these feeds are pentagon relations. -/
theorem isDoubleCompatible_a2Feed : IsDoubleCompatible a2Feed := fun x hx => by
  obtain ⟨hc, hd, hε⟩ := isTypeA2_of_isEquivalent hx
  refine ⟨hd, fun y p q h => doublePathFunctor_eq_of_saturatedRel x y p q h
    fun _ a b p' w hab h1 h2 hw => ?_⟩
  have hp' : p' = 1 := by
    have h3 := hε a b hab
    rw [h2, abs_neg, Nat.abs_cast] at h3
    exact Fin.ext (by exact_mod_cast h3)
  subst hp'
  have hI : ∀ c : x.1, c = a ∨ c = b := fun c => by
    obtain ⟨z, -, hz⟩ := (Nat.card_eq_two_iff' a).1 hc
    by_cases hca : c = a
    · exact Or.inl hca
    · exact Or.inr ((hz c hca).trans (hz b (Ne.symm hab)).symm)
  exact doublePathFunctor_of_isPolygonWalk_five hd hab hI (by simpa using h2) w hw

/-- The pentagon relation occurs at the feed of type `A₂`, where `ε 1 0 = -1`: for every `n`
there is a formal composite `(σ ∘ μ) ^ n` from the feed to itself, `μ` being the mutation in the
direction `1` and `σ` the transposition of the two indices. -/
theorem exists_isPolygonWalk_a2Feed (n : ℕ) :
    ∃ w : (Paths.of IndexedFeed.{0}).obj a2Feed ⟶ (Paths.of IndexedFeed.{0}).obj a2Feed,
      IsPolygonWalk (I := FintypeCat.of (Fin 2)) 1 0 n a2Feed.2 a2Feed.2 w := by
  induction n with
  | zero => exact ⟨𝟙 _, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    let f' : RationalFeed (Fin 2) :=
      { ε := !![0, -1; 1, 0]
        d := fun _ => 1
        d_pos := fun _ => one_pos
        skew := fun a b => by fin_cases a <;> fin_cases b <;> simp }
    have hμ : a2Feed.2.IsMutation f' (1 : Fin 2) (Equiv.refl (Fin 2)) := by
      refine ⟨fun _ => rfl, fun (a b : Fin 2) => ?_, fun (a b : Fin 2) => ?_,
        fun (a b : Fin 2) => ?_⟩ <;>
        fin_cases a <;> fin_cases b <;> simp [a2Feed, f'] <;> rfl
    have hσ : f'.IsIsomorphism a2Feed.2 (Equiv.swap (1 : Fin 2) 0) := by
      refine ⟨fun (a b : Fin 2) => ?_, fun _ => rfl⟩
      fin_cases a <;> fin_cases b <;> simp [a2Feed, f'] <;> rfl
    exact ⟨_, f', a2Feed.2, hμ, hσ, r, hr, rfl⟩

/-- The feed of type `A₂`, with two indices, `ε 0 1 = 1` and multipliers `1`, has a quantum
double: its quantum mutations satisfy the pentagon relation. -/
theorem exists_isQuantumDouble_a2Feed :
    ∃ F : SaturatedCoordinateGroupoid a2Feed ⥤ QuantumTorusCatᵒᵖ, IsQuantumDouble a2Feed F :=
  ⟨pathDouble isDoubleCompatible_a2Feed, isQuantumDouble_pathDouble isDoubleCompatible_a2Feed⟩

end Existence

end IsQuantumDouble

end Cluster
