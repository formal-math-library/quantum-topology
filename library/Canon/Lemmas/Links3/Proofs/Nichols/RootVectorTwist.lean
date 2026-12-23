/-
The root vectors of the positive part of a braiding of finite Cartan type.
-/
import Canon.Lemmas.Links3.Proofs.Nichols.Multidegree
import Canon.Lemmas.Links3.Proofs.Nichols.RootOfUnityType
import Canon.Published3.Nichols.RootVector

/-!
# Root vectors of a braiding of finite Cartan type

The proofs on pointed Hopf algebras take the free algebra modulo the Serre elements of a braiding of
finite Cartan type at a root of unity.  Its root vectors are twists of chosen preimages of Lusztig's
root vectors of a quantized enveloping algebra.  They are root vectors in the official sense, and in
this quotient there are no others, up to scalars.  The same holds for their `l`-th powers.

## Main results

In the namespace `Published3.Links.RootVectorTwist`:

* `twist_eq_lift`: the official twist by a matrix and the one of the proofs.
* `isRootVector_rootVector`, `isRootVector_iff`: the root vectors.
* `isRootPower_z`, `isRootPower_iff`: their powers.
-/

open GarsideBaxter.FiniteGeneration.Pointed QuantumGroup FreeAlgebra

namespace Published3.Links.RootVectorTwist

variable {k ι : Type*} [Field k] (σ : ι → ι → kˣ)

/-- The twist of the proofs on a word. -/
theorem twist_wordProd (w : List ι) :
    twist (fun i j => (σ i j : k)) (wordProd w) = (Nichols.wordTwist σ w : k) • wordProd w := by
  induction w with
  | nil => simp [Nichols.wordTwist]
  | cons i w ih =>
    rw [wordProd_cons, twist_ι_mul, ih, map_smul, scaleHom_wordProd, smul_smul, mul_smul_comm,
      Nichols.wordTwist, mul_comm, Units.val_mul]
    congr 2
    rw [← Units.coeHom_apply (List.prod _), map_list_prod, List.map_map]
    rfl

/-- The twisted evaluation is the twist of the proofs, followed by the evaluation. -/
theorem twist_eq_lift {B : Type*} [Ring B] [Algebra k B] (e : ι → B) (u : FreeAlgebra k ι) :
    Nichols.twist σ e u = lift k e (twist (fun i j => (σ i j : k)) u) := by
  refine LinearMap.congr_fun (f := Nichols.twist σ e)
    (g := (lift k e).toLinearMap ∘ₗ twist fun i j => (σ i j : k))
    ((basisFreeMonoid k ι).ext fun w => ?_) u
  have h : basisFreeMonoid k ι w = wordProd w.toList := by
    rw [wordProd, ← FreeMonoid.lift_apply]
    simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid, MonoidAlgebra.lift_single]
  rw [LinearMap.comp_apply, h, twist_wordProd, ← h, Nichols.twist, Module.Basis.constr_basis, h,
    map_smul, AlgHom.toLinearMap_apply, wordProd, map_list_prod, List.map_map]
  congr 3
  funext i
  simp

variable {σ}

/-- For a symmetric matrix the scalar of a word only depends on the letters. -/
theorem wordTwist_perm {u v : List ι} (h : u.Perm v) (hσ : ∀ i ∈ u, ∀ j ∈ u, σ i j = σ j i) :
    Nichols.wordTwist σ u = Nichols.wordTwist σ v := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    rw [Nichols.wordTwist, Nichols.wordTwist, (h.map _).prod_eq,
      ih fun a ha b hb => hσ a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)]
  | swap i j u =>
    rw [Nichols.wordTwist, Nichols.wordTwist, Nichols.wordTwist, Nichols.wordTwist, List.map_cons,
      List.map_cons, List.prod_cons, List.prod_cons, hσ j (by simp) i (by simp)]
    ac_rfl
  | trans h _ ih ih' =>
    exact (ih hσ).trans (ih' fun a ha b hb => hσ a (h.mem_iff.2 ha) b (h.mem_iff.2 hb))

variable [DecidableEq ι]

/-- A symmetric twist multiplies the elements of one degree by a scalar. -/
theorem exists_twist_eq_smul {β : ι → ℤ} (hσ : ∀ i j, β i ≠ 0 → β j ≠ 0 → σ i j = σ j i) :
    ∃ t : kˣ, ∀ p ∈ freePiece k β, twist (fun i j => (σ i j : k)) p = (t : k) • p := by
  by_cases h : ∃ u : List ι, wordDegree u = β
  · obtain ⟨u, rfl⟩ := h
    have hu (i : ι) (hi : i ∈ u) : wordDegree u i ≠ 0 := by
      simpa [wordDegree, List.count_eq_zero] using hi
    refine ⟨Nichols.wordTwist σ u, fun p hp => ?_⟩
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨v, hv, rfl⟩ := hp
      have huv : u.Perm v :=
        List.perm_iff_count.2 fun i => Nat.cast_injective (R := ℤ) (congrFun hv i).symm
      rw [twist_wordProd, wordTwist_perm huv fun i hi j hj => hσ i j (hu i hi) (hu j hj)]
    | zero => rw [map_zero, smul_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul c a _ ha => rw [map_smul, ha, smul_comm]
  · refine ⟨1, fun p hp => ?_⟩
    rw [freePiece, show {w : List ι | wordDegree w = β} = ∅ from
      Set.eq_empty_of_forall_notMem fun u hu => h ⟨u, hu⟩, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hp
    rw [hp, map_zero, smul_zero]

/-- The parts of the free algebra. -/
theorem freePiece_eq (ν : ι →₀ ℤ) :
    freePiece k ν = Nichols.multidegreePart k (FreeAlgebra.ι k) ν := by
  refine congrArg _ (Set.ext fun a => exists_congr fun w => and_congr ?_ Iff.rfl)
  rw [Set.mem_ofPred_eq, NullQuotient.wordDegree_eq, DFunLike.coe_fn_eq]

variable [Fintype ι] (P : PositiveDatum k ι) (r : Fin P.w.length)

/-- At the root of unity the presented algebra maps injectively to the specialised form. -/
theorem specHom_injective : Function.Injective (Uq.specHom P.isGoodValue) := by
  have hl := P.one_lt
  choose T hTE hTF hTK using Uq.exists_braidEnd P.finite hl P.odd P.coprime P.primitive P.isolated
  exact (Uq.specHom_bijective P.finite P.isGoodValue fun i => ⟨T i, hTE i⟩).1

/-- The evaluation in the specialised form. -/
theorem specHom_lift (u : FreeAlgebra k ι) :
    Uq.specHom P.isGoodValue (lift k (Uq.E k P.ζ (RootDatum.rootLattice P.C)) u) =
      toSpec P.C P.ζ u :=
  DFunLike.congr_fun (f := (Uq.specHom P.isGoodValue).comp (lift k (Uq.E k P.ζ _)))
    (FreeAlgebra.hom_ext (funext fun j => by simp [Uq.specHom_E])) u

/-- The preimages of the root vectors that the proofs choose. -/
theorem lift_baseRootVector : lift k (Uq.E k P.ζ (RootDatum.rootLattice P.C)) (P.baseRootVector r) =
    Uq.posRootVector k P.ζ P.C P.w r := by
  apply specHom_injective P
  rw [specHom_lift, P.toSpec_baseRootVector, Uq.posRootVector, map_rootVectorE]
  simp only [Uq.specHom_E, Uq.specHom_F, Uq.specHom_K]
  rfl

open RootOfUnityType (entry)

/-- The twisting scalars, as units. -/
noncomputable def gammaUnit (i j : ι) : kˣ :=
  Units.mk0 (P.gamma i j) (P.gamma_ne_zero i j)

/-- The twisting scalars compare the two braidings. -/
theorem entry_mul_gammaUnit (i j : ι) :
    entry P i j * gammaUnit P i j = P.ζ ^ P.C.pairing i j * gammaUnit P j i :=
  Units.ext (P.q_mul_gamma i j)

/-- **Root vectors.**  The root vectors of the proofs give official ones in every algebra with
generators `x i`. -/
theorem isRootVector_rootVector {A : Type*} [Ring A] [Algebra k A] (x : ι → A) :
    Nichols.IsRootVector (entry P) P.C P.ζ P.w r x (lift k x (P.rootVector r)) := by
  refine ⟨P.rootVector r, ?_, rfl, fun i j => (gammaUnit P i j)⁻¹, 1, fun i _ j _ => ?_, ?_⟩
  · rw [← freePiece_eq]
    simpa only [P.cast_rootDegree] using P.rootVector_mem r
  · rw [← mul_inv_eq_iff_eq_mul, inv_inv, mul_right_comm, ← entry_mul_gammaUnit,
      mul_inv_cancel_right]
  · have h : (fun i j => (((gammaUnit P i j)⁻¹ : kˣ) : k)) * P.gamma = 1 :=
      funext fun i => funext fun j => (gammaUnit P i j).inv_mul
    rw [twist_eq_lift, PositiveDatum.rootVector, twist_twist, h, twist_one_matrix,
      lift_baseRootVector, one_smul]

/-- **Root vectors of the quotient.**  In the free algebra modulo the Serre elements the official
root vectors are the multiples of those of the proofs. -/
theorem isRootVector_iff {y : SerreQuotient P.q P.C.serreExp} :
    Nichols.IsRootVector (entry P) P.C P.ζ P.w r (fun i => P.proj (FreeAlgebra.ι k i)) y ↔
      ∃ c : kˣ, y = (c : k) • P.proj (P.rootVector r) := by
  have hx : lift k (fun i => P.proj (FreeAlgebra.ι k i)) = P.proj :=
    FreeAlgebra.hom_ext (funext fun i => lift_ι_apply _ i)
  constructor
  · rintro ⟨p, hp, rfl, σ, c, hσ, h⟩
    have hs (i j : ι) (hi : P.C.wordRoot P.w r i ≠ 0) (hj : P.C.wordRoot P.w r j ≠ 0) :
        gammaUnit P i j * σ i j = gammaUnit P j i * σ j i := by
      have h1 := hσ i (Finsupp.mem_support_iff.2 hi) j (Finsupp.mem_support_iff.2 hj)
      have h2 := entry_mul_gammaUnit P i j
      refine mul_left_cancel (a := entry P i j * P.ζ ^ P.C.pairing i j) ?_
      calc _ = (entry P i j * gammaUnit P i j) * (P.ζ ^ P.C.pairing i j * σ i j) := by ac_rfl
        _ = (P.ζ ^ P.C.pairing i j * gammaUnit P j i) * (entry P i j * σ j i) := by rw [h1, h2]
        _ = _ := by ac_rfl
    obtain ⟨t, ht⟩ := exists_twist_eq_smul (σ := fun i j => gammaUnit P i j * σ i j) hs
    have h3 : toSpec P.C P.ζ
        (twist (fun i j => (σ i j : k)) p - (c : k) • P.baseRootVector r) = 0 := by
      rw [← specHom_lift, map_sub, ← twist_eq_lift, h, map_smul, lift_baseRootVector,
        Units.smul_def, sub_self, map_zero]
    have h4 := P.proj_twist_eq_zero_iff.2 h3
    rw [map_sub, map_smul, twist_twist, map_sub, map_smul, sub_eq_zero] at h4
    rw [← freePiece_eq] at hp
    refine ⟨t⁻¹ * c, ?_⟩
    rw [hx, Units.val_mul, mul_smul, PositiveDatum.rootVector, ← h4]
    have h5 : twist (P.gamma * fun i j => (σ i j : k)) p = (t : k) • p := ht p hp
    rw [h5, map_smul, smul_smul, Units.inv_mul, one_smul]
  · rintro ⟨c, rfl⟩
    obtain ⟨p, hp, hp', σ, c', hσ, h⟩ :=
      isRootVector_rootVector P r fun i => P.proj (FreeAlgebra.ι k i)
    refine ⟨(c : k) • p, Submodule.smul_mem _ _ hp, ?_, σ, c * c', hσ, ?_⟩
    · rw [map_smul, hp', hx]
    · rw [map_smul, h, mul_smul, Units.smul_def c]

/-- The order of the diagonal entries. -/
theorem orderOf_entry (i : ι) : orderOf (entry P i i) = P.l := by
  have h : entry P i i = P.ζ ^ (2 * P.C.d i) := (RootOfUnityType.isCartanTypeAt P).diag i
  rw [h, Nat.Coprime.orderOf_pow, ← RootOfUnityType.l_eq_orderOf]
  rw [← RootOfUnityType.l_eq_orderOf]
  exact Nat.Coprime.mul_right P.odd.coprime_two_right (P.coprime i)

/-- **Powers.**  The powers of the root vectors of the proofs are official ones in every algebra
with generators `x i`. -/
theorem isRootPower_z {A : Type*} [Ring A] [Algebra k A] (x : ι → A) :
    Nichols.IsRootPower (entry P) P.C P.ζ P.w r x (lift k x (P.z r)) :=
  ⟨_, isRootVector_rootVector P r x, by rw [orderOf_entry, PositiveDatum.z, map_pow]⟩

/-- **Powers in the quotient.**  In the free algebra modulo the Serre elements the official powers
are the multiples of those of the proofs by `l`-th powers. -/
theorem isRootPower_iff {y : SerreQuotient P.q P.C.serreExp} :
    Nichols.IsRootPower (entry P) P.C P.ζ P.w r (fun i => P.proj (FreeAlgebra.ι k i)) y ↔
      ∃ c : kˣ, y = (c : k) ^ P.l • P.proj (P.z r) := by
  simp only [Nichols.IsRootPower, isRootVector_iff, orderOf_entry]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by rw [smul_pow, PositiveDatum.z, map_pow]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, by rw [smul_pow, PositiveDatum.z, map_pow]⟩

end Published3.Links.RootVectorTwist
