import Canon.Lemmas.Vertex.CommutativeFields
import Canon.Lemmas.Vertex.Dong

/-!
# The existence theorem for vertex algebras

Let fields on `V` be mutually local, covariant for a translation operator and create states from the
vacuum, and let their modes generate `V` from the vacuum. Then there is one field for every vector,
again with these properties, and the field of `a₍ᵣ₎ b` is the `r`-th product of those of `a` and
`b`.
-/

noncomputable section

namespace VertexOperator.Local

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem bddBelow_identity (x : V) :
    BddBelow (Function.support fun k : ℤ => (if k = 0 then (1 : Module.End R V) else 0) x) :=
  ⟨0, fun k hk => by
    by_contra h
    exact hk (by
      dsimp only
      rw [if_neg (by omega), LinearMap.zero_apply])⟩

variable (R V) in
/-- The identity as a field. -/
def identity : VertexOperator R V :=
  VertexOperator.of_coeff (fun k => if k = 0 then 1 else 0) bddBelow_identity

theorem ncoeff_identity (n : ℤ) : ncoeff (identity R V) n = if n = -1 then 1 else 0 := by
  rw [identity, ncoeff_of_coeff]
  exact if_congr (by omega) rfl rfl

theorem isLocal_identity (A : VertexOperator R V) : IsLocal (identity R V) A :=
  isLocal_of_forall 0 fun m n => by
    rw [commutatorExpansion_zero, ncoeff_identity]
    split_ifs <;> simp

/-- The product of index `-2` with the identity is the derivative. -/
theorem ncoeff_product_identity (A : VertexOperator R V) (n : ℤ) :
    ncoeff (product A (identity R V) (-2)) n = -n • ncoeff A (n - 1) := by
  have hc : ∀ k : ℕ, (-1) ^ k * Ring.choose (-2 : ℤ) k = k + 1 := fun k => by
    rw [Ring.choose_neg', Ring.multichoose_two, Units.smul_def, Int.coe_negOnePow_natCast,
      smul_eq_mul, ← mul_assoc, ← mul_pow]
    simp
  ext v
  rw [ncoeff_product, commutatorExpansion_apply, LinearMap.smul_apply,
    Int.negOnePow_even (-2) ⟨-1, rfl⟩, Units.val_one, one_smul]
  simp only [expansion]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [finsum_eq_single _ k fun j hj => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero],
      finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, smul_zero],
      hc, ncoeff_identity, if_pos (by omega), Module.End.one_apply, sub_zero]
    congr 2 <;> ring_nf
  · rw [finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero],
      finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, smul_zero],
      sub_zero, neg_zero, zero_smul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero],
      finsum_eq_single _ k fun j hj => by
        rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply, smul_zero],
      hc, ncoeff_identity, if_pos (by omega), Module.End.one_apply, zero_sub, neg_smul]
    congr 3
    ring_nf

variable (vac : V) (T : Module.End R V)

/-- The fields which create a state from the vacuum `vac`, are covariant for the translation
operator `T` and are local with the fields of `S`. -/
def localFields (S : Set (VertexOperator R V)) : Submodule R (VertexOperator R V) where
  carrier := {A | (∀ n, 0 ≤ n → ncoeff A n vac = 0) ∧
    (∀ n v, T (ncoeff A n v) = ncoeff A n (T v) - n • ncoeff A (n - 1) v) ∧ ∀ B ∈ S, IsLocal A B}
  add_mem' {A B} hA hB := by
    refine ⟨fun n hn => ?_, fun n v => ?_, fun C hC => (hA.2.2 C hC).add (hB.2.2 C hC)⟩
    · rw [map_add, Pi.add_apply, LinearMap.add_apply, hA.1 n hn, hB.1 n hn, add_zero]
    · simp only [map_add, Pi.add_apply, LinearMap.add_apply, hA.2.1, hB.2.1, smul_add]
      abel
  zero_mem' := by
    refine ⟨fun n _ => ?_, fun n v => ?_, fun C _ => ?_⟩
    · rw [map_zero, Pi.zero_apply, LinearMap.zero_apply]
    · simp
    · simpa using (isLocal_identity C).smul 0
  smul_mem' c A hA := by
    refine ⟨fun n hn => ?_, fun n v => ?_, fun C hC => (hA.2.2 C hC).smul c⟩
    · rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, hA.1 n hn, smul_zero]
    · simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, hA.2.1, smul_sub]
      rw [smul_comm c n]

variable {vac T} {S : Set (VertexOperator R V)}

/-- The commutator with the translation operator is a derivative. -/
theorem translation_commutatorExpansion {A B : VertexOperator R V}
    (hA : ∀ n v, T (ncoeff A n v) = ncoeff A n (T v) - n • ncoeff A (n - 1) v)
    (hB : ∀ n v, T (ncoeff B n v) = ncoeff B n (T v) - n • ncoeff B (n - 1) v) (r m n : ℤ) (v : V) :
    T (commutatorExpansion A B r m n v) = commutatorExpansion A B r m n (T v) -
      (m • commutatorExpansion A B r (m - 1) n v + n • commutatorExpansion A B r m (n - 1) v) := by
  have key : ∀ {A B : VertexOperator R V},
      (∀ n v, T (ncoeff A n v) = ncoeff A n (T v) - n • ncoeff A (n - 1) v) →
      (∀ n v, T (ncoeff B n v) = ncoeff B n (T v) - n • ncoeff B (n - 1) v) → ∀ m n : ℤ,
      T (expansion (fun p q => ncoeff A p (ncoeff B q v)) r m n) =
        expansion (fun p q => ncoeff A p (ncoeff B q (T v))) r m n -
          (m • expansion (fun p q => ncoeff A p (ncoeff B q v)) r (m - 1) n +
            n • expansion (fun p q => ncoeff A p (ncoeff B q v)) r m (n - 1)) := by
    intro A B hA hB m n
    have h := map_expansion T.toAddMonoidHom (isBounded_comp A B v) r m n
    rw [LinearMap.toAddMonoidHom_coe] at h
    rw [h, ← expansion_derivative (isBounded_comp A B v),
      ← expansion_sub (isBounded_comp A B (T v)) (isBounded_derivative (isBounded_comp A B v))]
    congr 1
    funext p q
    rw [hA, hB, map_sub, map_zsmul]
    abel
  simp only [commutatorExpansion_apply, map_sub, map_zsmul, key hA hB, key hB hA, smul_sub,
    smul_add]
  rw [smul_comm n, smul_comm m]
  abel

theorem ncoeff_product_vacuum {A B : VertexOperator R V} (hA : ∀ n, 0 ≤ n → ncoeff A n vac = 0)
    (hB : ∀ n, 0 ≤ n → ncoeff B n vac = 0) (r : ℤ) {n : ℤ} (hn : 0 ≤ n) :
    ncoeff (product A B r) n vac = 0 := by
  rw [ncoeff_product, commutatorExpansion_apply, expansion, expansion,
    finsum_eq_zero_of_forall_eq_zero fun j => by rw [hB _ (by omega), map_zero, smul_zero],
    finsum_eq_zero_of_forall_eq_zero fun j => by rw [hA _ (by omega), map_zero, smul_zero],
    smul_zero, sub_zero]

/-- The state of a product of two fields. -/
theorem ncoeff_product_neg_one_vacuum {A B : VertexOperator R V}
    (hA : ∀ n, 0 ≤ n → ncoeff A n vac = 0) (hB : ∀ n, 0 ≤ n → ncoeff B n vac = 0) (r : ℤ) :
    ncoeff (product A B r) (-1) vac = ncoeff A r (ncoeff B (-1) vac) := by
  rw [ncoeff_product, commutatorExpansion_apply, expansion, expansion,
    finsum_eq_single _ 0 fun j hj => by rw [hB _ (by omega), map_zero, smul_zero],
    finsum_eq_zero_of_forall_eq_zero fun j => by rw [hA _ (by omega), map_zero, smul_zero],
    smul_zero, sub_zero]
  simp

theorem product_mem_localFields {A B : VertexOperator R V} (hA : A ∈ localFields vac T S)
    (hB : B ∈ localFields vac T S) (hAB : IsLocal A B) (r : ℤ) :
    product A B r ∈ localFields vac T S := by
  refine ⟨fun n hn => ncoeff_product_vacuum hA.1 hB.1 r hn, fun n v => ?_,
    fun C hC => hAB.product (hA.2.2 C hC) (hB.2.2 C hC) r⟩
  rw [ncoeff_product, ncoeff_product, translation_commutatorExpansion hA.2.1 hB.2.1, zero_smul,
    zero_add]

theorem identity_mem_localFields : identity R V ∈ localFields vac T S := by
  refine ⟨fun n hn => ?_, fun n v => ?_, fun C _ => isLocal_identity C⟩
  · rw [ncoeff_identity, if_neg (by omega), LinearMap.zero_apply]
  · rw [ncoeff_identity, ncoeff_identity]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg (show n - 1 ≠ -1 by omega), LinearMap.zero_apply, smul_zero, sub_zero]
      split_ifs <;> simp

/-- **Goddard's uniqueness theorem**: a field is determined by its state. -/
theorem eq_zero_of_mem_localFields [IsAddTorsionFree V] (hT : T vac = 0)
    (hgen : ∀ W : Submodule R V, vac ∈ W → (∀ B ∈ S, ∀ n, ∀ v ∈ W, ncoeff B n v ∈ W) → W = ⊤)
    {A : VertexOperator R V} (hA : A ∈ localFields vac T S) (h : ncoeff A (-1) vac = 0) :
    A = 0 := by
  have hneg : ∀ k : ℕ, ncoeff A (-k - 1) vac = 0 := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have h1 := hA.2.1 (-k - 1) vac
      rw [ih, map_zero, hT, map_zero, zero_sub, eq_comm, neg_eq_zero,
        IsAddTorsionFree.zsmul_eq_zero_iff_right (by omega)] at h1
      rwa [show -((k + 1 : ℕ) : ℤ) - 1 = -k - 1 - 1 by push_cast; ring]
  have hvac : ∀ n, ncoeff A n vac = 0 := fun n => by
    rcases le_or_gt 0 n with hn | hn
    · exact hA.1 n hn
    · have := hneg (-n - 1).toNat
      rwa [show -((-n - 1).toNat : ℤ) - 1 = n by omega] at this
  have htop := hgen (⨅ n, LinearMap.ker (ncoeff A n)) (by simpa [Submodule.mem_iInf] using hvac)
    fun B hB q v hv => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      obtain ⟨N, hN⟩ := hA.2.2 B hB
      intro p
      refine eq_zero_of_expansion_eq_zero (isBounded_comp A B v) (r := N) (fun m n => ?_) p q
      have h1 := LinearMap.congr_fun (hN N le_rfl m n) v
      rw [commutatorExpansion_apply, LinearMap.zero_apply] at h1
      rw [sub_eq_zero.1 h1, expansion, finsum_eq_zero_of_forall_eq_zero fun j => by
        rw [hv, map_zero, smul_zero], smul_zero]
  refine ext_ncoeff fun n => LinearMap.ext fun v => ?_
  have hv : v ∈ ⨅ n, LinearMap.ker (ncoeff A n) := htop ▸ Submodule.mem_top
  rw [map_zero]
  exact (Submodule.mem_iInf _).1 hv n

/-- **Existence theorem** for vertex algebras. -/
theorem exists_stateField [IsAddTorsionFree V] (hT : T vac = 0) (hS : S ⊆ localFields vac T S)
    (hgen : ∀ W : Submodule R V, vac ∈ W → (∀ B ∈ S, ∀ n, ∀ v ∈ W, ncoeff B n v ∈ W) → W = ⊤) :
    ∃ Y : V →ₗ[R] VertexOperator R V, Y vac = identity R V ∧
      (∀ A ∈ S, Y (ncoeff A (-1) vac) = A) ∧ (∀ a, ncoeff (Y a) (-1) vac = a) ∧
      (∀ a, Y a ∈ localFields vac T (Set.range Y)) ∧
      ∀ a b r, Y (ncoeff (Y a) r b) = product (Y a) (Y b) r := by
  let G := localFields vac T (localFields vac T S : Set (VertexOperator R V))
  have hGS : ∀ A ∈ G, A ∈ localFields vac T S := fun A hA =>
    ⟨hA.1, hA.2.1, fun B hB => hA.2.2 B (hS hB)⟩
  have hSG : ∀ A ∈ S, A ∈ G := fun A hA =>
    ⟨(hS hA).1, (hS hA).2.1, fun B hB => (hB.2.2 A hA).symm⟩
  have hprod : ∀ A ∈ G, ∀ B ∈ G, ∀ r, product A B r ∈ G := fun A hA B hB r =>
    product_mem_localFields hA hB (hA.2.2 B (hGS B hB)) r
  let s : G →ₗ[R] V := LinearMap.applyₗ vac ∘ₗ LinearMap.proj (-1) ∘ₗ ncoeff ∘ₗ G.subtype
  have hs : ∀ A : G, s A = ncoeff A.1 (-1) vac := fun A => rfl
  have hinj : Function.Injective s := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun A hA =>
    Subtype.ext (eq_zero_of_mem_localFields hT hgen (hGS A.1 A.2) hA)
  have hsurj : Function.Surjective s := by
    rw [← LinearMap.range_eq_top]
    refine hgen _ ⟨⟨identity R V, identity_mem_localFields⟩, ?_⟩ ?_
    · rw [hs, ncoeff_identity, if_pos rfl, Module.End.one_apply]
    · rintro B hB n _ ⟨A, rfl⟩
      exact ⟨⟨product B A n, hprod B (hSG B hB) A.1 A.2 n⟩,
        ncoeff_product_neg_one_vacuum (hSG B hB).1 A.2.1 n⟩
  let e := LinearEquiv.ofBijective s ⟨hinj, hsurj⟩
  have he : ∀ a, ncoeff (e.symm a).1 (-1) vac = a := fun a => e.apply_symm_apply a
  have hY : ∀ A (hA : A ∈ G), (e.symm (ncoeff A (-1) vac)).1 = A := fun A hA =>
    congrArg Subtype.val (e.symm_apply_apply ⟨A, hA⟩)
  refine ⟨G.subtype ∘ₗ e.symm.toLinearMap, ?_, fun A hA => hY A (hSG A hA), he, fun a => ?_,
    fun a b r => ?_⟩
  · have h := hY (identity R V) identity_mem_localFields
    rwa [ncoeff_identity, if_pos rfl, Module.End.one_apply] at h
  · refine ⟨(e.symm a).2.1, (e.symm a).2.2.1, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (e.symm a).2.2.2 _ (hGS _ (e.symm b).2)
  · have h := hY _ (hprod _ (e.symm a).2 _ (e.symm b).2 r)
    rwa [ncoeff_product_neg_one_vacuum (e.symm a).2.1 (e.symm b).2.1, he] at h

end VertexOperator.Local
