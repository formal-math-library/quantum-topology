/-
Injectivity of the Schrader–Shapiro homomorphism and of its descent.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPaths
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathForm
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular
import Canon.Lemmas.QuantumTorus.ScalarMonomial

/-!
# Injectivity of the cluster embedding

A homomorphism from the Drinfeld double with the Schrader–Shapiro values on the generators is
injective, and so is the induced homomorphism from `U_q` to the quotient of the torus by the
images of the `K i K' i` set to `1`.  The input is the value of the form of the disc between
partial exponents of neighbouring and of distant paths of one system, and the centrality of the
exponents of the `K i K' i`.
-/

namespace QuantumGroup.ClusterRealisation

open Skein Skein.QuantumTorus Cluster TypeAStraightening

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ} [NeZero n]

/-- The exponent of a product of powers of the `K i` and `K' i`. -/
noncomputable def unitExponent (a : Fin (n + n) → ℤ) : DiscVertex n → ℤ :=
  ∑ i, a i • Fin.append exponentK exponentK' i

/-- The coefficient function on the `V` side of a vector on the `K i` and `K' i`. -/
def leftCoeff (a : Fin (n + n) → ℤ) : Fin n → ℤ := fun l => a (Fin.castAdd n l)

/-- The coefficient function on the `Λ` side of a vector on the `K i` and `K' i`. -/
def rightCoeff (a : Fin (n + n) → ℤ) : Fin n → ℤ := fun l => a (Fin.natAdd n l.rev)

/-- The exponent of `K i` is the full partial exponent of its `V`-path. -/
theorem exponentK_eq (i : Fin n) :
    exponentK i = discPartial n false i (((i : ℕ) + 1 : ℕ) : ℤ) := by
  rw [discPartial_eq false i.isLt (by omega), exponentK]
  congr 1
  omega

/-- The exponent of `K' i` is the full partial exponent of the `Λ`-path of `θ i`. -/
theorem exponentK'_eq (i : Fin n) :
    exponentK' i = discPartial n true i.rev (((i.rev : ℕ) + 1 : ℕ) : ℤ) := by
  rw [discPartial_eq true i.rev.isLt (by omega), exponentK']
  congr 1
  omega

/-- The exponent of a product of powers as a combination of full paths. -/
theorem unitExponent_eq (a : Fin (n + n) → ℤ) :
    unitExponent a = ∑ l : Fin n, leftCoeff a l • discPartial n false l (((l : ℕ) + 1 : ℕ) : ℤ) +
      ∑ j : Fin n, rightCoeff a j • discPartial n true j (((j : ℕ) + 1 : ℕ) : ℤ) := by
  rw [unitExponent, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left, exponentK_eq]; rfl
  · refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_)
    rw [Fin.append_right, exponentK'_eq]
    simp [rightCoeff]

/-- The values of the form that make the images of the generators path sums. -/
structure HasPathFormValues (n : ℕ) [NeZero n] : Prop where
  /-- Distant paths of one system commute. -/
  far : ∀ s l l', l + 1 < l' → l' < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange l',
    quiverForm (discMatrix n) (discPartial n s l t) (discPartial n s l' r) = 0
  /-- Neighbouring paths of one system have the value `±1`. -/
  near : ∀ s l, l + 1 < n → ∀ t ∈ pathRange l, ∀ r ∈ pathRange (l + 1),
    quiverForm (discMatrix n) (discPartial n s (l + 1) r) (discPartial n s l t) =
      if IsBelow r t then 1 else -1

/-- The images of the generators are path sums: the sum over the initial segments of a path. -/
theorem sum_Icc_eq_sum_pathRange (s : Bool) {l : ℕ} (hl : l < n) :
    ∑ j ∈ Finset.Icc 1 (2 * l + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s ⟨l, hl⟩ j) =
      ∑ r ∈ pathRange l, e v (quiverForm (discMatrix n)) (discPartial n s l r) := by
  refine Finset.sum_bij' (fun (j : ℕ) _ => (j : ℤ) - l - 2) (fun r _ => (r + l + 2).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    simp only [pathRange, Finset.mem_Ico]
    omega
  · intro r hr
    simp only [pathRange, Finset.mem_Ico] at hr
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    omega
  · intro r hr
    simp only [pathRange, Finset.mem_Ico] at hr
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [discPartial_eq s hl (by omega)]
    congr 2
    omega

/-- An algebra map that sends the `K_i` to scalar monomials sends every `K μ` to one. -/
theorem isScalarMonomial_map_K {m : ℕ} {C : CartanDatum (Fin m)} {q : kˣ} {Λ : Type*}
    [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
    (g : Uq k q (RootDatum.rootLattice C) →ₐ[k] QuantumTorus k v ω) {x : Fin m → Λ}
    (hx : ∀ i, IsScalarMonomial (g (Uq.K k q _ (Finsupp.single i 1))) (x i))
    (μ : Fin m →₀ ℤ) :
    IsScalarMonomial (g (Uq.K k q _ μ)) (∑ i, μ i • x i) := by
  induction μ using Finsupp.induction_linear with
  | zero => simpa [Uq.K_zero] using isScalarMonomial_one (q := v) (ω := ω)
  | add a b ha hb =>
    rw [← Uq.K_mul_K, map_mul]
    simpa [add_smul, Finset.sum_add_distrib] using ha.mul hb
  | single i c =>
    set u : (QuantumTorus k v ω)ˣ :=
      Units.map (g : _ →* _) (Uq.isUnit_K (k := k) (q := q) (R := RootDatum.rootLattice C)
        (Finsupp.single i 1)).unit with hu
    have hKc : ((u ^ c : (QuantumTorus k v ω)ˣ) : QuantumTorus k v ω) =
        g (Uq.K k q _ (Finsupp.single i c)) := by
      induction c using Int.induction_on with
      | zero => simp [Uq.K_zero]
      | succ c ih =>
        rw [zpow_add_one, Units.val_mul, ih, Finsupp.single_add, ← Uq.K_mul_K, map_mul]
        rfl
      | pred c ih =>
        rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, Finsupp.single_add,
          ← Uq.K_mul_K, map_mul]
        congr 1
        refine Units.inv_eq_of_mul_eq_one_right ?_
        show g (Uq.K k q _ (Finsupp.single i 1)) * _ = 1
        rw [← map_mul, Uq.K_mul_K, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero,
          Uq.K_zero, map_one]
    have hz := (show IsScalarMonomial (u : QuantumTorus k v ω) (x i) from hx i).zpow c
    rw [hKc] at hz
    simpa [Finsupp.single_apply, ite_smul] using hz

variable (hfv : HasPathFormValues n) (hv : ((v ^ 2 : kˣ) : k) ^ 2 ≠ 1)
include hfv hv

omit hv in
/-- In any torus receiving the disc torus by a lattice map, the image of a family with the values
`c • Σ e` on the initial segments is a path sum. -/
theorem isPathSum_image {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
    (π : (DiscVertex n → ℤ) →+ Λ') (hπ : ∀ a b, ω' (π a) (π b) = quiverForm (discMatrix n) a b)
    (hπs : Function.Surjective π) {φ : Λ' →+ ℤ} (hφ : ∀ a, φ (π a) = discWeight n a) (s : Bool)
    {E : ℕ → QuantumTorus k v ω'} {c : k} (hc : c ≠ 0)
    (hE : ∀ l (hl : l < n), E l = QuantumTorus.map π hπ
      (c • ∑ j ∈ Finset.Icc 1 (2 * l + 2),
        e v (quiverForm (discMatrix n)) (pathExponent s ⟨l, hl⟩ j))) :
    IsPathSum φ ((v ^ 2 : kˣ) : k) E (fun l r => π (discPartial n s l r)) n := by
  refine isPathSum_of_form (c := fun _ => c) ?_ (fun _ _ => hc) ?_ ?_ ?_ ?_
  · intro a b
    obtain ⟨a, rfl⟩ := hπs a
    obtain ⟨b, rfl⟩ := hπs b
    rw [hπ, hπ, form_discMatrix_swap]
  · intro l hl
    rw [hE l hl, sum_Icc_eq_sum_pathRange s hl, map_smul, map_sum]
    simp only [QuantumTorus.map_e]
  · intro l hl r hr r' hr' h
    rw [hφ, hφ]
    exact discWeight_lt s hl hr hr' h
  · intro l l' h1 h2 t ht r hr
    rw [hπ]
    exact hfv.far s l l' h1 h2 t ht r hr
  · intro l hl t ht r hr
    rw [hπ]
    exact hfv.near s l hl t ht r hr

omit hfv in
/-- The scalar `1 / (q - q⁻¹)` does not vanish. -/
theorem coeff_ne_zero : (((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))⁻¹ ≠ 0 := by
  refine inv_ne_zero (sub_ne_zero.2 fun h => hv ?_)
  rw [sq (((v ^ 2 : kˣ) : k))]
  nth_rewrite 2 [h]
  rw [Units.mul_inv]

/-- **Independence.**  A homomorphism with the Schrader–Shapiro values sends the triangular
monomials of the double to linearly independent elements. -/
theorem linearIndependent_map_of_values (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0)
    {a₀ b₀ : k} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = a₀ • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = b₀ • pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) :
    LinearIndependent k fun x => ι (triangularMonomial ((v ^ 2 : kˣ) : k) ((v ^ 2 : kˣ) : k)
      (extendZero fun i => BorelDouble.E k (v ^ 2) n i)
      (extendZero fun i => BorelDouble.F k (v ^ 2) n i.rev)
      (fun a => (unitMonomial (BorelDouble.unitFamily (v ^ 2) n) a :
        BorelDouble k (v ^ 2) n)) n x) := by

  have hid : ∀ a b, quiverForm (discMatrix n) (AddMonoidHom.id _ a) (AddMonoidHom.id _ b) =
      quiverForm (discMatrix n) a b := fun _ _ => rfl
  have hmap : ∀ x : DiscTorus k v n, QuantumTorus.map (AddMonoidHom.id _) hid x = x := by
    intro x
    exact DFunLike.congr_fun (algHom_ext (q := v) (g := AlgHom.id k _) fun a => map_e _ _ a) x
  refine (BorelDouble.isTriangular hq2).linearIndependent_of_pathSum hv hv (φ := discWeight n) ι
    (AddMonoidHom.id (DiscVertex n → ℤ)) (P := discPartial n false) (Q := discPartial n true)
    ?_ ?_ unitExponent ?_ ?_ ?_ ?_ (discCoordinates n false) (discCoordinates n true)
  · refine isPathSum_image hfv _ hid Function.surjective_id (fun _ => rfl) false
      ha₀ fun l hl => ?_
    rw [hmap, extendZero, dif_pos hl, (hι _).1, pathImage]
  · refine isPathSum_image hfv _ hid Function.surjective_id (fun _ => rfl) true
      hb₀ fun l hl => ?_
    rw [hmap, extendZero, dif_pos hl, (hι _).2.1, pathImage, Fin.rev_rev]
  · intro a
    exact ⟨_, _, by rw [unitExponent_eq, sum_ends_eq, sum_ends_eq]⟩
  · intro a
    refine isScalarMonomial_map_prod (x := Fin.append exponentK exponentK') ι (fun i => ?_) a
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [BorelDouble.unitFamily_castAdd, Fin.append_left, (hι i).2.2.1]
      exact ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩
    · rw [BorelDouble.unitFamily_natAdd, Fin.append_right, (hι i).2.2.2]
      exact ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩
  · intro x hx
    obtain rfl : x = 0 := hx
    exact ⟨0, 0, by simp [pathCombination]⟩
  · intro a a' h
    have h0 : ∑ l : Fin n, (leftCoeff a - leftCoeff a') l •
          discPartial n false l (((l : ℕ) + 1 : ℕ) : ℤ) +
        ∑ j : Fin n, (rightCoeff a - rightCoeff a') j •
          discPartial n true j (((j : ℕ) + 1 : ℕ) : ℤ) = 0 := by
      have h' : unitExponent a = unitExponent a' := h
      rw [unitExponent_eq, unitExponent_eq, ← sub_eq_zero] at h'
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [← h']
      abel
    obtain ⟨h1, h2⟩ := ends_injective (discCoordinates n false) (discCoordinates n true) h0
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · have := congrFun h1 l
      simp only [leftCoeff, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this
    · have := congrFun h2 l.rev
      simp only [rightCoeff, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Fin.rev_rev] at this
      exact this

/-- **Injectivity.**  A homomorphism with the Schrader–Shapiro values is injective. -/
theorem injective_of_values (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0)
    {a₀ b₀ : k} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = a₀ • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = b₀ • pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) : Function.Injective ι :=
  (BorelDouble.isTriangular hq2).injective_of_linearIndependent ι
    (linearIndependent_map_of_values hfv hv hq2 ha₀ hb₀ ι hι)

/-- The weight of the disc on the quotient by the exponents of the `K i K' i`. -/
noncomputable def quotientWeight (n : ℕ) [NeZero n] :
    (DiscVertex n → ℤ) ⧸ discRelations n →+ ℤ :=
  QuotientAddGroup.lift _ (discWeight n) fun _ ha => discWeight_discRelations ha

/-- A homomorphism from `U_q` to the torus of the quotient lattice with the Schrader–Shapiro
values is injective. -/
theorem injective_quotient_of_values (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0)
    (hl : ∀ a ∈ discRelations n, quiverForm (discMatrix n) a = 0)
    (hr : ∀ b, ∀ a ∈ discRelations n, quiverForm (discMatrix n) b a = 0)
    (g : Uq k (v ^ 2) (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
      QuantumTorus k v (quotientForm (quiverForm (discMatrix n)) (discRelations n) hl hr))
    (hE : ∀ i, g (Uq.E k (v ^ 2) _ i) = toQuotient _ _ hl hr v
      ((((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))⁻¹ • pathImage v false i))
    (hF : ∀ i, g (Uq.F k (v ^ 2) _ i) = toQuotient _ _ hl hr v
      (-((((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))⁻¹ • pathImage v true i.rev)))
    (hK : ∀ i, g (Uq.K k (v ^ 2) (RootDatum.rootLattice (CartanDatum.typeA n))
      (Finsupp.single i 1)) = toQuotient _ _ hl hr v (imageK v i)) : Function.Injective g := by
  let κ : (Fin n →₀ ℤ) → DiscVertex n → ℤ := fun μ => ∑ i : Fin n, μ i • exponentK i
  have hP : ∀ s, HasPathCoordinates (discPartial n s) (discPartial n (!s)) n := discCoordinates n
  have hmk : ∀ a b, quotientForm (quiverForm (discMatrix n)) (discRelations n) hl hr
      (QuotientAddGroup.mk' (discRelations n) a) (QuotientAddGroup.mk' (discRelations n) b) =
        quiverForm (discMatrix n) a b := fun a b => quotientForm_mk _ _ hl hr a b
  have hw : ∀ a, quotientWeight n (QuotientAddGroup.mk' (discRelations n) a) = discWeight n a :=
    fun a => QuotientAddGroup.lift_mk _ _ a
  have hsE : IsPathSum (quotientWeight n) ((v ^ 2 : kˣ) : k)
      (fun l => g (extendZero (fun i => Uq.E k (v ^ 2) _ i) l))
      (fun l r => QuotientAddGroup.mk' (discRelations n) (discPartial n false l r)) n := by
    refine isPathSum_image hfv _ hmk (QuotientAddGroup.mk'_surjective _) hw false
      (coeff_ne_zero hv) fun l hl' => ?_
    rw [extendZero, dif_pos hl', hE, toQuotient, pathImage]
  have hsF : IsPathSum (quotientWeight n) ((v ^ 2 : kˣ) : k)
      (fun l => g (extendZero (fun i => Uq.F k (v ^ 2) _ i.rev) l))
      (fun l r => QuotientAddGroup.mk' (discRelations n) (discPartial n true l r)) n := by
    refine isPathSum_image hfv _ hmk (QuotientAddGroup.mk'_surjective _) hw true
      (neg_ne_zero.2 (coeff_ne_zero hv)) fun l hl' => ?_
    rw [extendZero, dif_pos hl', hF, toQuotient, pathImage, neg_smul, Fin.rev_rev]
  refine IsTriangular.injective_of_pathSum (q := ((v ^ 2 : kˣ) : k)) (q' := ((v ^ 2 : kˣ) : k))
    (isTriangular_uq (v ^ 2) hq2 n) hv hv g (QuotientAddGroup.mk' (discRelations n))
    hsE hsF κ ?_ ?_ ?_ ?_ (hP false) (hP true)
  · intro μ
    refine ⟨chainCoeff fun i => μ i, 0, ?_⟩
    rw [← sum_ends_eq]
    simp [pathCombination, κ, exponentK_eq]
  · intro μ
    have h := isScalarMonomial_map_K g (x := fun i => QuotientAddGroup.mk' (discRelations n)
      (exponentK i)) (fun i => ?_) μ
    · simpa [κ, map_sum, map_zsmul, IsScalarMonomial] using h
    · rw [hK i]
      exact ⟨1, one_ne_zero, by rw [one_smul]; exact map_e _ _ _⟩
  · intro x hx
    refine exists_pathCombination_of_mk_eq_zero (ρ := Fin.revPerm) ?_
    rw [← discRelations_eq]
    exact hx
  · intro μ μ' h
    simp only [κ, exponentK_eq] at h
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
      discRelations_eq, ← QuotientAddGroup.eq] at h
    exact Finsupp.ext (congrFun (mk_ends_injective (discCoordinates n false)
      (discCoordinates n true) Fin.revPerm h))


/-- **Descent.**  When the exponents of the `K i K' i` are in the radical of the form, a
homomorphism with these values induces an injective homomorphism from `U_q` to the quotient of
the torus by the images of the `K i K' i` set to `1`. -/
theorem exists_injective_descent (hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0)
    (hrad : ∀ i : Fin n, quiverForm (discMatrix n) (exponentK i + exponentK' i) = 0)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i)
    (hKK : ∀ i, ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) =
      e v (quiverForm (discMatrix n)) (exponentK i + exponentK' i)) :
    ∃ ι' : UqSlSucc k (v ^ 2) n →ₐ[k]
        RingQuot (fun a b : DiscTorus k v n =>
          ∃ i, a = ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∧ b = 1),
      Function.Injective ι' ∧
        ∀ x, ι' (BorelDouble.toUq k (v ^ 2) n x) = RingQuot.mkAlgHom k _ (ι x) := by
  set ω := quiverForm (discMatrix n) with hω
  set rel : DiscTorus k v n → DiscTorus k v n → Prop := fun a b =>
    ∃ i, a = ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∧ b = 1 with hrel
  have hrel' : ∀ ⦃x y : BorelDouble k (v ^ 2) n⦄,
      (∃ i, x = BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i ∧ y = 1) →
        (RingQuot.mkAlgHom k rel).comp ι x = (RingQuot.mkAlgHom k rel).comp ι y := by
    rintro _ _ ⟨i, rfl, rfl⟩
    rw [AlgHom.comp_apply, map_one]
    exact (RingQuot.mkAlgHom_rel k (s := rel) ⟨i, rfl, rfl⟩).trans (map_one _)
  let f' : UqSlSucc k (v ^ 2) n →ₐ[k] RingQuot rel :=
    RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k rel).comp ι, hrel'⟩
  have hf' : ∀ x, f' (BorelDouble.toUq k (v ^ 2) n x) = RingQuot.mkAlgHom k rel (ι x) := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel' x
  refine ⟨f', ?_, hf'⟩
  obtain ⟨hl, hr⟩ := radical_closure_range ω (fun i : Fin n => exponentK i + exponentK' i) hrad
    fun b i => by rw [hω, form_discMatrix_swap, hrad i]; simp
  set t := toQuotient ω (discRelations n) hl hr v with ht
  have hfac : ∀ ⦃x y⦄, rel x y → t x = t y := by
    rintro x y ⟨i, rfl, rfl⟩
    rw [hKK, map_one, ht]
    exact toQuotient_e_of_mem ω _ hl hr v (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hc : ((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ) ≠ 0 := fun h =>
    coeff_ne_zero hv (by rw [h, inv_zero])
  obtain ⟨Φ, hΦ, hval⟩ := BorelDouble.exists_uq_surjective (n := n) hc
  set g := (RingQuot.liftAlgHom k ⟨t, hfac⟩).comp f' with hg
  have hgt : ∀ x, g (BorelDouble.toUq k (v ^ 2) n x) = t (ι x) := fun x => by
    rw [hg, AlgHom.comp_apply, hf' x, RingQuot.liftAlgHom_mkAlgHom_apply]
  suffices hg_inj : Function.Injective (g.comp Φ) from fun a b h => by
    obtain ⟨x, rfl⟩ := hΦ a
    obtain ⟨y, rfl⟩ := hΦ b
    exact congrArg Φ (hg_inj (by simp only [hg, AlgHom.comp_apply, h]))
  refine injective_quotient_of_values hfv hv hq2 hl hr (g.comp Φ) (fun i => ?_) (fun i => ?_)
    fun i => ?_
  · rw [AlgHom.comp_apply, (hval i).1, map_smul, hgt, (hι i).1, ← map_smul]
  · rw [AlgHom.comp_apply, (hval i).2.1, map_smul, hgt, (hι i).2.1, ← map_smul, smul_neg]
  · rw [AlgHom.comp_apply, (hval i).2.2, hgt, (hι i).2.2.1]

end QuantumGroup.ClusterRealisation
