/-
Maps of surfaces that keep one boundary circle do not raise the genus.
-/
import Canon.Lemmas.Links3.Surface.CommutatorCoordinates
import Canon.Lemmas.Surface.StandardGenerators.Presentation

/-!
# The genus of a surface and its boundary circle

The boundary circle of a compact orientable surface of genus `g` with one boundary circle is a
product of `g` commutators of generators of the fundamental group, which is free.  In a Heisenberg
group such a product is a value of the intersection form, which has rank `2 g`.  So the circle is
no product of fewer commutators, and no power of it is null-homotopic.

## Main results

* `Surface.IsOfType.genus_le`: a map of surfaces that takes one boundary circle to the other does
  not raise the genus.
-/

open Function Topology MulOpposite
open LinearMap.BilinForm (HeisenbergGroup)
open scoped commutatorElement

noncomputable section

namespace Surface

section Heisenberg

variable {Λ : Type*} [AddCommGroup Λ] {B : LinearMap.BilinForm ℤ Λ} {g : ℕ}

/-- Products of commutators in a Heisenberg group. -/
theorem prod_commutator_eq {n : ℕ} (x y : Fin n → HeisenbergGroup B) :
    (List.ofFn fun i => ⁅x i, y i⁆).prod =
      ⟨0, ∑ i, (B (x i).vec (y i).vec - B (y i).vec (x i).vec)⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, HeisenbergGroup.commutator_eq, Fin.sum_univ_succ]
    exact HeisenbergGroup.ext (add_zero _) (by
      change _ + _ + B 0 0 = _
      rw [map_zero, add_zero])

/-- The relation of the surface, in any group. -/
theorem prod_commutator_mul_apply {G : Type*} [Group G]
    (F : PresentedGroup {boundedRelator g 1} →* G) :
    (List.ofFn fun i => ⁅F (.of (.inl (.inl i))), F (.of (.inl (.inr i)))⁆).prod *
      F (.of (.inr 0)) = 1 := by
  have h : F.comp (PresentedGroup.mk _) (boundedRelator g 1) = 1 := by
    rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
  rw [← h]
  generalize hψ : F.comp (PresentedGroup.mk {boundedRelator g 1}) = ψ
  have hof : ∀ x, F (.of x) = ψ (FreeGroup.of x) := fun x => hψ ▸ rfl
  simp only [hof]
  simp [boundedRelator, surfaceRelator, map_list_prod, List.map_ofFn, commutatorElement_def,
    comp_def]

/-- The value of a homomorphism to a Heisenberg group on the boundary circle. -/
theorem apply_of_inr (F : PresentedGroup {boundedRelator g 1} →* HeisenbergGroup B) :
    F (.of (.inr 0)) = ⟨0, -∑ i, (B (F (.of (.inl (.inl i)))).vec (F (.of (.inl (.inr i)))).vec -
      B (F (.of (.inl (.inr i)))).vec (F (.of (.inl (.inl i)))).vec)⟩ := by
  have h := prod_commutator_mul_apply F
  rw [prod_commutator_eq] at h
  rw [eq_inv_of_mul_eq_one_right h]
  exact HeisenbergGroup.ext neg_zero (by
    change _ + B 0 0 = _
    rw [map_zero, add_zero])

/-- There is a homomorphism with given vectors on the generators of the handles. -/
theorem exists_heisenbergHom (B : LinearMap.BilinForm ℤ Λ) (v : Fin g ⊕ Fin g → Λ) :
    ∃ F : PresentedGroup {boundedRelator g 1} →* HeisenbergGroup B,
      ∀ i, F (.of (.inl i)) = ⟨v i, 0⟩ := by
  let f : (Fin g ⊕ Fin g) ⊕ Fin 1 → HeisenbergGroup B := Sum.elim (fun i => ⟨v i, 0⟩)
    fun _ => (FreeGroup.lift (fun i => ⟨v i, 0⟩) (surfaceRelator g))⁻¹
  refine ⟨PresentedGroup.toGroup (f := f) ?_, fun i => PresentedGroup.toGroup.of _⟩
  rintro _ rfl
  have h : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) = FreeGroup.lift fun i => ⟨v i, 0⟩ :=
    FreeGroup.ext_hom _ _ fun i => by simp [f]
  have h' := DFunLike.congr_fun h (surfaceRelator g)
  rw [MonoidHom.comp_apply] at h'
  rw [boundedRelator, map_mul, h']
  simp [f]

end Heisenberg

/-- A homomorphism that is trivial on a free loop is so on the same loop run backwards. -/
theorem map_eq_one_of_representsLoop {T H : Type*} [TopologicalSpace T] [Group H] {y : T}
    (F : FundamentalGroup.Concat T y →* H) {c : C(Circle, T)} {p q : FundamentalGroup T y}
    {ε δ : ℤˣ} (hp : FundamentalGroup.RepresentsLoop p
      (c.comp ⟨fun z : Circle => z ^ (ε : ℤ), continuous_zpow _⟩))
    (hq : FundamentalGroup.RepresentsLoop q
      (c.comp ⟨fun z : Circle => z ^ (δ : ℤ), continuous_zpow _⟩)) (h : F (op p) = 1) :
    F (op q) = 1 := by
  obtain ⟨r, hr, hr1⟩ : ∃ r, FundamentalGroup.RepresentsLoop r
      (c.comp ⟨fun z : Circle => z ^ (δ : ℤ), continuous_zpow _⟩) ∧ F (op r) = 1 := by
    rcases eq_or_ne δ ε with rfl | hne
    · exact ⟨p, hp, h⟩
    · obtain rfl := Int.units_ne_iff_eq_neg.1 hne
      exact ⟨p⁻¹, hp.inv fun z => congrArg c (by simp), by rw [op_inv, map_inv, h, inv_one]⟩
  obtain ⟨a, rfl⟩ := isConj_iff.1 (hr.isConj hq)
  rw [op_mul, op_mul, map_mul, map_mul, hr1, one_mul, ← map_mul, ← op_mul, mul_inv_cancel, op_one,
    map_one]

/-- **The genus and the boundary circle.**  A map of surfaces that takes the boundary circle of one
to that of the other, as a homeomorphism, does not raise the genus. -/
theorem IsOfType.genus_le {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {k g : ℕ}
    (hS : IsOfType S k 1 0) (hT : IsOfType T g 1 0) (f : C(S, T)) {b : C(Circle, S)}
    (hb : Injective b) (hb' : ∀ z, ¬ IsPlanarAt (b z)) (hf : Injective (f.comp b))
    (hf' : ∀ z, ¬ IsPlanarAt (f (b z))) : g ≤ k := by
  by_contra! hkg
  obtain ⟨eS, εS, -, hcS, -⟩ := hS.exists_standardGenerators (by omega) (γ := fun _ => b)
    (fun _ => hb) (fun _ => hb') (fun i j h => (h (Subsingleton.elim i j)).elim) (b 1)
  obtain ⟨eT, εT, -, hcT, -⟩ := hT.exists_standardGenerators (by omega) (γ := fun _ => f.comp b)
    (fun _ => hf) (fun _ => hf') (fun i j h => (h (Subsingleton.elim i j)).elim) (f (b 1))
  let G : PresentedGroup {boundedRelator k 1} →* PresentedGroup {boundedRelator g 1} :=
    eT.toMonoidHom.comp ((MonoidHom.op (FundamentalGroup.map f (b 1))).comp eS.symm.toMonoidHom)
  choose Φ hΦ using fun B => exists_heisenbergHom (g := g) B fun i => Pi.single i (1 : ℤ)
  have hvec (B) (z) : (Φ B z).vec = (Φ 0 z).vec := by
    have h : HeisenbergGroup.proj.comp (Φ B) = HeisenbergGroup.proj.comp (Φ 0) :=
      PresentedGroup.ext fun i => by
        rcases i with i | i
        · simp [hΦ]; rfl
        · rw [Subsingleton.elim i 0]
          simp [apply_of_inr]; rfl
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h z)
  -- a class of the target that vanishes on the generators of the source
  let n (j : Fin k ⊕ Fin k) : Fin g ⊕ Fin g → ℤ := (Φ 0 (G (.of (.inl j)))).vec
  obtain ⟨a, ha, ha0⟩ : ∃ a : Fin g ⊕ Fin g → ℤ, (∀ j, a ⬝ᵥ n j = 0) ∧ a ≠ 0 := by
    by_contra! h
    have h1 : Injective (Matrix.mulVecLin (Matrix.of n)) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => h a fun j => ?_
      rw [dotProduct_comm]
      exact congrFun ha j
    have h2 := LinearMap.finrank_le_finrank_of_injective h1
    simp at h2
    omega
  have key (c : Fin g ⊕ Fin g → ℤ) :
      ∑ i, (a (.inl i) * c (.inr i) - a (.inr i) * c (.inl i)) = 0 := by
    let B : LinearMap.BilinForm ℤ (Fin g ⊕ Fin g → ℤ) :=
      LinearMap.mk₂ ℤ (fun x y => a ⬝ᵥ x * c ⬝ᵥ y) (by simp [add_mul])
        (fun r x y => by simp only [dotProduct_smul, smul_eq_mul, mul_assoc]) (by simp [mul_add])
        fun r x y => by simp only [dotProduct_smul, smul_eq_mul, mul_left_comm]
    have hB (x y) : B x y = a ⬝ᵥ x * c ⬝ᵥ y := rfl
    have h1 : Φ B (G (.of (.inr 0))) = 1 := by
      have h := apply_of_inr ((Φ B).comp G)
      simp only [MonoidHom.comp_apply, hvec B, hB] at h
      rw [h]
      simp only [show ∀ j, a ⬝ᵥ (Φ 0 (G (.of (.inl j)))).vec = 0 from ha]
      simp
      rfl
    have h2 : Φ B (.of (.inr 0)) = 1 := by
      have h := map_eq_one_of_representsLoop ((Φ B).comp eT.toMonoidHom) ((hcS 0).map f) (hcT 0) h1
      rwa [op_unop, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.apply_symm_apply] at h
    rw [apply_of_inr] at h2
    have h3 : -_ = (0 : ℤ) := congrArg HeisenbergGroup.center h2
    simpa only [neg_eq_zero, hΦ, hB, dotProduct_single, mul_one] using h3
  refine ha0 (funext fun i => ?_)
  rcases i with i | i
  · simpa [Pi.single_apply] using key (Pi.single (.inr i) 1)
  · simpa [Pi.single_apply] using key (Pi.single (.inl i) 1)

end Surface
