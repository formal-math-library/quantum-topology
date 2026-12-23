import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.Singular.Hochschild.KoszulExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedPolynomials
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulTower

/-!
# Koszul resolutions over a polynomial ring

If the endomorphisms of all degrees of an object `E` form a polynomial ring in two families of
variables, and the morphisms to an object `U` the quotient in which the two families agree, then
the Koszul complex of the differences of the variables resolves `U`.
-/

open CategoryTheory Limits Pretriangulated MvPolynomial DirectSum Soergel

namespace StatementNotions.WebsterWilliamson

attribute [local instance] endGRing endGAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] {E : C} {n : ℕ}

variable {k : Type} [CommRing k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  {R : Type} [CommRing R] [Algebra k R] (A : R ≃ₐ[k] ⨁ s : ℤ, ShiftedHom E E s)

/-- The chain of the Koszul complex over a ring that a family of endomorphisms defines. -/
noncomputable def chain {j : ℕ} {s : ℤ} (f : Sets n j → ShiftedHom E E s) (J : Finset (Fin n)) :
    R :=
  if h : J.card = j then A.symm (DirectSum.of _ s (f ⟨J, h⟩)) else 0

theorem chain_injective {j : ℕ} {s : ℤ} :
    Function.Injective (chain A : (Sets n j → ShiftedHom E E s) → _) := fun f g h =>
  funext fun J => DirectSum.of_injective s (A.symm.injective (by
    simpa only [chain, dif_pos J.2] using congrFun h J.1))

variable {A} {r : Fin n → R} {z : Fin n → ShiftedHom E E (2 : ℤ)}
  (hr : ∀ i, A (r i) = DirectSum.of _ 2 (z i))

include hr

theorem koszulDiff_chain {j : ℕ} {s s' : ℤ} (h : 2 + s = s')
    (f : Sets n (j + 1) → ShiftedHom E E s) :
    koszulDiff (fun i => LinearMap.mulLeft k (r i)) (chain A f) = chain A (classD z h f) := by
  funext J
  by_cases hJ : J.card = j
  · rw [chain, dif_pos hJ, classD, map_sum, map_sum]
    refine (Finset.sum_subtype (p := fun i => i ∉ J) Jᶜ (fun i => Finset.mem_compl) _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [chain, dif_pos ((Finset.card_insert_of_notMem i.2).trans (by rw [hJ])), map_zsmul,
      map_zsmul, LinearMap.mulLeft_apply, ← A.symm_apply_apply (r i), hr, ← map_mul,
      DirectSum.of_mul_of]
    subst h
    rfl
  · rw [chain, dif_neg hJ]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [chain, dif_neg fun h' => hJ (Nat.succ_injective
      ((Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)).symm.trans h')), map_zero, smul_zero]

theorem classD_classD {j : ℕ} {s s' s'' : ℤ} (h : 2 + s = s') (h' : 2 + s' = s'')
    (f : Sets n (j + 1 + 1) → ShiftedHom E E s) : classD z h' (classD z h f) = 0 :=
  chain_injective A (by
    rw [← koszulDiff_chain hr, ← koszulDiff_chain hr,
      koszulDiff_koszulDiff _ (fun i j => LinearMap.ext fun x => mul_left_comm _ _ x)]
    exact funext fun J => by simp [chain])

/-- A boundary of the Koszul complex over a ring gives a boundary of families of endomorphisms. -/
theorem exists_classD_eq {j : ℕ} {s s' : ℤ} (h : 2 + s = s') (f : Sets n j → ShiftedHom E E s')
    (hf : ∃ g, koszulDiff (fun i => LinearMap.mulLeft k (r i)) g = chain A f) :
    ∃ g, classD z h g = f := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun J => A (g J.1) s, funext fun J => ?_⟩
  have h1 := congrArg (fun x => A x s') (congrFun hg J.1)
  simp only [chain, dif_pos J.2, AlgEquiv.apply_symm_apply, DirectSum.of_eq_same] at h1
  rw [← h1, classD]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((Finset.sum_subtype (p := fun i => i ∉ J.1)
    J.1ᶜ (fun i => Finset.mem_compl) fun i => A (((-1 : ℤ) ^ ((insert i J.1).filter (· < i)).card) •
      (r i * g (insert i J.1))) s').symm.trans ?_)
  · rw [map_zsmul, map_mul, hr, DirectSum.smul_apply, directSum_mul_apply h]
    rfl
  · rw [← DFinsupp.finsetSum_apply, ← map_sum]
    rfl

omit hr

variable [HasZeroObject C] [Pretriangulated C]

/-- If the endomorphisms of all degrees of `E` are the polynomials in two families of variables and
the morphisms of all degrees to `U` are the quotient in which the families agree, then the Koszul
complex of the differences of the variables comes from a tower of triangles that begins with
`U`. -/
theorem exists_koszulTower_of_polynomial
    (A : MvPolynomial (Fin n ⊕ Fin n) k ≃ₐ[k] ⨁ s : ℤ, ShiftedHom E E s)
    {a b : Fin n → ShiftedHom E E (2 : ℤ)} (ha : ∀ i, A (X (Sum.inl i)) = DirectSum.of _ 2 (a i))
    (hb : ∀ i, A (X (Sum.inr i)) = DirectSum.of _ 2 (b i)) {U : C} (u : E ⟶ U)
    (hu : ∀ (s : ℤ) (y : E ⟶ U⟦s⟧), ∃ x, x ≫ u⟦s⟧' = y)
    (hab : ∀ i, (a i - b i) ≫ u⟦(2 : ℤ)⟧' = 0)
    (hker : ∀ (s : ℤ) (x : E ⟶ E⟦s⟧), x ≫ u⟦s⟧' = 0 →
      aeval (Sum.elim X X) (A.symm (DirectSum.of _ s x)) = (0 : MvPolynomial (Fin n) k))
    (hU : (summands E).rightOrthogonal.leftOrthogonal U) :
    ∃ (T : TriangleTower (koszulD (a - b))) (e : T.N 0 ≅ U),
      T.proj 0 ≫ e.hom = koszulZero E n ≫ u ∧ ∀ j, n < j → IsZero (T.N j) := by
  let r (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) k := X (Sum.inl i) - X (Sum.inr i)
  have hr (i : Fin n) : A (r i) = DirectSum.of _ 2 ((a - b) i) := by
    rw [map_sub, ha, hb, Pi.sub_apply, map_sub]
  let φ : MvPolynomial (Fin n ⊕ Fin n) k ≃ₐ[k] MvPolynomial (Fin n ⊕ Fin n) k :=
    AlgEquiv.ofAlgHom
      (aeval (Sum.elim (fun i => X (Sum.inl i) - X (Sum.inr i)) fun i => X (Sum.inr i)))
      (aeval (Sum.elim (fun i => X (Sum.inl i) + X (Sum.inr i)) fun i => X (Sum.inr i)))
      (algHom_ext fun s => by rcases s with i | i <;> simp)
      (algHom_ext fun s => by rcases s with i | i <;> simp)
  have hφ (i : Fin n) : φ (X (Sum.inl i)) = r i := by simp [φ, r]
  have h0 {s s' : ℤ} (h : 2 + s = s') (x : ShiftedHom E E s') (hx : x ≫ u⟦s'⟧' = 0) :
      ∃ g, classD (a - b) h g = fun _ : Sets n 0 => x := by
    refine exists_classD_eq hr h _ (exists_koszulDiff_mulLeft_eq Sum.inl_injective φ hφ ?_ ?_)
    · refine funext fun J => Finset.sum_eq_zero fun i _ => ?_
      rw [chain, dif_neg (by simp), map_zero, smul_zero]
    · rw [chain, dif_pos Finset.card_empty]
      have h1 := sub_mem_of_X_sub_mem ((rename Sum.inl).comp (aeval (Sum.elim X X)))
        (Ideal.span (Set.range r)) (fun s => by
          rcases s with i | i
          · simp
          · have : X (Sum.inr i) - ((rename Sum.inl).comp (aeval (Sum.elim X X))) (X (Sum.inr i)) =
              -r i := by simp [r]
            exact this ▸ neg_mem (Ideal.subset_span ⟨i, rfl⟩)) (A.symm (DirectSum.of _ s' x))
      rwa [AlgHom.comp_apply, hker _ _ hx, map_zero, sub_zero] at h1
  refine exists_koszulTower u (fun j => classD_classD hr) (fun j s s' s'' h h' f hf =>
    exists_classD_eq hr h f (exists_koszulDiff_mulLeft_eq Sum.inl_injective φ hφ ?_ ?_)) hu
    hab (fun h x hx => (h0 h x hx).imp fun g hg => congrFun hg _) hU
  · rw [koszulDiff_chain hr h', hf]
    exact funext fun J => by simp [chain]
  · rw [chain, dif_neg (by simp)]
    exact zero_mem _

end StatementNotions.WebsterWilliamson
