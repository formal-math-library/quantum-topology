import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Relations and generators of the Temperley–Lieb algebra

The cap-cup generators satisfy the three Temperley–Lieb relations and every diagram is a product
of them; the coefficient of the identity diagram is multiplicative.
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory

variable {R : Type u} [CommRing R] {δ : R} {n m k : ℕ}

/-- A stack of two diagrams that closes no loop is the composite diagram, without a factor. -/
theorem diagram_comp_of_eq {D : PlanarMatching n m} {E : PlanarMatching m k}
    {F : PlanarMatching n k} (h : D.comp E = F) (h₀ : D.loopCount E = 0) :
    diagram δ D ≫ diagram δ E = diagram δ F := by
  rw [diagram_comp, h, h₀, pow_zero, one_smul]

/-- The product of two diagrams is their stack times the loop value once for each loop closed. -/
theorem diagram_mul (D E : PlanarMatching n n) :
    HMul.hMul (α := TemperleyLieb δ n) (β := TemperleyLieb δ n) (diagram δ D) (diagram δ E) =
      δ ^ E.loopCount D • diagram δ (E.comp D) :=
  diagram_comp δ E D

/-- A cap followed by a cup at the same place is the cap-cup generator. -/
theorem capAt_cupAt (i : Fin (n + 1)) :
    diagram δ (PlanarMatching.capAt i) ≫ diagram δ (PlanarMatching.cupAt i) =
      e δ (n := n + 2) i :=
  diagram_comp_of_eq (PlanarMatching.capAt_comp_cupAt i).1 (PlanarMatching.capAt_comp_cupAt i).2

/-- A cup closed by a cap at the same place is the loop value times the identity. -/
theorem cupAt_capAt_self (i : Fin (n + 1)) :
    diagram δ (PlanarMatching.cupAt i) ≫ diagram δ (PlanarMatching.capAt i) =
      δ • 𝟙 (TLCat.of δ n) := by
  rw [diagram_comp, (PlanarMatching.cupAt_comp_capAt_self i).1,
    (PlanarMatching.cupAt_comp_capAt_self i).2, pow_one, diagram_id]

/-- A cup closed by a neighbouring cap straightens to the identity. -/
theorem cupAt_capAt_adjacent {i j : Fin (n + 1)} (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    diagram δ (PlanarMatching.cupAt i) ≫ diagram δ (PlanarMatching.capAt j) =
      𝟙 (TLCat.of δ n) := by
  rw [← diagram_id]
  rcases h with h | h
  · exact diagram_comp_of_eq (PlanarMatching.cupAt_comp_capAt_succ h).1
      (PlanarMatching.cupAt_comp_capAt_succ h).2
  · exact diagram_comp_of_eq (PlanarMatching.cupAt_comp_capAt_pred h).1
      (PlanarMatching.cupAt_comp_capAt_pred h).2

/-- The first Temperley–Lieb relation. -/
theorem e_mul_self (i : Fin (n - 1)) : e δ i * e δ i = δ • e δ i := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  change e δ i ≫ e δ i = δ • e δ i
  rw [← capAt_cupAt (δ := δ) i, Category.assoc, ← Category.assoc (diagram δ (.cupAt i)),
    cupAt_capAt_self, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

/-- The second Temperley–Lieb relation. -/
theorem e_mul_e_mul_e {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    e δ i * e δ j * e δ i = e δ i := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by have := i.isLt; omega⟩
  change e δ i ≫ e δ j ≫ e δ i = e δ i
  rw [← capAt_cupAt (δ := δ) i, ← capAt_cupAt (δ := δ) j]
  simp only [Category.assoc]
  rw [← Category.assoc (diagram δ (.cupAt i)), cupAt_capAt_adjacent h, Category.id_comp,
    ← Category.assoc (diagram δ (.cupAt j)), cupAt_capAt_adjacent h.symm, Category.id_comp]

/-- The third Temperley–Lieb relation: distant generators commute. -/
theorem e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    e δ i * e δ j = e δ j * e δ i := by
  simp only [e, diagram_mul, PlanarMatching.capCup_comm h,
    PlanarMatching.loopCount_capCup_comm h, PlanarMatching.loopCount_capCup_comm h.symm]

section IdCoeff

open Classical in
/-- The coefficient of the identity in a diagram is one for the identity and zero otherwise. -/
theorem idCoeff_diagram (D : PlanarMatching n n) :
    idCoeff (diagram δ D) = if D = PlanarMatching.id n then 1 else 0 := by
  rw [← basis_apply, idCoeff, Module.Basis.coord_apply, Module.Basis.repr_self_apply]

/-- The unit has identity coefficient one. -/
theorem idCoeff_one : idCoeff (1 : TemperleyLieb δ n) = 1 := by
  change idCoeff (diagram δ (PlanarMatching.id n)) = 1
  rw [idCoeff_diagram, if_pos rfl]

/-- A stack is the identity matching only if both its factors are. -/
theorem comp_ne_id {D E : PlanarMatching n n}
    (h : D ≠ PlanarMatching.id n ∨ E ≠ PlanarMatching.id n) : D.comp E ≠ PlanarMatching.id n := by
  have low : ∀ D E : PlanarMatching n n, D ≠ PlanarMatching.id n →
      D.comp E ≠ PlanarMatching.id n := by
    intro D E hD hDE
    obtain ⟨i, i', hii, hi⟩ := PlanarMatching.exists_adjacent_of_ne_id D hD
    have hr := PlanarMatching.stackSetoid_rel_lower D E (Sum.inl i)
    rw [hi] at hr
    have := (PlanarMatching.stackPartner_eq_iff D E (x := Sum.inl i) (y := Sum.inl i')).2
      ⟨by simp [Fin.ext_iff]; omega, hr⟩
    rw [show PlanarMatching.stackPartner D E = (D.comp E).partner from rfl, hDE] at this
    simp at this
  rcases h with h | h
  · exact low D E h
  · intro hDE
    refine low E.reflect D.reflect (fun hE => h ?_) ?_
    · rw [← PlanarMatching.reflect_reflect E, hE, PlanarMatching.reflect_id]
    · rw [← PlanarMatching.reflect_comp, hDE, PlanarMatching.reflect_id]

/-- Taking the coefficient of the identity diagram is multiplicative. -/
theorem idCoeff_mul (x y : TemperleyLieb δ n) : idCoeff (x * y) = idCoeff x * idCoeff y := by
  classical
  have hx := (basis δ n n).mem_span x
  have hy := (basis δ n n).mem_span y
  rw [End.mul_def]
  induction hx using Submodule.span_induction with
  | mem _ hD =>
    obtain ⟨D, rfl⟩ := hD
    induction hy using Submodule.span_induction with
    | mem _ hE =>
      obtain ⟨E, rfl⟩ := hE
      rw [basis_apply, basis_apply, diagram_comp, map_smul, smul_eq_mul, idCoeff_diagram,
        idCoeff_diagram, idCoeff_diagram]
      by_cases h : E = PlanarMatching.id n ∧ D = PlanarMatching.id n
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg (comp_ne_id (by tauto)), mul_zero]
        rcases not_and_or.1 h with h | h <;> simp [h]
    | zero => rw [Limits.zero_comp, map_zero, mul_zero]
    | add y y' _ _ hy hy' => rw [Preadditive.add_comp, map_add, hy, hy', map_add, mul_add]
    | smul r y _ hy =>
      rw [Linear.smul_comp, map_smul, hy, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | zero => rw [Limits.comp_zero, map_zero, zero_mul]
  | add x x' _ _ hx hx' => rw [Preadditive.comp_add, map_add, hx, hx', map_add, add_mul]
  | smul r x _ hx =>
    rw [Linear.comp_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The generators have identity coefficient zero. -/
theorem idCoeff_e (i : Fin (n - 1)) : idCoeff (e δ i) = 0 := by
  classical
  rw [e, idCoeff_diagram, if_neg]
  intro h
  have h' := (PlanarMatching.capCup_partner_fst i ⟨i, by omega⟩ rfl).1
  rw [h] at h'
  simp at h'

end IdCoeff

section Generation

variable (δ)

/-- The monoid of products of cap-cup generators. -/
theorem capAt_cupAt_mem_closure (a b : Fin (n + 1)) :
    (diagram δ (PlanarMatching.capAt a) ≫ diagram δ (PlanarMatching.cupAt b) :
        TemperleyLieb δ (n + 2)) ∈ Submonoid.closure (Set.range (e δ (n := n + 2))) := by
  set M := Submonoid.closure (Set.range (e δ (n := n + 2)))
  have hgen : ∀ c : Fin (n + 1), (diagram δ (PlanarMatching.capAt c) ≫
      diagram δ (PlanarMatching.cupAt c) : TemperleyLieb δ (n + 2)) ∈ M := fun c => by
    rw [capAt_cupAt]
    exact Submonoid.subset_closure ⟨c, rfl⟩
  have step : ∀ a b c : Fin (n + 1), ((c : ℕ) = b + 1 ∨ (b : ℕ) = c + 1) →
      (diagram δ (PlanarMatching.capAt a) ≫ diagram δ (PlanarMatching.cupAt b) :
        TemperleyLieb δ (n + 2)) ∈ M →
      (diagram δ (PlanarMatching.capAt a) ≫ diagram δ (PlanarMatching.cupAt c) :
        TemperleyLieb δ (n + 2)) ∈ M := by
    intro a b c h hab
    have := M.mul_mem (hgen c) hab
    rwa [End.mul_def, Category.assoc, ← Category.assoc (diagram δ (PlanarMatching.cupAt b)),
      cupAt_capAt_adjacent h, Category.id_comp] at this
  suffices H : ∀ d, ∀ b : Fin (n + 1), (a : ℕ) + d = b ∨ (b : ℕ) + d = a →
      (diagram δ (PlanarMatching.capAt a) ≫ diagram δ (PlanarMatching.cupAt b) :
        TemperleyLieb δ (n + 2)) ∈ M by
    rcases le_total (a : ℕ) b with h | h
    · exact H (b - a) b (Or.inl (by omega))
    · exact H (a - b) b (Or.inr (by omega))
  intro d
  induction d with
  | zero =>
    intro b hb
    rw [show b = a from Fin.ext (by omega)]
    exact hgen a
  | succ d ih =>
    intro b hb
    rcases hb with h | h
    · exact step a ⟨b - 1, by omega⟩ b (Or.inl (by simp; omega))
        (ih _ (Or.inl (by simp; omega)))
    · exact step a ⟨b + 1, by omega⟩ b (Or.inr rfl) (ih _ (Or.inr (by simp; omega)))

/-- Every diagram is a product of cap-cup generators. -/
theorem diagram_mem_closure_range_e (D : PlanarMatching n n) :
    (diagram δ D : TemperleyLieb δ n) ∈ Submonoid.closure (Set.range (e δ (n := n))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hD : D = PlanarMatching.id n
    · rw [hD, diagram_id]
      exact one_mem _
    obtain ⟨i, i', hii, hi⟩ := PlanarMatching.exists_adjacent_of_ne_id D hD
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by have := i'.isLt; omega⟩
    obtain ⟨D₁, rfl⟩ := PlanarMatching.exists_eq_insertCap D ⟨i, by omega⟩ (by
      rw [show (⟨i, _⟩ : Fin (p + 1)).castSucc = i from rfl,
        show (⟨i, _⟩ : Fin (p + 1)).succ = i' from Fin.ext hii.symm]
      exact hi)
    obtain ⟨j, j', hjj, hj⟩ := PlanarMatching.exists_adjacent_of_lt D₁.reflect (by omega)
    obtain ⟨D₂, hD₂⟩ := PlanarMatching.exists_eq_insertCap D₁.reflect ⟨j, by omega⟩ (by
      rw [show (⟨j, _⟩ : Fin (p + 1)).castSucc = j from rfl,
        show (⟨j, _⟩ : Fin (p + 1)).succ = j' from Fin.ext hjj.symm]
      exact hj)
    obtain ⟨h₁, h₁'⟩ := PlanarMatching.capAt_comp (⟨i, by omega⟩ : Fin (p + 1)) D₁
    obtain ⟨h₂, h₂'⟩ := PlanarMatching.capAt_comp (⟨j, by omega⟩ : Fin (p + 1)) D₂
    rw [← diagram_comp_of_eq h₁ h₁']
    have hD₁ : diagram δ D₁ =
        diagram δ D₂.reflect ≫ diagram δ (PlanarMatching.cupAt ⟨j, by omega⟩) := by
      refine (diagram_comp_of_eq ?_ ?_).symm
      · rw [PlanarMatching.cupAt, ← PlanarMatching.reflect_comp, h₂, ← hD₂,
          PlanarMatching.reflect_reflect]
      · rw [PlanarMatching.cupAt, PlanarMatching.loopCount_reflect, h₂']
    rw [hD₁]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [show D₂.reflect = PlanarMatching.id 0 from
        PlanarMatching.ext (funext fun x => Sum.elim Fin.elim0 Fin.elim0 x), diagram_id,
        Category.id_comp]
      exact capAt_cupAt_mem_closure δ _ _
    · have key : ∀ x ∈ Submonoid.closure (Set.range (e δ (n := p))),
          ∃ y ∈ Submonoid.closure (Set.range (e δ (n := p + 2))),
            x ≫ diagram δ (PlanarMatching.cupAt (Fin.last p)) =
              diagram δ (PlanarMatching.cupAt (Fin.last p)) ≫ y := by
        intro x hx
        induction hx using Submonoid.closure_induction with
        | mem x hx =>
          obtain ⟨c, rfl⟩ := hx
          refine ⟨_, Submonoid.subset_closure ⟨⟨c, by omega⟩, rfl⟩, ?_⟩
          obtain ⟨g₁, g₂, g₃⟩ := PlanarMatching.comp_cupAt_last (PlanarMatching.capCup c)
          rw [PlanarMatching.capCup_tensor_id] at g₁ g₃
          exact (diagram_comp_of_eq g₁ g₂).trans (diagram_comp_of_eq rfl g₃).symm
        | one => exact ⟨1, one_mem _, (Category.id_comp _).trans (Category.comp_id _).symm⟩
        | mul x x' _ _ hx hx' =>
          obtain ⟨y, hy, hy₁⟩ := hx
          obtain ⟨y', hy', hy₂⟩ := hx'
          refine ⟨y * y', mul_mem hy hy', ?_⟩
          rw [End.mul_def, End.mul_def, Category.assoc, hy₁, ← Category.assoc, hy₂, Category.assoc]
      obtain ⟨y, hy, hy₁⟩ := key _ (ih p (by omega) D₂.reflect)
      set b : Fin (p + 1) := ⟨j, by omega⟩
      set last' : Fin (p + 1) := ⟨p - 1, by omega⟩
      have hz : diagram δ (PlanarMatching.cupAt b) =
          (diagram δ (PlanarMatching.cupAt (Fin.last p)) ≫
            diagram δ (PlanarMatching.capAt last')) ≫ diagram δ (PlanarMatching.cupAt b) := by
        rw [cupAt_capAt_adjacent (Or.inr (by simp [last']; omega)), Category.id_comp]
      rw [hz]
      simp only [← Category.assoc]
      rw [Category.assoc (diagram δ (PlanarMatching.capAt _)) (diagram δ D₂.reflect), hy₁]
      simp only [Category.assoc]
      let M := Submonoid.closure (Set.range (e δ (n := p + 2)))
      have := M.mul_mem (M.mul_mem (capAt_cupAt_mem_closure δ last' b) hy)
        (capAt_cupAt_mem_closure δ (⟨i, by omega⟩ : Fin (p + 1)) (Fin.last p))
      simpa only [M, End.mul_def, Category.assoc] using this

/-- The cap-cup generators generate the Temperley–Lieb algebra. -/
theorem adjoin_range_e : Algebra.adjoin R (Set.range (e δ (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := (basis δ n n).mem_span x
  refine (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin R (Set.range (e δ)))) ).2
    ?_ hx
  rintro _ ⟨D, rfl⟩
  rw [basis_apply]
  exact Submonoid.closure_le (S := (Algebra.adjoin R (Set.range (e δ (n := n)))).toSubmonoid)
    |>.2 Algebra.subset_adjoin (diagram_mem_closure_range_e δ D)

end Generation

end Canon.TL
