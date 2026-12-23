/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Fold
import Canon.Lemmas.TopologicalTheories.Subfactor.ThirdQuotient.Fusion

/-!
# The twelve objects of the crossed 2D2 category

The product of the first golden connection with the folding is a connection from the larger 2D2
graph to the folded one. Its product with its conjugate and the connections `τ`, `σ`, `ε` satisfy
the crossed 2D2 rules in every Frobenius class that receives the category of connections fully,
faithfully and monoidally, and the twelve objects made from them are orthonormal. Most of the
spaces of morphisms between the twelve vanish by the rows at two vertices; those between `τ σ τ`
and `τ σ τ ε` vanish by the fusion rules.

## Main definitions

* `FarTopology.Subfactor.ThirdQuotient.crossedConn`, `crossedAlgebra`: the connection and its
  algebra.

## Main statements

* `FarTopology.Subfactor.ThirdQuotient.nonempty_crossedAlgebra_iso`
* `FarTopology.Subfactor.ThirdQuotient.exists_rules`
-/

open CategoryTheory Limits MonoidalCategory Module Subfactor SmallIndexSubfactors
open CategoryTheory.HaagerupCount (whiskerLeftBiprodIso biprodWhiskerRightIso)

namespace FarTopology.Subfactor.ThirdQuotient

open TwoDTwo (tauObj sigmaObj baseRow bigGraph tauData isConnected_bigGraph finrank_map_hom
  finrank_map_hom_ne_zero)

universe v u

/-- The product of the first golden connection with the folding. -/
noncomputable abbrev crossedConn : Connection bigGraph foldGraph :=
  tauData.toConnection.comp foldConn

/-- The product of `crossedConn` with its conjugate, in the category of connections. -/
noncomputable abbrev crossedAlgebra : ConnCat bigGraph :=
  crossedConn.comp crossedConn.dual

/-- The algebra of the crossed connection is `τ (φ φ̄) τ` for the folding `φ`. -/
theorem nonempty_crossedAlgebra_iso :
    Nonempty (crossedAlgebra ≅ (tauObj ⊗ foldObj) ⊗ tauObj) := by
  obtain ⟨i⟩ : Nonempty (crossedAlgebra ≅ (tauObj ⊗ foldObj) ⊗ connDual tauObj) :=
    nonempty_iso_of_edgeEquiv
      (γ := crossedConn.comp crossedConn.dual)
      (γ' := (tauData.toConnection.comp (foldConn.comp foldConn.dual)).comp
        tauData.toConnection.dual)
      { toFun := fun P => ⟨(⟨(P.1.1.1.1, ⟨(P.1.1.1.2, P.1.2.1.2), P.2⟩), P.1.1.2⟩, P.1.2.1.1),
          P.1.2.2.symm⟩
        invFun := fun Q => ⟨(⟨(Q.1.1.1.1, Q.1.1.1.2.1.1), Q.1.1.2⟩,
          ⟨(Q.1.2, Q.1.1.1.2.1.2), Q.2.symm⟩), Q.1.1.1.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (fun _ => rfl) (fun _ => rfl) fun P Q => by
        change tauData.toConnection.W P.1.1.1.1 Q.1.1.1.1 *
            (foldConn.W P.1.1.1.2 Q.1.1.1.2 * foldConn.W Q.1.2.1.2 P.1.2.1.2) *
            tauData.toConnection.W Q.1.2.1.1 P.1.2.1.1 =
          tauData.toConnection.W P.1.1.1.1 Q.1.1.1.1 * foldConn.W P.1.1.1.2 Q.1.1.1.2 *
            (tauData.toConnection.W Q.1.2.1.1 P.1.2.1.1 * foldConn.W Q.1.2.1.2 P.1.2.1.2)
        ring
  obtain ⟨c, hc, h0⟩ := tau_conj_mem_flat
  obtain ⟨d⟩ : Nonempty (connDual tauObj ≅ tauObj) :=
    nonempty_iso_of_mem_flat isConnected_bigGraph (0 : Fin 10) (by decide +kernel)
      (by decide +kernel) hc h0
  exact ⟨i ≪≫ whiskerLeftIso _ d⟩

/-- The twelve objects in the category of connections. -/
noncomputable abbrev twelveObj : Fin 6 × Bool → ConnCat bigGraph :=
  family (C := ConnCat bigGraph) tauObj sigmaObj armObj

/-- The vertex of an object among the twelve in the row at the base. -/
def position (p : Fin 6 × Bool) : Fin 6 :=
  bif p.2 then exchangeIndex p.1 else p.1

/-- The vertical edges of the exchange. -/
theorem count_armObj : ∀ a b : Fin 10,
    Connection.count (K := bigGraph) (L := bigGraph) armObj a b =
      if TwoDTwo.armSwap a = b then 1 else 0 := by
  decide +kernel

/-- The twelve objects have unit rows at the base. -/
theorem count_twelveObj (p : Fin 6 × Bool) (x : Fin 10) :
    baseRow (twelveObj p) x = if (position p : ℕ) = x then 1 else 0 := by
  obtain ⟨i, _ | _⟩ := p
  · exact TwoDTwo.count_family i x
  · refine (Connection.count_comp (K := bigGraph) (L := bigGraph) (M := bigGraph)
      (TwoDTwo.family (C := ConnCat bigGraph) tauObj sigmaObj i) armObj (0 : Fin 10) x).trans ?_
    refine (Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (TwoDTwo.count_family i y)
      (count_armObj y x)).trans ?_
    revert i x
    decide

/-- Each of the five pairs of distinct objects in the same place at the base, other than that
of `τ σ τ`, is apart at the vertex `2`. -/
theorem sum_count_two : ∀ i : Fin 6, i ≠ 1 →
    ∑ x : Fin 10,
      Connection.count (K := bigGraph) (L := bigGraph) (twelveObj (i, false)) (2 : Fin 10) x *
        Connection.count (K := bigGraph) (L := bigGraph) (twelveObj (exchangeIndex i, true))
          (2 : Fin 10) x = 0
  | 0, _ => by decide +kernel
  | 1, h => absurd rfl h
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel

/-- The twelve objects are orthonormal, up to the morphisms between `τ σ τ` and `τ σ τ ε`. -/
theorem finrank_twelveObj_hom (p q : Fin 6 × Bool) (h : p = q ∨ p.1 ≠ 1 ∨ q.1 ≠ 1) :
    finrank ℂ (twelveObj p ⟶ twelveObj q) = if p = q then 1 else 0 := by
  let d : Fin 6 × Bool → ConnCat bigGraph := twelveObj
  have hr : ∀ p x, baseRow (d p) x = if (position p : ℕ) = x then 1 else 0 := count_twelveObj
  have hle := TwoDTwo.finrank_hom_le_rows (d p) (d q)
  simp only [hr] at hle
  split_ifs with hpq
  · subst hpq
    have h1 : finrank ℂ (d p ⟶ d p) ≠ 0 := (finrank_end_pos isConnected_bigGraph (d p)
      (a := (0 : Fin 10)) (b := Fin.castLE (show 6 ≤ 10 by norm_num) (position p))
      (ne_of_eq_of_ne (count_twelveObj p (Fin.castLE (by norm_num) (position p))) (by simp))).ne'
    have h2 : ∀ i : Fin 6, ∑ x : Fin 10, ((if (i : ℕ) = x then 1 else 0) *
        if (i : ℕ) = x then 1 else 0) = 1 := by decide
    rw [h2] at hle
    exact le_antisymm hle (Nat.pos_of_ne_zero h1)
  · by_cases hpos : position p = position q
    · have hkey : ∀ p q : Fin 6 × Bool, p ≠ q → position p = position q →
          (p = q ∨ p.1 ≠ 1 ∨ q.1 ≠ 1) → ∃ i : Fin 6, i ≠ 1 ∧
            (p = (i, false) ∧ q = (exchangeIndex i, true) ∨
              q = (i, false) ∧ p = (exchangeIndex i, true)) := by
        decide
      obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hkey p q hpq hpos h
      · refine Nat.le_zero.1 ((Connection.finrank_hom_le_sum_count isConnected_bigGraph _ _
          (2 : Fin 10)).trans_eq ?_)
        rw [← sum_count_two i hi]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      · exact Nat.le_zero.1 ((Connection.finrank_hom_le_sum_count isConnected_bigGraph _ _
          (2 : Fin 10)).trans_eq (sum_count_two i hi))
    · have h2 : ∀ i j : Fin 6, i ≠ j → ∑ x : Fin 10, ((if (j : ℕ) = x then 1 else 0) *
          if (i : ℕ) = x then 1 else 0) = 0 := by decide
      rw [h2 _ _ hpos] at hle
      exact Nat.le_zero.1 hle

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] {K' : ObjectProperty C} {G T S E : C}

/-- Orthonormality up to the morphisms between `T S T` and `T S T E` is orthonormality. -/
theorem finrank_family_hom (hK' : K'.IsFrobeniusClass ℂ G) (h : Rules G T S E) (hT : K' T)
    (hS : K' S) (hE : K' E)
    (horth : ∀ p q : Fin 6 × Bool, (p = q ∨ p.1 ≠ 1 ∨ q.1 ≠ 1) →
      finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0)
    (p q : Fin 6 × Bool) :
    finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0 := by
  have hs := hK'.toIsSchurClass
  have hF := prop_family hK' hT hS hE
  by_cases hpq : p = q ∨ p.1 ≠ 1 ∨ q.1 ≠ 1
  · exact horth p q hpq
  have hkey : ∀ p q : Fin 6 × Bool, ¬ (p = q ∨ p.1 ≠ 1 ∨ q.1 ≠ 1) →
      (p = (1, false) ∧ q = (1, true) ∨ p = (1, true) ∧ q = (1, false)) := by
    decide
  suffices h0 : finrank ℂ (family T S E (1, false) ⟶ family T S E (1, true)) = 0 by
    rw [if_neg fun e => hpq (Or.inl e)]
    rcases hkey p q hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0
    · exact (hs.finrank_comm (hF _) (hF _)).trans h0
  by_contra hne
  obtain ⟨eT⟩ := h.sqT
  obtain ⟨eS⟩ := h.sqS
  obtain ⟨r⟩ := h.braid
  obtain ⟨x⟩ := h.exchange
  obtain ⟨RT⟩ := TwoDTwo.three_tensor_square eT S
  obtain ⟨RS⟩ := TwoDTwo.three_tensor_square eS T
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hs.exists_iso_biprod (hF (1, false)) (hF (1, true))
    ((horth _ _ (Or.inl rfl)).trans (if_pos rfl)) hne
  let R : C := (T ⊗ S) ⊗ T
  have hR : K' R := hF (1, false)
  have hTS : K' (T ⊗ S) := hF (3, false)
  have hSTE : K' ((S ⊗ T) ⊗ E) := hF (4, true)
  have hRE : K' (R ⊗ E) := hF (1, true)
  -- the morphisms from `T S` to `T S T E T`, counted in two ways
  have e₁ : (R ⊗ E) ⊗ T ≅ (S ⊗ T) ⊗ E ⊞ R ⊗ E :=
    α_ R E T ≪≫ whiskerLeftIso R x ≪≫ (α_ R S E).symm ≪≫
      whiskerRightIso (whiskerRightIso r S ≪≫ RS ≪≫ biprod.mapIso (Iso.refl _) r.symm) E ≪≫
      biprodWhiskerRightIso _ _ E
  have e₂ : (R ⊗ E) ⊗ T ≅ (T ⊗ S ⊞ R) ⊞ Z ⊗ T :=
    whiskerRightIso (show R ⊗ E ≅ R ⊞ Z from e) T ≪≫ biprodWhiskerRightIso _ _ T ≪≫
      biprod.mapIso RT (Iso.refl _)
  have h1 : finrank ℂ (T ⊗ S ⟶ (S ⊗ T) ⊗ E ⊞ R ⊗ E) = 0 := by
    rw [hs.finrank_hom_biprod hSTE hRE hTS]
    exact congrArg₂ (· + ·) ((horth (3, false) (4, true) (by decide)).trans (if_neg (by decide)))
      ((horth (3, false) (1, true) (by decide)).trans (if_neg (by decide)))
  rw [← ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl _) e₁,
    ObjectProperty.IsSchurClass.finrank_hom_congr (Iso.refl _) e₂,
    hs.finrank_hom_biprod (hs.prop_biprod hTS hR) (hK'.prop_tensor hZ hT) hTS,
    hs.finrank_hom_biprod hTS hR hTS,
    show finrank ℂ (T ⊗ S ⟶ T ⊗ S) = 1 from
      (horth (3, false) (3, false) (Or.inl rfl)).trans (if_pos rfl)] at h1
  omega

variable (Φ : ConnCat bigGraph ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [Φ.Additive]
  [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful] in
/-- The images of the twelve connections are the twelve objects made from those of `τ`, `σ`
and `ε`. -/
theorem nonempty_family_iso_map : ∀ p : Fin 6 × Bool,
    Nonempty (family (Φ.obj tauObj) (Φ.obj sigmaObj) (Φ.obj armObj) p ≅ Φ.obj (twelveObj p)) := by
  rintro ⟨i, _ | _⟩
  · exact TwoDTwo.nonempty_family_iso_map Φ i
  · obtain ⟨a⟩ := TwoDTwo.nonempty_family_iso_map Φ i
    exact ⟨whiskerRightIso a _ ≪≫ Functor.Monoidal.μIso Φ _ armObj⟩

/-- **The crossed 2D2 rules in the image of the category of connections.** -/
theorem exists_rules (hK' : K'.IsFrobeniusClass ℂ G) (hΦ : ∀ γ, K' (Φ.obj γ))
    (e : Φ.obj crossedAlgebra ≅ G) :
    ∃ T S E : C, K' T ∧ K' S ∧ K' E ∧ Rules G T S E ∧
      ∀ p q, finrank ℂ (family T S E p ⟶ family T S E q) = if p = q then 1 else 0 := by
  have hs := hK'.toIsSchurClass
  have hK := isConnected_bigGraph
  obtain ⟨hT, hS, hb⟩ := TwoDTwo.nonempty_golden_rules Φ hs hΦ
  let μ := fun γ δ => Functor.Monoidal.μIso Φ γ δ
  let ε := Functor.Monoidal.εIso Φ
  have one : ∀ p, finrank ℂ (Φ.obj (twelveObj p) ⟶ Φ.obj (twelveObj p)) = 1 := fun p => by
    rw [finrank_map_hom, finrank_twelveObj_hom p p (Or.inl rfl), if_pos rfl]
  have h01 : finrank ℂ (Φ.obj armObj ⟶ Φ.obj (𝟙_ (ConnCat bigGraph))) = 0 := by
    rw [finrank_map_hom]
    exact Nat.le_zero.1 ((Connection.finrank_hom_le_sum_count hK _ _ (2 : Fin 10)).trans
      (by decide +kernel))
  have hE1 : finrank ℂ (Φ.obj armObj ⟶ Φ.obj armObj) = 1 :=
    (ObjectProperty.IsSchurClass.finrank_hom_congr (Φ.mapIso (λ_ armObj).symm)
      (Φ.mapIso (λ_ armObj).symm)).trans (one (0, true))
  -- the folding times its conjugate is `𝟙 ⊞ ε`
  obtain ⟨ff⟩ := TwoDTwo.exists_iso_biprod_of_finrank_end_le_two hs (hΦ _) (hΦ _) (hΦ _)
    (one (0, false)) hE1 h01 (finrank_map_hom_ne_zero Φ fold_unit_mem_flat)
    (finrank_map_hom_ne_zero Φ fold_arm_mem_flat)
    ((finrank_map_hom Φ foldObj foldObj).trans_le
      ((Connection.finrank_hom_le_sum_count hK foldObj foldObj (2 : Fin 10)).trans
        (by decide +kernel)))
  obtain ⟨c, hc, h0⟩ := arm_sq_mem_flat
  obtain ⟨w⟩ := nonempty_iso_of_mem_flat hK (0 : Fin 10) (by decide +kernel) (by decide +kernel)
    hc h0
  obtain ⟨c, hc, h0⟩ := arm_tau_mem_flat
  obtain ⟨x⟩ := nonempty_iso_of_mem_flat hK (0 : Fin 10) (by decide +kernel) (by decide +kernel)
    hc h0
  obtain ⟨a⟩ := nonempty_crossedAlgebra_iso
  obtain ⟨eT⟩ := hT
  let T := Φ.obj tauObj
  let S := Φ.obj sigmaObj
  let E := Φ.obj armObj
  have ex : E ⊗ T ≅ S ⊗ E := μ armObj tauObj ≪≫ Φ.mapIso x ≪≫ (μ sigmaObj armObj).symm
  have hrules : Rules G T S E :=
    { sqT := ⟨eT⟩
      sqS := hS
      braid := hb
      invol := ⟨μ armObj armObj ≪≫ Φ.mapIso w.symm ≪≫ ε.symm⟩
      exchange := ⟨ex⟩
      gen := ⟨e.symm ≪≫ Φ.mapIso a ≪≫ (μ _ _).symm ≪≫ whiskerRightIso (μ tauObj foldObj).symm T ≪≫
        whiskerRightIso (whiskerLeftIso T (ff ≪≫ biprod.mapIso ε.symm (Iso.refl E)) ≪≫
          whiskerLeftBiprodIso T _ _ ≪≫ biprod.mapIso (ρ_ T) (Iso.refl _)) T ≪≫
        biprodWhiskerRightIso _ _ T ≪≫
        biprod.mapIso eT (α_ T E T ≪≫ whiskerLeftIso T ex ≪≫ (α_ T S E).symm)⟩ }
  refine ⟨T, S, E, hΦ _, hΦ _, hΦ _, hrules,
    finrank_family_hom hK' hrules (hΦ _) (hΦ _) (hΦ _) fun p q hpq => ?_⟩
  obtain ⟨i⟩ := nonempty_family_iso_map Φ p
  obtain ⟨j⟩ := nonempty_family_iso_map Φ q
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr i j, finrank_map_hom,
    finrank_twelveObj_hom p q hpq]

end FarTopology.Subfactor.ThirdQuotient
