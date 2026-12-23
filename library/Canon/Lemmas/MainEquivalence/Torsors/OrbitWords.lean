import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.MainEquivalence.Torsors.GluingPoints

/-!
# Words of root elements that glue moved bundles

The universal point of an orbit is a word of root elements, one for each coordinate of the orbit. If
a bundle is glued by a word of root elements and a point `γ` of the torus, its change by the
universal point of the orbit of `κ` is glued by the longer word and the point `γ τ ^ κ`.

## Main results

* `HopfAlgebra.CellDatum.exists_gluingPoint_mul_unitPoint`
-/

noncomputable section

universe u

open TensorProduct
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {Λ : Type u} [AddCommGroup Λ] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)

/-- Root points of the sum of the terms with a property. -/
theorem x_list_sum {R J : Type*} [CommRing R] [Algebra k R] (i : ι) (s : J → Prop) [DecidablePred s]
    (a : J → R) (l : List J) : D.x i (l.map fun j ↦ if s j then a j else 0).sum =
      ((l.filter fun j ↦ s j).map fun j ↦ D.x i (a j)).prod := by
  induction l with
  | nil => exact D.x_zero i
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : s j
    · rw [if_pos h, D.x_add, ih, List.filter_cons_of_pos (by simpa), List.map_cons, List.prod_cons]
    · rw [if_neg h, zero_add, ih, List.filter_cons_of_neg (by simpa)]

variable {b} in
/-- The words of the terms with numbers in a set. -/
theorem exists_orbitTerms (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (m : ι → ℤ) (κ : Λ →+ ℤ)
    (s : ℕ → Prop) [DecidablePred s] : ∃ L : List (D.OrbitIndex b m κ), L.Nodup ∧
      (∀ p, p ∈ L ↔ s p.2) ∧ ∀ {B T : Type u} [CommRing B] [Algebra k B] [CommRing T] [Algebra k T]
        (α : MvPolynomial (D.OrbitIndex b m κ) B →ₐ[k] T) (t : Tˣ),
        (D.lpos.map fun i ↦ D.x i (D.unitParameter b α t s i)).prod =
          (L.map fun p ↦ D.x p.1.1 (α (.X p) * (t ^ ((p.2 : ℤ) - m p.1.1) : Tˣ))).prod := by
  let l : List {i // b.IsPos i} := D.lpos.pmap Subtype.mk fun i hi ↦ (hlpos i).1 hi
  have hl : l.map Subtype.val = D.lpos := by simp [l, List.map_pmap]
  have hl₀ : l.Nodup := .of_map Subtype.val (hl ▸ D.lpos_nodup)
  have hl₁ (i) : i ∈ l := by simp [l, hlpos]
  let F (i : {i // b.IsPos i}) : List (D.OrbitIndex b m κ) :=
    ((List.finRange _).filter fun j : Fin _ ↦ s j).map (Sigma.mk i)
  refine ⟨l.flatMap F, List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, ?_⟩, fun p ↦ ?_, fun α t ↦ ?_⟩
  · exact (List.Nodup.filter _ (List.nodup_finRange _)).map sigma_mk_injective
  · refine hl₀.imp fun {i j} hij p hi hj ↦ hij ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hi
    obtain ⟨_, -, h⟩ := List.mem_map.1 hj
    exact (congrArg Sigma.fst h).symm
  · refine ⟨fun h ↦ ?_, fun h ↦ List.mem_flatMap.2 ⟨p.1, hl₁ _, List.mem_map.2
      ⟨p.2, List.mem_filter.2 ⟨List.mem_finRange _, by simpa⟩, rfl⟩⟩⟩
    obtain ⟨i, -, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    simpa using List.of_mem_filter hj
  · rw [← hl, List.map_map, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    refine Eq.trans ?_ (congrArg List.prod (List.map_map ..).symm)
    refine Eq.trans ?_ (D.x_list_sum i.1 (fun j : Fin _ ↦ s j) _ (List.finRange _))
    exact congrArg (D.x i.1) ((dif_pos i.2).trans (Fin.sum_univ_def _))

/-- **The gluing of a bundle changed by the universal point of an orbit.** -/
theorem exists_gluingPoint_mul_unitPoint (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (m : ι → ℤ)
    (κ : Λ →+ ℤ) : ∃ (n' : ℕ) (p : Fin n' ≃ D.OrbitIndex b m κ),
      ∀ {A B R : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing R]
        [Algebra k R] (γ : Multiplicative Λ →* A) (τ : Aˣ) {n : ℕ} (i : Fin n → ι) (f : Fin n → A)
        (y : Fin n → R) (θ : MvPolynomial (D.OrbitIndex b m κ) B →ₐ[k] R),
        D.gluingPoint γ i f y * D.unitPoint b (Algebra.TensorProduct.includeLeft.comp θ)
            (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toMonoidHom τ) =
          D.gluingPoint (SatakeTheory.MainEquivalence.movePoint γ τ κ)
            (Fin.append i fun j ↦ (p j).1.1) (Fin.append f fun j ↦ D.orbitFunction b γ τ (p j))
              (Fin.append y fun j ↦ θ (.X (p j))) := by
  obtain ⟨L₀, nd₀, mem₀, h₀⟩ := D.exists_orbitTerms hlpos m κ (· = 0)
  obtain ⟨L₁, nd₁, mem₁, h₁⟩ := D.exists_orbitTerms hlpos m κ (· ≠ 0)
  let L := L₀ ++ L₁
  have nd : L.Nodup := nd₀.append nd₁ fun p h h' ↦ (mem₁ p).1 h' ((mem₀ p).1 h)
  have mem (p) : p ∈ L := List.mem_append.2 ((em _).imp (mem₀ p).2 (mem₁ p).2)
  classical
  refine ⟨L.length, nd.getEquivOfForallMemList L mem, fun {A B R} _ _ _ _ _ _ γ τ n i f y θ ↦ ?_⟩
  let ρ : A →* R ⊗[k] A := (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A).toMonoidHom
  let α : MvPolynomial (D.OrbitIndex b m κ) B →ₐ[k] R ⊗[k] A :=
    Algebra.TensorProduct.includeLeft.comp θ
  have hu : D.unitPoint b α (Units.map ρ τ) =
      (L.map fun p ↦ D.x p.1.1 (θ (.X p) ⊗ₜ[k] ((τ ^ ((p.2 : ℤ) - m p.1.1) : Aˣ) : A))).prod *
        D.tor (SatakeTheory.MainEquivalence.movePoint 1 (Units.map ρ τ) κ) := by
    rw [unitPoint, h₀, h₁, ← List.prod_append, ← List.map_append]
    refine congrArg (fun l ↦ List.prod l * _) (List.map_congr_left fun p _ ↦ congrArg (D.x _) ?_)
    rw [← map_zpow]
    exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans
      (congrArg₂ (· ⊗ₜ[k] ·) (mul_one _) (one_mul _))
  have ht (g : D.OrbitIndex b m κ → R ⊗[k] A) :
      D.tor (ρ.comp γ) * (L.map fun p ↦ D.x p.1.1 (g p)).prod =
        (L.map fun p ↦ D.x p.1.1 (ρ (γ (ofAdd (D.P.root p.1.1))) * g p)).prod *
          D.tor (ρ.comp γ) := by
    rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun p _ ↦ D.tor_x _ _ _)
  have hm : D.tor (ρ.comp (SatakeTheory.MainEquivalence.movePoint γ τ κ)) = D.tor (ρ.comp γ) *
      D.tor (SatakeTheory.MainEquivalence.movePoint 1 (Units.map ρ τ) κ) := by
    refine (congrArg D.tor (MonoidHom.ext fun z ↦ ?_)).trans (torusPoint_mul D.torus _ _)
    refine (map_mul ρ _ _).trans (congrArg (ρ (γ z) * ·) (Eq.trans ?_ (one_mul _).symm))
    exact congrArg Units.val (map_zpow (Units.map ρ) τ (κ z.toAdd))
  let e := nd.getEquivOfForallMemList L mem
  have hw : (List.ofFn fun j ↦ D.x (Fin.append i (fun j ↦ (e j).1.1) j)
      (Fin.append y (fun j ↦ θ (.X (e j))) j ⊗ₜ[k]
        Fin.append f (fun j ↦ D.orbitFunction b γ τ (e j)) j)) =
      (List.ofFn fun j ↦ D.x (i j) (y j ⊗ₜ[k] f j)) ++
        L.map fun p ↦ D.x p.1.1 (θ (.X p) ⊗ₜ[k] D.orbitFunction b γ τ p) := by
    refine Eq.trans (congrArg List.ofFn (funext fun j ↦ ?_)) ((List.ofFn_fin_append
      (fun j ↦ D.x (i j) (y j ⊗ₜ[k] f j)) _).trans (congrArg (_ ++ ·)
        (List.ofFn_getElem_eq_map L fun p ↦ D.x p.1.1 (θ (.X p) ⊗ₜ[k] D.orbitFunction b γ τ p))))
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      rfl
  refine (congrArg (_ * ·) hu).trans (Eq.trans ?_ (congrArg₂ (List.prod · * ·) hw hm).symm)
  rw [gluingPoint, List.prod_append, mul_assoc, ← mul_assoc (D.tor _), ht, ← mul_assoc, ← mul_assoc,
    ← mul_assoc]
  refine congrArg (fun l ↦ _ * List.prod l * _ * _) (List.map_congr_left fun p _ ↦
    congrArg (D.x _) ?_)
  refine (Algebra.TensorProduct.tmul_mul_tmul (1 : R) (θ (.X p)) (γ _) _).trans ?_
  rw [one_mul]
  rfl

end HopfAlgebra.CellDatum

end
