import Canon.Lemmas.StatementNotions.Supercohomology.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# The homotopy groups of the superspace of supercohomology

Pointed simplices of the dimensions two, three and four are classified by the value of the Majorana
layer, the fermion layer and the phases, and the product of homotopy groups is the sum of these
values.  In the other dimensions the homotopy groups are trivial.
-/

open CategoryTheory Simplicial SSet

namespace StatementNotions

namespace Supersimplex

open Supercocycle Cochain Family

/-- The zero cocycles on the boundary of a simplex. -/
def zeroFamily (n : ℕ) : Family fun m (v : Fin m → Fin n) => InBoundary v where
  val {m} _ _ := zero (Fin m)
  comp := fun {_ _ _} ⟨j, h⟩ φ => ⟨j, fun i => h (φ i)⟩
  val_comp _ _ _ := rfl

/-- The layers of the zero cocycles vanish. -/
theorem eval_zeroFamily {n : ℕ} {A : Type} [Zero A] {m : ℕ} {e : Supersimplex (Fin m) → A}
    (he : e (zero _) = 0) (v : Fin m → Fin n) : (zeroFamily n).eval e v = 0 := by
  unfold eval
  split_ifs
  exacts [he, rfl]

/-- A fermion layer that vanishes on the boundary extends to a pointed cocycle if the simplex has
not six vertices. -/
theorem exists_isPointed_of_fermion {n : ℕ} (hn : 6 ≠ n) {γ : (zeroFamily n).MajoranaExtension}
    (β : (zeroFamily n).FermionExtension γ) :
    ∃ x : Supersimplex (Fin n), IsPointed x ∧ x.majorana = γ.fn ∧ x.fermion = β.fn := by
  obtain ⟨α, hα, hα'⟩ := exists_extension_boundary
    ((zeroFamily n).eval fun x => Additive.ofMul (x.phase 0 1 2 3 4)) β.square β.square_closed
    (fun v hv => β.coboundary_phase hv) fun h => (hn h).elim
  obtain ⟨x, h1, h2, -, hx⟩ := β.exists_cocycle α hα hα'
  exact ⟨x, fun v hv => hx v hv, h1, h2⟩

/-- A pointed 2-simplex with a given Majorana layer. -/
theorem exists_isPointed_majorana (a : ZMod 2) :
    ∃ x : Supersimplex (Fin 3), IsPointed x ∧ x.majorana 0 1 2 = a := by
  obtain ⟨z, hz, hz', rfl⟩ := exists_generator 3 a
  let γ : (zeroFamily 3).MajoranaExtension :=
    ⟨z, fun {v} hv => (hz v hv).trans (eval_zeroFamily rfl v).symm, hz'⟩
  obtain ⟨β, hβ, hβ'⟩ := exists_extension_boundary ((zeroFamily 3).eval fun x => x.fermion 0 1 2 3)
    γ.square γ.square_closed (fun v hv => γ.coboundary_fermion hv) fun h => by omega
  obtain ⟨x, hx, h1, -⟩ := exists_isPointed_of_fermion (by omega)
    (⟨β, fun {v} hv => hβ v hv, hβ'⟩ : (zeroFamily 3).FermionExtension γ)
  refine ⟨x, hx, h1 ▸ congrArg z (funext fun i => ?_)⟩
  fin_cases i <;> rfl

/-- A pointed 3-simplex with a given fermion layer. -/
theorem exists_isPointed_fermion (a : ZMod 2) :
    ∃ x : Supersimplex (Fin 4), IsPointed x ∧ x.fermion 0 1 2 3 = a := by
  obtain ⟨z, hz, hz', rfl⟩ := exists_generator 4 a
  let γ : (zeroFamily 4).MajoranaExtension :=
    ⟨0, fun {v} hv => (eval_zeroFamily rfl v).symm, fun v => coboundary_eq_zero fun _ => rfl⟩
  obtain ⟨x, hx, -, h2⟩ := exists_isPointed_of_fermion (by omega)
    (⟨z, fun {v} hv => (hz v hv).trans (eval_zeroFamily rfl v).symm, fun v =>
      (hz' v).trans (mul_zero _).symm⟩ : (zeroFamily 4).FermionExtension γ)
  refine ⟨x, hx, h2 ▸ congrArg z (funext fun i => ?_)⟩
  fin_cases i <;> rfl

/-- A pointed 4-simplex with a given phase. -/
theorem exists_isPointed_phase (a : ℂˣ) :
    ∃ x : Supersimplex (Fin 5), IsPointed x ∧ x.phase 0 1 2 3 4 = a := by
  obtain ⟨z, hz, hz', ha⟩ := exists_generator 5 (Additive.ofMul a)
  refine ⟨{ zero (Fin 5) with
    phase := fun a b c d e => (z ![a, b, c, d, e]).toMul
    phase_coboundary := fun a b c d e f =>
      ((coboundary_four z a b c d e f).symm.trans (hz' _)).trans
        (Eq.trans (by simp [zero]; rfl) ((zero (Fin 5)).coboundary_phase a b c d e f)) },
    fun {m} v hv => ?_, ?_⟩
  · refine Supersimplex.ext rfl rfl rfl ?_
    funext a b c d e
    obtain ⟨j, hj⟩ := hv
    exact hz _ ⟨j, fun i => by fin_cases i <;> exact hj _⟩
  · refine (congrArg (fun v => (z v).toMul) (funext fun i => ?_)).trans (congrArg Additive.toMul ha)
    fin_cases i <;> rfl

end Supersimplex

open Supercocycle Supersimplex

/-- The base point of the superspace of supercohomology. -/
abbrev base : supercohomologySpace.X _⦋0⦌ := zero (Fin 1)

/-- The cocycle of a pointed simplex is pointed. -/
theorem isPointed_simplexCocycle {n : ℕ} (f : supercohomologySpace.X.PtSimplex n base) :
    IsPointed (simplexCocycle f.map) := by
  intro m v hv
  obtain _ | n := n
  · obtain ⟨j, hj⟩ := hv
    obtain _ | m := m
    · ext a <;> exact a.elim0
    · exact (hj 0 (by omega)).elim
  · obtain ⟨j, w, rfl⟩ := exists_face_boundary hv
    have h := (simplexCocycle_delta f.map j).symm.trans
      (congrArg simplexCocycle (PtSimplex.δ_map f j))
    exact (congrArg (pullback w) h)

/-- The pointed simplex of a pointed cocycle. -/
theorem exists_ptSimplex {n : ℕ} {x : Supersimplex (Fin (n + 1))} (hx : IsPointed x) :
    ∃ f : supercohomologySpace.X.PtSimplex n base, simplexCocycle f.map = x := by
  refine ⟨⟨yonedaEquiv.symm x, ?_⟩, Equiv.apply_symm_apply _ _⟩
  obtain _ | n := n
  · ext
  · refine boundary.hom_ext fun j => yonedaEquiv.injective ?_
    have h : simplexCocycle (stdSimplex.δ j ≫ yonedaEquiv.symm x) = zero _ :=
      (simplexCocycle_delta _ j).trans (hx j.succAbove ⟨j, Fin.succAbove_ne j⟩)
    have h' : stdSimplex.δ j ≫ yonedaEquiv.symm x = const base := yonedaEquiv.injective h
    simpa using! h'

/-- Any two vertices are joined by an edge. -/
theorem exists_edge_supercohomologySpace (x y : supercohomologySpace.X _⦋0⦌) :
    ∃ e : supercohomologySpace.X _⦋1⦌, supercohomologySpace.X.δ 1 e = x ∧
      supercohomologySpace.X.δ 0 e = y := by
  have h (z : Supersimplex (Fin 1)) : IsPointed z := by
    rintro (_ | m) v ⟨j, hj⟩
    · exact Supersimplex.ext (funext fun a => a.elim0) (funext fun a => a.elim0)
        (funext fun a => a.elim0) (funext fun a => a.elim0)
    · exact (hj 0 (Subsingleton.elim _ _)).elim
  obtain ⟨e, he⟩ := exists_filling (n := 1) (g := ![y, x]) (fun j => h _) nofun nofun nofun
  exact ⟨e, he 1, he 0⟩

/-- A product of pointed simplices in the sense of homotopy groups is a simplex with these faces. -/
theorem nonempty_mulStruct_iff {n : ℕ} (f g fg : supercohomologySpace.X.PtSimplex (n + 1) base)
    (i : Fin (n + 1)) : Nonempty (PtSimplex.MulStruct f g fg i) ↔
      ∃ x : Supersimplex (Fin (n + 3)), ∀ j, pullback j.succAbove x =
        if j = i.castSucc.castSucc then simplexCocycle g.map else
          if j = i.castSucc.succ then simplexCocycle fg.map else
            if j = i.succ.succ then simplexCocycle f.map else zero _ := by
  constructor
  · rintro ⟨h⟩
    refine ⟨simplexCocycle h.map, fun j => (simplexCocycle_delta h.map j).symm.trans ?_⟩
    split_ifs with h1 h2 h3
    · rw [h1, h.δ_castSucc_castSucc_map]
    · rw [h2, h.δ_succ_castSucc_map]
    · rw [h3, h.δ_succ_succ_map]
    · rcases lt_or_ge j i.castSucc.castSucc with h4 | h4
      · exact congrArg simplexCocycle (h.δ_map_of_lt j h4)
      · exact congrArg simplexCocycle (h.δ_map_of_gt j (by grind))
  · rintro ⟨x, hx⟩
    have key (j : Fin (n + 3)) (f : Δ[n + 1] ⟶ supercohomologySpace.X)
        (h : pullback j.succAbove x = simplexCocycle f) :
        stdSimplex.δ j ≫ yonedaEquiv.symm x = f :=
      yonedaEquiv.injective ((simplexCocycle_delta _ j).trans h)
    exact ⟨{
      map := yonedaEquiv.symm x
      δ_castSucc_castSucc_map := key _ _ ((hx _).trans (if_pos rfl))
      δ_succ_castSucc_map := key _ _ ((hx _).trans (by rw [if_neg (by grind), if_pos rfl]))
      δ_succ_succ_map := key _ _ ((hx _).trans (by
        rw [if_neg (by grind), if_neg (by grind), if_pos rfl]))
      δ_map_of_lt := fun j hj => key _ _ ((hx _).trans (by
        rw [if_neg (by grind), if_neg (by grind), if_neg (by grind)]
        rfl))
      δ_map_of_gt := fun j hj => key _ _ ((hx _).trans (by
        rw [if_neg (by grind), if_neg (by grind), if_neg (by grind)]
        rfl)) }⟩

/-- The faces of a product of pointed simplices. -/
def productFaces {n : ℕ} (f g fg : Supersimplex (Fin (n + 2))) (i : Fin (n + 1)) (j : Fin (n + 3)) :
    Supersimplex (Fin (n + 2)) :=
  if j = i.castSucc.castSucc then g else if j = i.castSucc.succ then fg else
    if j = i.succ.succ then f else zero _

theorem isPointed_productFaces {n : ℕ} {f g fg : Supersimplex (Fin (n + 2))} (hf : IsPointed f)
    (hg : IsPointed g) (hfg : IsPointed fg) (i : Fin (n + 1)) (j : Fin (n + 3)) :
    IsPointed (productFaces f g fg i j) := by
  unfold productFaces
  split_ifs
  exacts [hg, hfg, hf, fun _ _ => rfl]

/-- The alternating sum of the values of the faces of a product. -/
theorem faceSum_productFaces {n : ℕ} {A : Type} [AddCommGroup A]
    (e : Supersimplex (Fin (n + 2)) → A) (he : e (zero _) = 0)
    (f g fg : Supersimplex (Fin (n + 2))) (i : Fin (n + 1)) :
    faceSum e (productFaces f g fg i) = 0 ↔ e fg = e f + e g := by
  have h : faceSum e (productFaces f g fg i) = (-1 : ℤ) ^ (i : ℕ) • (e f + e g - e fg) := by
    have h1 (j : Fin (n + 3)) : (-1 : ℤ) ^ (j : ℕ) • e (productFaces f g fg i j) =
        (if j = i.castSucc.castSucc then (-1 : ℤ) ^ (i : ℕ) • e g else 0) +
        (if j = i.castSucc.succ then -(-1 : ℤ) ^ (i : ℕ) • e fg else 0) +
        (if j = i.succ.succ then (-1 : ℤ) ^ (i : ℕ) • e f else 0) := by
      have n1 : i.castSucc.castSucc ≠ i.castSucc.succ := by grind
      have n2 : i.castSucc.castSucc ≠ i.succ.succ := by grind
      have n3 : i.castSucc.succ ≠ i.succ.succ := by grind
      unfold productFaces
      by_cases h1 : j = i.castSucc.castSucc
      · subst h1
        simp [n1, n2]
      by_cases h2 : j = i.castSucc.succ
      · subst h2
        rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl, if_neg n3, zero_add, add_zero,
          Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one]
      by_cases h3 : j = i.succ.succ
      · subst h3
        rw [if_neg h1, if_neg h2, if_pos rfl, if_neg h1, if_neg h2, if_pos rfl, zero_add, zero_add,
          Fin.val_succ, Fin.val_succ, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1, if_neg h2, if_neg h3, he, smul_zero]
        simp
    unfold faceSum
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' , Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), smul_sub, smul_add, neg_smul]
    abel
  rw [h]
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h' | h' <;> rw [h'] <;>
    simp [sub_eq_zero, eq_comm]

/-- The alternating sum of the Majorana layers of the faces of a simplex vanishes. -/
theorem faceSum_majorana (x : Supersimplex (Fin 4)) :
    faceSum (fun y => y.majorana 0 1 2) (fun j => pullback j.succAbove x) = 0 := by
  rw [faceSum, Fin.sum_univ_four]
  change (1 : ℤ) • x.majorana 1 2 3 + (-1 : ℤ) • x.majorana 0 2 3 + (1 : ℤ) • x.majorana 0 1 3 +
    (-1 : ℤ) • x.majorana 0 1 2 = 0
  simp only [one_smul, neg_smul, Cochain.neg_eq_self]
  exact x.majorana_coboundary 0 1 2 3

/-- The Majorana layer of a simplex with pointed faces vanishes on small tuples. -/
theorem majorana_eq_zero {n : ℕ} (hn : 3 < n) {x : Supersimplex (Fin (n + 1))}
    (hx : ∀ j : Fin (n + 1), IsPointed (pullback j.succAbove x)) (a b c : Fin (n + 1)) :
    x.majorana a b c = 0 := by
  obtain ⟨j, w, hw, hw'⟩ := exists_isPointed (by omega : 3 + 1 < n + 1) ![a, b, c]
  have h := congrArg (fun y => y.majorana 0 1 2) (hx j w hw')
  change x.majorana ((j.succAbove ∘ w) 0) ((j.succAbove ∘ w) 1) ((j.succAbove ∘ w) 2) = 0 at h
  rwa [← hw] at h

/-- The fermion layer of a simplex with pointed faces vanishes on small tuples. -/
theorem fermion_eq_zero {n : ℕ} (hn : 4 < n) {x : Supersimplex (Fin (n + 1))}
    (hx : ∀ j : Fin (n + 1), IsPointed (pullback j.succAbove x)) (a b c d : Fin (n + 1)) :
    x.fermion a b c d = 0 := by
  obtain ⟨j, w, hw, hw'⟩ := exists_isPointed (by omega : 4 + 1 < n + 1) ![a, b, c, d]
  have h := congrArg (fun y => y.fermion 0 1 2 3) (hx j w hw')
  change x.fermion ((j.succAbove ∘ w) 0) ((j.succAbove ∘ w) 1) ((j.succAbove ∘ w) 2)
    ((j.succAbove ∘ w) 3) = 0 at h
  rwa [← hw] at h

/-- The alternating sum of the fermion layers of the pointed faces of a simplex vanishes. -/
theorem faceSum_fermion {x : Supersimplex (Fin 5)}
    (hx : ∀ j : Fin 5, IsPointed (pullback j.succAbove x)) :
    faceSum (fun y => y.fermion 0 1 2 3) (fun j => pullback j.succAbove x) = 0 := by
  rw [faceSum, Fin.sum_univ_five]
  change (1 : ℤ) • x.fermion 1 2 3 4 + (-1 : ℤ) • x.fermion 0 2 3 4 + (1 : ℤ) • x.fermion 0 1 3 4 +
    (-1 : ℤ) • x.fermion 0 1 2 4 + (1 : ℤ) • x.fermion 0 1 2 3 = 0
  simp only [one_smul, neg_smul, Cochain.neg_eq_self]
  refine (x.coboundary_fermion 0 1 2 3 4).trans ?_
  rw [fermionCoboundary, majorana_eq_zero (by omega) hx 2 3 4, mul_zero]

/-- The alternating product of the phases of the pointed faces of a simplex is one. -/
theorem faceSum_phase {x : Supersimplex (Fin 6)}
    (hx : ∀ j : Fin 6, IsPointed (pullback j.succAbove x)) :
    faceSum (fun y => Additive.ofMul (y.phase 0 1 2 3 4))
      (fun j => pullback j.succAbove x) = 0 := by
  rw [faceSum, Fin.sum_univ_six]
  change (1 : ℤ) • Additive.ofMul (x.phase 1 2 3 4 5) +
    (-1 : ℤ) • Additive.ofMul (x.phase 0 2 3 4 5) + (1 : ℤ) • Additive.ofMul (x.phase 0 1 3 4 5) +
    (-1 : ℤ) • Additive.ofMul (x.phase 0 1 2 4 5) + (1 : ℤ) • Additive.ofMul (x.phase 0 1 2 3 5) +
    (-1 : ℤ) • Additive.ofMul (x.phase 0 1 2 3 4) = 0
  simp only [one_smul, neg_smul, ← sub_eq_add_neg]
  refine (x.coboundary_phase 0 1 2 3 4 5 : _ = _).trans ?_
  simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, majorana_eq_zero (by omega) hx,
    fermion_eq_zero (by omega) hx]
  rfl

/-- A product of pointed simplices exists if the values of the faces add up in the dimensions of the
three layers. -/
theorem nonempty_mulStruct {n : ℕ} {f g fg : supercohomologySpace.X.PtSimplex (n + 1) base}
    {i : Fin (n + 1)}
    (h₂ : ∀ h : 3 = n + 2, faceSum (fun x => (pullback (Fin.cast h) x).majorana 0 1 2)
      (productFaces (simplexCocycle f.map) (simplexCocycle g.map) (simplexCocycle fg.map) i) = 0)
    (h₃ : ∀ h : 4 = n + 2, faceSum (fun x => (pullback (Fin.cast h) x).fermion 0 1 2 3)
      (productFaces (simplexCocycle f.map) (simplexCocycle g.map) (simplexCocycle fg.map) i) = 0)
    (h₄ : ∀ h : 5 = n + 2,
      faceSum (fun x => Additive.ofMul ((pullback (Fin.cast h) x).phase 0 1 2 3 4))
      (productFaces (simplexCocycle f.map) (simplexCocycle g.map) (simplexCocycle fg.map) i) = 0) :
    Nonempty (PtSimplex.MulStruct f g fg i) :=
  (nonempty_mulStruct_iff f g fg i).2 (exists_filling (isPointed_productFaces
    (isPointed_simplexCocycle f) (isPointed_simplexCocycle g) (isPointed_simplexCocycle fg) i)
    h₂ h₃ h₄)

/-- The product of pointed 2-simplices adds the Majorana layers. -/
theorem nonempty_mulStruct_two_iff (f g fg : supercohomologySpace.X.PtSimplex 2 base) (i : Fin 2) :
    Nonempty (PtSimplex.MulStruct f g fg i) ↔ (simplexCocycle fg.map).majorana 0 1 2 =
      (simplexCocycle f.map).majorana 0 1 2 + (simplexCocycle g.map).majorana 0 1 2 := by
  rw [← faceSum_productFaces (fun y => y.majorana 0 1 2) rfl _ _ _ i]
  refine ⟨fun h => ?_, fun h => nonempty_mulStruct (fun _ => h) (by omega) (by omega)⟩
  obtain ⟨x, hx⟩ := (nonempty_mulStruct_iff f g fg i).1 h
  exact (congrArg _ (funext fun j => (hx j).symm)).trans (faceSum_majorana x)

/-- The product of pointed 3-simplices adds the fermion layers. -/
theorem nonempty_mulStruct_three_iff (f g fg : supercohomologySpace.X.PtSimplex 3 base)
    (i : Fin 3) : Nonempty (PtSimplex.MulStruct f g fg i) ↔
      (simplexCocycle fg.map).fermion 0 1 2 3 =
        (simplexCocycle f.map).fermion 0 1 2 3 + (simplexCocycle g.map).fermion 0 1 2 3 := by
  rw [← faceSum_productFaces (fun y => y.fermion 0 1 2 3) rfl _ _ _ i]
  refine ⟨fun h => ?_, fun h => nonempty_mulStruct (by omega) (fun _ => h) (by omega)⟩
  obtain ⟨x, hx⟩ := (nonempty_mulStruct_iff f g fg i).1 h
  have hx' : (fun j : Fin 5 => pullback j.succAbove x) = productFaces (simplexCocycle f.map)
    (simplexCocycle g.map) (simplexCocycle fg.map) i := funext hx
  rw [← hx']
  exact faceSum_fermion fun j => (hx j).symm ▸ isPointed_productFaces (isPointed_simplexCocycle f)
    (isPointed_simplexCocycle g) (isPointed_simplexCocycle fg) i j

/-- The product of pointed 4-simplices multiplies the phases. -/
theorem nonempty_mulStruct_four_iff (f g fg : supercohomologySpace.X.PtSimplex 4 base)
    (i : Fin 4) : Nonempty (PtSimplex.MulStruct f g fg i) ↔
      (simplexCocycle fg.map).phase 0 1 2 3 4 =
        (simplexCocycle f.map).phase 0 1 2 3 4 * (simplexCocycle g.map).phase 0 1 2 3 4 := by
  refine Iff.trans ?_
    (faceSum_productFaces (fun y => Additive.ofMul (y.phase 0 1 2 3 4)) rfl _ _ _ i)
  refine ⟨fun h => ?_, fun h => nonempty_mulStruct (by omega) (by omega) (fun _ => h)⟩
  obtain ⟨x, hx⟩ := (nonempty_mulStruct_iff f g fg i).1 h
  have hx' : (fun j : Fin 6 => pullback j.succAbove x) = productFaces (simplexCocycle f.map)
    (simplexCocycle g.map) (simplexCocycle fg.map) i := funext hx
  rw [← hx']
  exact faceSum_phase fun j => (hx j).symm ▸ isPointed_productFaces (isPointed_simplexCocycle f)
    (isPointed_simplexCocycle g) (isPointed_simplexCocycle fg) i j

end StatementNotions
