/-
The words of a free algebra read backwards.
-/
import Canon.Lemmas.NgDGA.IntegerTame
import Mathlib.Algebra.Algebra.Opposite

/-!
# Words read backwards

Reading all words of a free algebra backwards exchanges the factors of products.  This carries
algebra maps to algebra maps and, up to signs, signed derivations to signed derivations, also when
the coefficients are changed at the same time.  So algebras that are stable tame isomorphic stay so
when the words of both differentials are read backwards.

* `Supplements.backwards θ`: the words are read backwards and the coefficients are changed by `θ`.
* `Supplements.isStableTameIsomorphic_backwards`: stable tame isomorphism is kept.
-/

noncomputable section

namespace Supplements

open KnotContact NgDGA

variable {R S : Type*} [CommRing R] [CommRing S] {X Y P : Type*}

/-- The words are read backwards, and the coefficients are changed by `θ`. -/
def backwards (θ : R →+* S) : FreeAlgebra R X →ₛₗ[θ] FreeAlgebra S X :=
  letI := Algebra.compHom (FreeAlgebra S X)ᵐᵒᵖ θ
  { toFun := fun p => (FreeAlgebra.lift R (fun x => MulOpposite.op (FreeAlgebra.ι S x)) p).unop
    map_add' := fun p q => by simp
    map_smul' := fun r p => by
      rw [map_smul]
      rfl }

section Backwards

variable {θ : R →+* S}

/-- A generator is its own word backwards. -/
@[simp]
theorem backwards_ι (x : X) : backwards θ (FreeAlgebra.ι R x) = FreeAlgebra.ι S x := by
  let _ := Algebra.compHom (FreeAlgebra S X)ᵐᵒᵖ θ
  simp [backwards]

/-- The empty word backwards. -/
@[simp]
theorem backwards_one : backwards θ (1 : FreeAlgebra R X) = 1 := by
  let _ := Algebra.compHom (FreeAlgebra S X)ᵐᵒᵖ θ
  simp [backwards]

/-- Products are taken in the other order. -/
@[simp]
theorem backwards_mul (p q : FreeAlgebra R X) :
    backwards θ (p * q) = backwards θ q * backwards θ p := by
  let _ := Algebra.compHom (FreeAlgebra S X)ᵐᵒᵖ θ
  simp [backwards]

/-- A scalar is changed by `θ`. -/
@[simp]
theorem backwards_algebraMap (r : R) :
    backwards θ (algebraMap R (FreeAlgebra R X) r) = algebraMap S _ (θ r) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, backwards_one, ← Algebra.algebraMap_eq_smul_one]

/-- A word backwards. -/
theorem backwards_word (w : List X) : backwards θ (w.map (FreeAlgebra.ι R)).prod =
    (w.reverse.map (FreeAlgebra.ι S)).prod := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih]

/-- Reading backwards keeps degrees. -/
theorem backwards_mem_homog {M : Type*} [AddCommMonoid M] {deg : X → M} {k : M}
    {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) : backwards θ p ∈ homog S deg k := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨w.reverse, by rw [List.map_reverse, List.sum_reverse, hw],
      backwards_word w⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha

/-- Reading backwards keeps the generators that occur. -/
theorem backwards_mem_adjoin {s : Set X} {p : FreeAlgebra R X}
    (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s)) :
    backwards θ p ∈ Algebra.adjoin S (FreeAlgebra.ι S '' s) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [backwards_ι]
    exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  | algebraMap r => rw [backwards_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [backwards_mul]; exact mul_mem hb ha

/-- Reading backwards commutes with renaming the generators. -/
theorem rename_backwards (f : X → Y) (p : FreeAlgebra R X) :
    rename S f (backwards θ p) = backwards θ (rename R f p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Reading backwards commutes with the parity automorphisms. -/
theorem parity_backwards (deg : X → ℕ) (p : FreeAlgebra R X) :
    parity S deg (backwards θ p) = backwards θ (parity R deg p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- An algebra map read backwards. -/
def backwardsHom (θ : R →+* S) (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) :
    FreeAlgebra S X →ₐ[S] FreeAlgebra S Y :=
  FreeAlgebra.lift S fun x => backwards θ (F (FreeAlgebra.ι R x))

/-- An algebra map read backwards, on an element read backwards. -/
theorem backwardsHom_apply (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) (p : FreeAlgebra R X) :
    backwardsHom θ F (backwards θ p) = backwards θ (F p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [backwardsHom]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- A signed derivation read backwards. -/
theorem signedDer_backwards (deg : X → ℕ) (d : X → FreeAlgebra R X) (p : FreeAlgebra R X) :
    signedDer deg (fun x => parity S deg (backwards θ (d x))) (backwards θ p) =
      parity S deg (backwards θ (signedDer deg d p)) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp
  | mul a b ha hb =>
    have h := DFunLike.congr_fun (parity_comp_parity (R := S) deg) (backwards θ a)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h
    simp [signedDer_mul, ha, hb, ← parity_backwards, h, add_comm]
  | add a b ha hb => simp [ha, hb]

end Backwards

/-- An elementary map read backwards is elementary. -/
theorem intElem_backwardsHom {θ : R →+* S} {deg : X → ℤ}
    {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IntElem deg E) :
    IntElem deg (backwardsHom θ E) := by
  obtain ⟨x, u, v, hv, hv', hx, hfix⟩ := h
  exact ⟨x, Units.map θ u, backwards θ v, backwards_mem_homog hv, backwards_mem_adjoin hv',
    by simp [backwardsHom, hx, map_smulₛₗ],
    fun y hy => by simp [backwardsHom, hfix y hy]⟩

/-- A product of elementary maps read backwards factor by factor. -/
theorem map_backwardsHom_prod {θ : R →+* S} (l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X))
    (p : FreeAlgebra R X) :
    (l.map (backwardsHom θ)).prod (backwards θ p) = backwards θ (l.prod p) := by
  induction l with
  | nil => simp
  | cons E l ih => simp [ih, backwardsHom_apply]

/-- Algebra maps that keep the degrees commute with the parity automorphisms. -/
private theorem parity_map {deg : X → ℤ} {deg' : Y → ℤ} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (hF : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg' (deg x)) (p : FreeAlgebra R X) :
    parity R (fun y => (deg' y).natAbs) (F p) = F (parity R (fun x => (deg x).natAbs) p) := by
  have h : (parity R fun y => (deg' y).natAbs).comp F =
      F.comp (parity R fun x => (deg x).natAbs) := by
    ext x
    simp [parity_of_mem_intHomog (hF x)]
  exact DFunLike.congr_fun h p

/-- A tame isomorphism read backwards. -/
theorem intTame_backwards {θ : R →+* S} {deg : X → ℤ} {deg' : Y → ℤ} {d : X → FreeAlgebra R X}
    {d' : Y → FreeAlgebra R Y} (h : IntTame deg (intDer deg d) deg' (intDer deg' d')) :
    IntTame deg (intDer deg fun x => parity S (fun x => (deg x).natAbs) (backwards θ (d x))) deg'
      (intDer deg' fun y => parity S (fun y => (deg' y).natAbs) (backwards θ (d' y))) := by
  obtain ⟨σ, hσ, l, hl, hd⟩ := h
  have hl' : ∀ E ∈ l.map (backwardsHom θ), IntElem deg' E := by
    simpa using fun E hE => intElem_backwardsHom (hl E hE)
  have hF (x) : ((l.map (backwardsHom θ)).prod.comp (rename S σ)) (FreeAlgebra.ι S x) ∈
      homog S deg' (deg x) := by
    simpa [hσ] using intProd_mem_homog hl' (σ x)
  refine ⟨σ, hσ, l.map (backwardsHom θ), hl', fun p => (intertwine_int hF (fun x => ?_) p).symm⟩
  rw [← parity_map hF]
  simp only [AlgHom.comp_apply, rename_ι]
  rw [rename_backwards, map_backwardsHom_prod, ← backwards_ι (θ := θ), map_backwardsHom_prod,
    intDer, signedDer_backwards, ← intDer, ← rename_ι, ← hd, intDer, signedDer_ι]

/-- Scaling finitely many generators gives a product of elementary maps. -/
theorem exists_intProd_scale [Finite X] (deg : X → ℤ) (u : X → Rˣ) :
    ∃ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X), (∀ E ∈ l, IntElem deg E) ∧
      ∀ x, l.prod (FreeAlgebra.ι R x) = (u x : R) • FreeAlgebra.ι R x := by
  classical
  have := Fintype.ofFinite X
  suffices h : ∀ s : Finset X, ∃ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
      (∀ E ∈ l, IntElem deg E) ∧ ∀ x, l.prod (FreeAlgebra.ι R x) =
        ((if x ∈ s then u x else 1 : Rˣ) : R) • FreeAlgebra.ι R x by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨l, hl, hl'⟩ := ih
    let E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
      FreeAlgebra.lift R fun x => ((if x = a then u a else 1 : Rˣ) : R) • FreeAlgebra.ι R x
    have hE : IntElem deg E := ⟨a, u a, 0, zero_mem _, zero_mem _, by simp [E],
      fun y hy => by simp [E, hy]⟩
    refine ⟨E :: l, by simpa using ⟨hE, hl⟩, fun x => ?_⟩
    rw [List.prod_cons, AlgHom.mul_apply, hl', map_smul]
    by_cases hx : x = a
    · subst hx
      simp [E, ha]
    · simp [E, hx]

/-- Differentials that agree after renaming and scaling the generators. -/
theorem intTame_of_scale [Finite Y] {deg : X → ℤ} {deg' : Y → ℤ} {d : X → FreeAlgebra R X}
    {d' : Y → FreeAlgebra R Y} (σ : X ≃ Y) (hσ : ∀ x, deg' (σ x) = deg x) (u : Y → Rˣ)
    (h : ∀ x, FreeAlgebra.lift R (fun x => (u (σ x) : R) • FreeAlgebra.ι R (σ x)) (d x) =
      (u (σ x) : R) • d' (σ x)) : IntTame deg (intDer deg d) deg' (intDer deg' d') := by
  obtain ⟨l, hl, hu⟩ := exists_intProd_scale deg' u
  have hl' : l.prod.comp (rename R σ) =
      FreeAlgebra.lift R fun x => (u (σ x) : R) • FreeAlgebra.ι R (σ x) := by
    ext x
    simp [hu]
  refine ⟨σ, hσ, l, hl, fun p => ?_⟩
  refine (intertwine_int (F := l.prod.comp (rename R σ)) (fun x => ?_) (fun x => ?_) p).symm
  · simpa [hσ] using intProd_mem_homog hl (σ x)
  · rw [hl', h, FreeAlgebra.lift_ι_apply, map_smul, intDer, signedDer_ι]

/-- Differentials that agree after renaming and scaling the generators give stable tame isomorphic
algebras. -/
theorem isStableTameIsomorphic_of_scale [Finite Y] {deg : X → ℕ} {deg' : Y → ℕ}
    {d : X → FreeAlgebra R X} {d' : Y → FreeAlgebra R Y} (σ : X ≃ Y)
    (hσ : ∀ x, deg' (σ x) = deg x) (u : Y → Rˣ)
    (h : ∀ x, FreeAlgebra.lift R (fun x => (u (σ x) : R) • FreeAlgebra.ι R (σ x)) (d x) =
      (u (σ x) : R) • d' (σ x)) : IsStableTameIsomorphic deg d deg' d' :=
  isStableTameIsomorphic_iff.2 ⟨0, 0, Fin.elim0, Fin.elim0,
    (intTame_of_scale σ (fun x => by rw [hσ]) u h).stab Fin.elim0⟩

/-- In degrees at most two a stabilisation of the differential read backwards is, up to signs of the
generators, the stabilisation read backwards. -/
private theorem intTame_stabGen_backwards [Finite X] {m : ℕ} {θ : R →+* S} {deg : X → ℕ}
    {d : X → FreeAlgebra R X} (h2 : ∀ x, deg x ≤ 2) (hd : ∀ x, d x ∈ homog R deg (deg x - 1))
    (hd0 : ∀ x, deg x = 0 → d x = 0) (k : Fin m → ℤ) :
    IntTame (intStabDeg (fun x => (deg x : ℤ)) k)
      (intDer (intStabDeg (fun x => (deg x : ℤ)) k) (stabGen fun x => backwards θ (d x)))
      (intStabDeg (fun x => (deg x : ℤ)) k)
      (intDer (intStabDeg (fun x => (deg x : ℤ)) k) fun z =>
        parity S (fun z => (intStabDeg (fun x => (deg x : ℤ)) k z).natAbs)
          (backwards θ (stabGen d z))) := by
  have hI (p : FreeAlgebra R X) : backwards θ (stabIncl R X (Fin m) p) =
      stabIncl S X (Fin m) (backwards θ p) := by
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 x => simp [stabIncl]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  let u : X ⊕ (Fin m ⊕ Fin m) → Sˣ := Sum.elim (fun x => if deg x = 2 then -1 else 1)
    (Sum.elim 1 fun i => (-1) ^ (k i).natAbs)
  have hu {j : ℕ} (hj : j ≤ 1) {p : FreeAlgebra S X} (hp : p ∈ homog S deg j) :
      FreeAlgebra.lift S (fun y => (u y : S) • FreeAlgebra.ι S y) (stabIncl S X (Fin m) p) =
        stabIncl S X (Fin m) p := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨w, rfl, rfl⟩ := hp
      simp only [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun x hx => ?_)
      have h1 : deg x ≤ 1 := (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hj
      have h3 : deg x ≠ 2 := by omega
      simp [stabIncl, u, h3]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [ha]
  refine intTame_of_scale (Equiv.refl _) (fun _ => rfl) u fun z => ?_
  simp only [Equiv.refl_apply]
  rcases z with x | i | i
  · have hx := backwards_mem_homog (θ := θ) (hd x)
    have hp := parity_of_mem_intHomog (stabIncl_mem_intHomog k
      ((homog_intCast (R := S) deg (deg x - 1)).ge hx))
    rw [stabGen, stabGen, hI, hp, hu (by have := h2 x; omega) hx]
    obtain h | h | h : deg x = 0 ∨ deg x = 1 ∨ deg x = 2 := by have := h2 x; omega
    · simp [hd0 x h]
    · simp [u, h]
    · simp [u, h]
  · simp [stabGen, u, intStabDeg]
  · simp [stabGen]

/-- **Stable tame isomorphic algebras stay so when their words are read backwards.**  The
generators have degrees at most two, where this needs no signs. -/
theorem isStableTameIsomorphic_backwards [Finite X] [Finite Y] (θ : R →+* S) {deg : X → ℕ}
    {d : X → FreeAlgebra R X} {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}
    (h : IsStableTameIsomorphic deg d deg' d') (h2 : ∀ x, deg x ≤ 2)
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0)
    (h2' : ∀ y, deg' y ≤ 2) (hd' : ∀ y, d' y ∈ homog R deg' (deg' y - 1))
    (hd0' : ∀ y, deg' y = 0 → d' y = 0) :
    IsStableTameIsomorphic deg (fun x => backwards θ (d x)) deg' fun y => backwards θ (d' y) := by
  obtain ⟨m, m', k, k', h⟩ := isStableTameIsomorphic_iff.1 h
  exact isStableTameIsomorphic_iff.2 ⟨m, m', k, k', ((intTame_stabGen_backwards h2 hd hd0 k).trans
    (intTame_backwards h)).trans (intTame_stabGen_backwards h2' hd' hd0' k').symm⟩

end Supplements
