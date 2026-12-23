import Canon.Lemmas.NgDGA.StableTame

/-!
# Tame isomorphisms of algebras with integral degrees

A stabilisation may add pairs in any integral degree, so the algebras that a stable tame
isomorphism compares are graded by the integers. For such algebras tame isomorphism is an
equivalence relation that survives adding the same pairs on both sides, and adding pairs to pairs
gives pairs; so stable tame isomorphism is symmetric and transitive. The pairs of any degree
contract, so stable tame isomorphic algebras whose differentials lower the degree have homology
algebras isomorphic by a map that keeps the degrees.

* `NgDGA.IntTame deg D deg' D'`: some bijection of generators that keeps the degrees, followed by
  elementary maps, is a chain map.
* `NgDGA.intTame_iff`: this is `KnotContact.IsTameIsomorphism` by some map.
-/

noncomputable section

namespace NgDGA

open KnotContact

variable {R : Type*} [CommRing R] {X Y W P Q : Type*}
  {deg : X → ℤ} {deg' : Y → ℤ} {deg'' : W → ℤ}
  {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y}
  {D'' : FreeAlgebra R W →ₗ[R] FreeAlgebra R W}

/-- An elementary map for integral degrees. -/
def IntElem (deg : X → ℤ) (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) : Prop :=
  ∃ (x : X) (u : Rˣ) (v : FreeAlgebra R X), v ∈ homog R deg (deg x) ∧
    v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {x}ᶜ) ∧
    F (FreeAlgebra.ι R x) = (u : R) • FreeAlgebra.ι R x + v ∧
    ∀ y, y ≠ x → F (FreeAlgebra.ι R y) = FreeAlgebra.ι R y

/-- Elementary maps keep the degrees. -/
theorem IntElem.mem_homog {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IntElem deg F)
    (y : X) : F (FreeAlgebra.ι R y) ∈ homog R deg (deg y) := by
  classical
  obtain ⟨x, u, v, hv, -, hx, hfix⟩ := h
  by_cases hy : y = x
  · subst hy
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (ι_mem_homog deg y)) hv
  · rw [hfix y hy]
    exact ι_mem_homog deg y

/-- An elementary map has an elementary inverse. -/
theorem IntElem.exists_inverse {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IntElem deg F) :
    ∃ G, IntElem deg G ∧ F * G = 1 ∧ G * F = 1 := by
  classical
  obtain ⟨x, u, v, hv, hv', hx, hfix⟩ := h
  let G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
    FreeAlgebra.lift R fun y => if y = x then
      ((u⁻¹ : Rˣ) : R) • FreeAlgebra.ι R x + -(((u⁻¹ : Rˣ) : R) • v) else FreeAlgebra.ι R y
  have hG : ∀ y, y ≠ x → G (FreeAlgebra.ι R y) = FreeAlgebra.ι R y := fun y hy => by simp [G, hy]
  refine ⟨G, ⟨x, u⁻¹, -(((u⁻¹ : Rˣ) : R) • v), neg_mem (Submodule.smul_mem _ _ hv),
    neg_mem (Subalgebra.smul_mem _ hv' _), by simp [G], hG⟩, ?_, ?_⟩
  · ext y
    by_cases hy : y = x
    · subst hy
      simp [G, hx, apply_eq_self_of_mem_adjoin hfix hv', smul_add, smul_smul]
    · simp [hG y hy, hfix y hy]
  · ext y
    by_cases hy : y = x
    · subst hy
      simp [hx, apply_eq_self_of_mem_adjoin hG hv']
      simp [G, smul_add, smul_smul]
    · simp [hG y hy, hfix y hy]

/-- A product of elementary maps keeps the degrees. -/
theorem intProd_mem_homog {l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X)}
    (hl : ∀ E ∈ l, IntElem deg E) (y : X) :
    l.prod (FreeAlgebra.ι R y) ∈ homog R deg (deg y) := by
  induction l with
  | nil => simpa using ι_mem_homog deg y
  | cons E l ih =>
    rw [List.prod_cons, AlgHom.mul_apply]
    exact map_mem_homog (hl E List.mem_cons_self).mem_homog
      (ih fun E' hE' => hl E' (List.mem_cons_of_mem _ hE'))

/-- A product of elementary maps has such an inverse. -/
theorem exists_intProd_inverse {l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X)}
    (hl : ∀ E ∈ l, IntElem deg E) :
    ∃ l' : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
      (∀ E ∈ l', IntElem deg E) ∧ l.prod * l'.prod = 1 ∧ l'.prod * l.prod = 1 := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons E l ih =>
    obtain ⟨l', hl', h₁, h₂⟩ := ih fun E' hE' => hl E' (List.mem_cons_of_mem _ hE')
    obtain ⟨G, hG, e₁, e₂⟩ := (hl E List.mem_cons_self).exists_inverse
    refine ⟨l' ++ [G], fun E' hE' => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hE' with h | h
      · exact hl' E' h
      · simpa [List.mem_singleton.1 h] using hG
    · rw [List.prod_cons, List.prod_append, List.prod_singleton, mul_assoc, ← mul_assoc l.prod, h₁,
        one_mul, e₁]
    · rw [List.prod_cons, List.prod_append, List.prod_singleton, mul_assoc, ← mul_assoc G, e₂,
        one_mul, h₂]

/-- Renaming the generators of an elementary map. -/
theorem IntElem.conj {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IntElem deg E) (e : X ≃ Y)
    (he : ∀ x, deg' (e x) = deg x) :
    IntElem deg' (((rename R e).comp E).comp (rename R e.symm)) := by
  obtain ⟨x, u, v, hv, hv', hx, hfix⟩ := h
  refine ⟨e x, u, rename R e v, ?_, rename_mem_adjoin (fun y hy => by simpa using hy) hv', ?_,
    fun y hy => ?_⟩
  · rw [he]
    exact map_mem_homog (fun y => by simpa [he] using ι_mem_homog (R := R) deg' (e y)) hv
  · simp [hx]
  · have : e.symm y ≠ x := fun h => hy (by simp [← h])
    simp [hfix _ this]

/-- Renaming a product of elementary maps factor by factor. -/
theorem rename_intProd (e : X ≃ Y) (l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X))
    (p : FreeAlgebra R Y) :
    (l.map fun E => ((rename R e).comp E).comp (rename R e.symm)).prod p =
      rename R e (l.prod (rename R e.symm p)) := by
  induction l with
  | nil => simp
  | cons E l ih =>
    simp only [List.map_cons, List.prod_cons, AlgHom.mul_apply, ih, AlgHom.comp_apply,
      rename_symm_rename]

/-- A bijection of generators that keeps the degrees, followed by elementary maps, is a chain map
from the differential `D` to `D'`. -/
def IntTame (deg : X → ℤ) (D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) (deg' : Y → ℤ)
    (D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) : Prop :=
  ∃ σ : X ≃ Y, (∀ x, deg' (σ x) = deg x) ∧
    ∃ l : List (FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y), (∀ E ∈ l, IntElem deg' E) ∧
      ∀ p, l.prod (rename R σ (D p)) = D' (l.prod (rename R σ p))

/-- A renaming that is a chain map. -/
theorem IntTame.of_equiv (σ : X ≃ Y) (hσ : ∀ x, deg' (σ x) = deg x)
    (h : ∀ p, rename R σ (D p) = D' (rename R σ p)) : IntTame deg D deg' D' :=
  ⟨σ, hσ, [], by simp, fun p => by simpa using h p⟩

/-- Tame isomorphism is reflexive. -/
theorem IntTame.refl (deg : X → ℤ) (D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) :
    IntTame deg D deg D :=
  IntTame.of_equiv (Equiv.refl X) (fun _ => rfl) fun p => by simp

/-- Tame isomorphism is symmetric. -/
theorem IntTame.symm (h : IntTame deg D deg' D') : IntTame deg' D' deg D := by
  obtain ⟨σ, hσ, l, hl, hd⟩ := h
  obtain ⟨l', hl', h₁, h₂⟩ := exists_intProd_inverse hl
  have hσ' : ∀ y, deg (σ.symm y) = deg' y := fun y => by rw [← hσ, σ.apply_symm_apply]
  refine ⟨σ.symm, hσ', l'.map fun E => ((rename R σ.symm).comp E).comp (rename R σ.symm.symm),
    fun E hE => ?_, fun q => ?_⟩
  · obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 hE
    exact (hl' E₀ hE₀).conj σ.symm hσ'
  · have e₁ : ∀ q, l.prod (l'.prod q) = q := fun q => by
      rw [← AlgHom.mul_apply, h₁, AlgHom.one_apply]
    have e₂ : ∀ q, l'.prod (l.prod q) = q := fun q => by
      rw [← AlgHom.mul_apply, h₂, AlgHom.one_apply]
    rw [rename_intProd, rename_intProd]
    simp only [Equiv.symm_symm]
    have key : ∀ q, rename R σ.symm (l'.prod (D' q)) = D (rename R σ.symm (l'.prod q)) := fun q => by
      have hp := hd (rename R σ.symm (l'.prod q))
      have e₃ : rename R σ (rename R σ.symm (l'.prod q)) = l'.prod q := by
        simp
      rw [e₃, e₁] at hp
      rw [← hp, e₂, rename_symm_rename]
    have e₄ : ∀ p, rename R σ (rename R σ.symm p) = p := fun p => by
      simp
    rw [e₄, e₄, key]

/-- Tame isomorphism is transitive. -/
theorem IntTame.trans (h : IntTame deg D deg' D') (h' : IntTame deg' D' deg'' D'') :
    IntTame deg D deg'' D'' := by
  obtain ⟨σ, hσ, l, hl, hd⟩ := h
  obtain ⟨τ, hτ, l', hl', hd'⟩ := h'
  refine ⟨σ.trans τ, fun x => by simp [hτ, hσ],
    l' ++ l.map fun E => ((rename R τ).comp E).comp (rename R τ.symm), fun E hE => ?_, fun p => ?_⟩
  · rcases List.mem_append.1 hE with h | h
    · exact hl' E h
    · obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 h
      exact (hl E₀ hE₀).conj τ hτ
  · have e : ∀ q, rename R τ.symm (rename R (σ.trans τ) q) = rename R σ q := fun q => by
      rw [rename_rename]
      congr 2
      ext x
      simp
    simp only [List.prod_append, AlgHom.mul_apply, rename_intProd, e]
    rw [hd, hd']

/-- Elementary maps that together form a chain map are elementary automorphisms that are chain
maps, one after the other. -/
theorem isElementaryComposite_intProd (l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X))
    (hl : ∀ E ∈ l, IntElem deg E) {D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    (h : ∀ p, l.prod (D p) = D' (l.prod p)) : IsElementaryComposite deg D D' l.prod := by
  induction l generalizing D' with
  | nil =>
    obtain rfl : D = D' := LinearMap.ext fun p => by simpa using h p
    exact .refl
  | cons E l ih =>
    obtain ⟨G, -, hEG, hGE⟩ := (hl E List.mem_cons_self).exists_inverse
    rw [List.prod_cons]
    refine Relation.ReflTransGen.tail (b := (G.toLinearMap ∘ₗ D' ∘ₗ E.toLinearMap, l.prod))
      (ih (fun E' hE' => hl E' (List.mem_cons_of_mem _ hE')) fun p => ?_)
      ⟨E, isElementaryAutomorphism_of_apply (hl E List.mem_cons_self) fun p => ?_, rfl⟩
    · change l.prod (D p) = G (D' (E (l.prod p)))
      have h' := h p
      rw [List.prod_cons, AlgHom.mul_apply, AlgHom.mul_apply] at h'
      rw [← h', ← AlgHom.mul_apply G E, hGE, AlgHom.one_apply]
    · change E (G (D' (E p))) = D' (E p)
      rw [← AlgHom.mul_apply, hEG, AlgHom.one_apply]

/-- Elementary automorphisms that are chain maps compose to a chain map that is a product of
elementary maps. -/
theorem exists_intProd_of_isElementaryComposite {D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IsElementaryComposite deg D D' G) :
    ∃ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
      (∀ E ∈ l, IntElem deg E) ∧ G = l.prod ∧ ∀ p, G (D p) = D' (G p) := by
  have key : ∀ s, Relation.ReflTransGen
      (fun s t : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) =>
        ∃ E, IsElementaryAutomorphism deg s.1 t.1 E ∧ t.2 = E * s.2) (D, 1) s →
      ∃ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
        (∀ E ∈ l, IntElem deg E) ∧ s.2 = l.prod ∧ ∀ p, s.2 (D p) = s.1 (s.2 p) := by
    intro s hs
    induction hs with
    | refl => exact ⟨[], by simp, by simp, by simp⟩
    | tail _ hstep ih =>
      obtain ⟨F, hF, he⟩ := hstep
      obtain ⟨l, hl, hp, hd⟩ := ih
      refine ⟨F :: l, fun E hE => ?_, by rw [he, hp, List.prod_cons], fun p => ?_⟩
      · rcases List.mem_cons.1 hE with rfl | h
        · exact hF.1
        · exact hl E h
      · rw [he, AlgHom.mul_apply, AlgHom.mul_apply, hd, hF.2]
  exact key _ h

/-- The two ways to say tame isomorphism agree. -/
theorem intTame_iff : IntTame deg D deg' D' ↔ ∃ F, IsTameIsomorphism deg deg' D D' F := by
  constructor
  · rintro ⟨σ, hσ, l, hl, hd⟩
    refine ⟨l.prod.comp (rename R σ), σ,
      (rename R σ).toLinearMap ∘ₗ D ∘ₗ (rename R σ.symm).toLinearMap, l.prod, hσ, fun p => ?_,
      isElementaryComposite_intProd l hl fun p => ?_, rfl⟩
    · change rename R σ (D p) = rename R σ (D (rename R σ.symm (rename R σ p)))
      rw [rename_symm_rename]
    · change l.prod (rename R σ (D (rename R σ.symm p))) = D' (l.prod p)
      rw [hd]
      congr 2
      simp
  · rintro ⟨F, σ, D₀, G, hσ, h₀, hG, -⟩
    obtain ⟨l, hl, rfl, hd⟩ := exists_intProd_of_isElementaryComposite hG
    refine ⟨σ, hσ, l, hl, fun p => ?_⟩
    have h := h₀ p
    change rename R σ (D p) = D₀ (rename R σ p) at h
    rw [h, hd]

/-- The degrees after adding pairs in integral degrees. -/
def intStabDeg (deg : X → ℤ) (k : P → ℤ) : X ⊕ (P ⊕ P) → ℤ :=
  Sum.elim deg (Sum.elim (fun p => k p + 1) k)

/-- The signed derivation for integral degrees. -/
def intDer (deg : X → ℤ) (d : X → FreeAlgebra R X) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  signedDer (fun x => (deg x).natAbs) d

/-- The parity of a homogeneous element of integral degree `k`. -/
theorem parity_of_mem_intHomog {k : ℤ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
    parity R (fun x => (deg x).natAbs) p = (-1 : R) ^ k.natAbs • p := by
  have hadd : ∀ a b : ℤ, (-1 : R) ^ (a + b).natAbs = (-1) ^ a.natAbs * (-1) ^ b.natAbs := by
    intro a b
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
    congr 1
    omega
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih, parity_ι,
        smul_mul_smul_comm, hadd]
  | zero => simp
  | add a b _ _ iha ihb => simp [iha, ihb]
  | smul r a _ ih => rw [map_smul, ih, smul_comm]

/-- A map keeping integral degrees commutes with the differentials once it does so on the
generators. -/
theorem intertwine_int {d : X → FreeAlgebra R X} {d' : Y → FreeAlgebra R Y}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (hF : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
    (h : ∀ x, intDer deg' d' (F (FreeAlgebra.ι R x)) = F (d x)) (p : FreeAlgebra R X) :
    intDer deg' d' (F p) = F (intDer deg d p) := by
  unfold intDer at h ⊢
  have hpar : (parity R fun y => (deg' y).natAbs).comp F =
      F.comp (parity R fun x => (deg x).natAbs) := by
    ext x
    simp [parity_of_mem_intHomog (hF x)]
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simpa using h x
  | mul a b ha hb =>
    have hpar' := DFunLike.congr_fun hpar a
    simp only [AlgHom.comp_apply] at hpar'
    simp [map_mul, signedDer_mul, ha, hb, hpar', map_add]
  | add a b ha hb => simp [ha, hb]

/-- The inclusion keeps integral degrees. -/
theorem stabIncl_mem_intHomog (k : P → ℤ) {m : ℤ} {p : FreeAlgebra R X}
    (hp : p ∈ homog R deg m) : stabIncl R X P p ∈ homog R (intStabDeg deg k) m :=
  map_mem_homog (fun x => by
    simpa [stabIncl, intStabDeg] using
      ι_mem_homog (R := R) (intStabDeg deg k) (Sum.inl x : X ⊕ (P ⊕ P))) hp

/-- An elementary map extends to the new generators. -/
theorem IntElem.exists_extension {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IntElem deg E)
    (k : P → ℤ) :
    ∃ E', IntElem (intStabDeg deg k) E' ∧
      (∀ p, E' (stabIncl R X P p) = stabIncl R X P (E p)) ∧
      ∀ i, E' (FreeAlgebra.ι R (Sum.inr i)) = FreeAlgebra.ι R (Sum.inr i) := by
  obtain ⟨x, u, v, hv, hv', hx, hfix⟩ := h
  let E' : FreeAlgebra R (X ⊕ (P ⊕ P)) →ₐ[R] FreeAlgebra R (X ⊕ (P ⊕ P)) :=
    FreeAlgebra.lift R (Sum.elim (fun y => stabIncl R X P (E (FreeAlgebra.ι R y)))
      fun i => FreeAlgebra.ι R (Sum.inr i))
  have hI : ∀ p, E' (stabIncl R X P p) = stabIncl R X P (E p) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [E', stabIncl]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine ⟨E', ⟨Sum.inl x, u, stabIncl R X P v, stabIncl_mem_intHomog k hv, ?_, ?_, ?_⟩, hI,
    fun i => by simp [E']⟩
  · have : Algebra.adjoin R (FreeAlgebra.ι R '' {x}ᶜ) ≤
        (Algebra.adjoin R (FreeAlgebra.ι R '' {(Sum.inl x : X ⊕ (P ⊕ P))}ᶜ)).comap
          (stabIncl R X P) :=
      Algebra.adjoin_le (by
        rintro _ ⟨z, hz, rfl⟩
        exact Algebra.subset_adjoin ⟨Sum.inl z, by simpa using hz, by simp [stabIncl]⟩)
    exact this hv'
  · simp [E', hx, stabIncl]
  · rintro (y | i) hne
    · have : y ≠ x := fun h => hne (h ▸ rfl)
      simp [E', hfix y this, stabIncl]
    · simp [E']

/-- A product of elementary maps extends to the new generators. -/
theorem exists_intProd_extension {l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X)}
    (hl : ∀ E ∈ l, IntElem deg E) (k : P → ℤ) :
    ∃ l' : List (FreeAlgebra R (X ⊕ (P ⊕ P)) →ₐ[R] FreeAlgebra R (X ⊕ (P ⊕ P))),
      (∀ E ∈ l', IntElem (intStabDeg deg k) E) ∧
      (∀ p, l'.prod (stabIncl R X P p) = stabIncl R X P (l.prod p)) ∧
      ∀ i, l'.prod (FreeAlgebra.ι R (Sum.inr i)) = FreeAlgebra.ι R (Sum.inr i) := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons E l ih =>
    obtain ⟨l', hl', hI, hi⟩ := ih fun E' hE' => hl E' (List.mem_cons_of_mem _ hE')
    obtain ⟨E', hE', hI', hi'⟩ := (hl E List.mem_cons_self).exists_extension k
    exact ⟨E' :: l', by simpa using ⟨hE', hl'⟩, fun p => by simp [hI, hI'],
      fun i => by simp [hi, hi']⟩

variable {d : X → FreeAlgebra R X} {d' : Y → FreeAlgebra R Y}

/-- Adding the same pairs on both sides of a tame isomorphism. -/
theorem IntTame.stab (h : IntTame deg (intDer deg d) deg' (intDer deg' d')) (k : Q → ℤ) :
    IntTame (intStabDeg deg k) (intDer (intStabDeg deg k) (stabGen d)) (intStabDeg deg' k)
      (intDer (intStabDeg deg' k) (stabGen d')) := by
  obtain ⟨σ, hσ, l, hl, hd⟩ := h
  obtain ⟨l', hl', hI, hi⟩ := exists_intProd_extension hl k
  let τ : X ⊕ (Q ⊕ Q) ≃ Y ⊕ (Q ⊕ Q) := Equiv.sumCongr σ (Equiv.refl _)
  have hren : ∀ p : FreeAlgebra R X,
      rename R τ (stabIncl R X Q p) = stabIncl R Y Q (rename R σ p) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [stabIncl, τ]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  refine ⟨τ, by rintro (x | i) <;> simp [τ, intStabDeg, hσ], l', hl', fun p => ?_⟩
  refine (intertwine_int (F := l'.prod.comp (rename R τ)) (fun z => ?_) (fun z => ?_) p).symm
  · have : rename R τ (FreeAlgebra.ι R z) ∈
        homog R (intStabDeg deg' k) (intStabDeg deg k z) := by
      have e : intStabDeg deg' k (τ z) = intStabDeg deg k z := by
        rcases z with x | i <;> simp [τ, intStabDeg, hσ]
      rw [rename_ι, ← e]
      exact ι_mem_homog _ _
    exact map_mem_homog (intProd_mem_homog hl') this
  · rcases z with x | i | i
    · have hx : rename R τ (FreeAlgebra.ι R (Sum.inl x)) =
          stabIncl R Y Q (rename R σ (FreeAlgebra.ι R x)) := by simp [τ, stabIncl]
      simp only [AlgHom.comp_apply, hx, hI]
      change _ = l'.prod (rename R τ (stabIncl R X Q (d x)))
      rw [hren, hI]
      refine (intertwine_int (deg := deg') (d := d') (F := stabIncl R Y Q)
        (fun y => stabIncl_mem_intHomog k (ι_mem_homog deg' y))
        (fun y => by simp [intDer, stabIncl, stabGen]) _).trans (congrArg _ ?_)
      rw [← hd]
      simp [intDer]
    · simp [τ, hi, intDer, stabGen]
    · simp [τ, hi, intDer, stabGen]

/-- Pairs of pairs are pairs. -/
theorem intTame_stab_stab (k : P → ℤ) (l : Q → ℤ) :
    IntTame (intStabDeg (intStabDeg deg k) l)
      (intDer (intStabDeg (intStabDeg deg k) l) (stabGen (stabGen d)))
      (intStabDeg deg (Sum.elim k l)) (intDer (intStabDeg deg (Sum.elim k l)) (stabGen d)) := by
  let e : (X ⊕ (P ⊕ P)) ⊕ (Q ⊕ Q) ≃ X ⊕ ((P ⊕ Q) ⊕ (P ⊕ Q)) :=
    (Equiv.sumAssoc X (P ⊕ P) (Q ⊕ Q)).trans
      (Equiv.sumCongr (Equiv.refl X) (Equiv.sumSumSumComm P P Q Q))
  have he : ∀ z, intStabDeg deg (Sum.elim k l) (e z) = intStabDeg (intStabDeg deg k) l z := by
    rintro ((x | i | i) | i | i) <;> rfl
  have hr : ∀ p, rename R e (stabIncl R (X ⊕ (P ⊕ P)) Q (stabIncl R X P p)) =
      stabIncl R X (P ⊕ Q) p := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [stabIncl, e]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine IntTame.of_equiv e he fun p => (intertwine_int (fun z => ?_) (fun z => ?_) p).symm
  · rw [rename_ι, ← he]
    exact ι_mem_homog _ _
  · rcases z with (x | i | i) | i | i
    · simpa [intDer, stabGen, e] using (hr (d x)).symm
    all_goals simp [intDer, stabGen, stabIncl, e]

/-- Renumbering pairs. -/
theorem intTame_stab_congr (f : P ≃ Q) (k : P → ℤ) :
    IntTame (intStabDeg deg k) (intDer (intStabDeg deg k) (stabGen d))
      (intStabDeg deg (k ∘ f.symm)) (intDer (intStabDeg deg (k ∘ f.symm)) (stabGen d)) := by
  let e : X ⊕ (P ⊕ P) ≃ X ⊕ (Q ⊕ Q) := Equiv.sumCongr (Equiv.refl X) (Equiv.sumCongr f f)
  have he : ∀ z, intStabDeg deg (k ∘ f.symm) (e z) = intStabDeg deg k z := by
    rintro (x | i | i) <;> simp [intStabDeg, e]
  have hr : ∀ p, rename R e (stabIncl R X P p) = stabIncl R X Q p := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [stabIncl, e]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine IntTame.of_equiv e he fun p => (intertwine_int (fun z => ?_) (fun z => ?_) p).symm
  · rw [rename_ι, ← he]
    exact ι_mem_homog _ _
  · rcases z with x | i | i
    · simpa [intDer, stabGen, e] using (hr (d x)).symm
    all_goals simp [intDer, stabGen, e]

section Stable

variable {degX : X → ℕ} {degY : Y → ℕ} {degW : W → ℕ}
  {dX : X → FreeAlgebra R X} {dY : Y → FreeAlgebra R Y} {dW : W → FreeAlgebra R W}

/-- A stabilisation is the derivation of the stabilised values. -/
theorem stabilisation_eq_intDer {m : ℕ} (k : Fin m → ℤ) :
    stabilisation degX dX k =
      intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX) := by
  unfold stabilisation intDer
  congr 1
  funext z
  rcases z with x | i | i <;> rfl

/-- Stable tame isomorphism in terms of tame isomorphism of integral degrees. -/
theorem isStableTameIsomorphic_iff :
    IsStableTameIsomorphic degX dX degY dY ↔
      ∃ (m m' : ℕ) (k : Fin m → ℤ) (k' : Fin m' → ℤ),
        IntTame (intStabDeg (fun x => (degX x : ℤ)) k)
          (intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX))
          (intStabDeg (fun y => (degY y : ℤ)) k')
          (intDer (intStabDeg (fun y => (degY y : ℤ)) k') (stabGen dY)) := by
  refine exists_congr fun m => exists_congr fun m' => exists_congr fun k => exists_congr fun k' => ?_
  rw [← stabilisation_eq_intDer, ← stabilisation_eq_intDer]
  exact intTame_iff.symm

/-- Stable tame isomorphism is symmetric. -/
theorem isStableTameIsomorphic_symm (h : IsStableTameIsomorphic degX dX degY dY) :
    IsStableTameIsomorphic degY dY degX dX := by
  obtain ⟨m, m', k, k', h⟩ := isStableTameIsomorphic_iff.1 h
  exact isStableTameIsomorphic_iff.2 ⟨m', m, k', k, h.symm⟩

/-- Stable tame isomorphism is transitive. -/
theorem isStableTameIsomorphic_trans (h : IsStableTameIsomorphic degX dX degY dY)
    (h' : IsStableTameIsomorphic degY dY degW dW) :
    IsStableTameIsomorphic degX dX degW dW := by
  obtain ⟨m, m', k, k', h⟩ := isStableTameIsomorphic_iff.1 h
  obtain ⟨a, a', j, j', h'⟩ := isStableTameIsomorphic_iff.1 h'
  refine isStableTameIsomorphic_iff.2 ⟨m + a, a' + m',
    Sum.elim k j ∘ finSumFinEquiv.symm, Sum.elim j' k' ∘ finSumFinEquiv.symm, ?_⟩
  have swap := intTame_stab_congr (deg := fun y => (degY y : ℤ)) (d := dY)
    (Equiv.sumComm (Fin m') (Fin a)) (Sum.elim k' j)
  rw [show Sum.elim k' j ∘ (Equiv.sumComm (Fin m') (Fin a)).symm = Sum.elim j k' by
    ext (i | i) <;> rfl] at swap
  exact (intTame_stab_congr _ _).symm.trans ((intTame_stab_stab k j).symm.trans ((h.stab j).trans
    ((intTame_stab_stab k' j).trans (swap.trans ((intTame_stab_stab j k').symm.trans
      ((h'.stab k').trans ((intTame_stab_stab j' k').trans (intTame_stab_congr _ _))))))))

/-- Pairs of any degree contract: a cycle of a stabilisation is homologous to the inclusion of its
projection. -/
theorem stabIncl_stabProj_sub_mem_range (hd : ∀ x, dX x ∈ homog R degX (degX x - 1))
    (hd0 : ∀ x, degX x = 0 → dX x = 0) (k : P → ℤ) {c : FreeAlgebra R (X ⊕ (P ⊕ P))}
    (hc : intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX) c = 0) :
    stabIncl R X P (stabProj R X P c) - c ∈
      LinearMap.range (intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX)) := by
  have hpar : parity R (fun z => (intStabDeg (fun x => (degX x : ℤ)) k z).natAbs) =
      parity R (stabDeg degX fun p => (k p).natAbs % 2) := by
    ext z
    simp only [Function.comp_apply, parity_ι]
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := stabDeg _ _ z)]
    congr 2
    rcases z with x | i | i
    · simp [intStabDeg, stabDeg]
    · simp [intStabDeg, stabDeg]
      omega
    · simp [intStabDeg, stabDeg]
  have e : intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX) =
      signedDer (stabDeg degX fun p => (k p).natAbs % 2) (stabGen dX) := by
    unfold intDer signedDer
    rw [hpar]
  rw [e] at hc ⊢
  refine ⟨-stabHom R degX (fun p => (k p).natAbs % 2) c, ?_⟩
  have h := stabHom_spec (P := P) (k := fun p => (k p).natAbs % 2) hd hd0 c
  rw [hc, map_zero, add_zero] at h
  rw [map_neg, h, neg_sub]

/-- The projection keeps integral degrees. -/
theorem stabProj_mem_intHomog (k : P → ℤ) (z : X ⊕ (P ⊕ P)) :
    stabProj R X P (FreeAlgebra.ι R z) ∈ homog R deg (intStabDeg deg k z) := by
  rcases z with x | i | i
  · simpa [stabProj, intStabDeg] using ι_mem_homog (R := R) deg x
  · simp [stabProj]
  · simp [stabProj]

/-- The inclusion and the projection are chain maps. -/
theorem stabMaps_chain (k : P → ℤ) :
    (∀ p, intDer (intStabDeg deg k) (stabGen d) (stabIncl R X P p) =
      stabIncl R X P (intDer deg d p)) ∧
    ∀ p, intDer deg d (stabProj R X P p) =
      stabProj R X P (intDer (intStabDeg deg k) (stabGen d) p) := by
  refine ⟨intertwine_int (fun x => stabIncl_mem_intHomog k (ι_mem_homog deg x))
      (fun x => by simp [intDer, stabIncl, stabGen]),
    intertwine_int (stabProj_mem_intHomog k) ?_⟩
  rintro (x | i | i)
  · simp [intDer, stabProj, stabGen]
    simpa [stabProj] using (stabProj_stabIncl (P := P) (d x)).symm
  all_goals simp [intDer, stabProj, stabGen]

/-- Natural degrees read as integers have the same derivation. -/
theorem intDer_natCast : intDer (fun x => (degX x : ℤ)) dX = signedDer degX dX := by
  simp [intDer]

/-- Stable tame isomorphic algebras whose differentials lower the degree have homology algebras
isomorphic by a map that keeps the degrees. -/
theorem homologyEquiv_of_isStableTameIsomorphic (h : IsStableTameIsomorphic degX dX degY dY)
    (hd : ∀ x, dX x ∈ homog R degX (degX x - 1)) (hd0 : ∀ x, degX x = 0 → dX x = 0)
    (hd' : ∀ y, dY y ∈ homog R degY (degY y - 1)) (hd0' : ∀ y, degY y = 0 → dY y = 0) :
    HomologyEquiv degX dX degY dY := by
  obtain ⟨m, m', k, k', σ, hσ, l, hl, hc⟩ := isStableTameIsomorphic_iff.1 h
  obtain ⟨l', hl', h₁, h₂⟩ := exists_intProd_inverse hl
  have hσ' : ∀ w, intStabDeg (fun x => (degX x : ℤ)) k (σ.symm w) =
      intStabDeg (fun y => (degY y : ℤ)) k' w := fun w => by rw [← hσ, σ.apply_symm_apply]
  let Φ := l.prod.comp (rename R σ)
  let Ψ := (rename R σ.symm).comp l'.prod
  have hΨΦ : ∀ p, Ψ (Φ p) = p := fun p => by
    change rename R σ.symm (l'.prod (l.prod (rename R σ p))) = p
    rw [← AlgHom.mul_apply, h₂, AlgHom.one_apply, rename_symm_rename]
  have hΦΨ : ∀ p, Φ (Ψ p) = p := fun p => by
    change l.prod (rename R σ (rename R σ.symm (l'.prod p))) = p
    have e : rename R σ (rename R σ.symm (l'.prod p)) = l'.prod p := by
      simp
    rw [e, ← AlgHom.mul_apply, h₁, AlgHom.one_apply]
  have hΦd : ∀ x, Φ (FreeAlgebra.ι R x) ∈ homog R (intStabDeg (fun y => (degY y : ℤ)) k')
      (intStabDeg (fun x => (degX x : ℤ)) k x) := fun x => by
    simpa [Φ, hσ] using intProd_mem_homog hl (σ x)
  have hΨd : ∀ w, Ψ (FreeAlgebra.ι R w) ∈ homog R (intStabDeg (fun x => (degX x : ℤ)) k)
      (intStabDeg (fun y => (degY y : ℤ)) k' w) := fun w => by
    refine map_mem_homog (F := rename R σ.symm) (fun z => ?_) (intProd_mem_homog hl' w)
    simpa [hσ'] using ι_mem_homog (R := R) (intStabDeg (fun x => (degX x : ℤ)) k) (σ.symm z)
  set S := intDer (intStabDeg (fun x => (degX x : ℤ)) k) (stabGen dX) with hS
  set S' := intDer (intStabDeg (fun y => (degY y : ℤ)) k') (stabGen dY) with hS'
  have cΦ : ∀ p, S' (Φ p) = Φ (S p) := fun p => (hc p).symm
  have cΨ : ∀ p, S (Ψ p) = Ψ (S' p) := fun p => by
    conv_rhs => rw [← hΦΨ p, cΦ, hΨΦ]
  obtain ⟨iX, pX⟩ := stabMaps_chain (d := dX) (deg := fun x => (degX x : ℤ)) k
  obtain ⟨iY, pY⟩ := stabMaps_chain (d := dY) (deg := fun y => (degY y : ℤ)) k'
  rw [intDer_natCast, ← hS] at iX pX
  rw [intDer_natCast, ← hS'] at iY pY
  refine HomologyEquiv.of_inverse ((stabProj R Y (Fin m')).comp (Φ.comp (stabIncl R X (Fin m))))
    ((stabProj R X (Fin m)).comp (Ψ.comp (stabIncl R Y (Fin m'))))
    (fun p => by simp only [AlgHom.comp_apply]; rw [pY, cΦ, iX])
    (fun p => by simp only [AlgHom.comp_apply]; rw [pX, cΨ, iY])
    (fun x => ?_) (fun y => ?_) (fun a ha => ?_) fun a ha => ?_
  · rw [← homog_intCast]
    exact map_mem_homog (fun z => stabProj_mem_intHomog k' z)
      (map_mem_homog hΦd (stabIncl_mem_intHomog k (ι_mem_homog (fun x => (degX x : ℤ)) x)))
  · rw [← homog_intCast]
    exact map_mem_homog (fun z => stabProj_mem_intHomog k z)
      (map_mem_homog hΨd (stabIncl_mem_intHomog k' (ι_mem_homog (fun y => (degY y : ℤ)) y)))
  · simp only [AlgHom.comp_apply]
    obtain ⟨b, hb⟩ := stabIncl_stabProj_sub_mem_range hd' hd0' k'
      (c := Φ (stabIncl R X (Fin m) a)) (by rw [← hS', cΦ, iX, ha, map_zero, map_zero])
    refine ⟨stabProj R X (Fin m) (Ψ b), ?_⟩
    rw [pX, cΨ, ← hS'] at *
    rw [hb, map_sub, map_sub, hΨΦ, stabProj_stabIncl]
  · simp only [AlgHom.comp_apply]
    obtain ⟨b, hb⟩ := stabIncl_stabProj_sub_mem_range hd hd0 k
      (c := Ψ (stabIncl R Y (Fin m') a)) (by rw [← hS, cΨ, iY, ha, map_zero, map_zero])
    refine ⟨stabProj R Y (Fin m') (Φ b), ?_⟩
    rw [pY, cΦ, ← hS] at *
    rw [hb, map_sub, map_sub, hΦΨ, stabProj_stabIncl]

end Stable

end NgDGA
