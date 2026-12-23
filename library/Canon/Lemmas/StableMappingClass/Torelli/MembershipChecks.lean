/-
Membership in a subgroup derived step by step on tables.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Derivations of membership

Let a subgroup hold the extensions along the triples of handles of the word Torelli group of
genus three and be normalised by some programs.  A derivation lists elements; for each one it
names factors, conjugates of earlier elements or their inverses by products of those programs,
whose product around the element is the extension along a triple of an endomorphism, given by
its table, that fixes the word and the exponent vectors; it is bijective, since the product is.
So each element listed is a member.

## Main results

* `StableMappingClass.WordTable.mem_wordTorelli_of_table`: the word Torelli group on tables.
* `StableMappingClass.WordTable.program_mem_of_derivation`: derived elements are members.
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

variable {k : ℕ}

/-- The check that a table has the exponents of the identity and fixes the surface word. -/
def isTorelliTable (k : ℕ) (t : List (List ℕ)) : Bool :=
  decide (subst t (surfaceWord k) = surfaceWord k) &&
    (List.range (2 * k)).all fun i => (List.range (2 * k)).all fun j =>
      (t.getD i []).count (2 * j) == (t.getD i []).count (2 * j + 1) + (if i = j then 1 else 0)

/-- An automorphism with a table that passes the check is in the word Torelli group. -/
theorem mem_wordTorelli_of_table {t : List (List ℕ)} {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : Represents (gen k) t α.toMonoidHom) (h : isTorelliTable k t = true) :
    α ∈ Johnson.wordTorelli k := by
  simp only [isTorelliTable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨hR, hexp⟩ := h
  refine Johnson.mem_wordTorelli_iff.2 ⟨mem_wordStabilizer_of_subst hα hR, fun f => ?_⟩
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    ext y
    have hx : index k x < 2 * k := by rcases x with a | a <;> simp [index] <;> omega
    have hy : index k y < 2 * k := by rcases y with a | a <;> simp [index] <;> omega
    have e : α (FreeGroup.of x) = eval (gen k) (t.getD (index k x) []) := by
      rw [← gen_index]
      exact hα _
    change expo (α (FreeGroup.of x)) y = expo (FreeGroup.of x) y
    rw [e, expo_eval_apply, netExponent, hexp _ hx _ hy, expo_of, Finsupp.single_apply]
    have hinj : index k x = index k y ↔ x = y := by
      refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
      rcases x with a | a <;> rcases y with b | b <;> simp [index] at e ⊢ <;>
        first
          | exact Fin.ext e
          | omega
    by_cases hxy : x = y <;> simp [hxy, hinj]
  | inv_of x hx => rw [map_inv, expo_inv, expo_inv, hx]
  | mul a b ha hb => rw [map_mul, expo_mul, expo_mul, ha, hb]

/-- An endomorphism whose extension along handles is bijective is bijective: killing the handles
passed over undoes the inclusion. -/
theorem bijective_of_extHom {l : ℕ} (T : Fin k ↪o Fin l)
    (φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k))
    (h : Function.Bijective (Handles.extHom T φ)) : Function.Bijective φ := by
  classical
  let r : FreeGroup (Fin l ⊕ Fin l) →* FreeGroup (Fin k ⊕ Fin k) := FreeGroup.lift fun x =>
    if hx : ∃ y, Sum.map T T y = x then FreeGroup.of hx.choose else 1
  have hr : ∀ y, r (FreeGroup.of (Sum.map T T y)) = FreeGroup.of y := fun y => by
    have hx : ∃ z, Sum.map T T z = Sum.map T T y := ⟨y, rfl⟩
    simp only [r, FreeGroup.lift_apply_of, dif_pos hx]
    exact congrArg _ (Handles.sumMap_injective T hx.choose_spec)
  have hr' : ∀ x, Sum.elim id id x ∉ Set.range T → r (FreeGroup.of x) = 1 := fun x hx => by
    simp only [r, FreeGroup.lift_apply_of]
    exact dif_neg fun ⟨z, hz⟩ => hx ⟨Sum.elim id id z, by rcases z with i | i <;> simp [← hz]⟩
  have hs : ∀ m, r (Handles.skip T m) = 1 := by
    intro m
    induction m with
    | zero => exact map_one r
    | succ m ih =>
      rw [Handles.skip, map_mul, ih, one_mul]
      split_ifs with h₁ h₂
      · exact map_one r
      · simp [map_commutatorElement, genA, genB, hr' (.inl ⟨m, h₁⟩) h₂,
          hr' (.inr ⟨m, h₁⟩) h₂]
      · exact map_one r
  have hi : ∀ a, r (Handles.incl T a) = a := fun a => by
    suffices r.comp (Handles.incl T) = MonoidHom.id _ from DFunLike.congr_fun this a
    exact FreeGroup.ext_hom _ _ fun y => by simp [Handles.inclGen, hs, hr]
  have hφ : r.comp (Handles.extHom T φ) = φ.comp r :=
    FreeGroup.ext_hom _ _ (Handles.forall_gen T (fun y => by
      simp [Handles.extHom_of_map, hs, hr, hi])
      fun x hx => by simp [Handles.extHom_of_notMem T φ hx, hr' x hx])
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have := congrArg r (h.1 (show Handles.extHom T φ (Handles.incl T a) =
        Handles.extHom T φ (Handles.incl T b) by rw [Handles.extHom_incl, Handles.extHom_incl,
          hab]))
    simpa [hi] using this
  · obtain ⟨w, hw⟩ := h.2 (Handles.incl T a)
    refine ⟨r w, ?_⟩
    have := DFunLike.congr_fun hφ w
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hw] at this
    rw [← this, hi]

/-- One step: the place of the triple, the element, the factors before and after it, and the table
of the automorphism of genus three. -/
structure MemberStep where
  /-- The place of the triple in the list. -/
  triple : ℕ
  /-- The element, as a program. -/
  element : List ℕ
  /-- The factors before the element. -/
  before : FactorList
  /-- The factors after the element. -/
  after : FactorList
  /-- The table of the automorphism of genus three. -/
  block : List (List ℕ)

/-- The place of a factor among the tables of the elements and of their inverses: `2 p` is the
`p`-th element and `2 p + 1` its inverse. -/
def memberPlace (m : ℕ) (i : ℕ) : ℕ := if i % 2 = 0 then i / 2 else m + i / 2

/-- The table of factors put before a table. -/
def memberTable (n : ℕ) (ts : List (List (List ℕ))) (N : List (List ℕ)) (m : ℕ)
    (look : ℕ → List (List ℕ)) (base : List (List ℕ)) (fs : FactorList) : List (List ℕ) :=
  fs.foldr (fun f r => composeRec
    (conjTable n ts (stageProduct N f.1) (look (memberPlace m f.2))) r) base

/-- The check of the step at `p` of the `m` steps; `look` gives the tables of the elements and of
their inverses. -/
def checkMember {l : ℕ} (ts : List (List (List ℕ))) (m : ℕ) (look : ℕ → List (List ℕ))
    (Ts : List (Fin 3 ↪o Fin l)) (N : List (List ℕ)) (L : List MemberStep) (p : ℕ) : Bool :=
  let e := walkRec ⟨0, [], [], [], []⟩ L p
  ((e.before ++ e.after).all fun f =>
      decide (f.2 < 2 * p) && f.1.all fun i => decide (i < 2 * N.length)) &&
    decide (e.block.length ≤ 6) &&
    isTorelliTable 3 e.block &&
    match Ts[e.triple]? with
    | none => false
    | some T =>
      tableEq (memberTable (2 * l) ts N m look (composeRec (look p)
          (memberTable (2 * l) ts N m look (idTable (2 * l)) e.after)) e.before)
        (extTable T e.block)

/-- **Derived elements are members.** -/
theorem program_mem_of_derivation {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))}
    {ps : List (List (List ℕ) × List (List ℕ))} (h : Tabled k ps as)
    {K : Subgroup (MulAut (FreeGroup (Fin k ⊕ Fin k)))} {Ts : List (Fin 3 ↪o Fin k)}
    (hTs : ∀ T ∈ Ts, ∀ x ∈ Johnson.wordTorelli 3, Handles.ext T x ∈ K) {N : List (List ℕ)}
    (hN : ∀ i < N.length, program (withInverses as) (N.getD i []) ∈ Subgroup.normalizer (K : Set _))
    {L : List MemberStep} {et : List (List (List ℕ))}
    (he : (L.map MemberStep.element ++ (L.map MemberStep.element).map invWord).map
      (programTable (2 * k) (withInverseTables ps)) = et)
    {m : ℕ} (hm : L.length = m) {look : ℕ → List (List ℕ)}
    (hlook : ∀ i < 2 * m, look i = et.getD i (idTable (2 * k)))
    (hc : ∀ p < L.length, checkMember (withInverseTables ps) m look Ts N L p = true) :
    ∀ p < L.length,
      program (withInverses as) (L.getD p ⟨0, [], [], [], []⟩).element ∈ K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    have hcp := hc p hp
    simp only [checkMember, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      walkRec_eq] at hcp
    obtain ⟨⟨⟨hfs, hlen⟩, htor⟩, heq⟩ := hcp
    subst hm
    set e := L.getD p ⟨0, [], [], [], []⟩ with he'
    set es := L.map MemberStep.element ++ (L.map MemberStep.element).map invWord
    have het := fun i => represents_getD_map h he i
    have hes : ∀ q < L.length, program (withInverses as) (es.getD q []) =
        program (withInverses as) (L.getD q ⟨0, [], [], [], []⟩).element := fun q hq => by
      simp [es, List.getD_eq_getElem?_getD, List.getElem?_append_left, hq]
    have hprod : ∀ fs : FactorList, (∀ f ∈ fs, f.2 < 2 * p ∧ ∀ i ∈ f.1, i < 2 * N.length) →
        ∀ base φ, Represents (gen k) base (φ : MulAut _).toMonoidHom → ∃ ψ ∈ K,
          Represents (gen k) (memberTable (2 * k) (withInverseTables ps) N L.length look base fs)
            (ψ * φ).toMonoidHom := by
      intro fs hf base φ hφ
      induction fs with
      | nil => exact ⟨1, one_mem K, by rwa [one_mul]⟩
      | cons f fs ihf =>
        obtain ⟨ψ, hψ, hψr⟩ := ihf fun g hg => hf g (List.mem_cons_of_mem _ hg)
        obtain ⟨hlt, hγ⟩ := hf f List.mem_cons_self
        have hnorm := program_stageProduct_mem_normalizer (as := as) (M := K) hN hγ
        have hmem : program (withInverses as) (es.getD (memberPlace L.length f.2) []) ∈
            K := by
          have hprev := ih (f.2 / 2) (by omega) (by omega)
          unfold memberPlace
          split_ifs
          · rwa [hes _ (by omega)]
          · rw [show L.length + f.2 / 2 = (L.map MemberStep.element).length + f.2 / 2 by
              rw [List.length_map],
              program_getD_append_invWord as _ (by rw [List.length_map]; omega)]
            refine inv_mem ?_
            simpa [List.getD_eq_getElem?_getD, show f.2 / 2 < L.length by omega] using hprev
        refine ⟨_, mul_mem ((Subgroup.mem_normalizer_iff.1 hnorm _).1 hmem) hψ, ?_⟩
        rw [memberTable, List.foldr_cons, ← memberTable, composeRec_eq, mul_assoc _ ψ φ]
        have hq : memberPlace L.length f.2 < 2 * L.length := by
          unfold memberPlace
          split_ifs <;> omega
        exact (represents_conjTable h ((hlook _ hq) ▸ het _) _).mul hψr
    obtain ⟨ψ₂, hψ₂, hr₂⟩ := hprod e.after (fun f hf => hfs f (List.mem_append_right _ hf))
      _ _ (represents_idTable fun _ hi => gen_eq_one hi)
    obtain ⟨ψ₁, hψ₁, hr₁⟩ := hprod e.before (fun f hf => hfs f (List.mem_append_left _ hf))
      _ _ (((hlook p (by omega)) ▸ het p).mul hr₂)
    cases hT : Ts[e.triple]? with
    | none => rw [hT] at heq; simp at heq
    | some T =>
      rw [hT] at heq
      simp only [tableEq_iff, composeRec_eq] at heq
      rw [heq] at hr₁
      have hz := represents_tableHom (k := 3) hlen
      have hext : Handles.extHom T (tableHom 3 e.block) = (ψ₁ * (program (withInverses as)
          (es.getD p []) * (ψ₂ * 1))).toMonoidHom := by
        refine MonoidHom.eq_of_eqOn_dense closure_range_gen ?_
        rintro _ ⟨i, rfl⟩
        exact (represents_extTable_extHom T hz i).trans (hr₁ i).symm
      let α : MulAut (FreeGroup (Fin 3 ⊕ Fin 3)) := MulEquiv.ofBijective (tableHom 3 e.block)
        (bijective_of_extHom T _ (by rw [hext]; exact MulEquiv.bijective _))
      have hP : Handles.ext T α ∈ K :=
        hTs T (List.mem_of_getElem? hT) _ (mem_wordTorelli_of_table (α := α) hz htor)
      have hid : Handles.ext T α = ψ₁ * (program (withInverses as) (es.getD p []) * (ψ₂ * 1)) :=
        MulEquiv.ext fun a => (DFunLike.congr_fun hext a)
      rw [hid, mul_one, hes p hp, ← he'] at hP
      exact (mul_mem_cancel_right hψ₂).1 ((mul_mem_cancel_left hψ₁).1 hP)

/-- A program that agrees on every triple with an extension, or commutes with the extensions of
the twists of genus three, normalises the subgroup generated by the extended Torelli groups. -/
theorem conj_ext_mem {l : ℕ} (T : Fin 3 ↪o Fin l) {φ : MulAut (FreeGroup (Fin l ⊕ Fin l))}
    (h : (∃ σ ∈ wordStabilizer 3, Handles.ext T σ = φ) ∨
      ∀ y ∈ wordStabilizer 3, φ * Handles.ext T y * φ⁻¹ = Handles.ext T y)
    {x : MulAut (FreeGroup (Fin 3 ⊕ Fin 3))} (hx : x ∈ Johnson.wordTorelli 3) :
    ∃ y ∈ Johnson.wordTorelli 3, φ * Handles.ext T x * φ⁻¹ = Handles.ext T y := by
  rcases h with ⟨σ, hσ, rfl⟩ | h
  · exact ⟨σ * x * σ⁻¹, Johnson.conj_mem_wordTorelli hσ hx, by simp⟩
  · exact ⟨x, hx, h x hx.1⟩

end StableMappingClass.WordTable
