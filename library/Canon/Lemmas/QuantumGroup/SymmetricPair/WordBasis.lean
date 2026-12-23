/-
Bases of the quantum group made of words in the generators.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.Basic
import Canon.Lemmas.QuantumGroup.PBW.TriangularBasis
import Canon.Lemmas.QuantumGroup.PBW.Chevalley
import Canon.Lemmas.QuantumGroup.PBW.Commute

/-!
# Words in the `F_i` and bases of `U_q(𝔤)`

The linear relations between the products `F_J` along words are spanned by the quantum Serre
relators `∑ (-1)^l [n choose l] u a^(n-l) b a^l t` (`Uq.mem_span_serreRelator`).  Hence the `F_J`
for the words `J` that contain no Serre word up to order (`CartanDatum.IsSerreFree`) are linearly
independent, and extend to a basis of `U⁻` by words.  With the mirrored basis of `U⁺` this gives a
basis `E_I K_μ F_J` of `U_q(𝔤)` (`Uq.exists_wordBasis`) in which the coordinates of a product
`E_I K_μ F_J` along any words keep `μ` and the weights of `I` and `J`
(`Uq.posWord_mul_K_mul_negWord_mem_span`).
-/

namespace QuantumGroup

open Finsupp

variable {I : Type*}

/-- The weight `∑ α_(j_r)` of a word `J = (j_1, …, j_n)`. -/
noncomputable def wordRootSum (J : List I) : I →₀ ℤ :=
  (J.map fun l => single l 1).sum

@[simp]
theorem wordRootSum_nil : wordRootSum ([] : List I) = 0 :=
  rfl

@[simp]
theorem wordRootSum_cons (l : I) (J : List I) :
    wordRootSum (l :: J) = single l 1 + wordRootSum J := by
  simp [wordRootSum]

@[simp]
theorem wordRootSum_append (J J' : List I) :
    wordRootSum (J ++ J') = wordRootSum J + wordRootSum J' := by
  simp [wordRootSum]

theorem wordRootSum_apply [DecidableEq I] (J : List I) (l : I) :
    wordRootSum J l = J.count l := by
  induction J with
  | nil => simp
  | cons m J ih =>
    rw [wordRootSum_cons, Finsupp.add_apply, ih, List.count_cons]
    by_cases h : m = l
    · subst h; simp [add_comm]
    · simp [h]

theorem wordRootSum_replicate (n : ℕ) (l : I) :
    wordRootSum (List.replicate n l) = single l (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, wordRootSum_cons, ih, ← single_add]
    congr 1
    push_cast
    ring

theorem length_eq_of_wordRootSum_eq {J J' : List I} (h : wordRootSum J = wordRootSum J') :
    J.length = J'.length := by
  have key : ∀ L : List I,
      Finsupp.liftAddHom (fun _ : I => AddMonoidHom.id ℤ) (wordRootSum L) = L.length := by
    intro L
    induction L with
    | nil => simp
    | cons m L ih => rw [wordRootSum_cons, map_add, ih]; simp [add_comm]
  exact_mod_cast (key J).symm.trans ((congrArg _ h).trans (key J'))

theorem eq_nil_of_wordRootSum_eq_zero {J : List I} (h : wordRootSum J = 0) : J = [] :=
  List.eq_nil_of_length_eq_zero (length_eq_of_wordRootSum_eq (J' := []) h)

/-- The word `a^(n-l) b a^l` of the `l`-th term of a quantum Serre element. -/
def serreWord (a b : I) (n l : ℕ) : List I :=
  List.replicate (n - l) a ++ b :: List.replicate l a

theorem wordRootSum_serreWord (a b : I) {n l : ℕ} (h : l ≤ n) :
    wordRootSum (serreWord a b n l) = single a (n : ℤ) + single b 1 := by
  rw [serreWord, wordRootSum_append, wordRootSum_cons, wordRootSum_replicate, wordRootSum_replicate,
    add_left_comm, ← single_add, Nat.cast_sub h, sub_add_cancel, add_comm]

theorem length_serreWord (a b : I) {n l : ℕ} (h : l ≤ n) :
    (serreWord a b n l).length = n + 1 := by
  simp [serreWord]
  omega

theorem qSerre_eq_sum_serreWord {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (v : kˣ)
    (n : ℕ) (f : I → A) (a b : I) :
    qSerre k v n (f a) (f b) = ∑ l ∈ Finset.range (n + 1),
      ((-1 : k) ^ l * qBinomial v n l) • ((serreWord a b n l).map f).prod := by
  simp [qSerre, serreWord, mul_assoc]

namespace CartanDatum

/-- A word is Serre free when it contains, up to order, none of the words of a quantum Serre
relation. -/
def IsSerreFree [DecidableEq I] (C : CartanDatum I) (J : List I) : Prop :=
  ∀ a b, a ≠ b → J.count a < C.serreExp a b ∨ b ∉ J

theorem serreExp_pos (C : CartanDatum I) {a b : I} (h : a ≠ b) : 0 < C.serreExp a b := by
  have := C.cartan_nonpos a b h
  unfold serreExp
  omega

theorem serreExp_eq_one_comm (C : CartanDatum I) {a b : I} (hab : a ≠ b)
    (h : C.serreExp a b = 1) : C.serreExp b a = 1 := by
  have := C.cartan_nonpos a b hab
  have hz : C.cartan a b = 0 := by unfold serreExp at h; omega
  have hs := C.symm a b
  rw [hz, mul_zero, eq_comm, mul_eq_zero] at hs
  have : C.cartan b a = 0 := hs.resolve_left (by have := C.d_pos b; omega)
  simp [serreExp, this]

variable [DecidableEq I] {C : CartanDatum I}

theorem isSerreFree_nil : C.IsSerreFree [] := fun _ b _ => Or.inr (List.not_mem_nil (a := b))

theorem isSerreFree_singleton (l : I) : C.IsSerreFree [l] := by
  intro a b hab
  by_cases hb : b ∈ [l]
  · rw [List.mem_singleton] at hb
    subst hb
    exact Or.inl (by simpa [hab, Ne.symm hab] using C.serreExp_pos hab)
  · exact Or.inr hb

/-- The proper subwords of the Serre words are Serre free. -/
theorem isSerreFree_of_sublist_serreWord {i j : I} (hij : i ≠ j) {l : ℕ}
    (hl : l ≤ C.serreExp i j) {J : List I}
    (hJ : J.Sublist (serreWord i j (C.serreExp i j) l)) (hlen : J.length < C.serreExp i j + 1) :
    C.IsSerreFree J := by
  intro a b hab
  by_cases hb : b ∈ J
  swap
  · exact Or.inr hb
  refine Or.inl ?_
  have hmem : ∀ x ∈ J, x = i ∨ x = j := fun x hx => by
    have := hJ.subset hx
    simp only [serreWord, List.mem_append, List.mem_cons, List.mem_replicate] at this
    tauto
  have hci : (serreWord i j (C.serreExp i j) l).count i = C.serreExp i j := by
    simp [serreWord, List.count_append, Ne.symm hij]
    omega
  have hcj : (serreWord i j (C.serreExp i j) l).count j = 1 := by
    simp [serreWord, List.count_append, List.count_replicate, hij]
  have hJi := hJ.count_le i
  have hJj := hJ.count_le j
  rw [hci] at hJi
  rw [hcj] at hJj
  by_cases ha : a ∈ J
  swap
  · rw [List.count_eq_zero_of_not_mem ha]; exact C.serreExp_pos hab
  have hsum : J.count a + J.count b ≤ J.length := by
    have key : ∀ L : List I, L.count a + L.count b ≤ L.length := by
      intro L
      induction L with
      | nil => simp
      | cons m L ih =>
        simp only [List.count_cons, List.length_cons, beq_iff_eq]
        split_ifs with h1 h2 <;> first | omega | exact absurd (h1.symm.trans h2) hab
    exact key J
  rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
  · exact absurd rfl hab
  · have := List.count_pos_iff.mpr hb
    omega
  · have := List.count_pos_iff.mpr hb
    have := C.serreExp_pos hab
    by_contra hlt
    have h1 : C.serreExp a b = 1 := by omega
    have := C.serreExp_eq_one_comm hab h1
    omega
  · exact absurd rfl hab

end CartanDatum

namespace Uq

variable [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}


variable (q C) in
/-- The quantum Serre relator of `a`, `b` between the words `u` and `t`. -/
noncomputable def serreRelator (a b : I) (u t : List I) : List I →₀ k :=
  ∑ l ∈ Finset.range (C.serreExp a b + 1),
    ((-1 : k) ^ l * qBinomial (q ^ C.d a) (C.serreExp a b) l) •
      single (u ++ serreWord a b (C.serreExp a b) l ++ t) 1

omit [DecidableEq I] in
theorem prod_map_fOp_single {N : Type*} [AddCommGroup N] [Module k N] (J v : List I) (m : N) :
    (J.map (Triangular.fOp k N)).prod (single v m) = single (J ++ v) m := by
  induction J with
  | nil => simp
  | cons l J ih => simp [ih]

theorem groupRep_negWord (J : List I)
    (x : List I →₀ ((I →₀ ℤ) →₀ k)) :
    groupRep k q (RootDatum.rootLattice C) (negWord k q C J) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((J.map (Triangular.fOp k _)).prod x) := by
  induction J with
  | nil => simp
  | cons l J ih =>
    rw [negWord_cons, map_mul, Module.End.mul_apply, ih, groupRep, liftOfIsRep_F,
      Triangular.indF_mk, List.map_cons, List.prod_cons, Module.End.mul_apply]

/-- All linear relations between the `F_J` follow from the quantum Serre relators. -/
theorem mem_span_serreRelator {c : List I →₀ k}
    (h : linearCombination k (negWord k q C) c = 0) :
    c ∈ Submodule.span k {r | ∃ a b u t, a ≠ b ∧ r = serreRelator q C a b u t} := by
  set D := serreDatum k q (RootDatum.rootLattice C)
  set N := (I →₀ ℤ) →₀ k
  let θ : (List I →₀ N) →ₗ[k] (List I →₀ k) :=
    mapRange.linearMap (lapply (R := k) (M := k) (0 : I →₀ ℤ))
  have hθ : Triangular.serreSub D N ≤ (Submodule.span k
      {r | ∃ a b u t, a ≠ b ∧ r = serreRelator q C a b u t}).comap θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, hab, u, y, rfl⟩
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [map_add, map_add]
      exact add_mem hy hz
    | single t m =>
      rw [SetLike.mem_coe, Submodule.mem_comap, serreDatum_serre (k := k) hab,
        qSerre_eq_sum_serreWord, LinearMap.sum_apply, map_sum, map_sum]
      have : ∑ l ∈ Finset.range (C.serreExp a b + 1),
          θ ((u.map (Triangular.fOp k N)).prod
            ((((-1 : k) ^ l * qBinomial (q ^ C.d a) (C.serreExp a b) l) •
              ((serreWord a b (C.serreExp a b) l).map (Triangular.fOp k N)).prod) (single t m))) =
          m 0 • serreRelator q C a b u t := by
        rw [serreRelator, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [LinearMap.smul_apply, map_smul, map_smul, prod_map_fOp_single, prod_map_fOp_single,
          smul_comm (m 0), smul_single, smul_eq_mul, mul_one, List.append_assoc]
        congr 1
        exact mapRange_single (hf := map_zero _)
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, u, t, hab, rfl⟩)
  set w₀ : Triangular.TriMod D k := Submodule.Quotient.mk (single [] (single 0 1))
  let ev : (Uq k q (RootDatum.rootLattice C)) →ₗ[k] Triangular.TriMod D k :=
    LinearMap.applyₗ w₀ ∘ₗ (groupRep k q (RootDatum.rootLattice C)).toLinearMap
  let emb : (List I →₀ k) →ₗ[k] (List I →₀ N) :=
    mapRange.linearMap (lsingle (R := k) (M := k) (0 : I →₀ ℤ))
  have hev : ev ∘ₗ linearCombination k (negWord k q C) =
      (Triangular.serreSub D N).mkQ ∘ₗ emb := by
    refine Finsupp.lhom_ext fun J r => ?_
    simp only [LinearMap.comp_apply, linearCombination_single, map_smul]
    show r • groupRep k q (RootDatum.rootLattice C) (negWord k q C J) w₀ = _
    rw [groupRep_negWord, prod_map_fOp_single, List.append_nil, ← Submodule.Quotient.mk_smul]
    simp [emb]
    rfl
  have hmem : emb c ∈ Triangular.serreSub D N := by
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    have := LinearMap.congr_fun hev c
    simp only [LinearMap.comp_apply, h, map_zero] at this
    exact this.symm
  have h2 := hθ hmem
  have hc : θ (emb c) = c := by
    ext J
    simp only [θ, emb, mapRange.linearMap_apply, mapRange_apply]
    exact single_eq_same
  rwa [Submodule.mem_comap, hc] at h2

omit [DecidableEq I] in
theorem sum_serreRelator_eq {A : Type*} [AddCommGroup A] [Module k A] (Φ : List I → A)
    (a b : I) (u t : List I) :
    linearCombination k Φ (serreRelator q C a b u t) =
      ∑ l ∈ Finset.range (C.serreExp a b + 1),
        ((-1 : k) ^ l * qBinomial (q ^ C.d a) (C.serreExp a b) l) •
          Φ (u ++ serreWord a b (C.serreExp a b) l ++ t) := by
  simp [serreRelator]

/-- The `F_J` along Serre free words are linearly independent. -/
theorem linearIndepOn_negWord :
    LinearIndepOn k (negWord k q C) {J | C.IsSerreFree J} := by
  rw [linearIndepOn_iff]
  intro c hc h
  have h1 : Submodule.span k {r | ∃ a b u t, a ≠ b ∧ r = serreRelator q C a b u t} ≤
      supported k k {J | ¬ C.IsSerreFree J} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, u, t, hab, rfl⟩
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (single_mem_supported k _ ?_)
    have hl' : l ≤ C.serreExp a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    intro hfree
    rcases hfree a b hab with h | h
    · refine absurd h (not_lt.mpr ?_)
      simp [serreWord, List.count_append, Ne.symm hab]
      omega
    · exact h (by simp [serreWord])
  have h2 := (mem_supported _ _).mp (h1 (mem_span_serreRelator h))
  have h3 := (mem_supported _ _).mp hc
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun J hJ => h2 hJ (h3 hJ)

omit [DecidableEq I] in
theorem negWord_mem_gradedPart (J : List I) :
    (negWord k q C J) ∈ gradedPart k q (RootDatum.rootLattice C) (-wordRootSum J) := by
  induction J with
  | nil => simpa using SetLike.one_mem_graded (gradedPart k q (RootDatum.rootLattice C))
  | cons l J ih =>
    rw [negWord_cons, wordRootSum_cons, neg_add]
    simpa [LatticeDatum.rootLattice_root] using
      SetLike.mul_mem_graded (F_mem_gradedPart k q (RootDatum.rootLattice C) l) ih

omit [DecidableEq I] in
theorem posWord_mem_gradedPart (J : List I) :
    (List.map (E k q (RootDatum.rootLattice C)) J).prod ∈ gradedPart k q (RootDatum.rootLattice C)
        (wordRootSum J) := by
  induction J with
  | nil => simpa using SetLike.one_mem_graded (gradedPart k q (RootDatum.rootLattice C))
  | cons l J ih =>
    rw [List.map_cons, List.prod_cons, wordRootSum_cons]
    simpa [LatticeDatum.rootLattice_root] using
      SetLike.mul_mem_graded (E_mem_gradedPart k q (RootDatum.rootLattice C) l) ih

omit [DecidableEq I] in
theorem chevalleyHom_negWord (J : List I) : chevalleyHom k q (RootDatum.rootLattice C) (negWord k q
    C J) = (List.map (E k q (RootDatum.rootLattice C)) J).prod := by
  induction J with
  | nil => simp
  | cons l J ih => simp [negWord_cons, ih]

omit [DecidableEq I] in
theorem span_range_negWord :
    Submodule.span k (Set.range (negWord k q C)) = Subalgebra.toSubmodule (negPart k q
        (RootDatum.rootLattice C)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨J, rfl⟩
    show negWord k q C J ∈ negPart k q (RootDatum.rootLattice C)
    refine list_prod_mem fun y hy => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact Algebra.subset_adjoin ⟨l, rfl⟩
  · exact mem_span_prod_F_of_mem_adjoin hx

/-- There is a basis `E_I K_μ F_J` of `U_q(𝔤)` along words from a set containing the Serre free
words. -/
theorem exists_wordBasis :
    ∃ (T : Set (List I)) (b : Module.Basis (T × (I →₀ ℤ) × T) k (Uq k q (RootDatum.rootLattice C))),
      {J | C.IsSerreFree J} ⊆ T ∧
      (∀ p, b p = (List.map (E k q (RootDatum.rootLattice C)) (p.1 : List I)).prod * K k q
          (RootDatum.rootLattice C) p.2.1 * (negWord k q C (p.2.2 : List I))) ∧
      ∀ J, (negWord k q C J) ∈ Submodule.span k
        (negWord k q C '' {J' | J' ∈ T ∧ wordRootSum J' = wordRootSum J}) := by
  classical
  have hli := linearIndepOn_negWord (k := k) (q := q) (C := C)
  set T := hli.extend (Set.subset_univ _)
  have hT : LinearIndepOn k (negWord k q C) T := hli.linearIndepOn_extend _
  have hspan : Submodule.span k (negWord k q C '' T) =
      Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C)) := by
    rw [hli.span_image_extend_eq_span_image, Set.image_univ, span_range_negWord]
  have hmemF : ∀ J, (negWord k q C J) ∈ negPart k q (RootDatum.rootLattice C) := fun J =>
    (span_range_negWord (k := k) (q := q) (C := C)).le (Submodule.subset_span ⟨J, rfl⟩)
  have hmemE : ∀ J, (List.map (E k q (RootDatum.rootLattice C)) J).prod ∈ posPart k q
      (RootDatum.rootLattice C) := fun J => list_prod_mem fun y hy => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact Algebra.subset_adjoin ⟨l, rfl⟩
  let vF : T → negPart k q (RootDatum.rootLattice C) := fun J => ⟨(negWord k q C (J : List I)),
      hmemF J⟩
  let vE : T → posPart k q (RootDatum.rootLattice C) := fun J => ⟨(List.map (E k q
      (RootDatum.rootLattice C)) (J : List I)).prod, hmemE J⟩
  have hinj : Function.Injective (chevalleyHom k q (RootDatum.rootLattice C)).toLinearMap :=
      chevalleyHom_injective
  have hFli : LinearIndependent k vF :=
    LinearIndependent.of_comp (negPart k q (RootDatum.rootLattice C)).val.toLinearMap hT
  have hEli : LinearIndependent k vE := by
    refine LinearIndependent.of_comp (posPart k q (RootDatum.rootLattice C)).val.toLinearMap ?_
    have h := hT.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
    have e : (posPart k q (RootDatum.rootLattice C)).val.toLinearMap ∘ vE =
        (chevalleyHom k q (RootDatum.rootLattice C)).toLinearMap ∘ fun J : T => (negWord k q C (J :
            List I)) :=
      funext fun J => (chevalleyHom_negWord _).symm
    rw [e]
    exact h
  have hFspan : ⊤ ≤ Submodule.span k (Set.range vF) := by
    rintro ⟨x, hx⟩ -
    rw [← Submodule.apply_mem_span_image_iff_mem_span
      (f := (negPart k q (RootDatum.rootLattice C)).val.toLinearMap) Subtype.val_injective, ←
          Set.range_comp]
    rw [show Set.range ((negPart k q (RootDatum.rootLattice C)).val.toLinearMap ∘ vF) = negWord k q
        C '' T by
      rw [Set.image_eq_range]; rfl, hspan]
    exact hx
  have hEspan : ⊤ ≤ Submodule.span k (Set.range vE) := by
    rintro ⟨x, hx⟩ -
    rw [← Submodule.apply_mem_span_image_iff_mem_span
      (f := (posPart k q (RootDatum.rootLattice C)).val.toLinearMap) Subtype.val_injective, ←
          Set.range_comp]
    rw [show Set.range ((posPart k q (RootDatum.rootLattice C)).val.toLinearMap ∘ vE) =
        (chevalleyHom k q (RootDatum.rootLattice C)).toLinearMap '' (negWord k q C '' T) by
      rw [Set.image_eq_range, Set.image_eq_range]
      ext y
      simp [chevalleyHom_negWord, vE],
      Submodule.span_image, hspan]
    change x ∈ Algebra.adjoin k _ at hx
    have hω : Set.range (E k q (RootDatum.rootLattice C)) = chevalleyHom k q (RootDatum.rootLattice
        C) '' Set.range (F k q (RootDatum.rootLattice C)) := by
      rw [← Set.range_comp]; congr; funext l; simp
    rw [hω, ← AlgHom.map_adjoin] at hx
    exact hx
  obtain ⟨b, hb⟩ := exists_basis_mul_K_mul k q (RootDatum.rootLattice C) (Module.Basis.mk hFli
      hFspan)
    (Module.Basis.mk hEli hEspan)
  refine ⟨T, (b.map (chevalley k q (RootDatum.rootLattice C)).toLinearEquiv).reindex
    ((Equiv.refl T).prodCongr ((Equiv.neg (I →₀ ℤ)).prodCongr (Equiv.refl T))),
    hli.subset_extend _, fun ⟨I₁, μ, J⟩ => ?_, fun J => ?_⟩
  · have hωE : ∀ L : List I, chevalleyHom k q (RootDatum.rootLattice C) (List.map (E k q
      (RootDatum.rootLattice C)) L).prod = (negWord k q C L) := fun L => by
      rw [← chevalleyHom_negWord]
      exact DFunLike.congr_fun chevalleyHom_comp_self _
    simp [hb, Module.Basis.mk_apply, vF, vE, chevalley, chevalleyHom_negWord, hωE]
  · have h1 : (negWord k q C J) ∈ Submodule.span k (negWord k q C '' T) := hspan ▸ hmemF J
    have h2 := Submodule.mem_map_of_mem (f := degreeProj k q (RootDatum.rootLattice C) (-wordRootSum
        J)) h1
    rw [degreeProj_of_mem k q (RootDatum.rootLattice C) (negWord_mem_gradedPart J), if_pos rfl,
      Submodule.map_span, ← Set.image_comp] at h2
    refine Submodule.span_le.mpr ?_ h2
    rintro _ ⟨J', hJ', rfl⟩
    simp only [Function.comp_apply, degreeProj_of_mem k q (RootDatum.rootLattice C)
        (negWord_mem_gradedPart J')]
    split_ifs with h
    · exact Submodule.subset_span ⟨J', ⟨hJ', neg_injective h⟩, rfl⟩
    · exact Submodule.zero_mem _

omit [DecidableEq I] in
/-- Moving `K_β` past a product of the `E_l`. -/
theorem exists_K_mul_posWord (β : I →₀ ℤ) (L : List I) :
    ∃ r : k, K k q (RootDatum.rootLattice C) β *
        (L.map (E k q (RootDatum.rootLattice C))).prod =
      r • ((L.map (E k q (RootDatum.rootLattice C))).prod *
        K k q (RootDatum.rootLattice C) β) := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons l L ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨((q ^ (RootDatum.rootLattice C).pairing l β : kˣ) : k) * r, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, hr,
      mul_smul_comm, smul_smul, mul_assoc]

section basis

variable {T : Set (List I)}
  {b : Module.Basis (T × (I →₀ ℤ) × T) k (Uq k q (RootDatum.rootLattice C))}
  (hb : ∀ p, b p = ((p.1 : List I).map (E k q (RootDatum.rootLattice C))).prod *
    K k q (RootDatum.rootLattice C) p.2.1 * negWord k q C (p.2.2 : List I))
  (hw : ∀ J, negWord k q C J ∈ Submodule.span k
    (negWord k q C '' {J' | J' ∈ T ∧ wordRootSum J' = wordRootSum J}))

omit [DecidableEq I] in
include hw in
theorem posWord_mem_span (J : List I) :
    (List.map (E k q (RootDatum.rootLattice C)) J).prod ∈ Submodule.span k
      ((fun J' => (List.map (E k q (RootDatum.rootLattice C)) J').prod) '' {J' | J' ∈ T ∧
          wordRootSum J' = wordRootSum J}) := by
  have h := Submodule.mem_map_of_mem (f := (chevalleyHom k q (RootDatum.rootLattice
      C)).toLinearMap) (hw J)
  rw [Submodule.map_span, ← Set.image_comp, AlgHom.toLinearMap_apply, chevalleyHom_negWord] at h
  rw [show ((chevalleyHom k q (RootDatum.rootLattice C)).toLinearMap ∘ negWord k q C) = fun J' =>
      (List.map (E k q (RootDatum.rootLattice C)) J').prod from
    funext fun J' => chevalleyHom_negWord J'] at h
  exact h

omit [DecidableEq I] in
include hb hw in
/-- The coordinates of `E_I K_μ F_J` keep `μ` and the weights of `I` and `J`. -/
theorem posWord_mul_K_mul_negWord_mem_span (I₁ J : List I) (μ : I →₀ ℤ) :
    (List.map (E k q (RootDatum.rootLattice C)) I₁).prod * K k q (RootDatum.rootLattice C) μ *
        (negWord k q C J) ∈ Submodule.span k (b '' {p | p.2.1 = μ ∧
      wordRootSum (p.1 : List I) = wordRootSum I₁ ∧
      wordRootSum (p.2.2 : List I) = wordRootSum J}) := by
  have hE := posWord_mem_span hw I₁
  generalize (List.map (E k q (RootDatum.rootLattice C)) I₁).prod = x at hE
  induction hE using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I', ⟨hI, hwI⟩, rfl⟩ := hx
    have hF := hw J
    generalize (negWord k q C J) = y at hF
    induction hF using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J', ⟨hJ, hwJ⟩, rfl⟩ := hy
      exact Submodule.subset_span ⟨(⟨I', hI⟩, μ, ⟨J', hJ⟩), ⟨rfl, hwI, hwJ⟩, hb _⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul, add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

include hb in
/-- The coordinates of a homogeneous element sit in its degree. -/
theorem repr_ne_zero_of_mem_gradedPart {x : (Uq k q (RootDatum.rootLattice C))} {ν : I →₀ ℤ} (hx :
    x ∈ gradedPart k q (RootDatum.rootLattice C) ν)
    {p : T × (I →₀ ℤ) × T} (hp : b.repr x p ≠ 0) :
    wordRootSum (p.1 : List I) - wordRootSum (p.2.2 : List I) = ν := by
  classical
  have hbp : ∀ p, b p ∈ gradedPart k q (RootDatum.rootLattice C)
      (wordRootSum (p.1 : List I) - wordRootSum (p.2.2 : List I)) := fun p => by
    rw [hb, sub_eq_add_neg, ← add_zero (wordRootSum (p.1 : List I))]
    exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (posWord_mem_gradedPart _)
      (K_mem_gradedPart k q (RootDatum.rootLattice C) _)) (negWord_mem_gradedPart _)
  by_contra hne
  have key : b.coord p ∘ₗ degreeProj k q (RootDatum.rootLattice C) ν = 0 := by
    refine b.ext fun p' => ?_
    rw [LinearMap.comp_apply, degreeProj_of_mem k q (RootDatum.rootLattice C) (hbp p'),
        LinearMap.zero_apply]
    split_ifs with h
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self, single_eq_of_ne]
      rintro rfl
      exact hne h
    · exact map_zero _
  have := LinearMap.congr_fun key x
  rw [LinearMap.comp_apply, degreeProj_of_mem k q (RootDatum.rootLattice C) hx, if_pos rfl,
      LinearMap.zero_apply,
    Module.Basis.coord_apply] at this
  exact hp this

omit [DecidableEq I] in
include hb hw in
theorem repr_posWord_mul_K_mul_negWord_ne_zero {I₁ J : List I} {μ : I →₀ ℤ}
    {p : T × (I →₀ ℤ) × T} (hp : b.repr ((List.map (E k q (RootDatum.rootLattice C)) I₁).prod * K k
        q (RootDatum.rootLattice C) μ * (negWord k q C J)) p ≠ 0) :
    p.2.1 = μ ∧ wordRootSum (p.1 : List I) = wordRootSum I₁ ∧
      wordRootSum (p.2.2 : List I) = wordRootSum J :=
  (b.mem_span_image (s := {p | p.2.1 = μ ∧ wordRootSum (p.1 : List I) = wordRootSum I₁ ∧
      wordRootSum (p.2.2 : List I) = wordRootSum J})).mp
    (posWord_mul_K_mul_negWord_mem_span hb hw I₁ J μ)
    (Finsupp.mem_support_iff.mpr hp)

end basis

end Uq

end QuantumGroup
