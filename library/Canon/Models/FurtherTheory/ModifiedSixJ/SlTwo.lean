/-
Modified 6j-symbols of six non-integral weights of quantum `sl(2)` at the sixth root of unity.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Rotation
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Values
import Canon.Models.FurtherTheory.ModifiedSixJ.Recoupling

/-!
# The modified 6j-symbols of quantum `sl(2)` at the sixth root of unity

Let `q = exp (π i / 3)`. The indices are the complex numbers that are not integers, with the
involution `a ↦ -a`, and `V_a` is the simple module of highest weight `a + 2`. The vector at three
indices is that of an embedding `V_(-c) ⟶ V_a ⊗ V_b`. It is not zero exactly when
`a + b + c ∈ {-2, 0, 2}`, so the modified 6j-symbol vanishes unless this holds at the four vertices.

The published table is that of the unrolled quantum group, where these numbers are the labels and
`V_a` and `V_(a+6)` are not isomorphic. Here its generator `H` is forgotten and they are. The
vectors still span the published multiplicity spaces, by
`FurtherTheory.PublishedSixJ.exists_unrolled_iff`, so the symbols depend on the numbers. For the
modules without `H` the published labels are the classes modulo `6`, with the symbols of suitable
representatives. The symbols here are zero for other representatives of the same classes.

## Main definitions

* `FurtherTheory.PublishedSixJ.NonInteger`, `FurtherTheory.PublishedSixJ.dualIndex`,
  `FurtherTheory.PublishedSixJ.weightModule`: the indices and their modules.
* `FurtherTheory.PublishedSixJ.slTwoData`: the isomorphisms with the duals.
* `FurtherTheory.PublishedSixJ.slTwoChoice`: the vectors.
* `FurtherTheory.PublishedSixJ.IsTetrahedral`, `FurtherTheory.PublishedSixJ.IsOrthonormal`: the
  symmetries and the orthonormality relation, for a function of six indices.

## Main results

* `FurtherTheory.PublishedSixJ.slTwoVec_ne_zero_iff`: the triples with a vector that is not zero.
* `FurtherTheory.PublishedSixJ.isTetrahedral_symbol`: the symmetries.
* `FurtherTheory.PublishedSixJ.isOrthonormal_slTwoChoice`: the orthonormality relation.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TetrahedralLabelling RelativeModular CGP
open QuantumGroup.SemiRestricted QuantumGroup.SemiRestricted.WeightRep

namespace FurtherTheory.PublishedSixJ

/-- The complex numbers that are not integers, the indices of the modules `V_a`. -/
abbrev NonInteger : Type := {a : ℂ // ∀ z : ℤ, a ≠ z}

/-- The index `a* = -a` of the dual module. -/
def dualIndex (a : NonInteger) : NonInteger :=
  ⟨-a.1, fun z h => a.2 (-z) (by push_cast; linear_combination -h)⟩

/-- The module `V_a` of quantum `sl(2)` at `q = exp (π i / 3)`, with the highest weight `a + 2`. -/
noncomputable abbrev weightModule (a : NonInteger) : WeightRep 3 := typical 3 a.1

/-- The integers modulo two, the degrees that are not generic. -/
abbrev integralDegrees : Set (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The simple modules of the generic degrees. -/
abbrev genericModules : ObjectProperty (WeightRep 3) :=
  IsGenericSimple ℂ (hasDegree 3) integralDegrees

/-- The modules `V_a` are generic simple. -/
theorem isGenericSimple_weightModule (a : NonInteger) : genericModules (weightModule a) :=
  isGenericSimple_typical a.2

/-- The sum of dual indices. -/
theorem add_dualIndex {a b : NonInteger} (h : dualIndex a = b) : a.1 + b.1 = 0 := by
  rw [← h]
  exact add_neg_cancel a.1

/-- The isomorphisms of the modules `V_a` with the duals of `V_(-a)`. -/
noncomputable def slTwoData : BasicData dualIndex weightModule where
  involutive a := Subtype.ext (neg_neg a.1)
  w _ b h := (exists_dualIso (add_dualIndex h) b.2).choose
  pairing_eq a b h h' := pairing_eq (add_dualIndex h)
    (exists_dualIso (add_dualIndex h) b.2).choose_spec
    (exists_dualIso (add_dualIndex h') a.2).choose_spec

/-- The isomorphisms take the highest vector to the coefficient of `v₂`. -/
theorem slTwoData_w {a b : NonInteger} (h : dualIndex a = b) :
    (slTwoData.w a b h).hom.hom.1 (vec a.1 0) = lastCoord b.1 :=
  (exists_dualIso (add_dualIndex h) b.2).choose_spec

/-! ### The vectors -/

/-- The vector of the embedding of `V_(-c)` into `V_a ⊗ V_b`. -/
noncomputable def slTwoVec (a b c : NonInteger) :
    𝟙_ (WeightRep 3) ⟶ weightModule a ⊗ (weightModule b ⊗ weightModule c) :=
  Pivotal.ofSplit ((weightModule (dualIndex c))ᘁ : WeightRep 3)
      (exists_split a.1 b.1 (dualIndex c).1).choose ≫
    (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (slTwoData.w c (dualIndex c) rfl).inv))

/-- The vector from any embedding with the chosen highest vector. -/
theorem slTwoVec_eq {a b c c' : NonInteger} (h : dualIndex c = c')
    {s : weightModule c' ⟶ weightModule a ⊗ weightModule b}
    (hs : s.hom.1 (vec c'.1 0) = splitVec a.1 b.1 c'.1) :
    slTwoVec a b c = Pivotal.ofSplit ((weightModule c')ᘁ : WeightRep 3) s ≫
      (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (slTwoData.w c c' h).inv)) := by
  subst h
  rw [slTwoVec, hom_ext_vec ((exists_split a.1 b.1 (dualIndex c).1).choose_spec.trans hs.symm)]

/-- The vector of three indices is not zero exactly when their sum is `-2`, `0` or `2`. -/
theorem slTwoVec_ne_zero_iff (a b c : NonInteger) :
    slTwoVec a b c ≠ 0 ↔ a.1 + b.1 + c.1 ∈ ({-2, 0, 2} : Set ℂ) := by
  obtain ⟨s, hs⟩ := exists_split a.1 b.1 (dualIndex c).1
  rw [slTwoVec_eq rfl hs, Pivotal.ofSplit_comp_ne_zero_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hc : c.1 + (dualIndex c).1 = 0 := add_dualIndex rfl
  constructor
  · intro h
    by_contra! h'
    refine h (hom_ext_vec (hs.trans (splitVec_zero (fun e => h'.2.2 ?_) ?_)))
    · linear_combination hc - e
    · rintro (e | e)
      · exact h'.2.1 (by linear_combination hc - e)
      · exact h'.1 (by linear_combination hc - e)
  · intro h h0
    refine splitVec_ne_zero (a := a.1) (c := (dualIndex c).1) b.2 ?_ (by rw [← hs, h0]; rfl)
    rcases h with h | h | h
    · exact .inr (.inr (by linear_combination hc - h))
    · exact .inr (.inl (by linear_combination hc - h))
    · exact .inl (by linear_combination hc - h)

attribute [local instance] leftDualPairing edgePairing

/-- The vectors correspond under the cyclic isomorphisms. -/
theorem slTwoVec_rotate (a b c : NonInteger) :
    slTwoVec b c a = Pivotal.rotateFirst ((weightModule a)ᘁ : WeightRep 3) (slTwoVec a b c) := by
  obtain ⟨s, hs⟩ := exists_split a.1 b.1 (dualIndex c).1
  obtain ⟨s', hs'⟩ := exists_split b.1 c.1 (dualIndex a).1
  rw [slTwoVec_eq rfl hs, slTwoVec_eq rfl hs']
  have hi := slTwoData.involutive a
  exact (rotateFirst_ofSplit (slTwoData.w a (dualIndex a) rfl) (slTwoData.w (dualIndex a) a hi)
    (slTwoData.w c (dualIndex c) rfl) (slTwoData.pairing_eq (dualIndex a) a hi rfl)
    (rotate_splitVec (add_dualIndex rfl) (add_dualIndex rfl) hs hs' (slTwoData_w hi)
      (slTwoData_w rfl))).symm

/-- The choice of these vectors. They span the multiplicity spaces of the modules of the unrolled
quantum group, as in the published table (`exists_unrolled_iff`). So they depend on the indices, not
on the modules without `H` alone: `V_c` and `V_(c+6)` are isomorphic when `H` is forgotten, but if
`a + b + c = 0`, then the vector of `a`, `b` and `c + 6` is zero, though there are others.

The symbols have the values of that table, with changes to the entries that, as we read them, fail in Lean (`exists_isTable`). Lean
contradicts our formal reading of the table as printed: no function has its values (`not_isPrintedTable`).

See more: gpt-modified-6j-symbols p.19 -/
noncomputable def slTwoChoice : slTwoData.Choice :=
  ⟨slTwoVec, isSymmetrized_atVertices slTwoData slTwoVec_rotate⟩

/-- The vector at a vertex with one edge that points away, as a split. -/
theorem slTwoVec_split {a b c : NonInteger} {s : weightModule c ⟶ weightModule a ⊗ weightModule b}
    (hs : s.hom.1 (vec c.1 0) = splitVec a.1 b.1 c.1) :
    slTwoVec a b (dualIndex c) ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ
      (slTwoData.w (dualIndex c) c (slTwoData.involutive c)).hom)) =
        Pivotal.ofSplit ((weightModule c)ᘁ : WeightRep 3) s := by
  rw [slTwoVec_eq (slTwoData.involutive c) hs, Pivotal.comp_inv_hom, id_tensorHom_id,
    id_tensorHom_id, Category.comp_id]

variable {d : WeightRep 3 → ℂ}

/-- The vector at a vertex with two edges that point away, as a join. -/
theorem exists_slTwoVec_join {a b c : NonInteger}
    (hd : d (weightModule c) = (qBrace 3 (c.1 - 1) * qBrace 3 (c.1 - 2))⁻¹)
    (h : c.1 = a.1 + b.1 ∨ c.1 = a.1 + b.1 + 2) :
    ∃ (s : weightModule c ⟶ weightModule a ⊗ weightModule b)
      (g : weightModule a ⊗ weightModule b ⟶ weightModule c),
      s.hom.1 (vec c.1 0) = standardVec a.1 b.1 c.1 ∧ d (weightModule c) • (s ≫ g) = 𝟙 _ ∧
      slTwoVec c (dualIndex b) (dualIndex a) ≫ (𝟙 _ ⊗ₘ
        ((slTwoData.w (dualIndex b) b (slTwoData.involutive b)).hom ⊗ₘ
          (slTwoData.w (dualIndex a) a (slTwoData.involutive a)).hom)) =
        Pivotal.ofJoin ((weightModule a)ᘁ : WeightRep 3) ((weightModule b)ᘁ : WeightRep 3) g := by
  obtain ⟨s, hs⟩ := exists_split a.1 b.1 c.1
  obtain ⟨t, ht⟩ := exists_split c.1 (dualIndex b).1 a.1
  rw [splitVec_standard h] at hs
  refine ⟨s, t ▷ weightModule b ≫ (α_ _ _ _).hom ≫ weightModule c ◁
    ((slTwoData.w (dualIndex b) b (slTwoData.involutive b)).hom ▷ weightModule b ≫
      ε_ (weightModule b) ((weightModule b)ᘁ : WeightRep 3)) ≫ (ρ_ (weightModule c)).hom, hs, ?_,
        ?_⟩
  · refine hom_ext_vec ?_
    have h1 : qBrace 3 (c.1 + 1) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero c.2 1
    have h2 : qBrace 3 (c.1 + 2) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero c.2 2
    have e := lower_splitVec (neg_add_cancel b.1) h ht (slTwoData_w (slTwoData.involutive b))
    rw [← hs] at e
    refine (congrArg (d (weightModule c) • ·) e).trans ?_
    rw [hd, qBrace_sub_one, qBrace_sub_two, smul_smul, neg_mul_neg, mul_comm (qBrace 3 (c.1 + 2)),
      inv_mul_cancel₀ (mul_ne_zero h1 h2), one_smul]
    rfl
  · rw [slTwoVec_eq (slTwoData.involutive a) ht, Pivotal.comp_inv_hom,
      ← Pivotal.ofSplit_comp_eq_ofJoin]

/-! ### Functions of six indices -/

/-- A function of six indices, as the modified 6j-symbols of the modules `V_a` are. -/
abbrev SixIndexFunction : Type :=
  NonInteger → NonInteger → NonInteger → NonInteger → NonInteger → NonInteger → ℂ

/-- The function has the symmetries of an oriented tetrahedron. -/
def IsTetrahedral (S : SixIndexFunction) : Prop :=
  ∀ i j k l m n, S i j k l m n = S j (dualIndex k) (dualIndex i) m n l ∧
    S i j k l m n = S k l m (dualIndex n) i (dualIndex j)

/-- The orthonormality relation `d(k) ∑ₙ d(n) S(i,j,k,l,m,n) S(k,j*,i,n,m,l) = 1` for `k = i + j`
and `m = i + j + l + 2`, where the sum has the two terms `n = j + l` and `n = j + l + 2`. -/
def IsOrthonormal (d : NonInteger → ℂ) (S : SixIndexFunction) : Prop :=
  ∀ i j k l m n n' : NonInteger, (k : ℂ) = i + j → (m : ℂ) = i + j + l + 2 → (n : ℂ) = j + l →
    (n' : ℂ) = j + l + 2 → d k * (d n * S i j k l m n * S k (dualIndex j) i n m l +
      d n' * S i j k l m n' * S k (dualIndex j) i n' m l) = 1

/-! ### The values -/

section Values

variable (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
  (hd : ∀ c : ℂ, (∀ z : ℤ, c ≠ z) → d (typical 3 c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹)
  {i j k l m n : NonInteger}

include hC

/-- The modified 6j-symbols possess the symmetries of an oriented tetrahedron. -/
theorem isTetrahedral_symbol {D : BasicData dualIndex weightModule} (x : D.Choice) :
    IsTetrahedral (x.symbol ℂ genericModules d) := fun i j k l m n =>
  have h := x.symbol_symm hC isGenericSimple_weightModule i j k l m n
  ⟨h.1.symm, h.2.symm⟩

/-- The symbol is zero when one of the four vectors is. -/
theorem slTwoChoice_symbol_zero (h : ¬((i + j - k : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
    (k + l - m : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧ (n - l - j : ℂ) ∈ ({-2, 0, 2} : Set ℂ) ∧
    (m - n - i : ℂ) ∈ ({-2, 0, 2} : Set ℂ))) :
    slTwoChoice.symbol ℂ genericModules d i j k l m n = 0 := by
  refine slTwoChoice.symbol_eq_zero hC isGenericSimple_weightModule ?_
  by_contra! h'
  have e : ∀ a b c, slTwoChoice.vec a b c ≠ 0 → a.1 + b.1 + c.1 ∈ ({-2, 0, 2} : Set ℂ) :=
    fun a b c => (slTwoVec_ne_zero_iff a b c).1
  refine h ⟨?_, ?_, ?_, ?_⟩
  · convert e _ _ _ h'.2.2.2 using 1
    change _ = j.1 + -k.1 + i.1
    ring
  · convert e _ _ _ h'.2.1 using 1
    change _ = -m.1 + k.1 + l.1
    ring
  · convert e _ _ _ h'.1 using 1
    change _ = -l.1 + -j.1 + n.1
    ring
  · convert e _ _ _ h'.2.2.1 using 1
    change _ = -n.1 + -i.1 + m.1
    ring

include hd

/-- The symbol is the value at standard vectors. -/
theorem slTwoChoice_symbol_eq {v : ℂ} (hijk : k.1 = i.1 + j.1 ∨ k.1 = i.1 + j.1 + 2)
    (hklm : m.1 = k.1 + l.1 ∨ m.1 = k.1 + l.1 + 2) (hjln : n.1 = j.1 + l.1 ∨ n.1 = j.1 + l.1 + 2)
    (hinm : m.1 = i.1 + n.1 ∨ m.1 = i.1 + n.1 + 2)
    (h : ∀ x, IsStandard d i.1 j.1 k.1 l.1 m.1 n.1 x → (recoupling (typical 3 i.1) (typical 3 j.1)
      (typical 3 k.1) (typical 3 l.1) (typical 3 m.1) (typical 3 n.1)).modifiedSixJ ℂ
        genericModules d x = v) :
    slTwoChoice.symbol ℂ genericModules d i j k l m n = v := by
  obtain ⟨s₀, h₀⟩ := exists_split k.1 l.1 m.1
  obtain ⟨s₁, h₁⟩ := exists_split i.1 j.1 k.1
  obtain ⟨s₂, g₂, h₂, hg₂, e₂⟩ := exists_slTwoVec_join (hd m.1 m.2) hinm
  obtain ⟨s₃, g₃, h₃, hg₃, e₃⟩ := exists_slTwoVec_join (hd n.1 n.2) hjln
  obtain ⟨x, hs, x₀, x₁, x₂, x₃, hv⟩ := exists_recoupling_vectors (𝕜 := ℂ) slTwoData
    (isSymmetrized_atVertices slTwoData slTwoVec_rotate _) (slTwoVec_split h₀) (slTwoVec_split h₁)
    e₂ e₃
  have hx : IsStandard d i.1 j.1 k.1 l.1 m.1 n.1 x :=
    ⟨hs, ⟨s₀, h₀.trans (splitVec_standard hklm), x₀⟩, ⟨s₁, h₁.trans (splitVec_standard hijk), x₁⟩,
      ⟨s₂, g₂, h₂, hg₂, x₂⟩, ⟨s₃, g₃, h₃, hg₃, x₃⟩⟩
  exact (slTwoChoice.symbol_eq_recoupling hC isGenericSimple_weightModule i j k l m n).trans
    ((hv _ d).symm.trans (h x hx))

end Values

/-! ### The orthonormality relation -/

/-- The product `{a} {b}` as a sum of powers of `q`. -/
theorem qBrace_mul_qBrace {r : ℕ} (a b : ℂ) : qBrace r a * qBrace r b =
    qPow r (a + b) + qPow r (-(a + b)) - qPow r (a - b) - qPow r (b - a) := by
  rw [qBrace, qBrace, sub_mul, mul_sub, mul_sub, qPow_mul_qPow, qPow_mul_qPow, qPow_mul_qPow,
    qPow_mul_qPow]
  ring_nf

/-- `{i+2} {l+2} + {j+2} {i+j+l} = {j+l+1} {i+j+1}` at `q = exp (π i / 3)`. -/
theorem qBrace_mul_add_qBrace_mul (i j l : ℂ) :
    qBrace 3 (i + 2) * qBrace 3 (l + 2) + qBrace 3 (j + 2) * qBrace 3 (i + j + l) =
      qBrace 3 (j + l + 1) * qBrace 3 (i + j + 1) := by
  have h3 : qPow 3 3 = -1 := by exact_mod_cast qPow_cast_self (r := 3) three_ne_zero
  have h6 : ∀ x : ℂ, qPow 3 (x + 6) = qPow 3 x := fun x => by
    rw [show x + 6 = x + 3 + 3 by ring, ← qPow_mul_qPow, ← qPow_mul_qPow, h3]
    ring
  have e₁ := h6 (i + l - 2)
  have e₂ := h6 (-(i + l + 4))
  rw [qBrace_mul_qBrace, qBrace_mul_qBrace, qBrace_mul_qBrace]
  ring_nf at e₁ e₂ ⊢
  linear_combination e₁ - e₂

/-- The symbols satisfy the orthonormality relation. -/
theorem isOrthonormal_slTwoChoice (hC : IsAmbidextrousSpherical ℂ (hasDegree 3) integralDegrees d)
    (hd : ∀ c : ℂ, (∀ z : ℤ, c ≠ z) → d (typical 3 c) = (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) :
    IsOrthonormal (fun c => d (weightModule c)) (slTwoChoice.symbol ℂ genericModules d) := by
  intro i j k l m n n' hk hm hn hn'
  have hs := isTetrahedral_symbol hC slTwoChoice
  have top_mid {i j k l m n : NonInteger} (hk : (k : ℂ) = i + j) (hl : (l : ℂ) = n - j)
      (hm : (m : ℂ) = n + i + 2) : slTwoChoice.symbol ℂ genericModules d i j k l m n =
        qBrace 3 (i + 2) * qBrace 3 (n + 2) :=
    slTwoChoice_symbol_eq hC hd (.inl hk)
      (.inr (by rw [hk, hl, hm]; ring)) (.inl (by rw [hl]; ring)) (.inr (by rw [hm]; ring))
        fun _ hx => hx.modifiedSixJ_top_mid (isGenericSimple_typical m.2) m.2 n.2 (hd n.1 n.2) hk hl
          hm
  have mid_top {i j k l m n : NonInteger} (hk : (k : ℂ) = i + j) (hl : (l : ℂ) = n - j - 2)
      (hm : (m : ℂ) = n + i) : slTwoChoice.symbol ℂ genericModules d i j k l m n =
        qBrace 3 (j + 2) * qBrace 3 (n + 1) :=
    slTwoChoice_symbol_eq hC hd (.inl hk)
      (.inr (by rw [hk, hl, hm]; ring)) (.inr (by rw [hl]; ring)) (.inl (by rw [hm]; ring))
        fun _ hx => hx.modifiedSixJ_mid_top (isGenericSimple_typical m.2) m.2 n.2 (hd n.1 n.2) hk hl
          hm
  have inv := slTwoData.involutive
  have e : slTwoChoice.symbol ℂ genericModules d k (dualIndex j) i n' m l =
      slTwoChoice.symbol ℂ genericModules d (dualIndex m) i (dualIndex n') j (dualIndex l) k := by
    rw [(hs k (dualIndex j) i n' m l).2, inv j, (hs i n' m (dualIndex l) k j).1,
      (hs n' (dualIndex m) (dualIndex i) k j (dualIndex l)).1, inv i]
  have hj : ((dualIndex j : NonInteger) : ℂ) = -j := rfl
  have hl : ((dualIndex l : NonInteger) : ℂ) = -l := rfl
  have hm' : ((dualIndex m : NonInteger) : ℂ) = -m := rfl
  have hn'' : ((dualIndex n' : NonInteger) : ℂ) = -n' := rfl
  rw [e, top_mid hk (by rw [hn]; ring) (by rw [hm, hn]; ring),
    top_mid (by rw [hj, hk]; ring) (by rw [hj, hn]; ring)
      (by rw [hm, hk]; ring),
    mid_top hk (by rw [hn']; ring) (by rw [hm, hn']; ring),
    top_mid (by rw [hm', hn'', hm, hn']; ring) (by rw [hk]; ring)
      (by rw [hl, hm', hk, hm]; ring), hm']
  beta_reduce
  rw [hd k k.2, hd n n.2, hd n' n'.2]
  have k₁ : qBrace 3 (k + 1 : ℂ) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero k.2 1
  have k₂ : qBrace 3 (k + 2 : ℂ) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero k.2 2
  have n₁ : qBrace 3 (n + 1 : ℂ) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero n.2 1
  have n₂ : qBrace 3 (n + 2 : ℂ) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero n.2 2
  have n₃ : qBrace 3 (n' + 1 : ℂ) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero n'.2 1
  have h3 : ∀ x : ℂ, qBrace 3 (x + 3) = -qBrace 3 x := fun x => by
    exact_mod_cast qBrace_add_cast_self x (r := 3) three_ne_zero
  have e₁ : qBrace 3 (n' + 2 : ℂ) = -qBrace 3 (n + 1 : ℂ) := by
    rw [← h3, hn, hn']
    ring_nf
  have e₂ : qBrace 3 (-m + 2 : ℂ) = -qBrace 3 (i + j + l : ℂ) := by
    rw [hm, qBrace, qBrace]
    ring_nf
  simp only [qBrace_sub_one, qBrace_sub_two, e₁, e₂]
  field_simp
  rw [qBrace_mul_add_qBrace_mul, hn, hk, mul_comm]

end FurtherTheory.PublishedSixJ
