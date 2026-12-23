/-
The modular data of the centres of inflated twisted groups of order pq.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.CenterTraces
import Canon.Lemmas.TensorCat.MignardSchauenburg.Labels
import Canon.Lemmas.TensorCat.MignardSchauenburg.Objects
import Canon.TensorCat.SameModularData

/-!
# The modular data of the twisted doubles of a group of order `pq`

For a frame `F` of `G` with `p` odd and `s` prime to `p`, the simple objects of the centre of the
graded vector spaces twisted by `inflCocycle F.proj (s ^ 2)` are labelled by the residues modulo
`p ^ 2` and the orbits of non-zero pairs modulo `q` (`Frame.labelEquiv`).  In these labels the
twists (`Frame.twistScalar_labelClass`) and the S-matrix (`Frame.sMatrix_labelClass`) do not
depend on `s`: this is the Galois symmetry behind the theorem of Mignard and Schauenburg.

* `Frame.haveSameModularData`: two such centres have the same modular data.
* `Frame.exists_iso_pObj_or_jObj`: every simple object lies in one of the two families.
* `Frame.card_simpleClass`: the number of simple objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace MignardSchauenburg

open groupCohomology DrinfeldCenter VecG

namespace Frame

variable {G : Type} [Group G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (F : Frame G p q)

/-- The labels of the simple objects. -/
abbrev Label : Type :=
  ZMod (p ^ 2) ⊕ PairOrbit F.pow_eq_one

/-- The twist in terms of labels. -/
def labelTwist : F.Label → ℂ
  | .inl K => (rootChar (p ^ 2) (K ^ 2) : ℂ)
  | .inr o => (rootChar q (o.rep.1.1 * o.rep.1.2) : ℂ)

/-- Whether a residue modulo `p ^ 2` lies in the sector `0`. -/
def IsSectorZero (K : ZMod (p ^ 2)) : Prop :=
  ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) K = 0

open scoped Classical in
/-- The S-matrix in terms of labels. -/
def labelS : F.Label → F.Label → ℂ
  | .inl K, .inl L =>
    (if IsSectorZero K ∧ IsSectorZero L then 1 else (q : ℂ)) * (rootChar (p ^ 2) (2 * K * L) : ℂ)
  | .inl K, .inr _ => if IsSectorZero K then (p : ℂ) else 0
  | .inr _, .inl L => if IsSectorZero L then (p : ℂ) else 0
  | .inr o, .inr o' =>
    ∑ i : ZMod p, ∑ j : ZMod p,
      (F.jSector o.rep.1.1 o.rep.1.2).N ((F.jSector o'.rep.1.1 o'.rep.1.2).deg j) i i *
        (F.jSector o'.rep.1.1 o'.rep.1.2).N ((F.jSector o.rep.1.1 o.rep.1.2).deg i) j j

section Pairings

variable (u : ℕ)

/-- The diagonal entries of the matrices at lines of an object of the first family. -/
theorem centerLineMat_pObj_diag (k m : ZMod p) (g : G) (i : F.PIdx k) :
    centerLineMat (F.pObj u k m) g i i =
      if F.pMove k g i = i then
        ((rootChar (p ^ 2) ((u * (k.val * (F.coord g).2.val) : ℕ) : ZMod (p ^ 2)) *
          rootChar p (m * (F.coord g).2) : ℂˣ) : ℂ)
      else 0 := by
  refine (Sector.centerLineMat_obj (F.pSector k m) u g i i).trans ?_
  rw [pSector_N_apply, Sector.phase, toAdd_proj]
  split_ifs <;> simp

/-- The diagonal entries of the matrices at lines of an object of the second family. -/
theorem centerLineMat_jObj_diag (x y : ZMod q) (g : G) (i : ZMod p) :
    centerLineMat (F.jObj u x y) g i i = (F.jSector x y).N g i i := by
  refine (Sector.centerLineMat_obj (F.jSector x y) u g i i).trans ?_
  rw [Sector.phase_zero, Units.val_one, one_mul]

omit [Fact q.Prime] in
/-- The S-pairing of two central objects is symmetric. -/
theorem endScalar_sPairing_comm (X Y : DrinfeldCenter (VecG ℂ (inflCocycle F.proj u))) :
    endScalar ℂ (sPairing (centerTwist ℂ _) X Y) =
      endScalar ℂ (sPairing (centerTwist ℂ _) Y X) := by
  rw [endScalar_sPairing_center, endScalar_sPairing_center, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The number of basis vectors fixed both ways in the pairing of two objects of the first
family. -/
theorem sum_sum_pMove_fixed (k l : ZMod p) :
    (∑ i : F.PIdx k, ∑ y : F.PIdx l,
      if F.pMove k (F.elem y.1 l) i = i then
        (if F.pMove l (F.elem i.1 k) y = y then (1 : ℂ) else 0) else 0) =
      if k = 0 ∧ l = 0 then 1 else (q : ℂ) := by
  have hiff : ∀ (k l : ZMod p) (i : F.PIdx k) (y : F.PIdx l),
      F.pMove k (F.elem y.1 l) i = i ↔
        ((F.act k : ZMod q) - 1) * y.1 = ((F.act l : ZMod q) - 1) * i.1 := by
    intro k l i y
    rw [Subtype.ext_iff]
    simp only [pMove, coord_elem]
    have h := F.act_neg_mul l
    constructor <;> intro e
    · linear_combination (F.act l : ZMod q) * e -
        (i.1 + ((F.act k : ZMod q) - 1) * y.1) * h
    · linear_combination (F.act (-l) : ZMod q) * e + i.1 * h
  have hboth : ∀ (i : F.PIdx k) (y : F.PIdx l),
      F.pMove l (F.elem i.1 k) y = y ↔ F.pMove k (F.elem y.1 l) i = i :=
    fun i y => by rw [hiff, hiff]; exact eq_comm
  simp only [hboth, ← ite_and, and_self]
  by_cases hk : k = 0
  · subst hk
    have hall : ∀ (i : F.PIdx 0) (y : F.PIdx l), F.pMove 0 (F.elem y.1 l) i = i :=
      fun i y => Subsingleton.elim _ _
    simp only [hall, if_true, Finset.sum_const, Finset.card_univ, card_pIdx_zero, one_nsmul,
      true_and]
    rw [nsmul_one]
    by_cases hl : l = 0
    · subst hl
      rw [F.card_pIdx_zero, if_pos rfl, Nat.cast_one]
    · rw [F.card_pIdx hl, if_neg hl]
  · rw [if_neg fun h => hk h.1]
    have hne : ((F.act k : ZMod q) - 1) ≠ 0 := sub_ne_zero.2 (F.act_ne_one hk)
    have hone : ∀ i : F.PIdx k,
        (∑ y : F.PIdx l, if F.pMove k (F.elem y.1 l) i = i then (1 : ℂ) else 0) = 1 := by
      intro i
      let y₀ : F.PIdx l := ⟨((F.act l : ZMod q) - 1) * i.1 / ((F.act k : ZMod q) - 1),
        fun hl => by subst hl; simp⟩
      rw [Fintype.sum_eq_single y₀]
      · rw [if_pos ((hiff k l i y₀).2 (mul_div_cancel₀ _ hne))]
      · intro y hy
        rw [if_neg]
        intro h
        exact hy (Subtype.ext (eq_div_of_mul_eq hne (((hiff k l i y).1 h).symm ▸ mul_comm _ _)))
    simp only [hone, Finset.sum_const, Finset.card_univ, F.card_pIdx hk, nsmul_one]

/-- The pairing of two objects of the first family. -/
theorem sPairing_pObj_pObj (k m l m' : ZMod p) :
    endScalar ℂ (sPairing (centerTwist ℂ _) (F.pObj u k m) (F.pObj u l m')) =
      (if k = 0 ∧ l = 0 then 1 else (q : ℂ)) *
        ((rootChar (p ^ 2) ((2 * u * k.val * l.val : ℕ) : ZMod (p ^ 2)) *
          rootChar p (m * l + m' * k) : ℂˣ) : ℂ) := by
  rw [endScalar_sPairing_center, ← sum_sum_pMove_fixed F k l, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine (congrArg₂ (· * ·) (F.centerLineMat_pObj_diag u k m (F.elem y.1 l) i)
    (F.centerLineMat_pObj_diag u l m' (F.elem i.1 k) y)).trans ?_
  simp only [coord_elem]
  split_ifs
  · have he : ((2 * u * k.val * l.val : ℕ) : ZMod (p ^ 2)) =
        ((u * (k.val * l.val) : ℕ) : ZMod (p ^ 2)) +
          ((u * (l.val * k.val) : ℕ) : ZMod (p ^ 2)) := by
      push_cast
      ring
    rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, one_mul, ← Units.val_mul]
    exact congrArg Units.val (mul_mul_mul_comm _ _ _ _)
  all_goals ring

/-- The pairing of an object of the first family with one of the second. -/
theorem sPairing_pObj_jObj (k m : ZMod p) (x y : ZMod q) :
    endScalar ℂ (sPairing (centerTwist ℂ _) (F.pObj u k m) (F.jObj u x y)) =
      if k = 0 then (p : ℂ) else 0 := by
  rw [endScalar_sPairing_center]
  have hterm : ∀ (i : F.PIdx k) (j : ZMod p),
      centerLineMat (F.pObj u k m) (centerDeg (F.jObj u x y) j) i i *
        centerLineMat (F.jObj u x y) (centerDeg (F.pObj u k m) i) j j =
      if k = 0 then 1 else 0 := by
    intro i j
    refine (congrArg₂ (· * ·) (F.centerLineMat_pObj_diag u k m (F.elem (F.act j * x) 0) i)
      (F.centerLineMat_jObj_diag u x y (F.elem i.1 k) j)).trans ?_
    rw [jSector_N_apply, coord_elem, coord_elem]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos (Subsingleton.elim _ _), if_pos (sub_zero j), i.2 rfl, if_pos rfl]
      simp
    · rw [if_neg (c := j - k = j) fun h => hk (sub_eq_self.1 h), if_neg hk, mul_zero]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j).trans ?_
  by_cases hk : k = 0
  · subst hk
    simp only [if_true]
    change ∑ _i : F.PIdx 0, ∑ _j : ZMod p, (1 : ℂ) = p
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      F.card_pIdx_zero, ZMod.card, one_nsmul, nsmul_one]
  · exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg hk).trans
      (if_neg hk).symm

/-- The pairing of two objects of the second family does not depend on `u`. -/
theorem sPairing_jObj_jObj (x y x' y' : ZMod q) :
    endScalar ℂ (sPairing (centerTwist ℂ _) (F.jObj u x y) (F.jObj u x' y')) =
      ∑ i : ZMod p, ∑ j : ZMod p, (F.jSector x y).N ((F.jSector x' y').deg j) i i *
        (F.jSector x' y').N ((F.jSector x y).deg i) j j := by
  rw [endScalar_sPairing_center]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg₂ (· * ·) (F.centerLineMat_jObj_diag u x y _ i)
    (F.centerLineMat_jObj_diag u x' y' _ j)

variable [Finite G]

omit [Fact q.Prime] in
/-- The centre of a twisted group is a fusion category. -/
theorem isFusion_center : IsFusion ℂ (DrinfeldCenter (VecG ℂ (inflCocycle F.proj u))) :=
  (isModular_pivotalTwist_drinfeldCenter ℂ (inflCocycle F.proj u)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')).1.1

/-- The twist of an object of the first family. -/
theorem twistScalar_pObj (k m : ZMod p) :
    twistScalar ℂ (centerTwist ℂ _) (F.pObj u k m) =
      ((rootChar (p ^ 2) ((u * k.val * k.val : ℕ) : ZMod (p ^ 2)) *
        rootChar p (m * k) : ℂˣ) : ℂ) := by
  have := F.simple_pObj u k m
  have := F.isFusion_center u
  refine twistScalar_eq_of_diag (IsLocallyFinite.bijective_algebraMap_end ℂ (F.pObj u k m))
    (⟨0, fun _ => rfl⟩ : F.PIdx k) fun i => ?_
  refine (F.centerLineMat_pObj_diag u k m (F.elem i.1 k) i).trans ?_
  rw [if_pos ?_]
  · simp only [coord_elem, mul_assoc]
  · refine Subtype.ext ?_
    simp only [pMove, coord_elem]
    linear_combination i.1 * F.act_neg_mul k

/-- The twist of an object of the second family. -/
theorem twistScalar_jObj {x y : ZMod q} (hxy : (x, y) ≠ 0) :
    twistScalar ℂ (centerTwist ℂ _) (F.jObj u x y) = (rootChar q (x * y) : ℂ) := by
  have := F.simple_jObj u hxy
  have := F.isFusion_center u
  refine twistScalar_eq_of_diag (IsLocallyFinite.bijective_algebraMap_end ℂ (F.jObj u x y))
    (0 : ZMod p) fun (i : ZMod p) => ?_
  refine (F.centerLineMat_jObj_diag u x y (F.elem (F.act i * x) 0) i).trans ?_
  rw [jSector_N_apply, coord_elem, if_pos (sub_zero i)]
  congr 2
  linear_combination x * y * F.act_neg_mul i

end Pairings

variable [Finite G] (hp2 : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0)

/-- The sector and exponent of a residue modulo `p ^ 2`. -/
def sectorOf (K : ZMod (p ^ 2)) : ZMod p × ZMod p :=
  (sectorLabelEquiv hp2 hs).symm K

omit [Finite G] in
/-- The label of the sector and exponent of a residue is the residue. -/
theorem sectorLabel_sectorOf (K : ZMod (p ^ 2)) : sectorLabel s (sectorOf hp2 hs K) = K :=
  (sectorLabelEquiv hp2 hs).apply_symm_apply K

omit [Finite G] in
/-- A residue is in the sector `0` exactly when its sector is `0`. -/
theorem isSectorZero_iff (K : ZMod (p ^ 2)) : IsSectorZero K ↔ (sectorOf hp2 hs K).1 = 0 := by
  rw [IsSectorZero, ← castHom_sectorLabel_eq_zero_iff hs (sectorOf hp2 hs K),
    sectorLabel_sectorOf]

/-- The object of a label. -/
def labelObj : F.Label → DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2)))
  | .inl K => F.pObj (s ^ 2) (sectorOf hp2 hs K).1 (sectorOf hp2 hs K).2
  | .inr o => F.jObj (s ^ 2) o.rep.1.1 o.rep.1.2

/-- The objects of the labels are simple. -/
theorem simple_labelObj : ∀ a, Simple (F.labelObj hp2 hs a)
  | .inl _ => F.simple_pObj _ _ _
  | .inr o => F.simple_jObj _ o.rep.2

omit [Finite G] in
/-- Different labels have non-isomorphic objects. -/
theorem eq_of_labelObj_iso :
    ∀ a b, Nonempty (F.labelObj hp2 hs a ≅ F.labelObj hp2 hs b) → a = b
  | .inl K, .inl L, ⟨e⟩ => by
    by_contra h
    exact (Sector.isEmpty_iso (fun _ hA => F.pSector_intertwiner_eq_zero (fun h' =>
      h (congrArg Sum.inl ((sectorLabelEquiv hp2 hs).symm.injective h'))) hA) _).false e
  | .inl _, .inr o, ⟨e⟩ =>
    ((Sector.isEmpty_iso (fun _ hA => F.pSector_jSector_intertwiner_eq_zero o.rep.2 hA) _).false
      e).elim
  | .inr o, .inl _, ⟨e⟩ =>
    ((Sector.isEmpty_iso (fun _ hA => F.pSector_jSector_intertwiner_eq_zero o.rep.2 hA) _).false
      e.symm).elim
  | .inr o, .inr o', ⟨e⟩ => by
    by_contra h
    refine (Sector.isEmpty_iso (fun _ hA => F.jSector_intertwiner_eq_zero ?_ hA) _).false e
    intro t h₁ h₂
    refine h (congrArg Sum.inr (PairOrbit.eq_of_pairMove F.pow_eq_one (t := t) ?_))
    rw [AddChar.map_neg_eq_inv, act_apply] at h₂
    exact Subtype.ext (Prod.ext h₁.symm h₂.symm)

omit [Fact p.Prime] [Fact q.Prime] [Finite G] in
include F in
/-- The order of `G`. -/
theorem natCard_eq : Nat.card G = q * p := by
  rw [Nat.card_congr F.coord, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

omit [Finite G] in
/-- The squared dimensions of the labels add up to the square of the order of `G`. -/
theorem sum_card_sq : ∑ a : F.Label, Fintype.card (centerι (F.labelObj hp2 hs a)) ^ 2 =
    Nat.card G ^ 2 := by
  rw [Fintype.sum_sum_type, natCard_eq F]
  have hP : ∑ K : ZMod (p ^ 2), Fintype.card (centerι (F.labelObj hp2 hs (.inl K))) ^ 2 =
      ∑ km : ZMod p × ZMod p, Fintype.card (F.PIdx km.1) ^ 2 :=
    Fintype.sum_equiv (sectorLabelEquiv hp2 hs).symm _ _ fun _ => rfl
  have hJ : ∀ o : PairOrbit F.pow_eq_one,
      Fintype.card (centerι (F.labelObj hp2 hs (.inr o))) = p := fun _ => ZMod.card p
  have hk : ∑ k : ZMod p, Fintype.card (F.PIdx k) ^ 2 + q ^ 2 = 1 + p * q ^ 2 := by
    rw [Fintype.sum_eq_add_sum_compl 0, F.card_pIdx_zero,
      Finset.sum_congr rfl fun k hk => by rw [F.card_pIdx (Finset.mem_compl.1 hk ∘
        Finset.mem_singleton.2)], Finset.sum_const, Finset.card_compl, Finset.card_singleton,
      ZMod.card, smul_eq_mul, one_pow, add_assoc, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hJ' : ∑ o : PairOrbit F.pow_eq_one,
      Fintype.card (centerι (F.labelObj hp2 hs (.inr o))) ^ 2 =
        Fintype.card (PairOrbit F.pow_eq_one) * p ^ 2 := by
    rw [Fintype.sum_congr _ (fun _ => p ^ 2) fun o => by rw [hJ o], Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hP' : ∑ km : ZMod p × ZMod p, Fintype.card (F.PIdx km.1) ^ 2 =
      p * ∑ k : ZMod p, Fintype.card (F.PIdx k) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_const (Fintype.card (F.PIdx k) ^ 2)).trans
      (by rw [Finset.card_univ, ZMod.card, smul_eq_mul])
  rw [hP, hP', hJ']
  have hO := card_pairOrbit_mul F.pow_eq_one F.ne_one
  nlinarith [congrArg (p * ·) hk, congrArg (p * ·) hO]

/-- The classes of simple objects correspond to the labels. -/
def labelEquiv : F.Label ≃ SimpleClass (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2)))) :=
  Equiv.ofBijective _ (bijective_simpleClass_mk (F.labelObj hp2 hs) (F.simple_labelObj hp2 hs)
    (F.eq_of_labelObj_iso hp2 hs) (F.sum_card_sq hp2 hs))

/-- The chosen object of the class of a label is isomorphic to the object of the label. -/
theorem nonempty_out_labelEquiv_iso (a : F.Label) :
    Nonempty ((F.labelEquiv hp2 hs a).out ≅ F.labelObj hp2 hs a) :=
  @SimpleClass.nonempty_out_mk_iso _ _ _ _ (F.simple_labelObj hp2 hs a)

/-- The twist of the class of a label does not depend on `s`. -/
theorem twistScalar_labelClass (a : F.Label) :
    twistScalar ℂ (centerTwist ℂ _) (F.labelEquiv hp2 hs a).out = F.labelTwist a := by
  rw [twistScalar_eq_of_iso ℂ _ (F.nonempty_out_labelEquiv_iso hp2 hs a).some]
  cases a with
  | inl K =>
    rw [labelObj, twistScalar_pObj, rootChar_sectorLabel_sq hp2 hs, sectorLabel_sectorOf]
    rfl
  | inr o => exact F.twistScalar_jObj _ o.rep.2

/-- The S-matrix at the classes of two labels does not depend on `s`. -/
theorem sMatrix_labelClass (a b : F.Label) :
    sMatrix ℂ (centerTwist ℂ _) (F.labelEquiv hp2 hs a) (F.labelEquiv hp2 hs b) =
      F.labelS a b := by
  have hab : sMatrix ℂ (centerTwist ℂ _) (F.labelEquiv hp2 hs a) (F.labelEquiv hp2 hs b) =
      endScalar ℂ (sPairing (centerTwist ℂ _) (F.labelObj hp2 hs a) (F.labelObj hp2 hs b)) :=
    haveI := F.simple_labelObj hp2 hs a
    haveI := F.simple_labelObj hp2 hs b
    sMatrix_mk_mk ℂ _ (F.labelObj hp2 hs a) (F.labelObj hp2 hs b)
  rw [hab]
  rcases a with K | o <;> rcases b with L | o' <;> simp only [labelObj, labelS]
  · rw [sPairing_pObj_pObj, rootChar_two_mul_sectorLabel hp2 hs,
      sectorLabel_sectorOf, sectorLabel_sectorOf]
    simp only [isSectorZero_iff hp2 hs]
  · rw [sPairing_pObj_jObj]
    simp only [isSectorZero_iff hp2 hs]
  · rw [endScalar_sPairing_comm, sPairing_pObj_jObj]
    simp only [isSectorZero_iff hp2 hs]
  · exact F.sPairing_jObj_jObj _ _ _ _ _

include hp2 hs in
/-- The number of classes of simple objects. -/
theorem card_simpleClass :
    Nat.card (SimpleClass (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2))))) * p + 1 =
      p ^ 3 + q ^ 2 := by
  rw [← Nat.card_congr (F.labelEquiv hp2 hs), Nat.card_eq_fintype_card, Fintype.card_sum,
    ZMod.card, add_mul, add_assoc, card_pairOrbit_mul F.pow_eq_one F.ne_one, ← pow_succ]

include hp2 hs in
/-- Every simple object is isomorphic to one of the two families. -/
theorem exists_iso_pObj_or_jObj (X : DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2))))
    [Simple X] :
    (∃ k m, Nonempty (X ≅ F.pObj (s ^ 2) k m)) ∨
      ∃ x y, (x, y) ≠ 0 ∧ Nonempty (X ≅ F.jObj (s ^ 2) x y) := by
  obtain ⟨a, ha⟩ := (F.labelEquiv hp2 hs).surjective (SimpleClass.mk X)
  obtain ⟨e₁⟩ := F.nonempty_out_labelEquiv_iso hp2 hs a
  rw [ha] at e₁
  obtain ⟨e₂⟩ := SimpleClass.nonempty_out_mk_iso X
  cases a with
  | inl K => exact Or.inl ⟨_, _, ⟨e₂.symm ≪≫ e₁⟩⟩
  | inr o => exact Or.inr ⟨o.rep.1.1, o.rep.1.2, o.rep.2, ⟨e₂.symm ≪≫ e₁⟩⟩

include hp2 hs in
/-- The centres twisted by the squares of two numbers prime to `p` have the same modular data. -/
theorem haveSameModularData {t : ℕ} (ht : (t : ZMod p) ≠ 0) :
    HaveSameModularData ℂ (centerTwist ℂ (inflCocycle F.proj (s ^ 2)))
      (centerTwist ℂ (inflCocycle F.proj (t ^ 2))) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨(VecG.isModular_pivotalTwist_drinfeldCenter ℂ _ hG).1,
    (VecG.isModular_pivotalTwist_drinfeldCenter ℂ _ hG).1,
    (F.labelEquiv hp2 hs).symm.trans (F.labelEquiv hp2 ht), fun a b => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := (F.labelEquiv hp2 hs).surjective a
    obtain ⟨b, rfl⟩ := (F.labelEquiv hp2 hs).surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, sMatrix_labelClass]
  · obtain ⟨a, rfl⟩ := (F.labelEquiv hp2 hs).surjective a
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, twistScalar_labelClass]

end Frame

end MignardSchauenburg

end TensorCat
