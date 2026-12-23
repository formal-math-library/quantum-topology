import Canon.Models.FoundationalLemmas.RegularBimodule.PairsSection
import Canon.Models.FoundationalLemmas.RegularBimoduleMonoid
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

/-!
# A one-sided module over the pairs of a monoid is not its regular bimodule

For a monoid `W` there is a left module over the algebra of pairs of its regular bimodule, with
the same families, in which a pair `(a, b)` sends `m` to `a * m`: the second factor does not act.
If a multiplication from both sides determines its two factors, as in the permutations of three
points, the pairs of every regular bimodule act faithfully, so this module is not regular.

## Main results

* `FoundationalLemmas.RegularBimodule.oneSidedFamily`: the one-sided functor on the doubles.
* `FoundationalLemmas.RegularBimodule.not_isRegularBimodule_oneSided`: it gives no regular
  bimodule.
* `FoundationalLemmas.RegularBimodule.exists_oneSided_not_regular`: the module at the
  permutations of three points.
-/

namespace FoundationalLemmas.RegularBimodule

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

/-- The number of a cell of a double is less than the number of its intervals. -/
theorem doubledCells_lt (x : (DeltaN.{1} 1)ᵒᵖ) (i : Fin (doubledCells.obj x).card) :
    (i : ℕ) < 2 * (x.unop.shape 0).len + 1 :=
  i.2.trans_eq (Fin.prod_univ_one fun k => ((DeltaN.double.{1}.obj x.unop).shape k).len)

/-- The cut functor on the doubles by numbers of cells. -/
theorem doubledCells_map_iff {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (i : Fin (doubledCells.obj x).card) (j : Fin (doubledCells.obj y).card) :
    doubledCells.map f i = some j ↔
      (if (j : ℕ) ≤ (y.unop.shape 0).len then DeltaN.valFn (f.unop 0) j
        else 2 * (x.unop.shape 0).len + 1 -
          DeltaN.valFn (f.unop 0) (2 * (y.unop.shape 0).len + 1 - j)) ≤ i ∧
      (i : ℕ) + 1 ≤ if (j : ℕ) + 1 ≤ (y.unop.shape 0).len then DeltaN.valFn (f.unop 0) (j + 1)
        else 2 * (x.unop.shape 0).len + 1 -
          DeltaN.valFn (f.unop 0) (2 * (y.unop.shape 0).len - j) := by
  have hj := doubledCells_lt y j
  refine (cut_one_map_iff (DeltaN.double.op.map f) i j).trans ?_
  change DeltaN.valFn (DeltaN.doubleMap (f.unop 0)) j ≤ i ∧
    _ ≤ DeltaN.valFn (DeltaN.doubleMap (f.unop 0)) (j + 1) ↔ _
  rw [valFn_doubleMap _ (Nat.le_of_lt hj), valFn_doubleMap _ hj, Nat.add_sub_add_right]

/-- The extended values are at most the number of intervals of the target. -/
theorem valFn_le_len {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) (m : ℕ) :
    DeltaN.valFn (f.unop 0) m ≤ (x.unop.shape 0).len :=
  DeltaN.valFn_le (f.unop 0) m

/-- A cell that goes right of the middle is right of the middle. -/
theorem right_of_right {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) {i : Fin (doubledCells.obj x).card}
    {j : Fin (doubledCells.obj y).card} (h : doubledCells.map f i = some j)
    (hj : (y.unop.shape 0).len < j) : (x.unop.shape 0).len < i := by
  rw [doubledCells_map_iff, if_neg (by omega)] at h
  have := valFn_le_len f (2 * (y.unop.shape 0).len + 1 - j)
  omega

/-- A cell that goes left of the middle is left of the middle. -/
theorem left_of_left {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) {i : Fin (doubledCells.obj x).card}
    {j : Fin (doubledCells.obj y).card} (h : doubledCells.map f i = some j)
    (hj : (j : ℕ) < (y.unop.shape 0).len) : (i : ℕ) < (x.unop.shape 0).len := by
  rw [doubledCells_map_iff, if_pos (by omega : (j : ℕ) + 1 ≤ (y.unop.shape 0).len)] at h
  have := valFn_le_len f ((j : ℕ) + 1)
  omega

/-- Along an inclusion of an interval that keeps the last vertex only the middle cell goes to the
middle one. -/
theorem middle_of_last {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (hl : (f.unop 0).toOrderHom (Fin.last _) = Fin.last _) {i : Fin (doubledCells.obj x).card}
    {j : Fin (doubledCells.obj y).card} (h : doubledCells.map f i = some j)
    (hj : (j : ℕ) = (y.unop.shape 0).len) : (i : ℕ) = (x.unop.shape 0).len := by
  have hv : DeltaN.valFn (f.unop 0) (y.unop.shape 0).len = (x.unop.shape 0).len :=
    (DeltaN.valFn_eq (f.unop 0) (Fin.last _)).trans (congrArg Fin.val hl)
  have hi := doubledCells_lt x i
  rw [doubledCells_map_iff, if_pos hj.le, if_neg (by omega), hj, hv,
    show 2 * (y.unop.shape 0).len - (y.unop.shape 0).len = (y.unop.shape 0).len by omega, hv] at h
  omega

/-- A cell kept by the pairing without the marked entry is not the middle one. -/
theorem ne_middle_of_kept {x : (DeltaN.{1} 1)ᵒᵖ} {i : Fin (doubledCells.obj x).card}
    (h : (DeltaN.pairing.{1} ≫ withoutMarked).app x i ≠ none) :
    (i : ℕ) ≠ (x.unop.shape 0).len := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj x.unop).shape).surjective i
  exact fun hd => h (pairing_withoutMarked_middle d ((DeltaN.cellEquiv_one _ d).symm.trans hd))

/-- The number of the cell to which the pairing sends a cell. -/
theorem pairing_val {x : (DeltaN.{1} 1)ᵒᵖ} {i : Fin (doubledCells.obj x).card}
    {l : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj x).card}
    (h : DeltaN.pairing.{1}.app x i = some l) :
    (l : ℕ) = min (i : ℕ) (2 * (x.unop.shape 0).len - i) :=
  Option.some.inj ((congrArg (Option.map Fin.val) h).symm.trans (pairing_app_val x i))

variable (W : Type) [Monoid W]

/-- A cell counts as `1` in the one-sided product at `j`: it is right of the middle and `j` is
the middle. -/
def IsDropped {x y : (DeltaN.{1} 1)ᵒᵖ} (i : Fin (doubledCells.obj x).card)
    (j : Fin (doubledCells.obj y).card) : Prop :=
  (j : ℕ) = (y.unop.shape 0).len ∧ (x.unop.shape 0).len < i

open scoped Classical in
/-- The one-sided functor of a monoid on the doubles: in the product at the middle cell the cells
right of the middle count as `1`. -/
noncomputable def oneSidedFamily : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd where
  obj x := ⟨(doubledCells.obj x).card, fun _ => W⟩
  map {x y} f := ⟨doubledCells.map f, fun j v =>
    fibreMul (M := W) (doubledCells.map f) j fun i hi =>
    if IsDropped i j then (1 : W) else v i hi⟩
  map_id z := TypeProd.hom_ext (doubledCells.map_id z) fun j v =>
    (fibreMul_congr (doubledCells.map_id z) j _).trans
      ((fibreMul_eq_of_unique _ rfl fun _ h => Option.some.inj h).trans
        ((if_neg (fun h : IsDropped j j => absurd h.1 h.2.ne')).trans rfl))
  map_comp {x y z} f g := TypeProd.hom_ext (doubledCells.map_comp f g) fun k v => by
    refine (fibreMul_congr (doubledCells.map_comp f g) k _).trans ?_
    refine (fibreMul_bind (isMonotonePartial_cut (DeltaN.double.op.map f)) _ k _).trans ?_
    refine congrArg (fibreMul _ k) (funext fun i' => funext fun hi' => ?_)
    by_cases h' : IsDropped i' k
    · refine Eq.trans ?_ (if_pos h').symm
      refine List.prod_eq_one fun w hw => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      exact (dif_pos (mem_fibreList.1 hi)).trans
        (if_pos ⟨h'.1, right_of_right f (mem_fibreList.1 hi) h'.2⟩)
    · refine Eq.trans ?_ (if_neg h').symm
      refine congrArg (fibreMul _ i') (funext fun i => funext fun hi => ?_)
      refine if_congr ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩ rfl rfl
      · rcases lt_trichotomy (i' : ℕ) (y.unop.shape 0).len with hl | hl | hl
        · exact absurd (left_of_left f hi hl) (not_lt.2 h.2.le)
        · exact hl
        · exact absurd ⟨h.1, hl⟩ h'
      · rcases lt_trichotomy (k : ℕ) (z.unop.shape 0).len with hl | hl | hl
        · exact absurd (left_of_left g hi' hl) (not_lt.2 h.1.ge)
        · exact hl
        · exact absurd (right_of_right g hi' hl) (not_lt.2 h.1.le)

/-- The pairing of mirrored cells under the one-sided functor. -/
noncomputable def oneSidedPairing :
    oneSidedFamily W ⋙ TypeProd.index ⟶ DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1 where
  app x := DeltaN.pairing.{1}.app x
  naturality _ _ f := DeltaN.pairing.{1}.naturality f

/-- At a cell with one point over it that is not dropped the one-sided product is bijective. -/
theorem bijective_oneSided {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (j : Fin (doubledCells.obj y).card) (h : ∃! i, doubledCells.map f i = some j)
    (hn : ∀ i, doubledCells.map f i = some j → ¬ IsDropped i j) :
    Function.Bijective (((oneSidedFamily W).map f).map j) := by
  classical
  have e : ((oneSidedFamily W).map f).map j = fun v => fibreMul (doubledCells.map f) j v :=
    funext fun v => congrArg (fibreMul (M := W) _ j)
      (funext fun i => funext fun hi => if_neg (hn i hi))
  rw [e]
  exact bijective_fibreMul (M := W) h

/-- Over the kept cells the one-sided functor pushes forward to the algebra of the pairs. -/
theorem pushFamily_oneSided :
    pushFamily (oneSidedFamily W) (oneSidedPairing W ≫ withoutMarked) =
      pushFamily (doubledFamily W) (monoidPairing W ≫ withoutMarked) := by
  classical
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_
  refine TypeProd.hom_ext ((index_pushFamily_map _ _ f).trans (index_pushFamily_map _ _ f).symm)
    fun j v => ?_
  refine (pushFamily_map_apply (oneSidedFamily W) _ f j v).trans
    (Eq.trans ?_ (pushFamily_map_apply (doubledFamily W) (monoidPairing W ≫ withoutMarked)
      f j _).symm)
  funext i' hi'
  exact congrArg (fibreMul (M := W) _ i') (funext fun i => funext fun hi => if_neg fun h' =>
    ne_middle_of_kept (fun h => Option.some_ne_none j (hi'.symm.trans h)) h'.1)

/-- The one-sided families are not those of a regular bimodule, if a multiplication from both
sides determines its two factors. -/
theorem not_isRegularBimodule_oneSided
    (hW : ∀ a b a' b' : W, (∀ m, a * m * b = a' * m * b') → a = a' ∧ b = b') [Nontrivial W] {B}
    (hB : B.1 ≫ selfTensored.source _ ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
      nerveMap (pushFamily (oneSidedFamily W) (oneSidedPairing W))) :
    ¬ IsRegularBimodule TypeProd.proj (monoidDeltaAlg W) B := by
  classical
  intro h
  obtain ⟨S, η, hS, -, hi, hbij, hact, -⟩ := exists_act_mul W h
  obtain rfl : S = pushFamily (oneSidedFamily W) (oneSidedPairing W) :=
    InfinityCat.NerveCone.nerveMap_injective (hS.trans hB)
  obtain ⟨g, hg⟩ := exists_ne (1 : W)
  let z₁ : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
  let z₀ : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have hidx : (η.app z₁).index = DeltaN.pairing.{1}.app z₁ := eq_of_heq (hi z₁)
  have hidx₀ : (η.app z₀).index = DeltaN.pairing.{1}.app z₀ := eq_of_heq (hi z₀)
  let c : ∀ n, n < 3 → Fin (doubledCells.obj z₁).card := fun n hn => ⟨n, hn.trans_eq
    (Fin.prod_univ_one fun k => ((DeltaN.double.{1}.obj z₁.unop).shape k).len).symm⟩
  let l : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj z₁).card :=
    ⟨0, Nat.zero_lt_two.trans_eq
      (Fin.prod_univ_one fun k => ((DeltaN.addMarked.{1}.obj z₁.unop).shape k).len).symm⟩
  let j : Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj z₀).card :=
    ⟨0, Nat.zero_lt_one.trans_eq
      (Fin.prod_univ_one fun k => ((DeltaN.addMarked.{1}.obj z₀.unop).shape k).len).symm⟩
  have hl : ∀ i, (η.app z₁).index i = some l ↔ (i : ℕ) ≠ 1 := by
    intro i
    have hi3 : (i : ℕ) < 3 := doubledCells_lt z₁ i
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have h2 : (0 : ℕ) = min (i : ℕ) (2 - i) :=
        pairing_val (x := z₁) ((congrFun hidx i).symm.trans h')
      omega
    · refine (congrFun hidx i).trans (congrArg some (Fin.ext ?_))
      have e := pairing_val (x := z₁) (i := i) (l := _) rfl
      refine e.trans ?_
      change min (i : ℕ) (2 - i) = 0
      omega
  obtain ⟨p, hp⟩ := (hbij z₁ l).2 fun _ _ => (1 : W)
  obtain ⟨p', hp'⟩ := (hbij z₁ l).2 fun i _ => if (i : ℕ) = 2 then g else (1 : W)
  let T : (∀ i, (η.app z₁).index i = some l → W) → W → ℕ → W := fun q w n =>
    if hn : n < 3 then
      if hc : (η.app z₁).index (c n hn) = some l then q (c n hn) hc else w
    else 1
  have hTl : ∀ q w i (hil : (η.app z₁).index i = some l), T q w i = q i hil := by
    intro q w i hil
    have hi3 : (i : ℕ) < 3 := doubledCells_lt z₁ i
    have hil' : (η.app z₁).index (c i hi3) = some l := hil
    exact (dif_pos hi3).trans (dif_pos hil')
  have hTn : ∀ q w i, (η.app z₁).index i ≠ some l →
      T q w (i : Fin (doubledCells.obj z₁).card) = w :=
    fun q w i hil => (dif_pos (doubledCells_lt z₁ i)).trans
      (dif_neg (show ¬ (η.app z₁).index (c i (doubledCells_lt z₁ i)) = some l from hil))
  have hcomp : ∀ w, (η.app z₁ ≫ (pushFamily _ (oneSidedPairing W)).map actionArrow).map j
        (fun i _ => T p w i) =
      (η.app z₁ ≫ (pushFamily _ (oneSidedPairing W)).map actionArrow).map j
        (fun i _ => T p' w i) := by
    intro w
    refine (pushFamily_map_apply _ _ actionArrow j _).trans
      (Eq.trans ?_ (pushFamily_map_apply _ _ actionArrow j _).symm)
    funext i' hi'
    refine congrArg (fibreMul (M := W) _ i') (funext fun i => funext fun hi => ?_)
    by_cases he : IsDropped i i'
    · exact (if_pos he).trans (if_pos he).symm
    · refine (if_neg he).trans (Eq.trans ?_ (if_neg he).symm)
      have hi2 : (i : ℕ) ≠ 2 := fun h2 => he
        ⟨Nat.lt_one_iff.1 (doubledCells_lt z₀ i'), show 1 < (i : ℕ) by omega⟩
      have key : ∀ r (q : DeltaN.pairing.{1}.app z₁ i = some r),
          (η.app z₁).map r (fun i _ => T p w i) i q =
            (η.app z₁).map r (fun i _ => T p' w i) i q := by
        intro r q
        by_cases hrl : r = l
        · subst hrl
          have e : ∀ q', (fun (i : Fin (doubledCells.obj z₁).card)
              (_ : (η.app z₁).index i = some l) => T q' w i) = q' := fun q' =>
            funext fun i => funext fun hil => hTl q' w i hil
          exact (congrFun (congrFun ((congrArg _ (e p)).trans hp) i) q).trans
            (Eq.trans (if_neg hi2).symm
              (congrFun (congrFun ((congrArg _ (e p')).trans hp') i) q).symm)
        · refine congrFun (congrFun (congrArg ((η.app z₁).map r) ?_) i) q
          funext i₂ hi₂
          have hne : (η.app z₁).index i₂ ≠ some l := fun h' =>
            hrl (Option.some.inj (hi₂.symm.trans h'))
          exact (hTn p w i₂ hne).trans (hTn p' w i₂ hne).symm
      exact key _ _
  have heq : ∀ w, T p w 0 * T p w 1 * T p w 2 = T p' w 0 * T p' w 1 * T p' w 2 := by
    intro w
    have e := (hbij z₀ j).1 ((hact _ j).symm.trans ((hcomp w).trans (hact _ j)))
    refine congrFun (congrFun e ⟨0, Nat.zero_lt_one.trans_eq
      (Fin.prod_univ_one fun k => ((DeltaN.double.{1}.obj z₀.unop).shape k).len).symm⟩) ?_
    refine (congrFun hidx₀ _).trans (congrArg some (Fin.ext ?_))
    exact (pairing_val (x := z₀) rfl).trans rfl
  have h0 : (η.app z₁).index (c 0 (by omega)) = some l := (hl _).2 (show (0 : ℕ) ≠ 1 by omega)
  have h2 : (η.app z₁).index (c 2 (by omega)) = some l := (hl _).2 (show (2 : ℕ) ≠ 1 by omega)
  have h1 : (η.app z₁).index (c 1 (by omega)) ≠ some l := fun h' => (hl _).1 h' rfl
  obtain ⟨ha, hb⟩ := hW (p _ h0) (p _ h2) (p' _ h0) (p' _ h2) fun w => by
    have t : ∀ q, T q w 0 * T q w 1 * T q w 2 = q _ h0 * w * q _ h2 := fun q =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (hTl q w (c 0 (by omega)) h0)
        (hTn q w (c 1 (by omega)) h1)) (hTl q w (c 2 (by omega)) h2)
    exact (t p).symm.trans ((heq w).trans (t p'))
  have cong : ∀ a b (ha' : (η.app z₁).index a = some l) (hb' : (η.app z₁).index b = some l),
      a = b → p a ha' = p' a ha' → p b hb' = p' b hb' := by
    rintro a _ _ _ rfl e
    exact e
  have hpp : p = p' := by
    funext i hil
    have hi3 : (i : ℕ) < 3 := doubledCells_lt z₁ i
    obtain h' | h' : (i : ℕ) = 0 ∨ (i : ℕ) = 2 := by
      have := (hl i).1 hil
      omega
    · exact cong _ i h0 hil (Fin.ext h'.symm) ha
    · exact cong _ i h2 hil (Fin.ext h'.symm) hb
  have hne := congrFun (congrFun (hp.symm.trans ((congrArg ((η.app z₁).map l) hpp).trans hp'))
    (c 2 (by omega))) ((congrFun hidx _).symm.trans h2)
  exact hg (hne.trans (if_pos rfl)).symm

/-- In the permutations of three points a multiplication from both sides determines its two
factors. -/
theorem perm_three_faithful : ∀ a b a' b' : Equiv.Perm (Fin 3),
    (∀ m, a * m * b = a' * m * b') → a = a' ∧ b = b' := by
  have hz : ∀ z : Equiv.Perm (Fin 3), (∀ u, z * u = u * z) → z = 1 := by decide
  intro a b a' b' h
  have h1 : a * b = a' * b' := by simpa using h 1
  have hb : b' = a'⁻¹ * a * b := by rw [mul_assoc, h1]; group
  have hc : a'⁻¹ * a = 1 := hz _ fun u => by
    have h2 := h u
    rw [hb] at h2
    calc a'⁻¹ * a * u = a'⁻¹ * (a * u * b) * b⁻¹ := by group
      _ = a'⁻¹ * (a' * u * (a'⁻¹ * a * b)) * b⁻¹ := by rw [h2]
      _ = u * (a'⁻¹ * a) := by group
  exact ⟨(inv_mul_eq_one.1 hc).symm, by rw [hb, hc, one_mul]⟩

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes in
/-- For the permutations of three points there are a regular bimodule and a left module over the
same algebra of pairs, with the same families at every interval, that is not regular: in it only
the first factor of a pair acts. -/
theorem exists_oneSided_not_regular :
    ∃ B B' : {M : NDelta.{1} 1 ⟶ (selfTensored prodTypes : SSet.{1}) //
        IsLeftModuleObject prodTypes (M ≫ selfTensored.toOperad _) M},
      IsRegularBimodule TypeProd.proj (monoidDeltaAlg (Equiv.Perm (Fin 3))) B ∧
      ¬ IsRegularBimodule TypeProd.proj (monoidDeltaAlg (Equiv.Perm (Fin 3))) B' ∧
      (B'.1 ≫ selfTensored.toOperad _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) =
        (B.1 ≫ selfTensored.toOperad _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) ∧
      ∀ x, ((B'.1 ≫ selfTensored.source _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app
          (op ⦋0⦌) (nerveEquiv.symm x) =
        ((B.1 ≫ selfTensored.source _) ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app
          (op ⦋0⦌) (nerveEquiv.symm x) := by
  let W := Equiv.Perm (Fin 3)
  obtain ⟨B, hB, hBf, hBs⟩ := exists_regularBimodule_monoid_families W
  obtain ⟨S', hS', hSf', hSs'⟩ := exists_pairsModule (oneSidedFamily W) (oneSidedPairing W)
    (fun f he j hj => bijective_oneSided W f j (existsUnique_double_of_inert f he j hj)
      fun _ _ hd => ne_middle_of_kept hj hd.1)
    (fun f he j _ => bijective_oneSided W f j (existsUnique_double_of_lastVertex f he j)
      fun _ hi hd => absurd (middle_of_last f he.2 hi hd.1) hd.2.ne')
  refine ⟨B, ⟨S', hS'⟩, hB,
    not_isRegularBimodule_oneSided W perm_three_faithful ((Category.assoc _ _ _).symm.trans hSs'),
    hSf'.trans ((congrArg nerveMap (pushFamily_oneSided W)).trans hBf.symm), fun x => ?_⟩
  rw [hBs, hSs']
  exact ComposableArrows.ext₀ rfl

end FoundationalLemmas.RegularBimodule
