/-
The right and the left closures in a planar star algebra with positive partition function.
-/
import Canon.Lemmas.PlanarAlgebra.LeftClosure
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# From the positivity of one closure to that of the other

Let `E` be the tangle on `n + n` strings made of `n` nested cups above `n` nested caps.  If a
combination `x` of tangles on `n` strings is put on the first `n` strings above `E`, giving `z`,
then `z* z` presents the right closure of `x* x` times `E`; if it is put on the last `n`
strings, `n` being even, then `z* z` presents the left closure of `x* x` times `E`.  Both
closures of `E` have the value of `n` nested loops.  Hence positivity of the left closure on
all levels gives positivity of the right closure, with no assumption of sphericity.

## Main results

* `PlanarAlgebraB.TangleB.isotopic_closureLeft_nestCupsCaps`: the left closure of `E` is nested
  loops.
* `PlanarAlgebraB.Presentation.IsPlanar.exists_act_right`, `exists_act_left`: `z* z` is a
  multiple of `E`.
* `PlanarAlgebraB.Presentation.IsCStar.closureValue_star_mul_self`: the right closure of the
  adjoint of a combination of tangles times that combination has a non-negative value.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-! ### Nested cups above nested caps -/

/-- Nested cups above nested caps fit on twice as many strings. -/
theorem valid_nestCups_append_nestCaps (s : Bool) (k : ℕ) :
    Valid (L := L) s (k + k) (nestCups k ++ nestCaps k) (k + k) :=
  ((valid_nestCups s 0 k).cast (Nat.zero_add _) rfl).append
    ((valid_nestCaps s 0 k).cast rfl (Nat.zero_add _))

/-- The tangle on `k + k` strings that is made of `k` nested cups above `k` nested caps. -/
def TangleB.nestCupsCaps (k : ℕ) : TangleB L false (k + k) (k + k) :=
  TangleB.ofWord _ (valid_nestCups_append_nestCaps false k)

/-- Closing all the strings of `k` nested cups above `k` nested caps around the left gives `k`
nested closed loops: both zigzags of `k` parallel strings straighten. -/
theorem TangleB.isotopic_closureLeft_nestCupsCaps (s : Bool) (k : ℕ) :
    IsotopicB (L := L) s 0 0 (nestCaps (k + k) ++
        ((nestCups k ++ nestCaps k).map (Slice.shift (k + k)) ++ nestCups (k + k)))
      (nestCaps k ++ nestCups k) := by
  have hm := ((valid_nestCups_append_nestCaps (L := L) (shade s (k + k)) k).shift
    (s := s) (i := k + k) 0).cast (Nat.add_zero _) (Nat.add_zero _)
  have hw : Valid (L := L) s 0 (nestCaps (k + k) ++
      ((nestCups k ++ nestCaps k).map (Slice.shift (k + k)) ++ nestCups (k + k))) 0 :=
    ((valid_nestCaps s 0 (k + k)).cast rfl (Nat.zero_add _)).append
      (hm.append ((valid_nestCups s 0 (k + k)).cast (Nat.zero_add _) rfl))
  have e₁ : (nestCaps (k + k) ++
      ((nestCups k ++ nestCaps k).map (Slice.shift (k + k)) ++ nestCups (k + k)) : List (Slice L)) =
      nestCaps k ++ ((nestCaps k).map (Slice.shift k) ++ (nestCups k).map (Slice.shift (k + k))) ++
        ((nestCaps k).map (Slice.shift (k + k)) ++ ((nestCups k).map (Slice.shift k) ++
          nestCups k)) := by
    simp only [nestCaps_add, nestCups_add, List.map_append, List.append_assoc]
  rw [e₁] at hw ⊢
  have h₁ := IsotopicB.zigzag k k (k + k) rfl _ _ hw
  have hw₁ := (IsotopicB.valid_iff h₁).1 hw
  have e₂ : (nestCaps k ++ ((nestCaps k).map (Slice.shift (k + k)) ++
      ((nestCups k).map (Slice.shift k) ++ nestCups k)) : List (Slice L)) =
      nestCaps k ++ ((nestCaps k).map (Slice.shift (k + k)) ++
        (nestCups k).map (Slice.shift k)) ++ nestCups k := by
    simp only [List.append_assoc]
  rw [e₂] at h₁ hw₁
  exact h₁.trans (IsotopicB.zigzag_left k k (k + k) rfl _ _ hw₁)

namespace Presentation

section CommRing

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The partition function takes the same value on equal or isotopic networks whose outer
regions are shaded alike. -/
theorem partitionFunction_ofWord_congr (Φ : Presentation K L P incl) {s s' : Bool} (hs : s = s')
    {w w' : List (Slice L)} (h : IsotopicB s 0 0 w w') (hw : Valid s 0 w 0)
    (hw' : Valid s' 0 w' 0) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord w hw)) =
      Φ.partitionFunction s' (MonoidAlgebra.of K _ (TangleB.ofWord w' hw')) := by
  subst hs
  rw [h.ofWord_eq hw hw']

end CommRing

section Planar

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a planar algebra `k` nested loops present the product of their loop parameters. -/
theorem IsPlanar.toFun_nestCaps_nestCups_prod {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) :
    Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.ofWord (nestCaps k ++ nestCups k)
      ((valid_nestCaps false 0 k).append (valid_nestCups false 0 k)))) =
      (∏ i ∈ Finset.range k, Φ.loopParameter (shade false i)) • 1 := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, one_smul]
    exact Φ.toFun_of_one 0
  | succ d ih =>
    have e : (nestCaps (d + 1) ++ nestCups (d + 1) : List (Slice L)) =
        nestCaps d ++ [Slice.cap d, Slice.cup d] ++ nestCups d := by
      rw [nestCaps_succ, nestCups_succ]
      simp
    have hv := (valid_nestCaps (L := L) false 0 (d + 1)).append (valid_nestCups false 0 (d + 1))
    have h := IsPlanar.toFun_ofWord_loop hΦ (valid_nestCaps false 0 d) (valid_nestCups false 0 d)
      (show d ≤ 0 + (d + d) by omega) (e ▸ hv)
    rw [TangleB.ofWord_congr e hv (e ▸ hv), h, ih, smul_smul, Finset.prod_range_succ, mul_comm]

/-- The value of the closure of the unit is the product of the loop parameters. -/
theorem IsPlanar.closureValue_one {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.closureValue k 1 = ∏ i ∈ Finset.range k, Φ.loopParameter (shade false i) := by
  refine partitionFunction_false_eq Φ (IsPlanar.algebraMap_injective_zero hΦ) _ _ ?_
  rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, Algebra.algebraMap_eq_smul_one,
    ← IsPlanar.toFun_nestCaps_nestCups_prod hΦ k]
  exact congrArg (fun T => Φ.toFun 0 (MonoidAlgebra.of K _ T))
    (TangleB.closure_ofWord_eq (L := L) (s := false) (k := k) [] rfl)

/-- The left closure of nested cups above nested caps has the value of nested loops. -/
theorem partitionFunction_closureLeft_nestCupsCaps (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.partitionFunction (shade false (k + k))
        (MonoidAlgebra.mapDomain (TangleB.closureLeft (k + k))
          (MonoidAlgebra.of K _ (TangleB.nestCupsCaps k))) = Φ.closureValue k 1 := by
  unfold closureValue
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.one_def,
    MonoidAlgebra.mapDomain_single]
  have hs : shade false (k + k) = false := by rw [shade_add, shade_shade]
  obtain ⟨hv, e⟩ : ∃ hv : Valid (shade false (k + k)) 0 (nestCaps (k + k) ++
        ((nestCups k ++ nestCaps k).map (Slice.shift (k + k)) ++ nestCups (k + k)) : List (Slice L)) 0,
      TangleB.closureLeft (k + k) (TangleB.nestCupsCaps k) = TangleB.ofWord _ hv :=
    ⟨_, rfl⟩
  have e' : TangleB.closure k (1 : TangleB L false k k) =
      TangleB.ofWord (nestCaps k ++ nestCups k)
        ((valid_nestCaps false 0 k).append (valid_nestCups false 0 k)) :=
    TangleB.closure_ofWord_eq (L := L) (s := false) (k := k) [] rfl
  rw [e, e']
  exact partitionFunction_ofWord_congr Φ hs (TangleB.isotopic_closureLeft_nestCupsCaps _ k) hv _

/-- The right closure of nested cups above nested caps has the value of nested loops as well:
the closure is cyclic. -/
theorem closureValue_nestCupsCaps (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.closureValue (k + k) (MonoidAlgebra.of K _ (TangleB.nestCupsCaps k)) =
      Φ.closureValue k 1 := by
  unfold closureValue
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.one_def,
    MonoidAlgebra.mapDomain_single]
  have hX : Valid (L := L) false (k + k) (nestCups k) 0 :=
    (valid_nestCups false 0 k).cast (Nat.zero_add _) rfl
  have hY : Valid (L := L) false 0 (nestCaps k) (k + k) :=
    (valid_nestCaps false 0 k).cast rfl (Nat.zero_add _)
  have h := TangleB.closure_comp_comm (TangleB.ofWord _ hX) (TangleB.ofWord _ hY)
  have e' : TangleB.closure k (1 : TangleB L false k k) =
      TangleB.ofWord (nestCaps k ++ nestCups k)
        ((valid_nestCaps false 0 k).append (valid_nestCups false 0 k)) :=
    TangleB.closure_ofWord_eq (L := L) (s := false) (k := k) [] rfl
  rw [e']
  exact congrArg (fun T => Φ.partitionFunction false (MonoidAlgebra.single T (1 : K))) h

/-- A network between nested cups and nested caps is taken out as its partition function. -/
theorem IsPlanar.toFun_nestCups_network_nestCaps {Φ : Presentation K L P incl} (hΦ : Φ.IsPlanar)
    (k : ℕ) {s : Bool} (hs : false = s) {n : List (Slice L)} (hn : Valid s 0 n 0)
    (h : Valid false (k + k) (nestCups k ++ n ++ nestCaps k) (k + k)) :
    Φ.toFun (k + k) (MonoidAlgebra.of K _ (TangleB.ofWord _ h)) =
      Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.ofWord n hn)) •
        Φ.toFun (k + k) (MonoidAlgebra.of K _ (TangleB.nestCupsCaps k)) := by
  have e : (nestCups k ++ n ++ nestCaps k : List (Slice L)) =
      nestCups k ++ n.map (Slice.shift 0) ++ nestCaps k := by rw [map_shift_zero]
  rw [TangleB.ofWord_congr e h (e ▸ h)]
  exact IsPlanar.toFun_ofWord_network hΦ (show shade false 0 = s from hs)
    ((valid_nestCups false 0 k).cast (Nat.zero_add _) rfl)
    ((valid_nestCaps false 0 k).cast rfl (Nat.zero_add _)) (Nat.le_refl 0) hn (e ▸ h)

end Planar

section Star

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, Algebra 𝕜 (P k)] {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- If the adjoint of `B T` times `B U` presents the value of `f (T* U)` times a fixed element
for all tangles, the same holds for combinations of tangles. -/
theorem IsPlanar.toFun_starCombination_mul_eq_smul {Φ : Presentation 𝕜 L P incl}
    (hΦ : Φ.IsPlanar) {n m : ℕ} {s : Bool} (B : TangleB L false n n → TangleB L false m m)
    (f : TangleB L false n n → TangleB L s 0 0) (p : P m)
    (h : ∀ T U, Φ.toFun m (MonoidAlgebra.of 𝕜 _ ((B T).star * B U)) =
      Φ.partitionFunction s (MonoidAlgebra.of 𝕜 _ (f (T.star * U))) • p)
    (x y : MonoidAlgebra 𝕜 (TangleB L false n n)) :
    Φ.toFun m (TangleB.starCombination (MonoidAlgebra.mapDomain B x) *
        MonoidAlgebra.mapDomain B y) =
      Φ.partitionFunction s
        (MonoidAlgebra.mapDomain f (TangleB.starCombination x * y)) • p := by
  have h0 : Φ.partitionFunction s (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0)) = 0 := by
    have h1 := IsPlanar.partitionFunction_smul hΦ s (0 : 𝕜)
      (0 : MonoidAlgebra 𝕜 (TangleB L s 0 0))
    rwa [zero_smul, zero_mul] at h1
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [MonoidAlgebra.mapDomain_zero, TangleB.starCombination_zero, zero_mul, map_zero, h0,
      zero_smul]
  | add x₁ x₂ h₁ h₂ =>
    simp only [MonoidAlgebra.mapDomain_add, TangleB.starCombination_add, add_mul, map_add,
      IsPlanar.partitionFunction_add hΦ, add_smul, h₁, h₂]
  | single T c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp only [MonoidAlgebra.mapDomain_zero, mul_zero, map_zero, h0, zero_smul]
    | add y₁ y₂ h₁ h₂ =>
      simp only [MonoidAlgebra.mapDomain_add, mul_add, map_add,
        IsPlanar.partitionFunction_add hΦ, add_smul, h₁, h₂]
    | single U d =>
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        TangleB.starCombination_single, TangleB.starCombination_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.mapDomain_single]
      have e : ∀ {G : Type u} [MulOneClass G] (g : G) (a : 𝕜),
          MonoidAlgebra.single g a = a • MonoidAlgebra.of 𝕜 G g := fun g a => by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e ((B T).star * B U), e (f (T.star * U)), map_smul, h,
        IsPlanar.partitionFunction_smul hΦ, smul_smul]

/-- The reflection of nested cups above nested caps is itself. -/
theorem starWord_nestCups_append_nestCaps (k : ℕ) :
    starWord (nestCups k ++ nestCaps k : List (Slice L)) = nestCups k ++ nestCaps k := by
  rw [starWord_append, starWord_nestCaps, starWord_nestCups]

/-- Put a combination of tangles on the first `n` of `n + n` strings above nested cups and caps:
the adjoint of the result times the result presents the value of the right closure times the
nested cups and caps. -/
theorem IsPlanar.exists_act_right {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar) (n : ℕ) :
    ∃ A : AnnularTangle L n (n + n), ∀ x y : MonoidAlgebra 𝕜 (TangleB L false n n),
      Φ.toFun (n + n) (TangleB.starCombination (MonoidAlgebra.mapDomain A.act x) *
          MonoidAlgebra.mapDomain A.act y) =
        Φ.closureValue n (TangleB.starCombination x * y) •
          Φ.toFun (n + n) (MonoidAlgebra.of 𝕜 _ (TangleB.nestCupsCaps n)) := by
  obtain ⟨A₀, hA₀⟩ := AnnularTangle.exists_act_eq_map_shift (L := L) (p := 0) (j := n)
    (n := n + n) rfl (by omega)
  obtain ⟨A, hA⟩ := AnnularTangle.exists_mul_right A₀ (TangleB.nestCupsCaps n)
  have hE := valid_nestCups_append_nestCaps (L := L) false n
  refine ⟨A, fun x y => IsPlanar.toFun_starCombination_mul_eq_smul hΦ A.act (TangleB.closure n) _
    (fun T U => ?_) x y⟩
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  obtain ⟨u, hu, rfl⟩ := U.exists_ofWord
  have eA : ∀ (z : List (Slice L)) (hz : Valid false n z n),
      A.act (TangleB.ofWord z hz) = TangleB.ofWord (z ++ (nestCups n ++ nestCaps n))
        ((hz.add_right n).append hE) := by
    intro z hz
    rw [hA, hA₀]
    exact TangleB.ofWord_congr
      (congrArg (· ++ (nestCups n ++ nestCaps n)) (map_shift_zero z)) _ _
  rw [eA, eA]
  have hn := valid_nestCaps_append_nestCups (ht.star.append hu)
  have hw : Valid false (n + n)
      (nestCups n ++ (nestCaps n ++ ((starWord t ++ u) ++ nestCups n)) ++ nestCaps n) (n + n) :=
    (((valid_nestCups false 0 n).cast (Nat.zero_add _) rfl).append hn).append
      ((valid_nestCaps false 0 n).cast rfl (Nat.zero_add _))
  have e1 : (TangleB.ofWord (t ++ (nestCups n ++ nestCaps n)) ((ht.add_right n).append hE)).star *
      TangleB.ofWord (u ++ (nestCups n ++ nestCaps n)) ((hu.add_right n).append hE) =
      TangleB.ofWord _ hw :=
    congrArg (Quot.mk _) (Subtype.ext (by
      show starWord (t ++ (nestCups n ++ nestCaps n)) ++ (u ++ (nestCups n ++ nestCaps n)) = _
      rw [starWord_append, starWord_nestCups_append_nestCaps]
      simp only [List.append_assoc]))
  rw [e1, IsPlanar.toFun_nestCups_network_nestCaps hΦ n rfl hn hw]
  exact congrArg
    (fun N => Φ.partitionFunction false (MonoidAlgebra.of 𝕜 (TangleB L false 0 0) N) •
      Φ.toFun (n + n) (MonoidAlgebra.of 𝕜 _ (TangleB.nestCupsCaps n)))
    (TangleB.closure_ofWord_eq (starWord t ++ u) (ht.star.append hu)).symm

/-- Put a combination of tangles on the last `n` of `n + n` strings above nested cups and caps,
`n` being even: an annular tangle undoes this, and the adjoint of the result times the result
presents the value of the left closure times the nested cups and caps. -/
theorem IsPlanar.exists_act_left {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar) (n : ℕ)
    (hn : shade false n = false) :
    ∃ (A : AnnularTangle L n (n + n)) (B : AnnularTangle L (n + n) n),
      (∀ T, B.act (A.act T) = T) ∧ ∀ x y : MonoidAlgebra 𝕜 (TangleB L false n n),
        Φ.toFun (n + n) (TangleB.starCombination (MonoidAlgebra.mapDomain A.act x) *
            MonoidAlgebra.mapDomain A.act y) =
          Φ.partitionFunction (shade false n) (MonoidAlgebra.mapDomain (TangleB.closureLeft n)
              (TangleB.starCombination x * y)) •
            Φ.toFun (n + n) (MonoidAlgebra.of 𝕜 _ (TangleB.nestCupsCaps n)) := by
  obtain ⟨A₀, hA₀⟩ := AnnularTangle.exists_act_eq_map_shift (L := L) (p := n) (j := n)
    (n := n + n) hn le_rfl
  obtain ⟨A, hA⟩ := AnnularTangle.exists_mul_right A₀ (TangleB.nestCupsCaps n)
  have hE := valid_nestCups_append_nestCaps (L := L) false n
  have eA : ∀ (z : List (Slice L)) (hz : Valid false n z n),
      A.act (TangleB.ofWord z hz) =
        TangleB.ofWord (z.map (Slice.shift n) ++ (nestCups n ++ nestCaps n))
          ((valid_map_shift hn le_rfl hz).append hE) := by
    intro z hz
    rw [hA, hA₀]
    rfl
  -- the annular tangle that bends the first strings back
  have hB : Valid (L := Holed L) false n ((nestCaps n).map Slice.unholed ++
      (n, Sum.inr ⟨n + n, none⟩) :: (nestCups n).map Slice.unholed) n ∧
      holes ((nestCaps (L := L) n).map Slice.unholed ++
        (n, Sum.inr ⟨n + n, none⟩) :: (nestCups n).map Slice.unholed) = [n + n] := by
    constructor
    · refine (valid_nestCaps false n n).map_unholed.append ⟨⟨le_rfl, hn⟩, ?_⟩
      show Valid false (n + (n + n) - (n + n) + (n + n)) _ n
      rw [Nat.add_sub_cancel]
      exact (valid_nestCups false n n).map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨A, AnnularTangle.ofWord _ hB, fun T => ?_, fun x y =>
    IsPlanar.toFun_starCombination_mul_eq_smul hΦ A.act (TangleB.closureLeft n) _ (fun T U => ?_)
      x y⟩
  · obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    rw [eA, AnnularTangle.act_ofWord]
    refine IsotopicB.ofWord_eq ?_ _ ht
    have ef : fill (t.map (Slice.shift n) ++ (nestCups n ++ nestCaps n))
        ((nestCaps n).map Slice.unholed ++
          (n, Sum.inr ⟨n + n, none⟩) :: (nestCups n).map Slice.unholed) =
        [] ++ ((nestCaps n).map (Slice.shift 0) ++ t.map (Slice.shift (n + n))) ++
          ((nestCups n).map (Slice.shift n) ++ ((nestCaps n).map (Slice.shift n) ++
            nestCups n)) := by
      rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed]
      show nestCaps n ++ ((t.map (Slice.shift n) ++ (nestCups n ++ nestCaps n)).map
        (Slice.shift n) ++ nestCups n) = _
      simp only [List.map_append, map_shift_map_shift, map_shift_zero, List.append_assoc,
        List.nil_append]
    have hv := Valid.fill ((valid_map_shift hn le_rfl ht).append hE) hB.1
      fun _ hh => List.mem_singleton.1 (hB.2 ▸ hh)
    rw [ef] at hv ⊢
    have h₁ := IsotopicB.interchange (nestCaps n) (valid_nestCaps false 0 n) t 0 (n + n) 0
      (by omega) rfl _ _ hv
    have hv₁ := (IsotopicB.valid_iff h₁).1 hv
    have e₂ : [] ++ (t.map (Slice.shift 0) ++ (nestCaps n).map (Slice.shift 0)) ++
        ((nestCups n).map (Slice.shift n) ++ ((nestCaps n).map (Slice.shift n) ++ nestCups n)) =
        t ++ ((nestCaps n).map (Slice.shift 0) ++ (nestCups n).map (Slice.shift n)) ++
          ((nestCaps n).map (Slice.shift n) ++ (nestCups n).map (Slice.shift 0)) := by
      simp only [map_shift_zero, List.append_assoc, List.nil_append]
    rw [e₂] at h₁ hv₁
    have h₂ := IsotopicB.zigzag n 0 n (Nat.zero_add n).symm _ _ hv₁
    have hv₂ := (IsotopicB.valid_iff h₂).1 hv₁
    have e₃ : t ++ ((nestCaps n).map (Slice.shift n) ++ (nestCups n).map (Slice.shift 0)) =
        t ++ ((nestCaps n).map (Slice.shift n) ++ (nestCups n).map (Slice.shift 0)) ++ [] := by
      simp
    rw [e₃] at h₂ hv₂
    have h₃ := IsotopicB.zigzag_left n 0 n (Nat.zero_add n).symm _ _ hv₂
    rw [List.append_nil t] at h₃
    exact h₁.trans (h₂.trans h₃)
  · obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    obtain ⟨u, hu, rfl⟩ := U.exists_ofWord
    rw [eA, eA]
    obtain ⟨hN, eN⟩ : ∃ hN, TangleB.closureLeft n
        ((TangleB.ofWord t ht).star * TangleB.ofWord u hu) =
        TangleB.ofWord (nestCaps n ++ ((starWord t ++ u).map (Slice.shift n) ++ nestCups n)) hN :=
      ⟨_, rfl⟩
    have hN' : Valid false 0
        (nestCaps n ++ ((starWord t ++ u).map (Slice.shift n) ++ nestCups n)) 0 := hn ▸ hN
    have hw : Valid false (n + n) (nestCups n ++
        (nestCaps n ++ ((starWord t ++ u).map (Slice.shift n) ++ nestCups n)) ++ nestCaps n)
        (n + n) :=
      (((valid_nestCups false 0 n).cast (Nat.zero_add _) rfl).append hN').append
        ((valid_nestCaps false 0 n).cast rfl (Nat.zero_add _))
    have e1 : (TangleB.ofWord (t.map (Slice.shift n) ++ (nestCups n ++ nestCaps n))
          ((valid_map_shift hn le_rfl ht).append hE)).star *
        TangleB.ofWord (u.map (Slice.shift n) ++ (nestCups n ++ nestCaps n))
          ((valid_map_shift hn le_rfl hu).append hE) = TangleB.ofWord _ hw :=
      congrArg (Quot.mk _) (Subtype.ext (by
        show starWord (t.map (Slice.shift n) ++ (nestCups n ++ nestCaps n)) ++
          (u.map (Slice.shift n) ++ (nestCups n ++ nestCaps n)) = _
        rw [starWord_append, starWord_nestCups_append_nestCaps, starWord_map_shift]
        simp only [List.map_append, List.append_assoc]))
    rw [e1, IsPlanar.toFun_nestCups_network_nestCaps hΦ n hn.symm hN hw, eN]

end Star

section CStar

variable {𝕜 : Type w} [RCLike 𝕜] [∀ k, InvolutiveStar (L k)] {P : ℕ → Type v}
  [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra 𝕜 (P k)] [∀ k, StarModule 𝕜 (P k)]
  {incl : ∀ k, P k →ₐ[𝕜] P (k + 1)}

/-- Both loop parameters of a C*-planar algebra are positive real numbers: one loop, and two
nested loops, are left closures of units. -/
theorem IsCStar.loopParameter_pos {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar) (s : Bool) :
    ∃ r : ℝ, 0 < r ∧ Φ.loopParameter s = (r : 𝕜) := by
  have e1 : ∀ k, TangleB.starCombination (1 : MonoidAlgebra 𝕜 (TangleB L false k k)) = 1 := by
    intro k
    rw [MonoidAlgebra.one_def, TangleB.starCombination_single, map_one]
    rfl
  have pos : ∀ (t : Bool) (r : ℝ), 0 ≤ r → Φ.loopParameter t = (r : 𝕜) →
      ∃ r : ℝ, 0 < r ∧ Φ.loopParameter t = (r : 𝕜) := fun t r hr e =>
    ⟨r, lt_of_le_of_ne hr fun h => IsPlanar.loopParameter_ne_zero hc.1 t
      (by rw [e, ← h, RCLike.ofReal_zero]), e⟩
  have hT : ∃ r : ℝ, 0 < r ∧ Φ.loopParameter true = (r : 𝕜) := by
    obtain ⟨r, hr, e⟩ := hc.2.2.2.2 1 1
    rw [e1, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single] at e
    exact pos true r hr e
  cases s with
  | true => exact hT
  | false =>
    obtain ⟨r₂, hr₂, e₂⟩ := hT
    obtain ⟨r, hr, e⟩ := hc.2.2.2.2 2 1
    have h2 : Φ.closureValue 2 1 = (r : 𝕜) := by
      rw [e1, one_mul, MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single] at e
      unfold closureValue
      rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single]
      exact e
    rw [IsPlanar.closureValue_one hc.1, Finset.prod_range_succ, Finset.prod_range_one] at h2
    have h3 : Φ.loopParameter false * Φ.loopParameter true = (r : 𝕜) := h2
    refine pos false (r / r₂) (div_nonneg hr hr₂.le) ?_
    rw [RCLike.ofReal_div, ← h3, e₂, mul_div_assoc,
      div_self (RCLike.ofReal_ne_zero.2 hr₂.ne'), mul_one]

omit [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule 𝕜 (P k)] in
/-- In a planar algebra whose loop parameters are positive the closure of a unit has a positive
value. -/
theorem IsPlanar.closureValue_one_pos {Φ : Presentation 𝕜 L P incl} (hΦ : Φ.IsPlanar)
    (hl : ∀ s, ∃ r : ℝ, 0 < r ∧ Φ.loopParameter s = (r : 𝕜)) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ Φ.closureValue k 1 = (r : 𝕜) := by
  rw [IsPlanar.closureValue_one hΦ]
  choose r hr e using hl
  exact ⟨∏ i ∈ Finset.range k, r (shade false i), Finset.prod_pos fun i _ => hr _,
    by rw [RCLike.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => e _⟩

/-- In a C*-planar algebra the closure of the adjoint of a combination of tangles times that
combination has a non-negative real value: the right trace is positive when the left one is. -/
theorem IsCStar.closureValue_star_mul_self {Φ : Presentation 𝕜 L P incl} (hc : Φ.IsCStar)
    (n : ℕ) (y : MonoidAlgebra 𝕜 (TangleB L false n n)) :
    ∃ r : ℝ, 0 ≤ r ∧ Φ.closureValue n (TangleB.starCombination y * y) = (r : 𝕜) := by
  obtain ⟨c, hc0, ec⟩ :=
    IsPlanar.closureValue_one_pos hc.1 (IsCStar.loopParameter_pos hc) n
  obtain ⟨A, hA⟩ := IsPlanar.exists_act_right hc.1 n
  obtain ⟨r, hr, e⟩ := hc.2.2.2.2 (n + n) (MonoidAlgebra.mapDomain A.act y)
  rw [Φ.partitionFunction_closureLeft_congr (n + n)
      (y' := Φ.closureValue n (TangleB.starCombination y * y) •
        MonoidAlgebra.of 𝕜 _ (TangleB.nestCupsCaps n)) (by rw [hA, map_smul]),
    MonoidAlgebra.mapDomain_smul, IsPlanar.partitionFunction_smul hc.1,
    partitionFunction_closureLeft_nestCupsCaps, ec] at e
  refine ⟨r / c, div_nonneg hr hc0.le, ?_⟩
  rw [RCLike.ofReal_div, ← e, mul_div_assoc, div_self (RCLike.ofReal_ne_zero.2 hc0.ne'), mul_one]

end CStar

end Presentation

end PlanarAlgebraB
