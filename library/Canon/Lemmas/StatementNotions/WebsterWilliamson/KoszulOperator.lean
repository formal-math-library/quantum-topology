import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulSequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerOperator

/-!
# Operators on Koszul towers

An endofunctor `Φ` that fixes an object `E` acts on a tower of triangles whose terms are sums of
shifts of `E`. The action on the terms can be read off from a functor that vanishes on all shifts
of `E` but one. If the action on the first object multiplies its part of degree `s` by `q ^ s`,
then the action on the `j`-th term is multiplication by `q ^ j`.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u w w'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {E : C} {n : ℕ}
  {Φ : C ⥤ C} [Φ.CommShift ℤ] {k : Type w} [Field k] {F : C ⥤ ModuleCat.{w'} k} [F.IsHomological]
  [F.ShiftSequence ℤ] {θ : F ⟶ Φ ⋙ F} (e : Φ.obj E ⟶ E)

/-- If a morphism multiplies every summand of a term of the Koszul complex by `q`, then the operator
that it defines is the one on the groups of `E`, multiplied by `q`. -/
theorem pullOperator_koszulObj {j : ℕ} {b : Φ.obj (koszulObj E n j) ⟶ koszulObj E n j} {q : ℤ}
    (hb : ∀ J, b ≫ koszulπ J =
      q • (ShiftedHom.map (koszulπ J : ShiftedHom _ E ((-2 : ℤ) * j)) Φ ≫ (shiftFunctor C _).map e))
    {a s : ℤ} (h : (-2 : ℤ) * j + a = s) {l : k} (hl : ∀ x, pullOperator θ e s x = l • x) (x) :
    pullOperator θ b a x = (q * l) • x := by
  apply (koszulGroupEquiv F j h).injective
  funext J
  have h1 : pullOperator θ b a ≫ F.shiftMap (koszulπ J) a s h =
      q • F.shiftMap (koszulπ J) a s h ≫ pullOperator θ e s := by
    rw [pullOperator, Category.assoc, ← F.shiftMap_comp', hb, Functor.shiftMap, Functor.map_zsmul,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    congr 1
    refine (congrArg ((pullTrans θ a).app _ ≫ ·) (F.shiftMap_comp _ e a s h)).trans ?_
    rw [← Category.assoc, ← shiftMap_comp_pullTrans, Category.assoc]
    rfl
  refine (congrArg (fun f => f.hom x) h1).trans ?_
  rw [map_smul, Pi.smul_apply, mul_smul, Int.cast_smul_eq_zsmul, ModuleCat.hom_zsmul]
  exact congrArg (q • ·) (hl _)

variable {d : ∀ j, koszulObj E n (j + 1) ⟶ koszulObj E n j} {T : TriangleTower d}

section Fibre

variable (hF : ∀ s : ℤ, s ≠ 0 → Subsingleton ((F.shift s).obj E))
  (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j))

include hF in
theorem subsingleton_koszulObj (j : ℕ) {s : ℤ} (hs : s ≠ 2 * j) :
    Subsingleton ((F.shift s).obj (koszulObj E n j)) := by
  have := hF (-2 * j + s) (by omega)
  exact (koszulGroupEquiv F j rfl).toEquiv.subsingleton

include hF hT

theorem subsingleton_N (j : ℕ) {s : ℤ} (hs : s < 2 * j) :
    Subsingleton ((F.shift s).obj (T.N j)) := by
  obtain ⟨m, hm⟩ := hT
  suffices h : ∀ r j, m ≤ j + r → ∀ s : ℤ, s < 2 * j → Subsingleton ((F.shift s).obj (T.N j)) from
    h m j (Nat.le_add_left _ _) s hs
  clear hs j s
  intro r
  induction r with
  | zero =>
    exact fun j hj s _ => ModuleCat.subsingleton_of_isZero ((F.shift s).map_isZero (hm j hj))
  | succ r ih =>
    intro j hj s hs
    have h1 := ih (j + 1) (by omega) (s + 1) (by push_cast; omega)
    have h2 := subsingleton_koszulObj (F := F) (n := n) hF j hs.ne
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (T.exact_proj_bound F j s (s + 1) rfl x).mp (h1.elim _ _)
    exact (congrArg _ (h2.elim y 0)).trans (map_zero _)

variable (S : T.SelfMap Φ) {q : ℤ}
  (hq : ∀ (s : ℕ) (x : (F.shift (s : ℤ)).obj (T.N 0)), pullOperator θ (S.N 0) s x = q ^ s • x)

include hq

omit hT in
theorem pullOperator_N (j i : ℕ) (hi : i ≤ j) {s : ℤ} (hs : s = j + i)
    (x : (F.shift s).obj (T.N i)) : pullOperator θ (S.N i) s x = q ^ j • x := by
  induction i generalizing s with
  | zero =>
    obtain rfl : s = j := by simpa using hs
    exact hq j x
  | succ i ih =>
    have h1 := subsingleton_koszulObj (F := F) (n := n) hF i (s := s) (by push_cast at hs; omega)
    obtain ⟨y, rfl⟩ := (T.exact_bound_incl F i (s - 1) s (by omega) x).mp (h1.elim _ _)
    have h2 := ih (by omega) (s := s - 1) (by push_cast at hs; omega) y
    have h3 := congrArg (fun f => f.hom y) (shiftMap_pullOperator (F := F) (θ := θ) (S.map_bound i)
      (by omega : 1 + (s - 1) = s))
    refine h3.trans ((congrArg (F.shiftMap (T.bound i) (s - 1) s _) h2).trans (map_zsmul _ _ _))

theorem pullOperator_P (j : ℕ) {s : ℤ} (hs : s = 2 * j) (x : (F.shift s).obj (koszulObj E n j)) :
    pullOperator θ (S.P j) s x = q ^ j • x := by
  have h1 := subsingleton_N (F := F) hF hT (j + 1) (s := s) (by push_cast; omega)
  have h2 : Function.Injective ((F.shift s).map (T.proj j)) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨w, rfl⟩ := (T.exact_incl_proj F j s y).mp hy
    exact (congrArg _ (h1.elim w 0)).trans (map_zero _)
  apply h2
  have h3 := congrArg (fun f => f.hom x) (map_pullOperator (F := F) (θ := θ) (S.map_proj j) s)
  refine h3.symm.trans ((pullOperator_N hF S hq j j le_rfl (by omega) _).trans
    (map_zsmul _ _ _).symm)

/-- The action on the terms of a tower is determined by the action on a functor that vanishes on all
shifts of `E` but one and is faithful on the endomorphisms of `E`. -/
theorem selfMap_koszulπ [Φ.Additive] (e : Φ.obj E ≅ E) [IsIso θ]
    (he : pullOperator θ e.hom (0 : ℤ) = 𝟙 _)
    (hE : ∀ f : E ⟶ E, (F.shift (0 : ℤ)).map f = 0 → f = 0) (j : ℕ) (J : Sets n j) :
    S.P j ≫ koszulπ J = q ^ j •
      (ShiftedHom.map (koszulπ J : ShiftedHom _ E ((-2 : ℤ) * j)) Φ ≫
        (shiftFunctor C _).map e.hom) := by
  let r : ℤ := -2 * j
  have hs : r + 2 * j = 0 := by ring
  rw [← sub_eq_zero]
  set D : ShiftedHom (Φ.obj (koszulObj E n j)) E r := _ - _ with hD
  have h1 : F.shiftMap D (2 * j) 0 hs = 0 := by
    rw [← cancel_epi ((pullTrans θ (2 * j)).app _), comp_zero]
    have h3 : pullOperator θ (S.P j) (2 * j) = q ^ j • 𝟙 _ := by
      ext x
      refine (pullOperator_P hF hT S hq j rfl x).trans ?_
      rw [ModuleCat.hom_zsmul]
      rfl
    have h4 : (pullTrans θ (2 * j)).app _ ≫ F.shiftMap (ShiftedHom.map (koszulπ J) Φ ≫
        (shiftFunctor C r).map e.hom) (2 * j) 0 hs = F.shiftMap (koszulπ J) _ _ hs := by
      rw [F.shiftMap_comp, ← Category.assoc, ← shiftMap_comp_pullTrans, Category.assoc]
      exact (congrArg _ he).trans (Category.comp_id _)
    rw [hD, Functor.shiftMap, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
      Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, sub_eq_zero]
    refine Eq.trans ?_ (congrArg (q ^ j • ·) h4).symm
    refine Eq.trans ?_ ((congrArg (· ≫ F.shiftMap (koszulπ J) _ _ hs) h3).trans
      ((Preadditive.zsmul_comp _ _ _).trans (congrArg (q ^ j • ·) (Category.id_comp _))))
    rw [pullOperator, Category.assoc, ← F.shiftMap_comp']
    rfl
  have h2 (J' : Sets n j) : Φ.map (koszulι J') ≫ D = 0 := by
    let w := (Φ.commShiftIso r).app E ≪≫ (shiftFunctor C r).mapIso e
    obtain ⟨f, hf⟩ := (shiftFunctor C r).map_surjective (w.inv ≫ Φ.map (koszulι J') ≫ D)
    have h3 : (F.shift (0 : ℤ)).map f = 0 := by
      rw [← cancel_epi ((F.shiftIso _ _ _ hs).hom.app E), ← F.shiftIso_hom_naturality, hf,
        comp_zero, ← Category.assoc w.inv, Functor.map_comp, Category.assoc]
      exact (congrArg _ h1).trans comp_zero
    rw [hE f h3, Functor.map_zero, eq_comm, ← cancel_epi w.hom, Iso.hom_inv_id_assoc] at hf
    rw [hf, comp_zero]
  have h4 := congrArg (Φ.map · ≫ D) (sum_koszulπ_koszulι (E := E) (n := n) j)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_sum, Preadditive.sum_comp,
    Functor.map_comp, Category.assoc, h2, comp_zero, Finset.sum_const_zero] at h4
  exact h4.symm

end Fibre

section Action

variable (d) in
/-- The object `U` is the first object of a finite tower of triangles on which `Φ` acts: on `U` by
`b`, and on the summands of the `j`-th term by `e`, multiplied by `2 ^ j`. -/
def HasKoszulTower {U : C} (b : Φ.obj U ⟶ U) : Prop :=
  ∃ T : TriangleTower d, (∃ m, ∀ j, m ≤ j → IsZero (T.N j)) ∧ ∃ (i : T.N 0 ≅ U) (S : T.SelfMap Φ),
    S.N 0 ≫ i.hom = Φ.map i.hom ≫ b ∧ ∀ j J, S.P j ≫ koszulπ J = (2 : ℤ) ^ j •
      (ShiftedHom.map (koszulπ J : ShiftedHom _ E ((-2 : ℤ) * j)) Φ ≫ (shiftFunctor C _).map e)

theorem HasKoszulTower.of_iso {e : Φ.obj E ⟶ E} {U V : C} {b : Φ.obj U ⟶ U} {b' : Φ.obj V ⟶ V}
    (h : HasKoszulTower e d b) (i : V ≅ U) (hi : b' ≫ i.hom = Φ.map i.hom ≫ b) :
    HasKoszulTower e d b' := by
  obtain ⟨T, hT, i', S, hS, hS'⟩ := h
  refine ⟨T, hT, i' ≪≫ i.symm, S, ?_, hS'⟩
  rw [← cancel_mono i.hom, Category.assoc, Category.assoc, hi, ← Φ.map_comp_assoc]
  simpa using hS

end Action

end StatementNotions.WebsterWilliamson
