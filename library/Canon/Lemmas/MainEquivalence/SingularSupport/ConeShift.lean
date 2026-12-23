import Canon.Lemmas.DerivedGeometry.DGHom.Derivation
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeStep
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport

/-!
# The shift of a module as a quotient of a cone

The cone of the identity of a semifree module is contractible, and its quotient by the module is the
shift by one. The contraction gives the suspension of the module, a cycle of degree one that is
invertible. Maps extend to the cone and its quotient along null homotopies, and the extension
corresponds to the map along suspensions.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.coneProj`: the projection of the cone to the shift.
* `DerivedGeometry.SemifreeModule.shiftCycle`: the suspension.
* `DerivedGeometry.SemifreeModule.exists_coneMap_shiftMap`: the extension of maps.
-/

universe u v

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SemifreeModule

open DGModule (gradedHom homD homCycles homD_apply)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

section

variable {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule) {P : DGModule A}
  (g : N.toDGModule ⟶ P) (h : M.basis → P.carrier) (hh : IsNullHomotopy f g h)

/-- The value of a map out of a cone on the generators of the target. -/
theorem coneLift_gen_inl (j : N.basis) : (coneLift f g h hh).toLinearMap
    ((cone f).gen (Sum.inl j : N.basis ⊕ M.basis)).val = g.toLinearMap (N.gen j).val :=
  (cone f).lift_gen _ _ _ (Sum.inl j : N.basis ⊕ M.basis)

/-- The value of a map out of a cone on the shifted generators. -/
theorem coneLift_gen_inr (i : M.basis) : (coneLift f g h hh).toLinearMap
    ((cone f).gen (Sum.inr i : N.basis ⊕ M.basis)).val = h i :=
  (cone f).lift_gen _ _ _ (Sum.inr i : N.basis ⊕ M.basis)

end

variable (M : SemifreeModule A)

/-- The null homotopy of the inclusion of a module in the cone of its identity. -/
def coneHomotopy : M.toDGModule.carrier →+ (cone (𝟙 M.toDGModule)).toDGModule.carrier :=
  coneShift (N := M)

/-- The null homotopy has degree one. -/
theorem coneHomotopy_mem :
    M.coneHomotopy ∈ gradedHom M.toDGModule (cone (𝟙 M.toDGModule)).toDGModule 1 := by
  refine ⟨fun {m} (x : M.basis →₀ A.carrier) hx => ?_, fun {e a} ha x => ?_⟩
  · rintro (j | j)
    · have h : coneShift (N := M) x (Sum.inl j) = 0 := by
        simp [coneShift, Finsupp.mapDomain_of_notMem_range]
      exact h ▸ zero_mem _
    · have h : coneShift (N := M) x (Sum.inr j) = Twist.twist A (x j) := by
        simp [coneShift, Finsupp.mapDomain_apply Sum.inr_injective]
      refine h ▸ ?_
      have h' : m + 1 - (cone (𝟙 M.toDGModule)).degree (Sum.inr j : M.basis ⊕ M.basis) =
          m - M.degree j := by
        change m + 1 - (M.degree j + 1) = _
        ring
      rw [h']
      exact Twist.twist_mem (hx j)
  · refine (coneShift_smul (N := M) a x).trans ?_
    rw [Twist.twist_apply ha, one_mul, smul_assoc]
    rfl

/-- The boundary of the null homotopy is the inclusion. -/
theorem homD_coneHomotopy : homD _ _ 1 M.coneHomotopy =
    (coneIncl (𝟙 M.toDGModule)).toLinearMap.toAddMonoidHom := by
  refine AddMonoidHom.ext fun (x : M.basis →₀ A.carrier) => ?_
  have h : (cone (𝟙 M.toDGModule)).toDGModule.d (M.coneHomotopy x) =
      Finsupp.mapDomain Sum.inl x - coneShift (extendD A M.differential x) :=
    extendD_coneShift (𝟙 M.toDGModule) x
  refine (congrArg (· - ((1 : ℤ).negOnePow : ℤ) • M.coneHomotopy (M.toDGModule.d x)) h).trans ?_
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul, sub_neg_eq_add]
  refine (sub_add_cancel (Finsupp.mapDomain Sum.inl x)
    (coneShift (extendD A M.differential x))).trans (Eq.symm ?_)
  exact mapBasis_apply (M := M) (M' := cone (𝟙 M.toDGModule)) Sum.inl (fun _ => rfl)
    (fun _ => rfl) x

/-- The generators of the shift are a null homotopy of the zero map. -/
theorem isNullHomotopy_shift_gen : IsNullHomotopy (𝟙 M.toDGModule)
    (0 : M.toDGModule ⟶ (M.shift 1).toDGModule) fun i => ((M.shift 1).gen i).val := by
  let S := M.shift 1
  let v : M.basis → S.toDGModule.carrier := fun i => (S.gen i).val
  refine ⟨fun i => S.gen_mem i, fun i => ?_⟩
  rw [show S.toDGModule.d (v i) = _ from S.d_gen i,
    show S.differential i = -((M.differential i).mapRange (Twist.twist A) (map_zero _)) by
      ext j
      simp [S, shift, shiftDifferential, suspend, Twist.twistPow]]
  have key : ∀ y : M.basis →₀ A.carrier,
      Finsupp.linearCombination A.carrier v y = y := fun y => by
    rw [Finsupp.linearCombination_apply]
    refine Eq.trans ?_ (Finsupp.sum_single y)
    exact Finsupp.sum_congr fun j _ => smul_single_one _ j
  rw [key]
  exact neg_add_cancel ((M.differential i).mapRange (Twist.twist A) (map_zero _))

/-- The projection of the cone of the identity to the shift. -/
def coneProj : (cone (𝟙 M.toDGModule)).toDGModule ⟶ (M.shift 1).toDGModule :=
  coneLift (𝟙 M.toDGModule) 0 _ M.isNullHomotopy_shift_gen

/-- The shift is the quotient of the cone of the identity by the module. -/
theorem isCellQuotient_coneProj :
    IsCellQuotient (coneIncl (𝟙 M.toDGModule)) M.coneProj Sum.inl
      fun p => (Sum.inr p : M.basis ⊕ M.basis) where
  injective := Sum.inl_injective
  injective_section := Sum.inr_injective
  range_section := Set.compl_range_inl.symm
  degree := fun _ => rfl
  degree_section := fun _ => rfl
  map_gen := mapBasis_gen (M := M) (M' := cone (𝟙 M.toDGModule)) _ _ _
  proj_incl := coneLift_gen_inl _ _ _ M.isNullHomotopy_shift_gen
  proj_gen := coneLift_gen_inr _ _ _ M.isNullHomotopy_shift_gen

/-- A null homotopy of `i`, followed by a map that vanishes on `i`, is a cycle. -/
theorem comp_mem_homCycles_of_homD {P K S : DGModule A} {i : P ⟶ K} {q : K ⟶ S} (hiq : i ≫ q = 0)
    {κ : P.carrier →+ K.carrier} (hκ : κ ∈ gradedHom P K 1)
    (hd : homD P K 1 κ = i.toLinearMap.toAddMonoidHom) :
    q.toLinearMap.toAddMonoidHom.comp κ ∈ homCycles P S 1 := by
  have hq := toAddMonoidHom_mem_homCycles q
  refine ⟨by simpa using DGModule.comp_mem_gradedHom hq.1 hκ, ?_⟩
  change homD P S (1 + 0) _ = 0
  have hq' : homD K S 0 q.toLinearMap.toAddMonoidHom = 0 := hq.2
  rw [DGModule.homD_comp, hq', hd]
  refine AddMonoidHom.ext fun x => ?_
  have h := congrArg (fun f : P ⟶ S => f.toLinearMap x) hiq
  simpa using h

/-- The inverse of a cycle is a cycle. -/
theorem mem_homCycles_of_inverse {P Q : DGModule A} {n : ℤ} (f : homCycles P Q n)
    {g : Q.carrier →+ P.carrier} (hg : g ∈ gradedHom Q P (-n)) (hgf : ∀ x, g (f.1 x) = x)
    (hfg : ∀ y, f.1 (g y) = y) : g ∈ homCycles Q P (-n) := by
  refine ⟨hg, AddMonoidHom.ext fun y => ?_⟩
  have hf : homD P Q n f.1 = 0 := f.2.2
  have h := DFunLike.congr_fun hf (g y)
  rw [homD_apply, hfg, AddMonoidHom.zero_apply, sub_eq_zero] at h
  rw [homD_apply, AddMonoidHom.zero_apply, h, map_zsmul, hgf, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add, neg_add_cancel, Int.negOnePow_zero, Units.val_one, one_smul, sub_self]

/-- The suspension of a module, as a cycle of degree one. -/
def shiftCycle : homCycles M.toDGModule (M.shift 1).toDGModule 1 :=
  ⟨M.coneProj.toLinearMap.toAddMonoidHom.comp M.coneHomotopy,
    comp_mem_homCycles_of_homD M.isCellQuotient_coneProj.incl_comp_proj M.coneHomotopy_mem
      M.homD_coneHomotopy⟩

/-- The suspension takes generators to generators. -/
theorem shiftCycle_gen (i : M.basis) : M.shiftCycle.1 (M.gen i).val = ((M.shift 1).gen i).val := by
  refine Eq.trans (congrArg M.coneProj.toLinearMap ?_) (M.isCellQuotient_coneProj.proj_gen i)
  refine (coneShift_single i 1).trans ?_
  rw [Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- The suspension is invertible. -/
theorem exists_shiftCycle_inverse :
    ∃ t : homCycles (M.shift 1).toDGModule M.toDGModule (-1),
      (∀ x, t.1 (M.shiftCycle.1 x) = x) ∧ ∀ y, M.shiftCycle.1 (t.1 y) = y := by
  let S := M.shift 1
  let t : S.toDGModule.carrier →+ M.toDGModule.carrier := S.extendDeg (-1) fun j => (M.gen j).val
  have ht : t ∈ gradedHom S.toDGModule M.toDGModule (-1) := extendDeg_mem _ fun j => by
    rw [show S.degree j + -1 = M.degree j by simp [S, SemifreeModule.shift]]
    exact M.gen_mem j
  have htg : ∀ j, t (S.gen j).val = (M.gen j).val := fun j => extendDeg_gen (F := S) (-1) _ j
  have h₁ : t.comp M.shiftCycle.1 = AddMonoidHom.id _ :=
    gradedHom_ext M (n := 0) (by simpa using DGModule.comp_mem_gradedHom ht M.shiftCycle.2.1)
      ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩ fun i =>
        (congrArg t (M.shiftCycle_gen i)).trans (htg i)
  have h₂ : M.shiftCycle.1.comp t = AddMonoidHom.id _ :=
    gradedHom_ext S (n := 0) (by simpa using DGModule.comp_mem_gradedHom M.shiftCycle.2.1 ht)
      ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩ fun i =>
        (congrArg M.shiftCycle.1 (htg i)).trans (M.shiftCycle_gen i)
  have h₁' := DFunLike.congr_fun h₁
  have h₂' := DFunLike.congr_fun h₂
  exact ⟨⟨t, mem_homCycles_of_inverse M.shiftCycle ht h₁' h₂'⟩, h₁', h₂'⟩

/-- A map to a module extends to the cone of the identity along a null homotopy. -/
theorem exists_coneMap {P K : DGModule A} {i : P ⟶ K} {κ : P.carrier →+ K.carrier}
    (hκ : κ ∈ gradedHom P K 1) (hd : homD P K 1 κ = i.toLinearMap.toAddMonoidHom)
    (b : M.toDGModule ⟶ P) :
    ∃ b' : (cone (𝟙 M.toDGModule)).toDGModule ⟶ K, coneIncl (𝟙 M.toDGModule) ≫ b' = b ≫ i ∧
      ∀ j : M.basis, b'.toLinearMap
        ((cone (𝟙 M.toDGModule)).gen (Sum.inr j : M.basis ⊕ M.basis)).val =
          κ (b.toLinearMap (M.gen j).val) := by
  let v : M.basis → K.carrier := fun j => κ (b.toLinearMap (M.gen j).val)
  have hκb : κ.comp b.toLinearMap.toAddMonoidHom ∈ gradedHom M.toDGModule K 1 := by
    simpa using DGModule.comp_mem_gradedHom hκ (toAddMonoidHom_mem_homCycles b).1
  have hv : ∀ j, v j ∈ K.deg (M.degree j + 1) := fun j => hκb.1 (M.gen_mem j)
  have hext : M.extendDeg 1 v = κ.comp b.toLinearMap.toAddMonoidHom :=
    gradedHom_ext M (extendDeg_mem 1 hv) hκb fun j => extendDeg_gen 1 v j
  have hh : IsNullHomotopy (𝟙 M.toDGModule) (b ≫ i) v := by
    refine ⟨hv, fun j => ?_⟩
    have h₁ : Finsupp.linearCombination A.carrier v
        ((M.differential j).mapRange (Twist.twist A) (map_zero _)) =
          κ (P.d (b.toLinearMap (M.gen j).val)) := by
      have h₂ := DFunLike.congr_fun hext (M.toDGModule.d (M.gen j).val)
      refine Eq.trans ?_ ((extendDeg_eq_linearCombination 1 v (M.differential j)).symm.trans
        ((congrArg (M.extendDeg 1 v) (M.d_gen j)).symm.trans (h₂.trans (congrArg κ (b.map_d _)))))
      refine congrArg (Finsupp.linearCombination A.carrier v) (Finsupp.ext fun l => ?_)
      simp [suspend, Twist.twist_eq_twistPow]
    have h₂ := DFunLike.congr_fun hd (b.toLinearMap (M.gen j).val)
    rw [homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
      sub_neg_eq_add] at h₂
    rw [h₁]
    exact h₂
  exact ⟨coneLift _ _ v hh, coneIncl_coneLift _ _ _ hh, coneLift_gen_inr _ _ _ hh⟩

/-- A map to a module extends to the cone of the identity and its quotient along a null
homotopy. -/
theorem exists_coneMap_shiftMap {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (M : SemifreeModule R.1.obj)
    {P K S : SemifreeModule R.1.obj} {i : P.toDGModule ⟶ K.toDGModule}
    {q : K.toDGModule ⟶ S.toDGModule} (hiq : i ≫ q = 0)
    {κ : P.toDGModule.carrier →+ K.toDGModule.carrier}
    (hκ : κ ∈ gradedHom P.toDGModule K.toDGModule 1)
    (hd : homD P.toDGModule K.toDGModule 1 κ = i.toLinearMap.toAddMonoidHom)
    (b : M.toDGModule ⟶ P.toDGModule) :
    ∃ (b' : (cone (𝟙 M.toDGModule)).toDGModule ⟶ K.toDGModule)
      (b'' : (M.shift 1).toDGModule ⟶ S.toDGModule), coneIncl (𝟙 M.toDGModule) ≫ b' = b ≫ i ∧
        M.coneProj ≫ b'' = b' ≫ q ∧ ∀ x, b''.toLinearMap (M.shiftCycle.1 x) =
          q.toLinearMap (κ (b.toLinearMap x)) := by
  obtain ⟨b', hb', hb'r⟩ := M.exists_coneMap hκ hd b
  obtain ⟨t, ht, -⟩ := M.exists_shiftCycle_inverse
  obtain ⟨b'', hb''⟩ := exists_homCycleOfHom_eq (R := R) (P := M.shift 1) (Q := S)
    ⟨(((q.toLinearMap.toAddMonoidHom.comp κ).comp b.toLinearMap.toAddMonoidHom)).comp t.1,
      DGModule.comp_mem_homCycles (neg_add_cancel 1) (DGModule.comp_mem_homCycles (zero_add 1)
        (comp_mem_homCycles_of_homD hiq hκ hd) (toAddMonoidHom_mem_homCycles b)) t.2⟩
  have hs (x) : b''.toLinearMap (M.shiftCycle.1 x) = q.toLinearMap (κ (b.toLinearMap x)) :=
    (DFunLike.congr_fun (congrArg Subtype.val hb'') _).trans
      (congrArg (fun y => q.toLinearMap (κ (b.toLinearMap y))) (ht x))
  refine ⟨b', b'', hb', (cone _).hom_ext ?_, hs⟩
  have hq := M.isCellQuotient_coneProj
  rintro (j | j)
  · refine ((congrArg b''.toLinearMap (hq.proj_incl j)).trans (map_zero _)).trans (Eq.symm ?_)
    refine (congrArg (fun y => q.toLinearMap (b'.toLinearMap y)) (hq.map_gen j)).symm.trans ?_
    refine (congrArg (fun f => q.toLinearMap (DGModule.Hom.toLinearMap f (M.gen j).val))
      hb').trans ?_
    exact congrArg (fun f => DGModule.Hom.toLinearMap f (b.toLinearMap (M.gen j).val)) hiq
  · refine (congrArg b''.toLinearMap ((hq.proj_gen j).trans (M.shiftCycle_gen j).symm)).trans ?_
    exact (hs _).trans (congrArg q.toLinearMap (hb'r j)).symm

end DerivedGeometry.SemifreeModule

end
