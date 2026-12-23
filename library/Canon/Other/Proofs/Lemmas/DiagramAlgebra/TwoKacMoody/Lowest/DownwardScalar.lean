import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Components
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.DownwardEval
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedImage
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.UpwardScalar

/-!
# Downward strands on restricted modules

In a tensor product of two lowest representations an element of `R(ν')` on downward strands acts on
the pure block of one sequence through a map of the arguments, which multiplies the restricted
module of the other sequence by the entry of the element in the cyclotomic quotient of the second
factor.

## Main definitions

* `Canon.KLR.Cyclotomic.readSeq`: an element of the restriction along a downward sequence as an
  element of the module.

## Main statements

* `Canon.KLR.Cyclotomic.exists_downIncl_entry`
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR.Cyclotomic

universe u v

open SizeAlgebra SignedIndex TwoKacMoody TwoKacMoody.Action CategorifiedQuantumGroup TwoPresentation
open GradedTwoQuiver hiding degree source target

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {ν' : I →₀ ℕ}

/-! ### Colours of restricted modules -/

/-- An element read from a word of restrictions has the colours of the word read from the right. -/
lemma E_smul_readDown {a : I → Polynomial k} : ∀ (q : List I) (Y : Modules P a) (y : downObj q Y 0),
    cyclotomicMk P q.length a (E P q.reverse) • readDown q Y q.length y = readDown q Y q.length y
  | [], Y, y => by
    rw [List.reverse_nil, E_nil]
    exact (congrArg (· • _) (map_one (cyclotomicMk P 0 a))).trans (one_smul _ _)
  | i :: q, Y, y => by
    rw [List.reverse_cons]
    show cyclotomicMk P (q.length + 1) a (E P (q.reverse ++ [i])) •
      readStep i Y q.length (readDown q ((restrict i).obj Y) q.length y) =
        readStep i Y q.length (readDown q ((restrict i).obj Y) q.length y)
    rw [← lastColour_mul_addStrandQuot_E (List.length_reverse) i, mul_smul, ← readStep_smul,
      E_smul_readDown q _ y]
    exact (readDown q ((restrict i).obj Y) q.length y).2

variable {X₀ : Type*} [AddCommGroup X₀] [Module.Free ℤ X₀] [Module.Finite ℤ X₀]
  {R : RootDatum D X₀} {a₁ a₂ : I → Polynomial k}
  {Pr₁ : ObjectProperty (Modules P a₁)} {h₁ : ∀ s M, Pr₁ M → Pr₁ (((lowestAction P a₁).G s).obj M)}
  {Pr₂ : ObjectProperty (Modules P a₂)} {h₂ : ∀ s M, Pr₂ M → Pr₂ (((lowestAction P a₂).G s).obj M)}
  {S : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I}
  {X : MixedCrossings (onValues h₁ Pr₂) (onArguments Pr₁ h₂)}
  {HW : Presheaves Pr₁ Pr₂ → X₀ → Prop}

omit [Module.Free ℤ X₀] [Module.Finite ℤ X₀] in
/-- The restriction along a downward sequence. -/
lemma backObj_downwardSequence (s : Seq ν') (Y : Pr₂.FullSubcategory) :
    ((subAction h₂).backObj (downwardSequence s) Y).obj = downObj s.1.reverse Y.obj := by
  rw [downwardSequence_eq_map_neg rfl]
  exact backObj_obj _ Y

/-- An element of the restriction along a downward sequence as an element of the module. -/
def readSeq (s : Seq ν') (Y : Pr₂.FullSubcategory) (n : ℕ) :
    ((subAction h₂).backObj (downwardSequence s) Y).obj 0 →+ Y.obj n :=
  (readDown s.1.reverse Y.obj n).comp
    ((eqToHom (backObj_downwardSequence s Y)) 0).hom.toAddMonoidHom

lemma E_smul_readDown_rev (s : Seq ν') (Y : Modules P a₂) (y : downObj s.1.reverse Y 0) :
    cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (KLR.e P s)) •
      readDown s.1.reverse Y (size ν') y = readDown s.1.reverse Y (size ν') y := by
  have key : ∀ (q : List I) (n : ℕ) (_ : q.length = n) (z : downObj q Y 0),
      cyclotomicMk P n a₂ (E P q.reverse) • readDown q Y n z = readDown q Y n z := by
    rintro q _ rfl z
    exact E_smul_readDown q Y z
  have h := key s.1.reverse (size ν') (by simp) y
  rw [List.reverse_reverse] at h
  rw [← E_eq_sizeIncl]
  exact h

lemma E_smul_readSeq (s : Seq ν') (Y : Pr₂.FullSubcategory)
    (y : ((subAction h₂).backObj (downwardSequence s) Y).obj 0) :
    cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (KLR.e P s)) • readSeq s Y (size ν') y =
      readSeq s Y (size ν') y :=
  E_smul_readDown_rev s Y.obj _

lemma E_smul_readBack {s : Seq ν'} {q : List I} (hq : s.1.reverse = q) (Y : Pr₂.FullSubcategory)
    (y : ((subAction h₂).backObj (q.map neg) Y).obj 0) :
    cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (KLR.e P s)) • readBack q Y (size ν') y =
      readBack q Y (size ν') y := by
  subst hq
  exact E_smul_readDown_rev s Y.obj _

/-! ### The action on the blocks -/

variable (T : Blocks X S) (R : RootDatum D X₀) (lam : X₀) (N : Presheaves Pr₁ Pr₂)
  (Y : Pr₂.FullSubcategory)

/-- A map of values is given by a map of arguments that multiplies what is read by a scalar. -/
def IsReadBy (s t : Seq ν')
    (f : S.pathObj (downwardSequence s) N ⟶ S.pathObj (downwardSequence t) N)
    (c : CyclotomicAlgebra P (size ν') a₂) : Prop :=
  ∃ G : (subAction h₂).backObj (downwardSequence t) Y ⟶
      (subAction h₂).backObj (downwardSequence s) Y,
    downIncl T (downwardSequence s) N Y ≫ (valueAt Y).map f =
      valueMap N G ≫ downIncl T (downwardSequence t) N Y ∧
    ∀ y, readSeq s Y (size ν') ((G.hom 0).hom y) = c • readSeq t Y (size ν') y

variable {T R lam N Y}

lemma valueMap_add {Y' : Pr₂.FullSubcategory} (g g' : Y' ⟶ Y) :
    valueMap N (g + g') = valueMap N g + valueMap N g' :=
  congrArg InducedCategory.Hom.hom (N.obj.map_add (f := g.op) (g := g'.op))

lemma valueMap_smul {Y' : Pr₂.FullSubcategory} (c : k) (g : Y' ⟶ Y) :
    valueMap N (c • g) = c • valueMap N g :=
  congrArg InducedCategory.Hom.hom (N.map_op_smul g c)

lemma valueMap_zero {Y' : Pr₂.FullSubcategory} : valueMap N (0 : Y' ⟶ Y) = 0 :=
  congrArg InducedCategory.Hom.hom (N.obj.map_zero _ _)

lemma valueMap_id : valueMap N (𝟙 Y) = 𝟙 _ :=
  congrArg InducedCategory.Hom.hom (N.obj.map_id _)

lemma isReadBy_zero (s t : Seq ν') : IsReadBy T N Y s t 0 0 := by
  refine ⟨0, ?_, fun y => ?_⟩
  · rw [Functor.map_zero, valueMap_zero, Limits.comp_zero, Limits.zero_comp]
  · exact (map_zero (readSeq s Y (size ν'))).trans (zero_smul _ _).symm

lemma IsReadBy.add {s t : Seq ν'} {f f'} {c c'} (h : IsReadBy T N Y s t f c)
    (h' : IsReadBy T N Y s t f' c') : IsReadBy T N Y s t (f + f') (c + c') := by
  obtain ⟨G, e, hG⟩ := h
  obtain ⟨G', e', hG'⟩ := h'
  refine ⟨G + G', ?_, fun y => ?_⟩
  · rw [Functor.map_add, valueMap_add, Preadditive.comp_add, Preadditive.add_comp, e, e']
  · show readSeq s Y (size ν') ((G.hom 0).hom y + (G'.hom 0).hom y) = _
    rw [map_add, hG, hG', add_smul]

lemma IsReadBy.smul {s t : Seq ν'} {f} {c} (r : k) (h : IsReadBy T N Y s t f c) :
    IsReadBy T N Y s t (r • f) (r • c) := by
  obtain ⟨G, e, hG⟩ := h
  refine ⟨r • G, ?_, fun y => ?_⟩
  · rw [Functor.map_smul, valueMap_smul, Linear.comp_smul, Linear.smul_comp, e]
  · show readDown s.1.reverse Y.obj (size ν') ((eqToHom (backObj_downwardSequence s Y) 0).hom
      (algebraMap k (CyclotomicAlgebra P 0 a₂) r • (G.hom 0).hom y)) = _
    rw [LinearMap.map_smul, readDown_smul, Algebra.smul_def, mul_smul]
    exact congrArg _ (hG y)

lemma IsReadBy.comp {s r t : Seq ν'} {f f'} {c c'} (h : IsReadBy T N Y s r f c)
    (h' : IsReadBy T N Y r t f' c') : IsReadBy T N Y s t (f ≫ f') (c * c') := by
  obtain ⟨G, e, hG⟩ := h
  obtain ⟨G', e', hG'⟩ := h'
  refine ⟨G' ≫ G, ?_, fun y => ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, e, Category.assoc, e', ← Category.assoc,
      valueMap_comp]
  · show readSeq s Y (size ν') ((G.hom 0).hom ((G'.hom 0).hom y)) = _
    rw [hG, hG', mul_smul]

lemma isReadBy_sum {α : Type*} (A : Finset α) {s t : Seq ν'}
    {f : α → (S.pathObj (downwardSequence s) N ⟶ S.pathObj (downwardSequence t) N)}
    {c : α → CyclotomicAlgebra P (size ν') a₂} (h : ∀ r ∈ A, IsReadBy T N Y s t (f r) (c r)) :
    IsReadBy T N Y s t (∑ r ∈ A, f r) (∑ r ∈ A, c r) := by
  induction A using Finset.induction_on with
  | empty => simpa using isReadBy_zero s t
  | insert r A hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    exact (h r (Finset.mem_insert_self r A)).add
      (ih fun r' hr' => h r' (Finset.mem_insert_of_mem hr'))

/-- A statement about two words of restrictions carries over to sequences equal to them. -/
lemma isReadBy_of_map_neg {s t : Seq ν'} {p q : List I} (hp : s.1.reverse = p)
    (hq : t.1.reverse = q)
    {f : S.pathObj (downwardSequence s) N ⟶ S.pathObj (downwardSequence t) N}
    {c : CyclotomicAlgebra P (size ν') a₂}
    (h : ∃ G : (subAction h₂).backObj (q.map neg) Y ⟶ (subAction h₂).backObj (p.map neg) Y,
      downIncl T (p.map neg) N Y ≫ (valueAt Y).map
          (eqToHom (congrArg (S.pathObj · N) (downwardSequence_eq_map_neg hp).symm) ≫ f ≫
            eqToHom (congrArg (S.pathObj · N) (downwardSequence_eq_map_neg hq))) =
        valueMap N G ≫ downIncl T (q.map neg) N Y ∧
      ∀ y, readBack p Y (size ν') ((G.hom 0).hom y) = c • readBack q Y (size ν') y) :
    IsReadBy T N Y s t f c := by
  subst hp hq
  obtain ⟨G, hG₁, hG₂⟩ := h
  suffices H : ∀ (u v : SignedSequence I) (hu : u = s.1.reverse.map neg)
      (hv : v = t.1.reverse.map neg) (f : S.pathObj u N ⟶ S.pathObj v N),
      downIncl T (s.1.reverse.map neg) N Y ≫ (valueAt Y).map
          (eqToHom (congrArg (S.pathObj · N) hu.symm) ≫ f ≫
            eqToHom (congrArg (S.pathObj · N) hv)) =
        valueMap N G ≫ downIncl T (t.1.reverse.map neg) N Y →
      ∀ (eu : ((subAction h₂).backObj u Y).obj = downObj s.1.reverse Y.obj)
        (ev : ((subAction h₂).backObj v Y).obj = downObj t.1.reverse Y.obj),
      ∃ G' : (subAction h₂).backObj v Y ⟶ (subAction h₂).backObj u Y,
        downIncl T u N Y ≫ (valueAt Y).map f = valueMap N G' ≫ downIncl T v N Y ∧
        ∀ y, readDown s.1.reverse Y.obj (size ν') (((eqToHom eu) 0).hom ((G'.hom 0).hom y)) =
          c • readDown t.1.reverse Y.obj (size ν') (((eqToHom ev) 0).hom y) from
    H _ _ (downwardSequence_eq_map_neg rfl) (downwardSequence_eq_map_neg rfl) f hG₁
      (backObj_downwardSequence s Y) (backObj_downwardSequence t Y)
  rintro u v rfl rfl f hf eu ev
  refine ⟨G, ?_, hG₂⟩
  simpa using hf

variable [P.IsCyclic]

variable (T R lam N Y) in
/-- The element acts on all blocks by its entries. -/
def ActsDown (b : KLRAlgebra P ν') : Prop :=
  ∀ s t : Seq ν', IsReadBy T N Y s t
    (pathEntry (toRouquier R P) S N (downwardKLR R P lam ν' b) s t)
    (cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (KLR.e P s * b * KLR.e P t)))

variable (hS : S.IsRepresentation R.toGeneralized P.Q HW) (hN : HW N lam)

include hS hN

/-- The entries of a single combination of diagrams between downward sequences. -/
lemma pathEntry_downward_single {u v : Seq ν'} {f : (quiver R).DiagramAlgebra k}
    (hf : f ∈ (quiver R).diagrams k (downwardSequence u) (downwardSequence v)) (s t : Seq ν') :
    pathEntry (toRouquier R P) S N
        (PathRing.mk (lam := lam) (PathRing.single (S := presentation R P) u v f hf)) s t =
      if u = s ∧ v = t then
        actionHom (toRouquier R P) S lam N (downwardSequence s) (downwardSequence t) f else 0 :=
  pathEntry_single (respects_toRouquier R P) hS hN hf s t

lemma ActsDown.add {p q : KLRAlgebra P ν'} (hp : ActsDown T R lam N Y p)
    (hq : ActsDown T R lam N Y q) : ActsDown T R lam N Y (p + q) := by
  intro s t
  rw [map_add, pathEntry_add (respects_toRouquier R P) hS hN, mul_add, add_mul, map_add, map_add]
  exact (hp s t).add (hq s t)

lemma actsDown_zero : ActsDown T R lam N Y (0 : KLRAlgebra P ν') := by
  intro s t
  rw [map_zero, pathEntry_zero (respects_toRouquier R P) hS hN, mul_zero, zero_mul, map_zero,
    map_zero]
  exact isReadBy_zero s t

lemma ActsDown.smul {p : KLRAlgebra P ν'} (r : k) (hp : ActsDown T R lam N Y p) :
    ActsDown T R lam N Y (r • p) := by
  intro s t
  rw [map_smul, pathEntry_smul (respects_toRouquier R P) hS hN, mul_smul_comm, smul_mul_assoc,
    map_smul, map_smul]
  exact (hp s t).smul r

lemma actsDown_sum {α : Type*} (A : Finset α) {f : α → KLRAlgebra P ν'}
    (h : ∀ u ∈ A, ActsDown T R lam N Y (f u)) : ActsDown T R lam N Y (∑ u ∈ A, f u) :=
  Finset.sum_induction f _ (fun _ _ hp hq => hp.add hS hN hq) (actsDown_zero hS hN) h

lemma ActsDown.mul {p q : KLRAlgebra P ν'} (hp : ActsDown T R lam N Y p)
    (hq : ActsDown T R lam N Y q) : ActsDown T R lam N Y (p * q) := by
  intro s t
  have e : KLR.e P s * (p * q) * KLR.e P t =
      ∑ r, (KLR.e P s * p * KLR.e P r) * (KLR.e P r * q * KLR.e P t) := by
    calc _ = KLR.e P s * p * (∑ r, KLR.e P r) * (q * KLR.e P t) := by
          rw [sum_e, mul_one]; simp [mul_assoc]
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => rw [← e_mul_self (P := P) r]
          simp [mul_assoc]
  rw [map_mul, pathEntry_mul (respects_toRouquier R P) hS hN]
  simp only [e, map_sum]
  refine isReadBy_sum _ fun r _ => ?_
  rw [sizeIncl_mul, map_mul]
  exact (hp s r).comp (hq r t)

lemma actsDown_e (u : Seq ν') : ActsDown T R lam N Y (KLR.e P u) := by
  intro s t
  rw [downwardKLR_e, PathRing.unit, pathEntry_downward_single hS hN]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [e_mul_self, e_mul_self, actionHom_apply, map_one, eval_one]
    refine ⟨𝟙 _, ?_, fun y => (E_smul_readSeq u Y y).symm⟩
    rw [CategoryTheory.Functor.map_id, valueMap_id, Category.comp_id, Category.id_comp]
  · have h0 : KLR.e P s * KLR.e P u * KLR.e P t = 0 := by
      rcases eq_or_ne s u with h' | h'
      · rw [mul_assoc, e_mul_of_ne P fun e => h ⟨h'.symm, e⟩, mul_zero]
      · rw [e_mul_of_ne P h', zero_mul]
    rw [h0, map_zero, map_zero]
    exact isReadBy_zero s t



lemma actsDown_x_mul_e (b : ℕ) (u : Seq ν') :
    ActsDown T R lam N Y (KLR.x P ν' b * KLR.e P u) := by
  by_cases hb : b < u.1.length
  swap
  · rw [KLR.x_out P (by rw [← u.length_eq]; omega), zero_mul]
    exact actsDown_zero hS hN
  obtain ⟨l, i, r, hu, rfl⟩ := TwoPresentation.KLRStrands.exists_eq_append u.1 hb
  have hw : u.1.reverse = r.reverse ++ i :: l.reverse := by simp [hu]
  have hmem : (quiver R).slice k (r.reverse.map neg) (Generator.dot (neg i)) (l.reverse.map neg) ∈
      (quiver R).diagrams k (downwardSequence u) (downwardSequence u) :=
    slice_mem_diagrams_of_eq _ _ _
      (by simp [downwardSequence_eq_map_neg hw, CategorifiedQuantumGroup.Generator.source])
      (by simp [downwardSequence_eq_map_neg hw, CategorifiedQuantumGroup.Generator.target])
  intro s t
  rw [← List.length_reverse (as := l), downwardKLR_x_mul_e u hw hmem,
    pathEntry_downward_single hS hN]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine isReadBy_of_map_neg hw hw ?_
    have e₁ : S.pathObj (downwardSequence u) N = S.pathObj (r.reverse.map neg)
        ((S.G (neg i)).obj (S.pathObj (l.reverse.map neg) N)) := by
      simp [downwardSequence_eq_map_neg hw, pathObj_append]
    obtain ⟨G, hG, hG'⟩ := downIncl_mateDot T r.reverse l.reverse i N Y rfl
      (by simp [pathObj_append]) (by simp [pathObj_append])
    refine ⟨G, ?_, fun y => ?_⟩
    · rw [← hG]
      rw [actionHom_slice_downDot (A := S) r.reverse l.reverse i
        ((downwardSequence_eq_map_neg hw).trans (by simp)) e₁ e₁.symm]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · rw [e_mul_dot_mul_e, ← X_mul_sizeIncl, map_mul, mul_smul]
      exact (hG' _ y).trans (congrArg (_ • ·) (E_smul_readBack hw Y y).symm)
  · rw [e_mul_dot_mul_e_of_ne _ fun e => h ⟨e.1.symm, e.2⟩, map_zero, map_zero]
    exact isReadBy_zero s t

lemma actsDown_tau_mul_e (b : ℕ) (u : Seq ν') :
    ActsDown T R lam N Y (KLR.tau P ν' b * KLR.e P u) := by
  by_cases hb : b + 1 < u.1.length
  swap
  · rw [KLR.tau_out P (by rw [← u.length_eq]; omega), zero_mul]
    exact actsDown_zero hS hN
  obtain ⟨l, r, i, j, hu, rfl⟩ := exists_eq_append_of_lt (l := u.1) (a := b) hb
  have hv : (u.swap l.length).1 = l ++ j :: i :: r := Seq.swap_val_append hu rfl
  have hw : (u.swap l.length).1.reverse = r.reverse ++ i :: j :: l.reverse := by simp [hv]
  have hw' : u.1.reverse = r.reverse ++ j :: i :: l.reverse := by simp [hu]
  have hmem : (quiver R).slice k (r.reverse.map neg) (Generator.crossDown i j)
      (l.reverse.map neg) ∈ (quiver R).diagrams k (downwardSequence (u.swap l.length))
        (downwardSequence u) :=
    slice_mem_diagrams_of_eq _ _ _
      (by simp [downwardSequence_eq_map_neg hw, CategorifiedQuantumGroup.Generator.source])
      (by simp [downwardSequence_eq_map_neg hw', CategorifiedQuantumGroup.Generator.target])
  intro s t
  have hd := downwardKLR_tau_mul_e (R := R) (P := P) (lam := lam) (u.swap l.length) u hw hw' hmem
  rw [List.length_reverse] at hd
  rw [hd, pathEntry_downward_single hS hN]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine isReadBy_of_map_neg hw hw' ?_
    have e₁ : S.pathObj (downwardSequence (u.swap l.length)) N = S.pathObj (r.reverse.map neg)
        ((S.G (neg i)).obj ((S.G (neg j)).obj (S.pathObj (l.reverse.map neg) N))) := by
      simp [downwardSequence_eq_map_neg hw, pathObj_append]
    have e₂ : S.pathObj (r.reverse.map neg)
        ((S.G (neg j)).obj ((S.G (neg i)).obj (S.pathObj (l.reverse.map neg) N))) =
          S.pathObj (downwardSequence u) N := by
      simp [downwardSequence_eq_map_neg hw', pathObj_append]
    obtain ⟨G, hG, hG'⟩ := downIncl_mateCross T r.reverse l.reverse i j N Y rfl rfl
      (by simp [pathObj_append]) (by simp [pathObj_append])
    refine ⟨G, ?_, fun y => ?_⟩
    · rw [← hG]
      rw [actionHom_slice_downCross (A := S) r.reverse l.reverse i j
        ((downwardSequence_eq_map_neg hw).trans (by simp))
        ((downwardSequence_eq_map_neg hw').trans (by simp)) e₁ e₂]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · rw [e_mul_cross_mul_e, ← T_mul_sizeIncl, map_mul, mul_smul, E_smul_readBack hw' Y]
      exact (hG' _ y).trans (by rw [List.length_reverse])
  · rw [e_mul_cross_mul_e_of_ne _ fun e => h ⟨e.1.symm, e.2⟩, map_zero, map_zero]
    exact isReadBy_zero s t

lemma actsDown (b : KLRAlgebra P ν') : ActsDown T R lam N Y b := by
  induction b using KLR.induction with
  | e u => exact actsDown_e hS hN u
  | add p q hp hq => exact hp.add hS hN hq
  | mul p q hp hq => exact hp.mul hS hN hq
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← sum_e]
    exact (actsDown_sum hS hN _ fun u _ => actsDown_e hS hN u).smul hS hN c
  | x b =>
    rw [← mul_one (KLR.x P ν' b), ← sum_e, Finset.mul_sum]
    exact actsDown_sum hS hN _ fun u _ => actsDown_x_mul_e hS hN b u
  | tau b =>
    rw [← mul_one (KLR.tau P ν' b), ← sum_e, Finset.mul_sum]
    exact actsDown_sum hS hN _ fun u _ => actsDown_tau_mul_e hS hN b u

/-- An element of `R(ν')` on downward strands maps the block of `s` to that of `t` through a map of
arguments that reads as its entry. -/
theorem exists_downIncl_entry (T : Blocks X S) (Y : Pr₂.FullSubcategory) (b : KLRAlgebra P ν')
    (s t : Seq ν') :
    ∃ G : (subAction h₂).backObj (downwardSequence t) Y ⟶
        (subAction h₂).backObj (downwardSequence s) Y,
      downIncl T (downwardSequence s) N Y ≫
          (valueAt Y).map (pathEntry (toRouquier R P) S N (downwardKLR R P lam ν' b) s t) =
        valueMap N G ≫ downIncl T (downwardSequence t) N Y ∧
      ∀ y, readSeq s Y (size ν') ((G.hom 0).hom y) =
        cyclotomicMk P (size ν') a₂ (sizeIncl P ν' (KLR.e P s * b * KLR.e P t)) •
          readSeq t Y (size ν') y :=
  actsDown hS hN b s t

end Canon.KLR.Cyclotomic

end
