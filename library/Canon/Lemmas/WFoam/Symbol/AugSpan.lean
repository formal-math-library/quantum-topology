import Canon.Lemmas.WFoam.Symbol.SkeletonClass
import Canon.Lemmas.WFoam.Symbol.Generated
import Canon.Lemmas.WFoam.EndWens
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The powers of the augmentation ideal among all combinations of foams

The powers `I ^ m` of the augmentation ideal of a circuit algebra of foams live on one skeleton
each. Here they are put together in the space of combinations of all classes of foams
(`WFoamB.augPart`): the disjoint union of combinations in `I ^ m` and `I ^ n` lies in
`I ^ (m + n)` (`WFoamB.juxtClassLin_mem_augPart`), wiring diagrams and auxiliary operations keep
`I ^ m` (`WFoamB.mapDomain_rewire_mem_augPart`, `WFoamB.mapDomain_aux_mem_augPart`), and a
combination on one skeleton lies in this union exactly when it lies in `I ^ m` of the skeleton
(`WFoamB.augPow_of_mapDomain_mem`). The facts about `wTF` and `wTFo` that are used are collected
in `WFoamB.IsFoamData`.
-/

namespace WFoamB

open Diagram AlgStructure

/-- What the circuit algebras of foams have in common: the relations contain equality on a
skeleton, the operations keep valid diagrams valid and commute with keeping crossings, the
diagrams in question (all of them, or those without wens) are kept by all constructions, are
generated, and their foam without crossings depends only on the skeleton. -/
structure IsFoamData {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool)
    (A : Diagram Bool → Prop) : Prop where
  /-- The relations of orientable foams are among the relations. -/
  orel : ∀ d d', ORel d d' → M d d'
  /-- The generators are valid diagrams of the class in question. -/
  gen : ∀ g, (G g).Valid ∧ A (G g)
  /-- The empty diagram is in the class in question. -/
  adm_empty : A Diagram.empty
  /-- Disjoint union keeps the class in question. -/
  adm_juxt : ∀ a b, A a → A b → A (Diagram.juxt a b)
  /-- Wiring diagrams keep the class in question. -/
  adm_rewire : ∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out) (d),
    A d → A (Diagram.rewire D d)
  /-- The operations keep valid diagrams valid. -/
  valid_aux : ∀ i d, d.Valid → (u i d).Valid
  /-- The operations keep the class in question. -/
  adm_aux : ∀ i d, A d → A (u i d)
  /-- Keeping some crossings keeps the class in question. -/
  adm_kept : ∀ d S, A d → A (d.kept S)
  /-- The operations commute with keeping crossings. -/
  commutes : ∀ i d, d.Valid → CommutesKept (u i) d
  /-- The valid diagrams of the class in question are generated. -/
  generated : ∀ d, d.Valid → A d → IsGenerated M u G (classOf M u d)
  /-- The foam without crossings depends only on the skeleton. -/
  skeleton_eq : ∀ a b, a.Valid → b.Valid → (Quot.mk _ a : Skeleton M u) = Quot.mk _ b →
    classOf M u a.skeleton = classOf M u b.skeleton
  /-- A diagram that has wens only when a diagram of the class in question has some is in the
  class. -/
  adm_mono : ∀ d d', A d → (Mark.wen ∈ d'.marks → Mark.wen ∈ d.marks) → A d'
  /-- The class in question consists of all diagrams or of diagrams without wens. -/
  wen : A WFoamB.wen ∨ ∀ d, A d → d.WenFree

/-- The data of the w-tangled foams. -/
theorem isFoamData_wTF : IsFoamData WRel foamAux foamGen fun _ => True where
  orel _ _ h := Or.inl h
  gen g := ⟨by revert g; decide, trivial⟩
  adm_empty := trivial
  adm_juxt _ _ _ _ := trivial
  adm_rewire _ _ _ _ _ := trivial
  valid_aux i _ hd := valid_foamAux hd i
  adm_aux _ _ _ := trivial
  adm_kept _ _ _ := trivial
  commutes i _ hd := commutesKept_foamAux hd i
  generated _ hd _ := isGenerated_classOf_wTF hd
  skeleton_eq _ _ ha hb h := classOf_skeleton_eq_wTF ha hb h
  adm_mono _ _ _ _ := trivial
  wen := Or.inl trivial

/-- The data of the orientable w-tangled foams. -/
theorem isFoamData_wTFo :
    IsFoamData ORel ofoamAux (fun g => foamGen (Sum.inl g)) Diagram.WenFree where
  orel _ _ h := h
  gen g := ⟨by revert g; decide, by revert g; decide⟩
  adm_empty := List.not_mem_nil
  adm_juxt a b ha hb := (wenFree_juxt a b).2 ⟨ha, hb⟩
  adm_rewire _ _ D d hd := (wenFree_rewire D d).2 hd
  valid_aux i _ hd := valid_ofoamAux hd i
  adm_aux i _ hd := wenFree_ofoamAux hd i
  adm_kept _ S hd := hd.kept S
  commutes i _ hd := commutesKept_ofoamAux hd i
  generated _ hd hw := isGenerated_classOf_wTFo hd hw
  skeleton_eq _ _ ha hb h := classOf_skeleton_eq_wTFo ha hb h
  adm_mono _ _ hd h hw := hd (h hw)
  wen := Or.inr fun _ h => h

/-- The wiring diagram with no inputs and no output. -/
def emptyWiring : WiringDiagram [] [] :=
  ⟨fun p => p, fun p => p.elim0, 0⟩

/-- The wiring diagram with no inputs and no output changes nothing. -/
theorem rewire_emptyWiring {σ : Type} (d : Diagram σ) : Diagram.rewire emptyWiring d = d := by
  unfold Diagram.rewire
  split_ifs
  · change Diagram.juxt Diagram.empty d = d
    obtain ⟨e, v, c, s, l, x⟩ := d
    have hm : ∀ w : List Mark, w.map (Mark.map (· + 0)) = w := Mark.map_map_add_zero
    have he : ∀ ε : End, End.map (· + 0) (· + 0) (· + 0) ε = ε := fun ε => by
      rcases ε with i | ⟨k, t⟩ | i <;> rfl
    unfold Diagram.juxt Diagram.empty
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.nil_append,
      Nat.zero_add, List.length_nil, hm, he, List.map_id']
    rfl
  · rfl

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}

/-- Diagrams that are equal on a skeleton are related. -/
theorem IsFoamData.same (h : IsFoamData M u G A) {d d' : Diagram Bool} (hd : d.Valid)
    (hd' : d'.Valid) (hs : Same d d') : M d d' :=
  h.orel d d' ⟨hd, hd', Or.inl hs⟩

/-- The diagrams without wens are in the class in question. -/
theorem IsFoamData.adm_of_wenFree (h : IsFoamData M u G A) {d : Diagram Bool} (hd : d.WenFree) :
    A d :=
  h.adm_mono Diagram.empty d h.adm_empty fun hw => absurd hw hd

/-- Every generated class is the class of a valid diagram of the class in question. -/
theorem IsFoamData.exists_rep (h : IsFoamData M u G A) {x : FoamClass M u}
    (hx : IsGenerated M u G x) : ∃ d, d.Valid ∧ A d ∧ classOf M u d = x := by
  obtain ⟨d, hd, rfl⟩ := hx
  have hd' : d.Valid ∧ A d := by
    refine hd (fun d => d.Valid ∧ A d) h.gen ⟨valid_empty, h.adm_empty⟩ ?_ ?_ ?_
    · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      rw [properJuxt_of_valid ha hb]
      exact ⟨ha.juxt hb, h.adm_juxt a b ha' hb'⟩
    · rintro ins out D a ⟨ha, ha'⟩
      rw [properOp_of_valid ha (ha.rewire D)]
      exact ⟨ha.rewire D, h.adm_rewire ins out D a ha'⟩
    · rintro i a ⟨ha, ha'⟩
      rw [properOp_of_valid ha (h.valid_aux i a ha)]
      exact ⟨h.valid_aux i a ha, h.adm_aux i a ha'⟩
  exact ⟨d, hd'.1, hd'.2, rfl⟩

/-- The skeleton of the class of a valid diagram with some crossings kept is that of the
diagram. -/
theorem skeleton_classOf_kept {d : Diagram Bool} (hd : d.Valid) (S : Finset ℕ) :
    (classOf M u (d.kept S)).skeleton = Quot.mk _ (d.skeleton : Diagram Bool) := by
  have h1 : (classOf M u (d.kept S)).skeleton =
      (Quot.mk _ ((d.kept S).skeleton : Diagram Bool) : Skeleton M u) :=
    Quot.sound (Cong.of _ _ (Or.inr ⟨hd.kept S, rfl⟩))
  rwa [skeleton_kept] at h1

/-- The disjoint union with the class of the empty diagram changes nothing. -/
theorem IsFoamData.juxt_empty (h : IsFoamData M u G A) {x : FoamClass M u}
    (hx : IsGenerated M u G x) : x.juxt (classOf M u Diagram.empty) = x := by
  obtain ⟨d, hd, -, rfl⟩ := h.exists_rep hx
  rw [← classOf_juxt hd valid_empty, Diagram.juxt_empty]

/-- The wiring diagram with no inputs and no output changes no generated class. -/
theorem IsFoamData.rewire_emptyWiring (h : IsFoamData M u G A) {x : FoamClass M u}
    (hx : IsGenerated M u G x) : x.rewire emptyWiring = x := by
  obtain ⟨d, hd, -, rfl⟩ := h.exists_rep hx
  rw [← classOf_rewire _ hd, WFoamB.rewire_emptyWiring]

variable (K : Type*) [Field K]

/-- The disjoint union of several combinations, expanded over the choices of one class in each
of them. -/
theorem foldr_juxtClassLin_ofFn : ∀ {n : ℕ} {ι : Fin n → Type}
    (v : ∀ i, ι i → FoamClass M u) (f : ∀ i, ι i →₀ K),
    (List.ofFn fun i => Finsupp.mapDomain (v i) (f i)).foldr (fun x y => juxtClassLin x y)
      (Finsupp.single (classOf M u Diagram.empty) 1) =
      ∑ a ∈ Fintype.piFinset fun i => (f i).support, (∏ i, f i (a i)) •
        Finsupp.single (FoamClass.juxtAll (List.ofFn fun i => v i (a i))) 1 := by
  intro n
  induction n with
  | zero =>
    intro ι v f
    rw [List.ofFn_zero, List.foldr_nil, Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, List.ofFn_zero]
    rfl
  | succ n ih =>
    intro ι v f
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => v i.succ) fun i => f i.succ,
      Finsupp.mapDomain, map_finsuppSum, LinearMap.finsupp_sum_apply, Finsupp.sum]
    simp only [map_sum, juxtClassLin_single, mul_one, Finsupp.smul_single, smul_eq_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun a => (a 0, Fin.tail a))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine Fintype.mem_piFinset.2 (Fin.cases ?_ fun i => ?_)
      · simpa using h1
      · simpa using Fintype.mem_piFinset.1 h2 i
    · intro a ha
      exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 ha 0,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.1 ha i.succ⟩
    · intro p _
      simp
    · intro a _
      exact Fin.cons_self_tail a
    · intro p _
      rw [Fin.prod_univ_succ, List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_comm]
      rfl

/-- The combinations on the skeleton `α` in the power `I ^ m`, as a subspace. -/
noncomputable def augSubmodule (m : ℕ) (α : GenSkeleton M u G) :
    Submodule K ((presented M u G).Obj α →₀ K) where
  carrier := {f | AugPow (presented M u G) K m α f}
  add_mem' hf hg := AugPow.add (O := presented M u G) m α _ _ hf hg
  zero_mem' := AugPow.zero (O := presented M u G) m α
  smul_mem' c _ hf := AugPow.smul (O := presented M u G) m α c _ hf

/-- The combinations of classes of foams that are sums of members of `I ^ m` on the
skeleta. -/
noncomputable def augPart (K : Type*) [Field K] (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (m : ℕ) :
    Submodule K (FoamClass M u →₀ K) :=
  ⨆ α : GenSkeleton M u G, (augSubmodule K m α).map (Finsupp.lmapDomain K K Subtype.val)

variable {K}

/-- A member of `I ^ m` on a skeleton gives a member of their union. -/
theorem mapDomain_mem_augPart {m : ℕ} {α : GenSkeleton M u G}
    {f : (presented M u G).Obj α →₀ K} (hf : AugPow (presented M u G) K m α f) :
    Finsupp.mapDomain Subtype.val f ∈ augPart K M u G m :=
  Submodule.mem_iSup_of_mem α (Submodule.mem_map_of_mem (f := Finsupp.lmapDomain K K Subtype.val)
    (show f ∈ augSubmodule K m α from hf))

/-- To lie in a subspace it is enough that the members of `I ^ m` on all skeleta do. -/
theorem augPart_le {m : ℕ} {N : Submodule K (FoamClass M u →₀ K)}
    (h : ∀ (α : GenSkeleton M u G) f, AugPow (presented M u G) K m α f →
      Finsupp.mapDomain Subtype.val f ∈ N) : augPart K M u G m ≤ N := by
  refine iSup_le fun α => Submodule.map_le_iff_le_comap.2 fun f hf => ?_
  exact h α f hf

/-- A combination on one skeleton that lies in the union of the powers `I ^ m` lies in `I ^ m`
of its skeleton. -/
theorem augPow_of_mapDomain_mem {m : ℕ} {α : GenSkeleton M u G}
    {f : (presented M u G).Obj α →₀ K}
    (h : Finsupp.mapDomain Subtype.val f ∈ augPart K M u G m) :
    AugPow (presented M u G) K m α f := by
  have hinj : Function.Injective
      (Subtype.val : (presented M u G).Obj α → FoamClass M u) := Subtype.val_injective
  have hle : augPart K M u G m ≤
      (augSubmodule K m α).comap (Finsupp.lcomapDomain Subtype.val hinj) := by
    refine augPart_le fun β g hg => Submodule.mem_comap.2 ?_
    by_cases hβ : β = α
    · subst hβ
      rw [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val g) = g from
        Finsupp.comapDomain_mapDomain _ hinj g]
      exact hg
    · rw [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val g) = 0 from
        Finsupp.ext fun x => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ =>
          hβ (Subtype.ext (y.2.2.symm.trans ((congrArg FoamClass.skeleton hy).trans x.2.2)))]
      exact Submodule.zero_mem _
  have h' := Submodule.mem_comap.1 (hle h)
  rw [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val f) = f from
    Finsupp.comapDomain_mapDomain _ hinj f] at h'
  exact h'

/-- The powers decrease. -/
theorem augPart_antitone {m n : ℕ} (h : m ≤ n) : augPart K M u G n ≤ augPart K M u G m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    exact (augPart_le fun α f hf =>
      mapDomain_mem_augPart (AugPow.anti (O := presented M u G) _ α f hf)).trans ih

/-- A generated class lies in the zeroth power. -/
theorem single_mem_augPart_zero {x : FoamClass M u} (hx : IsGenerated M u G x) (c : K) :
    Finsupp.single x c ∈ augPart K M u G 0 := by
  have h := mapDomain_mem_augPart (AugPow.all (O := presented M u G) (k := K)
    ⟨x.skeleton, x, hx, rfl⟩ (Finsupp.single ⟨x, hx, rfl⟩ c))
  erw [Finsupp.mapDomain_single] at h
  exact h

/-- The difference of two generated classes on one skeleton lies in the first power. -/
theorem sub_mem_augPart_one {x y : FoamClass M u} (hx : IsGenerated M u G x)
    (hy : IsGenerated M u G y) (h : y.skeleton = x.skeleton) :
    Finsupp.single x (1 : K) - Finsupp.single y 1 ∈ augPart K M u G 1 := by
  have hα : ∃ z : FoamClass M u, IsGenerated M u G z ∧ z.skeleton = x.skeleton := ⟨x, hx, rfl⟩
  have h1 : AugPow (presented M u G) K 1 ⟨x.skeleton, hα⟩
      (Finsupp.single ⟨x, hx, rfl⟩ 1 + Finsupp.single ⟨y, hy, h⟩ (-1)) := by
    refine AugPow.aug (O := presented M u G) _ _ ?_
    erw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    exact add_neg_cancel 1
  have h2 := mapDomain_mem_augPart h1
  erw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at h2
  rw [Finsupp.single_neg, ← sub_eq_add_neg] at h2
  exact h2

/-- The action of a wiring diagram on several combinations, on their classes. -/
theorem mapDomain_opLin_wiring
    (D : Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out)
    (l : List (GenSkeleton M u G))
    (f : ∀ i : Fin l.length, (presented M u G).Obj (l.get i) →₀ K) :
    Finsupp.mapDomain Subtype.val ((presented M u G).opLin K (Sum.inl (D, l)) f) =
      Finsupp.mapDomain (FoamClass.rewire D.2.2)
        ((List.ofFn fun i => Finsupp.mapDomain Subtype.val (f i)).foldr
          (fun x y => juxtClassLin x y) (Finsupp.single (classOf M u Diagram.empty) 1)) := by
  rw [foldr_juxtClassLin_ofFn K
      (fun i => (Subtype.val : (presented M u G).Obj (l.get i) → FoamClass M u)) f]
  unfold AlgStructure.opLin
  erw [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr (by rfl) fun a _ => ?_
  erw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  rfl

/-- An auxiliary operation on a combination, on its classes. -/
theorem mapDomain_opLin_aux (i : κ) (α : GenSkeleton M u G)
    (f : ∀ j : Fin [α].length, (presented M u G).Obj ([α].get j) →₀ K) :
    Finsupp.mapDomain Subtype.val ((presented M u G).opLin K (Sum.inr (i, α)) f) =
      Finsupp.mapDomain (FoamClass.aux i)
        (Finsupp.mapDomain Subtype.val (f ⟨0, Nat.zero_lt_one⟩)) := by
  unfold AlgStructure.opLin
  erw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_finsetSum]
  refine Eq.trans ?_ (show (∑ x ∈ (f ⟨0, Nat.zero_lt_one⟩).support,
    Finsupp.single ((FoamClass.aux i ∘ Subtype.val) x) (f ⟨0, Nat.zero_lt_one⟩ x)) = _ from rfl)
  refine Finset.sum_nbij' (fun a => a ⟨0, Nat.zero_lt_one⟩)
    (fun x j => match j with | ⟨0, _⟩ => x) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact Fintype.mem_piFinset.1 ha _
  · intro x hx
    refine Fintype.mem_piFinset.2 fun j => ?_
    match j with
    | ⟨0, _⟩ => exact hx
  · intro a _
    funext j
    match j with
    | ⟨0, _⟩ => rfl
  · intro x _
    rfl
  · intro a _
    erw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Finsupp.smul_single]
    rw [smul_eq_mul, mul_one]
    refine congrArg (Finsupp.single _) ?_
    exact Fin.prod_univ_one _

/-- Auxiliary operations keep the powers. -/
theorem mapDomain_aux_mem_augPart (i : κ) {m : ℕ} {p : FoamClass M u →₀ K}
    (hp : p ∈ augPart K M u G m) :
    Finsupp.mapDomain (FoamClass.aux i) p ∈ augPart K M u G m := by
  refine (augPart_le (N := (augPart K M u G m).comap
    (Finsupp.lmapDomain K K (FoamClass.aux i)))
    fun α f hf => ?_) hp
  let g : ∀ j : Fin [α].length, (presented M u G).Obj ([α].get j) →₀ K :=
    fun j => match j with | ⟨0, _⟩ => f
  have h := mapDomain_mem_augPart (AugPow.op (O := presented M u G) (k := K) (Sum.inr (i, α))
    (fun _ => m) g fun j => match j with | ⟨0, _⟩ => hf)
  rw [mapDomain_opLin_aux i α g] at h
  refine Submodule.mem_comap.2 ?_
  rw [Finsupp.lmapDomain_apply]
  exact (congrArg (augPart K M u G) (Fin.sum_univ_one fun _ : Fin 1 => m)).le h

/-- The disjoint union with the empty diagram changes no combination of generated classes. -/
theorem IsFoamData.juxtClassLin_empty (h : IsFoamData M u G A) {ι : Type}
    {v : ι → FoamClass M u} (hv : ∀ x, IsGenerated M u G (v x)) (f : ι →₀ K) :
    juxtClassLin (Finsupp.mapDomain v f) (Finsupp.single (classOf M u Diagram.empty) 1) =
      Finsupp.mapDomain v f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hx, hy]
  | single x c =>
    rw [Finsupp.mapDomain_single, juxtClassLin_single, mul_one, h.juxt_empty (hv x)]

/-- The wiring diagram with no inputs and no output changes no disjoint union of combinations
of generated classes. -/
theorem IsFoamData.rewire_juxtClassLin (h : IsFoamData M u G A) {ι ι' : Type}
    {v : ι → FoamClass M u} {w : ι' → FoamClass M u} (hv : ∀ x, IsGenerated M u G (v x))
    (hw : ∀ x, IsGenerated M u G (w x)) (f : ι →₀ K) (g : ι' →₀ K) :
    Finsupp.mapDomain (FoamClass.rewire emptyWiring)
      (juxtClassLin (Finsupp.mapDomain v f) (Finsupp.mapDomain w g)) =
      juxtClassLin (Finsupp.mapDomain v f) (Finsupp.mapDomain w g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hx, hy]
  | single x c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [Finsupp.mapDomain_add, map_add, hy, hz]
    | single y c' =>
      simp only [Finsupp.mapDomain_single, juxtClassLin_single]
      rw [h.rewire_emptyWiring ((hv x).juxt (hw y))]

/-- Wiring diagrams keep the powers. -/
theorem mapDomain_rewire_mem_augPart (h : IsFoamData M u G A) {ins : List (List Bool)}
    {out : List Bool} (D : WiringDiagram ins out) {m : ℕ} {p : FoamClass M u →₀ K}
    (hp : p ∈ augPart K M u G m) :
    Finsupp.mapDomain (FoamClass.rewire D) p ∈ augPart K M u G m := by
  refine (augPart_le (N := (augPart K M u G m).comap (Finsupp.lmapDomain K K (FoamClass.rewire D)))
    fun α f hf => ?_) hp
  let g : ∀ j : Fin [α].length, (presented M u G).Obj ([α].get j) →₀ K :=
    fun j => match j with | ⟨0, _⟩ => f
  have h2 := mapDomain_mem_augPart (AugPow.op (O := presented M u G) (k := K)
    (Sum.inl (⟨ins, out, D⟩, [α])) (fun _ => m) g fun j => match j with | ⟨0, _⟩ => hf)
  rw [mapDomain_opLin_wiring ⟨ins, out, D⟩ [α] g] at h2
  rw [Submodule.mem_comap, Finsupp.lmapDomain_apply]
  rw [← h.juxtClassLin_empty (v := Subtype.val) (fun x => x.2.1) f]
  exact (congrArg (augPart K M u G) (Fin.sum_univ_one fun _ : Fin 1 => m)).le h2

/-- The disjoint union of members of `I ^ m` and `I ^ n` is a member of `I ^ (m + n)`. -/
theorem juxtClassLin_mem_augPart (h : IsFoamData M u G A) {m n : ℕ}
    {p q : FoamClass M u →₀ K} (hp : p ∈ augPart K M u G m) (hq : q ∈ augPart K M u G n) :
    juxtClassLin p q ∈ augPart K M u G (m + n) := by
  refine (augPart_le (N := (augPart K M u G (m + n)).comap (juxtClassLin.flip q))
    fun α f hf => ?_) hp
  refine (augPart_le (N := (augPart K M u G (m + n)).comap
    (juxtClassLin (Finsupp.mapDomain Subtype.val f))) fun β g hg => ?_) hq
  let k : ∀ j : Fin [α, β].length, (presented M u G).Obj ([α, β].get j) →₀ K :=
    fun j => match j with
      | ⟨0, _⟩ => f
      | ⟨1, _⟩ => g
  have h2 := mapDomain_mem_augPart (AugPow.op (O := presented M u G) (k := K)
    (Sum.inl (⟨[], [], emptyWiring⟩, [α, β])) ![m, n] k fun j => match j with
      | ⟨0, _⟩ => hf
      | ⟨1, _⟩ => hg)
  rw [mapDomain_opLin_wiring ⟨[], [], emptyWiring⟩ [α, β] k] at h2
  rw [Submodule.mem_comap]
  change juxtClassLin (Finsupp.mapDomain Subtype.val f) (Finsupp.mapDomain Subtype.val g) ∈ _
  rw [← h.rewire_juxtClassLin (v := Subtype.val) (w := Subtype.val) (fun x => x.2.1)
    (fun x => x.2.1) f g]
  have e := h.juxtClassLin_empty (v := Subtype.val) (fun x => x.2.1) g
  rw [← e]
  exact (congrArg (augPart K M u G) (Fin.sum_univ_two ![m, n])).le h2

end WFoamB
