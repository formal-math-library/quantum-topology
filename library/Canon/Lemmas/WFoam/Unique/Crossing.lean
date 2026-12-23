import Canon.Lemmas.WFoam.Unique.Value
import Canon.WFoam.Expansion

/-!
# The value of an expansion on the crossing in degrees zero and one

The arrow diagram with one arrow between two strands stands for the positive crossing minus
two strands without crossing. So an expansion that commutes with the operations has, on the
positive crossing, the two strands in degree zero and the arrow from the over strand to the
under strand in degree one; this is the beginning of Lemma 4.10 of Bar-Natan and Dancso,
*Finite type invariants of w-knotted objects II*.

* `WFoamB.IsHomomorphicExpansion.crossing_low`, `WFoamB.IsHomomorphicExpansionO.crossing_low`,
  `WFoamB.IsHomomorphicExpansionOn.crossing_low`.
-/

namespace WFoamB

open Diagram

namespace FoamValue

/-- The wiring diagram of two strands side by side, without inputs. -/
def pairWiring : WiringDiagram [] [false, false, true, true] :=
  WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide)

/-- The wiring diagram of two strands acts on the empty diagram as two bare strands. -/
theorem rewire_pairWiring {σ : Type} :
    Diagram.rewire pairWiring (Diagram.empty : Diagram σ) =
      Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] []
        [] :=
  rfl

/-- A resolution of the arrow between two strands is the crossing or the two strands. -/
theorem resolve_crossing_eq (S : Finset ℕ) :
    IsHomomorphicExpansion.resolve (crossing ()) S =
      if 0 ∈ S then crossing true else Diagram.rewire pairWiring Diagram.empty := by
  have h : (List.range (crossing () : Diagram Unit).chords.length).filter (fun c => c ∉ S) =
      if 0 ∈ S then [] else [0] := by
    have h1 : (crossing () : Diagram Unit).chords.length = 1 := rfl
    by_cases h0 : 0 ∈ S <;> simp [h1, h0, List.range_succ]
  unfold IsHomomorphicExpansion.resolve
  rw [h]
  split_ifs <;> rfl

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool}

/-- The two strands and the crossing are generated and have the same skeleton. -/
theorem isGenerated_resolve_crossing {g₀ : γ} (hg : G g₀ = crossing true) (S : Finset ℕ) :
    IsGenerated M u G (Quot.mk _ (IsHomomorphicExpansion.resolve (crossing ()) S)) ∧
      FoamClass.skeleton
          (Quot.mk _ (IsHomomorphicExpansion.resolve (crossing ()) S) : FoamClass M u) =
        (presentedGen M u G g₀).1.1 := by
  change _ ∧ _ = Quot.mk _ (G g₀)
  rw [hg, resolve_crossing_eq]
  split_ifs
  · exact ⟨⟨crossing true, fun P hG _ _ _ _ => hg ▸ hG g₀, rfl⟩, rfl⟩
  · refine ⟨⟨properOp (Diagram.rewire pairWiring) Diagram.empty,
      fun P _ he _ hw _ => hw _ _ _ _ he, ?_⟩, ?_⟩
    · exact congrArg _ (properOp_of_valid valid_empty (by decide))
    · exact (Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))).symm

/-- The combination of foams of the arrow between two strands is the crossing minus the two
strands. -/
theorem exists_resolution_crossing (K : Type*) [Field K] {α : (presentedSig M u G).Kind}
    (g : IsHomomorphicExpansion.ArrowGen M u G 1 α.1) (hg : g.1 = crossing ()) :
    ∃ xc xb : (presented M u G).Obj α, xc.1 = Quot.mk _ (crossing true) ∧
      xb.1 = Quot.mk _ (properOp (Diagram.rewire pairWiring) Diagram.empty) ∧
      IsHomomorphicExpansion.resolution M u G K 1 α.1 g =
        Finsupp.single xc 1 - Finsupp.single xb 1 := by
  refine ⟨⟨_, g.2.2.2 {0}⟩, ⟨_, g.2.2.2 ∅⟩, ?_, ?_, ?_⟩
  · change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}) = _
    rw [hg, resolve_crossing_eq]
    rfl
  · change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = _
    rw [hg, resolve_crossing_eq, properOp_of_valid valid_empty (by decide)]
    rfl
  · have h : (Finset.range 1).powerset = {∅, {0}} := by decide
    unfold IsHomomorphicExpansion.resolution
    rw [h, Finset.sum_pair (by decide)]
    simp only [Finset.card_empty, Finset.card_singleton, Nat.sub_zero, Nat.sub_self, pow_one,
      pow_zero, Finsupp.single_neg]
    exact (sub_eq_neg_add _ _).symm

/-- The linear extension of a family of maps on a difference of two objects. -/
theorem extend_single_sub {S : AlgSignature} (O : AlgStructure S) (K : Type*) [Field K]
    {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module K (A m α)]
    (Z : ∀ α, O.Obj α → ∀ m, A m α) {α : S.Kind} (a b : O.Obj α) (m : ℕ) :
    AlgStructure.extend O K Z α (Finsupp.single a 1 - Finsupp.single b 1) m =
      Z α a m - Z α b m := by
  unfold AlgStructure.extend
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
    Finsupp.sum_single_index (h := fun a c => c • Z α a m) (zero_smul K _),
    Finsupp.sum_single_index (h := fun a c => c • Z α a m) (zero_smul K _), one_smul, one_smul]

end FoamValue

open FoamValue ArrowSpace

/-- The value of a homomorphic expansion of w-tangled foams on the positive crossing is the two
strands in degree zero and the arrow from the over strand to the under strand in degree one. -/
theorem IsHomomorphicExpansion.crossing_low {K : Type*} [Field K]
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : IsHomomorphicExpansion K Z) :
    (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 0).1 =
        ArrowSpace.rewire K false pairWiring (of K false Diagram.empty) ∧
      (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 1).1 = of K false (crossing ()) := by
  let g : ArrowGen WRel foamAux foamGen 1 (wTF.gen (Sum.inl (Sum.inl true))).1.1 :=
    ⟨crossing (), by decide, rfl,
      isGenerated_resolve_crossing (g₀ := Sum.inl (Sum.inl true)) rfl⟩
  have hm : of K false g.1 ∈ part K false (wTF.gen (Sum.inl (Sum.inl true))).1 1 :=
    Submodule.mem_map_of_mem (gen_mem_combOn K _ foamGen _ _ _ (Sum.inl (Sum.inl true)))
  obtain ⟨xc, xb, hc, hb, h0⟩ := exists_resolution_crossing K g rfl
  obtain ⟨π, hπ, -, hA⟩ := hZ.1
  obtain ⟨hres, hπg⟩ := hπ 1 _ g hm
  have e0 := (extend_single_sub wTF K Z xc xb 0).symm.trans
    ((congrArg (fun f => AlgStructure.extend wTF K Z _ f 0) h0.symm).trans
      ((hA 1 _ ⟨_, hres⟩).1 0 Nat.zero_lt_one))
  have e1 := (extend_single_sub wTF K Z xc xb 1).symm.trans
    ((congrArg (fun f => AlgStructure.extend wTF K Z _ f 1) h0.symm).trans
      ((hA 1 _ ⟨_, hres⟩).2 _ hπg))
  have hop := isOpCompatible_wTF hZ.2.1
  have hv := hasValue_rewire_empty hop pairWiring
  have hval := fun (x : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
      (hx : x.1 = Quot.mk _ (properOp (Diagram.rewire pairWiring) Diagram.empty)) =>
    (hasValue_of_eq (Z := fun β x m => (Z β x m).1) x hx).unique hv
  have hxc : ∀ x : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1,
      x.1 = Quot.mk _ (crossing true) → x = (wTF.gen (Sum.inl (Sum.inl true))).2 :=
    fun x hx => Subtype.ext hx
  rw [hxc xc hc] at e0
  rw [hxc xc hc] at e1
  constructor
  · exact (congrArg Subtype.val (sub_eq_zero.1 e0)).trans (congrFun (hval xb hb) 0)
  · have e2 := congrArg Subtype.val e1
    have e3 : (Z _ xb 1).1 = 0 := congrFun (hval xb hb) 1
    change _ - _ = of K false (crossing ()) at e2
    rwa [e3, sub_zero] at e2

/-- The value of an expansion of orientable w-tangled foams that is homomorphic for the wiring
diagrams on the positive crossing is the two strands in degree zero and the arrow from the over
strand to the under strand in degree one. -/
theorem IsHomomorphicExpansionOn.crossing_low {K : Type*} [Field K]
    {P : Set oSkeletonSig.2.1} (hP : ∀ D, Sum.inl D ∈ P)
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z) :
    (Z _ (wTFo.gen (Sum.inl true)).2 0).1 =
        ArrowSpace.rewire K true pairWiring (of K true Diagram.empty) ∧
      (Z _ (wTFo.gen (Sum.inl true)).2 1).1 = of K true (crossing ()) := by
  let g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) 1
      (wTFo.gen (Sum.inl true)).1.1 :=
    ⟨crossing (), by decide, rfl, isGenerated_resolve_crossing (g₀ := Sum.inl true) rfl⟩
  have hm : of K true g.1 ∈ part K true (wTFo.gen (Sum.inl true)).1 1 :=
    Submodule.mem_map_of_mem
      (gen_mem_combOn K _ (fun g => foamGen (Sum.inl g)) _ _ _ (Sum.inl true))
  obtain ⟨xc, xb, hc, hb, h0⟩ := exists_resolution_crossing K g rfl
  obtain ⟨π, hπ, -, hA⟩ := hZ.1
  obtain ⟨hres, hπg⟩ := hπ 1 _ g hm
  have e0 := (extend_single_sub wTFo K Z xc xb 0).symm.trans
    ((congrArg (fun f => AlgStructure.extend wTFo K Z _ f 0) h0.symm).trans
      ((hA 1 _ ⟨_, hres⟩).1 0 Nat.zero_lt_one))
  have e1 := (extend_single_sub wTFo K Z xc xb 1).symm.trans
    ((congrArg (fun f => AlgStructure.extend wTFo K Z _ f 1) h0.symm).trans
      ((hA 1 _ ⟨_, hres⟩).2 _ hπg))
  have hop := isOpCompatible_wTFo (fun _ => False) fun β a h => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact hP D
    · exact (h i s rfl).elim
  have hv := hasValue_rewire_empty hop pairWiring
  have hval := fun (x : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
      (hx : x.1 = Quot.mk _ (properOp (Diagram.rewire pairWiring) Diagram.empty)) =>
    (hasValue_of_eq (Z := fun β x m => (Z β x m).1) x hx).unique hv
  have hxc : ∀ x : wTFo.Obj (wTFo.gen (Sum.inl true)).1,
      x.1 = Quot.mk _ (crossing true) → x = (wTFo.gen (Sum.inl true)).2 :=
    fun x hx => Subtype.ext hx
  rw [hxc xc hc] at e0
  rw [hxc xc hc] at e1
  constructor
  · exact (congrArg Subtype.val (sub_eq_zero.1 e0)).trans (congrFun (hval xb hb) 0)
  · have e2 := congrArg Subtype.val e1
    have e3 : (Z _ xb 1).1 = 0 := congrFun (hval xb hb) 1
    change _ - _ = of K true (crossing ()) at e2
    rwa [e3, sub_zero] at e2

/-- The value of a homomorphic expansion of orientable w-tangled foams on the positive crossing
is the two strands in degree zero and the arrow from the over strand to the under strand in
degree one. -/
theorem IsHomomorphicExpansionO.crossing_low {K : Type*} [Field K]
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) :
    (Z _ (wTFo.gen (Sum.inl true)).2 0).1 =
        ArrowSpace.rewire K true pairWiring (of K true Diagram.empty) ∧
      (Z _ (wTFo.gen (Sum.inl true)).2 1).1 = of K true (crossing ()) :=
  IsHomomorphicExpansionOn.crossing_low (P := Set.univ) (fun _ => Set.mem_univ _)
    ⟨hZ.1, fun β a _ => hZ.2 β a⟩

end WFoamB
