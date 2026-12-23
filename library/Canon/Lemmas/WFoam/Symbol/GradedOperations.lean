import Canon.Lemmas.WFoam.SKTG.Intertwine
import Canon.Lemmas.WFoam.Symbol.AssociatedGraded

/-!
# Homomorphic expansions take their values in the associated graded structure

Bar-Natan and Dancso define a homomorphic expansion of an algebraic structure as an expansion with
values in the associated graded structure that commutes with the operations. The homomorphic
expansions of w-tangled foams take their values in arrow diagrams instead, which are candidates
for the associated graded structure. Over a field of characteristic zero the two descriptions
agree: the arrow diagrams and their operations are those of the associated graded structure.

## Main results

* `AlgStructure.isAExpansion_iff`: the expansions in a candidate for the associated graded
  structure.
* `WFoamB.exists_equiv_isHomomorphicExpansion_iff`: the homomorphic expansions of w-tangled foams.
* `WFoamB.exists_equiv_isHomomorphicExpansionO_iff`: those of orientable w-tangled foams.
-/

namespace AlgStructure

variable {S : AlgSignature} {O : AlgStructure S} {k : Type*} [CommRing k]
  {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module k (A m α)]
  {π : ∀ m α, A m α →ₗ[k] O.GradPiece k m α} {Z : ∀ α, O.Obj α → ∀ m, A m α}

/-- The linear extension commutes with linear maps. -/
theorem extend_map {B : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (B m α)]
    [∀ m α, Module k (B m α)] (g : ∀ m α, A m α →ₗ[k] B m α) (α : S.Kind) (f : O.Obj α →₀ k)
    (m : ℕ) :
    O.extend k (fun α a m => g m α (Z α a m)) α f m = g m α (O.extend k Z α f m) := by
  simp only [extend, Finsupp.sum, map_sum, map_smul]

/-- The linear extension is additive. -/
theorem extend_sum {T : Type*} (s : Finset T) (α : S.Kind) (f : T → O.Obj α →₀ k) (m : ℕ) :
    O.extend k Z α (∑ t ∈ s, f t) m = ∑ t ∈ s, O.extend k Z α (f t) m :=
  map_sum (Finsupp.linearCombination k fun a => Z α a m) f s

/-- **Expansions in a candidate for the associated graded structure**: a family `Z` with values in
`A` is an expansion there exactly when the projection `π` is an isomorphism and `π ∘ Z` is an
expansion, with values in the associated graded structure. -/
theorem isAExpansion_iff :
    O.IsAExpansion k π Z ↔ (∀ m α, Function.Bijective (π m α)) ∧
      O.IsExpansion k fun α a m => π m α (Z α a m) := by
  constructor
  · intro h
    obtain ⟨e, he, hZ⟩ := h.exists_equiv
    refine ⟨fun m α => ?_, ?_⟩
    · rw [← funext (he m α)]
      exact (e m α).bijective
    · simpa only [he] using hZ
  · rintro ⟨hπ, h⟩
    refine ⟨fun m α => (hπ m α).2, fun m α f => ⟨fun j hj => (hπ j α).1 ?_, fun a ha =>
      (hπ m α).1 ?_⟩⟩
    · rw [map_zero, ← extend_map, (h m α f).1 j hj]
    · rw [ha, ← extend_map, (h m α f).2]

/-- The sum of values of an operation on elements of powers of the augmentation ideal, the
exponents adding up to `m`, lies in the `m`-th power. -/
theorem sum_opLin_mem (β : S.Op)
    (f : ∀ (i : Fin (S.dom β).length) (j : ℕ), O.augSubmodule k j ((S.dom β).get i)) (m : ℕ) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple (S.dom β).length m,
      O.opLin k β (fun i => (f i (t i)).1) ∈ O.augSubmodule k m (S.cod β) := by
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [← Finset.Nat.mem_antidiagonalTuple.1 ht]
  exact AugPow.op β t _ fun i => (f i (t i)).2

section Operation

variable {W : Type*} [AddCommGroup W] [Module k W] {β : S.Op}
  {ν : MultilinearMap k (fun _ : Fin (S.dom β).length => W) W}

/-- If a family `Y` turns an operation into a multilinear map, degree by degree, then so does its
linear extension. -/
theorem extend_opLin_eq_sum {Y : ∀ α, O.Obj α → ℕ → W} {m : ℕ}
    (hY : ∀ a, Y (S.cod β) (O.op β a) m = ∑ t ∈ Finset.Nat.antidiagonalTuple (S.dom β).length m,
      ν fun i => Y _ (a i) (t i))
    (f : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i) →₀ k) :
    O.extend k Y (S.cod β) (O.opLin k β f) m =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (S.dom β).length m,
        ν fun i => O.extend k Y _ (f i) (t i) := by
  classical
  simp only [extend_opLin, hY, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [extend, Finsupp.sum]
  rw [MultilinearMap.map_sum_finset]
  exact Finset.sum_congr rfl fun a _ => (ν.map_smul_univ _ _).symm

/-- **The operations on `A` are those of the associated graded structure**, for an operation with
which an expansion in `A` commutes and which is multilinear, degree by degree: if the terms of the
sequences `x i` are the classes of `f i j`, then the term of degree `m` of the value on the `x i`
is the class of the sum of the values on the `f i j` with degrees that add up to `m`. -/
theorem IsAExpansion.proj_op (hZ : O.IsAExpansion k π Z) {ι : ∀ m α, A m α →ₗ[k] W}
    (hι : ∀ m α, Function.Injective (ι m α))
    {F : (∀ (i : Fin (S.dom β).length) m, A m ((S.dom β).get i)) → ∀ m, A m (S.cod β)}
    (hF : ∀ x m, ι m _ (F x m) = ∑ t ∈ Finset.Nat.antidiagonalTuple (S.dom β).length m,
      ν fun i => ι _ _ (x i (t i)))
    (hop : ∀ a, Z (S.cod β) (O.op β a) = F fun i => Z _ (a i))
    {x : ∀ (i : Fin (S.dom β).length) m, A m ((S.dom β).get i)}
    {f : ∀ (i : Fin (S.dom β).length) (j : ℕ), O.augSubmodule k j ((S.dom β).get i)}
    (hf : ∀ i j, O.gradMk k j _ (f i j) = π j _ (x i j)) (m : ℕ) :
    π m _ (F x m) = O.gradMk k m _ ⟨_, sum_opLin_mem β f m⟩ := by
  obtain ⟨b, hb⟩ := hZ.1 m _ (O.gradMk k m _ ⟨_, sum_opLin_mem β f m⟩)
  rw [← hb]
  refine congrArg _ (hι _ _ ?_)
  have hY : ∀ (α : S.Kind) (g : O.Obj α →₀ k) (j : ℕ),
      O.extend k (fun α a m => ι m α (Z α a m)) α g j = ι j α (O.extend k Z α g j) :=
    fun α g j => extend_map ι α g j
  rw [← (hZ.2 m _ _).2 b hb, ← hY, hF, extend_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [extend_opLin_eq_sum (ν := ν) fun a => by rw [hop, hF]]
  simp only [hY]
  rw [Finset.sum_eq_single_of_mem t ht fun t' ht' hne => ?_]
  · exact congrArg ν (funext fun i => congrArg _ ((hZ.2 _ _ _).2 _ (hf i _).symm).symm)
  · obtain ⟨i, hi⟩ : ∃ i, t' i < t i := by
      by_contra! h
      refine hne (funext fun i => ?_)
      rw [Finset.Nat.mem_antidiagonalTuple] at ht ht'
      exact ((Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 (ht.trans ht'.symm) i
        (Finset.mem_univ i)).symm
    exact ν.map_coord_zero i (by rw [(hZ.2 _ _ (f i (t i))).1 _ hi, map_zero])

/-- A family `Y` with values in `A` commutes with the operation on `A` exactly when `π ∘ Y` commutes
with the operation of the associated graded structure. -/
theorem IsAExpansion.eq_op_iff (hZ : O.IsAExpansion k π Z) {ι : ∀ m α, A m α →ₗ[k] W}
    (hι : ∀ m α, Function.Injective (ι m α))
    {F : (∀ (i : Fin (S.dom β).length) m, A m ((S.dom β).get i)) → ∀ m, A m (S.cod β)}
    (hF : ∀ x m, ι m _ (F x m) = ∑ t ∈ Finset.Nat.antidiagonalTuple (S.dom β).length m,
      ν fun i => ι _ _ (x i (t i)))
    (hop : ∀ a, Z (S.cod β) (O.op β a) = F fun i => Z _ (a i)) (Y : ∀ α, O.Obj α → ∀ m, A m α)
    (a : ∀ i : Fin (S.dom β).length, O.Obj ((S.dom β).get i)) :
    Y (S.cod β) (O.op β a) = F (fun i => Y _ (a i)) ↔
      ∀ f : ∀ (i : Fin (S.dom β).length) (j : ℕ), O.augSubmodule k j ((S.dom β).get i),
        (∀ i j, O.gradMk k j _ (f i j) = π j _ (Y _ (a i) j)) →
          ∀ m, π m _ (Y _ (O.op β a) m) = O.gradMk k m _ ⟨_, sum_opLin_mem β f m⟩ := by
  refine ⟨fun h f hf m => h ▸ hZ.proj_op hι hF hop hf m, fun h => funext fun m => ?_⟩
  choose f hf using fun i j =>
    Submodule.mkQ_surjective _ (π j ((S.dom β).get i) (Y _ (a i) j))
  exact ((isAExpansion_iff.1 hZ).1 m _).1
    ((h f hf m).trans (hZ.proj_op hι hF hop hf m).symm)

end Operation

end AlgStructure

namespace WFoamB

open IsHomomorphicExpansion

variable (K : Type*) [Field K]

/-- The disjoint union of `n` classes of combinations of arrow diagrams is multilinear. -/
theorem ArrowSpace.exists_multilinearMap_juxtAll (o : Bool) (n : ℕ) :
    ∃ ν : MultilinearMap K (fun _ : Fin n => ArrowSpace.Raw K o) (ArrowSpace.Raw K o),
      ∀ x, ν x = ArrowSpace.juxtAll K o (List.ofFn x) := by
  induction n with
  | zero => exact ⟨.constOfIsEmpty K _ (ArrowSpace.of K o Diagram.empty), fun x => by
      simp [ArrowSpace.juxtAll]⟩
  | succ n ih =>
    obtain ⟨ν, hν⟩ := ih
    let g : ArrowSpace.Raw K o →ₗ[K]
        MultilinearMap K (fun _ : Fin n => ArrowSpace.Raw K o) (ArrowSpace.Raw K o) :=
      { toFun := fun x => (ArrowSpace.juxt K o x).compMultilinearMap ν
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    refine ⟨g.uncurryLeft, fun x => ?_⟩
    rw [List.ofFn_succ]
    exact congrArg (ArrowSpace.juxt K o (x 0)) (hν _)

/-- The action of a wiring diagram on sequences of classes of arrow diagrams is multilinear, degree
by degree. -/
theorem ArrowSpace.exists_multilinearMap_wire (o : Bool) {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (n : ℕ) :
    ∃ ν : MultilinearMap K (fun _ : Fin n => ArrowSpace.Raw K o) (ArrowSpace.Raw K o),
      ∀ x m, ArrowSpace.wire K o D x m =
        ∑ t ∈ Finset.Nat.antidiagonalTuple n m, ν fun i => x i (t i) := by
  obtain ⟨ν, hν⟩ := ArrowSpace.exists_multilinearMap_juxtAll K o n
  exact ⟨(ArrowSpace.rewire K o D).compMultilinearMap ν, fun x m =>
    Finset.sum_congr rfl fun t _ => congrArg (ArrowSpace.rewire K o D) (hν _).symm⟩

/-- The action of a linear map on one sequence is multilinear, degree by degree. -/
theorem ArrowSpace.exists_multilinearMap_apply {o : Bool}
    (a : ArrowSpace.Raw K o →ₗ[K] ArrowSpace.Raw K o) :
    ∃ ν : MultilinearMap K (fun _ : Fin 1 => ArrowSpace.Raw K o) (ArrowSpace.Raw K o),
      ∀ (x : Fin 1 → ℕ → ArrowSpace.Raw K o) m, a (x 0 m) =
        ∑ t ∈ Finset.Nat.antidiagonalTuple 1 m, ν fun i => x i (t i) :=
  ⟨MultilinearMap.ofSubsingleton K _ _ 0 a, fun x m => by
    rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    rfl⟩

/-- The operations on arrow diagrams on the skeleta of w-tangled foams are multilinear, degree by
degree. -/
theorem exists_multilinearMap_asw_op (β : skeletonSig.Op) :
    ∃ ν : MultilinearMap K (fun _ : Fin (skeletonSig.dom β).length => ArrowSpace.Raw K false)
        (ArrowSpace.Raw K false),
      ∀ x m, ((Asw K).op β x m).1 =
        ∑ t ∈ Finset.Nat.antidiagonalTuple (skeletonSig.dom β).length m,
          ν fun i => (x i (t i)).1 := by
  rcases β with D | i
  · obtain ⟨ν, hν⟩ := ArrowSpace.exists_multilinearMap_wire K false D.1.2.2 D.2.length
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩
  · obtain ⟨ν, hν⟩ := ArrowSpace.exists_multilinearMap_apply K
      (ArrowSpace.aux K false (Sum.inl i.1))
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩

/-- The operations on arrow diagrams on the skeleta of orientable w-tangled foams are multilinear,
degree by degree. -/
theorem exists_multilinearMap_aswo_op (β : oSkeletonSig.Op) :
    ∃ ν : MultilinearMap K (fun _ : Fin (oSkeletonSig.dom β).length => ArrowSpace.Raw K true)
        (ArrowSpace.Raw K true),
      ∀ x m, ((Aswo K).op β x m).1 =
        ∑ t ∈ Finset.Nat.antidiagonalTuple (oSkeletonSig.dom β).length m,
          ν fun i => (x i (t i)).1 := by
  rcases β with D | i
  · obtain ⟨ν, hν⟩ := ArrowSpace.exists_multilinearMap_wire K true D.1.2.2 D.2.length
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩
  · obtain ⟨ν, hν⟩ := ArrowSpace.exists_multilinearMap_apply K (ArrowSpace.aux K true i.1)
    exact ⟨ν, fun x m => hν (fun i m => (x i m).1) m⟩

variable {K}

/-- Linear maps on a space of classes of arrow diagrams agree when they agree on diagrams that span
it. -/
theorem ArrowSpace.linearMap_ext {o : Bool} {N : Submodule K (ArrowSpace.Raw K o)} {V : Type*}
    [AddCommGroup V] [Module K V] {π π' : N →ₗ[K] V}
    (h : ∀ x ∈ N, ∃ y : Diagram Unit →₀ K, ArrowSpace.mk K o y = x ∧ ∀ d ∈ y.support,
      ∃ hd : ArrowSpace.of K o d ∈ N, π ⟨_, hd⟩ = π' ⟨_, hd⟩) : π = π' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy, hys⟩ := h x.1 x.2
  suffices hx : x.1 ∈ (LinearMap.eqLocus π π').map N.subtype by
    obtain ⟨z, hz, hzx⟩ := hx
    exact Subtype.ext hzx ▸ hz
  rw [← hy, ← y.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Finsupp.smul_single_one, map_smul]
  obtain ⟨hN, hd⟩ := hys d hd
  exact Submodule.smul_mem _ _ ⟨⟨_, hN⟩, hd, rfl⟩

variable (K) [CharZero K]

/-- **Homomorphic expansions of w-tangled foams take their values in the associated graded
structure.** Over a field of characteristic zero there is an isomorphism `e` from the arrow
diagrams onto the associated graded structure, a diagram going to the class of its combination of
foams, in which each arrow becomes a positive crossing minus no crossing. A family `Z` is a
homomorphic expansion exactly when `e ∘ Z` is an expansion, it commutes with the operations of the
associated graded structure, and `Z` commutes with wenjugation on the foams without wens. -/
theorem exists_equiv_isHomomorphicExpansion_iff :
    ∃ e : ∀ m α, ArrowSpace K false α m ≃ₗ[K] wTF.GradPiece K m α,
      (∀ m α (g : ArrowGen WRel foamAux foamGen m α.1)
        (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
        ∃ h, e m α ⟨ArrowSpace.of K false g.1, hg⟩ =
          wTF.gradMk K m α ⟨resolution WRel foamAux foamGen K m α.1 g, h⟩) ∧
      ∀ Z : ∀ α, wTF.Obj α → ∀ m, ArrowSpace K false α m,
        IsHomomorphicExpansion K Z ↔
          wTF.IsExpansion K (fun α x m => e m α (Z α x m)) ∧
          (∀ β a f, (∀ i j, wTF.gradMk K j _ (f i j) = e j _ (Z _ (a i) j)) → ∀ m,
            e m _ (Z _ (wTF.op β a) m) =
              wTF.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩) ∧
          ∀ (β : oSkeletonSig.Kind) (y : wTFo.Obj β) (d : Diagram Bool), d.Valid →
            Mark.wen ∉ d.marks → y.1 = Quot.mk _ d →
            ∀ (α α' : skeletonSig.Kind) (x : wTF.Obj α) (x' : wTF.Obj α'),
              x.1 = Quot.mk _ d → x'.1 = Quot.mk _ (withEndWens d) →
              IsWenjugate K (fun m => (Z α x m).1) (fun m => (Z α' x' m).1) := by
  obtain ⟨e, he, Z₀, hZ₀, hE⟩ := exists_asw_equiv_gradPiece K
  have hA : wTF.IsAExpansion K (fun m α => (e m α).toLinearMap) Z₀ :=
    AlgStructure.isAExpansion_iff.2 ⟨fun m α => (e m α).bijective, hE⟩
  have hop (Z : ∀ α, wTF.Obj α → ∀ m, ArrowSpace K false α m) :
      wTF.IsHom (Asw K) Z ↔ ∀ β a f,
        (∀ i j, wTF.gradMk K j _ (f i j) = e j _ (Z _ (a i) j)) → ∀ m,
          e m _ (Z _ (wTF.op β a) m) =
            wTF.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩ := by
    refine forall₂_congr fun β a => ?_
    obtain ⟨ν, hν⟩ := exists_multilinearMap_asw_op K β
    exact hA.eq_op_iff (ι := fun m α => (ArrowSpace.part K false α m).subtype)
      (fun _ _ => Subtype.val_injective) hν (hZ₀ β) Z a
  refine ⟨e, he, fun Z => ⟨?_, fun ⟨hZ, hZ', hw⟩ => ⟨⟨fun m α => (e m α).toLinearMap, he,
    AlgStructure.isAExpansion_iff.2 ⟨fun m α => (e m α).bijective, hZ⟩⟩, (hop Z).2 hZ', hw⟩⟩⟩
  rintro ⟨⟨π, hπ, hZ⟩, hZ', hw⟩
  obtain rfl : π = fun m α => (e m α).toLinearMap := by
    funext m α
    refine ArrowSpace.linearMap_ext (N := ArrowSpace.part K false α m) fun x hx => ?_
    obtain ⟨y, hy, hys⟩ := ArrowSpace.exists_mk_eq_of_mem_part_false K α m hx
    refine ⟨y, hy, fun d hd => ?_⟩
    obtain ⟨hd, rfl, hs⟩ := hys d hd
    have hN : ArrowSpace.of K false d ∈ ArrowSpace.part K false α d.chords.length :=
      (ArrowSpace.onPart_of_valid hd (Or.inl rfl)).mem_part hs
    let g : ArrowGen WRel foamAux foamGen d.chords.length α.1 :=
      ⟨d, hd, rfl, isFoamData_wTF.resolve_on hd trivial hs⟩
    obtain ⟨_, h⟩ := hπ _ α g hN
    obtain ⟨_, h'⟩ := he _ α g hN
    exact ⟨hN, h.trans h'.symm⟩
  exact ⟨(AlgStructure.isAExpansion_iff.1 hZ).2, (hop Z).1 hZ', hw⟩

/-- **Homomorphic expansions of orientable w-tangled foams take their values in the associated
graded structure**: through the isomorphism `e` from the arrow diagrams onto it they are the
expansions that commute with its operations. -/
theorem exists_equiv_isHomomorphicExpansionO_iff :
    ∃ e : ∀ m α, ArrowSpace K true α m ≃ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h, e m α ⟨ArrowSpace.of K true g.1, hg⟩ = wTFo.gradMk K m α
          ⟨resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K m α.1 g, h⟩) ∧
      ∀ Z : ∀ α, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionO K Z ↔
          wTFo.IsExpansion K (fun α x m => e m α (Z α x m)) ∧
          ∀ β a f, (∀ i j, wTFo.gradMk K j _ (f i j) = e j _ (Z _ (a i) j)) → ∀ m,
            e m _ (Z _ (wTFo.op β a) m) =
              wTFo.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩ := by
  obtain ⟨e, he, Z₀, hZ₀, hE⟩ := exists_aswo_equiv_gradPiece K
  have hA : wTFo.IsAExpansion K (fun m α => (e m α).toLinearMap) Z₀ :=
    AlgStructure.isAExpansion_iff.2 ⟨fun m α => (e m α).bijective, hE⟩
  have hop (Z : ∀ α, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
      wTFo.IsHom (Aswo K) Z ↔ ∀ β a f,
        (∀ i j, wTFo.gradMk K j _ (f i j) = e j _ (Z _ (a i) j)) → ∀ m,
          e m _ (Z _ (wTFo.op β a) m) =
            wTFo.gradMk K m _ ⟨_, AlgStructure.sum_opLin_mem β f m⟩ := by
    refine forall₂_congr fun β a => ?_
    obtain ⟨ν, hν⟩ := exists_multilinearMap_aswo_op K β
    exact hA.eq_op_iff (ι := fun m α => (ArrowSpace.part K true α m).subtype)
      (fun _ _ => Subtype.val_injective) hν (hZ₀ β) Z a
  refine ⟨e, he, fun Z => ⟨?_, fun ⟨hZ, hZ'⟩ => ⟨⟨fun m α => (e m α).toLinearMap, he,
    AlgStructure.isAExpansion_iff.2 ⟨fun m α => (e m α).bijective, hZ⟩⟩, (hop Z).2 hZ'⟩⟩⟩
  rintro ⟨⟨π, hπ, hZ⟩, hZ'⟩
  obtain rfl : π = fun m α => (e m α).toLinearMap := by
    funext m α
    refine ArrowSpace.linearMap_ext (N := ArrowSpace.part K true α m) fun x hx => ?_
    obtain ⟨y, hy, hys⟩ := ArrowSpace.exists_wenFree_of_mem_part_true K α m hx
    refine ⟨y, hy, fun d hd => ?_⟩
    obtain ⟨hd, rfl, hw, hs⟩ := hys d hd
    have hN : ArrowSpace.of K true d ∈ ArrowSpace.part K true α d.chords.length :=
      (ArrowSpace.onPart_of_valid hd (Or.inr hw)).mem_part hs
    let g : ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) d.chords.length α.1 :=
      ⟨d, hd, rfl, isFoamData_wTFo.resolve_on hd hw hs⟩
    obtain ⟨_, h⟩ := hπ _ α g hN
    obtain ⟨_, h'⟩ := he _ α g hN
    exact ⟨hN, h.trans h'.symm⟩
  exact ⟨(AlgStructure.isAExpansion_iff.1 hZ).2, (hop Z).1 hZ'⟩

end WFoamB
