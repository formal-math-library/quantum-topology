/-
Plain cubes are framed disks inside the framed disks and pairs.
-/
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Models.FurtherTheorems.FramedDisks

/-!
# Framed disks inside the framed disks and pairs

The symmetric monoidal ∞-category `Disk^fr_{d⊂n}` of disjoint unions of framed disks `ℝ^n` and of
pairs `ℝ^d ⊂ ℝ^n` contains that of the framed disks, `Disk^fr_n`, as the full part on the unions
without a pair.  The algebras over `Disk^fr_n` are those over the little cubes, by restriction to
the unions of cubes with rectilinear embeddings.  So the map `plainCubes` from these unions to
`Disk^fr_{d⊂n}` is the inclusion of the framed disks, up to an equivalence of the algebras.

## Main definitions and results

* `Supplements.PlainDisks.plainDisks d n`: the inclusion of the framed disks, the inverse of the
  isomorphism `isIso_forget` followed by the inclusion of a full part.
* `Supplements.PlainDisks.plainCubes_eq`: `plainCubes` is this inclusion on the unions of cubes.
* `Supplements.PlainDisks.exists_isEquivalence_plainCubes`: restriction of algebras along
  `plainCubes` is restriction along this inclusion, followed by an equivalence.
* `Supplements.PlainDisks.exists_isEquivalenceOver_plainCubes`: `plainCubes` is an equivalence
  onto the full part of `Disk^fr_{d⊂n}` on the unions without a pair.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*, the proof of
Proposition 4.8.
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open SimplicialCategory CoherentNerve InfinityCat FactorizationHomology ChainFactorization
open FurtherTheorems.FramedDisks FieldTheoryResults.DefectTriple

noncomputable section

namespace Supplements.PlainDisks

section Enriched

variable {V : Type*} [Category V] [MonoidalCategory V] {K C D : Type*} [EnrichedCategory V K]
  [EnrichedCategory V C] [EnrichedCategory V D] (F : EnrichedFunctor V C D)

/-- Enriched functors with the same objects are equal when they are so after a functor that is
injective on mapping objects. -/
theorem eq_of_comp_eq {T T' : EnrichedFunctor V K C} (ho : T.obj = T'.obj)
    (hF : ∀ x y, Mono (F.map (T.obj x) (T.obj y))) (h : T.comp V F = T'.comp V F) : T = T' := by
  obtain ⟨o, m, _, _⟩ := T
  obtain ⟨o', m', _, _⟩ := T'
  obtain rfl : o = o' := ho
  obtain rfl : m = m' := funext fun x => funext fun y => (hF x y).right_cancellation _ _
    (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj h).2) x) y)
  rfl

/-- An enriched functor lifts along one that is an isomorphism on the mapping objects between given
lifts of its objects. -/
theorem exists_comp_eq (S : EnrichedFunctor V K D) (c : K → C) (hc : ∀ x, F.obj (c x) = S.obj x)
    (hF : ∀ x y, IsIso (F.map (c x) (c y))) :
    ∃ T : EnrichedFunctor V K C, T.obj = c ∧ T.comp V F = S := by
  obtain ⟨o, m, h₁, h₂⟩ := S
  obtain rfl : (fun x => F.obj (c x)) = o := funext hc
  refine ⟨⟨c, fun x y => m x y ≫ inv (F.map (c x) (c y)), fun x => ?_, fun x y z => ?_⟩, rfl, ?_⟩
  · rw [← Category.assoc, h₁, IsIso.comp_inv_eq, F.map_id]
  · rw [← Category.assoc, h₂, IsIso.comp_inv_eq, Category.assoc, F.map_comp,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · refine EnrichedFunctor.ext V (fun _ => rfl) fun x y => (Category.comp_id _).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (m x y ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))

end Enriched

variable {d n : ℕ}

/-! ### Forgetting the subspace -/

/-- The finite families of disjoint unions of framed disks and pairs. -/
abbrev Families (d n : ℕ) : Type 1 :=
  OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp

/-- The family of the unions of all disks of a family. -/
def forgetObj (X : Families d n) : FrFam.{1} n := FrFam.of fun i => Sum.inl (X.2 i).card

/-- What a morphism of families does with a member, as a framed embedding. -/
def forgetSlot {X Y : Families d n} {i : Fin X.1} (c : OperadicNerve.Fam.Component X Y i) :
    FrFam.Slot (Sum.inl (X.2 i).card) (forgetObj Y) :=
  Sum.map id (Sigma.map id fun _ f => f.1) c

/-- A member that is embedded in another as a framed manifold is so as a union of disks and
pairs. -/
theorem exists_of_forgetSlot_eq {X Y : Families d n} {i : Fin X.1}
    {c : OperadicNerve.Fam.Component X Y i} {j : Fin Y.1}
    {e : Emb1 (Sum.inl (X.2 i).card : Piece n) (Sum.inl (Y.2 j).card)}
    (h : forgetSlot c = Sum.inr ⟨j, e⟩) : ∃ f, c = Sum.inr ⟨j, f⟩ ∧ f.1 = e := by
  rcases c with c | ⟨j', f⟩
  · exact (Sum.inl_ne_inr h).elim
  · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, eq_of_heq hf⟩

/-- A morphism of families as one of families of framed manifolds. -/
def forgetMap {X Y : Families d n} (F : X ⟶ Y) : forgetObj X ⟶ forgetObj Y :=
  ⟨fun i => forgetSlot (F.1 i), fun i i' j e e' hi h h' => by
    obtain ⟨f, hf, rfl⟩ := exists_of_forgetSlot_eq h
    obtain ⟨f', hf', rfl⟩ := exists_of_forgetSlot_eq h'
    exact F.2.2 i i' j f f' hi hf hf'⟩

/-- Forgetting the subspace respects composition. -/
theorem forgetMap_comp {X Y Z : Families d n} (F : X ⟶ Y) (G : Y ⟶ Z) :
    forgetMap (F ≫ G) = forgetMap F ≫ forgetMap G := Subtype.ext <| funext fun i => by
  change forgetSlot (OperadicNerve.Fam.compComponent (F.1 i) G.1) =
    FrFam.Slot.comp (fun j => forgetSlot (G.1 j)) (forgetSlot (F.1 i))
  rcases F.1 i with c | ⟨j, f⟩
  · rfl
  · change forgetSlot (Sum.map id (Sigma.map id fun _ g => f ≫ g) (G.1 j)) =
      Sum.map id (fun s => ⟨s.1, s.2.comp f.1⟩) (forgetSlot (G.1 j))
    rcases G.1 j with c | ⟨m, g⟩ <;> rfl

/-- Forgetting the subspace is continuous. -/
theorem continuous_forgetMap (X Y : Families d n) : Continuous fun F : X ⟶ Y => forgetMap F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp (g := forgetSlot) ?_ ((continuous_apply i).comp continuous_subtype_val)
  exact continuous_id.sumMap (Continuous.sigma_map (σ := fun j => (X.2 i ⟶ Y.2 j)) fun j =>
    continuous_subtype_val)

/-- The simplicial functor that forgets the subspace. -/
def forgetFunctor (d n : ℕ) : EnrichedFunctor SSet.{0} (Families d n) (FrFam.{1} n) where
  obj := forgetObj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨forgetMap, continuous_forgetMap X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact forgetMap_comp p.1 p.2

/-- The map of the framed disks and pairs to the framed disks that forgets the subspace. -/
def forget (d n : ℕ) : markedDiskOp d n ⟶ (diskFamilies n : SSet.{1}) :=
  Subcomplex.lift (mapOfEnriched (forgetFunctor d n)) <| by
    rintro m _ ⟨S, rfl⟩ v
    exact FrOp.vertex_family ((FrOp.{1} n).map v.op
      ((mapOfEnriched (forgetFunctor d n)).app m S)) ▸
        (vertex_mem_cubeFamilies_iff _).2 fun i => ⟨_, rfl⟩

/-! ### Families without a pair -/

/-- No member of the family has a pair. -/
def IsPlain (X : Families d n) : Prop := ∀ i c, (X.2 i).marked c = false

/-- Between unions without a pair every framed embedding respects the subspaces. -/
theorem isMarkedEmbedding_of_marked_eq_false {a b : MarkedCubes d n}
    (ha : ∀ c, a.marked c = false) (hb : ∀ c, b.marked c = false)
    (e : Emb1 (Sum.inl a.card : Piece n) (Sum.inl b.card)) : MarkedCubes.IsMarkedEmbedding a b e :=
  ⟨fun _ => iff_of_false (fun h => Bool.false_ne_true ((hb _).symm.trans h.1))
    fun h => Bool.false_ne_true ((ha _).symm.trans h.1),
      fun _ h => (Bool.false_ne_true ((ha _).symm.trans h.1)).elim⟩

section

variable {X Y : Families d n} (hX : IsPlain X) (hY : IsPlain Y)

/-- What a morphism of families of framed disks does with a member, as a morphism of disks and
pairs. -/
def plainSlot {i : Fin X.1} (s : FrFam.Slot (Sum.inl (X.2 i).card) (forgetObj Y)) :
    OperadicNerve.Fam.Component X Y i :=
  Sum.map id (Sigma.map id fun j e =>
    ⟨e, isMarkedEmbedding_of_marked_eq_false (hX i) (hY j) e⟩) s

theorem forgetSlot_plainSlot {i : Fin X.1}
    (s : FrFam.Slot (Sum.inl (X.2 i).card) (forgetObj Y)) : forgetSlot (plainSlot hX hY s) = s := by
  rcases s with c | ⟨j, e⟩ <;> rfl

/-- Between families without a pair the morphisms are those of families of framed disks. -/
def homHomeomorph : (X ⟶ Y) ≃ₜ (forgetObj X ⟶ forgetObj Y) where
  toFun := forgetMap
  invFun F := ⟨fun i => plainSlot hX hY (F.1 i), fun i j f _ => f.1.injective_map,
    fun i i' j f f' hi h h' => F.2 i i' j f.1 f'.1 hi
      ((forgetSlot_plainSlot hX hY _).symm.trans (congrArg forgetSlot h))
      ((forgetSlot_plainSlot hX hY _).symm.trans (congrArg forgetSlot h'))⟩
  left_inv F := Subtype.ext <| funext fun i => by
    change plainSlot hX hY (forgetSlot (F.1 i)) = F.1 i
    rcases F.1 i with c | ⟨j, e⟩ <;> rfl
  right_inv F := Subtype.ext <| funext fun i => forgetSlot_plainSlot hX hY (F.1 i)
  continuous_toFun := continuous_forgetMap X Y
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Continuous.comp (g := plainSlot hX hY) ?_
      ((continuous_apply i).comp continuous_subtype_val)
    exact continuous_id.sumMap (Continuous.sigma_map fun j => continuous_id.subtype_mk _)

include hX hY in
/-- Forgetting the subspace is an isomorphism of the mapping objects of families without a pair. -/
theorem isIso_forgetFunctor_map : IsIso ((forgetFunctor d n).map X Y) :=
  inferInstanceAs (IsIso (TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (forgetObj X ⟶ forgetObj Y)) (homHomeomorph hX hY)).hom))

include hX hY in
/-- Families without a pair are equal when they have the same disks. -/
theorem eq_of_forgetObj_eq (h : forgetObj X = forgetObj Y) : X = Y := by
  obtain ⟨k, X⟩ := X
  obtain ⟨l, Y⟩ := Y
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain rfl : k = l := congrArg ULift.down h₁
  have hmk {a : MarkedCubes d n} (ha : ∀ c, a.marked c = false) : a = ⟨a.card, fun _ => false⟩ :=
    congrArg (MarkedCubes.mk a.card) (funext ha)
  refine congrArg (Sigma.mk k) (funext fun i => (hmk (hX i)).trans (Eq.trans ?_ (hmk (hY i)).symm))
  exact congrArg (fun c => MarkedCubes.mk c fun _ => false)
    (Sum.inl_injective (congrFun (eq_of_heq h₂) i))

end

/-- The disjoint unions of framed disks and pairs without a pair. -/
abbrev plainFamilies (d n : ℕ) : (markedDiskOp d n).Subcomplex :=
  InfinityCat.fullSubcomplex (markedDiskOp d n) {v | IsPlain (OperadicNerve.family v)}

/-- Every member of a family of framed disks is a union of cubes. -/
theorem exists_piece_eq {m : SimplexCategoryᵒᵖ} (S : (diskFamilies n : SSet.{1}).obj m)
    (x : SimplicialThickening (ULift (Fin (m.unop.len + 1)))) (i : Fin (S.1.obj x).card) :
    ∃ k, (S.1.obj x).piece i = Sum.inl k := by
  have h : (FrOp.{1} n).map (SimplexCategory.const ⦋0⦌ m.unop x.as.down).op S.1 ∈
    (cubeFamilies.{1} n).obj (op ⦋0⦌) := S.2 _
  rw [← FrOp.vertex_family ((FrOp.{1} n).map _ S.1)] at h
  exact (vertex_mem_cubeFamilies_iff _).1 h i

/-- **The disks and pairs without a pair are the framed disks**: on them, forgetting the subspace is
an isomorphism. -/
instance isIso_forget : IsIso ((plainFamilies d n).ι ≫ forget d n) := by
  have hS {m : SimplexCategoryᵒᵖ} (S : (plainFamilies d n : SSet.{1}).obj m)
      (x : SimplicialThickening (ULift (Fin (m.unop.len + 1)))) : IsPlain (S.1.obj x) :=
    S.2 (SimplexCategory.const ⦋0⦌ m.unop x.as.down)
  refine (NatTrans.isIso_iff_isIso_app _).2 fun m => (isIso_iff_bijective _).2
    ⟨fun S S' h => ?_, fun S => ?_⟩
  · have h' := congrArg Subtype.val h
    exact Subtype.ext (eq_of_comp_eq (forgetFunctor d n) (funext fun x =>
      eq_of_forgetObj_eq (hS S x) (hS S' x) (congrFun (congrArg EnrichedFunctor.obj h') x))
        (fun x y => have := isIso_forgetFunctor_map (hS S x) (hS S y); inferInstance) h')
  · choose k hk using exists_piece_eq S
    obtain ⟨T, hT, h⟩ := exists_comp_eq (forgetFunctor d n) S.1
      (fun x => ⟨(S.1.obj x).card, fun i => ⟨k x i, fun _ => false⟩⟩)
      (fun x => congrArg (Sigma.mk _) (funext fun i => (hk x i).symm))
      (fun x y => isIso_forgetFunctor_map (fun _ _ => rfl) fun _ _ => rfl)
    refine ⟨⟨T, fun v => ?_⟩, Subtype.ext h⟩
    change IsPlain (T.obj _)
    rw [hT]
    exact fun _ _ => rfl

/-- The inclusion of `Disk^fr_n` in `Disk^fr_{d⊂n}`: a union of framed disks is one of disks and
pairs without a pair. -/
def plainDisks (d n : ℕ) : (diskFamilies n : SSet.{1}) ⟶ markedDiskOp d n :=
  inv ((plainFamilies d n).ι ≫ forget d n) ≫ (plainFamilies d n).ι

/-! ### The plain cubes -/

/-- Without the subspace the plain cubes are the cubes among the framed disks. -/
theorem plainCubes_comp_forget (d n : ℕ) : plainCubes d n ≫ forget d n = cubesToDisks n := by
  rw [← cancel_mono (diskFamilies n).ι, Category.assoc]
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq (cubesAsNerve n).toIso).1 ?_).symm
  ext m S
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun x y => (Category.comp_id _).trans ?_
  refine (congrArg (S.map x y ≫ ·) ((congrArg TopCat.toSSet.map ?_).trans
    (TopCat.toSSet.map_comp _ _))).trans (Category.assoc _ _ _).symm
  ext F
  refine Subtype.ext (funext fun i => ?_)
  change Sum.map id _ (F.1 i) = Sum.map id _ (Sum.map id _ (F.1 i))
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

/-- **The plain cubes are framed disks**: `plainCubes` is the map of the unions of cubes with
rectilinear embeddings to the framed disks with all framed embeddings, followed by the inclusion of
`Disk^fr_n` in `Disk^fr_{d⊂n}`. -/
theorem plainCubes_eq (d n : ℕ) : plainCubes d n = cubesToDisks n ≫ plainDisks d n := by
  have h : Subcomplex.range (plainCubes d n) ≤ plainFamilies d n := by
    rintro m _ ⟨S, rfl⟩ v i c
    rfl
  rw [plainDisks, ← plainCubes_comp_forget, ← Subcomplex.lift_ι (plainCubes d n) h]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Forgetting the subspace keeps the index sets. -/
theorem forget_comp_proj (d n : ℕ) :
    forget d n ≫ diskFamilies.proj n = markedDiskOp.proj d n := by
  have hmap {X Y : Families d n} (F : X ⟶ Y) :
      (underlying (forgetFunctor d n)).map F = forgetMap F := by
    rw [underlying_map, OperadicNerve.Fam.homEquiv'_eq]
    exact (FrFam.homEquiv'_symm_eq _).trans rfl
  have hindex {X Y : Families d n} (F : X ⟶ Y) :
      FrFam.Hom.index (forgetMap F) = OperadicNerve.Fam.Hom.index F := funext fun i => by
    change (forgetSlot (F.1 i)).index = Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
    rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  ext m T
  change toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) m.unop.len
    (EnrichedFunctor.comp SSet T (forgetFunctor d n)) = toNerveApp
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor (MarkedCubes.points d n)
        MarkedCubes.continuous_comp) m.unop.len T
  unfold toNerveApp
  refine congrArg (up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  exact (congrArg (FrFam.indexFunctor n).map ((underlying_comp_map T (forgetFunctor d n) _).trans
    (hmap _))).trans (hindex _)

/-- The inclusion of the framed disks is symmetric monoidal. -/
theorem isSymMonFunctor_plainDisks (d n : ℕ) :
    IsSymMonFunctor (diskFamilies.proj n) (markedDiskOp.proj d n) (plainDisks d n) := by
  refine ⟨?_, fun e he => isCoCartesianEdge_map_of_exists_lift
    (isCoCartesianFibration_diskFamilies n).1
    (isSymmetricMonoidal_markedDiskOp d n).isCoCartesianFibration.1 _ (fun x f hf => ?_) he⟩
  · rw [plainDisks, Category.assoc, IsIso.inv_comp_eq, Category.assoc, forget_comp_proj]
  · obtain ⟨u, hu, hu', hc⟩ := (isCoCartesianFibration_cubeFamilies.{1} n).2
      ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ f hf
    refine ⟨(cubesToDisks n).app _ u, Subtype.ext (congrArg Subtype.val hu :), hu',
      (isSymMonFunctor_cubesToDisks n).2 u hc, ?_⟩
    rw [← NatTrans.comp_app_apply, ← plainCubes_eq]
    exact (isSymMonFunctor_plainCubes d n).2 u hc

/-- **Restriction along the plain cubes is restriction to the framed disks**, up to an equivalence:
it is restriction `r` along the inclusion of `Disk^fr_n` followed by restriction `E` from the framed
disks to the little cubes, which is an equivalence of the algebras in `V`. -/
theorem exists_isEquivalence_plainCubes (d n : ℕ) {V : SSet.{1}} (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q] : ∃ r E,
      IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) q (plainCubes d n) (r ≫ E) ∧
      IsRestrictionAlong (diskFamilies.proj n) (markedDiskOp.proj d n) q (plainDisks d n) r ∧
      IsRestrictionAlong (cubeFamilies.proj n) (diskFamilies.proj n) q (cubesToDisks n) E ∧
      IsEquivalence E := by
  obtain ⟨r, hr⟩ := exists_isRestrictionAlong (isSymMonFunctor_plainDisks d n) q
  obtain ⟨E, hE⟩ := exists_isRestrictionAlong (isSymMonFunctor_cubesToDisks n) q
  refine ⟨r, E, ?_, hr, hE, isEquivalence_of_isRestrictionAlong_cubesToDisks hE⟩
  rw [IsRestrictionAlong] at hr hE ⊢
  rw [Category.assoc, hE, reassoc_of% hr, plainCubes_eq, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- **`plainCubes` is an equivalence onto `Disk^fr_n`**, which is the full part `D` of
`Disk^fr_{d⊂n}` on the disjoint unions of disks `ℝ^n` without a pair `ℝ^d ⊂ ℝ^n`, with all their
framed embeddings: it is the inclusion of `D` after an equivalence `u` over the pointed finite sets,
and restriction along `u` is an equivalence from the algebras over `D` in any symmetric monoidal `V`
to those over the little cubes. -/
theorem exists_isEquivalenceOver_plainCubes (d n : ℕ) :
    ∃ (D : (markedDiskOp d n).Subcomplex) (u : (cubeFamilies.{1} n : SSet.{1}) ⟶ (D : SSet.{1})),
      u ≫ D.ι = plainCubes d n ∧
      D = InfinityCat.fullSubcomplex (markedDiskOp d n)
        {v | ∀ i c, ((OperadicNerve.family v).2 i).marked c = false} ∧
      IsEquivalenceOver (cubeFamilies.proj n) (D.ι ≫ markedDiskOp.proj d n) u ∧
      ∀ {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q], ∃ R,
        IsRestrictionAlong (cubeFamilies.proj n) (D.ι ≫ markedDiskOp.proj d n) q u R ∧
          IsEquivalence R := by
  obtain ⟨i, hi₀⟩ : ∃ i : (plainFamilies d n : SSet.{1}) ≅ (diskFamilies n : SSet.{1}),
      i = asIso ((plainFamilies d n).ι ≫ forget d n) := ⟨_, rfl⟩
  have hi : i.hom ≫ diskFamilies.proj n = (plainFamilies d n).ι ≫ markedDiskOp.proj d n := by
    rw [hi₀]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (forget_comp_proj d n))
  have hi' : i.inv ≫ (plainFamilies d n).ι ≫ markedDiskOp.proj d n = diskFamilies.proj n :=
    (Iso.inv_comp_eq i).2 hi.symm
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hp := isCoCartesianFibration_cubeFamilies.{1} n
  have hD := isCoCartesianFibration_diskFamilies n
  have := hD.1
  have := (isSymmetricMonoidal_markedDiskOp d n).isCoCartesianFibration.1
  have : Quasicategory (markedDiskOp d n) := quasicategory_of_innerFibration (markedDiskOp.proj d n)
  have hP : InnerFibration ((plainFamilies d n).ι ≫ markedDiskOp.proj d n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hj : IsEquivalenceOver (diskFamilies.proj n)
      ((plainFamilies d n).ι ≫ markedDiskOp.proj d n) i.inv := by
    refine ⟨hi', i.hom, hi, ?_, ?_⟩
    · rw [Iso.inv_hom_id]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
    · rw [Iso.hom_inv_id]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  refine ⟨plainFamilies d n, cubesToDisks n ≫ i.inv, ?_, rfl,
    ((isEquivalence_cubesToDisks n).isEquivalenceOver hp hD rfl).comp hj hp, fun {V} q _ => ?_⟩
  · rw [Category.assoc, plainCubes_eq, plainDisks, hi₀]
    rfl
  -- the isomorphism `i` and its inverse are symmetric monoidal
  have hs : IsSymMonFunctor (diskFamilies.proj n)
      ((plainFamilies d n).ι ≫ markedDiskOp.proj d n) i.inv :=
    ⟨hi', fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
      (hi₀ ▸ (isSymMonFunctor_plainDisks d n).2 e he)⟩
  have hs' : IsSymMonFunctor ((plainFamilies d n).ι ≫ markedDiskOp.proj d n)
      (diskFamilies.proj n) i.hom := by
    refine ⟨hi, fun e he => ?_⟩
    have : InnerFibration (i.hom ≫ diskFamilies.proj n) := hi ▸ hP
    exact (FoundationalLemmas.isCoCartesianEdge_app_iff (isEquivalence_of_isIso i.hom) e).2 (hi ▸ he)
  obtain ⟨S, hS⟩ := exists_isRestrictionAlong hs q
  obtain ⟨T, hT⟩ := exists_isRestrictionAlong hs' q
  obtain ⟨E, hE⟩ := exists_isRestrictionAlong (isSymMonFunctor_cubesToDisks n) q
  have hE' := isEquivalence_of_isRestrictionAlong_cubesToDisks hE
  rw [IsRestrictionAlong] at hS hT hE
  have : IsIso S := by
    refine ⟨T, ?_, ?_⟩ <;> rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    · rw [hT, reassoc_of% hS, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
    · rw [hS, reassoc_of% hT, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  refine ⟨S ≫ E, ?_, (isEquivalence_of_isIso S).comp hE'⟩
  rw [IsRestrictionAlong, Category.assoc, hE, reassoc_of% hS, MonoidalClosed.pre_map,
    NatTrans.comp_app]

end Supplements.PlainDisks

end
