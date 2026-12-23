import Canon.Other.Proofs.Lemmas.Category.Mat.Monoidal
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products along a composite of multiadditive functors

Tensoring along a composite of multiadditive functors is tensoring along the inner functors and
then along the outer one: the orders of the variables agree, and with them the signs.
-/

open CategoryTheory Limits

noncomputable section

theorem finSigmaFinEquiv_lt_iff {m : ℕ} {n : Fin m → ℕ} {a b : Σ i, Fin (n i)} :
    finSigmaFinEquiv a < finSigmaFinEquiv b ↔
      a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2 : ℕ) < (b.2 : ℕ) := by
  have hS : ∀ i : Fin m, ∑ j : Fin i, n (Fin.castLE i.2.le j) = ∑ j ∈ Finset.Iio i, n j :=
    fun i => Finset.sum_nbij (Fin.castLE i.2.le)
      (fun j _ => Finset.mem_Iio.2 (show (j : ℕ) < i from j.2))
      (fun _ _ _ _ h => Fin.castLE_injective _ h)
      (fun j hj => ⟨⟨j, Fin.lt_def.1 (Finset.mem_Iio.1 (Finset.mem_coe.1 hj))⟩,
          Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩)
      fun _ _ => rfl
  have hstep : ∀ {i i' : Fin m}, i < i' →
      ∑ j ∈ Finset.Iio i, n j + n i ≤ ∑ j ∈ Finset.Iio i', n j := fun {i i'} h => by
    rw [add_comm, ← Finset.sum_insert (f := n) (show i ∉ Finset.Iio i by simp)]
    exact Finset.sum_le_sum_of_subset fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_Iio.2 h
      · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hj).trans h)
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hS, hS]
  obtain ⟨i, j⟩ := a
  obtain ⟨i', j'⟩ := b
  dsimp only
  rcases lt_trichotomy i i' with h | h | h
  · exact iff_of_true (lt_of_lt_of_le (by omega) ((hstep h).trans (Nat.le_add_right _ _))) (.inl h)
  · subst h
    simp
  · refine iff_of_false (fun hlt => ?_) (by simp [h.not_gt, h.ne'])
    have := hstep h
    have := j'.2
    omega

namespace CategoryTheory.Functor

universe v v' v'' u u' u''

variable {d : ℕ} {d' : Fin d → ℕ}

/-- The sum over the places before a given one, by the two levels. -/
theorem sum_Iio_finSigmaFinEquiv {M : Type*} [AddCommMonoid M] (g : (Σ i, Fin (d' i)) → M)
    (i : Fin d) (j : Fin (d' i)) :
    ∑ p ∈ Finset.Iio (finSigmaFinEquiv ⟨i, j⟩), g (finSigmaFinEquiv.symm p) =
      (∑ i' ∈ Finset.Iio i, ∑ j', g ⟨i', j'⟩) + ∑ j' ∈ Finset.Iio j, g ⟨i, j'⟩ := by
  classical
  have himage : Finset.Iio (finSigmaFinEquiv ⟨i, j⟩) =
      ((Finset.Iio i).sigma (fun i' => (Finset.univ : Finset (Fin (d' i')))) ∪
        (Finset.Iio j).image (Sigma.mk i)).map finSigmaFinEquiv.toEmbedding := by
    ext p
    obtain ⟨⟨a, b⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    simp only [Finset.mem_Iio, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_union,
      Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_image, finSigmaFinEquiv_lt_iff]
    constructor
    · rintro (h | ⟨rfl, h⟩)
      exacts [.inl h, .inr ⟨b, h, rfl⟩]
    · rintro (h | ⟨j', h, e⟩)
      · exact .inl h
      · cases e
        exact .inr ⟨rfl, h⟩
  rw [himage, Finset.sum_map, Finset.sum_union, Finset.sum_sigma,
    Finset.sum_image fun a _ b _ e => eq_of_heq (Sigma.mk.inj e).2]
  · simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  · refine Finset.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hq'
    exact lt_irrefl i (Finset.mem_Iio.1 (Finset.mem_sigma.1 hq).1)

variable {C : ∀ i, Fin (d' i) → Type u} [∀ i j, Category.{v} (C i j)]

/-- A family of families of objects as one family, listed level by level. -/
abbrev flattenFunctor (C : ∀ i, Fin (d' i) → Type u) [∀ i j, Category.{v} (C i j)] :
    (∀ i j, C i j) ⥤ ∀ p, C (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 :=
  Functor.pi' fun p => Pi.eval (fun i => ∀ j, C i j) (finSigmaFinEquiv.symm p).1 ⋙
    Pi.eval (C (finSigmaFinEquiv.symm p).1) (finSigmaFinEquiv.symm p).2

variable [∀ i j, Preadditive (C i j)] {C' : Fin d → Type u'} [∀ i, Category.{v'} (C' i)]
  [∀ i, Preadditive (C' i)] {E : Type u''} [Category.{v''} E] [Preadditive E]
  (H : (∀ p, C (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ⥤ E) [H.IsMultiadditive]
  (F : (∀ i, C' i) ⥤ E) [F.IsMultiadditive]
  (G : ∀ i, (∀ j, C i j) ⥤ C' i) [∀ i, (G i).IsMultiadditive]
  (K : ∀ i j, CochainComplex (Mat_ (C i j)) ℤ) [∀ i j, Finite (Σ s, ((K i j).X s).ι)]

/-- The complexes of a family of families, listed level by level. -/
abbrev flattenComplexes (p : Fin (∑ i, d' i)) :
    CochainComplex (Mat_ (C (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)) ℤ :=
  K (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- The inner tensor products. -/
abbrev innerComplexes (i : Fin d) : CochainComplex (Mat_ (C' i)) ℤ :=
  (G i).tensorComplex (K i)

variable {G K}

/-- Summands of the inner tensor products as summands of all complexes, listed level by level. -/
def flattenSummands (z : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) (p : Fin (∑ i, d' i)) :
    Σ s, ((flattenComplexes K p).X s).ι :=
  (z (finSigmaFinEquiv.symm p).1).2.1 (finSigmaFinEquiv.symm p).2

omit [∀ i, (G i).IsMultiadditive] in
theorem sum_flattenSummands [∀ i, (G i).IsMultiadditive]
    (z : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    ∑ p, (flattenSummands z p).1 = ∑ i, (z i).1 := by
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (z i).2.2
  have key : ∀ q : Σ i, Fin (d' i), q = ⟨i, j⟩ →
      ((z q.1).2.1 q.2).1 = ((z i).2.1 j).1 := by rintro _ rfl; rfl
  exact key _ (finSigmaFinEquiv.symm_apply_apply _)

variable (G K)

/-- The summands of the nested tensor product are those of the flat one. -/
def flattenEquiv (r : ℤ) :
    ((F.tensorComplex (innerComplexes G K)).X r).ι ≃
      ((H.tensorComplex (flattenComplexes K)).X r).ι :=
  Equiv.ofBijective (fun z => ⟨flattenSummands z.1, (sum_flattenSummands z.1).trans z.2⟩)
    ⟨fun z z' h => by
      have h' : ∀ q : Σ i, Fin (d' i), (z.1 q.1).2.1 q.2 = (z'.1 q.1).2.1 q.2 := fun q => by
        obtain ⟨p, rfl⟩ := finSigmaFinEquiv.symm.surjective q
        exact congrFun (congrArg Subtype.val h) p
      refine Subtype.ext (funext fun i => ?_)
      have e : ∀ j, (z.1 i).2.1 j = (z'.1 i).2.1 j := fun j => h' ⟨i, j⟩
      have key : ∀ a b : Σ s, ((innerComplexes G K i).X s).ι, (∀ j, a.2.1 j = b.2.1 j) → a = b := by
        rintro ⟨s, y, hy⟩ ⟨s', y', hy'⟩ e
        obtain rfl : y = y' := funext e
        obtain rfl := hy.symm.trans hy'
        rfl
      exact key _ _ e,
    fun x => by
      let w := Equiv.piCongrLeft (fun q : Σ i, Fin (d' i) => Σ s, ((K q.1 q.2).X s).ι)
        finSigmaFinEquiv.symm x.1
      have hw : ∀ p, w (finSigmaFinEquiv.symm p) = x.1 p := fun p =>
        Equiv.piCongrLeft_apply_apply _ _ _ _
      let z : ∀ i, Σ s, ((innerComplexes G K i).X s).ι := fun i =>
        ⟨∑ j, (w ⟨i, j⟩).1, fun j => w ⟨i, j⟩, rfl⟩
      have hz : flattenSummands z = x.1 := funext hw
      exact ⟨⟨z, (sum_flattenSummands z).symm.trans (hz ▸ x.2)⟩, Subtype.ext hz⟩⟩

variable {G K}

theorem differentialEntry_innerComplexes (i : Fin d)
    (a b : Σ s, ((innerComplexes G K i).X s).ι) :
    differentialEntry (innerComplexes G K) i a b = (G i).tensorEntry (K i) a.2.1 b.2.1 := by
  obtain ⟨s, y⟩ := a
  obtain ⟨t, y'⟩ := b
  by_cases h : s + 1 = t
  · subst h
    exact (G i).tensorComplex_d_apply (K i) s y y'
  · rw [(G i).tensorEntry_eq_zero y.2 fun e => h (y'.2.symm.trans e).symm]
    exact congrFun (congrFun ((innerComplexes G K i).shape _ _ h) y) y'

theorem identityEntry_innerComplexes (i : Fin d) (a b : Σ s, ((innerComplexes G K i).X s).ι) :
    identityEntry (innerComplexes G K) i a b =
      (G i).map ((fun j => identityEntry (K i) j (a.2.1 j) (b.2.1 j)) :
        tensorSummand (K i) a.2.1 ⟶ tensorSummand (K i) b.2.1) := by
  by_cases h : a = b
  · subst h
    rw [identityEntry_self]
    refine ((congrArg (G i).map (funext fun j => ?_)).trans ((G i).map_id _)).symm
    rw [identityEntry_self]
    rfl
  · rw [identityEntry_of_ne i h]
    obtain ⟨j, hj⟩ : ∃ j, a.2.1 j ≠ b.2.1 j := not_forall.1 fun e => h <| by
      obtain ⟨s, y, hy⟩ := a
      obtain ⟨s', y', hy'⟩ := b
      obtain rfl : y = y' := funext e
      obtain rfl := hy.symm.trans hy'
      rfl
    exact ((G i).map_eq_zero_of_coord j (identityEntry_of_ne j hj)).symm

/-- The inner summands as a family of families of objects. -/
abbrev nestSummand (z : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) : ∀ i j, C i j :=
  fun i => tensorSummand (K i) (z i).2.1

/-- The differential at one place of one inner product and identities at all others. -/
def nestFamily (q : Σ i, Fin (d' i)) (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    nestSummand z ⟶ nestSummand z' :=
  fun i j => if (⟨i, j⟩ : Σ i, Fin (d' i)) = q then
      differentialEntry (K i) j ((z i).2.1 j) ((z' i).2.1 j)
    else identityEntry (K i) j ((z i).2.1 j) ((z' i).2.1 j)

/-- The image of `nestFamily` under the composite functor. -/
def nestTerm (q : Σ i, Fin (d' i)) (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    F.obj (tensorSummand (innerComplexes G K) z) ⟶ F.obj (tensorSummand (innerComplexes G K) z') :=
  (Functor.pi G ⋙ F).map (nestFamily q z z')

/-- The identity matrices in one inner product. -/
abbrev nestIdentity (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) (i : Fin d) :
    tensorSummand (K i) (z i).2.1 ⟶ tensorSummand (K i) (z' i).2.1 :=
  fun j => identityEntry (K i) j ((z i).2.1 j) ((z' i).2.1 j)

variable {H F}

/-- An entry of the nested tensor product is a signed sum over all places of both levels. -/
theorem tensorEntry_innerComplexes (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    F.tensorEntry (innerComplexes G K) z z' = ∑ q : Σ i, Fin (d' i),
      ((∑ i' ∈ Finset.Iio q.1, (z i').1) +
          ∑ j' ∈ Finset.Iio q.2, ((z q.1).2.1 j').1).negOnePow •
        F.nestTerm q z z' := by
  rw [tensorEntry, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.negOnePow_add, mul_smul, ← Finset.smul_sum]
  refine congrArg _ ?_
  let X := tensorSummand (innerComplexes G K) z
  let Y := tensorSummand (innerComplexes G K) z'
  let base : ∀ i', X i' ⟶ Y i' := fun i' => (G i').map (nestIdentity z z' i')
  have hfam : ∀ φ : ∀ i', X i' ⟶ Y i', (∀ i' ≠ i, φ i' = base i') →
      φ = Function.update base i (φ i) := fun φ hφ => by
    funext i'
    rcases eq_or_ne i' i with rfl | hi
    · rw [Function.update_self]
    · rw [Function.update_of_ne hi, hφ i' hi]
  have hj : ∀ j, F.nestTerm ⟨i, j⟩ z z' =
      ((F.multiMap X Y).toLinearMap base i)
        ((G i).map (tensorFamily (K i) j (z i).2.1 (z' i).2.1 : _ ⟶ _)) := fun j => by
    refine congrArg F.map ((hfam _ fun i' hi => congrArg (G i').map (funext fun j' =>
      if_neg fun e => hi (congrArg Sigma.fst e))).trans (congrArg (Function.update base i) ?_))
    refine congrArg (G i).map (funext fun j' => ?_)
    by_cases h : j' = j
    · subst h
      exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg fun e : (⟨i, j'⟩ : Σ i, Fin (d' i)) = ⟨i, j⟩ =>
        h (eq_of_heq (Sigma.mk.inj e).2)).trans (if_neg h).symm
  refine Eq.trans (congrArg F.map (hfam (tensorFamily (innerComplexes G K) i z z') fun i' hi =>
    (if_neg hi).trans (identityEntry_innerComplexes i' _ _))) ?_
  refine Eq.trans (congrArg (fun a => ((F.multiMap X Y).toLinearMap base i) a)
    ((tensorFamily_self i).trans (differentialEntry_innerComplexes i _ _))) ?_
  refine (_root_.map_sum ((F.multiMap X Y).toLinearMap base i) _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Units.smul_def]
  exact (_root_.map_zsmul ((F.multiMap X Y).toLinearMap base i) _ _).trans (congrArg _ (hj j).symm)

/-- The component at the inner summands of an isomorphism of composite functors. -/
def flattenApp (α : flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F)
    (z : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    F.obj (tensorSummand (innerComplexes G K) z) ⟶
      H.obj (tensorSummand (flattenComplexes K) (flattenSummands z)) :=
  α.inv.app (nestSummand z)

omit [Preadditive E] [H.IsMultiadditive] [F.IsMultiadditive] in
theorem flattenApp_naturality (α : flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F)
    (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) (q : Σ i, Fin (d' i)) :
    flattenApp α z ≫ H.map (tensorFamily (flattenComplexes K) (finSigmaFinEquiv q)
        (flattenSummands z) (flattenSummands z') : _ ⟶ _) =
      F.nestTerm q z z' ≫ flattenApp α z' := by
  refine Eq.trans ?_ (α.inv.naturality (nestFamily q z z')).symm
  refine congrArg (α.inv.app (nestSummand z) ≫ ·) (congrArg H.map (funext fun p => ?_))
  show (if p = finSigmaFinEquiv q then _ else _) = if finSigmaFinEquiv.symm p = q then _ else _
  by_cases h : p = finSigmaFinEquiv q
  · exact (if_pos h).trans (if_pos ((Equiv.symm_apply_eq _).2 h)).symm
  · exact (if_neg h).trans (if_neg fun e => h ((Equiv.symm_apply_eq _).1 e)).symm

omit [H.IsMultiadditive] in
/-- Entries of the flat and of the nested tensor product correspond. -/
theorem tensorEntry_flatten (α : flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F)
    (z z' : ∀ i, Σ s, ((innerComplexes G K i).X s).ι) :
    flattenApp α z ≫
        H.tensorEntry (flattenComplexes K) (flattenSummands z) (flattenSummands z') =
      F.tensorEntry (innerComplexes G K) z z' ≫ flattenApp α z' := by
  rw [tensorEntry_innerComplexes, Preadditive.sum_comp, tensorEntry, Preadditive.comp_sum,
    ← finSigmaFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hsign : ∑ p ∈ Finset.Iio (finSigmaFinEquiv q), (flattenSummands z p).1 =
      (∑ i' ∈ Finset.Iio q.1, (z i').1) + ∑ j' ∈ Finset.Iio q.2, ((z q.1).2.1 j').1 := by
    refine (sum_Iio_finSigmaFinEquiv (fun q => ((z q.1).2.1 q.2).1) q.1 q.2).trans ?_
    exact congrArg (· + _) (Finset.sum_congr rfl fun i' _ => (z i').2.2)
  rw [hsign, Units.smul_def, Units.smul_def, Preadditive.comp_zsmul]
  exact (congrArg _ (flattenApp_naturality α z z' q)).trans (Preadditive.zsmul_comp _ _ _).symm

variable (K) in
/-- Tensoring along a composite is tensoring in two stages. -/
def tensorComplexSubstitution (α : flattenFunctor C ⋙ H ≅ Functor.pi G ⋙ F) :
    H.tensorComplex (flattenComplexes K) ≅
      F.tensorComplex fun i => (G i).tensorComplex (K i) :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun r => Mat_.reindexIso (M := (F.tensorComplex (innerComplexes G K)).X r)
      (N := (H.tensorComplex (flattenComplexes K)).X r) (H.flattenEquiv F G K r)
      fun z => (α.app (nestSummand z.1)).symm)
    (by
      rintro r _ (rfl : r + 1 = _)
      refine Mat_.hom_ext _ _ fun z x => ?_
      obtain ⟨z', rfl⟩ := (H.flattenEquiv F G K (r + 1)).surjective x
      refine (Mat_.reindex_comp_apply _ _ _ z _).trans (Eq.trans ?_
        (Mat_.comp_reindex_apply _ _ _ z z').symm)
      exact (congrArg (_ ≫ ·) (H.tensorComplex_d_apply _ r _ _)).trans
        ((tensorEntry_flatten α z.1 z'.1).trans
          (congrArg (· ≫ _) (F.tensorComplex_d_apply _ r z z')).symm))).symm

end CategoryTheory.Functor

end
