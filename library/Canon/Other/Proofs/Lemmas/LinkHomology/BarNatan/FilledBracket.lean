import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledSweep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.LinkHomology.BarNatan.KobAction

/-!
# The bracket of a filled arc diagram

The bracket of an arc diagram filled with tangle diagrams is the tensor product, along the action
of the arc diagram, of their brackets: the states correspond, so do the edges, and the signs
differ by the parity of the negative crossings before the changed one.
-/

namespace Canon.BarNatan.UndottedCob

open CategoryTheory

variable {R : Type*} [CommRing R] {n : ℕ} {X Y : UndottedCob R n}

/-- An isomorphism times a power of `-1`. -/
noncomputable def signedIso (m : ℕ) (e : X ≅ Y) : X ≅ Y where
  hom := ((-1) ^ m : R) • e.hom
  inv := ((-1) ^ m : R) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.hom_inv_id, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨m, rfl⟩, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, e.inv_hom_id, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨m, rfl⟩, one_smul]

theorem neg_one_pow_smul_comp {Z : UndottedCob R n} (a b : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (((-1) ^ a : R) • f) ≫ (((-1) ^ b : R) • g) = ((-1) ^ (a + b) : R) • (f ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]

/-- An integral sign is the power of `-1` with exponent of the same parity. -/
theorem negOnePow_smul {m : ℤ} {N : ℕ} (h : Even (m - N)) (f : X ⟶ Y) :
    m.negOnePow • f = ((-1) ^ N : R) • f := by
  rw [(Int.negOnePow_eq_iff m N).2 h]
  clear h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ, mul_neg_one, neg_smul]

end Canon.BarNatan.UndottedCob

namespace CategoryTheory.Functor

universe u v u' v'

variable {d : ℕ} {C : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- A complex of the same shape whose entries are those of a tensor product under isomorphisms of
the summands is isomorphic to it, by diagonal matrices. -/
theorem exists_tensorComplex_iso (F : (∀ i, C i) ⥤ E) [F.IsMultiadditive]
    (K : ∀ i, CochainComplex (Mat_ (C i)) ℤ) [∀ i, Finite (Σ s, ((K i).X s).ι)]
    [inst : ∀ r, Fintype {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r}]
    (Y : ∀ r, {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r} → E)
    (d' : ∀ r, (⟨_, Y r⟩ : Mat_ E) ⟶ ⟨_, Y (r + 1)⟩) (hd' : ∀ r, d' r ≫ d' (r + 1) = 0)
    (Φ : ∀ r x, F.obj (tensorSummand K x.1) ≅ Y r x)
    (h : ∀ r x y, (Φ r x).hom ≫ d' r x y = F.tensorEntry K x.1 y.1 ≫ (Φ (r + 1) y).hom) :
    ∃ e : F.tensorComplex K ≅ CochainComplex.of (fun r => (⟨_, Y r⟩ : Mat_ E)) d' hd',
      (∀ r (x : {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r}),
        @Eq (F.obj (tensorSummand K x.1) ⟶ Y r x) (e.hom.f r x x) (Φ r x).hom) ∧
        ∀ r (x y : {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r}), x ≠ y →
          e.hom.f r x y = 0 := by
  obtain rfl : inst = fun r => Fintype.ofFinite _ := Subsingleton.elim _ _
  let : ∀ r, Fintype {x : ∀ i, Σ s, ((K i).X s).ι // ∑ i, (x i).1 = r} :=
    fun r => Fintype.ofFinite _
  refine Mat_.exists_iso_of_iso (fun r x => F.obj (tensorSummand K x.1)) Y
    (fun r x y => F.tensorEntry K x.1 y.1) d' (fun r => ?_) hd' Φ h
  have e : ∀ r, (F.tensorComplex K).d r (r + 1) =
      fun (x : ((F.tensorComplex K).X r).ι) (y : ((F.tensorComplex K).X (r + 1)).ι) =>
        F.tensorEntry K x.1 y.1 := fun r =>
    funext fun x => funext fun y => F.tensorComplex_d_apply K r x y
  have hdd := (F.tensorComplex K).d_comp_d r (r + 1) (r + 1 + 1)
  rw [e, e] at hdd
  exact hdd

end CategoryTheory.Functor

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan

variable {b : ℕ} {C : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin C.numCrossings)}

/-- The surface between two states that are equal or differ at one crossing. -/
noncomputable def stepCobordism (hC : C.IsPlanar) (h : B = B' ∨ B ⋖ B') :
    Cobordism (stateSmoothing hC B) (stateSmoothing hC B') where
  components := sweepComponents hC B B'
  countP_eq_one := countP_sweepComponents hC B B'
  isSurface p hp := by
    rcases h with rfl | h
    · rw [sweepComponents_self] at hp
      exact Cobordism.isSurface_idComponents hp
    · exact hC.isSurface_sweepComponents h hp

theorem isUndotted_stepCobordism (hC : C.IsPlanar) (h : B = B' ∨ B ⋖ B') :
    (stepCobordism hC h).IsUndotted := by
  intro p hp
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hC).1 hp
  rfl

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.ArcCode

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)
  (C : ∀ i, UnorientedVirtualTangleDiagram (k i)) {R : Type*} [CommRing R]

theorem joinedState_injective : Function.Injective (D.joinedState C) := fun B B' h => by
  funext i
  ext c
  rw [← D.mem_joinedState C, h, D.mem_joinedState C]

theorem joinedState_surjective : Function.Surjective (D.joinedState C) := fun S => by
  refine ⟨fun i => {c | D.fillCrossing C ⟨i, c⟩ ∈ S}, Finset.ext fun z => ?_⟩
  obtain ⟨⟨i, c⟩, rfl⟩ := (D.fillCrossing C).surjective z
  rw [D.mem_joinedState C]
  simp

theorem card_joinedState (B : ∀ i, Finset (Fin (C i).numCrossings)) :
    (D.joinedState C B).card = ∑ i, (B i).card := by
  rw [joinedState, Finset.card_map, Finset.card_sigma]

variable {B B' : ∀ i, Finset (Fin (C i).numCrossings)}

theorem joinedState_eq_insert {i : Fin d} {a : Fin (C i).numCrossings}
    (hi : B' i = insert a (B i)) (ho : ∀ j ≠ i, B' j = B j) :
    D.joinedState C B' = insert (D.fillCrossing C ⟨i, a⟩) (D.joinedState C B) := by
  ext z
  obtain ⟨⟨j, c⟩, rfl⟩ := (D.fillCrossing C).surjective z
  rw [Finset.mem_insert, D.mem_joinedState C, D.mem_joinedState C,
    (D.fillCrossing C).injective.eq_iff]
  rcases eq_or_ne j i with rfl | hj
  · rw [hi, Finset.mem_insert]
    exact or_congr (by simp) Iff.rfl
  · rw [ho j hj]
    exact ⟨.inr, fun h => h.resolve_left fun e => hj (congrArg Sigma.fst e)⟩

/-- An edge of the cube of a filled diagram changes one crossing of one piece. -/
theorem joinedState_covBy_iff :
    D.joinedState C B ⋖ D.joinedState C B' ↔ ∃ i, B i ⋖ B' i ∧ ∀ j ≠ i, B' j = B j := by
  classical
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.covBy_iff_exists_insert.1 h
    obtain ⟨⟨i, a⟩, rfl⟩ := (D.fillCrossing C).surjective z
    rw [D.mem_joinedState C] at hz
    have key : Function.update B i (insert a (B i)) = B' := D.joinedState_injective C <|
      (D.joinedState_eq_insert C (B := B) (Function.update_self ..)
        fun j hj => Function.update_of_ne hj ..).trans he
    subst key
    exact ⟨i, by rw [Function.update_self]; exact Finset.covBy_insert hz,
      fun j hj => Function.update_of_ne hj ..⟩
  · rintro ⟨i, h, ho⟩
    obtain ⟨a, ha, he⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [D.joinedState_eq_insert C he.symm ho]
    exact Finset.covBy_insert fun h => ha ((D.mem_joinedState C).1 h)

/-- The crossings of a filled diagram come in the order of the holes. -/
theorem fillCrossing_lt_iff {i j : Fin d} {a : Fin (C i).numCrossings}
    {c : Fin (C j).numCrossings} :
    D.fillCrossing C ⟨j, c⟩ < D.fillCrossing C ⟨i, a⟩ ↔
      j < i ∨ ∃ h : j = i, Fin.cast (congrArg (fun i => (C i).numCrossings) h) c < a := by
  let g : ℕ → ℕ := fun m => if h : m < d then (C ⟨m, h⟩).numCrossings else 0
  have hval : ∀ (i : Fin d) (a : Fin (C i).numCrossings),
      (D.fillCrossing C ⟨i, a⟩ : ℕ) = (∑ m ∈ Finset.range i, g m) + a := fun i a => by
    refine (finSigmaFinEquiv_apply (⟨i, a⟩ : Σ i, Fin (C i).numCrossings)).trans ?_
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g, dif_pos (m.isLt.trans i.isLt)]
    rfl
  have hlt : ∀ {i j : Fin d} (a : Fin (C i).numCrossings) (c : Fin (C j).numCrossings), j < i →
      (D.fillCrossing C ⟨j, c⟩ : ℕ) < D.fillCrossing C ⟨i, a⟩ := fun {i j} a c h => by
    rw [hval, hval]
    have h₁ : (∑ m ∈ Finset.range ((j : ℕ) + 1), g m) ≤ ∑ m ∈ Finset.range i, g m :=
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    rw [Finset.sum_range_succ, show g j = (C j).numCrossings from dif_pos j.isLt] at h₁
    have := c.isLt
    omega
  rw [Fin.lt_def]
  rcases lt_trichotomy j i with h | rfl | h
  · exact iff_of_true (hlt a c h) (.inl h)
  · rw [hval, hval, Nat.add_lt_add_iff_left]
    exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (absurd · (lt_irrefl _)) fun ⟨_, h⟩ => h⟩
  · exact iff_of_false (hlt c a h).asymm (by simp [h.asymm, h.ne'])

/-- Before a crossing stand the state of the earlier pieces and the earlier crossings of its own. -/
theorem card_filter_lt (B : ∀ i, Finset (Fin (C i).numCrossings)) (i : Fin d)
    (a : Fin (C i).numCrossings) :
    ((D.joinedState C B).filter fun z => z < D.fillCrossing C ⟨i, a⟩).card =
      (∑ j ∈ Finset.Iio i, (B j).card) + ((B i).filter fun c => c < a).card := by
  rw [joinedState, Finset.filter_map, Finset.card_map,
    show (Finset.univ.sigma B).filter ((fun z => z < D.fillCrossing C ⟨i, a⟩) ∘
        (D.fillCrossing C).toEmbedding) =
      Finset.univ.sigma fun j => (B j).filter fun c => D.fillCrossing C ⟨j, c⟩ <
        D.fillCrossing C ⟨i, a⟩ by ext ⟨j, c⟩; simp,
    Finset.card_sigma, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  congr 1
  · refine Finset.sum_congr (by ext j; simp) fun j hj => congrArg Finset.card ?_
    exact Finset.filter_true_of_mem fun c _ =>
      (D.fillCrossing_lt_iff C).2 (.inl (Finset.mem_Iio.1 hj))
  · rw [Finset.sum_eq_single i]
    · refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
      simp [D.fillCrossing_lt_iff C]
    · intro j hj hne
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      rw [D.fillCrossing_lt_iff C]
      rintro (h | ⟨h, -⟩)
      exacts [(Finset.mem_filter.1 hj).2 h, hne h]
    · intro h
      exact (h (by simp)).elim

/-- A weight of a state whose change along an edge is the weight of the pieces before it. -/
def stateWeight (M : Fin d → ℕ) (B : ∀ i, Finset (Fin (C i).numCrossings)) : ℕ :=
  ∑ i, (B i).card * ∑ j ∈ Finset.Iio i, M j

theorem stateWeight_insert (M : Fin d → ℕ) {i : Fin d} {a : Fin (C i).numCrossings}
    (ha : a ∉ B i) (hi : B' i = insert a (B i)) (ho : ∀ j ≠ i, B' j = B j) :
    stateWeight C M B' = stateWeight C M B + ∑ j ∈ Finset.Iio i, M j := by
  unfold stateWeight
  have hrest : ∑ j ∈ Finset.univ.erase i, (B' j).card * ∑ j ∈ Finset.Iio j, M j =
      ∑ j ∈ Finset.univ.erase i, (B j).card * ∑ j ∈ Finset.Iio j, M j :=
    Finset.sum_congr rfl fun j hj => by rw [ho j (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _
    (fun j => (B j).card * ∑ j ∈ Finset.Iio j, M j) (Finset.mem_univ i), hrest, hi,
    Finset.card_insert_of_notMem ha]
  ring

variable (hC : ∀ i, (C i).IsPlanar) (hF : (D.fill C).IsPlanar)

/-- The smoothing of a state of the filled diagram is the diagram applied to those of the pieces. -/
noncomputable def stateIso (R : Type*) [CommRing R] (B : ∀ i, Finset (Fin (C i).numCrossings)) :
    (D.cobFunctor R).obj (fun i => ⟨stateFamily C hC B i⟩) ≅
      ⟨stateSmoothing hF (D.joinedState C B)⟩ :=
  UndottedCob.relabelIso (D.stateCircleEquiv C B hC hF) (D.fill_matching C B hC hF)

/-- An edge of the cube of the filled diagram is the diagram applied to an edge of one piece. -/
theorem map_step_comp_stateIso (h : ∀ j, B j = B' j ∨ B j ⋖ B' j)
    (hJ : D.joinedState C B ⋖ D.joinedState C B') :
    (D.cobFunctor R).map (fun j =>
          UndottedCob.ofCobordism (stepCobordism (hC j) (h j))
            (isUndotted_stepCobordism (hC j) (h j)) :
          (fun j => (⟨stateFamily C hC B j⟩ : UndottedCob R (k j))) ⟶
            fun j => ⟨stateFamily C hC B' j⟩) ≫
        (D.stateIso C hC hF R B').hom =
      (D.stateIso C hC hF R B).hom ≫ UndottedCob.ofCobordism
        (X := ⟨stateSmoothing hF (D.joinedState C B)⟩)
        (Y := ⟨stateSmoothing hF (D.joinedState C B')⟩)
        (stateSaddle hF hJ) (isUndotted_stateSaddle hF hJ) := by
  rw [D.cobFunctor_map_ofCobordism]
  show _ ≫ UndottedCob.ofCobordism _ (UndottedCob.isUndotted_relabel _ _) =
    UndottedCob.ofCobordism _ (UndottedCob.isUndotted_relabel _ _) ≫ _
  refine (UndottedCob.ofCobordism_comp _ _ _ _).trans
    (Eq.trans ?_ (UndottedCob.ofCobordism_comp _ _ _ _).symm)
  exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_eq _ _ _ _
    (D.fillCobordism fun j => stepCobordism (hC j) (h j)) _
    (D.sweepComponents_fill C hC hF (fun j => stepCobordism (hC j) (h j)) fun _ => rfl)).symm)

/-- A diagram applied to multiples is the product multiple of its value. -/
theorem cobFunctor_map_smul {X Y : ∀ i, UndottedCob R (k i)} (c : Fin d → R) (f : X ⟶ Y) :
    (D.cobFunctor R).map (fun i => c i • f i : X ⟶ Y) =
      (∏ i, c i) • (D.cobFunctor R).map f :=
  Subtype.ext ((D.fillLocal (localRelations R)).map_smul_univ c fun i => (f i).1)

end Canon.ArcCode

namespace Canon.BarNatan

open UnorientedVirtualTangleDiagram ArcCode CategoryTheory

variable {R : Type*} [CommRing R] {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The state named by a degree and a summand of the bracket. -/
abbrev summandState {b : ℕ} {T : VirtualTangleDiagram b} {hT : T.IsPlanar}
    (x : Σ r, ((T.bracket R hT).X r).ι) : Finset (Fin T.numCrossings) :=
  (x.2 : T.Layer x.1).1

theorem summandState_degree {b : ℕ} {T : VirtualTangleDiagram b} {hT : T.IsPlanar}
    (x : Σ r, ((T.bracket R hT).X r).ι) :
    ((summandState x).card : ℤ) - T.numNegative = x.1 :=
  (x.2 : T.Layer x.1).2

theorem summandState_injective {b : ℕ} {T : VirtualTangleDiagram b} {hT : T.IsPlanar} :
    Function.Injective (summandState (R := R) (T := T) (hT := hT)) := by
  rintro ⟨r, (B : T.Layer r)⟩ ⟨s, (B' : T.Layer s)⟩ h
  have hrs : r = s := by
    have h' : B.1 = B'.1 := h
    rw [← B.2, ← B'.2, h']
  subst hrs
  exact congrArg (Sigma.mk r) (Subtype.ext h)

instance {b : ℕ} (T : VirtualTangleDiagram b) (hT : T.IsPlanar) :
    Finite (Σ r, ((T.bracket R hT).X r).ι) :=
  (kobBracket R T hT).property

/-- An entry of the differential of the bracket between summands of any degrees. -/
theorem differentialEntry_bracket (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)
    (j : Fin d) (a b : Σ r, (((T j).bracket R (hT j)).X r).ι) :
    Functor.differentialEntry (fun i => (T i).bracket R (hT i)) j a b =
      edgeEntry R (hT j) (summandState a) (summandState b) := by
  by_cases h : a.1 + 1 = b.1
  · obtain ⟨r, a⟩ := a
    obtain ⟨s, b⟩ := b
    dsimp only at h
    subst h
    exact VirtualTangleDiagram.bracketAlong_d (hT j) (fun _ => Equiv.refl _) r a b
  · refine (congrFun (congrFun (((T j).bracket R (hT j)).shape _ _ h) _) _).trans
      (edgeEntry_of_not_covBy fun hc => h ?_).symm
    obtain ⟨c, hc', he⟩ := Finset.covBy_iff_exists_insert.1 hc
    have ha := summandState_degree a
    have hb := summandState_degree b
    rw [show summandState b = insert c (summandState a) from he.symm,
      Finset.card_insert_of_notMem (show c ∉ summandState a from hc')] at hb
    omega

/-- An entry of the identity between summands with the same state is the product. -/
theorem identityEntry_bracket (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)
    (j : Fin d) {a b : Σ r, (((T j).bracket R (hT j)).X r).ι}
    (h : summandState a = summandState b) :
    Functor.identityEntry (fun i => (T i).bracket R (hT i)) j a b =
      UndottedCob.ofCobordism (stepCobordism (hT j) (.inl h))
        (isUndotted_stepCobordism (hT j) (.inl h)) := by
  obtain rfl := summandState_injective h
  rw [Functor.identityEntry, dif_pos rfl, eqToHom_refl]
  exact Subtype.ext (congrArg (localClass _)
    (Cobordism.ext (sweepComponents_self (hT j) _).symm))

variable (U : ArcCode k l) (T : ∀ i, VirtualTangleDiagram (k i)) (hT : ∀ i, (T i).IsPlanar)
  (hF : (U.fill fun i => (T i).toUnorientedVirtualTangleDiagram).IsPlanar)

/-- An edge of the filled diagram, through the signed isomorphisms of its states, is the entry of
the tensor product of the brackets. -/
theorem stateIso_comp_edgeEntry (x y : ∀ i, Σ r, (((T i).bracket R (hT i)).X r).ι) :
    (UndottedCob.signedIso
        (stateWeight (fun i => (T i).toUnorientedVirtualTangleDiagram) (fun i => (T i).numNegative)
          fun i => summandState (x i))
        (U.stateIso (fun i => (T i).toUnorientedVirtualTangleDiagram) hT hF R
          fun i => summandState (x i))).hom ≫
      edgeEntry R hF (U.joinedState _ fun i => summandState (x i))
        (U.joinedState _ fun i => summandState (y i)) =
    (U.cobFunctor R).tensorEntry (fun i => (T i).bracket R (hT i)) x y ≫
      (UndottedCob.signedIso
        (stateWeight (fun i => (T i).toUnorientedVirtualTangleDiagram) (fun i => (T i).numNegative)
          fun i => summandState (y i))
        (U.stateIso (fun i => (T i).toUnorientedVirtualTangleDiagram) hT hF R
          fun i => summandState (y i))).hom := by
  classical
  by_cases hJ : U.joinedState (fun i => (T i).toUnorientedVirtualTangleDiagram)
      (fun i => summandState (x i)) ⋖ U.joinedState _ fun i => summandState (y i)
  swap
  · rw [edgeEntry_of_not_covBy hJ, Limits.comp_zero]
    refine Eq.symm ((congrArg (· ≫ _) ?_).trans Limits.zero_comp)
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ho : ∀ j ≠ i, x j = y j
    · rw [(U.cobFunctor R).map_eq_zero_of_coord i ?_, smul_zero]
      rw [Functor.tensorFamily_self, differentialEntry_bracket]
      exact edgeEntry_of_not_covBy fun hc => hJ ((U.joinedState_covBy_iff _).2
        ⟨i, hc, fun j hj => congrArg summandState (ho j hj).symm⟩)
    · simp only [not_forall] at ho
      obtain ⟨j, hj, hxy⟩ := ho
      rw [(U.cobFunctor R).map_eq_zero_of_coord j (Functor.tensorFamily_of_ne hj hxy), smul_zero]
  obtain ⟨i, hi, ho⟩ := (U.joinedState_covBy_iff _).1 hJ
  obtain ⟨a, ha, he⟩ := Finset.covBy_iff_exists_insert.1 hi
  have hstep : ∀ j, summandState (x j) = summandState (y j) ∨
      summandState (x j) ⋖ summandState (y j) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    exacts [.inr hi, .inl (ho j hj).symm]
  rw [Functor.tensorEntry, Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ i) h)]
  swap
  · intro j _ hj
    rw [(U.cobFunctor R).map_eq_zero_of_coord i
      (Functor.tensorFamily_of_ne (Ne.symm hj) fun h => hi.ne (congrArg summandState h)), smul_zero]
  set q := ((summandState (x i)).filter fun c => c < a).card with hq
  have hfam : Functor.tensorFamily (fun i => (T i).bracket R (hT i)) i x y = fun j =>
      (if j = i then ((-1) ^ q : R) else 1) • (UndottedCob.ofCobordism (stepCobordism (hT j)
        (hstep j)) (isUndotted_stepCobordism (hT j) (hstep j)) :
          Functor.tensorSummand (fun i => (T i).bracket R (hT i)) x j ⟶
            Functor.tensorSummand (fun i => (T i).bracket R (hT i)) y j) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Functor.tensorFamily_self, differentialEntry_bracket, if_pos rfl,
        edgeEntry_eq (hT j) hi (a := a) (by rw [← he, Finset.insert_sdiff_cancel ha])]
      rfl
    · refine (if_neg hj).trans ((identityEntry_bracket T hT j (ho j hj).symm).trans ?_)
      rw [if_neg hj]
      exact (one_smul R _).symm
  have hsign : Even (∑ j ∈ Finset.Iio i, (x j).1 -
      ((∑ j ∈ Finset.Iio i, (summandState (x j)).card) +
        ∑ j ∈ Finset.Iio i, (T j).numNegative : ℕ)) := by
    refine ⟨-∑ j ∈ Finset.Iio i, ((T j).numNegative : ℤ), ?_⟩
    simp only [← summandState_degree, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_sum]
    ring
  rw [UndottedCob.negOnePow_smul (R := R) hsign, hfam, U.cobFunctor_map_smul,
    Finset.prod_ite_eq', if_pos (Finset.mem_univ i), smul_smul, ← pow_add,
    edgeEntry_eq hF hJ (a := U.fillCrossing _ ⟨i, a⟩) (by
      rw [U.joinedState_eq_insert _ he.symm ho, Finset.insert_sdiff_cancel
        fun h => ha ((U.mem_joinedState _).1 h)]),
    U.card_filter_lt]
  have hw := stateWeight_insert (fun i => (T i).toUnorientedVirtualTangleDiagram)
    (fun i => (T i).numNegative) ha he.symm ho
  simp only [UndottedCob.signedIso]
  rw [hw]
  refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans
    (Eq.trans ?_ (UndottedCob.neg_one_pow_smul_comp _ _ _ _).symm)
  refine congrArg₂ (· • ·) ?_ (U.map_step_comp_stateIso _ hT hF hstep hJ).symm
  ring_nf
  simp [← hq, pow_mul']

omit hT in
/-- The negative crossings of a filled diagram are those of the pieces. -/
theorem numNegative_fill {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) :
    (D.orientedFill hD T hs).numNegative = ∑ i, (T i).numNegative := by
  classical
  let C := fun i => (T i).toUnorientedVirtualTangleDiagram
  show (Finset.univ.filter fun z => _).card = ∑ i, (Finset.univ.filter fun c => _).card
  rw [← Finset.card_sigma]
  refine (Finset.card_equiv (D.fillCrossing C) fun ⟨i, c⟩ => ?_).symm
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ p : Σ i, Fin (C i).numCrossings, p = ⟨i, c⟩ →
      (T p.1).isPositive p.2 = (T i).isPositive c := by rintro _ rfl; rfl
  have := key _ ((D.fillCrossing C).symm_apply_apply ⟨i, c⟩)
  refine (Eq.congr_left this.symm).trans ?_
  exact ⟨fun h => (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, h⟩,
    fun h => ((@Finset.mem_filter _ _ (_) _ _).1 h).2⟩

/-- The summands of a degree in the tensor product of the brackets. -/
abbrev TensorLayer (R : Type*) [CommRing R] (T : ∀ i, VirtualTangleDiagram (k i))
    (hT : ∀ i, (T i).IsPlanar) (r : ℤ) : Type :=
  {x : ∀ i, Σ s, (((T i).bracket R (hT i)).X s).ι // ∑ i, (x i).1 = r}

omit hT in
/-- The degree of a state of a filled diagram is the sum of those of the states of the pieces. -/
theorem card_fill_state {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ((D.joinedState (fun i => (T i).toUnorientedVirtualTangleDiagram) B).card : ℤ) -
      ((D.orientedFill hD T hs).numNegative : ℤ) = ∑ i, (((B i).card : ℤ) - (T i).numNegative) := by
  refine (congrArg₂ (fun a b : ℕ => (a : ℤ) - b)
    (D.card_joinedState (fun i => (T i).toUnorientedVirtualTangleDiagram) B)
    (numNegative_fill T D hD hs)).trans ?_
  simp only [Nat.cast_sum, Finset.sum_sub_distrib]

variable (R) in
/-- The states of a filled diagram in a degree are the summands of that degree in the tensor
product of the brackets. -/
noncomputable def fillLayerEquiv {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) (r : ℤ) :
    TensorLayer R T hT r ≃ (D.orientedFill hD T hs).Layer r :=
  Equiv.ofBijective
    (fun x => ⟨D.joinedState (fun i => (T i).toUnorientedVirtualTangleDiagram)
        fun i => summandState (x.1 i), by
      refine (card_fill_state T D hD hs _).trans (Eq.trans ?_ x.2)
      exact Finset.sum_congr rfl fun i _ => summandState_degree _⟩)
    ⟨fun x y h => Subtype.ext (funext fun i => summandState_injective
        (congrFun (D.joinedState_injective _ (congrArg Subtype.val h)) i)),
      fun ⟨S, hS⟩ => by
        obtain ⟨B, rfl⟩ :=
          D.joinedState_surjective (fun i => (T i).toUnorientedVirtualTangleDiagram) S
        let x : ∀ i, Σ s, (((T i).bracket R (hT i)).X s).ι := fun i =>
          ⟨((B i).card : ℤ) - (T i).numNegative, (⟨B i, rfl⟩ : (T i).Layer _)⟩
        refine ⟨⟨x, ?_⟩, rfl⟩
        exact ((card_fill_state T D hD hs B).symm.trans hS)⟩

noncomputable instance (r : ℤ) : Fintype (TensorLayer R T hT r) :=
  Fintype.ofFinite _

/-- The tensor product of the brackets of the pieces is the bracket of the filled diagram, by the
signed renaming cylinders of the states. -/
theorem exists_bracket_fill_iso {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) :
    ∃ e : (D.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ≅
        (D.orientedFill hD T hs).bracket R (D.isPlanar_orientedFill hD T hs hT),
      (∀ r (x : TensorLayer R T hT r), e.hom.f r x (fillLayerEquiv R T hT D hD hs r x) =
        (UndottedCob.signedIso
          (stateWeight (fun i => (T i).toUnorientedVirtualTangleDiagram)
            (fun i => (T i).numNegative) fun i => summandState (x.1 i))
          (D.stateIso (fun i => (T i).toUnorientedVirtualTangleDiagram) hT
            (D.isPlanar_orientedFill hD T hs hT) R fun i => summandState (x.1 i))).hom) ∧
        ∀ r (x : TensorLayer R T hT r) B, B ≠ fillLayerEquiv R T hT D hD hs r x →
          e.hom.f r x B = 0 := by
  have hP := D.isPlanar_orientedFill hD T hs hT
  obtain ⟨g, hg, hg0⟩ := VirtualTangleDiagram.exists_bracketAlong_iso (k := R)
      hP (fillLayerEquiv R T hT D hD hs)
  obtain ⟨g', hg', hg'0⟩ :=
    Functor.exists_tensorComplex_iso
      (inst := fun r => inferInstanceAs (Fintype (TensorLayer R T hT r)))
      (D.cobFunctor R) (fun i => (T i).bracket R (hT i))
      (fun r x => ⟨stateSmoothing hP (fillLayerEquiv R T hT D hD hs r x).1⟩)
      (fun r x y => edgeEntry R hP (fillLayerEquiv R T hT D hD hs r x).1
        (fillLayerEquiv R T hT D hD hs (r + 1) y).1)
      (fun r => Mat_.hom_ext _ _ fun i j => (Mat_.comp_apply _ _ i j).trans
        (VirtualTangleDiagram.sum_edgeEntry_comp hP (fillLayerEquiv R T hT D hD hs)
          (fillLayerEquiv R T hT D hD hs r i) (fillLayerEquiv R T hT D hD hs (r + 1 + 1) j)))
      (fun r x => UndottedCob.signedIso
        (stateWeight (fun i => (T i).toUnorientedVirtualTangleDiagram) (fun i => (T i).numNegative)
          fun i => summandState (x.1 i))
        (D.stateIso (fun i => (T i).toUnorientedVirtualTangleDiagram) hT hP R
          fun i => summandState (x.1 i)))
      fun r x y => stateIso_comp_edgeEntry D T hT hP x.1 y.1
  have key : ∀ {M N K : Mat_ (UndottedCob R l)} (F : M ⟶ N) (G : N ⟶ K) (x : M.ι) (z : N.ι),
      (∀ z', z' ≠ z → F x z' = 0) → ∀ B, (F ≫ G) x B = F x z ≫ G z B := fun F G x z h B =>
    (Mat_.comp_apply F G x B).trans (Finset.sum_eq_single z
      (fun z' _ hz => by rw [h z' hz, Limits.zero_comp]) fun h => absurd (Finset.mem_univ _) h)
  refine ⟨g' ≪≫ g, fun r x => ?_, fun r x B hB => ?_⟩
  · refine (key (g'.hom.f r) (g.hom.f r) x x (fun z hz => hg'0 r x z (Ne.symm hz)) _).trans ?_
    exact (congrArg₂ (· ≫ ·) (hg' r x) (hg r x)).trans (Category.comp_id _)
  · refine (key (g'.hom.f r) (g.hom.f r) x x (fun z hz => hg'0 r x z (Ne.symm hz)) B).trans ?_
    exact (congrArg (_ ≫ ·) (hg0 r x B hB)).trans Limits.comp_zero

/-- The bracket of a filled diagram is the tensor product of the brackets of the pieces. -/
theorem nonempty_bracket_fill_iso {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : ArcCode k l) (hD : D.IsDirected s t) (hs : ∀ i, (T i).isInward = s i) :
    Nonempty ((D.orientedFill hD T hs).bracket R (D.isPlanar_orientedFill hD T hs hT) ≅
      (D.cobFunctor R).tensorComplex fun i => (T i).bracket R (hT i)) :=
  let ⟨e, _⟩ := exists_bracket_fill_iso (R := R) T hT D hD hs
  ⟨e.symm⟩

end Canon.BarNatan
