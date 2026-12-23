import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Attach

/-!
# The straight strip

The strip of parallel strands is a diagram without holes; attaching it does nothing, on codes and,
naturally and in degree zero, on complexes.
-/

noncomputable section

namespace Canon.ArcCode

open Sum Relation

variable (m : ℕ)

/-- No holes. -/
abbrev noHoles : Fin 0 → ℕ := fun p => p.elim0

/-- The pairing of the straight strip. -/
def straightPairing : Point noHoles (m + m) → Point noHoles (m + m)
  | inl y => y.1.elim0
  | inr o => inr (endCases innerEnd outerEnd o)

theorem straightPairing_outerEnd (j : Fin m) :
    straightPairing m (inr (outerEnd j)) = inr (innerEnd j) :=
  congrArg inr (endCases_outerEnd innerEnd outerEnd j)

theorem straightPairing_innerEnd (j : Fin m) :
    straightPairing m (inr (innerEnd j)) = inr (outerEnd j) :=
  congrArg inr (endCases_innerEnd innerEnd outerEnd j)

theorem straightPairing_straightPairing (x : Point noHoles (m + m)) :
    straightPairing m (straightPairing m x) = x := by
  rcases x with ⟨i, j⟩ | o
  · exact i.elim0
  · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end o <;>
      simp [straightPairing_outerEnd, straightPairing_innerEnd]

theorem straightPairing_ne (x : Point noHoles (m + m)) : straightPairing m x ≠ x := by
  rcases x with ⟨i, j⟩ | o
  · exact i.elim0
  · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end o
    all_goals
      simp only [straightPairing_outerEnd, straightPairing_innerEnd]
      intro h
      have := congrArg Fin.val (inr_injective h)
      have := val_innerEnd c
      simp only [outerEnd, Fin.val_castAdd] at *
      omega

/-- The strip of parallel strands, each outer end joined to the opposite inner end. -/
def straight : ArcCode noHoles (m + m) :=
  .mk
    (numFreeCircles := 0)
    (arc := Function.Involutive.toPerm (straightPairing m) (straightPairing_straightPairing m))
    (arc_arc := straightPairing_straightPairing m)
    (arc_ne := straightPairing_ne m)
    (isPlanar := isPlanarPairing_of_faceFunction (straightPairing_straightPairing m)
      (straightPairing_ne m) fun g hg _ hrim => by
        let b : Fin (m + m) → ZMod 2 := fun o => g (inr o)
        have hb : (fun j => b (innerEnd j)) = fun j => b (outerEnd j) := funext fun j =>
          (hg (inr (innerEnd j))).symm.trans (congrArg g (straightPairing_innerEnd m j))
        have key : ∀ c : Fin m, prefixSum b (innerEnd c + 1 : ℕ) = prefixSum b c := fun c => by
          rw [show (innerEnd c : ℕ) + 1 = m + m - c by have := val_innerEnd c; omega,
            prefixSum_innerEnd hrim _ c.isLt.le, hb, prefixSum_outerEnd b _ c.isLt.le]
        refine ⟨Sum.elim (fun y => y.1.elim0) fun o => prefixSum b (o + 1), ?_, ?_⟩
        · rintro (⟨i, j⟩ | o)
          · exact i.elim0
          · exact prefixSum_finRotate_symm hrim o
        · rintro (⟨i, j⟩ | o)
          · exact i.elim0
          obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end o
          · show Sum.elim _ _ (straightPairing m (inr (outerEnd c))) = _
            rw [straightPairing_outerEnd]
            show prefixSum b (innerEnd c + 1 : ℕ) = prefixSum b (outerEnd c + 1 : ℕ) + b
                (outerEnd c)
            rw [key, prefixSum_succ, add_assoc, CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
            rfl
          · show Sum.elim _ _ (straightPairing m (inr (innerEnd c))) = _
            rw [straightPairing_innerEnd]
            show prefixSum b (outerEnd c + 1 : ℕ) = prefixSum b (innerEnd c + 1 : ℕ) + b
                (innerEnd c)
            rw [key, prefixSum_succ, show b (innerEnd c) = b (outerEnd c) from congrFun hb c]
            rfl)

/-- The numbers of holes when the straight strip is attached. -/
abbrev straightCount : Fin 2 → ℕ := ![1, 0]

/-- The holes when the straight strip is attached. -/
abbrev straightHoles : ∀ i, Fin (straightCount i) → ℕ
  | 0 => fun _ => m
  | 1 => noHoles

/-- The disc left as it is, and a straight strip. -/
def straightInner : ∀ i, ArcCode (straightHoles m i) (attachHoles m i)
  | 0 => radial m
  | 1 => straight m

/-- The one hole left is the disc. -/
theorem compHoles_straight : ∀ p, compHoles (straightHoles m) p = m := by
  intro p
  fin_cases p
  rfl

/-- From the disc the path goes through the strip to the same point of the rim. -/
theorem glueSetoid_straight (t : Fin m) :
    (attach m).glueSetoid (fun i => (straightInner m i).arc)
        (inl ⟨(0 : Fin 2), inl ⟨(0 : Fin 1), t⟩⟩) (inr (inr t)) ∧
      (attach m).glueSetoid (fun i => (straightInner m i).arc)
        (inl ⟨(1 : Fin 2), inr (outerEnd t)⟩) (inr (inr t)) ∧
      (attach m).glueSetoid (fun i => (straightInner m i).arc)
        (inl ⟨(1 : Fin 2), inr (innerEnd t)⟩) (inr (inr t)) := by
  have hout : (attach m).glueSetoid (fun i => (straightInner m i).arc)
      (inl ⟨(1 : Fin 2), inr (outerEnd t)⟩) (inr (inr t)) :=
    .trans _ _ _ (.rel _ _ (.inr rfl))
      (glueSetoid_outer (attach m) (straightInner m) (attachPairing_outerEnd m t))
  have hin : (attach m).glueSetoid (fun i => (straightInner m i).arc)
      (inl ⟨(1 : Fin 2), inr (innerEnd t)⟩) (inr (inr t)) :=
    .trans _ _ _ (glueSetoid_inner (attach m) (straightInner m) (i := (1 : Fin 2))
      (straightPairing_innerEnd m t)) hout
  have hfirst : (attach m).glueSetoid (fun i => (straightInner m i).arc)
      (inl ⟨(0 : Fin 2), inl ⟨(0 : Fin 1), t⟩⟩) (inr (inl ⟨(0 : Fin 2), t⟩)) :=
    .trans _ _ _ (glueSetoid_inner (attach m) (straightInner m) (i := (0 : Fin 2))
      (y := inr t) rfl) (.rel _ _ (.inr rfl))
  refine ⟨.trans _ _ _ hfirst (.trans _ _ _ ?_ hin), hout, hin⟩
  exact .trans _ _ _ (glueSetoid_outer (attach m) (straightInner m)
    (x := inl ⟨(0 : Fin 2), t⟩) (y := inl ⟨(1 : Fin 2), innerEnd t⟩) rfl)
    (.symm _ _ (.rel _ _ (.inr rfl)))

/-- Attaching the straight strip does nothing. -/
theorem attach_comp_straight :
    ((attach m).comp (straightInner m)).numFreeCircles = (radial m).numFreeCircles ∧
      ∀ x, Sum.map (fun y : Σ p, Fin (compHoles (straightHoles m) p) =>
          (⟨y.1, Fin.cast (compHoles_straight m y.1) y.2⟩ : Σ _ : Fin 1, Fin m)) id
          (((attach m).comp (straightInner m)).arc x) =
        (radial m).arc
            (Sum.map (fun y => ⟨y.1, Fin.cast (compHoles_straight m y.1) y.2⟩) id x) := by
  have he := fun i => (straightInner m i).arc_arc
  have hloops : (attach m).loops (fun i => (straightInner m i).arc) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
    simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
    obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
    suffices ∃ t, (attach m).glueSetoid (fun i => (straightInner m i).arc) x (inr (inr t)) from
      this.elim fun t ht => hfree (inr t) (((attach m).mem_glueClass_iff he).2 ht)
    have hin : ∀ i j, ∃ t, (attach m).glueSetoid (fun i => (straightInner m i).arc)
        (inl ⟨i, inr j⟩) (inr (inr t)) := fun i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact fun t => ⟨t, .trans _ _ _ (.symm _ _ (glueSetoid_inner (attach m) (straightInner m)
          (i := (0 : Fin 2)) (x := inl ⟨(0 : Fin 1), t⟩) rfl)) (glueSetoid_straight m t).1⟩
      · intro j
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := m) j
        exacts [⟨c, (glueSetoid_straight m c).2.1⟩, ⟨c, (glueSetoid_straight m c).2.2⟩]
    rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain ⟨q, t⟩ := a
        obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨t, (glueSetoid_straight m t).1⟩
      · exact (show Fin 0 from a.1).elim0
    · exact hin i j
    · obtain ⟨t, ht⟩ := hin i j
      exact ⟨t, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) ht⟩
    · exact ⟨o, .refl _⟩
  refine ⟨?_, fun x => ?_⟩
  · show (attach m).numFreeCircles + ∑ i, (straightInner m i).numFreeCircles +
      ((attach m).loops fun i => (straightInner m i).arc).card = _
    rw [hloops, Fin.sum_univ_two]
    rfl
  have harc : ∀ t, ((attach m).comp (straightInner m)).arc
      (compPointEquiv (straightHoles m) m (inl ⟨(0 : Fin 2), (0 : Fin 1), t⟩)) =
        compPointEquiv (straightHoles m) m (inr t) := fun t =>
    ((attach m).compArc_apply (straightInner m) _).trans (congrArg _
      (((attach m).pathPartner_eq_iff _ _).2 ⟨inl_ne_inr,
        ((attach m).mem_glueClass_iff he).2 (glueSetoid_straight m t).1⟩))
  obtain ⟨y, rfl⟩ := (compPointEquiv (straightHoles m) m).surjective x
  rcases y with ⟨i, q, t⟩ | o
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [harc]
      rfl
    · exact (show Fin 0 from q).elim0
  · rw [← harc o, ArcCode.arc_arc, harc]
    rfl

end Canon.ArcCode

namespace Canon.BarNatan

open CategoryTheory UndottedCob ArcCode

variable {R : Type*} [CommRing R] {m : ℕ}

variable (R m) in
/-- No complexes, for the holes of the straight strip. -/
def noComplexes : ∀ p, CochainComplex (Mat_ (UndottedCob R (noHoles p))) ℤ :=
  fun p => p.elim0

instance finite_noComplexes : ∀ p, Finite (Σ s, ((noComplexes R p).X s).ι) :=
  fun p => p.elim0

variable (R m) in
/-- The complex of the straight strip. -/
abbrev straightComplex : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ :=
  ((straight m).cobFunctor R).tensorComplex (noComplexes R)

variable (T : CochainComplex (Mat_ (UndottedCob R m)) ℤ) [Finite (Σ s, (T.X s).ι)]

/-- The disc and the straight strip. -/
def straightComplexes : ∀ i j, CochainComplex (Mat_ (UndottedCob R (straightHoles m i j))) ℤ
  | 0 => fun _ => T
  | 1 => noComplexes R

instance finite_straightComplexes : ∀ i j, Finite (Σ s, ((straightComplexes T i j).X s).ι)
  | 0 => fun _ => ‹_›
  | 1 => finite_noComplexes

variable {T} in
/-- A map of discs as maps of the disc and the straight strip. -/
def straightMaps {T' : CochainComplex (Mat_ (UndottedCob R m)) ℤ} (f : T ⟶ T') :
    ∀ i j, straightComplexes T i j ⟶ straightComplexes T' i j
  | 0 => fun _ => f
  | 1 => fun _ => 𝟙 _

/-- The inner complexes when the straight strip is attached. -/
def straightInnerIso : ∀ i,
    Functor.innerComplexes (fun i => (straightInner m i).cobFunctor R) (straightComplexes T) i ≅
      attachFamily T (straightComplex R m) i
  | 0 => radialSelfIso T
  | 1 => Iso.refl _

omit [Finite (Σ s, (T.X s).ι)] in
/-- The only complex left is the disc. -/
theorem flattenComplexes_straight :
    ∀ p, HEq (Functor.flattenComplexes (straightComplexes T) p) T := by
  intro p
  fin_cases p
  exact HEq.rfl

/-- Attaching along the composite code of the straight strip is the radial diagram. -/
def straightCodeIso :
    (((attach m).comp (straightInner m)).cobFunctor R).tensorComplex
        (Functor.flattenComplexes (straightComplexes T)) ≅
      ((radial m).cobFunctor R).tensorComplex (fun _ => T) :=
  codeEqIso (k := compHoles (straightHoles m)) (k' := fun _ : Fin (∑ i, straightCount i) => m)
    (K' := fun _ => T) (D' := radial m) (compHoles_straight m) (attach_comp_straight m).1
    (attach_comp_straight m).2 (flattenComplexes_straight T)

/-- Attaching the straight strip does nothing. -/
def straightIso : attachComplex T (straightComplex R m) ≅ T :=
  (((attach m).cobFunctor R).tensorMapIso (straightInnerIso T)).symm ≪≫
    (Functor.tensorComplexSubstitution (straightComplexes T)
      ((attach m).compFunctorIso (straightInner m) R)).symm ≪≫
    straightCodeIso T ≪≫ radialSelfIso T

/-- Detaching the straight strip has degree zero. -/
theorem isHomogeneousMap_straightIso :
    IsHomogeneousMap 0 (straightIso T).hom ∧ IsHomogeneousMap 0 (straightIso T).inv := by
  let F := (attach m).cobFunctor R
  let a := F.tensorMapIso (straightInnerIso T)
  have hb := isHomogeneousMap_substitution (K := straightComplexes T)
    ((attach m).compFunctorIso (straightInner m) R) (compFunctorIso_mem_homDegree _ _)
  have ha : IsHomogeneousMap 0 a.hom ∧ IsHomogeneousMap 0 a.inv := by
    have h₁ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (straightInnerIso T i).hom) fun
        | 0 => (isHomogeneousMap_radialSelfIso T).1
        | 1 => isHomogeneousMap_id _
    have h₂ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (straightInnerIso T i).inv) fun
        | 0 => (isHomogeneousMap_radialSelfIso T).2
        | 1 => isHomogeneousMap_id _
    exact ⟨by simpa [a, F] using h₁, by simpa [a, F] using h₂⟩
  have hc : IsHomogeneousMap 0 (straightCodeIso T).hom ∧
      IsHomogeneousMap 0 (straightCodeIso T).inv := by
    unfold straightCodeIso
    exact isHomogeneousMap_codeEqIso _ _ _ _
  have hr := isHomogeneousMap_radialSelfIso T
  exact ⟨by simpa [straightIso, a, F] using ha.2.comp (hb.2.comp (hc.1.comp hr.1)),
    by simpa [straightIso, a, F] using ((hr.2.comp hc.2).comp hb.1).comp ha.1⟩

variable {T}

/-- Detaching the straight strip is natural. -/
theorem straightIso_natural {T' : CochainComplex (Mat_ (UndottedCob R m)) ℤ}
    [Finite (Σ s, (T'.X s).ι)] (f : T ⟶ T') :
    attachMap f (𝟙 _) ≫ (straightIso T').hom = (straightIso T).hom ≫ f := by
  let F := (attach m).cobFunctor R
  have na : F.tensorMap
      (fun i => ((straightInner m i).cobFunctor R).tensorMap (straightMaps f i)) ≫
        (F.tensorMapIso (straightInnerIso T')).hom =
      (F.tensorMapIso (straightInnerIso T)).hom ≫ attachMap f (𝟙 _) := by
    simp only [Functor.tensorMapIso_hom, F]
    rw [← Functor.tensorMap_comp, ← Functor.tensorMap_comp]
    refine congrArg _ (funext fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact radialSelfIso_natural T f
    · refine (Category.comp_id _).trans ((Functor.tensorMap_id _).trans (Category.id_comp _).symm)
  have nb := Functor.tensorMap_comp_substitution ((attach m).compFunctorIso (straightInner m) R)
    (straightMaps f)
  have nc : (((attach m).comp (straightInner m)).cobFunctor R).tensorMap (fun p =>
      straightMaps f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≫
        (straightCodeIso T').hom =
      (straightCodeIso T).hom ≫ ((radial m).cobFunctor R).tensorMap (fun _ => f) :=
    codeEqIso_natural (k := compHoles (straightHoles m))
      (k' := fun _ : Fin (∑ i, straightCount i) => m) (compHoles_straight m)
      (attach_comp_straight m).1 _ (flattenComplexes_straight T) (flattenComplexes_straight T') _
      (fun _ => f) (fun p => by fin_cases p; exact HEq.rfl)
  have flip : ∀ {P P' Q Q' : CochainComplex (Mat_ (UndottedCob R m)) ℤ} (i : P ≅ Q) (i' : P' ≅ Q')
      {x : P ⟶ P'} {y : Q ⟶ Q'}, x ≫ i'.hom = i.hom ≫ y → y ≫ i'.inv = i.inv ≫ x :=
    fun i i' x y hxy => by rw [Iso.comp_inv_eq, Category.assoc, hxy, Iso.inv_hom_id_assoc]
  simp only [straightIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (flip _ _ na), reassoc_of% (flip _ _ nb), reassoc_of% nc, radialSelfIso_natural]

end Canon.BarNatan

end
