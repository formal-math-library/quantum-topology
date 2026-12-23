import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Transport

/-!
# Attaching the complex of a strip to a complex

Tensoring a complex with `m` ends and one with `m + m` ends along `attach` respects composition,
homotopy and degrees, and attaching two strips in turn is attaching their stack, naturally and in
degree zero.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob ArcCode

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A complex with `m` ends and one with `m + m`, as the fillings of the holes of `attach`. -/
def attachFamily (T : CochainComplex (Mat_ (UndottedCob R m)) ℤ)
    (A : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ) :
    ∀ i, CochainComplex (Mat_ (UndottedCob R (attachHoles m i))) ℤ
  | 0 => T
  | 1 => A

/-- Two complexes with `m + m` ends, as the fillings of the holes of `stack`. -/
def stackFamily (A B : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ) :
    ∀ i, CochainComplex (Mat_ (UndottedCob R (stackHoles m i))) ℤ
  | 0 => A
  | 1 => B

variable (T : CochainComplex (Mat_ (UndottedCob R m)) ℤ)
  (A B : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ)
  [Finite (Σ s, (T.X s).ι)] [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (B.X s).ι)]

instance finite_attachFamily : ∀ i, Finite (Σ s, ((attachFamily T A i).X s).ι)
  | 0 => ‹_›
  | 1 => ‹_›

instance finite_stackFamily : ∀ i, Finite (Σ s, ((stackFamily A B i).X s).ι)
  | 0 => ‹_›
  | 1 => ‹_›

/-- The complex with the strip complex `A` attached to `T`. -/
abbrev attachComplex : CochainComplex (Mat_ (UndottedCob R m)) ℤ :=
  ((attach m).cobFunctor R).tensorComplex (attachFamily T A)

/-- The complex of the strip `B` stacked outside the strip `A`. -/
abbrev stackComplex : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ :=
  ((stack m).cobFunctor R).tensorComplex (stackFamily A B)

variable {T A B}

/-- A pair of maps as maps of the families filling `attach`. -/
def attachMaps {T' : CochainComplex (Mat_ (UndottedCob R m)) ℤ}
    {A' : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ} (f : T ⟶ T') (g : A ⟶ A') :
    ∀ i, attachFamily T A i ⟶ attachFamily T' A' i
  | 0 => f
  | 1 => g

/-- A pair of maps as maps of the families filling `stack`. -/
def stackMaps {A' B' : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ} (f : A ⟶ A')
    (g : B ⟶ B') : ∀ i, stackFamily A B i ⟶ stackFamily A' B' i
  | 0 => f
  | 1 => g

variable {T' T'' : CochainComplex (Mat_ (UndottedCob R m)) ℤ}
  {A' A'' B' : CochainComplex (Mat_ (UndottedCob R (m + m))) ℤ}
  [Finite (Σ s, (T'.X s).ι)] [Finite (Σ s, (T''.X s).ι)] [Finite (Σ s, (A'.X s).ι)]
  [Finite (Σ s, (A''.X s).ι)] [Finite (Σ s, (B'.X s).ι)]

/-- The map between attached complexes that two maps give. -/
abbrev attachMap (f : T ⟶ T') (g : A ⟶ A') : attachComplex T A ⟶ attachComplex T' A' :=
  ((attach m).cobFunctor R).tensorMap (attachMaps f g)

/-- The map between stacked complexes that two maps give. -/
abbrev stackMap (f : A ⟶ A') (g : B ⟶ B') : stackComplex A B ⟶ stackComplex A' B' :=
  ((stack m).cobFunctor R).tensorMap (stackMaps f g)

/-- Attaching respects composition. -/
theorem attachMap_comp (f : T ⟶ T') (f' : T' ⟶ T'') (g : A ⟶ A') (g' : A' ⟶ A'') :
    attachMap (f ≫ f') (g ≫ g') = attachMap f g ≫ attachMap f' g' :=
  (congrArg ((attach m).cobFunctor R).tensorMap (funext fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl)).trans (Functor.tensorMap_comp _ (attachMaps f g) (attachMaps f' g'))

/-- Attaching respects identities. -/
theorem attachMap_id : attachMap (𝟙 T) (𝟙 A) = 𝟙 (attachComplex T A) :=
  (congrArg ((attach m).cobFunctor R).tensorMap (funext fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl)).trans (Functor.tensorMap_id _)

/-- Stacking respects identities. -/
theorem stackMap_id : stackMap (𝟙 A) (𝟙 B) = 𝟙 (stackComplex A B) :=
  (congrArg ((stack m).cobFunctor R).tensorMap (funext fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals rfl)).trans (Functor.tensorMap_id _)

/-- Attaching respects homotopy. -/
theorem nonempty_homotopy_attachMap {f f' : T ⟶ T'} {g g' : A ⟶ A'} (hf : Homotopy f f')
    (hg : Homotopy g g') : Nonempty (Homotopy (attachMap f g) (attachMap f' g')) :=
  Functor.nonempty_homotopy_tensorMap _ _ _ fun
    | 0 => hf
    | 1 => hg

/-- Attaching adds degrees. -/
theorem IsHomogeneousMap.attachMap {f : T ⟶ T'} {g : A ⟶ A'} {c e : ℤ}
    (hf : IsHomogeneousMap c f) (hg : IsHomogeneousMap e g) :
    IsHomogeneousMap (c + e) (Canon.BarNatan.attachMap f g) := by
  have h := IsHomogeneousMap.tensorMap (attach m) ![c, e] (f := attachMaps f g) fun
    | 0 => hf
    | 1 => hg
  rwa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h

variable (T A B)

/-- The disc and the two strips, for attaching in turn. -/
def twiceComplexes : ∀ i j, CochainComplex (Mat_ (UndottedCob R (twiceHoles m i j))) ℤ
  | 0 => attachFamily T A
  | 1 => fun _ => B

/-- The disc and the two strips, for attaching their stack. -/
def stackedComplexes : ∀ i j, CochainComplex (Mat_ (UndottedCob R (stackedHoles m i j))) ℤ
  | 0 => fun _ => T
  | 1 => stackFamily A B

instance finite_twiceComplexes : ∀ i j, Finite (Σ s, ((twiceComplexes T A B i j).X s).ι)
  | 0 => finite_attachFamily T A
  | 1 => fun _ => ‹_›

instance finite_stackedComplexes : ∀ i j, Finite (Σ s, ((stackedComplexes T A B i j).X s).ι)
  | 0 => fun _ => ‹_›
  | 1 => finite_stackFamily A B

variable {T A B}

/-- Maps of the disc and the two strips, for attaching in turn. -/
def twiceMaps (f : T ⟶ T') (g : A ⟶ A') (h : B ⟶ B') :
    ∀ i j, twiceComplexes T A B i j ⟶ twiceComplexes T' A' B' i j
  | 0 => attachMaps f g
  | 1 => fun _ => h

/-- Maps of the disc and the two strips, for attaching their stack. -/
def stackedMaps (f : T ⟶ T') (g : A ⟶ A') (h : B ⟶ B') :
    ∀ i j, stackedComplexes T A B i j ⟶ stackedComplexes T' A' B' i j
  | 0 => fun _ => f
  | 1 => stackMaps g h

variable (T A B)

/-- The inner complexes when two strips are attached in turn. -/
def twiceInnerIso : ∀ i,
    Functor.innerComplexes (fun i => (twiceInner m i).cobFunctor R) (twiceComplexes T A B) i ≅
      attachFamily (attachComplex T A) B i
  | 0 => Iso.refl _
  | 1 => radialSelfIso B

/-- The inner complexes when the stack of two strips is attached. -/
def stackedInnerIso : ∀ i,
    Functor.innerComplexes (fun i => (stackedInner m i).cobFunctor R) (stackedComplexes T A B) i ≅
      attachFamily T (stackComplex A B) i
  | 0 => radialSelfIso T
  | 1 => Iso.refl _

omit [Finite (Σ s, (T.X s).ι)] [Finite (Σ s, (A.X s).ι)] [Finite (Σ s, (B.X s).ι)] in
/-- The disc and the strips are the same complexes in either numbering. -/
theorem flattenComplexes_heq : ∀ p, HEq (Functor.flattenComplexes (twiceComplexes T A B) p)
    (Functor.flattenComplexes (stackedComplexes T A B) p) := by
  intro p
  fin_cases p <;> exact HEq.rfl

/-- Attaching along the composite code of two strips in turn is attaching along that of their
stack. -/
def stackedCodeIso :
    (((attach m).comp (twiceInner m)).cobFunctor R).tensorComplex
        (Functor.flattenComplexes (twiceComplexes T A B)) ≅
      (((attach m).comp (stackedInner m)).cobFunctor R).tensorComplex
        (Functor.flattenComplexes (stackedComplexes T A B)) :=
  haveI : ∀ p : Fin (∑ i, twiceCount i),
      Finite (Σ s, ((Functor.flattenComplexes (stackedComplexes T A B) p).X s).ι) :=
    fun p => finite_stackedComplexes T A B _ _
  codeEqIso (k := compHoles (twiceHoles m)) (k' := (compHoles (stackedHoles m) :))
    (compHoles_stacked m) (attach_comp_eq m).1
    (fun x => by
      have h := (attach_comp_eq m).2 x
      unfold stackedCast at h
      exact h)
    (flattenComplexes_heq T A B)

/-- Attaching two strips in turn is attaching their stack. -/
def attachAssocIso : attachComplex (attachComplex T A) B ≅ attachComplex T (stackComplex A B) :=
  (((attach m).cobFunctor R).tensorMapIso (twiceInnerIso T A B)).symm ≪≫
    (Functor.tensorComplexSubstitution (twiceComplexes T A B)
      ((attach m).compFunctorIso (twiceInner m) R)).symm ≪≫
    stackedCodeIso T A B ≪≫
    Functor.tensorComplexSubstitution (stackedComplexes T A B)
      ((attach m).compFunctorIso (stackedInner m) R) ≪≫
    ((attach m).cobFunctor R).tensorMapIso (stackedInnerIso T A B)

/-- The associativity of attaching has degree zero. -/
theorem isHomogeneousMap_attachAssocIso :
    IsHomogeneousMap 0 (attachAssocIso T A B).hom ∧
      IsHomogeneousMap 0 (attachAssocIso T A B).inv := by
  let F := (attach m).cobFunctor R
  let a := F.tensorMapIso (twiceInnerIso T A B)
  let a' := F.tensorMapIso (stackedInnerIso T A B)
  have hb := isHomogeneousMap_substitution (K := twiceComplexes T A B)
    ((attach m).compFunctorIso (twiceInner m) R) (compFunctorIso_mem_homDegree _ _)
  have hb' := isHomogeneousMap_substitution (K := stackedComplexes T A B)
    ((attach m).compFunctorIso (stackedInner m) R) (compFunctorIso_mem_homDegree _ _)
  have hc : IsHomogeneousMap 0 (stackedCodeIso T A B).hom ∧
      IsHomogeneousMap 0 (stackedCodeIso T A B).inv := by
    unfold stackedCodeIso
    exact isHomogeneousMap_codeEqIso _ _ _ _
  have ha : IsHomogeneousMap 0 a.hom ∧ IsHomogeneousMap 0 a.inv := by
    have h₁ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (twiceInnerIso T A B i).hom) fun
        | 0 => isHomogeneousMap_id _
        | 1 => (isHomogeneousMap_radialSelfIso B).1
    have h₂ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (twiceInnerIso T A B i).inv) fun
        | 0 => isHomogeneousMap_id _
        | 1 => (isHomogeneousMap_radialSelfIso B).2
    exact ⟨by simpa [a, F] using h₁, by simpa [a, F] using h₂⟩
  have ha' : IsHomogeneousMap 0 a'.hom ∧ IsHomogeneousMap 0 a'.inv := by
    have h₁ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (stackedInnerIso T A B i).hom) fun
        | 0 => (isHomogeneousMap_radialSelfIso T).1
        | 1 => isHomogeneousMap_id _
    have h₂ := IsHomogeneousMap.tensorMap (attach m) (fun _ => (0 : ℤ))
      (f := fun i => (stackedInnerIso T A B i).inv) fun
        | 0 => (isHomogeneousMap_radialSelfIso T).2
        | 1 => isHomogeneousMap_id _
    exact ⟨by simpa [a', F] using h₁, by simpa [a', F] using h₂⟩
  exact ⟨by simpa [attachAssocIso, a, a', F] using ha.2.comp (hb.2.comp (hc.1.comp (hb'.1.comp ha'.1))),
    by simpa [attachAssocIso, a, a', F] using (((ha'.2.comp hb'.2).comp hc.2).comp hb.1).comp ha.1⟩

variable {T A B}

/-- The associativity of attaching is natural. -/
theorem attachAssocIso_natural (f : T ⟶ T') (g : A ⟶ A') (h : B ⟶ B') :
    attachMap (attachMap f g) h ≫ (attachAssocIso T' A' B').hom =
      (attachAssocIso T A B).hom ≫ attachMap f (stackMap g h) := by
  let F := (attach m).cobFunctor R
  have na : F.tensorMap (fun i => ((twiceInner m i).cobFunctor R).tensorMap (twiceMaps f g h i)) ≫
      (F.tensorMapIso (twiceInnerIso T' A' B')).hom =
        (F.tensorMapIso (twiceInnerIso T A B)).hom ≫ attachMap (attachMap f g) h := by
    simp only [Functor.tensorMapIso_hom, F]
    rw [← Functor.tensorMap_comp, ← Functor.tensorMap_comp]
    refine congrArg _ (funext fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact radialSelfIso_natural B h
  have na' : F.tensorMap
      (fun i => ((stackedInner m i).cobFunctor R).tensorMap (stackedMaps f g h i)) ≫
        (F.tensorMapIso (stackedInnerIso T' A' B')).hom =
      (F.tensorMapIso (stackedInnerIso T A B)).hom ≫ attachMap f (stackMap g h) := by
    simp only [Functor.tensorMapIso_hom, F]
    rw [← Functor.tensorMap_comp, ← Functor.tensorMap_comp]
    refine congrArg _ (funext fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact radialSelfIso_natural T f
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have nb := Functor.tensorMap_comp_substitution ((attach m).compFunctorIso (twiceInner m) R)
    (twiceMaps f g h)
  have nb' := Functor.tensorMap_comp_substitution ((attach m).compFunctorIso (stackedInner m) R)
    (stackedMaps f g h)
  have nc : (((attach m).comp (twiceInner m)).cobFunctor R).tensorMap (fun p =>
      twiceMaps f g h (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≫
        (stackedCodeIso T' A' B').hom =
      (stackedCodeIso T A B).hom ≫ (((attach m).comp (stackedInner m)).cobFunctor R).tensorMap
        (fun p => stackedMaps f g h (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) := by
    have : ∀ p : Fin (∑ i, twiceCount i),
        Finite (Σ s, ((Functor.flattenComplexes (stackedComplexes T A B) p).X s).ι) :=
      fun p => finite_stackedComplexes T A B _ _
    have : ∀ p : Fin (∑ i, twiceCount i),
        Finite (Σ s, ((Functor.flattenComplexes (stackedComplexes T' A' B') p).X s).ι) :=
      fun p => finite_stackedComplexes T' A' B' _ _
    exact codeEqIso_natural (k := compHoles (twiceHoles m)) (k' := (compHoles (stackedHoles m) :))
      (compHoles_stacked m) (attach_comp_eq m).1 _ (flattenComplexes_heq T A B)
      (flattenComplexes_heq T' A' B') _ _ (fun p => by fin_cases p <;> exact HEq.rfl)
  have flip : ∀ {P P' Q Q' : CochainComplex (Mat_ (UndottedCob R m)) ℤ} (i : P ≅ Q) (i' : P' ≅ Q')
      {x : P ⟶ P'} {y : Q ⟶ Q'}, x ≫ i'.hom = i.hom ≫ y → y ≫ i'.inv = i.inv ≫ x :=
    fun i i' x y hxy => by rw [Iso.comp_inv_eq, Category.assoc, hxy, Iso.inv_hom_id_assoc]
  simp only [attachAssocIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (flip _ _ na), reassoc_of% (flip _ _ nb), reassoc_of% nc, reassoc_of% nb', na']

end Canon.BarNatan

end
