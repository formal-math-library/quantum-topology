import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Operation
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SingleEntries
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# The map of chain maps of the pieces of a cut

Chain maps between the brackets of the pieces of two cuts along one arc diagram give, through the
isomorphisms of the cuts, a chain map between the brackets of the diagrams. It respects
composition, homotopies, signs and degrees, so up to homotopy and sign it depends on those maps up
to homotopy and sign only.

## Main definitions

* `Canon.BarNatan.Cut.map`: the map of the diagrams.

## Main results

* `Canon.BarNatan.Cut.map_comp`, `Canon.BarNatan.Cut.map_id`;
* `Canon.BarNatan.Cut.exists_map_entry`: its matrix;
* `Canon.BarNatan.Cut.toKobUpToSign_map_congr`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory HomologicalComplex

/-- Chain maps homotopic up to sign are equal up to homotopy and sign. -/
theorem toKobUpToSign_map_eq {R : Type*} [CommRing R]
    {K L : CochainComplex (Mat_ (UndottedCob R 0)) ℤ} {f g : K ⟶ L}
    (h : Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))) :
    (toKobUpToSign R).map f = (toKobUpToSign R).map g := by
  refine (Quotient.functor_map_eq_iff (signRel _) _ _).2 ?_
  exact h.imp (fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h) fun ⟨h⟩ =>
    (HomotopyCategory.eq_of_homotopy _ _ h).trans (Functor.map_neg _)

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' T'' : ∀ i, VirtualTangleDiagram (k i)} {D D' D'' : VirtualTangleDiagram l}
  {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  {hT'' : ∀ i, (T'' i).IsPlanar}

namespace Cut

variable (c : Cut A T D) (c' : Cut A T' D') (c'' : Cut A T'' D'') (hD : D.IsPlanar)
  (hD' : D'.IsPlanar) (hD'' : D''.IsPlanar)

/-- The map of two cut diagrams given by maps of the brackets of their pieces. -/
def map (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)) :
    D.bracket R hD ⟶ D'.bracket R hD' :=
  (c.iso hT hD R).inv ≫ (A.cobFunctor R).tensorMap f ≫ (c'.iso hT' hD' R).hom

/-- The identities of the pieces give the identity. -/
theorem map_id : c.map c hD hD (fun i => 𝟙 ((T i).bracket R (hT i))) = 𝟙 _ := by
  simp only [map, Functor.tensorMap_id, Category.id_comp, Iso.inv_hom_id]

/-- Composition is taken piece by piece. -/
theorem map_comp (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i))
    (g : ∀ i, (T' i).bracket R (hT' i) ⟶ (T'' i).bracket R (hT'' i)) :
    c.map c' hD hD' f ≫ c'.map c'' hD' hD'' g = c.map c'' hD hD'' fun i => f i ≫ g i := by
  simp only [map, Functor.tensorMap_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Homotopic maps of the pieces give homotopic maps. -/
theorem nonempty_homotopy_map {f g : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)}
    (h : ∀ i, Nonempty (Homotopy (f i) (g i))) :
    Nonempty (Homotopy (c.map c' hD hD' f) (c.map c' hD hD' g)) :=
  ⟨((Functor.nonempty_homotopy_tensorMap _ f g fun i => (h i).some).some.compRight _).compLeft _⟩

/-- A change of sign in one piece changes the sign. -/
theorem map_update_neg (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)) (i : Fin d)
    (g : (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)) :
    c.map c' hD hD' (Function.update f i (-g)) = -c.map c' hD hD' (Function.update f i g) := by
  have h := (AddMonoidHom.mk' (fun g => c.map c' hD hD' (Function.update f i g)) fun g g' => by
    simp only [map, tensorMap_update_add, Preadditive.add_comp, Preadditive.comp_add]).map_neg g
  exact h

variable (hT) in
/-- The isomorphism of a cut has degree zero. -/
theorem isHomogeneousMap_iso :
    IsHomogeneousMap 0 (c.iso hT hD R).hom ∧ IsHomogeneousMap 0 (c.iso hT hD R).inv := by
  have hentry : ∀ r (x : TensorLayer R T hT r),
      (c.iso hT hD R).hom.f r x (c.layerEquiv hT r x) ∈ UndottedCob.homDegree R 0 _ _ :=
    fun r x => by
      obtain ⟨m, hm⟩ := c.iso_entry (R := R) hT hD r x
      rw [hm]
      exact Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ _).1
  refine ⟨fun r x B => ?_, fun r => ?_⟩
  · by_cases hB : B = c.layerEquiv hT r x
    · subst hB
      exact hentry r x
    · rw [c.iso_entry_eq_zero hT hD hB]
      exact Submodule.zero_mem _
  · choose m hm using fun x : TensorLayer R T hT r => c.iso_entry (R := R) hT hD r x
    exact inv_mem_homDegree (HomologicalComplex.Hom.isoApp (c.iso hT hD R) r)
      (c.layerEquiv hT r) (fun x => UndottedCob.signedIso (m x) (UndottedCob.relabelIso
        (c.circleEquiv hT hD fun i => summandState (x.1 i))
        (c.matching_eq hT hD fun i => summandState (x.1 i))))
      (fun x => Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ _).2) hm
      fun x B hB => c.iso_entry_eq_zero hT hD hB

/-- The degrees of the pieces add up. -/
theorem isHomogeneousMap_map (e : Fin d → ℤ)
    {f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)}
    (hf : ∀ i, IsHomogeneousMap (e i) (f i)) :
    IsHomogeneousMap (∑ i, e i) (c.map c' hD hD' f) := by
  have h := (c.isHomogeneousMap_iso hT hD).2.comp
    ((IsHomogeneousMap.tensorMap A e hf).comp (c'.isHomogeneousMap_iso (R := R) hT' hD').1)
  rw [add_zero, zero_add] at h
  exact h

variable (hT) in
/-- The entries of the inverse are the inverse renamings with signs. -/
theorem exists_iso_inv_entry (r : ℤ) (x : TensorLayer R T hT r) :
    (∃ m : ℕ, (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) x = ((-1) ^ m : R) •
      (UndottedCob.relabelIso (c.circleEquiv hT hD fun i => summandState (x.1 i))
        (c.matching_eq hT hD fun i => summandState (x.1 i))).inv) ∧
      ∀ y, y ≠ x → (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) y = 0 := by
  obtain ⟨m, hm⟩ := c.iso_entry (R := R) hT hD r x
  let Φ := UndottedCob.signedIso (R := R) m (UndottedCob.relabelIso
    (c.circleEquiv hT hD fun i => summandState (x.1 i))
    (c.matching_eq hT hD fun i => summandState (x.1 i)))
  have key : ∀ y, Φ.hom ≫ (c.iso hT hD R).inv.f r (c.layerEquiv hT r x) y =
      (𝟙 (((A.cobFunctor R).tensorComplex fun i => (T i).bracket R (hT i)).X r) : _ ⟶ _) x y := by
    intro y
    have h := congrFun (congrFun (HomologicalComplex.congr_hom (c.iso hT hD R).hom_inv_id r) x) y
    rw [HomologicalComplex.id_f] at h
    exact (congrArg (· ≫ _) hm.symm).trans ((entry_comp ((c.iso hT hD R).hom.f r)
      ((c.iso hT hD R).inv.f r) x (c.layerEquiv hT r x) y fun z hz =>
        c.iso_entry_eq_zero hT hD hz).symm.trans h)
  refine ⟨⟨m, ?_⟩, fun y hy => ?_⟩
  · have h := (key x).trans (Mat_.id_apply_self _ _)
    exact ((Iso.eq_inv_comp Φ).2 h).trans (Category.comp_id _)
  · have h := (key y).trans (Mat_.id_apply_of_ne _ _ _ (Ne.symm hy))
    exact ((Iso.eq_inv_comp Φ).2 h).trans Limits.comp_zero

/-- An entry of the map of two cuts: the image under the arc diagram of the entries of the pieces,
renamed, with a sign. -/
theorem exists_map_entry (f : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)) (r : ℤ)
    (x : TensorLayer R T hT r) (y : TensorLayer R T' hT' r) :
    ∃ m : ℕ, (c.map c' hD hD' f).f r (c.layerEquiv hT r x) (c'.layerEquiv hT' r y) =
      ((-1) ^ m : R) • ((UndottedCob.relabelIso (c.circleEquiv hT hD fun i => summandState (x.1 i))
          (c.matching_eq hT hD fun i => summandState (x.1 i))).inv ≫
        Functor.mapEntry (A.cobFunctor R) (fun i => (T i).bracket R (hT i))
          (fun i => (T' i).bracket R (hT' i)) f x.1 y.1 ≫
        (UndottedCob.relabelIso (c'.circleEquiv hT' hD' fun i => summandState (y.1 i))
          (c'.matching_eq hT' hD' fun i => summandState (y.1 i))).hom) := by
  obtain ⟨⟨m, hm⟩, hm0⟩ := c.exists_iso_inv_entry (R := R) hT hD r x
  obtain ⟨m', hm'⟩ := c'.iso_entry (R := R) hT' hD' r y
  refine ⟨m + m', ?_⟩
  refine (entry_comp_comp ((c.iso hT hD R).inv.f r) (((A.cobFunctor R).tensorMap f).f r)
    ((c'.iso hT' hD' R).hom.f r) (c.layerEquiv hT r x) x y (c'.layerEquiv hT' r y) hm0 fun z hz =>
      c'.iso_entry_eq_zero hT' hD' fun e => hz ((c'.layerEquiv hT' r).injective e).symm).trans ?_
  refine (congrArg₂ (fun u w => u ≫ _ ≫ w) hm hm').trans ?_
  refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ • ·) ((congrArg (_ ≫ ·) (Linear.comp_smul _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))).trans ?_
  rw [smul_smul, ← pow_add]
  rfl

end Cut

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : VirtualTangleDiagram 0} {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- Up to homotopy and sign the map sees the maps of the pieces up to homotopy and sign only. -/
theorem toKobUpToSign_map_congr
    {f g : ∀ i, (T i).bracket R (hT i) ⟶ (T' i).bracket R (hT' i)}
    (h : ∀ i, Nonempty (Homotopy (f i) (g i)) ∨ Nonempty (Homotopy (f i) (-g i))) :
    (toKobUpToSign R).map (c.map c' hD hD' f) = (toKobUpToSign R).map (c.map c' hD hD' g) := by
  suffices ∀ s : Finset (Fin d), (toKobUpToSign R).map (c.map c' hD hD' f) =
      (toKobUpToSign R).map (c.map c' hD hD' fun j => if j ∈ s then g j else f j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [ih]
    let u := fun j => if j ∈ t then g j else f j
    rw [show (fun j => if j ∈ insert a t then g j else f j) = Function.update u a (g a) from
      funext fun j => by rcases eq_or_ne j a with rfl | hj <;> simp [u, *]]
    have hu : u = Function.update u a (f a) := funext fun j => by
      rcases eq_or_ne j a with rfl | hj <;> simp [u, *]
    show (toKobUpToSign R).map (c.map c' hD hD' u) = _
    rw [hu]
    simp only [Function.update_idem]
    refine toKobUpToSign_map_eq ((h a).imp (fun ⟨h⟩ => ?_) fun ⟨h⟩ => ?_)
    · refine c.nonempty_homotopy_map c' hD hD' fun j => ⟨?_⟩
      exact if hj : j = a then by subst hj; simpa using h else Homotopy.ofEq (by simp [hj])
    · rw [← c.map_update_neg c']
      refine c.nonempty_homotopy_map c' hD hD' fun j => ⟨?_⟩
      exact if hj : j = a then by subst hj; simpa using h else Homotopy.ofEq (by simp [hj])

end Cut

end Canon.BarNatan

end
