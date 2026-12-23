/-
Products of operators that insert morphisms at the vertices.
-/
import Canon.Lemmas.StringNet.GappedBoundary.InsertionTerm

/-!
# Products of resolved insertions

* `StringNet.SurfaceLattice.insertionTerm_mul`, `insertionTerm_mul_of_ne`: the product of two
  terms.
* `StringNet.SurfaceLattice.InsertionFamily`: insertions at all labellings, the object on an
  edge depending only on its label.
* `StringNet.SurfaceLattice.sum_resolved_mul_resolved`: a family after an insertion is one
  insertion, resolved by composite resolutions.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} (L : SurfaceLattice V W E)

/-- Insertions at all labellings, the object on an edge depending only on the label of the
edge. -/
structure InsertionFamily where
  /-- The object on a bulk edge with a given label. -/
  obj : E → SimpleClass C → C
  /-- The object on a boundary edge with a given label. -/
  bdryObj : W → SimpleClass M → M
  /-- The map of the spins at a bulk vertex. -/
  bulk (v : V) (y₀ y₁ y₂ : SimpleClass C) : bulkSpin k (L.split v) y₀.out y₁.out y₂.out →ₗ[k]
    bulkSpin k (L.split v) (obj (L.leg v 0) y₀) (obj (L.leg v 1) y₁) (obj (L.leg v 2) y₂)
  /-- The map of the spins at a boundary vertex. -/
  bdry (w : W) (y : SimpleClass C) (m n : SimpleClass M) :
    boundarySpin k (L.boundarySplit w) y.out m.out n.out →ₗ[k]
      boundarySpin k (L.boundarySplit w) (obj (L.boundaryLeg w) y)
        (bdryObj (L.next.symm w) m) (bdryObj w n)
  /-- The weight of an end where a bulk edge comes in. -/
  endIn (e : E) (x y : SimpleClass C) : (y.out ⟶ obj e x) →ₗ[k] k
  /-- The weight of an end where a bulk edge leaves. -/
  endOut (e : E) (x y : SimpleClass C) : (obj e x ⟶ y.out) →ₗ[k] k
  /-- The weight of an end where a boundary edge comes in. -/
  bdryEndIn (w : W) (x m : SimpleClass M) : (m.out ⟶ bdryObj w x) →ₗ[k] k
  /-- The weight of an end where a boundary edge leaves. -/
  bdryEndOut (w : W) (x m : SimpleClass M) : (bdryObj w x ⟶ m.out) →ₗ[k] k

variable {k C M L} (F : L.InsertionFamily k C M)

/-- The insertion of a family at a labelling. -/
abbrev InsertionFamily.at (l : Labels C M (W := W) (E := E)) : L.Insertion k C M l where
  obj e := F.obj e (l.1 e)
  bdryObj w := F.bdryObj w (l.2 w)
  bulk v := F.bulk v _ _ _
  bdry w := F.bdry w _ _ _
  endIn e := F.endIn e _
  endOut e := F.endOut e _
  bdryEndIn w := F.bdryEndIn w _
  bdryEndOut w := F.bdryEndOut w _

section Product

variable {act : V → Prop} {actB : W → Prop}
  {l l' l'' : Labels C M (W := W) (E := E)} {I : L.Insertion k C M l}
  {J : L.Insertion k C M l'} {K : L.Insertion k C M l}
  {ι : ∀ e, (l'.1 e).out ⟶ I.obj e} {π : ∀ e, I.obj e ⟶ (l'.1 e).out}
  {κ : ∀ w, (l'.2 w).out ⟶ I.bdryObj w} {ρ : ∀ w, I.bdryObj w ⟶ (l'.2 w).out}
  {ι' : ∀ e, (l''.1 e).out ⟶ J.obj e} {π' : ∀ e, J.obj e ⟶ (l''.1 e).out}
  {κ' : ∀ w, (l''.2 w).out ⟶ J.bdryObj w} {ρ' : ∀ w, J.bdryObj w ⟶ (l''.2 w).out}
  {ι₂ : ∀ e, (l''.1 e).out ⟶ K.obj e} {π₂ : ∀ e, K.obj e ⟶ (l''.1 e).out}
  {κ₂ : ∀ w, (l''.2 w).out ⟶ K.bdryObj w} {ρ₂ : ∀ w, K.bdryObj w ⟶ (l''.2 w).out}

/-- The product of two terms is a term when it is one at every vertex and every end. -/
theorem insertionTerm_mul
    (hV : ∀ v, act v →
      bulkSandwich k (L.split v) (ι' (L.leg v 0), π' (L.leg v 0)) (ι' (L.leg v 1), π' (L.leg v 1))
          (ι' (L.leg v 2), π' (L.leg v 2)) ∘ₗ J.bulk v ∘ₗ
        bulkSandwich k (L.split v) (ι (L.leg v 0), π (L.leg v 0)) (ι (L.leg v 1), π (L.leg v 1))
          (ι (L.leg v 2), π (L.leg v 2)) ∘ₗ I.bulk v =
      bulkSandwich k (L.split v) (ι₂ (L.leg v 0), π₂ (L.leg v 0))
        (ι₂ (L.leg v 1), π₂ (L.leg v 1)) (ι₂ (L.leg v 2), π₂ (L.leg v 2)) ∘ₗ K.bulk v)
    (hB : ∀ w, actB w →
      boundarySandwich k (L.boundarySplit w) (ι' (L.boundaryLeg w), π' (L.boundaryLeg w))
          (κ' (L.next.symm w), ρ' (L.next.symm w)) (κ' w, ρ' w) ∘ₗ J.bdry w ∘ₗ
        boundarySandwich k (L.boundarySplit w) (ι (L.boundaryLeg w), π (L.boundaryLeg w))
          (κ (L.next.symm w), ρ (L.next.symm w)) (κ w, ρ w) ∘ₗ I.bdry w =
      boundarySandwich k (L.boundarySplit w) (ι₂ (L.boundaryLeg w), π₂ (L.boundaryLeg w))
        (κ₂ (L.next.symm w), ρ₂ (L.next.symm w)) (κ₂ w, ρ₂ w) ∘ₗ K.bdry w)
    (hx : ∀ v, ¬ act v → ∀ i, J.endWeight l'' ι' π' (.inl (v, i)) *
      I.endWeight l' ι π (.inl (v, i)) = K.endWeight l'' ι₂ π₂ (.inl (v, i)))
    (hW : ∀ w, ¬ actB w →
      J.endWeight l'' ι' π' (.inr w) * I.endWeight l' ι π (.inr w) =
          K.endWeight l'' ι₂ π₂ (.inr w) ∧
        J.bdryEndIn (L.next.symm w) _ (κ' (L.next.symm w)) *
            I.bdryEndIn (L.next.symm w) _ (κ (L.next.symm w)) =
          K.bdryEndIn (L.next.symm w) _ (κ₂ (L.next.symm w)) ∧
        J.bdryEndOut w _ (ρ' w) * I.bdryEndOut w _ (ρ w) = K.bdryEndOut w _ (ρ₂ w)) :
    insertionTerm act actB J l'' ι' π' κ' ρ' * insertionTerm act actB I l' ι π κ ρ =
      insertionTerm act actB K l'' ι₂ π₂ κ₂ ρ₂ := by
  classical
  unfold insertionTerm
  rw [siteMap_mul]
  congr 1 <;> funext j <;> simp only [Pi.mul_apply, relabel_mul, if_true]
  · unfold bulkFactor
    split_ifs with h
    · refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, Pi.single_eq_same]
      congr 1
      exact LinearMap.congr_fun (hV j h) _
    · rw [smul_mul_smul_comm, one_mul, ← hx j h, ← hx j h, ← hx j h]
      congr 1
      ring
  · unfold bdryFactor
    split_ifs with h
    · refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.single_apply, Pi.single_eq_same]
      congr 1
      exact LinearMap.congr_fun (hB j h) _
    · rw [smul_mul_smul_comm, one_mul, ← (hW j h).1, ← (hW j h).2.1, ← (hW j h).2.2]
      congr 1
      ring

/-- The product of two terms at different labellings is zero. -/
theorem insertionTerm_mul_of_ne {m : Labels C M (W := W) (E := E)} (hm : l' ≠ m)
    {J : L.Insertion k C M m} {ι' : ∀ e, (l''.1 e).out ⟶ J.obj e}
    {π' : ∀ e, J.obj e ⟶ (l''.1 e).out} {κ' : ∀ w, (l''.2 w).out ⟶ J.bdryObj w}
    {ρ' : ∀ w, J.bdryObj w ⟶ (l''.2 w).out} :
    insertionTerm act actB J l'' ι' π' κ' ρ' * insertionTerm act actB I l' ι π κ ρ = 0 := by
  classical
  unfold insertionTerm
  rw [siteMap_mul, siteMap]
  by_cases h : l'.1 = m.1
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 fun h' : l'.2 = m.2 => hm (Prod.ext h h')
    have hz : PiTensorProduct.map (R := k)
        ((fun w => relabel k (m.2 w) (l''.2 w)) * fun w => relabel k (l.2 w) (l'.2 w)) = 0 :=
      (PiTensorProduct.mapMultilinear k _ _).map_coord_zero w (by simp [relabel_mul, hw])
    rw [hz, TensorProduct.map_zero_right, TensorProduct.map_zero_left]
    rfl
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    have hz : PiTensorProduct.map (R := k)
        ((fun e => relabel k (m.1 e) (l''.1 e)) * fun e => relabel k (l.1 e) (l'.1 e)) = 0 :=
      (PiTensorProduct.mapMultilinear k _ _).map_coord_zero e (by simp [relabel_mul, he])
    rw [hz, TensorProduct.map_zero_left, TensorProduct.map_zero_left]
    rfl

end Product

section Composite

/-- A dependent family of dependent pairs is a pair of dependent families. -/
def piSigmaEquiv {A : Type*} {B : A → Type*} {P : ∀ a, B a → Type*} :
    (∀ a, Σ b, P a b) ≃ Σ f : ∀ a, B a, ∀ a, P a (f a) where
  toFun g := ⟨fun a => (g a).1, fun a => (g a).2⟩
  invFun g a := ⟨g.1 a, g.2 a⟩

/-- A sum over families of pairs is a double sum over families. -/
theorem sum_piSigma {A Q : Type*} [Fintype A] [DecidableEq A] [AddCommMonoid Q] {B : A → Type*}
    [∀ a, Fintype (B a)] {P : ∀ a, B a → Type*} [∀ a b, Fintype (P a b)]
    (f : (∀ a, Σ b, P a b) → Q) :
    ∑ g, f g = ∑ i : ∀ a, B a, ∑ j : ∀ a, P a (i a), f fun a => ⟨i a, j a⟩ := by
  rw [← Equiv.sum_comp piSigmaEquiv.symm, Fintype.sum_sigma]
  rfl

variable [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k M] [IsSemisimple M]

/-- A resolution composed with the chosen resolutions of the objects it is lifted to. -/
def _root_.StringNet.Resolution.lift {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] {X Y : D} (R : Resolution X) (G : SimpleClass D → D)
    (liftIn : ∀ y : SimpleClass D, (y.out ⟶ X) → (G y ⟶ Y))
    (liftOut : ∀ y : SimpleClass D, (X ⟶ y.out) → (Y ⟶ G y))
    (htotal : ∑ t, liftOut _ (R.π t) ≫ liftIn _ (R.ι t) = 𝟙 Y) : Resolution Y where
  index := Σ t, (someResolution k (G (R.idx t))).index
  idx x := (someResolution k (G (R.idx x.1))).idx x.2
  ι x := (someResolution k (G (R.idx x.1))).ι x.2 ≫ liftIn _ (R.ι x.1)
  π x := liftOut _ (R.π x.1) ≫ (someResolution k (G (R.idx x.1))).π x.2
  total := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_congr rfl fun t _ => ?_).trans htotal
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (((someResolution k (G (R.idx t))).π _)), ← Preadditive.sum_comp,
      (someResolution k (G (R.idx t))).total, Category.id_comp]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [ActionLinear k C M] [IsAlgClosed k]
  [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  {act : V → Prop} {actB : W → Prop} {l : Labels C M (W := W) (E := E)}
  (I K : L.Insertion k C M l)

open Function in
/-- **A family after an insertion is one insertion.** Morphisms into and out of the objects of
`I` lift to morphisms between those of the family and of `K`, resolving `K`, and at every vertex
and every end the product of two terms is the term of the lifts. -/
theorem sum_resolved_mul_resolved
    (liftIn : ∀ e (y : SimpleClass C), (y.out ⟶ I.obj e) → (F.obj e y ⟶ K.obj e))
    (liftOut : ∀ e (y : SimpleClass C), (I.obj e ⟶ y.out) → (K.obj e ⟶ F.obj e y))
    (liftIn' : ∀ w (y : SimpleClass M), (y.out ⟶ I.bdryObj w) → (F.bdryObj w y ⟶ K.bdryObj w))
    (liftOut' : ∀ w (y : SimpleClass M), (I.bdryObj w ⟶ y.out) → (K.bdryObj w ⟶ F.bdryObj w y))
    (htotal : ∀ e (R : Resolution (I.obj e)),
      ∑ t, liftOut e _ (R.π t) ≫ liftIn e _ (R.ι t) = 𝟙 (K.obj e))
    (htotal' : ∀ w (R : Resolution (I.bdryObj w)),
      ∑ t, liftOut' w _ (R.π t) ≫ liftIn' w _ (R.ι t) = 𝟙 (K.bdryObj w))
    (hterm : ∀ (l' l'' : Labels C M (W := W) (E := E)) ι π κ ρ ι' π' κ' ρ',
      insertionTerm act actB (F.at l') l'' ι' π' κ' ρ' * insertionTerm act actB I l' ι π κ ρ =
        insertionTerm act actB K l'' (fun e => ι' e ≫ liftIn e _ (ι e))
          (fun e => liftOut e _ (π e) ≫ π' e) (fun w => κ' w ≫ liftIn' w _ (κ w))
          fun w => liftOut' w _ (ρ w) ≫ ρ' w) :
    (∑ m, resolved act actB (F.at m) (fun _ => 𝟙 _) fun _ => 𝟙 _) *
        resolved act actB I (fun _ => 𝟙 _) (fun _ => 𝟙 _) =
      resolved act actB K (fun _ => 𝟙 _) fun _ => 𝟙 _ := by
  have h := sumTerm_eq_resolved act actB K
    (fun e => (someResolution k (I.obj e)).lift (k := k) (F.obj e) (liftIn e) (liftOut e) (htotal e _))
    (fun w => (someResolution k (I.bdryObj w)).lift (k := k) (F.bdryObj w) (liftIn' w) (liftOut' w)
      (htotal' w _))
    (fun _ => 𝟙 _) (fun _ => 𝟙 _) (fun _ => 𝟙 _) fun _ => 𝟙 _
  simp only [Category.comp_id] at h
  rw [← h]
  simp only [resolved, sumTerm, Category.comp_id, Category.id_comp, Finset.sum_mul,
    Finset.mul_sum]
  symm
  refine Eq.trans (sum_piSigma (Q := Module.End k (L.Space k C M))
    (B := fun e => (someResolution k (I.obj e)).index) (P := fun e t =>
      (someResolution k (F.obj e ((someResolution k (I.obj e)).idx t))).index) _) ?_
  refine Finset.sum_congr (M := Module.End k (L.Space k C M)) rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Eq.trans (sum_piSigma (Q := Module.End k (L.Space k C M))
    (B := fun w => (someResolution k (I.bdryObj w)).index) (P := fun w t =>
      (someResolution k (F.bdryObj w ((someResolution k (I.bdryObj w)).idx t))).index) _) ?_
  refine Finset.sum_congr (M := Module.End k (L.Space k C M)) rfl fun j _ => ?_
  symm
  rw [Finset.sum_eq_single (fun e => (someResolution k (I.obj e)).idx (i e),
    fun w => (someResolution k (I.bdryObj w)).idx (j w))]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => hterm _ _ _ _ _ _ _ _ _ _
  · exact fun m _ hm => Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ =>
      insertionTerm_mul_of_ne fun h => hm h.symm
  · exact fun h => absurd (Finset.mem_univ _) h

end Composite

end StringNet.SurfaceLattice
