import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.SatakeTheory.GroundLinear.ActionComplex
import Canon.Lemmas.SatakeTheory.GroundLinear.Scaling

/-!
# The tensor product of complexes of vector spaces and one complex of modules

Let at most one member of a finite tuple be a complex of `A`-modules, the other members complexes
of `k`-modules.  Then `A` acts on the tensor product over `k`, which is again a complex of
`A`-modules, respectively of `k`-modules, and the universal multilinear map is linear over `A`.

## Main results

* `SatakeTheory.ActionTuple.exists_tensorEntry`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

attribute [local instance] groundModule

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A] (X : ActionTuple k A)
  {S : Finset (Fin X.index.card)} {L : Fin X.index.card → SemifreeModule (groundAlgebra k).obj}
  (i : ∀ a, (X.obj a).toDGModule ≅ (L a).toDGModule)

/-- The universal multilinear map out of the members at `S`. -/
noncomputable def tensorValue (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule.carrier :=
  (semifreeTensorMap (𝟙 (groundAlgebra k).obj) L S).toFun fun a => applyHomog (i a).hom (x a)

variable {X} {i}

lemma applyHomog_hom_inv (a : Fin X.index.card) (x : ((L a).toDGModule).Homog) :
    applyHomog (i a).hom (applyHomog (i a).inv x) = x :=
  DGModule.Homog.ext rfl
    (congrArg (fun f : (L a).toDGModule ⟶ (L a).toDGModule => f.toLinearMap x.val)
      (i a).inv_hom_id)

lemma applyHomog_inv_hom (a : Fin X.index.card) (x : ((X.obj a).toDGModule).Homog) :
    applyHomog (i a).inv (applyHomog (i a).hom x) = x :=
  DGModule.Homog.ext rfl
    (congrArg (fun f : (X.obj a).toDGModule ⟶ (X.obj a).toDGModule => f.toLinearMap x.val)
      (i a).hom_inv_id)

/-- Maps out of the tensor product are known on the values. -/
lemma tensorValue_hom_ext {Q : DGModule (groundAlgebra k).obj}
    {f g : (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule ⟶ Q}
    (h : ∀ x, f.toLinearMap (tensorValue (S := S) X i x) =
      g.toLinearMap (tensorValue (S := S) X i x)) : f = g := by
  refine semifreeTensor_hom_ext_genTuple fun l => ?_
  have h' := h fun a => applyHomog (i a).inv (genTuple l a)
  have e : tensorValue (S := S) X i (fun a => applyHomog (i a).inv (genTuple l a)) =
      (semifreeTensorMap (𝟙 (groundAlgebra k).obj) L S).toFun (genTuple l) :=
    congrArg _ (funext fun a => applyHomog_hom_inv a (genTuple l a))
  rwa [e] at h'

variable (i) in
/-- The action of `A` on the tensor product. -/
lemma exists_tensorAction (b : A) :
    ∃ f : (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule ⟶
        (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule,
      ∀ x, f.toLinearMap (tensorValue (S := S) X i x) =
        tensorValue (S := S) X i fun a => ActionEntry.scale b (x a) := by
  obtain ⟨F, hF⟩ := (semifreeTensorMap (𝟙 (groundAlgebra k).obj) L S).exists_precompHom
    fun a => (i a).inv ≫ ActionEntry.scaleHom b (X.obj a) ≫ (i a).hom
  obtain ⟨f, hf⟩ := exists_semifreeTensor_liftAlong F
  refine ⟨f, fun x => (hf _).trans ((hF _).trans ?_)⟩
  refine congrArg (semifreeTensorMap (𝟙 (groundAlgebra k).obj) L S).toFun (funext fun a => ?_)
  change applyHomog (i a).hom (applyHomog (ActionEntry.scaleHom b (X.obj a))
    (applyHomog (i a).inv (applyHomog (i a).hom (x a)))) = _
  rw [applyHomog_inv_hom, ActionEntry.applyHomog_scaleHom]

variable (X) (i) in
/-- The universal map, as a multilinear map out of the members. -/
lemma exists_tensorValue_multilinear :
    ∃ G : MultilinearMap (𝟙 (groundAlgebra k).obj) (fun a => (X.obj a).toDGModule) S
        (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule,
      ∀ x, G.toFun x = tensorValue (S := S) X i x :=
  (semifreeTensorMap (𝟙 (groundAlgebra k).obj) L S).exists_precompHom fun a => (i a).hom

/-- Without a complex of `A`-modules at `S` the action is trivial. -/
lemma tensorValue_scale_of_left (h : ∀ a ∈ S, (X.obj a).isRight = false) (b : A)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    tensorValue (S := S) X i (fun a => ActionEntry.scale b (x a)) = tensorValue (S := S) X i x := by
  obtain ⟨G, hG⟩ := exists_tensorValue_multilinear (S := S) X i
  rw [← hG, ← hG]
  exact G.congr' fun a ha => ActionEntry.scale_of_left b (h a ha) (x a)

section One

variable {a₀ : Fin X.index.card} (h₀ : a₀ ∈ S) (h : ∀ a ∈ S, a ≠ a₀ → (X.obj a).isRight = false)

include h in
/-- With one complex of `A`-modules at `S` the action is that on this member. -/
lemma tensorValue_scale (b : A) (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    tensorValue (S := S) X i (fun a => ActionEntry.scale b (x a)) =
      tensorValue (S := S) X i
        (DGModule.slot (M := fun a => (X.obj a).toDGModule) x a₀ (ActionEntry.scale b (x a₀))) := by
  obtain ⟨G, hG⟩ := exists_tensorValue_multilinear (S := S) X i
  rw [← hG, ← hG]
  refine G.congr' fun a ha => ?_
  rcases eq_or_ne a a₀ with rfl | hne
  · exact (Function.update_self (β := fun b => ((X.obj b).toDGModule).Homog) a _ x).symm
  · exact (ActionEntry.scale_of_left b (h a ha hne) (x a)).trans
      (Function.update_of_ne (β := fun b => ((X.obj b).toDGModule).Homog) hne _ x).symm

include h₀ h in
/-- The action is additive. -/
lemma tensorValue_scale_add (hr : (X.obj a₀).isRight) (b c : A)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    tensorValue (S := S) X i (fun a => ActionEntry.scale (b + c) (x a)) =
      tensorValue (S := S) X i (fun a => ActionEntry.scale b (x a)) +
        tensorValue (S := S) X i fun a => ActionEntry.scale c (x a) := by
  obtain ⟨G, hG⟩ := exists_tensorValue_multilinear (S := S) X i
  rw [tensorValue_scale h, tensorValue_scale h, tensorValue_scale h, ← hG, ← hG, ← hG]
  refine Eq.trans (congrArg (fun z => G.toFun (DGModule.slot x a₀ z)) ?_)
    (G.map_add' h₀ x _ _ (ActionEntry.scale b (x a₀)).mem (ActionEntry.scale c (x a₀)).mem)
  exact DGModule.Homog.ext rfl (ActionEntry.scalar_add b c hr (x a₀).val)

omit h₀ h in
/-- Scalars act on a complex of `A`-modules as scalars. -/
lemma scalar_algebraMap (r : k) {e : ActionEntry k A} (hr : e.isRight)
    (x : e.toDGModule.carrier) : ActionEntry.scalar (algebraMap k A r) e x = r • x := by
  match e with
  | .inl _ => exact absurd hr (by simp)
  | .inr _ => rfl

include h₀ h in
/-- Scalars act as scalars. -/
lemma tensorValue_scale_algebraMap (hr : (X.obj a₀).isRight) (r : k)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    tensorValue (S := S) X i (fun a => ActionEntry.scale (algebraMap k A r) (x a)) =
      r • tensorValue (S := S) X i x := by
  obtain ⟨G, hG⟩ := exists_tensorValue_multilinear (S := S) X i
  rw [tensorValue_scale h, ← hG, ← hG]
  have hr₀ : r ∈ (groundAlgebra k).obj.deg 0 := by
    show r ∈ groundDeg k 0
    simp [groundDeg]
  refine Eq.trans (congrArg (fun z => G.toFun (DGModule.slot x a₀ z)) ?_)
    ((G.map_smul' h₀ x r hr₀).trans ?_)
  · exact DGModule.Homog.ext (zero_add _).symm (scalar_algebraMap r hr (x a₀).val)
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl

end One

variable (X) (i) in
/-- **The tensor product is a member of a tuple**, and the universal map is linear over `A`. -/
theorem exists_tensorEntry (hS : ∑ a ∈ S, (X.obj a).isRight.toNat ≤ 1) :
    ∃ (t : ActionEntry k A)
      (e : (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule ≅ t.toDGModule),
      ∑ a ∈ S, (X.obj a).isRight.toNat = t.isRight.toNat ∧
        ∀ (b : A) (x : ∀ a, ((X.obj a).toDGModule).Homog),
          e.hom.toLinearMap (tensorValue (S := S) X i fun a => ActionEntry.scale b (x a)) =
            ActionEntry.scalar b t (e.hom.toLinearMap (tensorValue (S := S) X i x)) := by
  by_cases h : ∀ a ∈ S, (X.obj a).isRight = false
  · refine ⟨.inl (semifreeTensor (𝟙 (groundAlgebra k).obj) L S), Iso.refl _,
      Finset.sum_eq_zero fun a ha => by rw [h a ha]; rfl, fun b x => ?_⟩
    exact tensorValue_scale_of_left h b x
  push Not at h
  obtain ⟨a₀, h₀, hr⟩ := h
  rw [Ne, Bool.not_eq_false] at hr
  have hone : ∀ a ∈ S, a ≠ a₀ → (X.obj a).isRight = false := fun a ha hne => by
    by_contra h'
    rw [Bool.not_eq_false] at h'
    have h2 : ∑ b ∈ {a, a₀}, (X.obj b).isRight.toNat ≤ ∑ b ∈ S, (X.obj b).isRight.toNat :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.2 h₀))
    rw [Finset.sum_pair hne, h', hr] at h2
    exact absurd (h2.trans hS) (by decide)
  choose act hact using exists_tensorAction (S := S) (A := A) i
  have h₁ : act 1 = 𝟙 _ := tensorValue_hom_ext (i := i) fun x => by
    refine (hact 1 x).trans (congrArg (tensorValue (S := S) X i) (funext fun a => ?_))
    exact DGModule.Homog.ext rfl (ActionEntry.scalar_one _ _)
  have hmul : ∀ b c, act (b * c) = act c ≫ act b := fun b c =>
    tensorValue_hom_ext (i := i) fun x => by
      rw [DGModule.comp_apply, hact, hact, hact]
      exact congrArg (tensorValue (S := S) X i) (funext fun a =>
        DGModule.Homog.ext rfl (ActionEntry.scalar_mul b c _ _))
  have hadd : ∀ b c, act (b + c) = act b + act c := fun b c =>
    tensorValue_hom_ext (i := i) fun x => by
      rw [DGModule.add_apply, hact, hact, hact]
      exact tensorValue_scale_add h₀ hone hr b c x
  have halg : ∀ r : k, act (algebraMap k A r) = groundScale _ r := fun r =>
    tensorValue_hom_ext (i := i) fun x =>
      (hact _ x).trans (tensorValue_scale_algebraMap h₀ hone hr r x)
  obtain ⟨K, e, he⟩ := exists_total_iso (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule
    act h₁ hmul hadd fun r x => by rw [halg]; rfl
  refine ⟨.inr K, e.symm, ?_, fun b x => ?_⟩
  · rw [← Finset.add_sum_erase _ _ h₀, hr, Finset.sum_eq_zero fun a ha => by
      rw [hone a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)]; rfl]
    rfl
  · rw [← hact]
    have hinv : ∀ y, e.hom.toLinearMap (e.inv.toLinearMap y) = y := fun y =>
      congrArg (fun f : (semifreeTensor (𝟙 (groundAlgebra k).obj) L S).toDGModule ⟶ _ =>
        f.toLinearMap y) e.inv_hom_id
    have hinv' : ∀ y, e.inv.toLinearMap (e.hom.toLinearMap y) = y := fun y =>
      congrArg (fun f : total k K ⟶ _ => f.toLinearMap y) e.hom_inv_id
    have h' := he b (e.inv.toLinearMap (tensorValue (S := S) X i x))
    rw [hinv] at h'
    exact (congrArg e.inv.toLinearMap h').symm.trans (hinv' _)

end SatakeTheory.ActionTuple
