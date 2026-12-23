/-
Excision needs only integral coefficients.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.StableMappingClass.Closing.Excision
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.Module.Projective

/-!
# Universal coefficients for excision

An acyclic complex of free abelian groups has a contraction, so it stays acyclic with any
coefficients.  A complex `B` is `A` with coefficients in `M` (`IsTensor`) when maps `A →+ B`,
one for each element of `M`, induce a bijection `A ⊗ M → B`; induced chains, cones and finite
products have this property, so excision follows from the case `M = ℤ` (`excision_of_int`).
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp TensorProduct

variable {M : Type} [AddCommGroup M]

/-- An acyclic complex of free abelian groups has a contraction. -/
theorem exists_contraction {A : Cx} [Module.Free ℤ A.carrier] (h : A.Acyclic) :
    ∃ H : A →+ A, ∀ x, A.d (H x) + H (A.d x) = x := by
  let dl : A.carrier →ₗ[ℤ] A.carrier := A.d.toIntLinearMap
  have : Module.Free ℤ (LinearMap.range dl) :=
    Submodule.free_of_free_of_isPrincipalIdealRing _
  obtain ⟨s, hs⟩ := Module.projective_lifting_property dl.rangeRestrict
    (LinearMap.id : LinearMap.range dl →ₗ[ℤ] LinearMap.range dl) dl.surjective_rangeRestrict
  have hs' : ∀ y, A.d (s y) = y.1 := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  have hmem : ∀ x, x - s (dl.rangeRestrict x) ∈ LinearMap.range dl := fun x => by
    obtain ⟨w, hw⟩ := h (x - s (dl.rangeRestrict x)) (by rw [map_sub, hs']; exact sub_self _)
    exact ⟨w, hw⟩
  let k : A.carrier →ₗ[ℤ] LinearMap.range dl :=
    (LinearMap.id - s.comp dl.rangeRestrict).codRestrict _ hmem
  refine ⟨(s.comp k).toAddMonoidHom, fun x => ?_⟩
  change A.d (s (k x)) + s (k (A.d x)) = x
  have h2 : k (A.d x) = dl.rangeRestrict x := by
    refine Subtype.ext ?_
    change A.d x - s (dl.rangeRestrict (A.d x)) = A.d x
    rw [show dl.rangeRestrict (A.d x) = 0 from Subtype.ext (A.d_d x)]
    simp
  rw [h2, hs']
  change x - s (dl.rangeRestrict x) + s (dl.rangeRestrict x) = x
  rw [sub_add_cancel]

/-- `B` is `A` with coefficients in `M`. -/
structure IsTensor (A B : Cx) (M : Type) [AddCommGroup M] where
  /-- The map of an element of `M`. -/
  map : M →ₗ[ℤ] A.carrier →ₗ[ℤ] B.carrier
  comm : ∀ m x, map m (A.d x) = B.d (map m x)
  bijective : Function.Bijective (TensorProduct.lift map.flip)

/-- Acyclicity passes to coefficients in `M` from a complex of free groups. -/
theorem IsTensor.acyclic {A B : Cx} [Module.Free ℤ A.carrier] (T : IsTensor A B M)
    (h : A.Acyclic) : B.Acyclic := by
  obtain ⟨H, hH⟩ := exists_contraction h
  let e := LinearEquiv.ofBijective (TensorProduct.lift T.map.flip) T.bijective
  let H' : B.carrier →ₗ[ℤ] B.carrier :=
    e.toLinearMap.comp ((H.toIntLinearMap.rTensor M).comp e.symm.toLinearMap)
  refine Cx.acyclic_of_contraction H'.toAddMonoidHom fun y => ?_
  obtain ⟨t, rfl⟩ := e.surjective y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [add_add_add_comm, ha, hb]
  | tmul u m =>
    have he : ∀ v, e (v ⊗ₜ[ℤ] m) = T.map m v := fun v => by simp [e]
    have h1 : H' (e (u ⊗ₜ[ℤ] m)) = T.map m (H u) := by
      change e ((H.toIntLinearMap.rTensor M) (e.symm (e (u ⊗ₜ[ℤ] m)))) = _
      rw [e.symm_apply_apply, LinearMap.rTensor_tmul, he]
      rfl
    have h2 : H' (B.d (e (u ⊗ₜ[ℤ] m))) = T.map m (H (A.d u)) := by
      rw [he, ← T.comm, ← he]
      change e ((H.toIntLinearMap.rTensor M) (e.symm (e (A.d u ⊗ₜ[ℤ] m)))) = _
      rw [e.symm_apply_apply, LinearMap.rTensor_tmul, he]
      rfl
    change B.d (H' _) + H' (B.d _) = _
    rw [h1, h2, ← T.comm, ← map_add, hH, he]

/-- The maps of elements of `M` on a product. -/
def IsTensor.prodMapLin {A A' B B' : Cx} (T : IsTensor A B M) (T' : IsTensor A' B' M) :
    M →ₗ[ℤ] A.carrier × A'.carrier →ₗ[ℤ] B.carrier × B'.carrier where
  toFun m := (T.map m).prodMap (T'.map m)
  map_add' m n := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun (map_add T.map m n) x.1)
    (LinearMap.congr_fun (map_add T'.map m n) x.2)
  map_smul' c m := LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun (map_smul T.map c m) x.1)
    (LinearMap.congr_fun (map_smul T'.map c m) x.2)

/-- Cones of maps commuting with the coefficients. -/
def IsTensor.cone {A A' B B' : Cx} {F : Cx.Hom A A'} {F' : Cx.Hom B B'} (T : IsTensor A B M)
    (T' : IsTensor A' B' M) (h : ∀ m x, T'.map m (F.f x) = F'.f (T.map m x)) :
    IsTensor (Cx.cone F) (Cx.cone F') M where
  map := T.prodMapLin T'
  comm m x := Prod.ext (by
      change T.map m (-A.d x.1) = -B.d (T.map m x.1)
      rw [map_neg, T.comm]) (by
      change T'.map m (F.f x.1 + A'.d x.2) = F'.f (T.map m x.1) + B'.d (T'.map m x.2)
      rw [map_add, h, T'.comm])
  bijective := by
    let e := LinearEquiv.ofBijective (TensorProduct.lift T.map.flip) T.bijective
    let e' := LinearEquiv.ofBijective (TensorProduct.lift T'.map.flip) T'.bijective
    let G : B.carrier × B'.carrier →ₗ[ℤ] (A.carrier × A'.carrier) ⊗[ℤ] M :=
      (((LinearMap.inl ℤ A.carrier A'.carrier).rTensor M).comp e.symm.toLinearMap).coprod
        (((LinearMap.inr ℤ A.carrier A'.carrier).rTensor M).comp e'.symm.toLinearMap)
    refine Function.bijective_iff_has_inverse.2 ⟨G, fun t => ?_, fun b => ?_⟩
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul u m =>
        obtain ⟨u, v⟩ := u
        change G (T.map m u, T'.map m v) = _
        have hu : e.symm (T.map m u) = u ⊗ₜ[ℤ] m :=
          e.symm_apply_eq.2 (by simp [e])
        have hv : e'.symm (T'.map m v) = v ⊗ₜ[ℤ] m :=
          e'.symm_apply_eq.2 (by simp [e'])
        change ((LinearMap.inl ℤ A.carrier A'.carrier).rTensor M) (e.symm (T.map m u)) +
          ((LinearMap.inr ℤ A.carrier A'.carrier).rTensor M) (e'.symm (T'.map m v)) = _
        rw [hu, hv, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
        simp
    · obtain ⟨a, b⟩ := b
      obtain ⟨s, rfl⟩ := e.surjective a
      obtain ⟨t, rfl⟩ := e'.surjective b
      change TensorProduct.lift (T.prodMapLin T').flip
        (((LinearMap.inl ℤ A.carrier A'.carrier).rTensor M) (e.symm (e s)) +
          ((LinearMap.inr ℤ A.carrier A'.carrier).rTensor M) (e'.symm (e' t))) = _
      rw [e.symm_apply_apply, e'.symm_apply_apply, map_add]
      have hl : ∀ s, TensorProduct.lift (T.prodMapLin T').flip
          ((LinearMap.inl ℤ A.carrier A'.carrier).rTensor M s) =
          ((e s, 0) : B.carrier × B'.carrier) := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp [Prod.ext_iff]
        | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
        | tmul u m => simp [e, IsTensor.prodMapLin]
      have hr : ∀ t, TensorProduct.lift (T.prodMapLin T').flip
          ((LinearMap.inr ℤ A.carrier A'.carrier).rTensor M t) =
          ((0, e' t) : B.carrier × B'.carrier) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp [Prod.ext_iff]
        | add a b ha hb => simp only [map_add, ha, hb, Prod.mk_add_mk, add_zero]
        | tmul u m => simp [e', IsTensor.prodMapLin]
      rw [hl, hr]
      simp

/-- The maps of elements of `M` on a product of a family. -/
def IsTensor.piLin {ι : Type} {A B : ι → Cx} (T : ∀ i, IsTensor (A i) (B i) M) :
    M →ₗ[ℤ] (∀ i, (A i).carrier) →ₗ[ℤ] (∀ i, (B i).carrier) where
  toFun m := LinearMap.pi fun i => ((T i).map m).comp (LinearMap.proj i)
  map_add' m n := LinearMap.ext fun x => funext fun i =>
    LinearMap.congr_fun (map_add (T i).map m n) (x i)
  map_smul' c m := LinearMap.ext fun x => funext fun i =>
    LinearMap.congr_fun (map_smul (T i).map c m) (x i)

/-- Finite products. -/
def IsTensor.pi {ι : Type} [Fintype ι] [DecidableEq ι] {A B : ι → Cx}
    (T : ∀ i, IsTensor (A i) (B i) M) : IsTensor (Cx.pi A) (Cx.pi B) M where
  map := IsTensor.piLin T
  comm m x := funext fun i => (T i).comm m (x i)
  bijective := by
    let e := fun i => LinearEquiv.ofBijective (TensorProduct.lift (T i).map.flip) (T i).bijective
    let G : (∀ i, (B i).carrier) →ₗ[ℤ] (∀ i, (A i).carrier) ⊗[ℤ] M :=
      ∑ i, (((LinearMap.single ℤ (fun i => (A i).carrier) i).rTensor M).comp
        (e i).symm.toLinearMap).comp (LinearMap.proj i)
    have hG : ∀ b, G b =
        ∑ i, ((LinearMap.single ℤ (fun i => (A i).carrier) i).rTensor M) ((e i).symm (b i)) :=
      fun b => LinearMap.sum_apply _ _ _
    refine Function.bijective_iff_has_inverse.2 ⟨G, fun t => ?_, fun b => ?_⟩
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul u m =>
        change G (fun i => (T i).map m (u i)) = _
        have hu : ∀ i, (e i).symm ((T i).map m (u i)) = u i ⊗ₜ[ℤ] m := fun i =>
          (e i).symm_apply_eq.2 (by simp [e])
        rw [hG]
        simp only [hu, LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul]
        simp [Finset.univ_sum_single]
    · change TensorProduct.lift (IsTensor.piLin T).flip (G b) = b
      rw [hG, map_sum]
      have hl : ∀ i s, TensorProduct.lift (IsTensor.piLin T).flip
          ((LinearMap.single ℤ (fun i => (A i).carrier) i).rTensor M s) =
          (Pi.single i (e i s) : ∀ i, (B i).carrier) := fun i s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb, Pi.single_add]
        | tmul u m =>
          funext l
          rcases eq_or_ne l i with rfl | h
          · simp [e, IsTensor.piLin]
          · simp [e, h, IsTensor.piLin]
      rw [Finset.sum_congr rfl fun i _ => hl i _]
      simp [Finset.univ_sum_single]

/-- Chains of induced modules and a change of values are additive in the change. -/
theorem chains_modHom_add {E G : Type} [Group E] [Group G] {N : Type} [AddCommGroup N]
    {f : E →* G} (μ : E →* AddMonoid.End M) (ν : G →* AddMonoid.End N) (F₁ F₂ F : M →+ N)
    (h₁ : ∀ g m, F₁ (μ g m) = ν (f g) (F₁ m)) (h₂ : ∀ g m, F₂ (μ g m) = ν (f g) (F₂ m))
    (h : ∀ g m, F (μ g m) = ν (f g) (F m)) (hF : ∀ m, F m = F₁ m + F₂ m)
    (x : Chains (modCx μ)) :
    (modHom μ ν F h).chains.f x =
      (modHom μ ν F₁ h₁).chains.f x + (modHom μ ν F₂ h₂).chains.f x := by
  refine chains_ext (modHom μ ν F h).chains.f
    ((modHom μ ν F₁ h₁).chains.f + (modHom μ ν F₂ h₂).chains.f) (fun j g m => ?_) x
  rw [AddMonoidHom.add_apply, chains_gen, chains_gen, chains_gen, ← map_add, ← Finsupp.single_add]
  congr 2
  exact hF m

/-- An element of `M` as a map of induced chains from integral to `M` coefficients. -/
@[reducible]
def coeffHom {E G : Type} [Group E] [Group G] (p : E →* G) (m : M) :
    GHom (MonoidHom.id E) (modCx (indAction (M := ℤ) p)) (modCx (indAction (M := M) p)) :=
  modHom _ _ (indMap id (zmultiplesHom M m)) fun e x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ n => simp

/-- The maps of elements of `M` on induced chains. -/
def coeffLin {E G : Type} [Group E] [Group G] (p : E →* G) :
    M →ₗ[ℤ] (Chains (modCx (indAction (M := ℤ) p))).carrier →ₗ[ℤ]
      (Chains (modCx (indAction (M := M) p))).carrier :=
  (AddMonoidHom.mk' (fun m => (coeffHom p m).chains.f.toIntLinearMap) fun m n =>
    LinearMap.ext fun x => chains_modHom_add _ _ (indMap id (zmultiplesHom M m))
      (indMap id (zmultiplesHom M n)) _ _ _ _ (fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]; abel
        | single γ k => simp [smul_add]) x).toIntLinearMap

/-- Induced chains in `M` are integral ones with coefficients in `M`. -/
def IsTensor.induced {E G : Type} [Group E] [Group G] (p : E →* G) :
    IsTensor (Chains (modCx (indAction (M := ℤ) p))) (Chains (modCx (indAction (M := M) p))) M where
  map := coeffLin p
  comm m x := (coeffHom p m).chains.comm x
  bijective := by
    let G' : (Chains (modCx (indAction (M := M) p))).carrier →+
        (Chains (modCx (indAction (M := ℤ) p))).carrier ⊗[ℤ] M :=
      DirectSum.toAddMonoid fun b => Finsupp.liftAddHom fun x => Finsupp.liftAddHom fun γ =>
        (TensorProduct.mk ℤ (Chains (modCx (indAction (M := ℤ) p))).carrier M
          ((chainsLadder (modCx (indAction (M := ℤ) p))).inc b
            (single x (single γ (1 : ℤ))))).toAddMonoidHom
    have hG : ∀ b x γ m, G' ((chainsLadder (modCx (indAction (M := M) p))).inc b
        (single x (single γ m))) = (chainsLadder (modCx (indAction (M := ℤ) p))).inc b
        (single x (single γ (1 : ℤ))) ⊗ₜ[ℤ] m := fun b x γ m => by
      simp only [G', Ladder.inc]
      refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
      erw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
      rfl
    have hmap : ∀ b x γ (n : ℤ) (m : M), (coeffHom p m).chains.f
        ((chainsLadder (modCx (indAction (M := ℤ) p))).inc b (single x (single γ n))) =
        (chainsLadder (modCx (indAction (M := M) p))).inc b (single x (single γ (n • m))) :=
      fun b x γ n m => by
        rw [chains_gen]
        simp
    refine Function.bijective_iff_has_inverse.2 ⟨G', fun t => ?_, fun v => ?_⟩
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul u m =>
        change G' ((coeffHom p m).chains.f u) = u ⊗ₜ[ℤ] m
        refine chains_ext (G'.comp (coeffHom p m).chains.f)
          (((TensorProduct.mk ℤ _ M).flip m).toAddMonoidHom) (fun b x w => ?_) u
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add a c ha hc => simp only [Finsupp.single_add, map_add, ha, hc]
        | single γ n =>
          rw [AddMonoidHom.comp_apply, hmap, hG]
          change _ = _ ⊗ₜ[ℤ] m
          rw [TensorProduct.tmul_smul]
          refine ((TensorProduct.smul_tmul' n _ m).trans ?_)
          simp only [← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    · refine chains_ext
        ((TensorProduct.lift (coeffLin p).flip).toAddMonoidHom.comp G') (AddMonoidHom.id _)
        (fun b x w => ?_) v
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [Finsupp.single_add, map_add, ha, hc]
      | single γ m =>
        rw [AddMonoidHom.comp_apply, hG]
        change (coeffHom p m).chains.f _ = _
        rw [hmap, one_smul]
        rfl

/-- The coefficients commute with maps of induced chains. -/
theorem coeffHom_inducedMap {E G E' G' : Type} [Group E] [Group G] [Group E'] [Group G']
    (p : E →* G) (p' : E' →* G') (fE : E →* E') (f : G →* G') (hp : ∀ e, p' (fE e) = f (p e))
    (μ : G →* AddMonoid.End M) (μ' : G' →* AddMonoid.End M)
    (ν : G →* AddMonoid.End ℤ) (ν' : G' →* AddMonoid.End ℤ) (hμ) (hν)
    (m : M) (x : Chains (modCx (indAction (M := ℤ) p))) :
    (coeffHom p' m).chains.f
        ((inducedMap p p' fE f hp ν ν' (AddMonoidHom.id ℤ) hν).hom.f x) =
      (inducedMap p p' fE f hp μ μ' (AddMonoidHom.id M) hμ).hom.f ((coeffHom p m).chains.f x) := by
  let b : GHom fE (modCx (indAction (M := M) p)) (modCx (indAction (M := M) p')) :=
    modHom _ _ (indMap f (AddMonoidHom.id M)) fun e x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | single γ m => simp [hp]
  let bz : GHom fE (modCx (indAction (M := ℤ) p)) (modCx (indAction (M := ℤ) p')) :=
    modHom _ _ (indMap f (AddMonoidHom.id ℤ)) fun e x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | single γ m => simp [hp]
  change (coeffHom p' m).chains.f (bz.chains.f x) = b.chains.f ((coeffHom p m).chains.f x)
  refine (chains_comp _ _ x).symm.trans ((chains_congr (MonoidHom.ext fun _ => rfl)
    ((coeffHom p' m).comp bz) (b.comp (coeffHom p m)) (fun v => ?_) x).trans (chains_comp _ _ x))
  change indMap id (zmultiplesHom M m) (indMap f (AddMonoidHom.id ℤ) v) =
    indMap f (AddMonoidHom.id M) (indMap id (zmultiplesHom M m) v)
  rw [indMap_indMap, indMap_indMap]
  rfl

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The cone over `G p` with coefficients in `M`. -/
def fibreConeTensor (μ : Q →* AddMonoid.End M) (p : ℕ) :
    IsTensor ((S.fibreCone (1 : Q →* AddMonoid.End ℤ)).K p).X ((S.fibreCone μ).K p).X M :=
  IsTensor.cone (IsTensor.induced (M := M) (S.face p (Fin.last (p + 1))))
    (IsTensor.induced (M := M) (S.π 0)) fun m x =>
      coeffHom_inducedMap (S.face p (Fin.last (p + 1))) (S.π 0)
        (S.keep (p + 1) (Fin.last (p + 1))) (S.π p)
        (fun e => by
          rw [← MonoidHom.comp_apply, S.π_keep, ← S.π_face p (Fin.last (p + 1))]
          rfl) (μ.comp (S.π p)) μ
        ((1 : Q →* AddMonoid.End ℤ).comp (S.π p)) 1 (fun _ _ => rfl) (fun _ _ => rfl) m x

/-- Freeness over the integers does not see the module structure. -/
theorem free_int_of_free (X : Type) [AddCommGroup X] (inst : Module ℤ X)
    (h : @Module.Free ℤ X _ _ inst) : @Module.Free ℤ X _ _ (AddCommGroup.toIntModule X) := by
  rwa [Subsingleton.elim (AddCommGroup.toIntModule X) inst]

/-- Integral induced chains are free. -/
theorem free_induced {E G : Type} [Group E] [Group G] (p : E →* G) :
    Module.Free ℤ (Chains (modCx (indAction (M := ℤ) p))).carrier :=
  free_int_of_free (DirectSum ℕ fun n => (Fin n → E) →₀ G →₀ ℤ) inferInstance inferInstance

/-- The cones with integral coefficients are free. -/
theorem free_fibreCone (p : ℕ) :
    Module.Free ℤ ((S.fibreCone (1 : Q →* AddMonoid.End ℤ)).K p).X.carrier :=
  have := free_induced (S.face p (Fin.last (p + 1)))
  have := free_induced (S.π 0)
  free_int_of_free ((Chains (modCx (indAction (M := ℤ) (S.face p (Fin.last (p + 1)))))).carrier ×
    (Chains (modCx (indAction (M := ℤ) (S.π 0)))).carrier) inferInstance inferInstance

/-- **Excision follows from integral coefficients.** -/
theorem excision_of_int
    (h : ∀ p, Cx.Qis ((S.keepHoles (1 : Q →* AddMonoid.End ℤ)).app p).hom) : S.Excision := by
  intro M _ μ p
  have T := IsTensor.cone (F := ((S.keepHoles (1 : Q →* AddMonoid.End ℤ)).app p).hom)
    (F' := ((S.keepHoles μ).app p).hom) (S.fibreConeTensor μ p)
    (IsTensor.pi fun _ : Fin (p + 1) => S.fibreConeTensor μ 0) fun m x => funext fun k =>
      Prod.ext (coeffHom_inducedMap (S.face p (Fin.last (p + 1))) (S.face 0 1) (S.keepLast p k)
        (S.keep p k) (fun e => DFunLike.congr_fun (S.face_one_keepLast p k) e) (μ.comp (S.π p))
        (μ.comp (S.π 0)) ((1 : Q →* AddMonoid.End ℤ).comp (S.π p))
        ((1 : Q →* AddMonoid.End ℤ).comp (S.π 0))
        (fun g m => by
          change μ (S.π p g) m = μ (S.π 0 (S.keep p k g)) m
          rw [← S.π_keep p k]; rfl)
        (fun _ _ => rfl) m x.1) rfl
  have := S.free_fibreCone p
  have := S.free_fibreCone 0
  have : Module.Free ℤ (Cx.cone ((S.keepHoles (1 : Q →* AddMonoid.End ℤ)).app p).hom).carrier :=
    free_int_of_free (((S.fibreCone (1 : Q →* AddMonoid.End ℤ)).K p).X.carrier ×
      (Fin (p + 1) → ((S.fibreCone (1 : Q →* AddMonoid.End ℤ)).K 0).X.carrier))
      inferInstance inferInstance
  exact T.acyclic (h p)

end CappingSystem

end StableMappingClass.Closing
