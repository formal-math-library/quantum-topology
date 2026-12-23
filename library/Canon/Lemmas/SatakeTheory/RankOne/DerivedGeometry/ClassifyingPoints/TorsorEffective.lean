import Canon.Lemmas.AffineGroup.Torsor.Effective
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Cosimplicial torsors over a Čech conerve come from torsors

A cosimplicial torsor over the Čech conerve of an étale covering gives a descent datum on the
functions of its first term, and the descended torsor maps to it compatibly.

## Main results

* `DerivedGeometry.LocallyTrivialTorsor.exists_descendedTorsor`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial HopfAlgebra TensorProduct RightComodule

namespace SatakeTheory.RankOne.DerivedGeometry.LocallyTrivialTorsor

open SatakeTheory.RankOne

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (t : SimplexCategory ⥤ LocallyTrivialTorsor k H)

/-- The map of functions of a vertex. -/
abbrev vertexMap (n : ℕ) (i : Fin (n + 1)) :
    (t.obj ⦋0⦌).torsor.A →ₐ[k] (t.obj ⦋n⦌).torsor.A :=
  (t.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).map.toAlgHom

/-- The map of algebras of a vertex. -/
abbrev vertexBase (n : ℕ) (i : Fin (n + 1)) : (t.obj ⦋0⦌).base →ₐ[k] (t.obj ⦋n⦌).base :=
  (t.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).base.hom

/-- Vertices of an edge. -/
theorem edge_vertexMap {m n : ℕ} (e : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (i : Fin (m + 1))
    (a : (t.obj ⦋0⦌).torsor.A) :
    (t.map e).map.toAlgHom (vertexMap t m i a) = vertexMap t n (e.toOrderHom i) a :=
  (DFunLike.congr_fun (congrArg (fun m : Hom (t.obj ⦋0⦌) (t.obj ⦋n⦌) => m.map.toAlgHom)
    (t.map_comp (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) e)) a).symm

/-- Vertices of the algebras of an edge. -/
theorem edge_vertexBase {m n : ℕ} (e : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (i : Fin (m + 1))
    (s : (t.obj ⦋0⦌).base) :
    (t.map e).base.hom (vertexBase t m i s) = vertexBase t n (e.toOrderHom i) s :=
  (DFunLike.congr_fun (congrArg (fun m : Hom (t.obj ⦋0⦌) (t.obj ⦋n⦌) => m.base.hom)
    (t.map_comp (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) e)) s).symm

variable {R : CommAlgCat.{u} k} (ε : R ⟶ (t.obj ⦋0⦌).base)

/-- The two vertices of the first algebra agree on `R`, hence all vertices do. -/
theorem vertexBase_agree (h : ∀ r, vertexBase t 1 0 (ε.hom r) = vertexBase t 1 1 (ε.hom r))
    (n : ℕ) (i j : Fin (n + 1)) (r : R) :
    vertexBase t n i (ε.hom r) = vertexBase t n j (ε.hom r) := by
  suffices ∀ i j : Fin (n + 1), i ≤ j →
      vertexBase t n i (ε.hom r) = vertexBase t n j (ε.hom r) from
    (le_total i j).elim (this i j) fun hji ↦ (this j i hji).symm
  intro i j hij
  have h₀ := edge_vertexBase t (SimplexCategory.mkOfLe i j hij) 0 (ε.hom r)
  have h₁ := edge_vertexBase t (SimplexCategory.mkOfLe i j hij) 1 (ε.hom r)
  exact h₀.symm.trans ((congrArg (t.map (SimplexCategory.mkOfLe i j hij)).base.hom (h r)).trans h₁)

/-- **Cosimplicial torsors over the conerve of an étale covering are pulled back from its
base.** -/
theorem exists_descendedTorsor (he : ε.hom.toRingHom.Etale)
    (hf : ε.hom.toRingHom.FaithfullyFlat)
    (hε : ∀ r, vertexBase t 1 0 (ε.hom r) = vertexBase t 1 1 (ε.hom r))
    (hu : ∀ (n : ℕ) (C : CommAlgCat.{u} k) (g : Fin (n + 1) → ((t.obj ⦋0⦌).base ⟶ C)),
      (∀ i j, ε ≫ g i = ε ≫ g j) → ∃! h : (t.obj ⦋n⦌).base ⟶ C,
        ∀ i, (t.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).base ≫ h = g i) :
    ∃ (a : LocallyTrivialTorsor k H) (j : a ⟶ t.obj ⦋0⦌) (q : a.base = R),
      j.base = eqToHom q ≫ ε ∧
        j ≫ t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
          j ≫ t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
  let S := (t.obj ⦋0⦌).base
  let T := (t.obj ⦋0⦌).torsor
  let A := T.A
  let _ : Algebra R S := ε.hom.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun x ↦ (ε.hom.commutes x).symm
  let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S A := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R A := .of_algebraMap_eq fun x ↦ by
    show _ = algebraMap S A (algebraMap R S (algebraMap k R x))
    rw [← IsScalarTower.algebraMap_apply k R S, ← IsScalarTower.algebraMap_apply k S A]
  have : Module.FaithfullyFlat R S := hf
  have hag := vertexBase_agree t ε hε
  -- maps out of the terms of the conerve
  have hext : ∀ (n : ℕ) {C : Type u} [CommRing C] [Algebra k C]
      (f f' : (t.obj ⦋n⦌).base →ₐ[k] C),
      (∀ i s, f (vertexBase t n i s) = f' (vertexBase t n i s)) → f = f' := by
    intro n C _ _ f f' hff'
    have := (hu n (CommAlgCat.of k C)
      (fun i ↦ (t.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).base ≫ CommAlgCat.ofHom f) fun i j ↦
      CommAlgCat.hom_ext (AlgHom.ext fun r ↦ congrArg f (hag n i j r))).unique
        (y₁ := CommAlgCat.ofHom f) (y₂ := CommAlgCat.ofHom f') (fun _ ↦ rfl)
        fun i ↦ CommAlgCat.hom_ext (AlgHom.ext fun s ↦ (hff' i s).symm)
    exact congrArg CommAlgCat.Hom.hom this
  have hdesc : ∀ (n : ℕ) {C : Type u} [CommRing C] [Algebra k C] [Algebra R C]
      [IsScalarTower k R C] (g : Fin (n + 1) → (S →ₐ[R] C)),
      ∃ f : (t.obj ⦋n⦌).base →ₐ[k] C, ∀ i s, f (vertexBase t n i s) = g i s := by
    intro n C _ _ _ _ g
    obtain ⟨f, hf', -⟩ := hu n (CommAlgCat.of k C)
      (fun i ↦ CommAlgCat.ofHom ((g i).restrictScalars k)) fun i j ↦
      CommAlgCat.hom_ext (AlgHom.ext fun r ↦
        ((g i).commutes r).trans ((g j).commutes r).symm)
    exact ⟨f.hom, fun i ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hf' i))⟩
  -- the descent datum
  let il : S →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeLeft
  let ir : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  let sA : S →ₐ[R] A := IsScalarTower.toAlgHom R S A
  obtain ⟨εD, hεD⟩ := hdesc 1 ![il, ir.comp sA]
  obtain ⟨h, ⟨hv, hD⟩, -⟩ := (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.existsUnique_algHom
    (ir.restrictScalars k) εD fun s ↦ (hεD 1 s).symm
  have hv' : ∀ a, h (vertexMap t 1 1 a) = ir a := DFunLike.congr_fun hv
  have hD' : ∀ d, h (algebraMap _ (t.obj ⦋1⦌).torsor.A d) = εD d := DFunLike.congr_fun hD
  let θ₀ : A →ₐ[k] S ⊗[R] A := h.comp (vertexMap t 1 0)
  have hθ₀ : ∀ s : S, θ₀ (algebraMap S A s) = s ⊗ₜ[R] (1 : A) := fun s ↦ by
    show h (vertexMap t 1 0 (algebraMap S A s)) = _
    rw [(t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).map.map_algebraMap, hD']
    exact hεD 0 s
  let θ : A →ₐ[S] S ⊗[R] A := { θ₀.toRingHom with commutes' := hθ₀ }
  have hθ : ∀ a, θ a = h (vertexMap t 1 0 a) := fun _ ↦ rfl
  -- the counit
  have hcounit : ∀ a, Algebra.TensorProduct.lift (Algebra.ofId S A) (AlgHom.id R A)
      (fun _ _ ↦ Commute.all _ _) (θ a) = a := by
    let μ : S ⊗[R] A →ₐ[S] A :=
      Algebra.TensorProduct.lift (Algebra.ofId S A) (AlgHom.id R A) fun _ _ ↦ Commute.all _ _
    have hμ : ∀ s a, μ (s ⊗ₜ a) = algebraMap S A s * a := fun s a ↦
      Algebra.TensorProduct.lift_tmul _ _ _ s a
    let σ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
    have hσa : ∀ i a, (t.map σ).map.toAlgHom (vertexMap t 1 i a) = a := fun i a ↦ by
      rw [edge_vertexMap, vertexMap, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _),
        t.map_id]
      rfl
    have hσs : ∀ i s, (t.map σ).base.hom (vertexBase t 1 i s) = s := fun i s ↦ by
      rw [edge_vertexBase, vertexBase, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _),
        t.map_id]
      rfl
    have key : (μ.restrictScalars k).comp h = (t.map σ).map.toAlgHom := by
      refine (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.algHom_ext (fun a ↦ ?_) fun d ↦ ?_
      · show μ (h (vertexMap t 1 1 a)) = _
        rw [hv', hσa]
        exact (hμ 1 a).trans (by rw [map_one, one_mul])
      · show μ (h _) = _
        rw [hD', (t.map σ).map.map_algebraMap]
        refine DFunLike.congr_fun (f := (μ.restrictScalars k).comp εD)
          (g := (IsScalarTower.toAlgHom k S A).comp (t.map σ).base.hom)
          (hext 1 _ _ fun i s ↦ ?_) d
        refine Eq.trans ?_ (congrArg (algebraMap S A) (hσs i s)).symm
        show μ (εD (vertexBase t 1 i s)) = algebraMap S A s
        rw [hεD]
        fin_cases i
        · exact (hμ s 1).trans (mul_one _)
        · exact (hμ 1 (sA s)).trans (by rw [map_one, one_mul]; rfl)
    intro a
    exact (DFunLike.congr_fun key (vertexMap t 1 0 a)).trans (hσa 0 a)
  -- the cocycle condition
  have hcocycle : ∀ a, Algebra.TensorProduct.map (AlgHom.id R S) (θ.restrictScalars R) (θ a) =
      Algebra.TensorProduct.map (AlgHom.id R S) ir (θ a) := by
    let jr : S ⊗[R] A →ₐ[R] S ⊗[R] (S ⊗[R] A) := Algebra.TensorProduct.includeRight
    let M₁ := Algebra.TensorProduct.map (AlgHom.id R S) (θ.restrictScalars R)
    let M₂ := Algebra.TensorProduct.map (AlgHom.id R S) ir
    obtain ⟨ε₂, hε₂⟩ := hdesc 2
      ![Algebra.TensorProduct.includeLeft, jr.comp il, jr.comp (ir.comp sA)]
    obtain ⟨G, ⟨hGv, hGD⟩, -⟩ := (t.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).map.existsUnique_algHom
      ((jr.comp ir).restrictScalars k) ε₂ fun s ↦ (hε₂ 2 s).symm
    have hGv' : ∀ a, G (vertexMap t 2 2 a) = jr (ir a) := DFunLike.congr_fun hGv
    have hGD' : ∀ d, G (algebraMap _ (t.obj ⦋2⦌).torsor.A d) = ε₂ d := DFunLike.congr_fun hGD
    -- compare two maps out of the first term
    have cmp : ∀ (F : S ⊗[R] A →ₐ[R] S ⊗[R] (S ⊗[R] A)) (e : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌),
        (∀ a, F (ir a) = G (vertexMap t 2 (e.toOrderHom 1) a)) →
        (∀ s, F (il s) = ε₂ (vertexBase t 2 (e.toOrderHom 0) s)) →
        ∀ a, F (θ a) = G (vertexMap t 2 (e.toOrderHom 0) a) := by
      intro F e h₁ h₀ a
      have key : (F.restrictScalars k).comp h = G.comp (t.map e).map.toAlgHom := by
        refine (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.algHom_ext (fun b ↦ ?_) fun d ↦ ?_
        · show F (h (vertexMap t 1 1 b)) = G ((t.map e).map.toAlgHom _)
          rw [hv', edge_vertexMap, h₁]
        · refine Eq.trans ?_ (congrArg G ((t.map e).map.map_algebraMap d)).symm
          show F (h _) = _
          rw [hD', hGD']
          refine DFunLike.congr_fun (f := (F.restrictScalars k).comp εD)
            (g := ε₂.comp (t.map e).base.hom) (hext 1 _ _ fun i s ↦ ?_) d
          refine Eq.trans ?_ (congrArg ε₂ (edge_vertexBase t e i s)).symm
          show F (εD (vertexBase t 1 i s)) = _
          rw [hεD]
          fin_cases i
          · exact h₀ s
          · show F (ir (sA s)) = _
            rw [h₁, ← hGD', ← (t.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ _)).map.map_algebraMap]
            rfl
      exact (DFunLike.congr_fun key (vertexMap t 1 0 a)).trans
        (congrArg G (edge_vertexMap t e 0 a))
    have h₁₂ : ∀ a, jr (θ a) = G (vertexMap t 2 1 a) :=
      cmp jr (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)) (fun a ↦ (hGv' a).symm)
        fun s ↦ (hε₂ 1 s).symm
    intro a
    refine (cmp M₁ (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) (fun b ↦ ?_)
      (fun s ↦ ?_) a).trans (cmp M₂ (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide))
        (fun b ↦ ?_) (fun s ↦ ?_) a).symm
    · exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (h₁₂ b)
    · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [map_one, AlgHom.id_apply]
      exact (hε₂ 0 s).symm
    · exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (hGv' b).symm
    · refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [map_one, AlgHom.id_apply]
      exact (hε₂ 0 s).symm
  -- the datum commutes with the action
  have hR : T.coaction.IsInvariantOver R := T.isTorsor.isInvariantOver_of_tower (R := R)
  let hS := isAlgebraCoaction_trivialAlgebra (k := k) (H := H) (A := S)
  let Q := hS.relTensor (R := R) (fun _ ↦ rfl) T.isAlgebraCoaction hR
  have hQ : Q.IsAlgebraCoaction := IsAlgebraCoaction.isAlgebraCoaction_relTensor _ _ _ _
  have hil : ∀ s, Q.coact (il s) = il s ⊗ₜ[k] (1 : H) := fun s ↦
    ((hS.isEquivariant_relIncludeLeft (R := R) (fun _ ↦ rfl) T.isAlgebraCoaction
      hR).map_mem_invariants (m := s) rfl : _)
  have hir : ∀ a, Q.coact (ir a) = LinearMap.rTensor H (ir.toLinearMap.restrictScalars k)
      (T.coaction.coact a) := fun a ↦
    ((hS.isEquivariant_relIncludeRight (R := R) (fun _ ↦ rfl) T.isAlgebraCoaction hR).apply a).symm
  have hequiv : T.coaction.IsEquivariant Q (θ.restrictScalars k).toLinearMap := by
    have key : (Algebra.TensorProduct.map h (AlgHom.id k H)).comp
        (t.obj ⦋1⦌).torsor.isAlgebraCoaction.algHom = hQ.algHom.comp h := by
      refine (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.algHom_ext (fun a ↦ ?_) fun d ↦ ?_
      · show Algebra.TensorProduct.map h (AlgHom.id k H)
          ((t.obj ⦋1⦌).torsor.coaction.coact (vertexMap t 1 1 a)) = Q.coact (h (vertexMap t 1 1 a))
        rw [hv', hir, ← AlgHom.toLinearMap_apply (vertexMap t 1 1),
          ← (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.isEquivariant.apply]
        show LinearMap.rTensor H h.toLinearMap (LinearMap.rTensor H _ _) = _
        rw [← LinearMap.rTensor_comp_apply]
        exact congrArg (fun l ↦ LinearMap.rTensor H l (T.coaction.coact a))
          (LinearMap.ext fun b ↦ hv' b)
      · show Algebra.TensorProduct.map h (AlgHom.id k H)
          ((t.obj ⦋1⦌).torsor.coaction.coact (algebraMap _ _ d)) = Q.coact (h _)
        rw [(t.obj ⦋1⦌).torsor.isTorsor.isInvariantOver d]
        show Algebra.TensorProduct.map h (AlgHom.id k H) (_ ⊗ₜ[k] (1 : H)) = _
        rw [Algebra.TensorProduct.map_tmul, hD', map_one]
        refine DFunLike.congr_fun (f := Algebra.TensorProduct.includeLeft.comp εD)
          (g := hQ.algHom.comp εD) (hext 1 _ _ fun i s ↦ ?_) d
        show εD _ ⊗ₜ[k] (1 : H) = Q.coact (εD _)
        rw [hεD]
        fin_cases i
        · exact (hil s).symm
        · show ir (sA s) ⊗ₜ[k] (1 : H) = Q.coact (ir (sA s))
          rw [hir, show T.coaction.coact (sA s) = sA s ⊗ₜ[k] (1 : H) from
            T.isTorsor.isInvariantOver s]
          rfl
    refine LinearMap.ext fun a ↦ ?_
    refine Eq.trans ?_ (DFunLike.congr_fun key (vertexMap t 1 0 a))
    show LinearMap.rTensor H (θ.restrictScalars k).toLinearMap (T.coaction.coact a) =
      LinearMap.rTensor H h.toLinearMap ((t.obj ⦋1⦌).torsor.coaction.coact (vertexMap t 1 0 a))
    rw [← AlgHom.toLinearMap_apply (vertexMap t 1 0),
      ← (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).map.isEquivariant.apply,
      ← LinearMap.rTensor_comp_apply]
    rfl
  obtain ⟨P, hP, hPt, hincl⟩ := T.isTorsor.exists_descended ⟨hcounit, hcocycle⟩ hequiv
  let U : AffineTorsor k H R :=
    { A := Algebra.descended θ
      coaction := P
      isAlgebraCoaction := hP
      isTorsor := hPt }
  let j : AffineTorsor.Hom ε.hom U T :=
    ⟨(Algebra.descended θ).val.restrictScalars k, hincl, fun _ ↦ rfl⟩
  have hU : U.IsLocallyTrivial := by
    obtain ⟨S', _, _, f, hf₁, hf₂, V, ⟨w⟩, hV⟩ := (t.obj ⦋0⦌).isLocallyTrivial
    exact ⟨S', inferInstance, inferInstance, f.comp ε.hom,
      RingHom.Etale.stableUnderComposition _ _ he hf₁,
      RingHom.FaithfullyFlat.stableUnderComposition _ _ hf hf₂, V,
      ⟨w.comp j fun _ ↦ rfl⟩, hV⟩
  -- a left inverse of the map to the tensor product
  let _ : Algebra R (t.obj ⦋1⦌).torsor.A :=
    ((algebraMap (t.obj ⦋1⦌).base (t.obj ⦋1⦌).torsor.A).comp
      ((vertexBase t 1 0).toRingHom.comp ε.hom.toRingHom)).toAlgebra
  let l : S →ₐ[R] (t.obj ⦋1⦌).torsor.A :=
    { (algebraMap (t.obj ⦋1⦌).base (t.obj ⦋1⦌).torsor.A).comp (vertexBase t 1 0).toRingHom with
      commutes' := fun _ ↦ rfl }
  let r : A →ₐ[R] (t.obj ⦋1⦌).torsor.A :=
    { (vertexMap t 1 1).toRingHom with
      commutes' := fun x ↦ by
        show vertexMap t 1 1 (algebraMap S A (ε.hom x)) = _
        rw [(t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.map_algebraMap]
        exact congrArg _ (hε x).symm }
  let Ψ := Algebra.TensorProduct.lift l r fun _ _ ↦ Commute.all _ _
  have hΨ : ∀ x, Ψ (h x) = x := by
    have : IsScalarTower k R (t.obj ⦋1⦌).torsor.A := .of_algebraMap_eq fun x ↦ by
      show _ = algebraMap (t.obj ⦋1⦌).base _ (vertexBase t 1 0 (ε.hom (algebraMap k R x)))
      rw [ε.hom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    have hΨt : ∀ s a, Ψ (s ⊗ₜ a) = l s * r a := fun s a ↦
      Algebra.TensorProduct.lift_tmul _ _ _ s a
    refine DFunLike.congr_fun (f := (Ψ.restrictScalars k).comp h) (g := AlgHom.id k _) ?_
    refine (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.algHom_ext (fun a ↦ ?_) fun d ↦ ?_
    · show Ψ (h (vertexMap t 1 1 a)) = vertexMap t 1 1 a
      rw [hv']
      exact (hΨt 1 a).trans (by rw [map_one, one_mul]; rfl)
    · show Ψ (h _) = _
      rw [hD']
      refine DFunLike.congr_fun (f := (Ψ.restrictScalars k).comp εD)
        (g := IsScalarTower.toAlgHom k (t.obj ⦋1⦌).base (t.obj ⦋1⦌).torsor.A)
        (hext 1 _ _ fun i s ↦ ?_) d
      show Ψ (εD _) = algebraMap _ _ (vertexBase t 1 i s)
      rw [hεD]
      fin_cases i
      · exact (hΨt s 1).trans (by rw [map_one, mul_one]; rfl)
      · refine (hΨt 1 (sA s)).trans ?_
        rw [map_one, one_mul]
        exact (t.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).map.map_algebraMap s
  refine ⟨⟨R, U, hU⟩, ⟨ε, j⟩, rfl, (Category.id_comp ε).symm,
    Hom.ext (CommAlgCat.hom_ext (AlgHom.ext hε)) (AlgHom.ext fun b ↦ ?_)⟩
  have hb : θ (b : A) = ir (b : A) := Algebra.mem_descended.1 b.2
  show vertexMap t 1 0 (b : A) = vertexMap t 1 1 (b : A)
  refine (hΨ _).symm.trans ((congrArg Ψ ?_).trans (hΨ _))
  rw [hv']
  exact hb

end SatakeTheory.RankOne.DerivedGeometry.LocallyTrivialTorsor
