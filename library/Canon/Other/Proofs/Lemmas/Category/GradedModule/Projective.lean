import Canon.Other.Proofs.Lemmas.Category.GradedModule.Induction
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective finite graded modules

Among the graded modules that are finite over the ground ring, the epimorphisms are the surjective
maps, the modules of graded projectives are projective, and every projective object is the module
of a graded projective.

## Main statements

* `Canon.GradedLeftModule.surjective_of_epi`: epimorphisms are surjective.
* `Canon.GradedProjective.projective_toGradedModule`: modules of graded projectives are projective.
* `Canon.GradedProjective.exists_iso_toGradedModule_of_projective`: they are all of these.
-/

noncomputable section

open CategoryTheory Matrix

namespace Canon

universe u v

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}

namespace GradedLeftModule

variable {N N' : GradedLeftModule.{u} 𝒜}

lemma iSupIndep_piece (N : GradedLeftModule.{u} 𝒜) : iSupIndep N.piece :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (by convert N.isInternal)).1

lemma iSup_piece (N : GradedLeftModule.{u} 𝒜) : ⨆ n, N.piece n = ⊤ :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (by convert N.isInternal)).2

/-- The homogeneous component of an element, as a decomposition in two. -/
lemma exists_mem_piece_add (N : GradedLeftModule.{u} 𝒜) (n : ℤ) (y : N.carrier) :
    ∃ a ∈ N.piece n, ∃ b ∈ ⨆ (j) (_ : j ≠ n), N.piece j, a + b = y := by
  classical
  refine Submodule.mem_sup.1 ?_
  rw [← iSup_split_single N.piece n, N.iSup_piece]
  trivial

/-- A map keeps the sum of the pieces of the other degrees. -/
lemma map_mem_iSup_ne (g : N ⟶ N') (n : ℤ) {y : N.carrier}
    (hy : y ∈ ⨆ (j) (_ : j ≠ n), N.piece j) :
    g.toLinearMap y ∈ ⨆ (j) (_ : j ≠ n), N'.piece j := by
  have hle : (⨆ (j) (_ : j ≠ n), N.piece j) ≤
      (⨆ (j) (_ : j ≠ n), N'.piece j).comap (g.toLinearMap.restrictScalars k) :=
    iSup₂_le fun j hj z hz =>
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (g.map_mem hz))
  exact hle hy

/-- An element of a degree in the image is the image of an element of that degree. -/
lemma exists_mem_piece_map_eq (g : N ⟶ N') {n : ℤ} {a b : N'.carrier} (ha : a ∈ N'.piece n)
    (hb : b ∈ ⨆ (j) (_ : j ≠ n), N'.piece j) (h : a + b ∈ LinearMap.range g.toLinearMap) :
    ∃ y ∈ N.piece n, g.toLinearMap y = a := by
  classical
  obtain ⟨y, hy⟩ := h
  obtain ⟨a', ha', b', hb', rfl⟩ := N.exists_mem_piece_add n y
  rw [map_add] at hy
  refine ⟨a', ha', sub_eq_zero.1 ?_⟩
  have hd : g.toLinearMap a' - a = b - g.toLinearMap b' :=
    sub_eq_sub_iff_add_eq_add.2 (hy.trans (add_comm a b))
  exact Submodule.disjoint_def.1 (N'.iSupIndep_piece n) _
    (sub_mem (g.map_mem ha') ha) (hd ▸ sub_mem hb (map_mem_iSup_ne g n hb'))

/-- The images of the pieces in the cokernel of a map. -/
def cokernelPiece (g : N ⟶ N') (n : ℤ) :
    Submodule k (N'.carrier ⧸ LinearMap.range g.toLinearMap) :=
  (N'.piece n).map ((LinearMap.range g.toLinearMap).mkQ.restrictScalars k)

lemma iSupIndep_cokernelPiece (g : N ⟶ N') : iSupIndep (cokernelPiece g) := by
  refine iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hn hne => ?_
  simp only [cokernelPiece, ← Submodule.map_iSup] at hne
  obtain ⟨a, ha, rfl⟩ := hn
  obtain ⟨b, hb, he⟩ := hne
  have hab : a + -b ∈ LinearMap.range g.toLinearMap := by
    rw [← sub_eq_add_neg]
    exact (Submodule.Quotient.eq _).1 he.symm
  obtain ⟨y, -, hy⟩ := exists_mem_piece_map_eq g ha (neg_mem hb) hab
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hy⟩

lemma iSup_cokernelPiece (g : N ⟶ N') : ⨆ n, cokernelPiece g n = ⊤ := by
  have hf : Function.Surjective ((LinearMap.range g.toLinearMap).mkQ.restrictScalars k) := by
    rw [LinearMap.coe_restrictScalars]
    exact Submodule.mkQ_surjective (LinearMap.range g.toLinearMap)
  unfold cokernelPiece
  generalize (LinearMap.range g.toLinearMap).mkQ.restrictScalars k = f at hf ⊢
  exact (Submodule.map_iSup f N'.piece).symm.trans
    ((congrArg _ N'.iSup_piece).trans (f.range_eq_map.symm.trans (LinearMap.range_eq_top.2 hf)))

/-- The cokernel of a map, graded by the images of the pieces. -/
def cokernel (g : N ⟶ N') : GradedLeftModule.{u} 𝒜 where
  carrier := N'.carrier ⧸ LinearMap.range g.toLinearMap
  piece := cokernelPiece g
  isInternal := by
    convert DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_cokernelPiece g) (iSup_cokernelPiece g)
  smul_mem := by
    rintro i j a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, N'.smul_mem ha hx, rfl⟩

/-- The projection onto the cokernel. -/
def cokernelπ (g : N ⟶ N') : N' ⟶ cokernel g :=
  ⟨(LinearMap.range g.toLinearMap).mkQ, fun hx => ⟨_, hx, rfl⟩⟩

lemma comp_cokernelπ (g : N ⟶ N') : g ≫ cokernelπ g = 0 :=
  hom_ext <| LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

lemma finiteDimensional_cokernel (g : N ⟶ N') [Module.Finite k N'.carrier] :
    finiteDimensional 𝒜 (cokernel g) := by
  refine Module.Finite.of_surjective ((cokernelπ g).toLinearMap.restrictScalars k) ?_
  rw [LinearMap.coe_restrictScalars]
  exact Submodule.mkQ_surjective (LinearMap.range g.toLinearMap)

/-- An epimorphism of finite graded modules is surjective. -/
theorem surjective_of_epi {N N' : (finiteDimensional.{u} 𝒜).FullSubcategory} (g : N ⟶ N')
    [Epi g] : Function.Surjective g.hom.toLinearMap := by
  have : Module.Finite k N'.obj.carrier := N'.property
  let Q : (finiteDimensional.{u} 𝒜).FullSubcategory :=
    ⟨cokernel g.hom, finiteDimensional_cokernel g.hom⟩
  let c : N' ⟶ Q := ObjectProperty.homMk (cokernelπ g.hom)
  let z : N' ⟶ Q := ObjectProperty.homMk 0
  have h : c = z := (cancel_epi g).1 <| ObjectProperty.hom_ext _
    ((comp_cokernelπ g.hom).trans (Limits.comp_zero (f := g.hom)).symm)
  intro x
  exact (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun f : N' ⟶ Q => f.hom.toLinearMap x) h)

/-- A finite graded module has a finite spanning family of homogeneous elements. -/
lemma exists_homogeneous_spanning (N : GradedLeftModule.{u} 𝒜) [Module.Finite k N.carrier] :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (x : Fin m → N.carrier),
      (∀ i, x i ∈ N.piece (deg i)) ∧ Submodule.span k (Set.range x) = ⊤ := by
  classical
  have htop : Submodule.span k (⋃ n, (N.piece n : Set N.carrier)) = ⊤ := by
    rw [Submodule.span_iUnion]
    simp [N.iSup_piece]
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top (R := k) (M := N.carrier))
  choose! T hT hmem using fun y (_ : y ∈ t) => Submodule.mem_span_finite_of_mem_span
    (show y ∈ Submodule.span k (⋃ n, (N.piece n : Set N.carrier)) by rw [htop]; trivial)
  let S : Finset N.carrier := t.biUnion T
  have hS : ∀ y ∈ S, ∃ n, y ∈ N.piece n := fun y hy => by
    obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hy
    simpa using hT z hz hyz
  refine ⟨S.card, fun i => (hS _ (S.equivFin.symm i).2).choose, fun i => (S.equivFin.symm i).1,
    fun i => (hS _ (S.equivFin.symm i).2).choose_spec, eq_top_iff.2 (ht ▸ Submodule.span_le.2 ?_)⟩
  intro y hy
  refine Submodule.span_mono ?_ (hmem y hy)
  intro z hz
  exact ⟨S.equivFin ⟨z, Finset.mem_biUnion.2 ⟨y, hy, hz⟩⟩, by simp⟩

end GradedLeftModule

namespace GradedProjective

open GradedLeftModule

variable [SetLike.GradedMonoid 𝒜]

/-- The module of a graded projective is projective among the finite graded modules. -/
theorem projective_toGradedModule (X : GradedProjective 𝒜) (h : DirectSum.IsInternal 𝒜)
    (hX : finiteDimensional 𝒜 (X.toGradedModule h)) :
    Projective (⟨X.toGradedModule h, hX⟩ : (finiteDimensional.{u} 𝒜).FullSubcategory) where
  factors {E N} f e _ := by
    let v := X.homEquivFixed h N.obj f.hom
    have hw : ∀ i, ∃ w ∈ E.obj.piece (X.deg i), e.hom.toLinearMap w = v.1 i := fun i =>
      exists_mem_piece_map_eq e.hom (v.2 i).1 (zero_mem _)
        (by simpa using surjective_of_epi e (v.1 i))
    choose w hwm hwe using hw
    let u : X.fixedVectors E.obj := ⟨fun i => ∑ l, X.idem i l • w l, fun i =>
      ⟨sum_mem fun l _ => by simpa using E.obj.smul_mem (X.idem_mem i l) (hwm l), by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, X.idem_mul_idem]⟩⟩
    refine ⟨ObjectProperty.homMk (X.ofFixed h u), ObjectProperty.hom_ext _ ?_⟩
    refine (X.homEquivFixed h N.obj).injective (Subtype.ext (funext fun i => ?_))
    show e.hom.toLinearMap (((X.homEquivFixed h E.obj) ((X.homEquivFixed h E.obj).symm u)).1 i) =
      v.1 i
    rw [LinearEquiv.apply_symm_apply]
    simp only [u, map_sum, map_smul, hwe]
    exact (v.2 i).2

/-- A projective object among the finite graded modules is the module of a graded projective. -/
theorem exists_iso_toGradedModule_of_projective [IsNoetherianRing k] [Module.Finite k A]
    (h : DirectSum.IsInternal 𝒜) (N : (finiteDimensional.{u} 𝒜).FullSubcategory) [Projective N] :
    ∃ Z : GradedProjective 𝒜, Nonempty (N.obj ≅ Z.toGradedModule h) := by
  classical
  have : Module.Finite k N.obj.carrier := N.property
  obtain ⟨m, deg, x, hx, hspan⟩ := N.obj.exists_homogeneous_spanning
  let X : GradedProjective 𝒜 :=
    { index := Fin m
      deg := deg
      idem := 1
      idem_mem := fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · rw [Matrix.one_apply_eq, sub_self]; exact SetLike.GradedOne.one_mem
        · rw [Matrix.one_apply_ne hij]; exact zero_mem _
      idem_mul_idem := one_mul 1 }
  let p' : X.fixedVectors N.obj := ⟨x, fun i =>
    ⟨hx i, by simp [X, Matrix.one_apply, ite_smul]⟩⟩
  let X' : (finiteDimensional.{u} 𝒜).FullSubcategory :=
    ⟨X.toGradedModule h, finiteDimensional_toGradedModule X h⟩
  let p : X' ⟶ N := ObjectProperty.homMk (X.ofFixed h p')
  have hp : ∀ r : X.rowModule, (X.ofFixed h p').toLinearMap r = ∑ i, r.1 i • x i := fun _ => rfl
  have : Epi p := by
    refine ⟨fun {M} a b hab => ObjectProperty.hom_ext _ (GradedLeftModule.hom_ext ?_)⟩
    refine LinearMap.restrictScalars_injective k (LinearMap.ext_on hspan ?_)
    rintro _ ⟨i, rfl⟩
    have hr := congrArg (fun f : X' ⟶ M => f.hom.toLinearMap (X.row i)) hab
    have hi : (X.ofFixed h p').toLinearMap (X.row i) = x i := (p'.2 i).2
    simp only [p] at hr
    show a.hom.toLinearMap (x i) = b.hom.toLinearMap (x i)
    rw [← hi]
    exact hr
  obtain ⟨σ, hσ⟩ := Projective.factors (𝟙 N) p
  have hσ' : ∀ y, ∑ l, (σ.hom.toLinearMap y).1 l • x l = y := fun y =>
    congrArg (fun f : N ⟶ N => f.hom.toLinearMap y) hσ
  let s : N.obj.carrier →ₗ[A] X.rowModule := σ.hom.toLinearMap
  have hfix : ∀ y, (s y).1 ᵥ* Matrix.of (fun i j => (s (x i)).1 j) = (s y).1 := fun y => by
    conv_rhs => rw [← hσ' y]
    funext j
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    simp only [s, vecMul, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ =>
      (congrArg (fun r : X.rowModule => r.1 j) (s.map_smul _ (x l))).symm
  let Z : GradedProjective 𝒜 :=
    { index := Fin m
      deg := deg
      idem := Matrix.of fun i j => (s (x i)).1 j
      idem_mem := fun i j => σ.hom.map_mem (hx i) j trivial
      idem_mul_idem := Matrix.ext fun i j => congrFun (hfix (x i)) j }
  refine ⟨Z, ⟨?_⟩⟩
  refine
    { hom := ⟨{ toFun := fun y => ⟨(s y).1, hfix y⟩
                map_add' := fun y y' => Subtype.ext (congrArg Subtype.val (map_add s y y') :)
                map_smul' := fun a y => Subtype.ext (congrArg Subtype.val (map_smul s a y) :) },
        fun hy => σ.hom.map_mem hy⟩
      inv := Z.ofFixed h ⟨x, fun i => ⟨hx i, hσ' (x i)⟩⟩
      hom_inv_id := GradedLeftModule.hom_ext (LinearMap.ext hσ')
      inv_hom_id := GradedLeftModule.hom_ext (LinearMap.ext fun r => Subtype.ext ?_) }
  show (s (∑ i, r.1 i • x i)).1 = r.1
  conv_rhs => rw [← show r.1 ᵥ* Z.idem = r.1 from r.2]
  funext j
  simp [Z, vecMul, dotProduct, map_sum, Finset.sum_apply]

end GradedProjective

end Canon

end
