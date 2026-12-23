import Canon.Lemmas.StatementNotions.EtaleCohomology.PushAcyclic

/-!
# Classes of the cocycles of a resolution

The extension that belongs to a cocycle of a resolution is additive in the cocycle, natural in the
resolution and compatible with exact functors. If the objects of the resolution have no higher
extensions, then it is zero only for the coboundaries.

## Main definitions

* `EtaleCohomology.RightResolution.ofIso`: resolutions of isomorphic objects.

## Main results

* `EtaleCohomology.RightResolution.cocycleClass_add`
* `EtaleCohomology.RightResolution.exists_comp_d_eq`: cocycles with class zero are coboundaries.
* `EtaleCohomology.RightResolution.cocycleClass_comp`: maps of resolutions.
* `EtaleCohomology.RightResolution.mapExactFunctor_cocycleClass`: exact functors.
-/

universe w w'

open CategoryTheory Limits Abelian

noncomputable section

namespace StatementNotions.EtaleCohomology.RightResolution

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {L L' P : C} {K : RightResolution L}
  {n : ℕ}

/-- The class of a sum of cocycles. -/
theorem cocycleClass_add {z z' : P ⟶ K.X n} (hz : z ≫ K.d n = 0) (hz' : z' ≫ K.d n = 0) :
    cocycleClass n K (z + z') (by rw [Preadditive.add_comp, hz, hz', add_zero]) =
      cocycleClass n K z hz + cocycleClass n K z' hz' := by
  induction n generalizing L with
  | zero =>
    refine ((cocycleClass_zero_eq_iff K _ (K.exact_ι.lift z hz + K.exact_ι.lift z' hz')).2 ?_).trans
      (Ext.mk₀_add ..)
    rw [Preadditive.add_comp, K.exact_ι.lift_f, K.exact_ι.lift_f]
  | succ n ih =>
    exact (congrArg (fun t ↦ Ext.comp t K.shortExact_head.extClass rfl)
      (ih (K := K.tail) hz hz')).trans (Ext.add_comp ..)

theorem cocycleClass_zsmul {z : P ⟶ K.X n} (hz : z ≫ K.d n = 0) (m : ℤ) :
    cocycleClass n K (m • z) (by rw [Preadditive.zsmul_comp, hz, smul_zero]) =
      m • cocycleClass n K z hz := by
  let f : (Preadditive.rightComp P (K.d n)).ker →+ Ext P L n :=
    .mk' (fun z ↦ cocycleClass n K z.1 z.2) fun z z' ↦
      cocycleClass_add (AddMonoidHom.mem_ker.1 z.2) (AddMonoidHom.mem_ker.1 z'.2)
  exact map_zsmul f m ⟨z, hz⟩

/-- A cocycle with class zero is a coboundary, if the objects of the resolution have no higher
extensions. -/
theorem exists_comp_d_eq (hP : ∀ (m n : ℕ) (x : Ext P (K.X m) (n + 1)), x = 0)
    {z : P ⟶ K.X (n + 1)} {hz : z ≫ K.d (n + 1) = 0} (h : cocycleClass (n + 1) K z hz = 0) :
    ∃ y, y ≫ K.d n = z := by
  induction n generalizing L with
  | zero =>
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ P K.shortExact_head (cocycleClass 0 K.tail z hz)
      rfl h
    obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have h₁ := (cocycleClass_zero_eq_iff K.tail hz _).1 (hx.symm.trans (Ext.mk₀_comp_mk₀ ..))
    exact ⟨y, (congrArg (y ≫ ·) (kernel.lift_ι (K.d 1) (K.d 0) (K.d_d 0))).symm.trans
      ((Category.assoc ..).symm.trans h₁)⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ P K.shortExact_head
      (cocycleClass (n + 1) K.tail z hz) rfl h
    refine ih (K := K.tail) (fun m ↦ hP (m + 1)) (hx.symm.trans ?_)
    rw [hP 0 n x, Ext.zero_comp]

/-- Maps of resolutions take classes of cocycles to classes of cocycles. -/
theorem cocycleClass_comp {K' : RightResolution L'} {g : L ⟶ L'} (f : ∀ n, K.X n ⟶ K'.X n)
    (hf : ∀ n, f n ≫ K'.d n = K.d n ≫ f (n + 1)) (hι : K.ι ≫ f 0 = g ≫ K'.ι) {z : P ⟶ K.X n}
    (hz : z ≫ K.d n = 0) : (cocycleClass n K z hz).comp (Ext.mk₀ g) (add_zero n) =
      cocycleClass n K' (z ≫ f n) (by rw [Category.assoc, hf, reassoc_of% hz, zero_comp]) := by
  induction n generalizing L L' with
  | zero =>
    refine (Ext.mk₀_comp_mk₀ ..).trans ((cocycleClass_zero_eq_iff K' _ _).2 ?_).symm
    rw [Category.assoc, ← hι, ← Category.assoc, K.exact_ι.lift_f]
  | succ n ih =>
    let h : kernel (K.d 1) ⟶ kernel (K'.d 1) := kernel.map _ _ (f 1) (f 2) (hf 1).symm
    have hh : h ≫ kernel.ι _ = kernel.ι _ ≫ f 1 := kernel.lift_ι ..
    let φ : K.head ⟶ K'.head :=
      { τ₁ := g
        τ₂ := f 0
        τ₃ := h
        comm₁₂ := hι.symm
        comm₂₃ := by
          rw [← cancel_mono (kernel.ι _), Category.assoc, Category.assoc, hh, kernel.lift_ι,
            kernel.lift_ι_assoc, hf 0] }
    have h₁ : K.shortExact_head.extClass.comp (Ext.mk₀ g) (add_zero 1) =
        (Ext.mk₀ h).comp K'.shortExact_head.extClass (zero_add 1) :=
      K.shortExact_head.extClass_naturality K'.shortExact_head φ
    have h₂ := ih (K := K.tail) (K' := K'.tail) (g := h) (fun n ↦ f (n + 1)) (fun n ↦ hf (n + 1))
      hh.symm hz
    refine (Ext.comp_assoc _ _ _ rfl (add_zero 1) (by lia)).trans ?_
    rw [h₁]
    refine (Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by lia)).symm.trans ?_
    exact congrArg (fun t ↦ Ext.comp t K'.shortExact_head.extClass rfl) h₂

section Functor

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w'} D] (U : C ⥤ D) [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Exact functors preserve the classes of cocycles. -/
theorem mapExactFunctor_cocycleClass {z : P ⟶ K.X n} (hz : z ≫ K.d n = 0) :
    (cocycleClass n K z hz).mapExactFunctor U = cocycleClass n (K.map U) (U.map z)
      ((U.map_comp _ _).symm.trans ((congrArg _ hz).trans (U.map_zero _ _))) := by
  induction n generalizing L with
  | zero =>
    refine (Ext.mapExactFunctor_mk₀ ..).trans ((cocycleClass_zero_eq_iff (K.map U) _ _).2 ?_).symm
    exact (U.map_comp _ _).symm.trans (congrArg _ (K.exact_ι.lift_f ..))
  | succ n ih =>
    let K' := K.map U
    let g : U.obj (kernel (K.d 1)) ⟶ kernel (K'.d 1) := kernelComparison (K.d 1) U
    have hg : g ≫ kernel.ι _ = U.map (kernel.ι (K.d 1)) := kernelComparison_comp_ι ..
    have hg' : U.map K.head.g ≫ g = K'.head.g := (cancel_mono (kernel.ι (K'.d 1))).1 <|
      ((Category.assoc ..).trans (congrArg _ hg)).trans <| (U.map_comp _ _).symm.trans <|
        (congrArg U.map (kernel.lift_ι ..)).trans (kernel.lift_ι ..).symm
    let φ : K.head.map U ⟶ K'.head :=
      { τ₁ := 𝟙 (U.obj L)
        τ₂ := 𝟙 (U.obj (K.X 0))
        τ₃ := g
        comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
        comm₂₃ := (Category.id_comp _).trans hg'.symm }
    have hz' : U.map z ≫ U.map (K.d (n + 1)) = 0 := by rw [← U.map_comp, hz, U.map_zero]
    have h₁ : (K.shortExact_head.map_of_exact U).extClass.comp (Ext.mk₀ (𝟙 _)) (add_zero 1) =
        (Ext.mk₀ g).comp K'.shortExact_head.extClass (zero_add 1) :=
      (K.shortExact_head.map_of_exact U).extClass_naturality K'.shortExact_head φ
    have h₂ := cocycleClass_comp (K := K.tail.map U) (K' := K'.tail) (g := g) (fun n ↦ 𝟙 _)
      (fun n ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans hg.symm) hz'
    rw [Ext.comp_mk₀_id] at h₁
    refine (Ext.mapExactFunctor_comp ..).trans ?_
    rw [Ext.mapExactFunctor_extClass, h₁]
    refine (Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by lia)).symm.trans ?_
    refine congrArg (fun t ↦ Ext.comp t K'.shortExact_head.extClass rfl) ?_
    refine (congrArg (fun t ↦ Ext.comp t (Ext.mk₀ g) (add_zero n)) (ih (K := K.tail) hz)).trans ?_
    refine h₂.trans ?_
    congr 1
    exact Category.comp_id _

end Functor

/-- A resolution of an isomorphic object. -/
def ofIso {A : Type*} [Category* A] [Abelian A] {L L' : A} (K : RightResolution L) (e : L ≅ L') :
    RightResolution L' where
  X := K.X
  d := K.d
  ι := e.inv ≫ K.ι
  ι_d := by rw [Category.assoc, K.ι_d, comp_zero]
  d_d := K.d_d
  mono_ι := mono_comp _ _
  exact_ι := ShortComplex.exact_of_iso (ShortComplex.isoMk e (.refl (K.X 0)) (.refl (K.X 1))
    (by simp) (by simp)) K.exact_ι
  exact_d := K.exact_d

end StatementNotions.EtaleCohomology.RightResolution
