import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers

/-!
# First-order deformations of members of a family

A derivation of the algebra of a family of local systems gives first-order deformations of its
members, which are families over dual numbers.  Their classes are those of the extension of the
structure sheaf of a member by itself.

## Main results

* `SatakeTheory.IsResolvedLift.hasZeroClass_jetSequence`: diagrams of points.
* `SatakeTheory.MainEquivalence.hasZeroJets_of_forall_deformation`: local systems.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry SSet DualNumber InfinityCat
  DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement Pretriangulated

noncomputable section

namespace SatakeTheory

attribute [local instance] DivisionRing.toRatAlgebra

section Triangles

/-- Vanishing of a map through another one. -/
theorem comp_map_eq_zero_of_eq {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D]
    {e : C ⥤ D} {X₁ X₂ X₃ X₄ : C} {u : X₁ ⟶ X₂} {w : X₂ ⟶ X₃} {v : X₃ ⟶ X₄} {d : X₁ ⟶ X₄}
    (h : d = u ≫ w ≫ v) {Z : D} {g : Z ⟶ e.obj X₁} (h₁ : (g ≫ e.map u) ≫ e.map w = 0) :
    g ≫ e.map d = 0 := by
  rw [h, e.map_comp, e.map_comp, ← Category.assoc, ← Category.assoc, h₁, zero_comp]

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive C'] [HasZeroObject C'] [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [Pretriangulated C'] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ]
  [F.IsTriangulated] {F' : C' ⥤ D} [F'.CommShift ℤ] [F'.IsTriangulated]

/-- The images of the connecting maps of triangles are determined by those of the first maps. -/
theorem exists_map_mor₃_eq {T : Triangle C} (hT : T ∈ distTriang C) {T' : Triangle C'}
    (hT' : T' ∈ distTriang C') (a : F'.obj T'.obj₁ ≅ F.obj T.obj₁)
    (b : F'.obj T'.obj₂ ≅ F.obj T.obj₂)
    (h : F'.map T'.mor₁ ≫ b.hom = a.hom ≫ F.map T.mor₁) :
    ∃ u v, F.map T.mor₃ = u ≫ F'.map T'.mor₃ ≫ v := by
  let t := isoTriangleOfIso₁₂ _ _ (F'.map_distinguished T' hT') (F.map_distinguished T hT) a b h
  let p : F.obj T.obj₃ ⟶ F'.obj T'.obj₃ := t.inv.hom₃
  let q : F'.obj T'.obj₃ ⟶ F.obj T.obj₃ := t.hom.hom₃
  let A : F'.obj (T'.obj₁⟦(1 : ℤ)⟧) ⟶ (F'.obj T'.obj₁)⟦(1 : ℤ)⟧ := (F'.commShiftIso 1).hom.app _
  let B : F.obj (T.obj₁⟦(1 : ℤ)⟧) ≅ (F.obj T.obj₁)⟦(1 : ℤ)⟧ := (F.commShiftIso 1).app _
  have h₁ : (F'.map T'.mor₃ ≫ A) ≫ (shiftFunctor D (1 : ℤ)).map a.hom =
    q ≫ F.map T.mor₃ ≫ B.hom := t.hom.comm₃
  have h₂ : p ≫ q = 𝟙 _ := congrArg TriangleMorphism.hom₃ t.inv_hom_id
  refine ⟨p, A ≫ (shiftFunctor D (1 : ℤ)).map a.hom ≫ B.inv, ?_⟩
  rw [← Category.assoc (F'.map _), ← Category.assoc (F'.map _ ≫ _), h₁, Category.assoc,
    Category.assoc, B.hom_inv_id, Category.comp_id, ← Category.assoc, h₂, Category.id_comp]

/-- The images of the classes of extensions in a category with two functors to triangulated
categories. -/
theorem exists_map_connecting_eq_of_iso {M M' : Type*} [Category* M] [Category* M'] {Φ : M ⥤ C}
    {Φ' : M' ⥤ C'} {R : M' ⥤ M} {H : C' ⥤ C} (c : Φ' ⋙ H ≅ R ⋙ Φ) (r : F' ≅ H ⋙ F) {X Y Z : M'}
    {f : X ⟶ Y} {g : Y ⟶ Z} {d} (hd : Triangle.mk (Φ'.map f) (Φ'.map g) d ∈ distTriang C')
    {X' Y' Z' : M} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {d'}
    (hd' : Triangle.mk (Φ.map f') (Φ.map g') d' ∈ distTriang C) (a : R.obj X ≅ X')
    (b : R.obj Y ≅ Y') (hab : R.map f ≫ b.hom = a.hom ≫ f') :
    ∃ u v, F.map d' = u ≫ F'.map d ≫ v := by
  refine exists_map_mor₃_eq hd' hd (r.app _ ≪≫ F.mapIso (c.app X ≪≫ Φ.mapIso a))
    (r.app _ ≪≫ F.mapIso (c.app Y ≪≫ Φ.mapIso b)) ?_
  have h₁ : H.map (Φ'.map f) ≫ c.hom.app Y = c.hom.app X ≫ Φ.map (R.map f) := c.hom.naturality f
  have h₂ : F'.map (Φ'.map f) ≫ r.hom.app _ = r.hom.app _ ≫ F.map (H.map (Φ'.map f)) :=
    r.hom.naturality _
  have h₃ : H.map (Φ'.map f) ≫ c.hom.app Y ≫ Φ.map b.hom =
      (c.hom.app X ≫ Φ.map a.hom) ≫ Φ.map f' := by
    rw [← Category.assoc, h₁, Category.assoc, ← Φ.map_comp, hab, Φ.map_comp, Category.assoc]
  change F'.map (Φ'.map f) ≫ r.hom.app _ ≫ F.map (c.hom.app Y ≫ Φ.map b.hom) =
    (r.hom.app _ ≫ F.map (c.hom.app X ≫ Φ.map a.hom)) ≫ F.map (Φ.map f')
  rw [← Category.assoc, h₂, Category.assoc, Category.assoc]
  exact congrArg (r.hom.app _ ≫ ·) ((F.map_comp _ _).symm.trans
    ((congrArg F.map h₃).trans (F.map_comp _ _)))

end Triangles

namespace IsResolvedLift

open SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s)

include h

/-- Direct images from a member of a diagram are exact. -/
theorem exists_isTriangulated {j : J} {G : _ ⥤ _} (adj : h.value j ⊣ G) :
    ∃ _ : G.CommShift ℤ, G.IsTriangulated := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory _) (preservesSmallColimits_pointValue (h.algebra_app j))
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨inferInstance, adj.isTriangulated_rightAdjoint⟩

variable {i j : J} (m : i ⟶ j)
  {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i))) ⥤
    StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value i ⊣ G)

include m adj

/-- The class of an extension of modules over the target of an arrow. -/
theorem exists_map_connecting_eq
    {G' : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj j))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj' : h.value j ⊣ G')
    {T : ShortComplex (ModuleCat.{u} (D.obj j))} {d'}
    (hd' : Triangle.mk ((ordinaryModules _).map T.f) ((ordinaryModules _).map T.g) d' ∈
      distTriang _)
    {U : ShortComplex (ModuleCat.{u} (D.obj i))} {d}
    (hd : Triangle.mk ((ordinaryModules _).map U.f) ((ordinaryModules _).map U.g) d ∈ distTriang _)
    (a : (ModuleCat.restrictScalars (D.map m).hom.toRingHom).obj T.X₁ ≅ U.X₁)
    (b : (ModuleCat.restrictScalars (D.map m).hom.toRingHom).obj T.X₂ ≅ U.X₂)
    (hab : (ModuleCat.restrictScalars (D.map m).hom.toRingHom).map T.f ≫ b.hom = a.hom ≫ U.f) :
    ∃ u v, G.map d = u ≫ G'.map d' ≫ v := by
  obtain ⟨H, adjH, ⟨t⟩⟩ := h.exists_adjunction m adj
  obtain ⟨c⟩ := nonempty_restrict_ordinaryModules (D.map m) adjH
  obtain ⟨_, _⟩ := h.exists_isTriangulated adj
  obtain ⟨_, _⟩ := h.exists_isTriangulated adj'
  exact exists_map_connecting_eq_of_iso c (adj'.rightAdjointUniq t) hd' hd a b hab

/-- **The class of the deformation of a member along a derivation** is zero on the maps from an
object if the class of the algebra over dual numbers is. -/
theorem hasZeroClass_jetSequence {δ : Derivation k (D.obj i) (D.obj i)}
    {I : Ideal (D.obj i)} (φ : D.obj j ≃+* (D.obj i ⧸ I)[ε])
    (hφ : ∀ r, φ ((D.map m).hom r) = jetHom δ I r) {N : Ideal (D.obj j)}
    (hN : ∀ b, b ∈ N ↔ (φ b).fst = 0) {E : Type*} [Category* E] [Preadditive E] [HasShift E ℤ]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ E} {Z : E}
    (hZ : ∀ {G' : _ ⥤ _} (_ : h.value j ⊣ G'),
      HasZeroClass (ordinaryModules _) (idealSequence N) (G' ⋙ e) Z) :
    HasZeroClass (ordinaryModules _) (jetSequence δ I) (G ⋙ e) Z := by
  intro d hd n g
  obtain ⟨d', hd'⟩ := exists_triangle_ordinaryModules _ (shortExact_idealSequence N)
  obtain ⟨H, _, ⟨adj'⟩⟩ := h.exists_adjunction m adj
  have h₀ (x : N) : φ x = TrivSqZeroExt.inr (φ x).snd := TrivSqZeroExt.ext ((hN _).1 x.2) rfl
  let b : (ModuleCat.restrictScalars (D.map m).hom.toRingHom).obj (ModuleCat.of _ (D.obj j))
      ≃ₗ[D.obj i] jetModule δ I :=
    { φ.toAddEquiv with
      map_smul' := fun r x => (map_mul φ _ _).trans (congrArg (· * φ x) (hφ r)) }
  let a : (ModuleCat.restrictScalars (D.map m).hom.toRingHom).obj (ModuleCat.of _ N)
      ≃ₗ[D.obj i] D.obj i ⧸ I :=
    { toFun := fun x => (φ (N.subtype x)).snd
      map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add φ (N.subtype x) (N.subtype y))
      map_smul' := fun r x => (congrArg TrivSqZeroExt.snd (((map_mul φ ((D.map m).hom r)
        (N.subtype x)).trans (congrArg₂ (· * ·) (hφ r) (h₀ x))).trans
          ((jetInfinitesimal δ I).map_smul r (φ (N.subtype x)).snd).symm)).trans
            (TrivSqZeroExt.snd_inr _ _)
      invFun := fun x => ⟨φ.symm (TrivSqZeroExt.inr x),
        (hN _).2 ((congrArg _ (φ.apply_symm_apply _)).trans (TrivSqZeroExt.fst_inr _ _))⟩
      left_inv := fun x => Subtype.ext (φ.injective ((φ.apply_symm_apply _).trans (h₀ x).symm))
      right_inv := fun x => (congrArg _ (φ.apply_symm_apply _)).trans (TrivSqZeroExt.snd_inr _ _) }
  obtain ⟨u, v, huv⟩ := h.exists_map_connecting_eq m adj adj' hd' hd a.toModuleIso b.toModuleIso
    (ModuleCat.hom_ext (LinearMap.ext fun x => h₀ x))
  exact comp_map_eq_zero_of_eq huv (hZ adj' d' hd' n _)

end IsResolvedLift

namespace MainEquivalence

/-- Functions on a thickened point, moved along a derivation, as a map of algebras. -/
def jetAlgHom {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (δ : Derivation k R R)
    (I : Ideal R) : R →ₐ[k] (R ⧸ I)[ε] :=
  { jetHom δ I with
    commutes' := fun c => TrivSqZeroExt.ext (fst_jetHom δ I _) ((snd_jetHom δ I _).trans
      ((congrArg _ (δ.map_algebraMap c)).trans (map_zero _))) }

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Prestack k}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}
  {s : _} (h : IsResolvedLift (nerveMap (localSystemAlgebras X H)) f.left s)
  {E : Type*} [Category* E] [Preadditive E] [HasShift E ℤ]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ E) {Z : E}

include h in
/-- **Families over dual numbers suffice** for the vanishing of the classes of deformations. -/
theorem hasZeroJets_of_forall_deformation
    (hZ : ∀ {A A₀ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
      [IsNoetherianRing A₀.toBunPoint.algebra] (m : A ⟶ A₀)
      (σ : A₀.toBunPoint.algebra ⟶ A.toBunPoint.algebra) (_ : σ ≫ m.toBunHom.map = 𝟙 _)
      {t : A.toBunPoint.algebra} (_ : ∀ a, m.toBunHom.map.hom a = 0 ↔ ∃ b, a = b * t)
      (_ : ∀ b, b * t = 0 ↔ m.toBunHom.map.hom b = 0)
      {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k A.toBunPoint.algebra)) ⥤
        StableHomotopy (isStableCategory_qcoh Y)} (_ : h.value ⟨A, trivial⟩ ⊣ G),
      HasZeroClass (ordinaryModules A.toBunPoint.algebra)
        (idealSequence (RingHom.ker m.toBunHom.map.hom)) (G ⋙ e) Z)
    {C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [IsNoetherianRing C.toBunPoint.algebra]
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k C.toBunPoint.algebra)) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value ⟨C, trivial⟩ ⊣ G) :
    HasZeroJets k (ordinaryModules C.toBunPoint.algebra) (G ⋙ e) Z := by
  intro δ I
  obtain ⟨A, n, φ, hφ⟩ := exists_hom_of_algebra (A := C) (S := .of k (C.toBunPoint.algebra ⧸ I)[ε])
    (P := fun {S} g => ∃ φ : S ≃ₐ[k] (C.toBunPoint.algebra ⧸ I)[ε], ∀ r, φ (g.hom r) = jetHom δ I r)
    (g := CommAlgCat.ofHom (jetAlgHom δ I)) ⟨AlgEquiv.refl, fun _ => rfl⟩
  obtain ⟨A₀, m, φ₀, hφ₀⟩ := exists_hom_of_algebra (A := A) (S := .of k (C.toBunPoint.algebra ⧸ I))
    (P := fun {S} g => ∃ φ₀ : S ≃ₐ[k] C.toBunPoint.algebra ⧸ I, ∀ a, φ₀ (g.hom a) = (φ a).fst)
    (g := CommAlgCat.ofHom ((TrivSqZeroExt.fstHom k _ _).comp φ.toAlgHom))
    ⟨AlgEquiv.refl, fun _ => rfl⟩
  have := isNoetherianRing_of_ringEquiv (C.toBunPoint.algebra ⧸ I) φ₀.symm.toRingEquiv
  have hm (a : A.toBunPoint.algebra) : m.toBunHom.map.hom a = 0 ↔ (φ a).fst = 0 := by
    rw [← hφ₀, map_eq_zero_iff φ₀ φ₀.injective]
  have ht (b : A.toBunPoint.algebra) :
      φ (b * φ.symm (TrivSqZeroExt.inr 1)) = TrivSqZeroExt.inr (φ b).fst := by
    rw [map_mul, φ.apply_symm_apply]
    ext <;> simp
  exact h.hasZeroClass_jetSequence (i := ⟨C, trivial⟩) (j := ⟨A, trivial⟩)
    (ObjectProperty.homMk n) adj φ.toRingEquiv hφ (N := RingHom.ker m.toBunHom.map.hom) hm
      fun adj' => hZ m (CommAlgCat.ofHom (φ.symm.toAlgHom.comp
        ((TrivSqZeroExt.inlAlgHom k _ _).comp φ₀.toAlgHom)))
        (CommAlgCat.hom_ext (AlgHom.ext fun a => φ₀.injective ((hφ₀ _).trans
          ((congrArg _ (φ.apply_symm_apply _)).trans (TrivSqZeroExt.fst_inl _ _)))))
        (t := φ.symm (TrivSqZeroExt.inr 1))
        (fun a => (hm a).trans ⟨fun ha => ⟨φ.symm (TrivSqZeroExt.inl (φ a).snd), φ.injective
          ((TrivSqZeroExt.ext (ha.trans (TrivSqZeroExt.fst_inr _ _).symm)
            (by simp)).trans (ht _).symm)⟩, fun ⟨b, hb⟩ =>
              (congrArg (fun a => (φ a).fst) hb).trans ((congrArg _ (ht b)).trans
                (TrivSqZeroExt.fst_inr _ _))⟩)
        (fun b => Iff.trans ⟨fun hb => by
          simpa using congrArg TrivSqZeroExt.snd ((ht b).symm.trans (congrArg φ hb)), fun hb =>
            φ.injective ((ht b).trans (by simp [hb]))⟩ (hm b).symm) adj'

end MainEquivalence

end SatakeTheory
