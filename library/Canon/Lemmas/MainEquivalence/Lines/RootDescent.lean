import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.MainEquivalence.Lines.CoveredLines

/-!
# Square roots of lines descend

A square root of a line on a prestack, given naturally at the points of a smooth cover of a point,
comes from a square root at the point.

## Main result

* `SatakeTheory.MainEquivalence.exists_root_of_cover`
-/

universe u

open CategoryTheory DerivedGeometry TensorProduct

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k}

section Pairing

variable {A R : Type u} [CommRing A] [CommRing R] {φ : A →+* R} {N U W V : Type u}
  [AddCommGroup N] [Module A N] [AddCommGroup U] [Module A U] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] {m : N →ₛₗ[φ] W} {l : U →ₛₗ[φ] V} {s : N →ₗ[A] N →ₗ[A] U}
  {t : W →ₗ[R] W →ₗ[R] V} (h : ∀ x y, l (s x y) = t (m x) (m y))

include h

/-- A pairing is bijective over an algebra if its base change is. -/
theorem bijective_lTensor_pairing (hm : m.IsSemilinearBaseChange) (hl : l.IsSemilinearBaseChange)
    (ht : Function.Bijective (TensorProduct.lift t)) :
    letI := φ.toAlgebra
    Function.Bijective ((TensorProduct.lift s).lTensor R) := by
  let _ := φ.toAlgebra
  let _ : Module A W := Module.compHom W φ
  have : IsScalarTower A R W := .of_algebraMap_smul fun _ _ => rfl
  let _ : Module A V := Module.compHom V φ
  have : IsScalarTower A R V := .of_algebraMap_smul fun _ _ => rfl
  let m' : N →ₗ[A] W := { toFun := m, map_add' := map_add m, map_smul' := m.map_smulₛₗ }
  let l' : U →ₗ[A] V := { toFun := l, map_add' := map_add l, map_smul' := l.map_smulₛₗ }
  have hm' : IsBaseChange R m' := hm
  have hl' : IsBaseChange R l' := hl
  have key (u : R ⊗[A] (N ⊗[A] N)) : hl'.equiv ((TensorProduct.lift s).lTensor R u) =
      TensorProduct.lift t (TensorProduct.congr hm'.equiv hm'.equiv
        (AlgebraTensorModule.distribBaseChange A R N N u)) := by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r w =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul x y => simp [IsBaseChange.equiv_tmul, l', m', h]
  refine (Function.Bijective.of_comp_iff' hl'.equiv.bijective _).1 ?_
  rw [show hl'.equiv ∘ (TensorProduct.lift s).lTensor R = _ from funext key]
  exact ht.comp ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))

/-- Roots of a pairing generate if its values do. -/
theorem span_range_of_pairing [Module.Invertible R W]
    (hs : Function.Surjective (TensorProduct.lift s))
    (ht : Function.Bijective (TensorProduct.lift t))
    (hl : Submodule.span R (Set.range l) = ⊤) : Submodule.span R (Set.range m) = ⊤ := by
  let K := Submodule.span R (Set.range m)
  let e := LinearEquiv.ofBijective _ ht
  let c (f : Module.Dual R W) : W ⊗[R] W →ₗ[R] W := TensorProduct.rid R W ∘ₗ f.lTensor W
  have hc (f : Module.Dual R W) (v : V) : c f (e.symm v) ∈ K := by
    have hv : v ∈ Submodule.span R (Set.range l) := hl ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, rfl⟩ := hv
      obtain ⟨u, rfl⟩ := hs u
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero, K.zero_mem]
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
      | tmul x y =>
        have : e.symm (l (s x y)) = m x ⊗ₜ m y := e.injective (by simp [e, h])
        rw [TensorProduct.lift.tmul, this]
        exact K.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
    | zero => simp only [map_zero, K.zero_mem]
    | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using K.smul_mem r hx
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨u, hu⟩ := (Module.Invertible.linearEquiv R W).surjective 1
  rw [← one_smul R w, ← hu]
  clear hu
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, add_smul] using add_mem hx hy
  | tmul f v =>
    have := hc f (e (w ⊗ₜ v))
    rw [e.symm_apply_apply] at this
    exact this

end Pairing

/-- Flatness and images do not change under isomorphisms of the target. -/
theorem flat_comp_iso {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ≅ C) :
    (f.hom.toRingHom.Flat → (f ≫ g.hom).hom.toRingHom.Flat) ∧
      Set.range (PrimeSpectrum.comap f.hom.toRingHom) ⊆
        Set.range (PrimeSpectrum.comap (f ≫ g.hom).hom.toRingHom) := by
  refine ⟨fun h => h.comp (RingHom.Flat.of_bijective ?_), ?_⟩
  · exact (CommAlgCat.algEquivOfIso g).bijective
  · rintro _ ⟨x, rfl⟩
    refine ⟨PrimeSpectrum.comap g.inv.hom.toRingHom x, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    refine congrArg (fun φ => PrimeSpectrum.comap φ x) (RingHom.ext fun r => ?_)
    exact congr(CommAlgCat.Hom.hom $(g.hom_inv_id) (f.hom r))

section Descent

variable {L : StackLine Z} {z : Z.obj} {T : ObjectProperty (Under z)}
  (hT : ∀ {a b : Under z}, (a ⟶ b) → T a → T b)
  {F : T.FullSubcategory ⥤ (squareRootGerbe L).obj}
  (e : F ⋙ (squareRootGerbeProj L).toFunctor ≅ T.ι ⋙ Under.forget z)
  {q : ∀ b : T.FullSubcategory, z ⟶ (F.obj b).point}
  (hq : ∀ b, b.obj.hom ≫ e.inv.app b = q b) {ι : Type u} [Finite ι] {a : ι → T.FullSubcategory}
  (hflat : ∀ i, (Z.p.map (a i).obj.hom).hom.toRingHom.Flat)
  (hcov : ∀ p : PrimeSpectrum (Z.p.obj z), ∃ i,
    p ∈ Set.range (PrimeSpectrum.comap (Z.p.map (a i).obj.hom).hom.toRingHom))

include hq in
/-- The morphisms to the points of a family of roots are natural. -/
theorem comp_map_point {b c : T.FullSubcategory} (f : b ⟶ c) : q b ≫ (F.map f).point = q c := by
  rw [← hq b, ← hq c]
  exact (Category.assoc _ _ _).trans ((congrArg (b.obj.hom ≫ ·) (e.inv.naturality f).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv.app c) (Under.w f.hom))))

include hq in
/-- The morphisms to the points of a family of roots are flat and cover as those of the cover. -/
theorem flat_map_point (b : T.FullSubcategory) :
    ((Z.p.map b.obj.hom).hom.toRingHom.Flat → (Z.p.map (q b)).hom.toRingHom.Flat) ∧
      Set.range (PrimeSpectrum.comap (Z.p.map b.obj.hom).hom.toRingHom) ⊆
        Set.range (PrimeSpectrum.comap (Z.p.map (q b)).hom.toRingHom) := by
  have h : Z.p.map b.obj.hom ≫ (Z.p.mapIso (e.symm.app b)).hom = Z.p.map (q b) :=
    (Z.p.map_comp _ _).symm.trans (congrArg Z.p.map (hq b))
  exact h ▸ flat_comp_iso (Z.p.map b.obj.hom) (Z.p.mapIso (e.symm.app b))

include hT hq hflat hcov in
/-- The modules of a family of roots on a cover glue. -/
theorem exists_glued_root : ∃ (N : ModuleCat.{u} (Z.p.obj z))
    (m : ∀ b : T.FullSubcategory, N →ₛₗ[(Z.p.map (q b)).hom.toRingHom] (F.obj b).root),
    (∀ {b c : T.FullSubcategory} (f : b ⟶ c) x, (F.map f).root (m b x) = m c x) ∧
      ∀ i, (m (a i)).IsSemilinearBaseChange := by
  have hqe (b : T.FullSubcategory) :
      Z.p.map b.obj.hom ≫ (Z.p.mapIso (e.symm.app b)).hom = Z.p.map (q b) :=
    (Z.p.map_comp _ _).symm.trans (congrArg Z.p.map (hq b))
  obtain ⟨N, m, hm, hbc, -, -⟩ := exists_glued_module (F ⋙ (squareRootGerbe L).p)
    (fun b => Z.p.map (q b))
    (fun f => (Z.p.map_comp _ _).symm.trans (congrArg Z.p.map (comp_map_point e hq f)))
    (fun b c => by
      obtain ⟨d, i, j, hd, hp⟩ := Z.exists_coproduct_under b.obj c.obj
      refine ⟨⟨d, hT i b.property⟩, ObjectProperty.homMk i, ObjectProperty.homMk j,
        fun f g => ?_, ?_⟩
      · obtain ⟨h, hi, hj⟩ := hd f.hom g.hom
        exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hi, ObjectProperty.hom_ext _ hj⟩
      · refine hp.of_iso (Iso.refl _) (Z.p.mapIso (e.symm.app b)) (Z.p.mapIso (e.symm.app c))
          (Z.p.mapIso (e.symm.app ⟨d, hT i b.property⟩)) ?_ ?_ ?_ ?_
        · exact (hqe b).trans (Category.id_comp _).symm
        · exact (hqe c).trans (Category.id_comp _).symm
        · exact (Z.p.map_comp _ _).symm.trans ((congrArg Z.p.map (e.inv.naturality
            (ObjectProperty.homMk i : b ⟶ ⟨d, hT i b.property⟩))).trans (Z.p.map_comp _ _))
        · exact (Z.p.map_comp _ _).symm.trans ((congrArg Z.p.map (e.inv.naturality
            (ObjectProperty.homMk j : c ⟶ ⟨d, hT i b.property⟩))).trans (Z.p.map_comp _ _)))
    (fun b => (F.obj b).root) (fun b => (F.obj b).invertible)
    (fun f => (F.map f).root) (fun f => (F.map f).root_smul) (fun f => (F.map f).span_range_root)
    (fun b x => by rw [F.map_id]; rfl) (fun f g x => by rw [F.map_comp]; rfl) a
    (fun i => (flat_map_point e hq _).1 (hflat i))
    (fun p => (hcov p).imp fun i hi => (flat_map_point e hq _).2 hi)
  exact ⟨N, m, hm, hbc⟩

include hT hq hflat hcov in
/-- The pairings of a family of roots on a cover glue. -/
theorem exists_glued_pairing {N : ModuleCat.{u} (Z.p.obj z)}
    {m : ∀ b : T.FullSubcategory, N →ₛₗ[(Z.p.map (q b)).hom.toRingHom] (F.obj b).root}
    (hm : ∀ {b c : T.FullSubcategory} (f : b ⟶ c) x, (F.map f).root (m b x) = m c x) :
    ∃ s : N →ₗ[Z.p.obj z] N →ₗ[Z.p.obj z] L.module z,
      ∀ b x y, L.map (q b) (s x y) = (F.obj b).square (m b x) (m b y) := by
  obtain ⟨hL, hL'⟩ := L.exists_of_cover (fun i => (a i).obj) hflat hcov
  have hqi (b : T.FullSubcategory) (t : L.module z) :
      L.map (e.hom.app b) (L.map (q b) t) = L.map b.obj.hom t := by
    refine (L.map_comp _ _ _).symm.trans (congrArg (fun f => L.map f t) ?_)
    exact (congrArg (· ≫ e.hom.app b) (hq b).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (b.obj.hom ≫ ·) (e.inv_hom_id_app b)).trans (Category.comp_id _)))
  have hcancel (b : T.FullSubcategory) {t t' : L.module (F.obj b).point}
      (h : L.map (e.hom.app b) t = L.map (e.hom.app b) t') : t = t' := by
    have (t : L.module (F.obj b).point) : L.map (e.inv.app b) (L.map (e.hom.app b) t) = t :=
      (L.map_comp _ _ _).symm.trans
        ((congrArg (fun f => L.map f t) (e.hom_inv_id_app b)).trans (L.map_id _ _))
    rw [← this t, h, this]
  let s (b : T.FullSubcategory) (x y : N) : L.module b.obj.right :=
    L.map (e.hom.app b) ((F.obj b).square (m b x) (m b y))
  have hs {b c : T.FullSubcategory} (f : b ⟶ c) (x y : N) :
      L.map f.hom.right (s b x y) = s c x y := by
    refine (L.map_comp _ _ _).symm.trans ((congrArg (fun f => L.map f _)
      (e.hom.naturality f).symm).trans ((L.map_comp _ _ _).trans ?_))
    refine congrArg (L.map (e.hom.app c)) (((F.map f).map_square _ _).trans ?_)
    rw [hm, hm]
  choose l hl using fun x y : N => hL (fun i => s (a i) x y) fun i j c f g =>
    (hs (ObjectProperty.homMk f : a i ⟶ ⟨c, hT f (a i).property⟩) x y).trans
      (hs (ObjectProperty.homMk g : a j ⟶ ⟨c, hT f (a i).property⟩) x y).symm
  have hl' (b : T.FullSubcategory) (x y : N) :
      L.map (q b) (l x y) = (F.obj b).square (m b x) (m b y) := by
    refine hcancel b ((hqi b _).trans (hL' fun i c f g => ?_))
    let c' : T.FullSubcategory := ⟨c, hT f (a i).property⟩
    refine Eq.trans ?_ (hs (ObjectProperty.homMk g : b ⟶ c') x y).symm
    rw [← hs (ObjectProperty.homMk f : a i ⟶ c'), ← hl, ← L.map_comp, ← L.map_comp, Under.w]
    exact congrArg (fun f => L.map f _) (Under.w f).symm
  have hu {t t' : L.module z} (h : ∀ i, L.map (q (a i)) t = L.map (q (a i)) t') : t = t' := by
    refine hL' (b := Under.mk (𝟙 z)) fun i c f g => ?_
    have hg : g.right = (a i).obj.hom ≫ f.right :=
      (Category.id_comp _).symm.trans ((Under.w g).trans (Under.w f).symm)
    rw [hg]
    refine (L.map_comp _ _ _).trans (Eq.trans ?_ (L.map_comp _ _ _).symm)
    rw [← hqi, ← hqi, h]
  have hadd {P : SquareRootPoint L} {φ : Z.p.obj z →+* Z.p.obj P.point} (n : N →ₛₗ[φ] P.root) :
      (∀ x x' y, P.square (n (x + x')) (n y) = P.square (n x) (n y) + P.square (n x') (n y)) ∧
      (∀ r x y, P.square (n (r • x)) (n y) = φ r • P.square (n x) (n y)) ∧
      (∀ x y y', P.square (n x) (n (y + y')) = P.square (n x) (n y) + P.square (n x) (n y')) ∧
      ∀ r x y, P.square (n x) (n (r • y)) = φ r • P.square (n x) (n y) := by simp
  refine ⟨LinearMap.mk₂ _ l (fun x x' y => hu fun i => ?_) (fun r x y => hu fun i => ?_)
    (fun x y y' => hu fun i => ?_) (fun r x y => hu fun i => ?_), hl'⟩
  · rw [map_add, hl', hl', hl', (hadd (m (a i))).1]
  · rw [L.map_smul, hl', hl', (hadd (m (a i))).2.1]
    rfl
  · rw [map_add, hl', hl', hl', (hadd (m (a i))).2.2.1]
  · rw [L.map_smul, hl', hl', (hadd (m (a i))).2.2.2]
    rfl

end Descent

end LanglandsStatement

namespace SatakeTheory.MainEquivalence

open LanglandsStatement

/-- **Square roots of a line descend along smooth covers.** -/
theorem exists_root_of_cover {k : Type u} [CommRing k] {Z : ClassicalPrestack k}
    {L : StackLine Z} (z : Z.obj) {T : ObjectProperty (Under z)}
    (hT : ∀ {a b : Under z}, (a ⟶ b) → T a → T b)
    (hcov : ∀ p : PrimeSpectrum (Z.p.obj z), ∃ a : Under z, T a ∧
      (Z.p.map a.hom).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z.p.map a.hom).hom.toRingHom))
    (F : T.FullSubcategory ⥤ (squareRootGerbe L).obj)
    (e : F ⋙ (squareRootGerbeProj L).toFunctor ≅ T.ι ⋙ Under.forget z) :
    ∃ (P : (squareRootGerbe L).obj) (i : z ⟶ (squareRootGerbeProj L).obj P) (_ : IsIso i)
      (m : ∀ a, P ⟶ F.obj a),
      (∀ a, i ≫ (squareRootGerbeProj L).map (m a) = a.obj.hom ≫ e.inv.app a) ∧
        ∀ {a b} (f : a ⟶ b), m a ≫ F.map f = m b := by
  obtain ⟨ι, _, a, hflat, hcov⟩ := exists_finite_smooth_cover
    (fun b : T.FullSubcategory => (Z.p.map b.obj.hom).hom.toRingHom) fun p => by
      obtain ⟨b, hb, hb'⟩ := hcov p
      exact ⟨⟨b, hb⟩, hb'⟩
  let q (b : T.FullSubcategory) : z ⟶ (F.obj b).point := b.obj.hom ≫ e.inv.app b
  obtain ⟨N, m, hm, hbc⟩ := exists_glued_root hT e (q := q) (fun _ => rfl) hflat hcov
  obtain ⟨s, hs⟩ := exists_glued_pairing hT e (q := q) (fun _ => rfl) hflat hcov hm
  have hsq (P : SquareRootPoint L) : Function.Bijective (TensorProduct.lift P.square) :=
    Module.Invertible.bijective_of_surjective P.square_surjective
  let l (b : T.FullSubcategory) :
      L.module z →ₛₗ[(Z.p.map (q b)).hom.toRingHom] L.module (F.obj b).point :=
    { toFun := L.map (q b), map_add' := map_add _, map_smul' := L.map_smul (q b) }
  have hbij : Function.Bijective (TensorProduct.lift s) := by
    let _ (i : ι) : Algebra (Z.p.obj z) (Z.p.obj (F.obj (a i)).point) :=
      (Z.p.map (q (a i))).hom.toRingHom.toAlgebra
    have (i : ι) : Module.Flat (Z.p.obj z) (Z.p.obj (F.obj (a i)).point) :=
      (flat_map_point e (q := q) (fun _ => rfl) _).1 (hflat i)
    exact bijective_of_forall_lTensor (fun p => (hcov p).imp fun i hi =>
      (flat_map_point e (q := q) (fun _ => rfl) _).2 hi) fun i =>
        bijective_lTensor_pairing (l := l (a i)) (hs (a i)) (hbc i)
          (isSemilinearBaseChange_of_span (L.span_range_map _)) (hsq _)
  have hinv : Module.Invertible (Z.p.obj z) N := .left <|
    (TensorProduct.assoc _ N N (Module.Dual (Z.p.obj z) (L.module z))).symm ≪≫ₗ
      (LinearEquiv.ofBijective _ hbij).rTensor _ ≪≫ₗ TensorProduct.comm _ _ _ ≪≫ₗ
        Module.Invertible.linearEquiv _ (L.module z)
  let P : SquareRootPoint L := ⟨z, N, hinv, s, hbij.2⟩
  have (b : T.FullSubcategory) := (F.obj b).invertible
  let μ (b : T.FullSubcategory) : P ⟶ F.obj b :=
    { point := q b
      root := (m b).toAddMonoidHom
      root_smul := (m b).map_smulₛₗ
      span_range_root := span_range_of_pairing (l := l b) (hs b) hbij.2 (hsq _) (L.span_range_map _)
      map_square := hs b }
  exact ⟨P, 𝟙 z, IsIso.id z, μ, fun b => Category.id_comp _, fun {b c} f =>
    SquareRootPoint.Hom.ext (comp_map_point e (q := q) (fun _ => rfl) f)
      (AddMonoidHom.ext (hm f))⟩

end SatakeTheory.MainEquivalence
