import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedCurveChains

/-!
# Lifts of a part give lifts of the last parts

The parts of a chain of modifications on the curve are chosen images of it.  If two of them have the
same part, then a lift of one of them along a map of groups gives a lift of the common part, seen in
the other one.

## Main results

* `MainEquivalence.exists_fibreIso_of_comp`: images of one object along one map are isomorphic.
* `MainEquivalence.exists_transportLift_iso`: the same for images with a lift.
* `MainEquivalence.exists_curveLift_iso`: the lift of the last part of a chain.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori

namespace MainEquivalence

section Images

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}

/-- Images of one object along one map of operations and algebras are isomorphic. -/
theorem exists_fibreIso_of_comp
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {τ : B} {x : C} {y z : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber τ} (φ : x ⟶ y.1) (ψ : x ⟶ z.1)
    (e : p.obj y.1 = p.obj z.1) (h : p.map φ ≫ eqToHom e = p.map ψ) :
    ∃ ι : y ≅ z, p.map ι.hom.1 = eqToHom e ∧ φ ≫ ι.hom.1 = ψ := by
  have h' : p.map ψ ≫ eqToHom e.symm = p.map φ := by
    rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  obtain ⟨m, ⟨hm, hm'⟩, -⟩ := hfac φ ψ _ h
  obtain ⟨n, ⟨hn, hn'⟩, -⟩ := hfac ψ φ _ h'
  have key {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber τ} (e : p.obj a.1 = p.obj b.1)
      (f : a.1 ⟶ b.1) (hf : p.map f = eqToHom e) :
      (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 τ) f :=
    IsHomLift.of_fac' _ _ _ a.2 b.2 (((congrArg Prod.fst hf).trans (eqToHom_fst_snd e).1).trans
      (by simp))
  refine ⟨⟨⟨m, key e m hm⟩, ⟨n, key e.symm n hn⟩, Subtype.ext (hom_ext_of_comp hfac φ ?_ ?_),
    Subtype.ext (hom_ext_of_comp hfac ψ ?_ ?_)⟩, hm, hm'⟩
  · change p.map (m ≫ n) = p.map (𝟙 _)
    rw [p.map_comp, hm, hn, eqToHom_trans, eqToHom_refl, p.map_id]
  · change φ ≫ m ≫ n = φ ≫ 𝟙 _
    rw [← Category.assoc, hm', hn', Category.comp_id]
  · change p.map (n ≫ m) = p.map (𝟙 _)
    rw [p.map_comp, hm, hn, eqToHom_trans, eqToHom_refl, p.map_id]
  · change ψ ≫ n ≫ m = ψ ≫ 𝟙 _
    rw [← Category.assoc, hn', hm', Category.comp_id]

/-- Composites of morphisms up to identifications. -/
theorem eqToHom_comp_comp {D : Type*} [Category* D] {a b c a' b' c' : D} (m : a ⟶ b) (n : b ⟶ c)
    (e₁ : a' = a) (e₂ : b = b') (e₃ : b' = b) (e₄ : c = c') :
    (eqToHom e₁ ≫ m ≫ eqToHom e₂) ≫ eqToHom e₃ ≫ n ≫ eqToHom e₄ =
      eqToHom e₁ ≫ m ≫ n ≫ eqToHom e₄ := by
  subst_vars
  simp

variable {C' : Type (u + 1)} [Category.{u} C'] {p' : C' ⥤ B × CommAlgCat.{u} k} {G : C ⥤ C'}
  {hG : G ⋙ p' = p ⋙ (𝟭 B).prod (𝟭 _)}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {ρ σ σ' τ : B} {o : ρ ⟶ σ} {o' : ρ ⟶ σ'} {l : σ ⟶ τ} {l' : σ' ⟶ τ}

/-- **A lift of one image of an object** gives a lift of the image of another one. -/
theorem exists_transportLift_iso
    (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
      p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
    (h : o ≫ l = o' ≫ l') {x : (p' ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
    {y : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ}
    (θ : transportObj p' hlift' o x ≅ fibreObj G (𝟭 B) hG y)
    (e : (p'.obj (transportObj p' hlift' o x).1).2 = (p'.obj (G.obj y.1)).2)
    (he : (p'.map θ.hom.1).2 = eqToHom e) :
    ∃ (ι : transportObj p' hlift' l' (transportObj p' hlift' o' x) ≅
        fibreObj G (𝟭 B) hG (transportObj p hlift l y)) (r : _),
      (p'.map ι.hom.1).2 = eqToHom r ∧
      transportHom p' hlift' o' x ≫ transportHom p' hlift' l' _ ≫ ι.hom.1 =
        (transportHom p' hlift' o x ≫ θ.hom.1) ≫ G.map (transportHom p hlift l y) := by
  have e₁ : (p'.obj x.1).2 =
      (p'.obj (transportObj p' hlift' l' (transportObj p' hlift' o' x)).1).2 :=
    (transportObj_snd p' hlift' o' x).trans (transportObj_snd p' hlift' l' _)
  have e₂ : (p'.obj x.1).2 = (p'.obj (G.obj (transportObj p hlift l y).1)).2 :=
    (transportObj_snd p' hlift' o x).trans (e.trans ((snd_obj_functor G (𝟭 B) hG _).trans
      ((transportObj_snd p hlift l y).trans (snd_obj_functor G (𝟭 B) hG _).symm)))
  have h₁ : p'.map (transportHom p' hlift' o' x ≫ transportHom p' hlift' l' _) =
      Prod.mkHom (eqToHom x.2 ≫ (o' ≫ l') ≫ eqToHom (transportObj p' hlift' l' _).2.symm)
        (eqToHom e₁) := by
    refine (p'.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (map_transportHom ..)
      (map_transportHom ..)).trans (Prod.ext ?_ ?_))
    · simp
    · simp
  have h₂ : p'.map ((transportHom p' hlift' o x ≫ θ.hom.1) ≫ G.map (transportHom p hlift l y)) =
      Prod.mkHom (eqToHom x.2 ≫ (o ≫ l) ≫ eqToHom (fibreObj G (𝟭 B) hG _).2.symm)
        (eqToHom e₂) := by
    refine (p'.map_comp _ _).trans (Prod.ext ?_ ?_)
    · refine (congrArg₂ (· ≫ ·) ((congrArg Prod.fst (p'.map_comp _ _)).trans (congrArg₂ (· ≫ ·)
        (congrArg Prod.fst (map_transportHom ..)) (fiber_map_fst p' θ.hom)))
          (fst_map_functor G (𝟭 B) hG _)).trans ?_
      rw [map_transportHom]
      simp only [Functor.comp_obj, Prod.fst_obj, Category.assoc, eqToHom_trans, Functor.id_obj,
        Functor.id_map, eqToHom_trans_assoc]
      exact eqToHom_comp_comp o l _ _ _ _
    · refine (congrArg₂ (· ≫ ·) ((congrArg Prod.snd (p'.map_comp _ _)).trans (congrArg₂ (· ≫ ·)
        (congrArg Prod.snd (map_transportHom ..)) he)) (snd_map_functor G (𝟭 B) hG _)).trans ?_
      rw [map_transportHom]
      simp only [Functor.comp_obj, Prod.fst_obj, eqToHom_trans]
      exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have e₃ : p'.obj (transportObj p' hlift' l' (transportObj p' hlift' o' x)).1 =
      p'.obj (G.obj (transportObj p hlift l y).1) :=
    Prod.ext ((transportObj p' hlift' l' _).2.trans (fibreObj G (𝟭 B) hG _).2.symm)
      (e₁.symm.trans e₂)
  obtain ⟨ι, hι, hι'⟩ := exists_fibreIso_of_comp hfac'
      (y := transportObj p' hlift' l' (transportObj p' hlift' o' x))
      (z := fibreObj G (𝟭 B) hG (transportObj p hlift l y)) _ _ e₃ (by
    refine (congrArg (· ≫ eqToHom e₃) h₁).trans (Eq.trans (Prod.ext ?_ ?_) h₂.symm)
    · refine (congrArg (_ ≫ ·) (eqToHom_fst_snd e₃).1).trans ?_
      simp only [Functor.comp_obj, Prod.fst_obj, Category.assoc, eqToHom_trans, Functor.id_obj, h]
      rfl
    · exact (congrArg (eqToHom e₁ ≫ ·) (eqToHom_fst_snd e₃).2).trans (eqToHom_trans _ _))
  exact ⟨ι, _, (congrArg Prod.snd hι).trans (eqToHom_fst_snd _).2,
    (Category.assoc _ _ _).symm.trans hι'⟩

end Images

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ σ' τ : ModuleOperation.{u + 1}}
  {o : ρ ⟶ σ} {o' : ρ ⟶ σ'} {l : σ ⟶ τ} {l' : σ' ⟶ τ}

/-- **A lift of one part of a chain** gives a lift of the last part of another one. -/
theorem exists_curveLift_iso (h : o ≫ l = o' ≫ l') (b : (curveLifts i o).obj) :
    ∃ (ι : (rootedCurveTransport L₂ l').obj ((rootedCurveTransport L₂ o').obj b.fst) ≅
        (curveFibreMap i τ).obj ((rootedCurveTransport L₁ l).obj b.snd))
      (_ : (rootedCurveFibre L₂ τ).p.IsHomLift
        (𝟙 ((rootedCurveFibre L₂ σ').p.obj ((rootedCurveTransport L₂ o').obj b.fst))) ι.hom),
      transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o' b.fst ≫
          transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) l' _ ≫ ι.hom.1 =
        curveOuterMap b ≫ (rootedGlobalFunctor X i).map
          (transportHom (rootedCurveBase L₁) (rootedCurveBase_exists_lift L₁) l b.snd) := by
  have := b.isHomLift
  have he := (IsHomLift.fac' (rootedCurveFibre L₂ σ).p (𝟙 ((rootedCurveFibre L₂ ρ).p.obj b.fst))
    b.iso.hom).trans ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  obtain ⟨ι, r, hr, h⟩ := exists_transportLift_iso (p := rootedCurveBase L₁)
    (p' := rootedCurveBase L₂) (G := rootedGlobalFunctor X i) (hG := rfl)
    (hlift := rootedCurveBase_exists_lift L₁) (hlift' := rootedCurveBase_exists_lift L₂)
    (rootedCurveBase_existsUnique_factor L₂) h (x := b.fst) (y := b.snd) b.iso _ he
  exact ⟨ι, IsHomLift.of_fac' _ _ _ (transportObj_snd _ _ _ _).symm (r.symm.trans
    (transportObj_snd _ _ _ _).symm) (hr.trans ((eqToHom_trans _ _).symm.trans
      (congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm))), h⟩

end MainEquivalence
