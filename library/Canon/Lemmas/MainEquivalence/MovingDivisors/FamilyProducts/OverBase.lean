import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.MovingDivisors.AffineFamilies
import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots

/-!
# Pairs of points over an affine scheme

Two points of prestacks over an affine scheme, with maps of their algebras to a common one, are a
pair of points over it. So two families over an affine scheme have a product, and maps out of it are
pairs of maps.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairOverBase`: pairs over a common algebra.
* `SatakeTheory.MainEquivalence.FamilyProduct.exists_hom`: maps out of a product.
-/

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k}

/-- Points of an affine scheme over equal algebras. -/
theorem affinePoint_eqToHom {R R' : CommAlgCat.{u} k} (e : R = R') (f : S ⟶ R) :
    (⟨R', f ≫ eqToHom e⟩ : (affineBase S).obj) = ⟨R, f⟩ := by
  subst e
  exact congrArg (Sigma.mk R) (Category.comp_id f)

section Pairs

variable {W₁ W₂ : ClassicalPrestack k} {θ₁ : W₁.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {θ₂ : W₂.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

/-- The maps from the base to the algebras of a pair. -/
theorem fromBase_fst (P : FiberProductPoint θ₁ θ₂) :
    fromBase θ₁ P.fst = fromBase θ₂ P.snd ≫ eqToHom P.base_eq := by
  have h₁ : (θ₁.obj P.fst).2 ≫ (affineBase S).p.map P.iso.hom = (θ₂.obj P.snd).2 := P.iso.hom.2
  rw [@IsHomLift.fac' _ _ _ _ (affineBase S).p _ _ _ _ _ P.iso.hom P.isHomLift] at h₁
  have key {a b c d : CommAlgCat.{u} k} (f : a ⟶ b) (h : b = c) (h' : c = d) :
      f ≫ eqToHom h = (f ≫ eqToHom h ≫ 𝟙 _ ≫ eqToHom h') ≫ eqToHom h'.symm := by simp
  refine (key _ (θ₁.w_obj P.fst) ((θ₂.w_obj P.snd).trans P.base_eq).symm).trans ?_
  refine (congrArg (· ≫ _) h₁).trans ((congrArg ((θ₂.obj P.snd).2 ≫ ·)
    (eqToHom_trans (θ₂.w_obj P.snd) P.base_eq).symm).trans (Category.assoc _ _ _).symm)

/-- The maps of algebras under a map of pairs. -/
theorem map_snd_overBase {P Q : FiberProductPoint θ₁ θ₂} (m : P ⟶ Q) :
    W₂.p.map m.snd ≫ eqToHom Q.base_eq = eqToHom P.base_eq ≫ W₁.p.map m.fst := by
  have := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (FiberProductPoint.isHomLift_snd m)
  rw [this]
  simp

/-- Two maps over one map of algebras are a map of pairs. -/
theorem exists_hom_overBase {P Q : FiberProductPoint θ₁ θ₂} (f : P.fst ⟶ Q.fst) (g : P.snd ⟶ Q.snd)
    (h : W₂.p.map g ≫ eqToHom Q.base_eq = eqToHom P.base_eq ≫ W₁.p.map f) :
    ∃ m : P ⟶ Q, m.fst = f ∧ m.snd = g := by
  refine ⟨⟨f, g, (affineBase S).p.map_injective ?_⟩, rfl, rfl⟩
  have h₁ := Functor.congr_hom θ₁.w f
  have h₂ := Functor.congr_hom θ₂.w g
  have hP := @IsHomLift.fac' _ _ _ _ (affineBase S).p _ _ _ _ _ P.iso.hom P.isHomLift
  have hQ := @IsHomLift.fac' _ _ _ _ (affineBase S).p _ _ _ _ _ Q.iso.hom Q.isHomLift
  have h' : W₂.p.map g = eqToHom P.base_eq ≫ W₁.p.map f ≫ eqToHom Q.base_eq.symm := by
    rw [← Category.assoc, ← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [Functor.comp_map] at h₁ h₂
  rw [Functor.map_comp, Functor.map_comp, h₁, h₂, hP, hQ, h']
  simp

/-- **Pairs over a common algebra.** -/
theorem exists_pairOverBase {g : W₁.obj} {z : W₂.obj} {D : CommAlgCat.{u} k} (q : W₁.p.obj g ⟶ D)
    (r : W₂.p.obj z ⟶ D) (h : fromBase θ₁ g ≫ q = fromBase θ₂ z ≫ r) :
    ∃ (w : (fiberProduct θ₁ θ₂).obj) (l : g ⟶ w.fst) (m : z ⟶ w.snd) (e : W₁.p.obj w.fst = D),
      W₁.p.map l ≫ eqToHom e = q ∧ W₂.p.map m ≫ eqToHom (w.base_eq.trans e) = r := by
  obtain ⟨g', l, hl⟩ := W₁.exists_lift g q
  obtain rfl : W₁.p.obj g' = D := @IsHomLift.codomain_eq _ _ _ _ W₁.p _ _ _ _ q l hl
  obtain rfl : q = W₁.p.map l := @IsHomLift.eq_of_isHomLift _ _ _ _ W₁.p _ _ q l hl
  obtain ⟨z', m, hm⟩ := W₂.exists_lift z r
  have e : W₂.p.obj z' = W₁.p.obj g' := @IsHomLift.codomain_eq _ _ _ _ W₂.p _ _ _ _ r m hm
  have hr := @IsHomLift.fac _ _ _ _ W₂.p _ _ _ _ r m hm
  have e' : θ₁.obj g' = θ₂.obj z' := by
    have h' : fromBase θ₁ g' = fromBase θ₂ z' ≫ eqToHom e := by
      rw [← fromBase_comp_map θ₁ l, ← fromBase_comp_map θ₂ m, h, hr]
      simp
    rw [obj_eq_fromBase, obj_eq_fromBase, h']
    exact affinePoint_eqToHom e _
  refine ⟨⟨g', z', eqToIso e', ?_⟩, l, m, rfl, by simp, ?_⟩
  · exact IsHomLift.of_fac' _ _ _ (θ₁.w_obj g') ((θ₂.w_obj z').trans e) (by
      rw [eqToIso.hom, eqToHom_map]
      simp)
  · exact hr.symm ▸ by simp

/-- Two points over isomorphic algebras over `S` are a pair. -/
theorem exists_pairOverBase_iso {g : W₁.obj} {y : W₂.obj} (q : W₁.p.obj g ⟶ W₂.p.obj y)
    (hq : fromBase θ₁ g ≫ q = fromBase θ₂ y) :
    ∃ (σ : FiberProductPoint θ₁ θ₂) (l : g ⟶ σ.fst) (e : y ≅ σ.snd),
      W₁.p.map l = q ≫ W₂.p.map e.hom ≫ eqToHom σ.base_eq := by
  obtain ⟨σ, l, e, hσ, hl, he⟩ := exists_pairOverBase q (𝟙 _) (hq.trans (Category.comp_id _).symm)
  have h₁ : W₂.p.map e = eqToHom (σ.base_eq.trans hσ).symm := by
    simpa using (comp_eqToHom_iff _ _ _).1 he
  have : IsIso (W₂.p.map e) := h₁ ▸ inferInstance
  have he' : IsIso e := isIso_of_isIso_map e
  exact ⟨σ, l, asIso e, by
    rw [← hl, asIso_hom, h₁]
    simp⟩

/-- Maps out of the second point of a pair are maps of pairs. -/
theorem exists_map_overBase (σ : FiberProductPoint θ₁ θ₂) {y d : W₂.obj} (e : y ≅ σ.snd)
    (i : y ⟶ d) : ∃ (w : FiberProductPoint θ₁ θ₂) (n : d ≅ w.snd) (m : σ ⟶ w),
      e.hom ≫ m.snd = i ≫ n.hom := by
  obtain ⟨w, f, n, hf⟩ := exists_pairOverBase_iso (θ₁ := θ₁) (θ₂ := θ₂) (g := σ.fst) (y := d)
    (eqToHom σ.base_eq.symm ≫ W₂.p.map (e.inv ≫ i)) (by
      rw [fromBase_fst, ← fromBase_comp_map θ₂ (e.inv ≫ i)]
      simp)
  obtain ⟨m, -, hm⟩ := exists_hom_overBase (P := σ) (Q := w) f (e.inv ≫ i ≫ n.hom) (by
    rw [hf]
    simp)
  exact ⟨w, n, m, by simp [hm]⟩

end Pairs

namespace FamilyProduct

variable {T₁ T₂ B : ClassicalPrestack k} {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {g : (fiberProduct τ₁ b).obj}
  {z : (fiberProduct τ₂ b).obj}

variable (g z) in
/-- **Two families have a product.** -/
theorem nonempty : Nonempty (FamilyProduct g z) := by
  obtain ⟨D, q, r, h⟩ : ∃ (D : CommAlgCat.{u} k) (q : (fiberProduct τ₁ b).p.obj g ⟶ D)
      (r : (fiberProduct τ₂ b).p.obj z ⟶ D),
        IsPushout (fromBase (fiberProductSnd τ₁ b) g) (fromBase (fiberProductSnd τ₂ b) z) q r :=
    ⟨_, _, _, IsPushout.of_hasPushout _ _⟩
  obtain ⟨w, l, m, rfl, rfl, rfl⟩ := exists_pairOverBase q r h.w
  exact ⟨⟨w, l, m, by simpa using h⟩⟩

/-- **Maps out of a product** are pairs of maps. -/
theorem exists_hom (c : FamilyProduct g z)
    {w : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).obj} (l : g ⟶ w.fst)
    (m : z ⟶ w.snd) : ∃ t : c.point ⟶ w, c.left ≫ t.fst = l ∧ c.right ≫ t.snd = m := by
  have h : fromBase (fiberProductSnd τ₁ b) g ≫ (fiberProduct τ₁ b).p.map l =
      fromBase (fiberProductSnd τ₂ b) z ≫ (fiberProduct τ₂ b).p.map m ≫ eqToHom w.base_eq := by
    rw [fromBase_comp_map, ← Category.assoc, fromBase_comp_map]
    exact fromBase_fst w
  let φ := c.isPushout.desc _ _ h
  have h₁ : (fiberProduct τ₁ b).p.map c.left ≫ φ = (fiberProduct τ₁ b).p.map l :=
    c.isPushout.inl_desc _ _ h
  have h₂ : (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq ≫ φ ≫
      eqToHom w.base_eq.symm = (fiberProduct τ₂ b).p.map m := by
    have := c.isPushout.inr_desc _ _ h
    rw [← Category.assoc (eqToHom _), ← Category.assoc, ← Category.assoc, this]
    simp
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := (fiberProduct τ₁ b).existsUnique_factor c.left l φ h₁
  obtain ⟨f', ⟨hg, hg'⟩, -⟩ := (fiberProduct τ₂ b).existsUnique_factor c.right m _ h₂
  obtain ⟨t, rfl, rfl⟩ := exists_hom_overBase (P := c.point) (Q := w) f f' (by
    rw [hf, hg]
    simp)
  exact ⟨t, hf', hg'⟩

end FamilyProduct

end SatakeTheory.MainEquivalence
