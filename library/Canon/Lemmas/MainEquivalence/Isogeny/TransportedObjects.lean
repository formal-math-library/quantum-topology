import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong

/-!
# Maps to transported objects

Objects over operations and algebras are transported along maps of operations, and functors over
them commute with this.  Let the transport of an object be the image of an object `y`, and let the
object itself map to the image of an object `a` over an isomorphism of algebras.  If `a` maps to
`y`, compatibly with the transport, then `y` maps to the transport of `a`, and this is compatible
with all the identifications.

## Main results

* `MainEquivalence.exists_hom_to_transportObj`: the map to the transported object.
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

noncomputable section

namespace MainEquivalence

section Identifications

variable {D : Type*} [Category D]

/-- A morphism is determined by its composites with identifications. -/
theorem eq_of_eqToHom_comp {a b c d e i r s : D} {n : a ⟶ b} {f : r ⟶ s} {e₁ : c = d}
    {e₂ : d = a} {e₃ : b = e} {e₄ : c = r} {e₅ : s = i} {e₆ : i = e}
    (h : eqToHom e₁ ≫ eqToHom e₂ ≫ n ≫ eqToHom e₃ = (eqToHom e₄ ≫ f ≫ eqToHom e₅) ≫ eqToHom e₆)
    (e₇ : a = r) (e₈ : s = b) : n = eqToHom e₇ ≫ f ≫ eqToHom e₈ := by
  subst_vars
  simpa using h

/-- A morphism is invertible if its composite with an invertible one is, up to identifications. -/
theorem isIso_of_eqToHom_comp {a b c d e i : D} {n : a ⟶ b} {m : c ⟶ d} {t : i ⟶ e} {e₂ : d = a}
    {e₃ : b = e} {e₄ : c = i} (hm : IsIso m) (ht : IsIso t)
    (h : m ≫ eqToHom e₂ ≫ n ≫ eqToHom e₃ = eqToHom e₄ ≫ t) : IsIso n := by
  subst_vars
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  have : IsIso (m ≫ n) := h ▸ ht
  exact IsIso.of_isIso_comp_left m n

end Identifications

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  {p : C ⥤ B × CommAlgCat.{u} k} {p' : C' ⥤ B × CommAlgCat.{u} k} {G : C ⥤ C'}
  {hG : G ⋙ p' = p ⋙ (𝟭 B).prod (𝟭 _)}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g}
  {ρ σ : B} {f : ρ ⟶ σ}

/-- **An object with a transported image maps to the transport** of each object that maps to it. -/
theorem exists_hom_to_transportObj {x : (p' ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
    {y : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ}
    (θ : transportObj p' hlift' f x ≅ fibreObj G (𝟭 B) hG y)
    {a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (m : x ⟶ fibreObj G (𝟭 B) hG a)
    (hm : IsIso (p'.map m.1).2) (ν : a.1 ⟶ y.1)
    (h : m.1 ≫ G.map ν = transportHom p' hlift' f x ≫ θ.hom.1) :
    ∃ n : y ⟶ transportObj p hlift f a,
      (operationTransport p' hlift' hfac' f).map m ≫
        (fibreTransportApp G (𝟭 B) hG hlift hlift' hfac' f a).inv =
      θ.hom ≫ (fibreFunctor G (𝟭 B) hG hlift hfac hlift' hfac' σ).map n := by
  have h₀ : p'.map m.1 ≫ p'.map (G.map ν) = p'.map (transportHom p' hlift' f x) ≫ p'.map θ.hom.1 :=
    (p'.map_comp _ _).symm.trans ((congrArg p'.map h).trans (p'.map_comp _ _))
  have h₁ : (p.map ν).1 = eqToHom a.2 ≫ f ≫ eqToHom y.2.symm := by
    exact eq_of_eqToHom_comp ((congrArg₂ (· ≫ ·) (fiber_map_fst p' m)
      (fst_map_functor G (𝟭 B) hG ν)).symm.trans ((congrArg Prod.fst h₀).trans (congrArg₂ (· ≫ ·)
        (congrArg Prod.fst (map_transportHom p' hlift' f x)) (fiber_map_fst p' θ.hom)))) _ _
  obtain ⟨ν', hν', -⟩ := hfac (transportHom p hlift f a) ν
    (Prod.mkHom (eqToHom ((transportObj p hlift f a).2.trans y.2.symm))
      (eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map ν).2)) (by
        rw [map_transportHom]
        refine Prod.ext ?_ ?_
        · simp [h₁]
        · simp)
  let N : transportObj p hlift f a ⟶ y := ⟨ν', IsHomLift.of_fac' _ _ _ (transportObj p hlift f a).2
    y.2 ((congrArg Prod.fst hν'.1).trans (by simp))⟩
  have i₁ : IsIso (p.map ν).2 := by
    have i₀ : IsIso (p'.map θ.hom.1).2 := by
      have : IsIso θ.hom.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map θ.hom))
      exact inferInstanceAs (IsIso ((p' ⋙ CategoryTheory.Prod.snd _ _).map θ.hom.1))
    exact isIso_of_eqToHom_comp (e₄ := transportObj_snd p' hlift' f x) hm i₀
      ((congrArg ((p'.map m.1).2 ≫ ·) (snd_map_functor G (𝟭 B) hG ν)).symm.trans
        ((congrArg Prod.snd h₀).trans (congrArg (· ≫ _)
          (congrArg Prod.snd (map_transportHom p' hlift' f x)))))
  have i₂ : IsIso ((operationFibre p hlift hfac σ).p.map N) := by
    refine (congrArg IsIso (congrArg Prod.snd hν'.1)).mpr ?_
    exact (inferInstance : IsIso (eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map ν).2))
  have i₃ := (operationFibre p hlift hfac σ).isStronglyCocartesian N
  have i₄ : IsIso N := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (operationFibre p hlift hfac σ).p ((operationFibre p hlift hfac σ).p.map N) N
  obtain ⟨n, hn, -⟩ := i₄.out
  have key : transportHom p' hlift' f x ≫ ((operationTransport p' hlift' hfac' f).map m ≫
      (fibreTransportApp G (𝟭 B) hG hlift hlift' hfac' f a).inv).1 = transportHom p' hlift' f x ≫
        (θ.hom ≫ (fibreFunctor G (𝟭 B) hG hlift hfac hlift' hfac' σ).map n).1 := by
    have e₁ := (existsUnique_transportMap p' hlift' hfac' f m).choose_spec.1.2
    have e₂ : transportHom p' hlift' f (fibreObj G (𝟭 B) hG a) ≫
        (fibreTransportApp G (𝟭 B) hG hlift hlift' hfac' f a).inv.1 =
          G.map (transportHom p hlift f a) :=
      (congrArg (· ≫ _) (fibreTransportApp_spec G (𝟭 B) hG hlift hlift' hfac' f a).2).symm.trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Subtype.val
          (fibreTransportApp G (𝟭 B) hG hlift hlift' hfac' f a).hom_inv_id)).trans
            (Category.comp_id _)))
    have e₃ : ν ≫ n.1 = transportHom p hlift f a :=
      (congrArg (· ≫ n.1) hν'.2).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (congrArg Subtype.val hn)).trans
          (Category.comp_id _)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (m.1 ≫ ·) e₂).trans ?_)))
    refine Eq.trans ?_ ((congrArg (· ≫ G.map n.1) h).trans (Category.assoc _ _ _))
    exact (congrArg (m.1 ≫ G.map ·) e₃).symm.trans ((congrArg (m.1 ≫ ·) (G.map_comp _ _)).trans
      (Category.assoc _ _ _).symm)
  refine ⟨n, Subtype.ext (hom_ext_of_comp hfac' (transportHom p' hlift' f x) (Prod.ext
    ((fiber_map_fst p' _).trans (fiber_map_fst p' _).symm) ?_) key)⟩
  have i₅ : IsIso (p'.map (transportHom p' hlift' f x)).2 := by
    rw [map_transportHom]
    exact inferInstanceAs (IsIso (eqToHom (transportObj_snd p' hlift' f x)))
  exact (cancel_epi (p'.map (transportHom p' hlift' f x)).2).1 (congrArg Prod.snd
    ((p'.map_comp _ _).symm.trans ((congrArg p'.map key).trans (p'.map_comp _ _))))

end MainEquivalence
