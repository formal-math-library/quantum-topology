import Canon.Lemmas.MainEquivalence.Families.PulledChains
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Chains with images over the operations of a functor

A functor from the points of a prestack with parameters to chains over operations gives, for each
parameter, a map to the prestack of the chains over one operation.  For the chains with images over
all operations of a functor this map is an equivalence at the initial parameter.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toOperationFibre`: the map of prestacks at one parameter.
* `SatakeTheory.MainEquivalence.isPointEquivalence_familyStart`: the chains with their images are the
  chains over the first operation.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {I O : Type (u + 1)} [Category.{0} I] [Category.{0} O]
  {C : Type (u + 1)} [Category.{u} C] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

section

variable {P : ClassicalPrestack k} {Γ : I ⥤ Operation π} {Φ : I × P.obj ⥤ C}
  (hΦ : Φ ⋙ p = Γ.prod P.p)

/-- **The chains at one parameter.** -/
def toOperationFibre (i : I) : P.toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac (Γ.obj i)).toBasedCategory where
  toFunctor := Functor.Fiber.inducedFunctor (F := CategoryTheory.Prod.sectR i _ ⋙ Φ)
    ((congrArg (CategoryTheory.Prod.sectR i _ ⋙ · ⋙ CategoryTheory.Prod.fst _ _) hΦ).trans
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Γ.map_id i)))
  w := congrArg (CategoryTheory.Prod.sectR i _ ⋙ · ⋙ CategoryTheory.Prod.snd _ _) hΦ

end

variable (Γ : I ⥤ Operation π) {ρ : I} (hρ : IsInitial ρ)

variable {Γ} in
/-- The algebra of a map of the base change is that of the map of objects. -/
theorem pulledBase_map_snd {a b : BaseChange (Γ.prod (𝟭 (CommAlgCat.{u} k))) p} (φ : a ⟶ b) :
    φ.base.2 = eqToHom (congrArg Prod.snd a.obj_total).symm ≫ (p.map φ.total).2 ≫
      eqToHom (congrArg Prod.snd b.obj_total) := by
  rw [map_pulledTotal]
  simp

/-- **The images at the initial value** are the objects. -/
theorem isPointEquivalence_familyStart :
    IsPointEquivalence (toOperationFibre hlift hfac (familyChains_comp hlift hfac Γ hρ) ρ) := by
  let F := toOperationFibre hlift hfac (familyChains_comp hlift hfac Γ hρ) ρ
  let J := familyPrestack hlift hfac Γ ρ
  let q := pulledBase Γ p
  have hq {a b : BaseChange (Γ.prod (𝟭 (CommAlgCat k))) p} (φ : a ⟶ b) :
      q.IsStronglyCocartesian (q.map φ) φ :=
    isStronglyCocartesian_of_factors _ (existsUnique_pulledBase Γ hfac) φ
  let T (z : J.obj) : z.source.1.total ⟶ (F.obj z).1 := (z.toImage (Under.mk (hρ.to ρ))).total
  have ht (z : J.obj) : ∃ e, q.map (z.toImage (Under.mk (hρ.to ρ))) = eqToHom e := by
    have key : ∀ {R : CommAlgCat.{u} k} {u : ρ ⟶ ρ} {a b : BaseChange (Γ.prod (𝟭 _)) p}
        {t : a ⟶ b}, q.IsHomLift (Prod.mkHom u (𝟙 R)) t → ∃ e, q.map t = eqToHom e := by
      intro R u a b t h
      obtain rfl := hρ.hom_ext u (𝟙 ρ)
      have h' : q.IsHomLift (𝟙 (ρ, R)) t := h
      exact ⟨_, (IsHomLift.fac' q (𝟙 (ρ, R)) t).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))⟩
    exact key (z.isHomLift (Under.mk (hρ.to ρ)))
  have hT (z : J.obj) : IsIso (T z) := by
    let t := z.toImage (Under.mk (hρ.to ρ))
    obtain ⟨e, he⟩ := ht z
    have : IsIso (q.map t) := by
      rw [he]
      infer_instance
    have := hq t
    have : IsIso t := Functor.IsStronglyCocartesian.isIso_of_base_isIso q (q.map t) t
    exact inferInstanceAs (IsIso ((BaseChange.toTotal _ _).map t))
  have hn {z z' : J.obj} (f : z ⟶ z') : T z ≫ (F.map f).1 = f.hom.1.total ≫ T z' :=
    congrArg BaseChange.Hom.total ((ImagedObject.images q ρ).hom_functor_map hq
      (ImagedObject.forget_comp q) (((toUnderInitial hρ).prod (𝟭 _)).map (Prod.mkHom (𝟙 ρ) f)))
  have hT₁ (z : J.obj) : ∃ e, p.map (T z) = eqToHom e := by
    obtain ⟨e, he⟩ := ht z
    refine ⟨z.source.1.obj_total.trans ((congrArg (Γ.prod (𝟭 _)).obj e).trans
      (z.image _).obj_total.symm), (map_pulledTotal _).trans
        ((congrArg (fun m => _ ≫ (Γ.prod _).map m ≫ _) he).trans ?_)⟩
    exact (congrArg (fun m => _ ≫ m ≫ _) (eqToHom_map _ _)).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))
  refine ⟨fun z z' => ⟨fun f g h => ?_, fun g => ?_⟩, fun y => ?_⟩
  · have e : f.hom.1.total = g.hom.1.total := by
      rw [← cancel_mono (T z'), ← hn, ← hn]
      exact congrArg (fun m => T z ≫ Subtype.val m) h
    have h₁ := (fiber_map_fst q f.hom).trans (fiber_map_fst q g.hom).symm
    have h₂ := (pulledBase_map_snd f.hom.1).trans (Eq.trans (by rw [e])
      (pulledBase_map_snd g.hom.1).symm)
    exact InducedCategory.hom_ext (Functor.Fiber.hom_ext (BaseChange.Hom.ext (Prod.ext h₁ h₂) e))
  · let t := T z ≫ g.1 ≫ inv (T z')
    have h₁ : (p.map t).1 = eqToHom (congrArg Prod.fst (z.source.1.obj_total) |>.trans
        ((congrArg Γ.obj (z.source.2.trans z'.source.2.symm)).trans
          (congrArg Prod.fst (z'.source.1.obj_total)).symm)) := by
      obtain ⟨e, he⟩ := hT₁ z
      obtain ⟨e', he'⟩ := hT₁ z'
      have hg := fiber_map_fst p g
      simp [t, he, he', hg]
    have h₂ : (p.map t).1 = eqToHom (congrArg Prod.fst z.source.1.obj_total) ≫
        Γ.map (eqToHom (z.source.2.trans z'.source.2.symm)) ≫
          eqToHom (congrArg Prod.fst z'.source.1.obj_total.symm) :=
      h₁.trans ((congrArg (fun m => _ ≫ m ≫ _) (eqToHom_map _ _)).trans
        ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).symm
    let f₀ : z.source.1 ⟶ z'.source.1 :=
      ⟨Prod.mkHom (eqToHom (z.source.2.trans z'.source.2.symm))
        (eqToHom (congrArg Prod.snd z.source.1.obj_total).symm ≫ (p.map t).2 ≫
          eqToHom (congrArg Prod.snd z'.source.1.obj_total)), t,
        IsHomLift.of_fac' _ _ _ z.source.1.obj_total z'.source.1.obj_total
          (Prod.ext (h₂.trans (by simp; rfl)) (by simp))⟩
    have h₃ : (q ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ) f₀ :=
      IsHomLift.of_fac' _ _ _ z.source.2 z'.source.2
        ((eqToHom_trans z.source.2 z'.source.2.symm).symm.trans
          (congrArg (eqToHom _ ≫ ·) (Category.id_comp (eqToHom _)).symm))
    refine ⟨InducedCategory.homMk ⟨f₀, h₃⟩, Functor.Fiber.hom_ext ?_⟩
    refine (cancel_epi (T z)).1 ((hn (InducedCategory.homMk ⟨f₀, h₃⟩)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))))
  · let b : BaseChange (Γ.prod (𝟭 (CommAlgCat k))) p := ⟨(ρ, (p.obj y.1).2), y.1, Prod.ext y.2 rfl⟩
    obtain ⟨E, hE⟩ := exists_imagedObject q (exists_isHomLift_pulledBase Γ hlift)
      (⟨b, rfl⟩ : (q ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ)
    have := hT E
    let φ₀ : (F.obj E).1 ⟶ y.1 := inv (T E) ≫ eqToHom (congrArg (fun a => a.1.total) hE)
    obtain ⟨e, he⟩ : ∃ e, p.map φ₀ = eqToHom e := by
      obtain ⟨e, he⟩ := hT₁ E
      refine ⟨e.symm.trans (congrArg (fun a => p.obj a.1.total) hE), ?_⟩
      refine (cancel_epi (p.map (T E))).1 ((p.map_comp _ _).symm.trans ?_)
      rw [IsIso.hom_inv_id_assoc, eqToHom_map, he, eqToHom_trans]
    have h₁ : (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 (Γ.obj ρ)) φ₀ :=
      IsHomLift.of_fac' _ _ _ (F.obj E).2 y.2 ((congrArg Prod.fst he).trans
        ((eqToHom_fst e).trans ((eqToHom_trans (F.obj E).2 y.2.symm).symm.trans
          (congrArg (eqToHom _ ≫ ·) (Category.id_comp (eqToHom _)).symm))))
    refine ⟨E, ⟨φ₀, h₁⟩, IsHomLift.of_fac' _ _ _ (congrArg Prod.snd e) rfl
      ((congrArg Prod.snd he).trans ((eqToHom_snd e).trans ?_))⟩
    exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp (𝟙 _))).trans (Category.comp_id _)).symm

end SatakeTheory.MainEquivalence

end
