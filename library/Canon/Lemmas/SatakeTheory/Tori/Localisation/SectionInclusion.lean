import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjunction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionsOverFibre

/-!
# CoCartesian sections among the sections over an object

Let `π : D ⥤ O` be a functor and `p : E ⟶ N(D)`.  Maps to the sections of `p` along `π` over an
object of `O` are given by values over its fibre category, and the coCartesian sections over the
fibre category are full among these sections.

## Main definitions and results

* `SatakeTheory.SectionFamily.fiberValues`: the values.
* `SatakeTheory.SectionFamily.isFullInclusion_overFiber`: coCartesian sections are full.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
  InfinityCat

noncomputable section

namespace SatakeTheory.SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {E K L : SSet.{u}} {p : E ⟶ nerve D}
  {π : D ⥤ O} {o : O}

/-- Sections over an object and chains of its fibre category lie over the same chains. -/
theorem snd_comp_proj {f : K ⟶ sectionFamily (nerveMap π) p}
    (hf : f ≫ proj _ _ = SSet.const (nerveEquiv.symm o)) :
    (snd (nerve (π.Fiber o)) K ≫ f) ≫ proj _ _ =
      (fst _ _ ≫ nerveMap Fiber.fiberInclusion) ≫ nerveMap π := by
  rw [Category.assoc, hf, Category.assoc, nerveMap_fiberInclusion_comp]
  exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm

/-- The values over the fibre category of a map to the sections over an object. -/
def fiberValues (f : K ⟶ sectionFamily (nerveMap π) p)
    (hf : f ≫ proj _ _ = SSet.const (nerveEquiv.symm o)) : nerve (π.Fiber o) ⊗ K ⟶ E :=
  valueMap (snd _ _ ≫ f) (fst _ _ ≫ nerveMap Fiber.fiberInclusion) (snd_comp_proj hf)

/-- They lie over their arguments. -/
theorem fiberValues_comp (f : K ⟶ sectionFamily (nerveMap π) p)
    (hf : f ≫ proj _ _ = SSet.const (nerveEquiv.symm o)) :
    fiberValues f hf ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion :=
  valueMap_comp _ _ _

/-- Maps to the sections over an object are determined by their values over the fibre category. -/
theorem eq_of_fiberValues_eq {f f' : K ⟶ sectionFamily (nerveMap π) p}
    (hf : f ≫ proj _ _ = SSet.const (nerveEquiv.symm o))
    (hf' : f' ≫ proj _ _ = SSet.const (nerveEquiv.symm o))
    (h : fiberValues f hf = fiberValues f' hf') : f = f' := by
  refine hom_ext (hf.trans hf'.symm) fun {n} z y h₁ h₂ => ?_
  have hc : (y : ComposableArrows D n.unop.len) ⋙ π = (Functor.const _).obj o :=
    h₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hf n) z)
  exact congrArg (fun φ : nerve (π.Fiber o) ⊗ K ⟶ E => φ.app n (Fiber.inducedFunctor hc, z)) h

variable (H : nerve (π.Fiber o) ⊗ K ⟶ E) (hH : H ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion)

/-- The values of the map given by values. -/
theorem fiberValues_ofFiber : fiberValues (ofFiber H hH) rfl = H := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨y, z⟩ => ?_
  have h := app_eq_of_comp_eq (snd_comp_proj (f := ofFiber H hH) rfl) (n := n) (y, z)
  exact eval_ofFiber H hH z y h

/-- The values of a composite. -/
theorem fiberValues_comp_ofFiber (c : L ⟶ K) :
    fiberValues (c ≫ ofFiber H hH) rfl = nerve (π.Fiber o) ◁ c ≫ H :=
  congrArg (nerve (π.Fiber o) ◁ c ≫ ·) (fiberValues_ofFiber H hH)

section Full

variable {J : SSet.{u}} (e : J ≅ nerve (π.Fiber o))

variable (p) in
/-- The coCartesian sections over the fibre category. -/
abbrev fiberSections : SSet.{u} :=
  MarkedPair.sectionsOver p (e.hom ≫ nerveMap Fiber.fiberInclusion)

variable (p) in
/-- Their values. -/
abbrev fiberFamily : nerve (π.Fiber o) ⊗ fiberSections p e ⟶ E :=
  e.inv ▷ _ ≫ MarkedPair.familyOver p (e.hom ≫ nerveMap Fiber.fiberInclusion)

/-- They lie over their arguments. -/
theorem fiberFamily_comp :
    fiberFamily p e ≫ p = fst _ _ ≫ nerveMap Fiber.fiberInclusion := by
  rw [Category.assoc, MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst, whiskerRight_fst_assoc,
    e.inv_hom_id_assoc]

/-- **CoCartesian sections over the fibre category** are full among the sections over the object. -/
theorem isFullInclusion_overFiber :
    IsFullInclusion (overFiber (fiberFamily p e) (fiberFamily_comp e)) where
  mono := by
    refine ⟨fun {L} h h' hh => MarkedPair.sectionsAt_hom_ext ?_⟩
    have h₁ : h ≫ ofFiber (fiberFamily p e) (fiberFamily_comp e) =
        h' ≫ ofFiber (fiberFamily p e) (fiberFamily_comp e) :=
      congrArg (· ≫ (fibre (proj (nerveMap π) p) (nerveEquiv.symm o)).ι) hh
    have h₂ : nerve (π.Fiber o) ◁ h ≫ fiberFamily p e =
        nerve (π.Fiber o) ◁ h' ≫ fiberFamily p e := by
      have key : ∀ {k k' : L ⟶ sectionFamily (nerveMap π) p} (_ : k = k') (hk) (hk'),
          fiberValues (o := o) k hk = fiberValues k' hk' := by
        rintro k _ rfl _ _
        rfl
      exact (fiberValues_comp_ofFiber _ (fiberFamily_comp e) h).symm.trans ((key h₁ rfl rfl).trans
        (fiberValues_comp_ofFiber _ (fiberFamily_comp e) h'))
    have h₄ := congrArg (e.hom ▷ L ≫ ·) h₂
    simpa only [← whisker_exchange_assoc, hom_inv_whiskerRight_assoc] using h₄
  exists_lift {T} f hf := by
    let f₀ : T ⟶ sectionFamily (nerveMap π) p := f ≫ (fibre _ _).ι
    have hf₀ : f₀ ≫ proj _ _ = SSet.const (nerveEquiv.symm o) :=
      (Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))
    obtain ⟨g, hg⟩ := MarkedPair.exists_hom_sectionsAt (q := p)
      (g := fst J (Δ[0] : SSet.{u}) ≫ e.hom ≫ nerveMap Fiber.fiberInclusion)
      (t := stdSimplex.obj₀Equiv.symm 0) (e.hom ▷ T ≫ fiberValues f₀ hf₀) (by
        rw [Category.assoc, fiberValues_comp, whiskerRight_fst_assoc, MarkedPair.baseAt_fst])
      fun a y => by
        obtain ⟨s, hs⟩ := hf y
        have h₁ : (overFiber (fiberFamily p e) (fiberFamily_comp e)).app _
            ((fiberSections p e).σ 0 s) = f.app _ (T.σ 0 y) :=
          (σ_naturality_apply _ 0 s).trans ((congrArg (SimplicialObject.σ
            (fibre (proj (nerveMap π) p) (nerveEquiv.symm o) : SSet.{u}) 0) hs).trans
              (σ_naturality_apply f 0 y).symm)
        let b : (nerve (π.Fiber o)) _⦋1⦌ := e.hom.app _ a
        have h₂ := app_eq_of_comp_eq (snd_comp_proj hf₀) (n := op ⦋1⦌) (b, T.σ 0 y)
        have h₃ := app_eq_of_comp_eq (snd_comp_proj (f := ofFiber (fiberFamily p e)
          (fiberFamily_comp e)) rfl) (n := op ⦋1⦌) (b, (fiberSections p e).σ 0 s)
        have h₄ : (e.hom ▷ T ≫ fiberValues f₀ hf₀).app _ (a, T.σ 0 y) =
            (fiberFamily p e).app _ (b, (fiberSections p e).σ 0 s) :=
          (eval_congr (congrArg Subtype.val h₁).symm rfl h₂ h₃).trans
            (eval_ofFiber (fiberFamily p e) (fiberFamily_comp e) _ b h₃)
        have h₅ : e.inv.app _ b = a :=
          ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋1⦌)) a
        refine (congrArg (IsCoCartesianEdge p) (h₄.trans (congrArg
          (fun c => (MarkedPair.familyOver p _).app (op ⦋1⦌) (c, (fiberSections p e).σ 0 s))
            h₅))).mpr ?_
        exact MarkedPair.isCoCartesianEdge_sectionFamily a s
    refine ⟨g, (cancel_mono (fibre (proj (nerveMap π) p) (nerveEquiv.symm o)).ι).1 ?_⟩
    refine eq_of_fiberValues_eq (f := g ≫ ofFiber (fiberFamily p e) (fiberFamily_comp e))
      (f' := f₀) rfl hf₀ ?_
    rw [fiberValues_comp_ofFiber]
    refine (whisker_exchange_assoc _ _ _).trans ((congrArg (e.inv ▷ T ≫ ·) hg).trans ?_)
    exact inv_hom_whiskerRight_assoc _ _ _

end Full

end SatakeTheory.SectionFamily

end
